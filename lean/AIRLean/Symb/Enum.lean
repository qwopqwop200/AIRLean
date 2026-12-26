import AIRLean.Symb.Term
import AIRLean.Symb.Solve

/-!
# Stage C query satisfiability (`Symb.Search`)

Incremental constraint stack (`push`, `pop`, `check`) decided either by exact columnar
enumeration (`Tab.extend`, `Ev.compile`, `nodeCol64`) or `AIRLean.Symb.solve` (CaDiCaL + LRAT)
with exact/alpha-canonical SAT/UNSAT caches, concrete model pool, and KLEE constraint-independence
slicing.
-/

namespace AIRLean.Symb.Search
open AIRLean.Symb

def ENUM_LIMIT : Nat := 1 <<< 26
def ROWS_CAP : Nat := 1 <<< 26
def CONFLICTS : Nat := 50000
def ROW_WORK : Nat := 2
def QUERY_WORK : Nat := 5000000
def CLAUSE_WORK : Nat := 1000
def CONFLICT_WORK : Nat := 100000

/-! ## Columns -/

def itemSize (w : Nat) : Nat := if w ≤ 8 then 1 else if w ≤ 16 then 2 else if w ≤ 32 then 4 else 8

structure Col where
  size : Nat
  data : ByteArray
  lo : Nat := 0
  hi : Nat := 0

instance : Inhabited Col := ⟨{ size := 1, data := .empty }⟩

@[inline] def Col.word (c : Col) (i : Nat) : UInt64 :=
  let o := i * c.size
  let b (k : Nat) : UInt64 := (c.data.get! (o + k)).toUInt64 <<< (8 * k).toUInt64
  match c.size with
  | 1 => (c.data.get! o).toUInt64
  | 2 => b 0 ||| b 1
  | 4 => b 0 ||| b 1 ||| b 2 ||| b 3
  | _ => b 0 ||| b 1 ||| b 2 ||| b 3 ||| b 4 ||| b 5 ||| b 6 ||| b 7

@[inline] def Col.get (c : Col) (i : Nat) : Nat := (c.word i).toNat

@[inline] def pushVal (d : ByteArray) (size v : Nat) : ByteArray :=
  let u := v.toUInt64
  let b (k : UInt64) := (u >>> (8 * k)).toUInt8
  match size with
  | 1 => d.push u.toUInt8
  | 2 => d.push (b 0) |>.push (b 1)
  | 4 => d.push (b 0) |>.push (b 1) |>.push (b 2) |>.push (b 3)
  | _ => d.push (b 0) |>.push (b 1) |>.push (b 2) |>.push (b 3) |>.push (b 4) |>.push (b 5) |>.push (b 6) |>.push (b 7)

structure Rows where
  vars : Array Nat := #[]
  cols : Array Col := #[]
  n : Nat := 1
  deriving Inhabited

def Rows.size (r : Rows) : Nat := r.n * r.cols.foldl (· + ·.size) 0

def Rows.colOf (r : Rows) : Std.HashMap Nat Nat :=
  r.vars.zipIdx.foldl (fun m (v, k) => m.insert v k) {}

@[inline] def ubyte (d : ByteArray) (o : USize) : USize :=
  if h : o.toNat < d.size then (d.uget o h).toUSize else 0

def repeatTo (d : ByteArray) (len : Nat) : ByteArray := Id.run do
  if d.size == 0 then return d
  let mut d := d
  while d.size < len do d := d.copySlice 0 d d.size (min d.size (len - d.size))
  return d

def pushCopies (d : ByteArray) (size v k : Nat) : ByteArray :=
  if k < 16 then Id.run do
    let mut d := d
    for _ in [0:k] do d := pushVal d size v
    return d
  else d.append (repeatTo (pushVal .empty size v) (k * size))

@[specialize] def rangeOf (rd : ByteArray → USize → USize) (step : USize) (d : ByteArray) (o : USize)
    (n i : Nat) (lo hi : USize) : USize × USize :=
  if i < n then let x := rd d o; rangeOf rd step d (o + step) n (i + 1) (min lo x) (max hi x) else (lo, hi)
termination_by n - i

def range64 (c : Col) (n i : Nat) (lo hi : UInt64) : UInt64 × UInt64 :=
  if i < n then let x := c.word i; range64 c n (i + 1) (min lo x) (max hi x) else (lo, hi)
termination_by n - i

def Col.range (c : Col) (n : Nat) : Nat × Nat :=
  if c.size == 8 then let (lo, hi) := range64 c n 0 (c.word 0) (c.word 0); (lo.toNat, hi.toNat)
  else
    let w := (c.word 0).toUSize
    let (lo, hi) := match c.size with
      | 1 => rangeOf ubyte 1 c.data 0 n 0 w w
      | 2 => rangeOf (fun d o => ubyte d o ||| ubyte d (o + 1) <<< 8) 2 c.data 0 n 0 w w
      | 4 => rangeOf (fun d o => ubyte d o ||| ubyte d (o + 1) <<< 8 ||| ubyte d (o + 2) <<< 16 ||| ubyte d (o + 3) <<< 24) 4 c.data 0 n 0 w w
      | _ => (0, 0)
    (lo.toNat, hi.toNat)

def Rows.select (r : Rows) (keep : Array Bool) (cnt : Nat) : Rows := Id.run do
  let mut starts : Array Nat := #[]; let mut stops : Array Nat := #[]
  for i in [0:r.n] do
    if keep[i]! then
      if stops.size > 0 && stops[stops.size - 1]! == i then stops := stops.set! (stops.size - 1) (i + 1)
      else starts := starts.push i; stops := stops.push (i + 1)
  let cols := r.cols.map fun c => Id.run do
    let mut d := ByteArray.emptyWithCapacity (cnt * c.size)
    for k in [0:starts.size] do
      d := c.data.copySlice (starts[k]! * c.size) d d.size ((stops[k]! - starts[k]!) * c.size)
    let (lo, hi) := ({ c with data := d } : Col).range cnt
    return { c with data := d, lo, hi }
  return { r with cols, n := cnt }

/-! ## Terms on rows -/

def arity : Op → Nat
  | .var | .const _ => 0 | .not | .neg | .zext | .sext | .extract _ => 1 | .ite => 3 | _ => 2

def operands (n : Node) : List (Arg × Nat) := [(n.a, wa n), (n.b, wb n), (n.c, 1)].take (arity n.op)

def Tab.topoSize (t : Tab) (es : Array Tm) : Nat × Nat := Id.run do
  let cone := t.cone es
  let mut consts : Std.HashSet (Nat × Nat) := {}; let mut wmax := 0
  for e in es do
    if let .imm v := e.a then consts := consts.insert (e.w, v); wmax := max wmax e.w
  for i in cone do
    let n := t.nodes[i]!; wmax := max wmax n.w
    for (a, w) in operands n do
      if let .imm v := a then consts := consts.insert (w, v); wmax := max wmax w
  return (cone.size + consts.size, wmax)

@[inline] def sxq (v w : Nat) (q : Int) : Int := if w > 0 && v >>> (w - 1) % 2 == 1 then (v : Int) - q else v
@[inline] def toWq (x q : Int) : Nat := if 0 ≤ x && x < q then x.toNat else (x % q).toNat
@[inline] def modP (r p : Nat) : Nat := if r < p then r else r % p

theorem modP_eq (r p : Nat) : modP r p = r % p := by unfold modP; split <;> simp [Nat.mod_eq_of_lt, *]
theorem toWq_eq (x q : Int) : toWq x q = (x % q).toNat := by unfold toWq; split <;> simp_all [Int.emod_eq_of_lt]

@[inline] def applyM (n : Node) (p m : Nat) (pw pa : Int) (x y z : Nat) : Nat :=
  match n.op with
  | .var | .const _ => 0
  | .add => modP (x + y) p
  | .sub => if y ≤ x then modP (x - y) p else modP (x + p - y) p
  | .mul => modP (x * y) p
  | .udiv => if y != 0 then x / y else m | .urem => if y != 0 then x % y else x
  | .sdiv | .srem | .smod => sdivrem n.op x y n.w
  | .neg => modP (p - x) p
  | .and => x &&& y | .or => x ||| y | .xor => x ^^^ y | .not => x ^^^ m
  | .shl => if y < n.w then modP (x <<< y) p else 0
  | .lshr => if y < n.w then x >>> y else 0
  | .ashr => toWq (sxq x n.w pw >>> (min y n.w)) pw
  | .zext => modP x p | .sext => toWq (sxq x n.aw pa) pw
  | .extract lo => modP (x >>> lo) p
  | .concat => modP ((x <<< (n.w - n.aw)) ||| y) p
  | .ite => if z % 2 == 1 then x else y
  | .eq => if x == y then 1 else 0
  | .ult => if x < y then 1 else 0 | .ule => if x ≤ y then 1 else 0
  | .slt => if sxq x n.aw pa < sxq y n.aw pa then 1 else 0
  | .sle => if sxq x n.aw pa ≤ sxq y n.aw pa then 1 else 0

theorem applyM_eq (n : Node) (x y z : Nat) :
    applyM n (2 ^ n.w) (mask n.w) (2 ^ n.w) (2 ^ n.aw) x y z = apply n x y z := by
  rcases n with ⟨op, w, aw, a, b, c⟩
  cases op <;> simp only [applyM, apply, modP_eq, toWq_eq] <;> try rfl
  split
  · generalize 2 ^ w = q; rw [show x + q - y = x - y + q by omega, Nat.add_mod_right]
  · rfl

/-! ### 64-bit word evaluation -/

@[inline] def sx64 (x k : UInt64) : Int64 := (x <<< (64 - k)).toInt64 >>> (64 - k).toInt64

@[inline] def sdivrem64 (op : Op) (x y w m : UInt64) : UInt64 :=
  let (sxb, syb) := ((x >>> (w - 1)) &&& 1, (y >>> (w - 1)) &&& 1)
  let (ax, ay) := (if sxb == 1 then (0 - x) &&& m else x, if syb == 1 then (0 - y) &&& m else y)
  match op with
  | .sdiv => let q := if ay != 0 then ax / ay else m; if sxb != syb then (0 - q) &&& m else q
  | _ =>
    let u := if ay != 0 then ax % ay else ax; let negu := (0 - u) &&& m
    match op with
    | .srem => if sxb == 1 then negu else u
    | _ => if u == 0 || sxb == syb then (if sxb == 1 then negu else u)
      else if sxb == 1 then (negu + y) &&& m else (u + y) &&& m

def fits64 (n : Node) : Bool :=
  let ok (k : Nat) := 1 ≤ k && k ≤ 64
  ok n.w && match n.op with
    | .zext | .sext | .extract _ | .eq | .ult | .ule | .slt | .sle => ok n.aw
    | .concat => ok n.aw && n.aw < n.w | _ => true

inductive Step where
  | col (k : Nat) | imm (v : Nat) | node (n : Node) (p m : Nat) (pw pa : Int) (a b c : Nat) | look (g j : Nat)
  deriving Inhabited

inductive Vals where | nat (a : Array Nat) | pair (hi lo : Array Nat) deriving Inhabited

structure Table where
  cols : Array Nat
  stride : Array Nat
  vals : Array Vals
  idx : Array Nat := #[]
  one : Option Col := none
  count : Array Nat := #[]
  deriving Inhabited

inductive Root where | step (s : Nat) | look (g j : Nat) deriving Inhabited

structure Ev where
  steps : Array Step := #[]
  roots : Array Root := #[]
  fast : Bool := false
  tables : Array Table := #[]

def CHUNK : Nat := 4096

@[inline] def Vals.word (v : Vals) (i : Nat) : UInt64 := match v with
  | .nat a => a[i]!.toUInt64 | .pair hi lo => (hi[i]!.toUInt64 <<< 32) ||| lo[i]!.toUInt64

@[inline] def Vals.nonzero (v : Vals) (i : Nat) : Bool := match v with
  | .nat a => a[i]! != 0 | .pair hi lo => hi[i]! != 0 || lo[i]! != 0

def Vals.size : Vals → Nat | .nat a => a.size | .pair hi _ => hi.size

def Vals.natBuf (old : Vals) (len : Nat) : Array Nat := match old with
  | .nat a => if a.size == len then a else .replicate len 0 | .pair .. => .replicate len 0

def Vals.pairBuf (old : Vals) (len : Nat) : Array Nat × Array Nat := match old with
  | .pair hi lo => if hi.size == len && lo.size == len then (hi, lo) else (.replicate len 0, .replicate len 1)
  | .nat .. => (.replicate len 0, .replicate len 1)

def Vals.nats : Vals → Array Nat | .nat a => a | .pair hi lo => hi.zipWith (fun h l => h <<< 32 ||| l) lo

@[specialize] def mapRows (f : Nat → Nat → Nat → Nat) (x y z : Array Nat) (len : Nat) : Array Nat := Id.run do
  let mut out := Array.mkEmpty len
  for i in [0:len] do out := out.push (f x[i]! y[i]! z[i]!)
  return out

def nodeCol (n : Node) (p m : Nat) (pw pa : Int) (x y z : Array Nat) (len : Nat) : Array Nat :=
  match n.op with
  | .var => mapRows (applyM { n with op := .var } p m pw pa) x y z len
  | .add => mapRows (applyM { n with op := .add } p m pw pa) x y z len
  | .sub => mapRows (applyM { n with op := .sub } p m pw pa) x y z len
  | .mul => mapRows (applyM { n with op := .mul } p m pw pa) x y z len
  | .udiv => mapRows (applyM { n with op := .udiv } p m pw pa) x y z len
  | .urem => mapRows (applyM { n with op := .urem } p m pw pa) x y z len
  | .sdiv => mapRows (applyM { n with op := .sdiv } p m pw pa) x y z len
  | .srem => mapRows (applyM { n with op := .srem } p m pw pa) x y z len
  | .smod => mapRows (applyM { n with op := .smod } p m pw pa) x y z len
  | .neg => mapRows (applyM { n with op := .neg } p m pw pa) x y z len
  | .and => mapRows (applyM { n with op := .and } p m pw pa) x y z len
  | .or => mapRows (applyM { n with op := .or } p m pw pa) x y z len
  | .xor => mapRows (applyM { n with op := .xor } p m pw pa) x y z len
  | .not => mapRows (applyM { n with op := .not } p m pw pa) x y z len
  | .shl => mapRows (applyM { n with op := .shl } p m pw pa) x y z len
  | .lshr => mapRows (applyM { n with op := .lshr } p m pw pa) x y z len
  | .ashr => mapRows (applyM { n with op := .ashr } p m pw pa) x y z len
  | .zext => mapRows (applyM { n with op := .zext } p m pw pa) x y z len
  | .sext => mapRows (applyM { n with op := .sext } p m pw pa) x y z len
  | .concat => mapRows (applyM { n with op := .concat } p m pw pa) x y z len
  | .ite => mapRows (applyM { n with op := .ite } p m pw pa) x y z len
  | .eq => mapRows (applyM { n with op := .eq } p m pw pa) x y z len
  | .ult => mapRows (applyM { n with op := .ult } p m pw pa) x y z len
  | .ule => mapRows (applyM { n with op := .ule } p m pw pa) x y z len
  | .slt => mapRows (applyM { n with op := .slt } p m pw pa) x y z len
  | .sle => mapRows (applyM { n with op := .sle } p m pw pa) x y z len
  | .const v => mapRows (applyM { n with op := .const v } p m pw pa) x y z len
  | .extract lo => mapRows (applyM { n with op := .extract lo } p m pw pa) x y z len

theorem nodeCol_eq (n : Node) (p m : Nat) (pw pa : Int) (x y z : Array Nat) (len : Nat) :
    nodeCol n p m pw pa x y z len = mapRows (applyM n p m pw pa) x y z len := by
  rcases n with ⟨op, w, aw, a, b, c⟩; cases op <;> rfl

@[specialize] def fillNat (f : UInt64 → UInt64 → UInt64 → UInt64) (x y z : Vals) (i : Nat)
    (out : Array Nat) : Array Nat :=
  if h : i < out.size then fillNat f x y z (i + 1) (out.set i (f (x.word i) (y.word i) (z.word i)).toNat h) else out
termination_by out.size - i
decreasing_by simp only [Array.size_set]; omega

@[specialize] def fillPair (f : UInt64 → UInt64 → UInt64 → UInt64) (x y z : Vals) (i : Nat)
    (hi lo : Array Nat) : Vals :=
  if h : i < hi.size ∧ i < lo.size then
    let r := f (x.word i) (y.word i) (z.word i)
    fillPair f x y z (i + 1) (hi.set i (r >>> 32).toNat h.1) (lo.set i (r &&& 0xFFFFFFFF).toNat h.2)
  else .pair hi lo
termination_by hi.size - i
decreasing_by simp only [Array.size_set]; omega

@[specialize] def mapRows64 (f : UInt64 → UInt64 → UInt64 → UInt64) (wide : Bool)
    (x y z : Vals) (len : Nat) (out : Vals) : Vals :=
  if wide then let (hi, lo) := out.pairBuf len; fillPair f x y z 0 hi lo
  else .nat (fillNat f x y z 0 (out.natBuf len))

@[specialize] def readNats (rd : Nat → Nat) (f : Nat → Nat → Nat) (lo i : Nat) (out : Array Nat) : Array Nat :=
  if h : i < out.size then readNats rd f lo (i + 1) (out.set i (f out[i] (rd (lo + i))) h) else out
termination_by out.size - i
decreasing_by simp only [Array.size_set]; omega

@[specialize] def readNatsU (rd : ByteArray → USize → Nat) (step : USize) (f : Nat → Nat → Nat)
    (d : ByteArray) (o : USize) (i : Nat) (out : Array Nat) : Array Nat :=
  if h : i < out.size then readNatsU rd step f d (o + step) (i + 1) (out.set i (f out[i] (rd d o)) h) else out
termination_by out.size - i
decreasing_by simp only [Array.size_set]; omega

@[inline] def Col.mapNats (c : Col) (f : Nat → Nat → Nat) (lo : Nat) (out : Array Nat) : Array Nat :=
  match c.size with
  | 1 => readNatsU (fun d o => (ubyte d o).toNat) 1 f c.data lo.toUSize 0 out
  | 2 => readNatsU (fun d o => (ubyte d o ||| ubyte d (o + 1) <<< 8).toNat) 2 f c.data (2 * lo).toUSize 0 out
  | 4 => readNatsU (fun d o => (ubyte d o ||| ubyte d (o + 1) <<< 8 ||| ubyte d (o + 2) <<< 16 ||| ubyte d (o + 3) <<< 24).toNat) 4 f c.data (4 * lo).toUSize 0 out
  | _ => readNats c.get f lo 0 out

def Col.nats (c : Col) (lo : Nat) (out : Array Nat) : Array Nat := c.mapNats (fun _ x => x) lo out

def Col.pairs (c : Col) (lo i : Nat) (hi los : Array Nat) : Vals :=
  if h : i < hi.size ∧ i < los.size then
    let r := c.word (lo + i)
    c.pairs lo (i + 1) (hi.set i (r >>> 32).toNat h.1) (los.set i (r &&& 0xFFFFFFFF).toNat h.2)
  else .pair hi los
termination_by hi.size - i
decreasing_by simp only [Array.size_set]; omega

def nodeCol64 (n : Node) (x y z : Vals) (len : Nat) (out : Vals) : Vals :=
  let (w, aw, wide) := (n.w.toUInt64, n.aw.toUInt64, n.w == 64)
  let m : UInt64 := if n.w ≥ 64 then 0xFFFFFFFFFFFFFFFF else (1 <<< w) - 1
  let go (f : UInt64 → UInt64 → UInt64 → UInt64) := mapRows64 f wide x y z len out
  match n.op with
  | .var | .const _ => go fun _ _ _ => 0
  | .add => go fun x y _ => (x + y) &&& m | .sub => go fun x y _ => (x - y) &&& m
  | .mul => go fun x y _ => (x * y) &&& m
  | .udiv => go fun x y _ => if y != 0 then x / y else m | .urem => go fun x y _ => if y != 0 then x % y else x
  | .sdiv => go fun x y _ => sdivrem64 .sdiv x y w m | .srem => go fun x y _ => sdivrem64 .srem x y w m
  | .smod => go fun x y _ => sdivrem64 .smod x y w m | .neg => go fun x _ _ => (0 - x) &&& m
  | .and => go fun x y _ => x &&& y | .or => go fun x y _ => x ||| y | .xor => go fun x y _ => x ^^^ y
  | .not => go fun x _ _ => x ^^^ m
  | .shl => go fun x y _ => if y < w then (x <<< y) &&& m else 0
  | .lshr => go fun x y _ => if y < w then x >>> y else 0
  | .ashr => go fun x y _ => (sx64 x w >>> (min (min y w) 63).toInt64).toUInt64 &&& m
  | .zext => go fun x _ _ => x &&& m | .sext => go fun x _ _ => (sx64 x aw).toUInt64 &&& m
  | .extract lo => if lo < 64 then go fun x _ _ => (x >>> lo.toUInt64) &&& m else go fun _ _ _ => 0
  | .concat => go fun x y _ => ((x <<< (w - aw)) ||| y) &&& m
  | .ite => go fun x y z => if z &&& 1 == 1 then x else y
  | .eq => go fun x y _ => if x == y then 1 else 0
  | .ult => go fun x y _ => if x < y then 1 else 0 | .ule => go fun x y _ => if x ≤ y then 1 else 0
  | .slt => go fun x y _ => if sx64 x aw < sx64 y aw then 1 else 0
  | .sle => go fun x y _ => if sx64 x aw ≤ sx64 y aw then 1 else 0

def Table.index (tb : Table) (cols : Array Col) (n : Nat) : Array Nat := Id.run do
  let mut out := .replicate n 0
  for j in [0:tb.cols.size] do
    let c := cols[tb.cols[j]!]!; let (s, lo) := (tb.stride[j]!, c.lo)
    out := c.mapNats (if j == 0 then fun _ x => (x - lo) * s else fun o x => o + (x - lo) * s) 0 out
  return out

def gatherNats (a idx : Array Nat) (lo i : Nat) (out : Array Nat) : Array Nat :=
  if h : i < out.size then gatherNats a idx lo (i + 1) (out.set i a[idx[lo + i]!]! h) else out
termination_by out.size - i
decreasing_by simp only [Array.size_set]; omega

def Table.gather (tb : Table) (j lo len : Nat) (old : Vals) : Vals :=
  match tb.one, tb.vals[j]! with
  | some c, .nat a => .nat (c.mapNats (fun _ x => a[x - c.lo]!) lo (old.natBuf len))
  | some c, .pair hi l => let (h, l') := old.pairBuf len; .pair (c.mapNats (fun _ x => hi[x - c.lo]!) lo h) (c.mapNats (fun _ x => l[x - c.lo]!) lo l')
  | none, .nat a => .nat (gatherNats a tb.idx lo 0 (old.natBuf len))
  | none, .pair hi l => let (h, l') := old.pairBuf len; .pair (gatherNats hi tb.idx lo 0 h) (gatherNats l tb.idx lo 0 l')

def Ev.chunk (ev : Ev) (cols : Array Col) (lo len : Nat) (vals : Array Vals) : Array Vals := Id.run do
  let mut vals := vals
  for j in [0:ev.steps.size] do
    let old := if j < vals.size then vals[j]! else default
    if j < vals.size then vals := vals.set! j default
    let v := match ev.steps[j]! with
      | .col k =>
        let c := cols[k]!
        if ev.fast && c.size == 8 then let (hi, los) := old.pairBuf len; c.pairs lo 0 hi los
        else .nat (c.nats lo (old.natBuf len))
      | .imm v =>
        if old.size == len then old
        else if ev.fast && v >>> 63 != 0 then .pair (.replicate len (v >>> 32)) (.replicate len (v % 2 ^ 32))
        else .nat (.replicate len v)
      | .node n p m pw pa a b c =>
        if ev.fast then nodeCol64 n vals[a]! vals[b]! vals[c]! len old
        else .nat (nodeCol n p m pw pa vals[a]!.nats vals[b]!.nats vals[c]!.nats len)
      | .look g j => ev.tables[g]!.gather j lo len old
    vals := if j < vals.size then vals.set! j v else vals.push v
  return vals

def Vals.append : Vals → Vals → Vals
  | .nat a, .nat b => .nat (a ++ b) | .pair h l, .pair h' l' => .pair (h ++ h') (l ++ l')
  | a, b => .nat (a.nats ++ b.nats)

def Ev.rootVals (ev : Ev) (vals : Array Vals) (lo len : Nat) : Root → Vals
  | .step s => vals[s]! | .look g j => ev.tables[g]!.gather j lo len default

def Ev.all (ev : Ev) (cols : Array Col) (n : Nat) : Array Vals := Id.run do
  let mut out : Array Vals := ev.roots.map fun _ => .nat #[]; let mut vals := #[]
  for k in [0:(n + CHUNK - 1) / CHUNK] do
    let len := min CHUNK (n - k * CHUNK)
    vals := ev.chunk cols (k * CHUNK) len vals
    for j in [0:ev.roots.size] do out := out.modify j (·.append (ev.rootVals vals (k * CHUNK) len ev.roots[j]!))
  return out

def Ev.build (t : Tab) (colOf : Std.HashMap Nat Nat) (es : Array Tm)
    (look : Std.HashMap Nat (Nat × Nat) := {}) (tables : Array Table := #[]) : Ev := Id.run do
  let cone := t.cone es
  let mut need : Std.HashSet Nat := .ofArray (es.filterMap (·.node?))
  for i in cone.reverse do
    let n := t.nodes[i]!
    if need.contains i && n.op != .var && !look.contains i then
      for (a, _) in operands n do if let .node j := a then need := need.insert j
  let used := cone.filter need.contains
  let computed := used.filter fun i => t.nodes[i]!.op != .var && !look.contains i
  let mut imm : Std.HashMap Nat Nat := {}; let mut steps : Array Step := #[]
  let args := computed.foldl (init := es.map (·.a)) fun acc i => acc ++ ((operands t.nodes[i]!).map (·.1)).toArray
  for x in args do
    if let .imm v := x then if !imm.contains v then imm := imm.insert v steps.size; steps := steps.push (.imm v)
  let get (step : Std.HashMap Nat Nat) : Arg → Nat | .imm v => imm.getD v 0 | .node j => step.getD j 0
  let inRange : Arg × Nat → Bool | (.imm v, w) => w ≤ 64 && v >>> w == 0 | _ => true
  let fast := es.all (fun e => inRange (e.a, e.w)) && used.all fun i =>
    let n := t.nodes[i]!
    if n.op == .var || look.contains i then 1 ≤ n.w && n.w ≤ 64 else fits64 n && (operands n).all inRange
  let mut step : Std.HashMap Nat Nat := {}
  let read : Std.HashSet Nat := computed.foldl (init := {}) fun s i =>
    (operands t.nodes[i]!).foldl (fun s (a, _) => match a with | .node j => s.insert j | _ => s) s
  for i in used do
    let n := t.nodes[i]!
    if let some (g, j) := look.get? i then
      if read.contains i then step := step.insert i steps.size; steps := steps.push (.look g j)
      continue
    if fast && n.op == .zext && n.w < 64 then
      if let .node j := n.a then if let some sj := step.get? j then step := step.insert i sj; continue
    let s := if n.op == .var then .col (colOf.getD i 0)
      else if fast then .node n 0 0 0 0 (get step n.a) (get step n.b) (get step n.c)
      else .node n (2 ^ n.w) (mask n.w) (2 ^ n.w) (2 ^ n.aw) (get step n.a) (get step n.b) (get step n.c)
    step := step.insert i steps.size; steps := steps.push s
  let root (e : Tm) : Root := match e.a with
    | .node i => match look.get? i with | some (g, j) => .look g j | none => .step (step.getD i 0)
    | .imm v => .step (imm.getD v 0)
  return { steps, roots := es.map root, fast, tables }

/-! ### Tables -/

def TABLE_RATIO : Nat := 4
def TABLE_MAX : Nat := 1 <<< 20
def TABLES_CAP : Nat := 1 <<< 23

@[inline] def Col.span (c : Col) : Nat := c.hi + 1 - c.lo

def strides (cs : Array Col) : Array Nat :=
  (cs.foldr (fun c (acc, m) => (acc.push m, m * c.span)) (#[], 1)).1.reverse

def Rows.product (r : Rows) (ks : Array Nat) : Rows := Id.run do
  let cs := ks.map (r.cols[·]!); let n := cs.foldl (· * ·.span) 1; let mut cols := #[]
  for (c, st) in cs.zip (strides cs) do
    let mut d := ByteArray.emptyWithCapacity (n * c.size)
    for v in [0:c.span] do d := pushCopies d c.size (c.lo + v) st
    cols := cols.push { c with data := repeatTo d (n * c.size) }
  return { vars := ks.map (r.vars[·]!), cols, n }

structure Tables where
  map : Std.HashMap (Nat × Array (Nat × Nat × Nat)) Vals := {}
  idx : Std.HashMap (Nat × Array Nat) (Array Nat × Array Nat) := {}
  size : Nat := 0

def Tables.insert (c : Tables) (k : Nat × Array (Nat × Nat × Nat)) (v : Vals) : Tables :=
  let c := if c.size + v.size > TABLES_CAP then {} else c
  { c with map := c.map.insert k v, size := c.size + v.size }

def Tables.insertIdx (c : Tables) (k : Nat × Array Nat) (v : Array Nat × Array Nat) : Tables :=
  let sz := v.1.size + v.2.size; let c := if c.size + sz > TABLES_CAP then {} else c
  { c with idx := c.idx.insert k v, size := c.size + sz }

def countIdx (idx : Array Nat) (i : Nat) (count : Array Nat) : Array Nat :=
  if h : i < idx.size then let k := idx[i]; countIdx idx (i + 1) (count.set! k (count[k]! + 1)) else count
termination_by idx.size - i

def Ev.compile (t : Tab) (r : Rows) (es : Array Tm) (ratio := TABLE_RATIO) (id := 0)
    (fuel := r.cols.size) : StateM Tables Ev := do
  let colOf := r.colOf
  let fuel + 1 := fuel | return Ev.build t colOf es
  if ratio == 0 then return Ev.build t colOf es
  let cone := t.cone es
  let mut onTab : Std.HashMap Nat (Array Nat) := {}
  for i in cone do
    if t.nodes[i]!.op != .var then
      let ks := ((t.fv[i]!).map (colOf.getD · 0)).qsort (· < ·)
      let d := ks.foldl (fun d k => d * (r.cols[k]!).span) 1
      if d * ratio ≤ r.n && d ≤ TABLE_MAX then onTab := onTab.insert i ks
  let mut need : Std.HashSet Nat := .ofArray (es.filterMap (·.node?))
  let mut groups : Array (Array Nat × Array Tm) := #[]
  let mut group : Std.HashMap (Array Nat) Nat := {}
  let mut look : Std.HashMap Nat (Nat × Nat) := {}
  for i in cone.reverse do
    if !need.contains i then continue
    let n := t.nodes[i]!
    if let some ks := onTab.get? i then
      let g := group.getD ks groups.size
      if g == groups.size then groups := groups.push (ks, #[]); group := group.insert ks g
      look := look.insert i (g, groups[g]!.2.size)
      groups := groups.modify g fun (ks, ts) => (ks, ts.push ⟨n.w, .node i⟩)
    else if n.op != .var then
      for (a, _) in operands n do if let .node j := a then need := need.insert j
  let mut tables := #[]
  for (ks, ts) in groups do
    let cs := ks.map (r.cols[·]!)
    let key (e : Tm) := (e.node?.getD 0, (ks.zip cs).map fun (k, c) => (r.vars[k]!, c.lo, c.hi))
    let made := ts.map ((← get).map.get? <| key ·)
    let miss := (ts.zip made).filterMap fun (e, v) => if v.isNone then some e else none
    let new ← if miss.isEmpty then pure #[] else do
      let p := r.product ks; pure ((← Ev.compile t p miss ratio 0 fuel).all p.cols p.n)
    for (e, v) in miss.zip new do modify (·.insert (key e) v)
    let mut k := 0; let mut vals := #[]
    for v in made do match v with | some v => vals := vals.push v | none => vals := vals.push new[k]!; k := k + 1
    let (stride, one) := (strides cs, if cs.size == 1 then some cs[0]! else none)
    let tb : Table := { cols := ks, stride, vals, one }
    let index (_ : Unit) := match one with
      | some c => c.mapNats (fun _ x => x - c.lo) 0 (.replicate r.n 0) | none => tb.index r.cols r.n
    let span := cs.foldl (· * ·.span) 1
    let counted := es.all fun e => match e.node? with | some i => (look.get? i).map (·.1) == some tables.size | none => false
    let (idx, count) ← match (← get).idx.get? (id, ks) with
      | some (idx, count) =>
        if counted && count.isEmpty then
          let x := (idx, countIdx (if one.isSome then index () else idx) 0 (.replicate span 0))
          modify (·.insertIdx (id, ks) x); pure x
        else pure (idx, count)
      | none =>
        if one.isSome && (id == 0 || !counted) then pure (#[], #[]) else
        let index := index (); let idx := if one.isSome then #[] else index
        if id == 0 then pure (idx, #[]) else
          let x := (idx, if counted then countIdx index 0 (.replicate span 0) else #[])
          modify (·.insertIdx (id, ks) x); pure x
    tables := tables.push { tb with idx, count }
  return Ev.build t colOf es look tables

def Ev.counted (ev : Ev) : Option Nat := do
  let .look g _ ← ev.roots[0]? | none
  let tb := ev.tables[g]!
  let terms ← ev.roots.mapM fun | .look g' j => if g' == g then some j else none | .step _ => none
  if tb.count.isEmpty then none
  let mut kept := 0
  for x in [0:tb.count.size] do
    if terms.all fun j => (tb.vals[j]!).nonzero x then kept := kept + tb.count[x]!
  return kept

@[specialize] def andRows (nz : Nat → Bool) (lo len i : Nat) (out : Array Bool) : Array Bool :=
  if i < len then andRows nz lo len (i + 1) (if nz i then out else out.set! (lo + i) false) else out
termination_by len - i

def Ev.andRoot (ev : Ev) (vals : Array Vals) (lo len : Nat) (out : Array Bool) : Root → Array Bool
  | .step s => match vals[s]! with
    | .nat a => andRows (fun i => a[i]! != 0) lo len 0 out
    | .pair hi l => andRows (fun i => hi[i]! != 0 || l[i]! != 0) lo len 0 out
  | .look g j =>
    let tb := ev.tables[g]!
    if tb.one.isSome then
      match tb.gather j lo len (.nat #[]) with
      | .nat a => andRows (fun i => a[i]! != 0) lo len 0 out
      | .pair hi l => andRows (fun i => hi[i]! != 0 || l[i]! != 0) lo len 0 out
    else let idx := tb.idx; match tb.vals[j]! with
      | .nat a => andRows (fun i => a[idx[lo + i]!]! != 0) lo len 0 out
      | .pair hi l => andRows (fun i => let x := idx[lo + i]!; hi[x]! != 0 || l[x]! != 0) lo len 0 out

def Ev.keep (ev : Ev) (cols : Array Col) (n : Nat) : Array Bool × Nat := Id.run do
  if let some kept := ev.counted then if kept == 0 || kept == n then return (#[], kept)
  let mut out : Array Bool := .replicate n true; let mut vals := #[]
  for k in [0:(n + CHUNK - 1) / CHUNK] do
    let len := min CHUNK (n - k * CHUNK)
    vals := ev.chunk cols (k * CHUNK) len vals
    for r in ev.roots do out := ev.andRoot vals (k * CHUNK) len out r
  let cnt := out.foldl (fun c b => if b then c + 1 else c) 0
  return (if cnt == 0 || cnt == n then #[] else out, cnt)

/-! ## Conjuncts and bounds -/

def Tab.conjSet (t : Tab) (cs : Array Tm) : Array Tm := Id.run do
  let mut out : Array Tm := #[]; let mut seen : Std.HashSet Tm := {}; let mut stack : Array Tm := #[]
  for c in cs do
    match c.cv? with | some 0 => return #[Tm.ff] | some _ => pure () | none => stack := stack.push c
  stack := stack.reverse
  while !stack.isEmpty do
    let x := stack.back!; stack := stack.pop
    if seen.contains x then continue
    seen := seen.insert x
    let n := t.nodes[x.node?.getD 0]!
    if x.node?.isSome && n.op == .and && n.w == 1 then stack := stack.push ⟨1, n.b⟩ |>.push ⟨1, n.a⟩
    else out := out.push x
  return if out.isEmpty then #[Tm.tt] else out

inductive Kind where | eq | hi | hiLt | lo | loLt deriving BEq, Inhabited

structure Bound where
  kind : Kind
  e : Tm
  scale : Nat := 1
  shift : Nat := 0
  signed : Bool := false
  aw : Nat := 64
  deriving Inhabited

def Tab.matchAffine (t : Tab) (z : Tm) (v hi0 : Nat) : Nat → Option (Nat × Nat)
  | 0 => if z.w == 0 || z.w > 64 then none else if z.a == .node v && hi0 ≤ mask z.w then some (1, 0) else none
  | fuel + 1 =>
    if z.w == 0 || z.w > 64 then none
    else if z.a == .node v then if hi0 ≤ mask z.w then some (1, 0) else none
    else match z.node? with
      | none => none
      | some j =>
        let (n, lim) := (t.nodes[j]!, mask z.w)
        let tryAdd (x y : Arg) : Option (Nat × Nat) := do
          let c' := (← (Tm.mk z.w y).cv?) % 2 ^ z.w
          let (s, sh) ← t.matchAffine ⟨z.w, x⟩ v hi0 fuel
          if s * hi0 + (sh + c') ≤ lim then some (s, sh + c') else none
        let tryMul (x y : Arg) : Option (Nat × Nat) := do
          let c' := (← (Tm.mk z.w y).cv?) % 2 ^ z.w
          if c' == 0 then none else
          let (s, sh) ← t.matchAffine ⟨z.w, x⟩ v hi0 fuel
          if (s * c') * hi0 + (sh * c') ≤ lim then some (s * c', sh * c') else none
        match n.op with
        | .zext => if n.aw ≤ z.w then do let (s, sh) ← t.matchAffine ⟨n.aw, n.a⟩ v hi0 fuel; if s * hi0 + sh ≤ lim then some (s, sh) else none else none
        | .sext => if n.aw > 0 && n.aw ≤ z.w then do
            let (s, sh) ← t.matchAffine ⟨n.aw, n.a⟩ v hi0 fuel
            if s * hi0 + sh < 2 ^ (n.aw - 1) && s * hi0 + sh ≤ lim then some (s, sh) else none else none
        | .add => (tryAdd n.a n.b).orElse fun _ => tryAdd n.b n.a
        | .sub => do
          let c' := (← (Tm.mk z.w n.b).cv?) % 2 ^ z.w
          let (s, sh) ← t.matchAffine ⟨z.w, n.a⟩ v hi0 fuel
          if c' ≤ sh && s * hi0 + (sh - c') ≤ lim then some (s, sh - c') else none
        | .mul => (tryMul n.a n.b).orElse fun _ => tryMul n.b n.a
        | .shl => do
          let k := (← (Tm.mk z.w n.b).cv?) % 2 ^ z.w
          if k < z.w then
            let (s, sh) ← t.matchAffine ⟨z.w, n.a⟩ v hi0 fuel; let f := 2 ^ k
            if (s * f) * hi0 + (sh * f) ≤ lim then some (s * f, sh * f) else none else none
        | _ => none

def Tab.bound (t : Tab) (k : Tm) (v : Nat) (ext : Bool := false) : Option Bound := do
  let n := t.nodes[← k.node?]!
  let (neg, n) ← if n.op == .not then pure (true, t.nodes[← Tm.node? ⟨1, n.a⟩]!) else pure (false, n)
  let isSigned := n.op == .slt || n.op == .sle
  unless n.op == .eq || n.op == .ult || n.op == .ule || (ext && isSigned) do none
  if (neg && n.op == .eq) || (isSigned && (n.aw == 0 || n.aw > 64)) then none
  let (x, y, hi0) : Tm × Tm × Nat := (⟨n.aw, n.a⟩, ⟨n.aw, n.b⟩, t.varHi v)
  let matchV (z : Tm) : Option (Nat × Nat) :=
    if ext then (t.matchAffine z v hi0 8).bind fun (s, sh) =>
      if isSigned && !(s * hi0 + sh < 2 ^ (n.aw - 1)) then none else some (s, sh)
    else if z.a == .node v || (z.node?.any fun j => t.nodes[j]!.op == .zext && t.nodes[j]!.a == .node v) then some (1, 0) else none
  let (hiSide, e, scale, shift) ← match matchV x with
    | some (s, sh) => if !(t.freeVars y).contains v then some (true, y, s, sh) else none
    | none => (matchV y).bind fun (s, sh) => if !(t.freeVars x).contains v then some (false, x, s, sh) else none
  if n.op == .eq then return { kind := .eq, e, scale, shift, signed := false, aw := n.aw }
  let strict := n.op == .ult || n.op == .slt
  let (hiSide, strict) := if neg then (!hiSide, !strict) else (hiSide, strict)
  return { kind := if hiSide then (if strict then .hiLt else .hi) else (if strict then .loLt else .lo),
           e, scale, shift, signed := isSigned, aw := n.aw }

def subset (xs : Array Nat) (s : Std.HashSet Nat) : Bool := xs.all s.contains

def boundRows (es : Array Vals) (kinds : Array Kind) (masks scales shifts signBits : Array UInt64)
    (signeds : Array Bool) (hi0 : UInt64) (n i j : Nat) (lo hi : UInt64) (ok : Bool)
    (los cnts : Array Nat) (anyOk : Bool) (maxSpan : UInt64) : Array Nat × Array Nat × Bool × UInt64 :=
  if i < n then
    if h : j < kinds.size then
      let (e, s, sh) := (es[j]!.word i, scales[j]!, shifts[j]!)
      let isNeg := signeds[j]! && e ≥ signBits[j]!
      let go := boundRows es kinds masks scales shifts signBits signeds hi0 n i (j + 1)
      match kinds[j] with
      | .eq =>
        if e < sh then go lo hi false los cnts anyOk maxSpan else
        let d := e - sh
        if s == 1 then go (max lo d) (min hi d) ok los cnts anyOk maxSpan
        else if d % s != 0 then go lo hi false los cnts anyOk maxSpan
        else let q := d / s; go (max lo q) (min hi q) ok los cnts anyOk maxSpan
      | .hi =>
        if isNeg || e < sh then go lo hi false los cnts anyOk maxSpan
        else go lo (min hi (if s == 1 then e - sh else (e - sh) / s)) ok los cnts anyOk maxSpan
      | .lo =>
        if isNeg || e ≤ sh then go lo hi ok los cnts anyOk maxSpan
        else let d := e - sh; go (max lo (if s == 1 then d else (d - 1) / s + 1)) hi ok los cnts anyOk maxSpan
      | .hiLt =>
        if isNeg || e ≤ sh then go lo hi false los cnts anyOk maxSpan
        else go lo (min hi (if s == 1 then e - sh - 1 else (e - sh - 1) / s)) ok los cnts anyOk maxSpan
      | .loLt =>
        if isNeg || e < sh then go lo hi ok los cnts anyOk maxSpan
        else if s == 1 && sh == 0 && e == masks[j]! then go lo hi false los cnts anyOk maxSpan
        else let q := if s == 1 then e - sh else (e - sh) / s
          if q == UInt64.ofNat 0xFFFFFFFFFFFFFFFF then go lo hi false los cnts anyOk maxSpan
          else go (max lo (q + 1)) hi ok los cnts anyOk maxSpan
    else
      let ok := ok && lo ≤ hi
      boundRows es kinds masks scales shifts signBits signeds hi0 n (i + 1) 0 0 hi0 true
        (los.push lo.toNat) (cnts.push (if ok then (hi - lo).toNat + 1 else 0)) (anyOk || ok)
        (if ok then max maxSpan (hi - lo) else maxSpan)
  else (los, cnts, anyOk, maxSpan)
termination_by (n - i, kinds.size - j)

structure Range where
  lo : Array Nat
  cnt : Array Nat
  anyOk : Bool
  maxSpan : Nat
  used : Array Tm
  work : Nat

def Tab.bounds (t : Tab) (v : Nat) (ks : Array Tm) (r : Rows) (keys : Std.HashSet Nat)
    (check := false) (id := 0) (ext := false) : StateM Tables (Option Range) := do
  let hi0 := t.varHi v
  let mut used := #[]; let mut es := #[]; let mut kinds := #[]
  let mut scales : Array UInt64 := #[]; let mut shifts : Array UInt64 := #[]
  let mut signeds : Array Bool := #[]; let mut signBits : Array UInt64 := #[]
  for k in ks do
    if let some b := t.bound k v ext then
      if subset (t.freeVars b.e) keys then
        used := used.push k; kinds := kinds.push b.kind; es := es.push b.e
        scales := scales.push b.scale.toUInt64; shifts := shifts.push b.shift.toUInt64
        signeds := signeds.push b.signed
        signBits := signBits.push (if b.signed then (1 : UInt64) <<< (b.aw - 1).toUInt64 else 0)
  if (t.nodes[v]!).w > 64 then return none
  if es.isEmpty then
    return some { lo := .replicate r.n 0, cnt := .replicate r.n (hi0 + 1), anyOk := r.n > 0,
                  maxSpan := if r.n > 0 then hi0 else 0, used, work := 0 }
  let (size, wmax) := t.topoSize es
  if wmax > 64 then return none
  let masks := es.map (mask ·.w |>.toUInt64)
  let ranges (ev : Ev) := Id.run do
    let mut acc := (Array.mkEmpty r.n, Array.mkEmpty r.n, false, 0); let mut vals := #[]
    for k in [0:(r.n + CHUNK - 1) / CHUNK] do
      let (len, (los, cnts, anyOk, maxSpan)) := (min CHUNK (r.n - k * CHUNK), acc)
      vals := ev.chunk r.cols (k * CHUNK) len vals
      acc := boundRows (ev.roots.map (ev.rootVals vals (k * CHUNK) len)) kinds masks scales shifts
        signBits signeds hi0.toUInt64 len 0 0 0 hi0.toUInt64 true los cnts anyOk maxSpan
    return acc
  let acc := ranges (← Ev.compile t r es (if check then 1 else TABLE_RATIO) id)
  let acc := if check && acc != ranges (Ev.build t r.colOf es) then
      panic! "tool bug, please report: the bounds of a join differ on tables and on rows" else acc
  let (lo, cnt, anyOk, maxSpan) := acc
  return some { lo, cnt, anyOk, maxSpan := maxSpan.toNat, used, work := ROW_WORK * r.n * size }

/-! ## Joins -/

inductive Ext where | rows (r : Rows) (work : Nat) | fail (work : Nat) | unbounded

def Tab.filter (t : Tab) (r : Rows) (ks : Array Tm) (budget : Nat) (check := false) (id := 0) :
    StateM Tables (Option (Option (Rows × Nat))) := do
  let (cnt, wmax) := t.topoSize ks; let work := ROW_WORK * r.n * cnt
  if work > budget then return none
  let emptyR : Rows := { r with cols := r.cols.map ({ · with data := .empty }), n := 0 }
  if ks.any (·.cv? == some 0) then return some (some (emptyR, work))
  if wmax > 64 then return some none
  let (keep, kept) := (← Ev.compile t r ks (if check then 1 else TABLE_RATIO) id).keep r.cols r.n
  let kept := if check && (keep, kept) != (Ev.build t r.colOf ks).keep r.cols r.n then
      panic! "tool bug, please report: a join's rows differ on tables and on rows" else kept
  if kept == r.n then return some (some (r, work))
  if kept == 0 then return some (some (emptyR, work))
  return some (some (r.select keep kept, work))

def Tab.extend (t : Tab) (rows : Rows) (todo : Array Tm) (check := false) (id := 0)
    (ext := false) : StateM Tables Ext := do
  let mut r := rows; let mut id := id; let mut todo := todo
  let mut keys : Std.HashSet Nat := Std.HashSet.ofArray r.vars
  let mut fvs : Std.HashSet Nat := {}
  for k in todo do for v in t.freeVars k do fvs := fvs.insert v
  let mut new := (fvs.toArray.filter (!keys.contains ·)).qsort fun a b =>
    t.varName a < t.varName b || (t.varName a == t.varName b && a < b)
  for v in new do
    if t.varHi v + 1 ≥ ENUM_LIMIT && !todo.any (fun k => (t.bound k v ext).any fun b =>
        b.kind == .eq || b.kind == .hi || b.kind == .hiLt) then return .unbounded
  let budget := ROW_WORK * ENUM_LIMIT; let mut work := 0
  repeat
    let ready := todo.filter fun k => subset (t.freeVars k) keys
    if !ready.isEmpty then
      todo := todo.filter fun k => !subset (t.freeVars k) keys
      match ← t.filter r ready (budget - work) check id with
      | some (some (r', w)) => r := r'; id := 0; work := work + w
      | _ => return .fail work
    if new.isEmpty then return .rows r work
    let mut best : Option ((Bool × Bool × Nat) × Nat × Range) := none
    for v in new do
      let some b ← t.bounds v todo r keys check id ext | return .fail work
      work := work + b.work
      if work > budget then return .fail work
      if b.anyOk && b.maxSpan ≥ ENUM_LIMIT then continue
      let (total, rest) := (b.cnt.foldl (· + ·) 0, todo.filter (!b.used.contains ·))
      let later := b.maxSpan > 0 && rest.any fun k => (t.bound k v ext).any (·.kind == .eq)
      let known := keys.insert v
      let key := (later, !rest.any fun k => subset (t.freeVars k) known, total)
      let better := match best with
        | none => true
        | some (k, _, _) => (!key.1 && k.1) || (key.1 == k.1 && ((!key.2.1 && k.2.1) || (key.2.1 == k.2.1 && key.2.2 < k.2.2)))
      if better then best := some (key, v, b)
    let some ((_, _, total), v, b) := best | return .fail work
    todo := todo.filter (!b.used.contains ·)
    let size := itemSize (t.nodes[v]!).w
    let row := r.cols.foldl (· + ·.size) 0 + size
    if work + ROW_WORK * total * (t.topoSize todo).1 > budget || total * row > ROWS_CAP then return .fail work
    let mut cols := #[]
    for c in r.cols do
      let mut d := ByteArray.emptyWithCapacity (total * c.size)
      for i in [0:r.n] do d := pushCopies d c.size (c.get i) b.cnt[i]!
      cols := cols.push { c with data := d }
    let mut d := ByteArray.emptyWithCapacity (total * size); let mut vlo := t.varHi v; let mut vhi := 0
    for i in [0:r.n] do
      let (lo, cnt) := (b.lo[i]!, b.cnt[i]!)
      if cnt > 0 then vlo := min vlo lo; vhi := max vhi (lo + cnt - 1)
      for k in [0:cnt] do d := pushVal d size (lo + k)
    id := 0
    r := { vars := r.vars.push v, cols := cols.push { size, data := d, lo := min vlo vhi, hi := vhi }, n := total }
    keys := keys.insert v; new := new.filter (· != v)
  return .fail work

/-! ## The solver -/

inductive Result where | sat | unsat | unknown deriving BEq, Repr, Inhabited
inductive Level where | none | fail | rows (r : Rows) (id : Nat) deriving Inhabited

def MEMO_CAP : Nat := ROWS_CAP
def MEMO_ENTRIES : Nat := 1 <<< 14
def SAT_CACHE_CAP : Nat := 4096
def SOLVER_MODEL_POOL_CAP : Nat := 64
def UNSAT_CACHE_CAP : Nat := 256
def UNSAT_SUBSET_MAX_LEN : Nat := 8

abbrev Model := Std.HashMap Nat Nat

private def argLt : Arg → Arg → Bool
  | .imm x, .imm y => x < y | .imm _, .node _ => true
  | .node _, .imm _ => false | .node x, .node y => x < y

def tmLt (a b : Tm) : Bool := if a.w != b.w then a.w < b.w else argLt a.a b.a
def Tab.canonKey (t : Tab) (cs : Array Tm) : Array Tm := (t.conjSet cs).qsort tmLt

private def isSortedSubsetAux (sub sup : Array Tm) (i j : Nat) : Bool :=
  if hi : i < sub.size then
    if hj : j < sup.size then
      let (a, b) := (sub[i], sup[j])
      if a == b then isSortedSubsetAux sub sup (i + 1) (j + 1)
      else if tmLt b a then isSortedSubsetAux sub sup i (j + 1)
      else false
    else false
  else true
termination_by (sub.size - i) + (sup.size - j)

def isSortedSubset (sub sup : Array Tm) : Bool :=
  if sub.size > sup.size then false else isSortedSubsetAux sub sup 0 0

private theorem isSortedSubsetAux_sound (sub sup : Array Tm) (i j : Nat)
    (h : isSortedSubsetAux sub sup i j = true) :
    ∀ k (hk : k < sub.size), i ≤ k → ∃ l, ∃ (_ : l < sup.size), (sub[k] == sup[l]) = true := by
  unfold isSortedSubsetAux at h
  split at h
  · split at h
    · dsimp only at h; split at h
      · intro k hk hik
        if hki : k = i then subst hki; exact ⟨j, ‹_›, ‹_›⟩
        else exact isSortedSubsetAux_sound sub sup (i + 1) (j + 1) h k hk (by omega)
      · split at h
        · exact isSortedSubsetAux_sound sub sup i (j + 1) h
        · cases h
    · cases h
  · intro k hk hik; omega
termination_by (sub.size - i) + (sup.size - j)

theorem isSortedSubset_sound (sub sup : Array Tm) (h : isSortedSubset sub sup = true) :
    ∀ k (hk : k < sub.size), ∃ l, ∃ (_ : l < sup.size), (sub[k] == sup[l]) = true := by
  unfold isSortedSubset at h; split at h
  · cases h
  · intro k hk; exact isSortedSubsetAux_sound sub sup 0 0 h k hk (Nat.zero_le k)

structure AlphaKey where
  nodes : Array Node
  roots : Array (Nat × Arg)
  deriving BEq, Hashable, Inhabited, Repr

private def opRank : Op → Nat × Nat
  | .var => (0, 0) | .const v => (1, v) | .add => (2, 0) | .sub => (3, 0) | .mul => (4, 0)
  | .udiv => (5, 0) | .urem => (6, 0) | .sdiv => (7, 0) | .srem => (8, 0) | .smod => (9, 0)
  | .neg => (10, 0) | .and => (11, 0) | .or => (12, 0) | .xor => (13, 0) | .not => (14, 0)
  | .shl => (15, 0) | .lshr => (16, 0) | .ashr => (17, 0) | .zext => (18, 0) | .sext => (19, 0)
  | .extract lo => (20, lo) | .concat => (21, 0) | .ite => (22, 0) | .eq => (23, 0)
  | .ult => (24, 0) | .ule => (25, 0) | .slt => (26, 0) | .sle => (27, 0)

private def nodeLt (a b : Node) : Bool :=
  let ((ra1, ra2), (rb1, rb2)) := (opRank a.op, opRank b.op)
  if ra1 != rb1 then ra1 < rb1 else if ra2 != rb2 then ra2 < rb2
  else if a.w != b.w then a.w < b.w else if a.aw != b.aw then a.aw < b.aw
  else if a.a != b.a then argLt a.a b.a else if a.b != b.b then argLt a.b b.b else argLt a.c b.c

private def alphaKeyLt (a b : AlphaKey) : Bool := Id.run do
  if a.nodes.size != b.nodes.size then return a.nodes.size < b.nodes.size
  for i in [0:a.nodes.size] do if a.nodes[i]! != b.nodes[i]! then return nodeLt a.nodes[i]! b.nodes[i]!
  if a.roots.size != b.roots.size then return a.roots.size < b.roots.size
  for i in [0:a.roots.size] do
    let ((wa, aa), (wb, ab)) := (a.roots[i]!, b.roots[i]!)
    if wa != wb then return wa < wb
    if aa != ab then return argLt aa ab
  return false

private structure AlphaState where
  nodes : Array Node := #[]
  nodeMap : Std.HashMap Nat Nat := {}
  varOrder : Array Nat := #[]
  ok : Bool := true

private def alphaVisit (t : Tab) (i : Nat) (st : AlphaState) : Arg × AlphaState :=
  match st.nodeMap.get? i with
  | some ci => (.node ci, st)
  | none =>
    if hi : i < t.nodes.size then
      let n := t.nodes[i]
      if n.op == .var then
        let ci := st.nodes.size
        (.node ci, { nodes := st.nodes.push { op := .var, w := n.w, a := .imm st.varOrder.size },
                     nodeMap := st.nodeMap.insert i ci, varOrder := st.varOrder.push i, ok := st.ok })
      else
        let ar := arity n.op
        let visitArg (need : Bool) (a : Arg) (st : AlphaState) : Arg × AlphaState :=
          if !need then (.imm 0, st) else match a with
            | .imm v => (.imm v, st)
            | .node j => if _hj : j < i then alphaVisit t j st else (.imm 0, { st with ok := false })
        let (ca, st) := visitArg (ar ≥ 1) n.a st
        let (cb, st) := visitArg (ar ≥ 2) n.b st
        let (cc, st) := visitArg (ar ≥ 3) n.c st
        let ci := st.nodes.size
        (.node ci, { st with nodes := st.nodes.push { op := n.op, w := n.w, aw := n.aw, a := ca, b := cb, c := cc },
                             nodeMap := st.nodeMap.insert i ci })
    else (.imm 0, { st with ok := false })
termination_by i

private def alphaVisitTm (t : Tab) (c : Tm) (st : AlphaState) : (Nat × Arg) × AlphaState :=
  match c.a with | .imm v => ((c.w, .imm v), st) | .node i => let (ca, st) := alphaVisit t i st; ((c.w, ca), st)

def Tab.alphaCanonKey (t : Tab) (cs : Array Tm) : Option (AlphaKey × Array Nat) := Id.run do
  let flat := t.canonKey cs
  let mut tagged : Array (Tm × AlphaKey × Nat) := Array.mkEmpty flat.size
  for c in flat do
    let (r, st) := alphaVisitTm t c {}
    if !st.ok then return none
    tagged := tagged.push (c, { nodes := st.nodes, roots := #[r] }, st.varOrder.size)
  let sorted := tagged.qsort fun (c1, k1, v1) (c2, k2, v2) =>
    if v1 != v2 then v1 > v2 else if k1 != k2 then alphaKeyLt k1 k2 else tmLt c1 c2
  let mut st : AlphaState := {}; let mut roots : Array (Nat × Arg) := Array.mkEmpty sorted.size
  for (c, _, _) in sorted do let (r, st') := alphaVisitTm t c st; st := st'; roots := roots.push r
  if !st.ok then return none
  return some ({ nodes := st.nodes, roots }, st.varOrder)

def extractCanonModel (varOrder : Array Nat) (m : Model) : Array Nat := varOrder.map (m.getD · 0)

def remapCanonModel (varOrder : Array Nat) (canonVals : Array Nat) : Model :=
  (varOrder.zip canonVals).foldl (fun m (v, x) => m.insert v x) {}

def Tab.restrictModel (t : Tab) (cs : Array Tm) (m : Model) : Model := Id.run do
  let mut out : Model := {}
  for c in cs do for v in t.freeVars c do if let some val := m.get? v then out := out.insert v val
  return out

structure Solver where
  opts : Opts
  conflicts : Nat := CONFLICTS
  cs : Array Tm := #[]
  rows : Array Level := #[.rows {} 0]
  tried : Std.HashMap Tm (Rows × Nat) := {}
  memo : Std.HashMap (Nat × Array Tm) (Ext × Nat) := {}
  memoSize : Nat := 0
  ids : Nat := 1
  tables : Tables := {}
  checkTables : Bool := false
  extBounds : Bool := true
  useSatCache : Bool := true
  satCache : Std.HashMap (Array Tm) (Result × Model) := {}
  alphaSatCache : Std.HashMap AlphaKey (Result × Array Nat) := {}
  modelPool : Array Model := #[]
  modelPoolNext : Nat := 0
  unsatCache : Array (Array Tm) := #[]
  unsatCacheNext : Nat := 0
  satCacheHits : Nat := 0
  alphaCacheHits : Nat := 0
  modelPoolHits : Nat := 0
  unsatCacheHits : Nat := 0
  kept : Nat := 0
  work : Nat := 0
  enumerated : Nat := 0
  symbcheck : Nat := 0
  symbWork : Nat := 0

def Solver.push (s : Solver) (c : Tm) : Solver :=
  let r := s.tried.get? c; let s := { s with tried := {}, cs := s.cs.push c }
  match r with
  | some (r, id) =>
    if s.kept + r.size ≤ ROWS_CAP then { s with kept := s.kept + r.size, rows := s.rows.push (.rows r id) }
    else { s with rows := s.rows.push .none }
  | none => { s with rows := s.rows.push .none }

def Solver.pop (s : Solver) (k : Nat := 1) : Solver := Id.run do
  let mut s := { s with tried := {} }
  for _ in [0:k] do
    let kept := match s.rows.back! with | .rows r _ => s.kept - r.size | _ => s.kept
    s := { s with cs := s.cs.pop, rows := s.rows.pop, kept }
  return s

def Solver.extend (s : Solver) (t : Tab) (r : Rows) (id : Nat) (todo : Array Tm) : Ext × Nat × Solver :=
  match s.memo.get? (id, todo) with
  | some (e, i) => (e, i, s)
  | none =>
    let (e, tables) := (t.extend r todo s.checkTables id s.extBounds).run s.tables
    let s := { s with tables }
    let size := match e with | .rows r _ => r.size | _ => 0
    let s := if s.memoSize + size > MEMO_CAP || s.memo.size ≥ MEMO_ENTRIES then { s with memo := {}, memoSize := 0 } else s
    let s := if size ≤ MEMO_CAP then { s with memo := s.memo.insert (id, todo) (e, s.ids), memoSize := s.memoSize + size } else s
    (e, s.ids, { s with ids := s.ids + 1 })

def Solver.levelRows (s : Solver) (t : Tab) (i : Nat) : Option (Rows × Nat) × Solver := Id.run do
  match s.rows[i]! with | .rows r id => return (some (r, id), s) | .fail => return (none, s) | .none => pure ()
  let mut j := i - 1
  while j > 0 && s.rows[j]! matches .none do j := j - 1
  match s.rows[j]! with
  | .rows rj idj =>
    match s.extend t rj idj (t.conjSet (s.cs.extract j i)) with
    | (.unbounded, _, s) => return (none, s)
    | (.fail w, _, s) => return (none, { s with work := s.work + w, rows := s.rows.set! i .fail })
    | (.rows r w, id, s) =>
      let s := { s with work := s.work + w }
      if s.kept + r.size ≤ ROWS_CAP then return (some (r, id), { s with kept := s.kept + r.size, rows := s.rows.set! i (.rows r id) })
      return (some (r, id), s)
  | _ => return (none, { s with rows := s.rows.set! i .fail })

private def buildVarToCs (t : Tab) (cs : Array Tm) : Std.HashMap Nat (Array Nat) := Id.run do
  let mut varToCs : Std.HashMap Nat (Array Nat) := {}
  for i in [0:cs.size] do for v in t.freeVars cs[i]! do varToCs := varToCs.insert v ((varToCs.getD v #[]).push i)
  return varToCs

def Tab.independentComponents (t : Tab) (cs : Array Tm) : Option (Array (Array Tm)) := Id.run do
  let mut active : Array (Tm × Array Nat) := #[]
  for c in cs do
    let fvs := t.freeVars c
    if fvs.isEmpty then do if t.value (fun _ => 0) c == 0 then return none
    else active := active.push (c, fvs)
  let n := active.size
  if n ≤ 1 then return some (if n == 0 then #[] else #[#[active[0]!.1]])
  let varToCs := buildVarToCs t (active.map (·.1))
  let mut visited : Array Bool := Array.replicate n false; let mut comps : Array (Array Tm) := #[]
  for start in [0:n] do
    if !visited[start]! then
      let mut queue := #[start]; visited := visited.set! start true; let mut head := 0; let mut comp := #[]
      while head < queue.size do
        let (c, fvs) := active[queue[head]!]!; head := head + 1; comp := comp.push c
        for v in fvs do for nb in varToCs.getD v #[] do
          if !visited[nb]! then visited := visited.set! nb true; queue := queue.push nb
      comps := comps.push (t.canonKey comp)
  return some comps

def Tab.sliceIndependent (t : Tab) (cs : Array Tm) (target : Tm) : Array Tm := Id.run do
  let (targetConjs, csConjs) := (t.canonKey #[target], t.canonKey cs)
  for c in targetConjs ++ csConjs do
    if (t.freeVars c).isEmpty && t.value (fun _ => 0) c == 0 then return #[c]
  let mut varQueue : Array Nat := #[]; let mut seenVars : Std.HashSet Nat := {}
  for c in targetConjs do for v in t.freeVars c do
    if !seenVars.contains v then seenVars := seenVars.insert v; varQueue := varQueue.push v
  if varQueue.isEmpty then return targetConjs
  let varToCs := buildVarToCs t csConjs
  let mut seenCs : Array Bool := Array.replicate csConjs.size false; let mut out := targetConjs; let mut head := 0
  while head < varQueue.size do
    let v := varQueue[head]!; head := head + 1
    for idx in varToCs.getD v #[] do
      if !seenCs[idx]! then
        seenCs := seenCs.set! idx true; let c := csConjs[idx]!; out := out.push c
        for w in t.freeVars c do if !seenVars.contains w then seenVars := seenVars.insert w; varQueue := varQueue.push w
  return t.canonKey out

private def ringPush {α : Type} (cap : Nat) (buf : Array α) (next : Nat) (x : α) : Array α × Nat :=
  if buf.size < cap then (buf.push x, next)
  else let idx := next % cap; (buf.set! idx x, (idx + 1) % cap)

def Solver.insertSatCache (s : Solver) (key : Array Tm) (res : Result) (m : Model) : Solver :=
  { s with satCache := (if s.satCache.size ≥ SAT_CACHE_CAP then {} else s.satCache).insert key (res, m) }

def Solver.insertAlphaCache (s : Solver) (key : AlphaKey) (res : Result) (canonVals : Array Nat) : Solver :=
  { s with alphaSatCache := (if s.alphaSatCache.size ≥ SAT_CACHE_CAP then {} else s.alphaSatCache).insert key (res, canonVals) }

def Solver.recordModel (s : Solver) (m : Model) : Solver :=
  if m.isEmpty then s else
  let (modelPool, modelPoolNext) := ringPush SOLVER_MODEL_POOL_CAP s.modelPool s.modelPoolNext m
  { s with modelPool, modelPoolNext }

def Solver.tryModelPool (s : Solver) (t : Tab) (cs : Array Tm) : Option Model := Id.run do
  let n := s.modelPool.size
  for off in [0:n] do
    let m := s.modelPool[(s.modelPoolNext + n - 1 - off) % n]!
    if cs.all (t.value (m.getD · 0) · == 1) then return some m
  return none

def Solver.recordUnsat (s : Solver) (sub : Array Tm) : Solver :=
  if sub.isEmpty || sub.size > UNSAT_SUBSET_MAX_LEN || s.unsatCache.any (· == sub) then s else
  let (unsatCache, unsatCacheNext) := ringPush UNSAT_CACHE_CAP s.unsatCache s.unsatCacheNext sub
  { s with unsatCache, unsatCacheNext }

def Solver.hasUnsatSubset (s : Solver) (flat : Array Tm) : Bool :=
  s.unsatCache.any fun sub => !sub.isEmpty && isSortedSubset sub flat

private def Solver.lookupCache (s : Solver) (t : Tab) (cs key : Array Tm) : Option (Result × Model × Solver) := do
  if let some (res, m) := s.satCache.get? key then
    if res == .unsat then return (.unsat, {}, { s with satCacheHits := s.satCacheHits + 1 })
    else if res == .sat && cs.all (t.value (m.getD · 0) · == 1) then return (.sat, m, { s with satCacheHits := s.satCacheHits + 1 })
  if s.hasUnsatSubset key then
    return (.unsat, {}, { s with satCacheHits := s.satCacheHits + 1, unsatCacheHits := s.unsatCacheHits + 1 })
  if let some (akey, varOrder) := t.alphaCanonKey key then
    if let some (res, canonVals) := s.alphaSatCache.get? akey then
      if res == .unsat then
        let s := (s.insertSatCache key .unsat {}).recordUnsat key
        return (.unsat, {}, { s with satCacheHits := s.satCacheHits + 1, alphaCacheHits := s.alphaCacheHits + 1 })
      else if res == .sat then
        let m := remapCanonModel varOrder canonVals
        if cs.all (t.value (m.getD · 0) · == 1) then
          let s := (s.insertSatCache key .sat m).recordModel m
          return (.sat, m, { s with satCacheHits := s.satCacheHits + 1, alphaCacheHits := s.alphaCacheHits + 1 })
  none

private def Solver.cacheResult (s : Solver) (t : Tab) (key : Array Tm) (res : Result) (m : Model)
    (record : Bool := true) : Solver :=
  let s := s.insertSatCache key res m
  let s := match t.alphaCanonKey key with
    | some (akey, varOrder) => s.insertAlphaCache akey res (if res == .sat then extractCanonModel varOrder m else #[])
    | none => s
  if !record then s else if res == .sat then s.recordModel m else if res == .unsat then s.recordUnsat key else s

private def Solver.solveRaw (s : Solver) (t : Tab) (cs : Array Tm) (cacheKey? : Option (Array Tm)) :
    IO (Result × Model × Solver) := do
  if let some key := cacheKey? then
    if let some hit := s.lookupCache t cs key then return hit
    if let some mRaw := s.tryModelPool t cs then
      let m := t.restrictModel cs mRaw
      if cs.all (t.value (m.getD · 0) · == 1) then
        return (.sat, m, { s.cacheResult t key .sat m false with modelPoolHits := s.modelPoolHits + 1 })
  let (p, ins) := t.query cs
  let ans ← AIRLean.Symb.solve { s.opts with conflicts := some s.conflicts } p
  let w := QUERY_WORK + CLAUSE_WORK * ans.clauses
  let s := { s with symbcheck := s.symbcheck + 1, work := s.work + w, symbWork := s.symbWork + w }
  let store (res : Result) (m : Model) : Solver := match cacheKey? with | some key => s.cacheResult t key res m true | none => s
  match ans with
  | .valid .. => return (.unsat, {}, store .unsat {})
  | .invalid model _ =>
    let node : Std.HashMap Nat Nat := Std.HashMap.ofList ins.toList
    let m : Model := model.foldl (fun m (k, v) => m.insert (node.getD k 0) v) {}
    unless cs.all (t.value (m.getD · 0) · == 1) do
      throw (IO.userError s!"tool bug, please report: symbcheck's model does not satisfy the query")
    return (.sat, m, store .sat m)
  | .unknown .. => let w := CONFLICT_WORK * s.conflicts; return (.unknown, {}, { s with work := s.work + w, symbWork := s.symbWork + w })
  | .error e => throw (IO.userError s!"tool bug, please report: symbcheck rejects a query of the symbolic engine: {e}")

def Solver.solve (s : Solver) (t : Tab) (cs : Array Tm) : IO (Result × Model × Solver) := do
  if !s.useSatCache then return ← s.solveRaw t cs none
  let flat := t.canonKey cs
  if let some hit := s.lookupCache t cs flat then return hit
  match t.independentComponents flat with
  | none => return (.unsat, {}, (s.insertSatCache flat .unsat {}).recordUnsat flat)
  | some comps =>
    if comps.isEmpty then return (.sat, {}, s)
    if comps.size == 1 then
      let (res, m, s) ← s.solveRaw t comps[0]! (some comps[0]!)
      if comps[0]! != flat && (res == .sat || res == .unsat) then return (res, m, s.cacheResult t flat res m false)
      return (res, m, s)
    let mut s := s; let mut merged : Model := {}
    for comp in comps do
      let (res, m, s') ← s.solveRaw t comp (some comp); s := s'
      match res with
      | .unsat => return (.unsat, {}, (s.insertSatCache flat .unsat {}).recordUnsat comp)
      | .unknown => return (.unknown, {}, s)
      | .sat => for (k, v) in m.toList do merged := merged.insert k v
    unless cs.all (t.value (merged.getD · 0) · == 1) do
      throw (IO.userError s!"tool bug, please report: sliced symbcheck model does not satisfy the query")
    return (.sat, merged, s.cacheResult t flat .sat merged true)

def Solver.check (s : Solver) (t : Tab) (extra : Option Tm := none) : IO (Result × Model × Solver) := do
  let (rows?, s0) := s.levelRows t (s.rows.size - 1); let mut s := s0
  if let some (rows, id) := rows? then
    let mut res := some rows
    if let some x := extra then
      let (e, id', s') := s.extend t rows id (t.conjSet #[x]); s := s'
      match e with
      | .unbounded => res := none
      | .fail w => s := { s with work := s.work + w }; res := none
      | .rows r w =>
        s := { s with work := s.work + w }
        if s.tried.size < 2 && r.size ≤ ROWS_CAP >>> 4 then s := { s with tried := s.tried.insert x (r, id') }
        res := some r
    if let some r := res then
      s := { s with enumerated := s.enumerated + 1 }
      if r.n == 0 then return (.unsat, {}, s)
      let m : Model := (r.vars.zip r.cols).foldl (fun m (v, c) => m.insert v (c.get 0)) {}
      if s.useSatCache then s := s.recordModel m
      return (.sat, m, s)
  if s.useSatCache then
    if let some x := extra then
      if !s.cs.isEmpty then
        let allCs := s.cs.push x; let flat := t.canonKey allCs; let slice := t.sliceIndependent s.cs x
        if !slice.isEmpty && slice.size < flat.size then
          let (resS, mS, s') ← s.solve t slice
          match resS with
          | .unsat => return (.unsat, {}, (s'.insertSatCache flat .unsat {}).recordUnsat slice)
          | .unknown => return (.unknown, {}, s')
          | .sat =>
            let rest := flat.filter fun c => !isSortedSubset #[c] slice
            if rest.isEmpty then return (.sat, mS, s')
            let (resR, mR, s'') ← s'.solve t rest
            match resR with
            | .unsat => return (.unsat, {}, (s''.insertSatCache flat .unsat {}).recordUnsat rest)
            | .unknown => return (.unknown, {}, s'')
            | .sat =>
              let mut merged := mS
              for (k, v) in mR.toList do merged := merged.insert k v
              unless allCs.all (t.value (merged.getD · 0) · == 1) do
                throw (IO.userError s!"tool bug, please report: sliced check model does not satisfy the query")
              return (.sat, merged, s''.cacheResult t flat .sat merged true)
  s.solve t (s.cs ++ extra.toArray)

end AIRLean.Symb.Search
