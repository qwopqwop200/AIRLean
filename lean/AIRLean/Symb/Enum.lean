import AIRLean.Symb.Term
import AIRLean.Symb.Solve

/-!
# Satisfiability of the search's queries (stage C)

A port of `airlean/symb/solver.py`: a query is the path condition (a stack of Booleans, `push`,
`pop`) and one more Boolean (`check`), decided one of two ways, both exact:

* **Enumeration.** The rows of input values that satisfy the stack are kept per level (a level
  queried, or pushed with the rows of a query on it): `extend` joins them with the values of the
  inputs a level's constraints add and keeps the rows where the constraints hold. An input
  ranges, per row, over the values its conjuncts `v == e`, `v <= e`, `v < e` (and their
  mirrors) allow when `e` reads only inputs already joined, else over `0 .. Tab.varHi`. While a
  join evaluates at most `ENUM_LIMIT` rows times nodes this decides the query; a model is the
  first row.
* **symbcheck** (`Symb.solve`, in this process; CaDiCaL is a subprocess) for the rest, under a
  conflict limit: `unsat` rests on Lean's LRAT check, a model is evaluated here again
  (`Tab.value`) before it is used.

The decisions (what is enumerated, the join order, the rows and so the model) and the work
counted are Python's: `ROW_WORK` per row and node evaluated, where the nodes are those of
`bv.topo` (Python's constants are nodes: here the distinct immediates among the operands), and
per symbcheck query `QUERY_WORK` plus `CLAUSE_WORK` per clause of its CNF, plus
`CONFLICT_WORK` per conflict allowed when the limit stopped it. Rows are counted in the bytes
numpy keeps (1, 2, 4 or 8 per value by the input's width) and stored so (`Col`). Terms are
evaluated as numpy does, node by node on `CHUNK` rows at a time: on 64-bit words where they fit
(`nodeCol64`), else with `apply` (`Node.sem`'s meaning on `Nat`s; `applyM_eq`, `nodeCol_eq`); a
term wider than 64 bits makes the join fail as Python's `TooWide` does.

Only the work is Python's: the evaluation does less. A node whose input columns have few
combinations of values is evaluated once per combination and the rows look it up (`Ev.compile`,
"Tables" below), and so is the count of rows kept when a table gives the whole conjunction
(`Ev.counted`); a join already made on the same rows is not made again (`Solver.memo`); a
Boolean's rows follow from its negation's (`Tab.filter`). The rows kept, and so every answer,
are those of row-by-row evaluation (`symbenum --check-tables` compares them on every join).
-/

namespace AIRLean.Symb.Search
open AIRLean.Symb

def ENUM_LIMIT : Nat := 1 <<< 26     -- rows times nodes one join may evaluate
def ROWS_CAP : Nat := 1 <<< 26       -- bytes of rows one join may make, and all levels keep
def CONFLICTS : Nat := 50000         -- CaDiCaL's conflict limit per query
def ROW_WORK : Nat := 2
def QUERY_WORK : Nat := 5000000
def CLAUSE_WORK : Nat := 1000
def CONFLICT_WORK : Nat := 100000

/-! ## Columns -/

/-- Bytes per value of an input of width `w` (numpy's dtype: `solver._dtype`). -/
def itemSize (w : Nat) : Nat :=
  if w ≤ 8 then 1 else if w ≤ 16 then 2 else if w ≤ 32 then 4 else 8

/-- The values of one input, `size` bytes each, little endian; each is in `lo .. hi`. -/
structure Col where
  size : Nat
  data : ByteArray
  lo : Nat := 0
  hi : Nat := 0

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
  | _ => d.push (b 0) |>.push (b 1) |>.push (b 2) |>.push (b 3) |>.push (b 4) |>.push (b 5)
    |>.push (b 6) |>.push (b 7)

/-- Input values: column `k` holds the `n` values of input node `vars[k]`. -/
structure Rows where
  vars : Array Nat := #[]
  cols : Array Col := #[]
  n : Nat := 1
  deriving Inhabited

instance : Inhabited Col := ⟨{ size := 1, data := .empty }⟩

/-- Bytes (numpy's). -/
def Rows.size (r : Rows) : Nat := r.n * r.cols.foldl (· + ·.size) 0

def Rows.colOf (r : Rows) : Std.HashMap Nat Nat := Id.run do
  let mut m : Std.HashMap Nat Nat := {}
  for k in [0:r.vars.size] do m := m.insert r.vars[k]! k
  return m

/-- Byte `o` of `d` (0 past its end), at a machine-word offset: no `Nat` arithmetic per byte. -/
@[inline] def ubyte (d : ByteArray) (o : USize) : USize :=
  if h : o.toNat < d.size then (d.uget o h).toUSize else 0

/-- `d` with its bytes repeated up to `len` bytes (copies that double). -/
def repeatTo (d : ByteArray) (len : Nat) : ByteArray := Id.run do
  if d.size == 0 then return d
  let mut d := d
  while d.size < len do d := d.copySlice 0 d d.size (min d.size (len - d.size))
  return d

/-- `d` with value `v` (`size` bytes) appended `k` times. -/
def pushCopies (d : ByteArray) (size v k : Nat) : ByteArray :=
  if k < 16 then Id.run do
    let mut d := d
    for _ in [0:k] do d := pushVal d size v
    return d
  else
    let one := pushVal .empty size v
    d.append (repeatTo one (k * size))

/-- The smallest and the largest of `lo`, `hi` and `rd i` for `i` from `i` to `n`. -/
@[specialize] def rangeOf (rd : ByteArray → USize → USize) (step : USize) (d : ByteArray) (o : USize)
    (n i : Nat) (lo hi : USize) : USize × USize :=
  if i < n then let x := rd d o; rangeOf rd step d (o + step) n (i + 1) (min lo x) (max hi x) else (lo, hi)
termination_by n - i

def range64 (c : Col) (n i : Nat) (lo hi : UInt64) : UInt64 × UInt64 :=
  if i < n then let x := c.word i; range64 c n (i + 1) (min lo x) (max hi x) else (lo, hi)
termination_by n - i

/-- The smallest and the largest of the `n` values of `c`. -/
def Col.range (c : Col) (n : Nat) : Nat × Nat :=
  let w := (c.word 0).toUSize
  let (lo, hi) := match c.size with
    | 1 => rangeOf ubyte 1 c.data 0 n 0 w w
    | 2 => rangeOf (fun d o => ubyte d o ||| ubyte d (o + 1) <<< 8) 2 c.data 0 n 0 w w
    | 4 => rangeOf (fun d o => ubyte d o ||| ubyte d (o + 1) <<< 8 ||| ubyte d (o + 2) <<< 16 |||
        ubyte d (o + 3) <<< 24) 4 c.data 0 n 0 w w
    | _ => (0, 0)
  if c.size == 8 then let (lo, hi) := range64 c n 0 (c.word 0) (c.word 0); (lo.toNat, hi.toNat)
  else (lo.toNat, hi.toNat)

/-- The `cnt` rows `keep` selects; each run of kept rows is copied at once. The columns' bounds
are their values' smallest and largest. -/
def Rows.select (r : Rows) (keep : Array Bool) (cnt : Nat) : Rows := Id.run do
  let mut starts : Array Nat := #[]
  let mut stops : Array Nat := #[]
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
  | .var | .const _ => 0
  | .not | .neg | .zext | .sext | .extract _ => 1
  | .ite => 3
  | _ => 2

/-- The operands of node `n` with the widths it reads them at. -/
def operands (n : Node) : List (Arg × Nat) :=
  [(n.a, wa n), (n.b, wb n), (n.c, 1)].take (arity n.op)

/-- The number of nodes `bv.topo` gives for `es` (Python's constants are nodes: one per
distinct width and value) and the largest width among them. -/
def Tab.topoSize (t : Tab) (es : Array Tm) : Nat × Nat := Id.run do
  let cone := t.cone es
  let mut consts : Std.HashSet (Nat × Nat) := {}
  let mut wmax := 0
  for e in es do
    if let .imm v := e.a then
      consts := consts.insert (e.w, v)
      wmax := max wmax e.w
  for i in cone do
    let n := t.nodes[i]!
    wmax := max wmax n.w
    for (a, w) in operands n do
      if let .imm v := a then
        consts := consts.insert (w, v)
        wmax := max wmax w
  return (cone.size + consts.size, wmax)

/-- `sx` with `2 ^ w` given. -/
@[inline] def sxq (v w : Nat) (q : Int) : Int := if w > 0 && v >>> (w - 1) % 2 == 1 then (v : Int) - q else v

/-- `toW` with `2 ^ w` given; no division when `x` is in range (`toWq_eq`). -/
@[inline] def toWq (x q : Int) : Nat := if 0 ≤ x && x < q then x.toNat else (x % q).toNat

/-- `r % p`, with no division when `r < p` (`modP_eq`): `p` is `2 ^ 64` for 64-bit nodes, a
big number, and dividing by it is slow. -/
@[inline] def modP (r p : Nat) : Nat := if r < p then r else r % p

theorem modP_eq (r p : Nat) : modP r p = r % p := by
  unfold modP; split <;> simp [Nat.mod_eq_of_lt, *]

theorem toWq_eq (x q : Int) : toWq x q = (x % q).toNat := by
  unfold toWq; split <;> simp_all [Int.emod_eq_of_lt]

/-- `apply` with `2 ^ n.w` (`p`, `pw`), `mask n.w` (`m`) and `2 ^ n.aw` (`pa`) given, so they
are computed once per node rather than once per row, and without dividing by them where it can
be avoided (`applyM_eq`). -/
@[inline] def applyM (n : Node) (p m : Nat) (pw pa : Int) (x y z : Nat) : Nat :=
  match n.op with
  | .var | .const _ => 0
  | .add => modP (x + y) p
  | .sub => if y ≤ x then modP (x - y) p else modP (x + p - y) p
  | .mul => modP (x * y) p
  | .udiv => if y != 0 then x / y else m
  | .urem => if y != 0 then x % y else x
  | .sdiv | .srem | .smod => sdivrem n.op x y n.w
  | .neg => modP (p - x) p
  | .and => x &&& y
  | .or => x ||| y
  | .xor => x ^^^ y
  | .not => x ^^^ m
  | .shl => if y < n.w then modP (x <<< y) p else 0
  | .lshr => if y < n.w then x >>> y else 0
  | .ashr => toWq (sxq x n.w pw >>> (min y n.w)) pw
  | .zext => modP x p
  | .sext => toWq (sxq x n.aw pa) pw
  | .extract lo => modP (x >>> lo) p
  | .concat => modP ((x <<< (n.w - n.aw)) ||| y) p
  | .ite => if z % 2 == 1 then x else y
  | .eq => if x == y then 1 else 0
  | .ult => if x < y then 1 else 0
  | .ule => if x ≤ y then 1 else 0
  | .slt => if sxq x n.aw pa < sxq y n.aw pa then 1 else 0
  | .sle => if sxq x n.aw pa ≤ sxq y n.aw pa then 1 else 0

theorem applyM_eq (n : Node) (x y z : Nat) :
    applyM n (2 ^ n.w) (mask n.w) (2 ^ n.w) (2 ^ n.aw) x y z = apply n x y z := by
  rcases n with ⟨op, w, aw, a, b, c⟩
  cases op <;> simp only [applyM, apply, modP_eq, toWq_eq] <;> try rfl
  -- sub: `x + 2 ^ w - y` is `x - y + 2 ^ w` when `y ≤ x`
  split
  · generalize 2 ^ w = q; rw [show x + q - y = x - y + q by omega, Nat.add_mod_right]
  · rfl

/-! ### On 64-bit words

Where every node and operand is 1 to 64 bits wide and every value is below `2 ^` its width (the
inputs are, `Tab.varHi`; `Ev.compile` checks the constants), `apply`'s value is computed on
`UInt64`s: what wraps at `2 ^ w` wraps at `2 ^ 64` and is masked to `w` bits, signed values
are sign-extended to `Int64`. Not proved: the enumeration is not a gate (a model is evaluated
again, `unsat` only stops a path from being explored); `tests/lean/test_lean_symb_enum.py` replays
the Python solver's checks on it. -/

/-- `x` (below `2 ^ k`, `1 ≤ k ≤ 64`) read as a signed `k`-bit value. -/
@[inline] def sx64 (x k : UInt64) : Int64 := (x <<< (64 - k)).toInt64 >>> (64 - k).toInt64

/-- `sdivrem` on words of `w` bits (`m`: their mask). -/
@[inline] def sdivrem64 (op : Op) (x y w m : UInt64) : UInt64 :=
  let sxb := (x >>> (w - 1)) &&& 1
  let syb := (y >>> (w - 1)) &&& 1
  let ax := if sxb == 1 then (0 - x) &&& m else x
  let ay := if syb == 1 then (0 - y) &&& m else y
  match op with
  | .sdiv =>
    let q := if ay != 0 then ax / ay else m
    if sxb != syb then (0 - q) &&& m else q
  | _ =>
    let u := if ay != 0 then ax % ay else ax
    let negu := (0 - u) &&& m
    match op with
    | .srem => if sxb == 1 then negu else u
    | _ =>
      if u == 0 || sxb == syb then (if sxb == 1 then negu else u)
      else if sxb == 1 then (negu + y) &&& m else (u + y) &&& m

/-- Whether `nodeCol64` computes node `n`'s values: widths of 1 to 64 bits (`concat`: `aw < w`). -/
def fits64 (n : Node) : Bool :=
  let ok (k : Nat) := 1 ≤ k && k ≤ 64
  ok n.w && match n.op with
    | .zext | .sext | .extract _ | .eq | .ult | .ule | .slt | .sle => ok n.aw
    | .concat => ok n.aw && n.aw < n.w
    | _ => true

/-- A step of an evaluation on rows: a column of the rows, a constant, a node (with `2 ^ w`,
`mask w`, `2 ^ aw`, unused on words, and the steps of its operands), or term `j` of table `g`
(`Ev.tables`). -/
inductive Step where
  | col (k : Nat)
  | imm (v : Nat)
  | node (n : Node) (p m : Nat) (pw pa : Int) (a b c : Nat)
  | look (g j : Nat)
  deriving Inhabited

/-- A step's values on a chunk of rows: `Nat`s, or 64-bit words as their 32-bit halves (from
`2 ^ 63` a `Nat` is a big number, slow to make and read). -/
inductive Vals where
  | nat (a : Array Nat)
  | pair (hi lo : Array Nat)
  deriving Inhabited

/-- Terms' values on every combination of values of the columns `cols` read (each from its `lo`
to its `hi`): per term, at index `Σ j, (value of cols[j] - its lo) * stride[j]`; the index per row
(`idx`, or none when there is one column, `one`: the index is its value minus its `lo`), and per
index the number of rows at it (`count`, or none). -/
structure Table where
  cols : Array Nat
  stride : Array Nat
  vals : Array Vals
  idx : Array Nat := #[]
  one : Option Col := none
  count : Array Nat := #[]
  deriving Inhabited

/-- Where a term's values are: a step's, or term `j` of table `g`. -/
inductive Root where
  | step (s : Nat)
  | look (g j : Nat)
  deriving Inhabited

/-- Terms compiled for evaluation on rows: each step after those it reads, and where each
term's values are. -/
structure Ev where
  steps : Array Step := #[]
  roots : Array Root := #[]
  /-- evaluated on words (`nodeCol64`) -/
  fast : Bool := false
  tables : Array Table := #[]

def CHUNK : Nat := 4096

/-- Value `i`, modulo `2 ^ 64`. -/
@[inline] def Vals.word (v : Vals) (i : Nat) : UInt64 :=
  match v with
  | .nat a => a[i]!.toUInt64
  | .pair hi lo => (hi[i]!.toUInt64 <<< 32) ||| lo[i]!.toUInt64

@[inline] def Vals.nonzero (v : Vals) (i : Nat) : Bool :=
  match v with
  | .nat a => a[i]! != 0
  | .pair hi lo => hi[i]! != 0 || lo[i]! != 0

def Vals.size : Vals → Nat
  | .nat a => a.size
  | .pair hi _ => hi.size

/-- `old`'s array when it has `len` values, else a new one. -/
def Vals.natBuf (old : Vals) (len : Nat) : Array Nat :=
  match old with
  | .nat a => if a.size == len then a else .replicate len 0
  | .pair .. => .replicate len 0

/-- `old`'s arrays when they have `len` values, else new ones (two different arrays: equal ones
would be shared, and the first write would copy it). -/
def Vals.pairBuf (old : Vals) (len : Nat) : Array Nat × Array Nat :=
  match old with
  | .pair hi lo => if hi.size == len && lo.size == len then (hi, lo) else (.replicate len 0, .replicate len 1)
  | .nat .. => (.replicate len 0, .replicate len 1)

def Vals.nats : Vals → Array Nat
  | .nat a => a
  | .pair hi lo => hi.zipWith (fun h l => h <<< 32 ||| l) lo

/-- `f` on the operands' values of `len` rows. -/
@[specialize] def mapRows (f : Nat → Nat → Nat → Nat) (x y z : Array Nat) (len : Nat) : Array Nat :=
  Id.run do
    let mut out := Array.mkEmpty len
    for i in [0:len] do
      out := out.push (f x[i]! y[i]! z[i]!)
    return out

/-- A node's values on `len` rows from its operands' (`nodeCol_eq`): `applyM` with the
operation known, so the loop runs the operation's own code. -/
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
  rcases n with ⟨op, w, aw, a, b, c⟩
  cases op <;> rfl

/-- `out` from row `i` on: `f` on the operands' values, as words. -/
@[specialize] def fillNat (f : UInt64 → UInt64 → UInt64 → UInt64) (x y z : Vals) (i : Nat)
    (out : Array Nat) : Array Nat :=
  if h : i < out.size then
    fillNat f x y z (i + 1) (out.set i (f (x.word i) (y.word i) (z.word i)).toNat h)
  else out
termination_by out.size - i
decreasing_by simp only [Array.size_set]; omega

/-- `fillNat` for 64-bit results, as their halves. -/
@[specialize] def fillPair (f : UInt64 → UInt64 → UInt64 → UInt64) (x y z : Vals) (i : Nat)
    (hi lo : Array Nat) : Vals :=
  if h : i < hi.size ∧ i < lo.size then
    let r := f (x.word i) (y.word i) (z.word i)
    fillPair f x y z (i + 1) (hi.set i (r >>> 32).toNat h.1) (lo.set i (r &&& 0xFFFFFFFF).toNat h.2)
  else .pair hi lo
termination_by hi.size - i
decreasing_by simp only [Array.size_set]; omega

/-- `f` on the operands' values of `len` rows, as words; 64-bit results as halves; written
over `out` where it fits. -/
@[specialize] def mapRows64 (f : UInt64 → UInt64 → UInt64 → UInt64) (wide : Bool)
    (x y z : Vals) (len : Nat) (out : Vals) : Vals :=
  if wide then let (hi, lo) := out.pairBuf len; fillPair f x y z 0 hi lo
  else .nat (fillNat f x y z 0 (out.natBuf len))

/-- `out` from `i` on: `f out[i] (rd (lo + i))`. -/
@[specialize] def readNats (rd : Nat → Nat) (f : Nat → Nat → Nat) (lo i : Nat) (out : Array Nat) :
    Array Nat :=
  if h : i < out.size then readNats rd f lo (i + 1) (out.set i (f out[i] (rd (lo + i))) h) else out
termination_by out.size - i
decreasing_by simp only [Array.size_set]; omega

/-- `out` from `i` on: `f out[i] (rd d o)`, `o` advancing by `step` bytes per row. -/
@[specialize] def readNatsU (rd : ByteArray → USize → Nat) (step : USize) (f : Nat → Nat → Nat)
    (d : ByteArray) (o : USize) (i : Nat) (out : Array Nat) : Array Nat :=
  if h : i < out.size then readNatsU rd step f d (o + step) (i + 1) (out.set i (f out[i] (rd d o)) h)
  else out
termination_by out.size - i
decreasing_by simp only [Array.size_set]; omega

/-- `out` written with `f out[i] x` for the values `x` of rows `lo, lo + 1, ...` of column `c`. -/
@[inline] def Col.mapNats (c : Col) (f : Nat → Nat → Nat) (lo : Nat) (out : Array Nat) : Array Nat :=
  match c.size with
  | 1 => readNatsU (fun d o => (ubyte d o).toNat) 1 f c.data lo.toUSize 0 out
  | 2 => readNatsU (fun d o => (ubyte d o ||| ubyte d (o + 1) <<< 8).toNat) 2 f c.data (2 * lo).toUSize 0 out
  | 4 => readNatsU (fun d o => (ubyte d o ||| ubyte d (o + 1) <<< 8 ||| ubyte d (o + 2) <<< 16 |||
      ubyte d (o + 3) <<< 24).toNat) 4 f c.data (4 * lo).toUSize 0 out
  | _ => readNats c.get f lo 0 out

/-- `out` written with the values of rows `lo, lo + 1, ...` of column `c`. -/
def Col.nats (c : Col) (lo : Nat) (out : Array Nat) : Array Nat := c.mapNats (fun _ x => x) lo out

/-- `Col.nats` as halves of words. -/
def Col.pairs (c : Col) (lo i : Nat) (hi los : Array Nat) : Vals :=
  if h : i < hi.size ∧ i < los.size then
    let r := c.word (lo + i)
    c.pairs lo (i + 1) (hi.set i (r >>> 32).toNat h.1) (los.set i (r &&& 0xFFFFFFFF).toNat h.2)
  else .pair hi los
termination_by hi.size - i
decreasing_by simp only [Array.size_set]; omega

/-- A node's values on `len` rows from its operands' (`fits64`, values below `2 ^` their
widths): `apply`'s value on words, one loop per operation. -/
def nodeCol64 (n : Node) (x y z : Vals) (len : Nat) (out : Vals) : Vals :=
  let w := n.w.toUInt64
  let aw := n.aw.toUInt64
  let m : UInt64 := if n.w ≥ 64 then 0xFFFFFFFFFFFFFFFF else (1 <<< w) - 1
  let wide := n.w == 64
  match n.op with
  | .var | .const _ => mapRows64 (fun _ _ _ => 0) wide x y z len out
  | .add => mapRows64 (fun x y _ => (x + y) &&& m) wide x y z len out
  | .sub => mapRows64 (fun x y _ => (x - y) &&& m) wide x y z len out
  | .mul => mapRows64 (fun x y _ => (x * y) &&& m) wide x y z len out
  | .udiv => mapRows64 (fun x y _ => if y != 0 then x / y else m) wide x y z len out
  | .urem => mapRows64 (fun x y _ => if y != 0 then x % y else x) wide x y z len out
  | .sdiv => mapRows64 (fun x y _ => sdivrem64 .sdiv x y w m) wide x y z len out
  | .srem => mapRows64 (fun x y _ => sdivrem64 .srem x y w m) wide x y z len out
  | .smod => mapRows64 (fun x y _ => sdivrem64 .smod x y w m) wide x y z len out
  | .neg => mapRows64 (fun x _ _ => (0 - x) &&& m) wide x y z len out
  | .and => mapRows64 (fun x y _ => x &&& y) wide x y z len out
  | .or => mapRows64 (fun x y _ => x ||| y) wide x y z len out
  | .xor => mapRows64 (fun x y _ => x ^^^ y) wide x y z len out
  | .not => mapRows64 (fun x _ _ => x ^^^ m) wide x y z len out
  | .shl => mapRows64 (fun x y _ => if y < w then (x <<< y) &&& m else 0) wide x y z len out
  | .lshr => mapRows64 (fun x y _ => if y < w then x >>> y else 0) wide x y z len out
  | .ashr =>
    -- a shift by 63 of a 64-bit value is one by 64
    mapRows64 (fun x y _ => (sx64 x w >>> (min (min y w) 63).toInt64).toUInt64 &&& m) wide x y z len out
  | .zext => mapRows64 (fun x _ _ => x &&& m) wide x y z len out
  | .sext => mapRows64 (fun x _ _ => (sx64 x aw).toUInt64 &&& m) wide x y z len out
  | .extract lo =>
    if lo < 64 then mapRows64 (fun x _ _ => (x >>> lo.toUInt64) &&& m) wide x y z len out
    else mapRows64 (fun _ _ _ => 0) wide x y z len out
  | .concat => mapRows64 (fun x y _ => ((x <<< (w - aw)) ||| y) &&& m) wide x y z len out
  | .ite => mapRows64 (fun x y z => if z &&& 1 == 1 then x else y) wide x y z len out
  | .eq => mapRows64 (fun x y _ => if x == y then 1 else 0) wide x y z len out
  | .ult => mapRows64 (fun x y _ => if x < y then 1 else 0) wide x y z len out
  | .ule => mapRows64 (fun x y _ => if x ≤ y then 1 else 0) wide x y z len out
  | .slt => mapRows64 (fun x y _ => if sx64 x aw < sx64 y aw then 1 else 0) wide x y z len out
  | .sle => mapRows64 (fun x y _ => if sx64 x aw ≤ sx64 y aw then 1 else 0) wide x y z len out

/-- The index into `tb` of each of the `n` rows of `cols`. -/
def Table.index (tb : Table) (cols : Array Col) (n : Nat) : Array Nat := Id.run do
  let mut out := .replicate n 0
  for j in [0:tb.cols.size] do
    let c := cols[tb.cols[j]!]!
    let (s, lo) := (tb.stride[j]!, c.lo)
    out := if j == 0 then c.mapNats (fun _ x => (x - lo) * s) 0 out
      else c.mapNats (fun o x => o + (x - lo) * s) 0 out
  return out

/-- `out` from `i` on: `a[idx[lo + i]]`. -/
def gatherNats (a idx : Array Nat) (lo i : Nat) (out : Array Nat) : Array Nat :=
  if h : i < out.size then gatherNats a idx lo (i + 1) (out.set i a[idx[lo + i]!]! h) else out
termination_by out.size - i
decreasing_by simp only [Array.size_set]; omega

/-- Term `j`'s values on rows `lo .. lo + len`, written over `old` where they fit. -/
def Table.gather (tb : Table) (j lo len : Nat) (old : Vals) : Vals :=
  match tb.one, tb.vals[j]! with
  | some c, .nat a => let clo := c.lo; .nat (c.mapNats (fun _ x => a[x - clo]!) lo (old.natBuf len))
  | some c, .pair hi l =>
    let (h, l') := old.pairBuf len
    let clo := c.lo
    .pair (c.mapNats (fun _ x => hi[x - clo]!) lo h) (c.mapNats (fun _ x => l[x - clo]!) lo l')
  | none, .nat a => .nat (gatherNats a tb.idx lo 0 (old.natBuf len))
  | none, .pair hi l =>
    let (h, l') := old.pairBuf len
    .pair (gatherNats hi tb.idx lo 0 h) (gatherNats l tb.idx lo 0 l')

/-- The values of every step on rows `lo .. lo + len`, written over `vals` (a previous
chunk's) where they fit. -/
def Ev.chunk (ev : Ev) (cols : Array Col) (lo len : Nat) (vals : Array Vals) : Array Vals := Id.run do
  let mut vals := vals
  for j in [0:ev.steps.size] do
    -- step `j`'s old values, taken out of `vals` so that they are written in place
    let old := if j < vals.size then vals[j]! else default
    if j < vals.size then vals := vals.set! j default
    let v := match ev.steps[j]! with
      | .col k =>
        let c := cols[k]!
        if ev.fast && c.size == 8 then let (hi, los) := old.pairBuf len; c.pairs lo 0 hi los
        else .nat (c.nats lo (old.natBuf len))
      | .imm v =>
        if old.size == len then old     -- the same constant
        else if ev.fast && v >>> 63 != 0 then .pair (.replicate len (v >>> 32)) (.replicate len (v % 2 ^ 32))
        else .nat (.replicate len v)
      | .node n p m pw pa a b c =>
        if ev.fast then nodeCol64 n vals[a]! vals[b]! vals[c]! len old
        else .nat (nodeCol n p m pw pa vals[a]!.nats vals[b]!.nats vals[c]!.nats len)
      | .look g j => ev.tables[g]!.gather j lo len old
    vals := if j < vals.size then vals.set! j v else vals.push v
  return vals

def Vals.append : Vals → Vals → Vals
  | .nat a, .nat b => .nat (a ++ b)
  | .pair h l, .pair h' l' => .pair (h ++ h') (l ++ l')
  | a, b => .nat (a.nats ++ b.nats)

/-- The values of root `r` on rows `lo .. lo + len` (`vals`: the steps' on them). -/
def Ev.rootVals (ev : Ev) (vals : Array Vals) (lo len : Nat) : Root → Vals
  | .step s => vals[s]!
  | .look g j => ev.tables[g]!.gather j lo len default

/-- The values of the roots on all `n` rows. -/
def Ev.all (ev : Ev) (cols : Array Col) (n : Nat) : Array Vals := Id.run do
  let mut out : Array Vals := ev.roots.map fun _ => .nat #[]
  let mut vals := #[]
  for k in [0:(n + CHUNK - 1) / CHUNK] do
    let len := min CHUNK (n - k * CHUNK)
    vals := ev.chunk cols (k * CHUNK) len vals
    for j in [0:ev.roots.size] do
      out := out.modify j (·.append (ev.rootVals vals (k * CHUNK) len ev.roots[j]!))
  return out

/-- `es`, whose inputs all have columns (`colOf`): the constants first, then the nodes the roots
read through nodes that are not inputs and not in `look`; those of `look` (`g`, `j`) are term
`j` of `tables[g]`. -/
def Ev.build (t : Tab) (colOf : Std.HashMap Nat Nat) (es : Array Tm)
    (look : Std.HashMap Nat (Nat × Nat) := {}) (tables : Array Table := #[]) : Ev := Id.run do
  let cone := t.cone es
  let mut need : Std.HashSet Nat := .ofArray (es.filterMap (·.node?))
  for i in cone.reverse do
    let n := t.nodes[i]!
    if need.contains i && n.op != .var && !look.contains i then
      for (a, _) in operands n do
        if let .node j := a then need := need.insert j
  let used := cone.filter need.contains
  let computed := used.filter fun i => t.nodes[i]!.op != .var && !look.contains i
  let mut imm : Std.HashMap Nat Nat := {}      -- constant -> its step
  let mut steps : Array Step := #[]
  let args := computed.foldl (init := es.map (·.a)) fun acc i => acc ++ ((operands t.nodes[i]!).map (·.1)).toArray
  for x in args do
    if let .imm v := x then
      if !imm.contains v then
        imm := imm.insert v steps.size
        steps := steps.push (.imm v)
  let get (step : Std.HashMap Nat Nat) : Arg → Nat
    | .imm v => imm.getD v 0
    | .node j => step.getD j 0
  let inRange : Arg × Nat → Bool
    | (.imm v, w) => w ≤ 64 && v >>> w == 0
    | _ => true
  let fast := es.all (fun e => inRange (e.a, e.w)) && used.all fun i =>
    let n := t.nodes[i]!
    if n.op == .var || look.contains i then 1 ≤ n.w && n.w ≤ 64
    else fits64 n && (operands n).all inRange
  let mut step : Std.HashMap Nat Nat := {}     -- node -> its step
  -- a node looked up for the roots only has no step: they read the table
  let read : Std.HashSet Nat := computed.foldl (init := {}) fun s i =>
    (operands t.nodes[i]!).foldl (fun s (a, _) => match a with | .node j => s.insert j | _ => s) s
  for i in used do
    let n := t.nodes[i]!
    if let some (g, j) := look.get? i then
      if read.contains i then
        step := step.insert i steps.size
        steps := steps.push (.look g j)
      continue
    -- a zero extension below 64 bits has its operand's values (every step's are below `2 ^ w`)
    if fast && n.op == .zext && n.w < 64 then
      if let .node j := n.a then
        if let some sj := step.get? j then
          step := step.insert i sj
          continue
    let s := if n.op == .var then .col (colOf.getD i 0)
      else if fast then .node n 0 0 0 0 (get step n.a) (get step n.b) (get step n.c)
      else .node n (2 ^ n.w) (mask n.w) (2 ^ n.w) (2 ^ n.aw) (get step n.a) (get step n.b) (get step n.c)
    step := step.insert i steps.size
    steps := steps.push s
  let root (e : Tm) : Root := match e.a with
    | .node i => match look.get? i with
      | some (g, j) => .look g j
      | none => .step (step.getD i 0)
    | .imm v => .step (imm.getD v 0)
  return { steps, roots := es.map root, fast, tables }

/-! ### Tables

A node reads only some of the inputs. Where their columns' values have at most `1 / ratio` as
many combinations as there are rows, `Ev.compile` evaluates it once per combination
(`Rows.product`) and each row looks its value up (`Step.look`). A node's value is a function of
its inputs' values, so the rows get the same values as row by row (`ratio` 0); `symbenum
--check-tables` compares the two on every join of the replayed solver calls
(`tests/lean/test_lean_symb_enum.py`). -/

def TABLE_RATIO : Nat := 4
def TABLE_MAX : Nat := 1 <<< 20      -- combinations one table may have

/-- The number of values from `lo` to `hi`. -/
@[inline] def Col.span (c : Col) : Nat := c.hi + 1 - c.lo

/-- Per column of `cs`, the product of the spans of those after it. -/
def strides (cs : Array Col) : Array Nat :=
  (cs.foldr (fun c (acc, m) => (acc.push m, m * c.span)) (#[], 1)).1.reverse

/-- Every combination of values of columns `ks` of `r` (each from its `lo` to its `hi`), the
last fastest: combination `i` has value `lo + i / stride % span` in each. -/
def Rows.product (r : Rows) (ks : Array Nat) : Rows := Id.run do
  let cs := ks.map (r.cols[·]!)
  let n := cs.foldl (· * ·.span) 1
  let mut cols := #[]
  for (c, st) in cs.zip (strides cs) do
    -- each value `st` times, then that block repeated
    let mut d := ByteArray.emptyWithCapacity (n * c.size)
    for v in [0:c.span] do d := pushCopies d c.size (c.lo + v) st
    cols := cols.push { c with data := repeatTo d (n * c.size) }
  return { vars := ks.map (r.vars[·]!), cols, n }

/-- Nodes' tables made before (`Ev.compile`), by the node and its inputs with the bounds of their
columns, which are all a node's values depend on; and the number of values they hold. -/
structure Tables where
  map : Std.HashMap (Nat × Array (Nat × Nat × Nat)) Vals := {}
  /-- the indices into a table of the rows numbered `id` (`Solver.memo`) and their counts, by
  `id` and the columns -/
  idx : Std.HashMap (Nat × Array Nat) (Array Nat × Array Nat) := {}
  size : Nat := 0

def TABLES_CAP : Nat := 1 <<< 23     -- values `Tables` keeps

def Tables.insert (c : Tables) (k : Nat × Array (Nat × Nat × Nat)) (v : Vals) : Tables :=
  let c := if c.size + v.size > TABLES_CAP then {} else c
  { c with map := c.map.insert k v, size := c.size + v.size }

def Tables.insertIdx (c : Tables) (k : Nat × Array Nat) (v : Array Nat × Array Nat) : Tables :=
  let size := v.1.size + v.2.size
  let c := if c.size + size > TABLES_CAP then {} else c
  { c with idx := c.idx.insert k v, size := c.size + size }

/-- `count` plus the number of times each index appears among `idx[i:]`. -/
def countIdx (idx : Array Nat) (i : Nat) (count : Array Nat) : Array Nat :=
  if h : i < idx.size then
    let k := idx[i]
    countIdx idx (i + 1) (count.set! k (count[k]! + 1))
  else count
termination_by idx.size - i

/-- `es`, whose inputs all have columns in `r`, compiled for evaluation on `r`: a node read by
the roots or by a node evaluated on rows is looked up in a table when its columns' values have
at most `1 / ratio` as many combinations as `r` has rows (and at most `TABLE_MAX`); `ratio` 0:
none is. Tables made before are used again, and the indices into them of rows numbered `id`
(not 0); a table is made the same way, on its columns' combinations (`fuel` bounds the nesting: a
table has fewer columns than the rows it is for). -/
def Ev.compile (t : Tab) (r : Rows) (es : Array Tm) (ratio := TABLE_RATIO) (id := 0)
    (fuel := r.cols.size) : StateM Tables Ev := do
  let colOf := r.colOf
  let fuel + 1 := fuel | return Ev.build t colOf es
  if ratio == 0 then return Ev.build t colOf es
  let cone := t.cone es
  -- the nodes with few combinations, by their columns
  let mut onTab : Std.HashMap Nat (Array Nat) := {}
  for i in cone do
    if t.nodes[i]!.op != .var then
      let ks := ((t.fv[i]!).map (colOf.getD · 0)).qsort (· < ·)
      let d := ks.foldl (fun d k => d * (r.cols[k]!).span) 1
      if d * ratio ≤ r.n && d ≤ TABLE_MAX then onTab := onTab.insert i ks
  -- those the roots read through nodes evaluated on rows, by their columns
  let mut need : Std.HashSet Nat := .ofArray (es.filterMap (·.node?))
  let mut groups : Array (Array Nat × Array Tm) := #[]
  let mut group : Std.HashMap (Array Nat) Nat := {}
  let mut look : Std.HashMap Nat (Nat × Nat) := {}
  for i in cone.reverse do
    if !need.contains i then continue
    let n := t.nodes[i]!
    if let some ks := onTab.get? i then
      let g := group.getD ks groups.size
      if g == groups.size then
        groups := groups.push (ks, #[]); group := group.insert ks g
      look := look.insert i (g, groups[g]!.2.size)
      groups := groups.modify g fun (ks, ts) => (ks, ts.push ⟨n.w, .node i⟩)
    else if n.op != .var then
      for (a, _) in operands n do
        if let .node j := a then need := need.insert j
  let mut tables := #[]
  for (ks, ts) in groups do
    let cs := ks.map (r.cols[·]!)
    let key (e : Tm) := (e.node?.getD 0, (ks.zip cs).map fun (k, c) => (r.vars[k]!, c.lo, c.hi))
    let made := ts.map ((← get).map.get? <| key ·)
    let miss := (ts.zip made).filterMap fun (e, v) => if v.isNone then some e else none
    let new ← if miss.isEmpty then pure #[] else do
      let p := r.product ks
      pure ((← Ev.compile t p miss ratio 0 fuel).all p.cols p.n)
    for (e, v) in miss.zip new do modify (·.insert (key e) v)
    let mut k := 0
    let mut vals := #[]
    for v in made do
      match v with
      | some v => vals := vals.push v
      | none => vals := vals.push new[k]!; k := k + 1
    let stride := strides cs
    let one := if cs.size == 1 then some cs[0]! else none
    let tb : Table := { cols := ks, stride, vals, one }
    let index (_ : Unit) := if let some c := one then
        let clo := c.lo; c.mapNats (fun _ x => x - clo) 0 (.replicate r.n 0)
      else tb.index r.cols r.n
    let span := cs.foldl (· * ·.span) 1
    -- the rows at each index, when the roots are all terms of this table (`Ev.counted`)
    let counted := es.all fun e => match e.node? with
      | some i => (look.get? i).map (·.1) == some tables.size
      | none => false
    let (idx, count) ← match (← get).idx.get? (id, ks) with
      | some (idx, count) =>
        if counted && count.isEmpty then
          let x := (idx, countIdx (if one.isSome then index () else idx) 0 (.replicate span 0))
          modify (·.insertIdx (id, ks) x)
          pure x
        else pure (idx, count)
      | none =>
        if one.isSome && (id == 0 || !counted) then pure (#[], #[]) else
        let index := index ()
        let idx := if one.isSome then #[] else index
        if id == 0 then pure (idx, #[]) else
          let x := (idx, if counted then countIdx index 0 (.replicate span 0) else #[])
          modify (·.insertIdx (id, ks) x)
          pure x
    tables := tables.push { tb with idx, count }
  return Ev.build t colOf es look tables

/-- The number of rows where every root is nonzero, when the roots are terms of table `g` and
`count` says how many rows are at each index into it. -/
def Ev.counted (ev : Ev) : Option Nat := do
  let .look g _ ← ev.roots[0]? | none
  let tb := ev.tables[g]!
  let terms ← ev.roots.mapM fun | .look g' j => if g' == g then some j else none | .step _ => none
  if tb.count.isEmpty then none
  let mut kept := 0
  for x in [0:tb.count.size] do
    if terms.all fun j => (tb.vals[j]!).nonzero x then
      kept := kept + tb.count[x]!
  return kept

/-- `out` with rows `lo + i` from `i` to `len` false where `nz i` is false. -/
@[specialize] def andRows (nz : Nat → Bool) (lo len i : Nat) (out : Array Bool) : Array Bool :=
  if i < len then andRows nz lo len (i + 1) (if nz i then out else out.set! (lo + i) false) else out
termination_by len - i

/-- `out` with rows `lo .. lo + len` false where root `r` is zero (`vals`: the steps' on them). -/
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
    else
    let idx := tb.idx
    match tb.vals[j]! with
    | .nat a => andRows (fun i => a[idx[lo + i]!]! != 0) lo len 0 out
    | .pair hi l => andRows (fun i => let x := idx[lo + i]!; hi[x]! != 0 || l[x]! != 0) lo len 0 out

/-- In how many of the `n` rows every root is nonzero, and per row whether it is (none when it
is in no row or in all). -/
def Ev.keep (ev : Ev) (cols : Array Col) (n : Nat) : Array Bool × Nat := Id.run do
  if let some kept := ev.counted then
    if kept == 0 || kept == n then return (#[], kept)
  let mut out : Array Bool := .replicate n true
  let mut vals := #[]
  for k in [0:(n + CHUNK - 1) / CHUNK] do
    let len := min CHUNK (n - k * CHUNK)
    vals := ev.chunk cols (k * CHUNK) len vals
    for r in ev.roots do
      out := ev.andRoot vals (k * CHUNK) len out r
  let cnt := out.foldl (fun c b => if b then c + 1 else c) 0
  return (if cnt == 0 || cnt == n then #[] else out, cnt)

/-! ## Conjuncts and bounds -/

/-- The conjuncts of the conjunction of `cs` as a set (`solver.conjuncts` of `bv.And(*cs)`:
constants folded, nested `and`s of width 1 flattened). -/
def Tab.conjSet (t : Tab) (cs : Array Tm) : Array Tm := Id.run do
  let mut out : Array Tm := #[]
  let mut seen : Std.HashSet Tm := {}
  let mut stack : Array Tm := #[]
  for c in cs do
    match c.cv? with
    | some 0 => return #[Tm.ff]
    | some _ => pure ()
    | none => stack := stack.push c
  stack := stack.reverse
  while !stack.isEmpty do
    let x := stack.back!
    stack := stack.pop
    if seen.contains x then continue
    seen := seen.insert x
    let n := t.nodes[x.node?.getD 0]!
    if x.node?.isSome && n.op == .and && n.w == 1 then
      stack := stack.push ⟨1, n.b⟩ |>.push ⟨1, n.a⟩
    else out := out.push x
  return if out.isEmpty then #[Tm.tt] else out

inductive Kind where
  | eq | hi | hiLt | lo | loLt
  deriving BEq, Inhabited

/-- A bound on input `v`: `scale * v + shift ⋈ e` (unsigned, or signed at width `aw` when
`signed = true`), exact for every `v ∈ [0, varHi v]` (no wraparound in `scale * v + shift`, and
non-negative when `signed = true`). -/
structure Bound where
  kind : Kind
  e : Tm
  scale : Nat := 1
  shift : Nat := 0
  signed : Bool := false
  aw : Nat := 64
  deriving Inhabited

/-- Recognise an affine expression `scale * v + shift` (`scale > 0`) of input `v` at width `z.w`
that cannot wrap for any `v ∈ [0, hi0]`. -/
def Tab.matchAffine (t : Tab) (z : Tm) (v hi0 : Nat) : Nat → Option (Nat × Nat)
  | 0 =>
    if z.w == 0 || z.w > 64 then none
    else if z.a == .node v && hi0 ≤ mask z.w then some (1, 0)
    else none
  | fuel + 1 =>
    if z.w == 0 || z.w > 64 then none
    else if z.a == .node v then
      if hi0 ≤ mask z.w then some (1, 0) else none
    else match z.node? with
      | none => none
      | some j =>
        let n := t.nodes[j]!
        let lim := mask z.w
        match n.op with
        | .zext =>
          if n.aw ≤ z.w then do
            let (s, sh) ← t.matchAffine ⟨n.aw, n.a⟩ v hi0 fuel
            if s * hi0 + sh ≤ lim then some (s, sh) else none
          else none
        | .sext =>
          if n.aw > 0 && n.aw ≤ z.w then do
            let (s, sh) ← t.matchAffine ⟨n.aw, n.a⟩ v hi0 fuel
            if s * hi0 + sh < 2 ^ (n.aw - 1) && s * hi0 + sh ≤ lim then some (s, sh) else none
          else none
        | .add =>
          let trySide (x y : Arg) : Option (Nat × Nat) := do
            let c ← (Tm.mk z.w y).cv?
            let c' := c % 2 ^ z.w
            let (s, sh) ← t.matchAffine ⟨z.w, x⟩ v hi0 fuel
            if s * hi0 + (sh + c') ≤ lim then some (s, sh + c') else none
          (trySide n.a n.b).orElse fun _ => trySide n.b n.a
        | .sub => do
          let c ← (Tm.mk z.w n.b).cv?
          let c' := c % 2 ^ z.w
          let (s, sh) ← t.matchAffine ⟨z.w, n.a⟩ v hi0 fuel
          if c' ≤ sh && s * hi0 + (sh - c') ≤ lim then some (s, sh - c') else none
        | .mul =>
          let trySide (x y : Arg) : Option (Nat × Nat) := do
            let c ← (Tm.mk z.w y).cv?
            let c' := c % 2 ^ z.w
            if c' == 0 then none
            else
              let (s, sh) ← t.matchAffine ⟨z.w, x⟩ v hi0 fuel
              if (s * c') * hi0 + (sh * c') ≤ lim then some (s * c', sh * c') else none
          (trySide n.a n.b).orElse fun _ => trySide n.b n.a
        | .shl => do
          let c ← (Tm.mk z.w n.b).cv?
          let k := c % 2 ^ z.w
          if k < z.w then
            let (s, sh) ← t.matchAffine ⟨z.w, n.a⟩ v hi0 fuel
            let f := 2 ^ k
            if (s * f) * hi0 + (sh * f) ≤ lim then some (s * f, sh * f) else none
          else none
        | _ => none

/-- A `Bound` when conjunct `k` bounds input node `v` (or its zero extension, or when `ext` is
true, a signed comparison or non-wrapping affine expression `scale * v + shift`) by a term `e`
that does not read `v` (`solver._bound`). -/
def Tab.bound (t : Tab) (k : Tm) (v : Nat) (ext : Bool := false) : Option Bound := do
  let i ← k.node?
  let n := t.nodes[i]!
  let (neg, n) ← if n.op == .not then do
      let j ← (Tm.node? ⟨1, n.a⟩)
      pure (true, t.nodes[j]!)
    else pure (false, n)
  let isSigned := n.op == .slt || n.op == .sle
  if ext then
    unless n.op == .eq || n.op == .ult || n.op == .ule || isSigned do none
  else
    unless n.op == .eq || n.op == .ult || n.op == .ule do none
  if neg && n.op == .eq then none
  if isSigned && (n.aw == 0 || n.aw > 64) then none
  let x : Tm := ⟨n.aw, n.a⟩
  let y : Tm := ⟨n.aw, n.b⟩
  let hi0 := t.varHi v
  let matchV (z : Tm) : Option (Nat × Nat) :=
    if ext then
      match t.matchAffine z v hi0 8 with
      | some (s, sh) =>
        if isSigned && !(s * hi0 + sh < 2 ^ (n.aw - 1)) then none
        else some (s, sh)
      | none => none
    else
      let isV := z.a == .node v ||
        (match z.node? with
         | some j => t.nodes[j]!.op == .zext && t.nodes[j]!.a == .node v
         | none => false)
      if isV then some (1, 0) else none
  let (hiSide, e, scale, shift) ←
    match matchV x with
    | some (s, sh) => if !(t.freeVars y).contains v then some (true, y, s, sh) else none
    | none =>
      match matchV y with
      | some (s, sh) => if !(t.freeVars x).contains v then some (false, x, s, sh) else none
      | none => none
  if n.op == .eq then return { kind := .eq, e, scale, shift, signed := false, aw := n.aw }
  let strict := n.op == .ult || n.op == .slt
  -- not (v < e) is e <= v, not (v <= e) is e < v (same for signed <s, <=s)
  let (hiSide, strict) := if neg then (!hiSide, !strict) else (hiSide, strict)
  let kind := if hiSide then (if strict then .hiLt else .hi) else (if strict then .loLt else .lo)
  return { kind, e, scale, shift, signed := isSigned, aw := n.aw }

def subset (xs : Array Nat) (s : Std.HashSet Nat) : Bool := xs.all s.contains

/-- Per row from `i` to `n` (from bound `j` on), appended to `los`, `cnts`: the low end and the
number of values of the range of an input within `0 .. hi0` by the bounds `kinds` (their values:
`es`; `masks`: their masks; `scales`, `shifts`, `signeds`, `signBits`: affine/signed metadata);
whether some row has values, and the largest span. One loop, so the 64-bit state stays unboxed. -/
def boundRows (es : Array Vals) (kinds : Array Kind) (masks scales shifts signBits : Array UInt64)
    (signeds : Array Bool) (hi0 : UInt64)
    (n i j : Nat) (lo hi : UInt64) (ok : Bool) (los cnts : Array Nat)
    (anyOk : Bool) (maxSpan : UInt64) : Array Nat × Array Nat × Bool × UInt64 :=
  if i < n then
    if h : j < kinds.size then
      let e := es[j]!.word i
      let s := scales[j]!
      let sh := shifts[j]!
      let isNeg := signeds[j]! && e ≥ signBits[j]!
      let go := boundRows es kinds masks scales shifts signBits signeds hi0 n i (j + 1)
      match kinds[j] with
      | .eq =>
        if e < sh then go lo hi false los cnts anyOk maxSpan
        else
          let d := e - sh
          if s == 1 then go (max lo d) (min hi d) ok los cnts anyOk maxSpan
          else if d % s != 0 then go lo hi false los cnts anyOk maxSpan
          else let q := d / s; go (max lo q) (min hi q) ok los cnts anyOk maxSpan
      | .hi =>
        if isNeg || e < sh then go lo hi false los cnts anyOk maxSpan
        else
          let q := if s == 1 then e - sh else (e - sh) / s
          go lo (min hi q) ok los cnts anyOk maxSpan
      | .lo =>
        if isNeg || e ≤ sh then go lo hi ok los cnts anyOk maxSpan
        else
          let d := e - sh
          let q := if s == 1 then d else (d - 1) / s + 1
          go (max lo q) hi ok los cnts anyOk maxSpan
      | .hiLt =>
        if isNeg || e ≤ sh then go lo hi false los cnts anyOk maxSpan
        else
          let q := if s == 1 then e - sh - 1 else (e - sh - 1) / s
          go lo (min hi q) ok los cnts anyOk maxSpan
      | .loLt =>
        if isNeg || e < sh then go lo hi ok los cnts anyOk maxSpan
        else if s == 1 && sh == 0 && e == masks[j]! then go lo hi false los cnts anyOk maxSpan
        else
          let q := if s == 1 then e - sh else (e - sh) / s
          if q == UInt64.ofNat 0xFFFFFFFFFFFFFFFF then go lo hi false los cnts anyOk maxSpan
          else go (max lo (q + 1)) hi ok los cnts anyOk maxSpan
    else
      let ok := ok && lo ≤ hi
      boundRows es kinds masks scales shifts signBits signeds hi0 n (i + 1) 0 0 hi0 true
        (los.push lo.toNat) (cnts.push (if ok then (hi - lo).toNat + 1 else 0)) (anyOk || ok)
        (if ok then max maxSpan (hi - lo) else maxSpan)
  else (los, cnts, anyOk, maxSpan)
termination_by (n - i, kinds.size - j)

/-- Per row, the range of input `v` by the conjuncts of `ks` that bound it by terms of the joined
inputs (`solver.bounds`): `lo`, `cnt` (values from `lo`, 0 where none), the largest span of a row
with values, the conjuncts used and the work; `none` for a term wider than 64 bits. -/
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
  let mut used := #[]
  let mut es := #[]
  let mut kinds := #[]
  let mut scales : Array UInt64 := #[]
  let mut shifts : Array UInt64 := #[]
  let mut signeds : Array Bool := #[]
  let mut signBits : Array UInt64 := #[]
  for k in ks do
    if let some b := t.bound k v ext then
      if subset (t.freeVars b.e) keys then
        used := used.push k; kinds := kinds.push b.kind; es := es.push b.e
        scales := scales.push b.scale.toUInt64
        shifts := shifts.push b.shift.toUInt64
        signeds := signeds.push b.signed
        signBits := signBits.push (if b.signed then (1 : UInt64) <<< (b.aw - 1).toUInt64 else 0)
  -- numpy keeps the bounds in 64 bits
  if (t.nodes[v]!).w > 64 then return none
  if es.isEmpty then
    return some { lo := .replicate r.n 0, cnt := .replicate r.n (hi0 + 1), anyOk := r.n > 0,
                  maxSpan := if r.n > 0 then hi0 else 0, used, work := 0 }
  let (size, wmax) := t.topoSize es
  if wmax > 64 then return none
  let masks := es.map (mask ·.w |>.toUInt64)
  let ranges (ev : Ev) := Id.run do
    let mut acc := (Array.mkEmpty r.n, Array.mkEmpty r.n, false, 0)
    let mut vals := #[]
    for k in [0:(r.n + CHUNK - 1) / CHUNK] do
      let len := min CHUNK (r.n - k * CHUNK)
      let (los, cnts, anyOk, maxSpan) := acc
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

inductive Ext where
  | rows (r : Rows) (work : Nat)
  /-- Too much work or too many rows, or a term wider than 64 bits. -/
  | fail (work : Nat)
  /-- An input has too many values and no upper bound. -/
  | unbounded

/-- The rows where every conjunct of `ks` (whose inputs are joined) holds, and the work;
`none` if that is more work than `budget`, `some none` for a term wider than 64 bits
(`solver._filter`). -/
def Tab.filter (t : Tab) (r : Rows) (ks : Array Tm) (budget : Nat) (check := false) (id := 0) :
    StateM Tables (Option (Option (Rows × Nat))) := do
  let (cnt, wmax) := t.topoSize ks
  let work := ROW_WORK * r.n * cnt
  if work > budget then return none
  -- Python evaluates `bv.And(*ks)`: a constant false conjunct makes it false
  if ks.any (·.cv? == some 0) then
    return some (some ({ r with cols := r.cols.map ({ · with data := .empty }), n := 0 }, work))
  if wmax > 64 then return some none
  let (keep, kept) := (← Ev.compile t r ks (if check then 1 else TABLE_RATIO) id).keep r.cols r.n
  let kept := if check && (keep, kept) != (Ev.build t r.colOf ks).keep r.cols r.n then
      panic! "tool bug, please report: a join's rows differ on tables and on rows" else kept
  if kept == r.n then return some (some (r, work))
  if kept == 0 then return some (some ({ r with cols := r.cols.map ({ · with data := .empty }), n := 0 }, work))
  return some (some (r.select keep kept, work))

/-- `rows` joined with the inputs the conjuncts `todo` add, filtered by them
(`solver.extend`). The input with the fewest values is joined first (ties: by name), but one
that lets a conjunct be applied goes before, and one that an equation will define once the
inputs of its other side are joined waits for them. -/
def Tab.extend (t : Tab) (rows : Rows) (todo : Array Tm) (check := false) (id := 0)
    (ext := false) : StateM Tables Ext := do
  let mut r := rows
  let mut id := id      -- the number of `r` (`Ev.compile`), 0 once it changed
  let mut todo := todo
  let mut keys : Std.HashSet Nat := Std.HashSet.ofArray r.vars
  let mut fvs : Std.HashSet Nat := {}
  for k in todo do
    for v in t.freeVars k do fvs := fvs.insert v
  let mut new := (fvs.toArray.filter (!keys.contains ·)).qsort fun a b =>
    t.varName a < t.varName b || (t.varName a == t.varName b && a < b)
  for v in new do
    if t.varHi v + 1 ≥ ENUM_LIMIT && !todo.any (fun k => match t.bound k v ext with
        | some b => b.kind == .eq || b.kind == .hi || b.kind == .hiLt
        | none => false) then
      return .unbounded
  let budget := ROW_WORK * ENUM_LIMIT
  let mut work := 0
  repeat
    let ready := todo.filter fun k => subset (t.freeVars k) keys
    if !ready.isEmpty then
      todo := todo.filter fun k => !subset (t.freeVars k) keys
      match ← t.filter r ready (budget - work) check id with
      | none => return .fail work
      | some none => return .fail work
      | some (some (r', w)) => r := r'; id := 0; work := work + w
    if new.isEmpty then return .rows r work
    let mut best : Option ((Bool × Bool × Nat) × Nat × Range) := none
    for v in new do
      let some b ← t.bounds v todo r keys check id ext | return .fail work
      work := work + b.work
      if work > budget then return .fail work
      if b.anyOk && b.maxSpan ≥ ENUM_LIMIT then continue
      let total := b.cnt.foldl (· + ·) 0
      -- an input an equation will define (v == e, e not joined yet) waits; one that lets a
      -- conjunct be applied goes first
      let rest := todo.filter (!b.used.contains ·)
      let later := b.maxSpan > 0 && rest.any (fun k => match t.bound k v ext with
        | some bd => bd.kind == .eq
        | none => false)
      let known := keys.insert v
      let key := (later, !rest.any fun k => subset (t.freeVars k) known, total)
      let better := match best with
        | none => true
        | some (k, _, _) => (!key.1 && k.1) || (key.1 == k.1 && ((!key.2.1 && k.2.1) ||
            (key.2.1 == k.2.1 && key.2.2 < k.2.2)))
      if better then best := some (key, v, b)
    let some ((_, _, total), v, b) := best | return .fail work
    todo := todo.filter (!b.used.contains ·)
    -- the rest is evaluated at least once on these rows; they fit in memory
    let size := itemSize (t.nodes[v]!).w
    let row := r.cols.foldl (· + ·.size) 0 + size
    if work + ROW_WORK * total * (t.topoSize todo).1 > budget || total * row > ROWS_CAP then
      return .fail work
    -- row i of the source gives cnt[i] rows, with v = lo[i], lo[i] + 1, ...
    let mut cols := #[]
    for c in r.cols do
      let mut d := ByteArray.emptyWithCapacity (total * c.size)
      for i in [0:r.n] do d := pushCopies d c.size (c.get i) b.cnt[i]!
      cols := cols.push { c with data := d }
    let mut d := ByteArray.emptyWithCapacity (total * size)
    let mut vlo := t.varHi v
    let mut vhi := 0
    for i in [0:r.n] do
      let lo := b.lo[i]!
      let cnt := b.cnt[i]!
      if cnt > 0 then vlo := min vlo lo; vhi := max vhi (lo + cnt - 1)
      for k in [0:cnt] do d := pushVal d size (lo + k)
    id := 0
    r := { vars := r.vars.push v, cols := cols.push { size, data := d, lo := min vlo vhi, hi := vhi },
           n := total }
    keys := keys.insert v
    new := new.filter (· != v)
  return .fail work

/-! ## The solver -/

inductive Result where
  | sat | unsat | unknown
  deriving BEq, Repr, Inhabited

/-- A level's rows: not computed or not kept, cannot be enumerated, or the rows (and their
number in `Solver.memo`). -/
inductive Level where
  | none | fail | rows (r : Rows) (id : Nat)
  deriving Inhabited

/-- Bytes of rows, and answers, `Solver.memo` keeps. -/
def MEMO_CAP : Nat := ROWS_CAP
def MEMO_ENTRIES : Nat := 1 <<< 14
/-- Maximum cached SAT/UNSAT query results in `Solver.satCache` and `Solver.alphaSatCache`. -/
def SAT_CACHE_CAP : Nat := 4096
/-- Maximum concrete SAT models retained in `Solver.modelPool` ring buffer. -/
def SOLVER_MODEL_POOL_CAP : Nat := 64
/-- Maximum small proven-UNSAT canonical conjunct subsets retained in `Solver.unsatCache`. -/
def UNSAT_CACHE_CAP : Nat := 256
/-- Maximum conjunct count for an UNSAT subset recorded in `Solver.unsatCache`. -/
def UNSAT_SUBSET_MAX_LEN : Nat := 8

/-- A model: a value per input node (a missing one is 0). -/
abbrev Model := Std.HashMap Nat Nat

/-- Deterministic strict order on `Tm` used by `Tab.canonKey` and `isSortedSubset`. -/
def tmLt (a b : Tm) : Bool :=
  if a.w != b.w then a.w < b.w
  else match a.a, b.a with
    | .imm x, .imm y => x < y
    | .imm _, .node _ => true
    | .node _, .imm _ => false
    | .node x, .node y => x < y

/-- Canonical, order-independent key for a conjunction of Boolean terms. -/
def Tab.canonKey (t : Tab) (cs : Array Tm) : Array Tm :=
  (t.conjSet cs).qsort tmLt

private def isSortedSubsetAux (sub sup : Array Tm) (i j : Nat) : Bool :=
  if hi : i < sub.size then
    if hj : j < sup.size then
      let a := sub[i]
      let b := sup[j]
      if a == b then isSortedSubsetAux sub sup (i + 1) (j + 1)
      else if tmLt b a then isSortedSubsetAux sub sup i (j + 1)
      else false
    else false
  else true
termination_by (sub.size - i) + (sup.size - j)

/-- Linear-time subset check on canonical sorted conjunct arrays (`sub ⊆ sup`). -/
def isSortedSubset (sub sup : Array Tm) : Bool :=
  if sub.size > sup.size then false
  else isSortedSubsetAux sub sup 0 0

private theorem isSortedSubsetAux_sound (sub sup : Array Tm) (i j : Nat)
    (h : isSortedSubsetAux sub sup i j = true) :
    ∀ k (hk : k < sub.size), i ≤ k → ∃ l, ∃ (_ : l < sup.size), (sub[k] == sup[l]) = true := by
  unfold isSortedSubsetAux at h
  split at h
  · rename_i hi
    split at h
    · rename_i hj
      dsimp only at h
      split at h
      · rename_i heq
        intro k hk hik
        by_cases hki : k = i
        · subst hki; exact ⟨j, hj, heq⟩
        · exact isSortedSubsetAux_sound sub sup (i + 1) (j + 1) h k hk (by omega)
      · split at h
        · exact isSortedSubsetAux_sound sub sup i (j + 1) h
        · cases h
    · cases h
  · rename_i hni
    intro k hk hik; omega
termination_by (sub.size - i) + (sup.size - j)

/-- Unconditional soundness of `isSortedSubset`: whenever `isSortedSubset sub sup = true`,
every conjunct in `sub` appears in `sup` (`S ⊆ C ∧ UNSAT(S) → UNSAT(C)`). -/
theorem isSortedSubset_sound (sub sup : Array Tm) (h : isSortedSubset sub sup = true) :
    ∀ k (hk : k < sub.size), ∃ l, ∃ (_ : l < sup.size), (sub[k] == sup[l]) = true := by
  unfold isSortedSubset at h
  split at h
  · cases h
  · intro k hk
    exact isSortedSubsetAux_sound sub sup 0 0 h k hk (Nat.zero_le k)

/-- Alpha-canonical representation of a conjunction of terms: all `.var` nodes are renamed to
canonical indices `0, 1, ...` in deterministic traversal order while preserving bit widths `w`,
and all internal nodes are renumbered to `0, 1, ...`. -/
structure AlphaKey where
  nodes : Array Node
  roots : Array (Nat × Arg)
  deriving BEq, Hashable, Inhabited, Repr

private def opRank : Op → Nat × Nat
  | .var => (0, 0)
  | .const v => (1, v)
  | .add => (2, 0)
  | .sub => (3, 0)
  | .mul => (4, 0)
  | .udiv => (5, 0)
  | .urem => (6, 0)
  | .sdiv => (7, 0)
  | .srem => (8, 0)
  | .smod => (9, 0)
  | .neg => (10, 0)
  | .and => (11, 0)
  | .or => (12, 0)
  | .xor => (13, 0)
  | .not => (14, 0)
  | .shl => (15, 0)
  | .lshr => (16, 0)
  | .ashr => (17, 0)
  | .zext => (18, 0)
  | .sext => (19, 0)
  | .extract lo => (20, lo)
  | .concat => (21, 0)
  | .ite => (22, 0)
  | .eq => (23, 0)
  | .ult => (24, 0)
  | .ule => (25, 0)
  | .slt => (26, 0)
  | .sle => (27, 0)

private def argLt : Arg → Arg → Bool
  | .imm x, .imm y => x < y
  | .imm _, .node _ => true
  | .node _, .imm _ => false
  | .node x, .node y => x < y

private def nodeLt (a b : Node) : Bool :=
  let (ra1, ra2) := opRank a.op
  let (rb1, rb2) := opRank b.op
  if ra1 != rb1 then ra1 < rb1
  else if ra2 != rb2 then ra2 < rb2
  else if a.w != b.w then a.w < b.w
  else if a.aw != b.aw then a.aw < b.aw
  else if a.a != b.a then argLt a.a b.a
  else if a.b != b.b then argLt a.b b.b
  else argLt a.c b.c

private def alphaKeyLt (a b : AlphaKey) : Bool := Id.run do
  if a.nodes.size != b.nodes.size then return a.nodes.size < b.nodes.size
  for i in [0:a.nodes.size] do
    if a.nodes[i]! != b.nodes[i]! then
      return nodeLt a.nodes[i]! b.nodes[i]!
  if a.roots.size != b.roots.size then return a.roots.size < b.roots.size
  for i in [0:a.roots.size] do
    let (wa, aa) := a.roots[i]!
    let (wb, ab) := b.roots[i]!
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
        let vi := st.varOrder.size
        let ci := st.nodes.size
        let cn : Node := { op := .var, w := n.w, a := .imm vi }
        (.node ci, {
          nodes := st.nodes.push cn
          nodeMap := st.nodeMap.insert i ci
          varOrder := st.varOrder.push i
          ok := st.ok
        })
      else
        let ar := arity n.op
        let (ca, st) :=
          if ar ≥ 1 then
            match n.a with
            | .imm v => (.imm v, st)
            | .node j => if _hj : j < i then alphaVisit t j st else (.imm 0, { st with ok := false })
          else (.imm 0, st)
        let (cb, st) :=
          if ar ≥ 2 then
            match n.b with
            | .imm v => (.imm v, st)
            | .node j => if _hj : j < i then alphaVisit t j st else (.imm 0, { st with ok := false })
          else (.imm 0, st)
        let (cc, st) :=
          if ar ≥ 3 then
            match n.c with
            | .imm v => (.imm v, st)
            | .node j => if _hj : j < i then alphaVisit t j st else (.imm 0, { st with ok := false })
          else (.imm 0, st)
        let ci := st.nodes.size
        let cn : Node := { op := n.op, w := n.w, aw := n.aw, a := ca, b := cb, c := cc }
        (.node ci, { st with nodes := st.nodes.push cn, nodeMap := st.nodeMap.insert i ci })
    else (.imm 0, { st with ok := false })
termination_by i

private def alphaVisitTm (t : Tab) (c : Tm) (st : AlphaState) : (Nat × Arg) × AlphaState :=
  match c.a with
  | .imm v => ((c.w, .imm v), st)
  | .node i =>
    let (ca, st) := alphaVisit t i st
    ((c.w, ca), st)

private def alphaCanonSingle (t : Tab) (c : Tm) : AlphaKey × Nat × Bool :=
  let (r, st) := alphaVisitTm t c {}
  ({ nodes := st.nodes, roots := #[r] }, st.varOrder.size, st.ok)

/-- Tamarin-style alpha-canonical key builder: flattens and sorts conjuncts by structural shape
(independent of raw `.var` node IDs), then renames free `.var` indices to `0, 1, ...` in
deterministic traversal order while preserving bit widths. Returns `(key, varOrder)` where
`varOrder[vi]` is the original `.var` node ID for canonical variable `vi`, or `none` if the term
table is not well-formed DAG order. -/
def Tab.alphaCanonKey (t : Tab) (cs : Array Tm) : Option (AlphaKey × Array Nat) := Id.run do
  let flat := t.canonKey cs
  let mut tagged : Array (Tm × AlphaKey × Nat) := Array.mkEmpty flat.size
  for c in flat do
    let (sk, nvars, ok) := alphaCanonSingle t c
    if !ok then return none
    tagged := tagged.push (c, sk, nvars)
  let sorted := tagged.qsort fun (c1, k1, v1) (c2, k2, v2) =>
    if v1 != v2 then v1 > v2
    else if k1 != k2 then alphaKeyLt k1 k2
    else tmLt c1 c2
  let mut st : AlphaState := {}
  let mut roots : Array (Nat × Arg) := Array.mkEmpty sorted.size
  for (c, _, _) in sorted do
    let (r, st') := alphaVisitTm t c st
    st := st'
    roots := roots.push r
  if !st.ok then return none
  return some ({ nodes := st.nodes, roots }, st.varOrder)

/-- Extract canonical variable values ordered by `varOrder` from a concrete `Model`. -/
def extractCanonModel (varOrder : Array Nat) (m : Model) : Array Nat :=
  varOrder.map (fun v => m.getD v 0)

/-- Inverse-remap a canonical model back onto original `.var` node IDs using `varOrder`. -/
def remapCanonModel (varOrder : Array Nat) (canonVals : Array Nat) : Model := Id.run do
  let mut m : Model := {}
  let lim := min varOrder.size canonVals.size
  for i in [0:lim] do
    m := m.insert varOrder[i]! canonVals[i]!
  return m

/-- Restrict `m` to the free variables actually occurring in `cs`. -/
def Tab.restrictModel (t : Tab) (cs : Array Tm) (m : Model) : Model := Id.run do
  let mut out : Model := {}
  for c in cs do
    for v in t.freeVars c do
      if let some val := m.get? v then
        out := out.insert v val
  return out

/-- A stack of Boolean constraints and satisfiability queries on it. -/
structure Solver where
  /-- symbcheck's options (CaDiCaL, its time limit) -/
  opts : Opts
  conflicts : Nat := CONFLICTS
  /-- the constraints, bottom first -/
  cs : Array Tm := #[]
  /-- per level (0: no constraint) -/
  rows : Array Level := #[.rows {} 0]
  /-- `check`ed term -> its rows on the top level, and their number -/
  tried : Std.HashMap Tm (Rows × Nat) := {}
  /-- `extend`'s answers by the number of the rows joined and the conjuncts, with the number
  of their rows: the same join again (a branch's other side, explored later) is not evaluated
  again; its work counts again -/
  memo : Std.HashMap (Nat × Array Tm) (Ext × Nat) := {}
  memoSize : Nat := 0
  /-- the next number of rows -/
  ids : Nat := 1
  tables : Tables := {}
  /-- evaluate every join on tables and on rows, and panic where they differ (`symbenum
  --check-tables`) -/
  checkTables : Bool := false
  /-- recognize signed (`slt`/`sle`) and non-wrapping affine (`a * v + b`) enumeration bounds -/
  extBounds : Bool := true
  /-- cache canonical SAT/UNSAT symbcheck answers across identical & alpha-equivalent queries -/
  useSatCache : Bool := true
  satCache : Std.HashMap (Array Tm) (Result × Model) := {}
  /-- Tamarin-style alpha-canonical SAT/UNSAT cache (`AlphaKey → (Result, canonical var values)`) -/
  alphaSatCache : Std.HashMap AlphaKey (Result × Array Nat) := {}
  /-- bounded ring buffer of concrete SAT models (cap `SOLVER_MODEL_POOL_CAP = 64`), always verified via
  `Tab.value` on every conjunct before acceptance -/
  modelPool : Array Model := #[]
  modelPoolNext : Nat := 0
  /-- bounded ring buffer of small proven-UNSAT canonical conjunct subsets (cap `UNSAT_CACHE_CAP = 256`) -/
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
  /-- the part of `work` symbcheck queries took -/
  symbWork : Nat := 0

def Solver.push (s : Solver) (c : Tm) : Solver :=
  let r := s.tried.get? c
  let s := { s with tried := {}, cs := s.cs.push c }
  match r with
  | some (r, id) =>
    if s.kept + r.size ≤ ROWS_CAP then { s with kept := s.kept + r.size, rows := s.rows.push (.rows r id) }
    else { s with rows := s.rows.push .none }
  | none => { s with rows := s.rows.push .none }

def Solver.pop (s : Solver) (k : Nat := 1) : Solver := Id.run do
  let mut s := { s with tried := {} }
  for _ in [0:k] do
    let kept := match s.rows.back! with
      | .rows r _ => s.kept - r.size
      | _ => s.kept
    s := { s with cs := s.cs.pop, rows := s.rows.pop, kept }
  return s

/-- `t.extend r todo` for the rows `r` numbered `id`, and the number of its rows: from `memo`
when the same join was made before. -/
def Solver.extend (s : Solver) (t : Tab) (r : Rows) (id : Nat) (todo : Array Tm) : Ext × Nat × Solver :=
  match s.memo.get? (id, todo) with
  | some (e, i) => (e, i, s)
  | none =>
    let (e, tables) := (t.extend r todo s.checkTables id s.extBounds).run s.tables
    let s := { s with tables }
    let size := match e with
      | .rows r _ => r.size
      | _ => 0
    let s := if s.memoSize + size > MEMO_CAP || s.memo.size ≥ MEMO_ENTRIES then
        { s with memo := {}, memoSize := 0 } else s
    let s := if size ≤ MEMO_CAP then
        { s with memo := s.memo.insert (id, todo) (e, s.ids), memoSize := s.memoSize + size }
      else s
    (e, s.ids, { s with ids := s.ids + 1 })

/-- The rows of level `i` (none: cannot enumerate) and their number, joined from the nearest level below with
rows in one `extend` (it orders the inputs of all those levels together). A level that cannot be
enumerated stays so for the levels above it, unless an input had no bound yet (a size whose
bound a later level gives): then a later level tries (`Solver._rows`). -/
def Solver.levelRows (s : Solver) (t : Tab) (i : Nat) : Option (Rows × Nat) × Solver := Id.run do
  match s.rows[i]! with
  | .rows r id => return (some (r, id), s)
  | .fail => return (none, s)
  | .none => pure ()
  let mut j := i - 1
  while j > 0 && s.rows[j]! matches .none do j := j - 1
  match s.rows[j]! with
  | .rows rj idj =>
    match s.extend t rj idj (t.conjSet (s.cs.extract j i)) with
    | (.unbounded, _, s) => return (none, s)
    | (.fail w, _, s) => return (none, { s with work := s.work + w, rows := s.rows.set! i .fail })
    | (.rows r w, id, s) =>
      let s := { s with work := s.work + w }
      if s.kept + r.size ≤ ROWS_CAP then
        return (some (r, id), { s with kept := s.kept + r.size, rows := s.rows.set! i (.rows r id) })
      return (some (r, id), s)
  | _ => return (none, { s with rows := s.rows.set! i .fail })

/-- Partition canonical conjuncts `cs` into variable-independent connected components using
`Tab.freeVars`. Constant constraints (0 free variables) are evaluated immediately: returns `none`
when any constant conjunct evaluates to 0 (trivially UNSAT), else `some components`. -/
def Tab.independentComponents (t : Tab) (cs : Array Tm) : Option (Array (Array Tm)) := Id.run do
  let mut active : Array (Tm × Array Nat) := #[]
  for c in cs do
    let fvs := t.freeVars c
    if fvs.isEmpty then
      if t.value (fun _ => 0) c == 0 then
        return none
    else
      active := active.push (c, fvs)
  let n := active.size
  if n ≤ 1 then
    return some (if n == 0 then #[] else #[#[active[0]!.1]])
  -- Map each free variable to the list of constraint indices mentioning it.
  let mut varToCs : Std.HashMap Nat (Array Nat) := {}
  for i in [0:n] do
    for v in active[i]!.2 do
      varToCs := varToCs.insert v ((varToCs.getD v #[]).push i)
  let mut visited : Array Bool := Array.replicate n false
  let mut comps : Array (Array Tm) := #[]
  for start in [0:n] do
    if !visited[start]! then
      let mut queue : Array Nat := #[start]
      visited := visited.set! start true
      let mut head : Nat := 0
      let mut comp : Array Tm := #[]
      while head < queue.size do
        let idx := queue[head]!
        head := head + 1
        let (c, fvs) := active[idx]!
        comp := comp.push c
        for v in fvs do
          for nb in varToCs.getD v #[] do
            if !visited[nb]! then
              visited := visited.set! nb true
              queue := queue.push nb
      comps := comps.push (t.canonKey comp)
  return some comps

/-- KLEE constraint-independence slicer: given path constraints `cs` and a target query `target`,
returns the canonical subset of conjuncts from `cs ++ #[target]` in the variable-connected
component reachable from `target`'s free variables (plus `target`'s own conjuncts, or a single
constant-false conjunct if one is present). -/
def Tab.sliceIndependent (t : Tab) (cs : Array Tm) (target : Tm) : Array Tm := Id.run do
  let targetConjs := t.canonKey #[target]
  let csConjs := t.canonKey cs
  for c in targetConjs do
    if (t.freeVars c).isEmpty && t.value (fun _ => 0) c == 0 then
      return #[c]
  for c in csConjs do
    if (t.freeVars c).isEmpty && t.value (fun _ => 0) c == 0 then
      return #[c]
  let mut varQueue : Array Nat := #[]
  let mut seenVars : Std.HashSet Nat := {}
  for c in targetConjs do
    for v in t.freeVars c do
      if !seenVars.contains v then
        seenVars := seenVars.insert v
        varQueue := varQueue.push v
  if varQueue.isEmpty then
    return targetConjs
  let n := csConjs.size
  let mut varToCs : Std.HashMap Nat (Array Nat) := {}
  for i in [0:n] do
    for v in t.freeVars csConjs[i]! do
      varToCs := varToCs.insert v ((varToCs.getD v #[]).push i)
  let mut seenCs : Array Bool := Array.replicate n false
  let mut out : Array Tm := targetConjs
  let mut head : Nat := 0
  while head < varQueue.size do
    let v := varQueue[head]!
    head := head + 1
    for idx in varToCs.getD v #[] do
      if !seenCs[idx]! then
        seenCs := seenCs.set! idx true
        let c := csConjs[idx]!
        out := out.push c
        for w in t.freeVars c do
          if !seenVars.contains w then
            seenVars := seenVars.insert w
            varQueue := varQueue.push w
  return t.canonKey out

/-- Insert into `s.satCache`, clearing on overflow past `SAT_CACHE_CAP`. -/
def Solver.insertSatCache (s : Solver) (key : Array Tm) (res : Result) (m : Model) : Solver :=
  let cache := if s.satCache.size ≥ SAT_CACHE_CAP then {} else s.satCache
  { s with satCache := cache.insert key (res, m) }

/-- Insert into `s.alphaSatCache`, clearing on overflow past `SAT_CACHE_CAP`. -/
def Solver.insertAlphaCache (s : Solver) (key : AlphaKey) (res : Result) (canonVals : Array Nat) : Solver :=
  let cache := if s.alphaSatCache.size ≥ SAT_CACHE_CAP then {} else s.alphaSatCache
  { s with alphaSatCache := cache.insert key (res, canonVals) }

/-- Record a concrete SAT model into the bounded ring buffer `s.modelPool` (cap `SOLVER_MODEL_POOL_CAP = 64`). -/
def Solver.recordModel (s : Solver) (m : Model) : Solver :=
  if m.isEmpty then s
  else if s.modelPool.size < SOLVER_MODEL_POOL_CAP then
    { s with modelPool := s.modelPool.push m }
  else
    let idx := s.modelPoolNext % SOLVER_MODEL_POOL_CAP
    { s with
      modelPool := s.modelPool.set! idx m
      modelPoolNext := (idx + 1) % SOLVER_MODEL_POOL_CAP }

/-- Search `s.modelPool` for a model that concretely satisfies every conjunct in `cs` via `Tab.value`.
Zero-FP safe: a model is ONLY returned when `cs.all (t.value (m.getD · 0) · == 1)` holds. -/
def Solver.tryModelPool (s : Solver) (t : Tab) (cs : Array Tm) : Option Model := Id.run do
  let n := s.modelPool.size
  for off in [0:n] do
    let idx := (s.modelPoolNext + n - 1 - off) % n
    let m := s.modelPool[idx]!
    if cs.all (t.value (m.getD · 0) · == 1) then
      return some m
  return none

/-- Record a small proven-UNSAT canonical conjunct subset into `s.unsatCache` (cap `UNSAT_CACHE_CAP = 256`).
Never inserts empty subsets. -/
def Solver.recordUnsat (s : Solver) (sub : Array Tm) : Solver :=
  if sub.isEmpty || sub.size > UNSAT_SUBSET_MAX_LEN then s
  else if s.unsatCache.any (· == sub) then s
  else if s.unsatCache.size < UNSAT_CACHE_CAP then
    { s with unsatCache := s.unsatCache.push sub }
  else
    let idx := s.unsatCacheNext % UNSAT_CACHE_CAP
    { s with
      unsatCache := s.unsatCache.set! idx sub
      unsatCacheNext := (idx + 1) % UNSAT_CACHE_CAP }

/-- True when some small proven-UNSAT subset `S ∈ s.unsatCache` satisfies `S ⊆ flat`
(sound by `isSortedSubset_sound`: `S ⊆ C ∧ UNSAT(S) → UNSAT(C)`). -/
def Solver.hasUnsatSubset (s : Solver) (flat : Array Tm) : Bool :=
  s.unsatCache.any fun sub => !sub.isEmpty && isSortedSubset sub flat

/-- Single-query symbcheck call with optional exact, UNSAT-subset, alpha-canonical, and concrete
model-pool caching/reuse. -/
private def Solver.solveRaw (s : Solver) (t : Tab) (cs : Array Tm) (cacheKey? : Option (Array Tm)) :
    IO (Result × Model × Solver) := do
  if let some key := cacheKey? then
    if let some (res, m) := s.satCache.get? key then
      if res == .unsat then
        return (.unsat, {}, { s with satCacheHits := s.satCacheHits + 1 })
      else if res == .sat && cs.all (t.value (m.getD · 0) · == 1) then
        return (.sat, m, { s with satCacheHits := s.satCacheHits + 1 })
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
    if let some mRaw := s.tryModelPool t cs then
      let m := t.restrictModel cs mRaw
      if cs.all (t.value (m.getD · 0) · == 1) then
        let s := s.insertSatCache key .sat m
        let s := match t.alphaCanonKey key with
          | some (akey, varOrder) => s.insertAlphaCache akey .sat (extractCanonModel varOrder m)
          | none => s
        return (.sat, m, { s with modelPoolHits := s.modelPoolHits + 1 })
  let (p, ins) := t.query cs
  let ans ← AIRLean.Symb.solve { s.opts with conflicts := some s.conflicts } p
  let w := QUERY_WORK + CLAUSE_WORK * ans.clauses
  let s := { s with symbcheck := s.symbcheck + 1, work := s.work + w, symbWork := s.symbWork + w }
  let store (s : Solver) (res : Result) (m : Model) : Solver :=
    match cacheKey? with
    | some key =>
      let s := s.insertSatCache key res m
      let s := match t.alphaCanonKey key with
        | some (akey, varOrder) =>
          let vals := if res == .sat then extractCanonModel varOrder m else #[]
          s.insertAlphaCache akey res vals
        | none => s
      if res == .sat then s.recordModel m
      else if res == .unsat then s.recordUnsat key
      else s
    | none => s
  match ans with
  | .valid .. => return (.unsat, {}, store s .unsat {})
  | .invalid model _ =>
    let node : Std.HashMap Nat Nat := Std.HashMap.ofList ins.toList
    let m : Model := model.foldl (fun m (k, v) => m.insert (node.getD k 0) v) {}
    unless cs.all (t.value (m.getD · 0) · == 1) do
      throw (IO.userError s!"tool bug, please report: symbcheck's model does not satisfy the query")
    return (.sat, m, store s .sat m)
  | .unknown .. =>
    let w := CONFLICT_WORK * s.conflicts
    return (.unknown, {}, { s with work := s.work + w, symbWork := s.symbWork + w })
  | .error e =>
    throw (IO.userError s!"tool bug, please report: symbcheck rejects a query of the symbolic engine: {e}")

/-- symbcheck's answer to the conjunction of `cs`; a model that does not satisfy it, or an
`error` answer, is a tool bug (an IO error). When `useSatCache` is enabled, checks exact `satCache`,
`unsatCache` (UNSAT-subset pruning), `alphaSatCache` (alpha-canonical reuse with concrete model
verification), `modelPool` (concrete pre-SAT model reuse), and partitions `cs` into
variable-independent connected components (KLEE constraint independence) caching per component. -/
def Solver.solve (s : Solver) (t : Tab) (cs : Array Tm) : IO (Result × Model × Solver) := do
  if !s.useSatCache then
    return ← s.solveRaw t cs none
  let flat := t.canonKey cs
  if let some (res, m) := s.satCache.get? flat then
    if res == .unsat then
      return (.unsat, {}, { s with satCacheHits := s.satCacheHits + 1 })
    else if res == .sat && cs.all (t.value (m.getD · 0) · == 1) then
      return (.sat, m, { s with satCacheHits := s.satCacheHits + 1 })
  if s.hasUnsatSubset flat then
    return (.unsat, {}, { s with satCacheHits := s.satCacheHits + 1, unsatCacheHits := s.unsatCacheHits + 1 })
  if let some (akey, varOrder) := t.alphaCanonKey flat then
    if let some (res, canonVals) := s.alphaSatCache.get? akey then
      if res == .unsat then
        let s := (s.insertSatCache flat .unsat {}).recordUnsat flat
        return (.unsat, {}, { s with satCacheHits := s.satCacheHits + 1, alphaCacheHits := s.alphaCacheHits + 1 })
      else if res == .sat then
        let m := remapCanonModel varOrder canonVals
        if cs.all (t.value (m.getD · 0) · == 1) then
          let s := (s.insertSatCache flat .sat m).recordModel m
          return (.sat, m, { s with satCacheHits := s.satCacheHits + 1, alphaCacheHits := s.alphaCacheHits + 1 })
  match t.independentComponents flat with
  | none =>
    let s := (s.insertSatCache flat .unsat {}).recordUnsat flat
    return (.unsat, {}, s)
  | some comps =>
    if comps.isEmpty then
      return (.sat, {}, s)
    if comps.size == 1 then
      let (res, m, s) ← s.solveRaw t comps[0]! (some comps[0]!)
      if comps[0]! != flat && (res == .sat || res == .unsat) then
        let s := s.insertSatCache flat res m
        let s := match t.alphaCanonKey flat with
          | some (akey, varOrder) =>
            let vals := if res == .sat then extractCanonModel varOrder m else #[]
            s.insertAlphaCache akey res vals
          | none => s
        return (res, m, s)
      return (res, m, s)
    let mut s := s
    let mut merged : Model := {}
    for comp in comps do
      let (res, m, s') ← s.solveRaw t comp (some comp)
      s := s'
      match res with
      | .unsat =>
        let s' := (s.insertSatCache flat .unsat {}).recordUnsat comp
        return (.unsat, {}, s')
      | .unknown =>
        return (.unknown, {}, s)
      | .sat =>
        for (k, v) in m.toList do
          merged := merged.insert k v
    unless cs.all (t.value (merged.getD · 0) · == 1) do
      throw (IO.userError s!"tool bug, please report: sliced symbcheck model does not satisfy the query")
    s := (s.insertSatCache flat .sat merged).recordModel merged
    s := match t.alphaCanonKey flat with
      | some (akey, varOrder) => s.insertAlphaCache akey .sat (extractCanonModel varOrder merged)
      | none => s
    return (.sat, merged, s)

/-- `sat` with a model, `unsat` or `unknown` for the stack and `extra` (`Solver.check`). -/
def Solver.check (s : Solver) (t : Tab) (extra : Option Tm := none) :
    IO (Result × Model × Solver) := do
  let (rows?, s) := s.levelRows t (s.rows.size - 1)
  let mut s := s
  if let some (rows, id) := rows? then
    let mut res := some rows
    if let some x := extra then
      let (e, id', s') := s.extend t rows id (t.conjSet #[x])
      s := s'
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
  -- KLEE `sliceIndependent`: when checking a target `extra` against a non-empty stack `s.cs`,
  -- solve the variable-connected slice of `extra` first so an UNSAT target immediately returns
  -- `.unsat` without invoking CaDiCaL on disconnected stack constraints.
  if s.useSatCache then
    if let some x := extra then
      if !s.cs.isEmpty then
        let allCs := s.cs.push x
        let flat := t.canonKey allCs
        let slice := t.sliceIndependent s.cs x
        if !slice.isEmpty && slice.size < flat.size then
          let (resS, mS, s') ← s.solve t slice
          match resS with
          | .unsat =>
            let s' := (s'.insertSatCache flat .unsat {}).recordUnsat slice
            return (.unsat, {}, s')
          | .unknown =>
            return (.unknown, {}, s')
          | .sat =>
            let rest := flat.filter fun c => !isSortedSubset #[c] slice
            if rest.isEmpty then
              return (.sat, mS, s')
            let (resR, mR, s'') ← s'.solve t rest
            match resR with
            | .unsat =>
              let s'' := (s''.insertSatCache flat .unsat {}).recordUnsat rest
              return (.unsat, {}, s'')
            | .unknown =>
              return (.unknown, {}, s'')
            | .sat =>
              let mut merged := mS
              for (k, v) in mR.toList do
                merged := merged.insert k v
              unless allCs.all (t.value (merged.getD · 0) · == 1) do
                throw (IO.userError s!"tool bug, please report: sliced check model does not satisfy the query")
              let s'' := (s''.insertSatCache flat .sat merged).recordModel merged
              let s'' := match t.alphaCanonKey flat with
                | some (akey, varOrder) => s''.insertAlphaCache akey .sat (extractCanonModel varOrder merged)
                | none => s''
              return (.sat, merged, s'')
  s.solve t (s.cs ++ extra.toArray)

end AIRLean.Symb.Search
