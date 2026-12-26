import AIRLean.Symb.Formula
import Std.Data.HashMap

/-!
# The search's bit-vector terms (stage C)

The terms stage C's search builds (`Symb.Search`): hash-consed nodes of `Symb.Formula` (so a
query is a `Symb.Prog` over them, which `symbcheck`'s solver decides), simplified as they are
built (constants folded, local identities, narrow arithmetic on zero-extended operands:
`Symb/Narrow.lean`). A term (`Tm`) is a width and an operand: an immediate below `2 ^ w` or a
node of the table (`Tab`). A node reads only earlier nodes, so the nodes a term reads, in
increasing order, are a topological order.

An input is a `var` node; its `a` field is its number (`Tab.vname`, `Tab.vhi`: its name and the
largest value it takes, its domain for enumeration). `value` and `columns` evaluate terms with
`Node.sem`'s meaning on `Nat`s (SMT-LIB QF_BV), for one environment and for columns of rows.
-/

namespace AIRLean.Symb.Search
open AIRLean.Symb

def mask (w : Nat) : Nat := 2 ^ w - 1

/-- A term: its width and an immediate or a node. -/
structure Tm where
  w : Nat
  a : Arg
  deriving BEq, Hashable, Inhabited, Repr

def Tm.c (v w : Nat) : Tm := ⟨w, .imm (v % 2 ^ w)⟩
def Tm.tt : Tm := ⟨1, .imm 1⟩
def Tm.ff : Tm := ⟨1, .imm 0⟩

/-- The value of a constant. -/
def Tm.cv? : Tm → Option Nat
  | ⟨_, .imm v⟩ => some v
  | _ => none

def Tm.isC (t : Tm) : Bool := t.cv?.isSome

def Tm.node? : Tm → Option Nat
  | ⟨_, .node i⟩ => some i
  | _ => none

/-- The term table. -/
structure Tab where
  nodes : Array Node := #[]
  map : Std.HashMap Node Nat := {}
  /-- Per node: the input nodes it reads, increasing. -/
  fv : Array (Array Nat) := #[]
  /-- Per input number (`Node.a` of a `var` node): its name and its largest value. -/
  vname : Array String := #[]
  vhi : Array Nat := #[]
  vars : Std.HashMap (String × Nat × Nat) Nat := {}

abbrev TM := StateM Tab

def Tab.node! (t : Tab) (i : Nat) : Node := t.nodes[i]!

/-- Union of two increasing arrays. -/
def union (a b : Array Nat) : Array Nat := Id.run do
  if a.isEmpty then return b
  if b.isEmpty then return a
  let mut out : Array Nat := Array.mkEmpty (a.size + b.size)
  let mut i := 0
  let mut j := 0
  while i < a.size || j < b.size do
    if j ≥ b.size || (i < a.size && a[i]! < b[j]!) then
      out := out.push a[i]!; i := i + 1
    else if i ≥ a.size || b[j]! < a[i]! then
      out := out.push b[j]!; j := j + 1
    else
      out := out.push a[i]!; i := i + 1; j := j + 1
  return out

def argFv (t : Tab) : Arg → Array Nat
  | .node i => t.fv[i]!
  | .imm _ => #[]

/-- The node `n` (hash-consed) as a term of width `n.w`. -/
def mk (n : Node) : TM Tm := modifyGet fun t =>
  match t.map.get? n with
  | some i => (⟨n.w, .node i⟩, t)
  | none =>
    let i := t.nodes.size
    let fv := if n.op == .var then #[i]
      else union (union (argFv t n.a) (argFv t n.b)) (argFv t n.c)
    (⟨n.w, .node i⟩, { t with nodes := t.nodes.push n, map := t.map.insert n i, fv := t.fv.push fv })

/-- The input of width `w` named `name` with largest value `hi` (its whole range by default). -/
def var (name : String) (w : Nat) (hi : Option Nat := none) : TM Tm := do
  let h := match hi with
    | some h => if h < mask w then h else mask w
    | none => mask w
  let t ← get
  match t.vars.get? (name, w, h) with
  | some i => pure ⟨w, .node i⟩
  | none =>
    let k := t.vname.size
    set { t with vname := t.vname.push name, vhi := t.vhi.push h }
    let r ← mk { op := .var, w, a := .imm k }
    modify fun t => { t with vars := t.vars.insert (name, w, h) r.node?.get! }
    pure r

def Tab.varName (t : Tab) (i : Nat) : String :=
  match t.nodes[i]!.a with
  | .imm k => t.vname[k]!
  | _ => ""

/-- The largest value of input node `i`. -/
def Tab.varHi (t : Tab) (i : Nat) : Nat :=
  match t.nodes[i]!.a with
  | .imm k => t.vhi[k]!
  | _ => 0

/-! ## Meaning on `Nat`s -/

def sx (v w : Nat) : Int := if w > 0 && v >>> (w - 1) % 2 == 1 then (v : Int) - 2 ^ w else v

def toW (x : Int) (w : Nat) : Nat := (x % (2 ^ w : Int)).toNat

/-- `bvsdiv`, `bvsrem`, `bvsmod` through the unsigned operation on magnitudes. -/
def sdivrem (op : Op) (x y w : Nat) : Nat :=
  let m := mask w
  let sxb := x >>> (w - 1) % 2
  let syb := y >>> (w - 1) % 2
  let ax := if sxb == 1 then (2 ^ w - x) % 2 ^ w else x
  let ay := if syb == 1 then (2 ^ w - y) % 2 ^ w else y
  match op with
  | .sdiv =>
    let q := if ay != 0 then ax / ay else m
    if sxb != syb then (2 ^ w - q) % 2 ^ w else q
  | _ =>
    let u := if ay != 0 then ax % ay else ax
    let negu := (2 ^ w - u) % 2 ^ w
    match op with
    | .srem => if sxb == 1 then negu else u
    | _ =>
      if u == 0 || sxb == syb then (if sxb == 1 then negu else u)
      else if sxb == 1 then (negu + y) % 2 ^ w else (u + y) % 2 ^ w

/-- A node's value from its operands' values (`x`, `y`, `z`: `a`, `b`, `c` at their widths). -/
def apply (n : Node) (x y z : Nat) : Nat :=
  let w := n.w
  let m := mask w
  match n.op with
  | .var | .const _ => 0
  | .add => (x + y) % 2 ^ w
  | .sub => (x + 2 ^ w - y) % 2 ^ w
  | .mul => (x * y) % 2 ^ w
  | .udiv => if y != 0 then x / y else m
  | .urem => if y != 0 then x % y else x
  | .sdiv | .srem | .smod => sdivrem n.op x y w
  | .neg => (2 ^ w - x) % 2 ^ w
  | .and => x &&& y
  | .or => x ||| y
  | .xor => x ^^^ y
  | .not => x ^^^ m
  | .shl => if y < w then (x <<< y) % 2 ^ w else 0
  | .lshr => if y < w then x >>> y else 0
  | .ashr => toW (sx x w >>> (min y w)) w
  | .zext => x % 2 ^ w
  | .sext => toW (sx x n.aw) w
  | .extract lo => (x >>> lo) % 2 ^ w
  | .concat => ((x <<< (w - n.aw)) ||| y) % 2 ^ w
  | .ite => if z % 2 == 1 then x else y
  | .eq => if x == y then 1 else 0
  | .ult => if x < y then 1 else 0
  | .ule => if x ≤ y then 1 else 0
  | .slt => if sx x n.aw < sx y n.aw then 1 else 0
  | .sle => if sx x n.aw ≤ sx y n.aw then 1 else 0

/-- The width node `n` reads its operand `a` at. -/
def wa (n : Node) : Nat :=
  match n.op with
  | .zext | .sext | .extract _ | .concat | .eq | .ult | .ule | .slt | .sle => n.aw
  | _ => n.w

def wb (n : Node) : Nat :=
  match n.op with
  | .concat => n.w - n.aw
  | .eq | .ult | .ule | .slt | .sle => n.aw
  | _ => n.w

/-- The nodes `ts` read, increasing (a topological order). -/
def Tab.cone (t : Tab) (ts : Array Tm) : Array Nat := Id.run do
  let mut seen : Std.HashSet Nat := {}
  let mut stack : Array Nat := ts.filterMap (·.node?)
  let mut out : Array Nat := #[]
  while !stack.isEmpty do
    let i := stack.back!
    stack := stack.pop
    if seen.contains i then continue
    seen := seen.insert i
    out := out.push i
    let n := t.nodes[i]!
    for a in [n.a, n.b, n.c] do
      if let .node j := a then
        if !seen.contains j then stack := stack.push j
  return out.qsort (· < ·)

def argVal (vals : Std.HashMap Nat Nat) (w : Nat) : Arg → Nat
  | .node i => (vals.getD i 0) % 2 ^ w
  | .imm v => v % 2 ^ w

def valueStep (t : Tab) (env : Nat → Nat) (vals : Std.HashMap Nat Nat) (i : Nat) :
    Std.HashMap Nat Nat :=
  let n := t.nodes[i]!
  let r := if n.op == .var then env i % 2 ^ n.w
    else apply n (argVal vals (wa n) n.a) (argVal vals (wb n) n.b) (argVal vals 1 n.c)
  vals.insert i r

/-- The value of `e` when input node `i` has value `env i` (masked to its width). -/
def Tab.value (t : Tab) (env : Nat → Nat) (e : Tm) : Nat :=
  match e.a with
  | .imm v => v
  | .node _ =>
    let vals := (t.cone #[e]).foldl (valueStep t env) {}
    argVal vals e.w e.a

/-! ## Builders (`airlean/symb/bv.py`) -/

def isCmp : Op → Bool
  | .eq | .ult | .ule | .slt | .sle => true
  | _ => false

def isComm : Op → Bool
  | .add | .mul | .and | .or | .xor | .eq => true
  | _ => false

def isNarrowOp : Op → Bool
  | .add | .mul | .shl | .udiv | .urem | .eq | .ult | .ule => true
  | _ => false

def Tab.op? (t : Tab) (x : Tm) : Option Op := x.node?.map (t.nodes[·]!.op)

/-- The operand of a zero extension. -/
def Tab.zextArg (t : Tab) (x : Tm) : Option Tm := do
  let i ← x.node?
  let n := t.nodes[i]!
  if n.op == .zext then some ⟨n.aw, n.a⟩ else none

/-- Bits `x`'s value needs. -/
def Tab.ew (t : Tab) (x : Tm) : Nat :=
  match x.cv? with
  | some v => max 1 (Nat.log2 v + 1)
  | none => match t.zextArg x with
    | some a => a.w
    | none => x.w

def notT (x : Tm) : TM Tm := do
  match x.cv? with
  | some v => pure (Tm.c (v ^^^ 1) 1)
  | none =>
    let t ← get
    let n := t.nodes[x.node?.get!]!
    if n.op == .not then pure ⟨1, n.a⟩ else mk { op := .not, w := 1, a := x.a }

def zextT (k : Nat) (x : Tm) : TM Tm := do
  if k == 0 then return x
  match x.cv? with
  | some v => pure (Tm.c v (x.w + k))
  | none =>
    match (← get).zextArg x with
    | some a => mk { op := .zext, w := x.w + k, aw := a.w, a := a.a }
    | none => mk { op := .zext, w := x.w + k, aw := x.w, a := x.a }

def sextT (k : Nat) (x : Tm) : TM Tm := do
  if k == 0 then return x
  match x.cv? with
  | some v => pure (Tm.c (toW (sx v x.w) (x.w + k)) (x.w + k))
  | none => mk { op := .sext, w := x.w + k, aw := x.w, a := x.a }

private def extractTAux (fuel : Nat) (hi lo : Nat) (x : Tm) : TM Tm := do
  let w := hi - lo + 1
  match fuel with
  | 0 => mk { op := .extract lo, w, aw := x.w, a := x.a }
  | fuel + 1 =>
    if lo == 0 && w == x.w then return x
    match x.cv? with
    | some v => return Tm.c (v >>> lo) w
    | none => pure ()
    let t ← get
    let n := t.nodes[x.node?.get!]!
    let a : Tm := ⟨n.aw, n.a⟩
    match n.op with
    | .extract p => extractTAux fuel (hi + p) (lo + p) a
    | .zext | .sext =>
      if hi < a.w then extractTAux fuel hi lo a
      else if n.op == .zext && lo ≥ a.w then pure (Tm.c 0 w)
      else if n.op == .zext then do
        let e ← extractTAux fuel (a.w - 1) lo a
        zextT (hi + 1 - a.w) e
      else mk { op := .extract lo, w, aw := x.w, a := x.a }
    | .concat =>
      let h : Tm := ⟨n.aw, n.a⟩
      let l : Tm := ⟨n.w - n.aw, n.b⟩
      if hi < l.w then extractTAux fuel hi lo l
      else if lo ≥ l.w then extractTAux fuel (hi - l.w) (lo - l.w) h
      else mk { op := .extract lo, w, aw := x.w, a := x.a }
    | _ => mk { op := .extract lo, w, aw := x.w, a := x.a }

/-- Bits `lo .. hi` of `x`. -/
def extractT (hi lo : Nat) (x : Tm) : TM Tm := do
  extractTAux ((← get).nodes.size + 1) hi lo x

/-- `x` (with `ew x ≤ k`) as a `k`-bit term. -/
def low (x : Tm) (k : Nat) : TM Tm := do
  match x.cv? with
  | some v => pure (Tm.c v k)
  | none =>
    let a := ((← get).zextArg x).getD x
    zextT (k - a.w) a

mutual

private def narrowAux (fuel : Nat) (op : Op) (x y : Tm) (w : Nat) : TM (Option Tm) := do
  match fuel with
  | 0 => return none
  | fuel + 1 =>
    let t ← get
    let ex := t.ew x
    let ey := t.ew y
    if (op == .eq || op == .ult || op == .ule) && (x.isC || y.isC) then
      if let some yv := y.cv? then
        if yv > mask ex then return some (Tm.c (if op != .eq then 1 else 0) 1)
      if let some xv := x.cv? then
        if xv > mask ey then return some Tm.ff
    let k? : Option Nat := match op with
      | .add => some (max ex ey + 1)
      | .mul => some (ex + ey)
      | .shl => y.cv?.map (ex + ·)
      | .udiv => if (y.cv?.getD 0) != 0 then some (max ex ey) else none
      | _ => some (max ex ey)
    let some k := k? | return none
    if k ≥ w then return none
    let r ← binAux fuel op (← low x k) (← low y k)
    if isCmp op then return some r
    return some (← zextT (w - k) r)

private def binAux (fuel : Nat) (op : Op) (x y : Tm) : TM Tm := do
  let w := x.w
  let rw := if isCmp op then 1 else w
  match fuel with
  | 0 => mk { op, w := rw, aw := if isCmp op then w else 0, a := x.a, b := y.a }
  | fuel + 1 =>
    match x.cv?, y.cv? with
    | some xv, some yv =>
      return Tm.c (apply { op, w := rw, aw := w } xv yv 0) rw
    | _, _ => pure ()
    let (x, y) :=
      if isComm op && (x.isC || (!y.isC && x.node?.getD 0 > y.node?.getD 0)) then (y, x) else (x, y)
    let t ← get
    if isNarrowOp op && ((t.zextArg x).isSome || (t.zextArg y).isSome) then
      if let some r ← narrowAux fuel op x y w then return r
    let m := mask w
    let yv := y.cv?
    let same := x == y
    let r? : Option Tm ← match op with
      | .add => pure (if yv == some 0 then some x else none)
      | .sub => pure (if yv == some 0 then some x else if same then some (Tm.c 0 w) else none)
      | .mul => pure (if yv == some 0 then some y else if yv == some 1 then some x else none)
      | .and => pure (if yv == some 0 then some y else if yv == some m || same then some x else none)
      | .or => pure (if yv == some 0 || same then some x else if yv == some m then some y else none)
      | .xor =>
        if yv == some 0 then pure (some x) else if same then pure (some (Tm.c 0 w))
        else if yv == some m && w == 1 then some <$> notT x else pure none
      | .shl | .lshr => pure (if yv == some 0 then some x
          else if (yv.map (fun v => decide (v ≥ w))).getD false then some (Tm.c 0 w) else none)
      | .ashr => pure (if yv == some 0 then some x else none)
      | .udiv | .sdiv =>
        if yv == some 1 then pure (some x)
        else match yv with
          | some v => if op == .udiv && v != 0 && v &&& (v - 1) == 0 then
              some <$> binAux fuel .lshr x (Tm.c (Nat.log2 v) w) else pure none
          | none => pure none
      | .urem | .srem | .smod =>
        if yv == some 1 then pure (some (Tm.c 0 w))
        else match yv with
          | some v => if op == .urem && v != 0 && v &&& (v - 1) == 0 then
              some <$> binAux fuel .and x (Tm.c (v - 1) w) else pure none
          | none => pure none
      | .eq =>
        if same then pure (some Tm.tt)
        else if w == 1 && y.isC then (if yv == some 1 then pure (some x) else some <$> notT x)
        else pure none
      | .ult | .slt => pure (if same then some Tm.ff
          else if op == .ult && yv == some 0 then some Tm.ff else none)
      | .ule | .sle => pure (if same then some Tm.tt
          else if op == .ule && (yv == some m || x.cv? == some 0) then some Tm.tt else none)
      | _ => pure none
    match r? with
    | some r => pure r
    | none => mk { op, w := rw, aw := if isCmp op then w else 0, a := x.a, b := y.a }

end

/-- `op` of `w`-bit `x`, `y`, one zero-extended, at the width its result needs. -/
def narrow (op : Op) (x y : Tm) (w : Nat) : TM (Option Tm) := narrowAux 256 op x y w

/-- A binary operation (`bv._bin`): comparisons give a 1-bit term. -/
def bin (op : Op) (x y : Tm) : TM Tm := binAux 256 op x y

def andT (xs : List Tm) : TM Tm := xs.foldlM (bin .and) Tm.tt
def orT (xs : List Tm) : TM Tm := xs.foldlM (bin .or) Tm.ff
def xorT (x y : Tm) : TM Tm := bin .xor x y

def iteT (c x y : Tm) : TM Tm := do
  match c.cv? with
  | some v => return if v % 2 == 1 then x else y
  | none => pure ()
  if x == y then return x
  if x.w == 1 && x.isC && y.isC then
    return ← if x.cv? == some 1 then pure c else notT c
  let t ← get
  let n := t.nodes[c.node?.get!]!
  if n.op == .not then mk { op := .ite, w := x.w, a := y.a, b := x.a, c := n.a }
  else mk { op := .ite, w := x.w, a := x.a, b := y.a, c := c.a }

def concatT (x y : Tm) : TM Tm := do
  match x.cv?, y.cv? with
  | some a, some b => pure (Tm.c ((a <<< y.w) ||| b) (x.w + y.w))
  | _, _ => mk { op := .concat, w := x.w + y.w, aw := x.w, a := x.a, b := y.a }

def eqT (x y : Tm) : TM Tm := bin .eq x y
def neT (x y : Tm) : TM Tm := do notT (← bin .eq x y)
def ultT (x y : Tm) : TM Tm := bin .ult x y
def uleT (x y : Tm) : TM Tm := bin .ule x y
def ugtT (x y : Tm) : TM Tm := bin .ult y x
def ugeT (x y : Tm) : TM Tm := bin .ule y x
def sltT (x y : Tm) : TM Tm := bin .slt x y
def sleT (x y : Tm) : TM Tm := bin .sle x y

/-- `x` with a constant `v` of its width. -/
def Tm.k (x : Tm) (v : Nat) : Tm := Tm.c v x.w

/-! Overflow of `w`-bit operations, without wider terms. -/

def uaddOvf (x y : Tm) : TM Tm := do ultT (← bin .add x y) x
def saddOvf (x y : Tm) : TM Tm := do
  let r ← bin .add x y
  sltT (← bin .and (← bin .xor r x) (← bin .xor r y)) (x.k 0)
def ssubOvf (x y : Tm) : TM Tm := do
  let r ← bin .sub x y
  sltT (← bin .and (← bin .xor x y) (← bin .xor x r)) (x.k 0)
def umulOvf (x y : Tm) : TM Tm := do
  andT [← neT x (x.k 0), ← neT (← bin .udiv (← bin .mul x y) x) y]
def smulOvf (x y : Tm) : TM Tm := do
  let w := x.w
  andT [← neT x (x.k 0),
        ← orT [← neT (← bin .sdiv (← bin .mul x y) x) y,
               ← andT [← eqT x (x.k (mask w)), ← eqT y (y.k (2 ^ (w - 1)))]]]

/-- The conjuncts of a Boolean (nested `and`s of width 1 flattened). -/
def Tab.conjuncts (t : Tab) (c : Tm) : Array Tm := Id.run do
  match c.node? with
  | none => return #[c]
  | some root =>
    let mut out : Array Tm := #[]
    let mut seen : Std.HashSet Nat := ({} : Std.HashSet Nat).insert root
    let mut stack : List Tm := [c]
    for _ in [0:t.nodes.size + 1] do
      let x :: rest := stack | break
      stack := rest
      match x.node? with
      | some i =>
        let n := t.nodes[i]!
        if n.op == .and && n.w == 1 then
          for arg in [n.b, n.a] do
            match arg with
            | .node j =>
              if !seen.contains j then
                seen := seen.insert j
                stack := ⟨1, arg⟩ :: stack
            | .imm _ => out := out.push ⟨1, arg⟩
        else out := out.push x
      | none => out := out.push x
    return out

/-- The input nodes `e` reads. -/
def Tab.freeVars (t : Tab) (e : Tm) : Array Nat :=
  match e.a with
  | .node i => t.fv[i]!
  | .imm _ => #[]

/-- A node like `n` over the operands `a`, `b`, `c` (simplified again). -/
def rebuild (n : Node) (a b c : Tm) : TM Tm :=
  match n.op with
  | .not => notT a
  | .ite => iteT c a b
  | .extract lo => extractT (lo + n.w - 1) lo a
  | .zext => zextT (n.w - a.w) a
  | .sext => sextT (n.w - a.w) a
  | .concat => concatT a b
  | .var | .const _ => mk n
  | .neg => bin .sub (a.k 0) a
  | op => bin op a b

/-- `e` with the inputs of `sub` (input node, term) replaced, rebuilt. -/
def substitute (e : Tm) (sub : Std.HashMap Nat Tm) : TM Tm := do
  if sub.isEmpty then return e
  let t ← get
  let mut done : Std.HashMap Nat Tm := {}
  let arg (done : Std.HashMap Nat Tm) (w : Nat) : Arg → Tm
    | .node i => done.getD i ⟨w, .node i⟩
    | .imm v => ⟨w, .imm v⟩
  for i in t.cone #[e] do
    let n := t.nodes[i]!
    let r ← match sub.get? i with
      | some r => pure r
      | none =>
        if n.op == .var then pure ⟨n.w, .node i⟩
        else
          let a := arg done (wa n) n.a
          let b := arg done (wb n) n.b
          let c := arg done 1 n.c
          if a.a == n.a && b.a == n.b && c.a == n.c then pure ⟨n.w, .node i⟩
          else rebuild n a b c
    done := done.insert i r
  return match e.a with
    | .node i => done.getD i e
    | .imm _ => e

/-! ## Queries -/

def reArg (num : Std.HashMap Nat Nat) : Arg → Arg
  | .node i => .node (num.getD i 0)
  | a => a

structure QAcc where
  num : Std.HashMap Nat Nat
  nodes : Array Node
  ins : Array (Nat × Nat)

def qStep (t : Tab) (s : QAcc) (i : Nat) : QAcc :=
  let n := t.nodes[i]!
  let ins := if n.op == .var then s.ins.push (s.nodes.size, i) else s.ins
  let num := s.num.insert i s.nodes.size
  let nodes := s.nodes.push
    { n with a := if n.op == .var then .imm 0 else reArg num n.a, b := reArg num n.b, c := reArg num n.c }
  { num, nodes, ins }

def conjStep (num : Std.HashMap Nat Nat) (st : Array Node × Arg) (c : Tm) : Array Node × Arg :=
  let a := reArg num c.a
  if st.2 == .imm 1 then (st.1, a)
  else
    let nodes := st.1.push { op := .and, w := 1, a := st.2, b := a }
    (nodes, .node (nodes.size - 1))

/-- The formula "the conjunction of `cs` is false" over the nodes it reads, numbered from 0, and
the input node of the table of each of its `var` nodes. -/
def Tab.query (t : Tab) (cs : Array Tm) : Prog × Array (Nat × Nat) :=
  let s := (t.cone cs).foldl (qStep t) { num := {}, nodes := #[], ins := #[] }
  let (nodes1, acc) := cs.foldl (conjStep s.num) (s.nodes, .imm 1)
  let nodes2 := nodes1.push { op := .not, w := 1, a := acc }
  ({ nodes := nodes2, goal := .node (nodes2.size - 1) }, s.ins)

end AIRLean.Symb.Search
