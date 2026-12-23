import AIRLean.Sem.Eval
import AIRLean.Sem.Float

/-!
# Fast-math fp32 division as Apple GPUs compute it (`tests/sem_ref/fastdiv.py`)

`fdiv fast` on fp32 is `x * rcp(y)`, and the hardware reciprocal depends only on the mantissa of
`y`: `rcp(m * 2^e) = rcp(m) * 2^-e`, denormals flushed on input and output, where `rcp(m)` is the
correctly rounded `1/m` plus an offset of -1, 0 or +1 ulp measured once per GPU and OS build for
all 2^23 mantissas (the table, one signed byte per mantissa). MEASURED bit-exact on M4
(`tests/sem/test_sem_fastdiv_hw.py`). The table is an input, as for the interpreter.

The interpreter uses the model where the quotient reaches an index (`FnCompiler.index_path`) and
the divisor is computed (not a constant the back end may fold); elsewhere the quotient stays
approximate. `mark` finds those divisions in a prepared program and flags them `fastFlag`, which
the primitives read; it says yes only when the whole set of values the quotient reaches is
explored within the interpreter's limit, so it never marks a division the interpreter does not.
-/

namespace AIRLean.Sem.FastDiv
open AIRLean.IR AIRLean.Sem AIRLean.Sem.Float AIRLean.Sem.Eval

/-- The GPU's fast `1/y` for fp32 bits `y` (`fastdiv.rcp`). -/
def rcp (t : ByteArray) (y : UInt64) : UInt64 :=
  let y := flush .float y
  let s := y &&& 0x80000000
  let a := y &&& 0x7FFFFFFF
  if isNaN .float y then qnan .float
  else if a == 0 then s ||| 0x7F800000
  else if a == 0x7F800000 then s
  else
    let m := a &&& 0x7FFFFF
    let e := a >>> 23
    let cr := (binop .div .float false 0x3F800000 (m ||| 0x3F800000)).bits
    let o := (t.get! m.toNat).toUInt64
    let r1 := if o > 127 then cr + o - 256 else cr + o
    -- r1 * 2^(127 - e), exactly in binary64 (r1 is in (1/2, 1]), then rounded to fp32
    let d := fpext .float .double false r1
    let d := if e ≤ 127 then d + ((127 - e) <<< 52) else d - ((e - 127) <<< 52)
    s ||| fptrunc .double .float true d

/-- `fastdiv.fast_div`: `x * rcp(y)`, rounded once, flushed. -/
def fdiv (t : ByteArray) (x y : UInt64) : UInt64 :=
  (binop .mul .float true x (rcp t y)).bits

/-- The flag `mark` puts on a division the model computes. -/
def fastFlag : String := "airlean.fastdiv"

/-- Primitives `o` with marked fast fp32 divisions (`fastFlag`) computed via `FastDiv.fdiv t`. -/
def ops {P : Type} (t : ByteArray) (o : Ops P) : Ops P :=
  { o with fbin := fun op fl k x y =>
      if op == .fdiv && k == .float && fl.contains fastFlag then
        match x, y with
        | .flt _ a, .flt _ b => pure (.flt .float (fdiv t a b))
        | _, _ => o.fbin op fl k x y
      else o.fbin op fl k x y }

/-- Unmarked or non-fp32-`fdiv` operations are unchanged by `FastDiv.ops`. -/
theorem ops_unmarked {P : Type} (t : ByteArray) (o : Ops P) (op : BinOp) (fl : Flags) (k : FKind)
    (x y : Val) (h : (op == .fdiv && k == .float && fl.contains fastFlag) = false) :
    (ops t o).fbin op fl k x y = o.fbin op fl k x y := by
  simp only [ops]; rw [h]; rfl

/-- A marked fast fp32 division evaluates via `FastDiv.fdiv t`. -/
theorem ops_marked {P : Type} (t : ByteArray) (o : Ops P) (fl : Flags) (a b : UInt64)
    (h : fl.contains fastFlag = true) :
    (ops t o).fbin .fdiv fl .float (.flt .float a) (.flt .float b) =
      pure (.flt .float (fdiv t a b)) := by
  simp only [ops, beq_self_eq_true, Bool.true_and]; rw [h]; rfl

/-- Values explored from a quotient (the interpreter's `index_path` explores 64). -/
def limit : Nat := 32

/-- The registers an instruction reads (the operands of `ins.args`). -/
def reads (i : PI) : Array Opnd :=
  match i.op with
  | .ibin _ _ _ a b | .fbin _ _ _ a b | .icmp _ _ a b | .fcmp _ _ _ a b
  | .shufflevector a b _ _ | .insertvalue a b _ | .extractelement a b _ => #[a, b]
  | .fneg _ _ a | .freeze a | .cast _ _ _ _ a _ | .load _ a _ | .extractvalue a _ => #[a]
  | .select c a b _ | .insertelement c a b _ => #[c, a, b]
  | .gep _ _ b is _ => #[b] ++ is
  | .store _ v p _ => #[v, p]
  | .alloca _ c _ => c.toArray
  | .call _ as | .ext _ _ as | .sync _ _ as _ => as
  | .condbr c .. | .switch c .. => #[c]
  | .ret v => v.toArray
  | .atomicrmw _ _ _ p v => #[p, v]
  | .cmpxchg _ _ _ _ p c n => #[p, c, n]
  | .br _ | .fence _ | .fault _ => #[]

/-- Does register `r` reach an address, a branch or a conversion to an integer
(`FnCompiler.index_path`)? Only when every value it reaches is explored within `limit`, half the
interpreter's, so that a few instructions the prepared code may lack cannot let the interpreter
stop before it finds the end. -/
def indexPath (users : Array (Array (Option Nat × Bool))) (r : Nat) : Bool := Id.run do
  let mut seen : Std.HashSet Nat := {}
  let mut todo := [r]
  let mut sink := false
  for _ in [0:limit + 1] do
    match todo with
    | [] => break
    | x :: rest =>
      todo := rest
      for (d, s) in users.getD x #[] do
        if s then sink := true
        if let some d := d then
          if !seen.contains d then
            seen := seen.insert d
            todo := d :: todo
      if seen.size ≥ limit then return false
  return todo.isEmpty && sink

/-- `air.convert.<to>.f.*` to an integer type. -/
def toInt (n : String) : Bool :=
  n.startsWith "air.convert." && (((n.splitOn ".f.").headD "").splitOn ".i").length > 1

/-- The users of each register: the register the use defines (a phi's destination for a phi
move) and whether the use is an index-path end. -/
def usersOf (f : PFn) : Array (Array (Option Nat × Bool)) := Id.run do
  let mut us : Array (Array (Option Nat × Bool)) := Array.replicate f.nregs #[]
  for i in f.code do
    let sink := match i.op with
      | .gep .. | .condbr .. | .switch .. => true
      | .cast op .. => op == .fptosi || op == .fptoui
      | .ext n _ _ => toInt n
      | _ => false
    let d := if i.dst == 0 then none else some i.dst
    for o in reads i do
      if let .reg x := o then us := us.modify x (·.push (d, sink))
    let edges := match i.op with
      | .br e => [e]
      | .condbr _ t e => [t, e]
      | .switch _ e cs => e :: cs.toList.map (fun (c : UInt64 × Edge) => c.2)
      | _ => []
    for e in edges do
      for (dst, src) in e.moves do
        if let .reg x := src then us := us.modify x (·.push (some dst, false))
  return us

/-- Mark the fp32 `fdiv fast` instructions of `f` the model computes: a computed divisor
(`folds`: may the back end know it; never false where the interpreter's is true) and a quotient
on an index path. -/
def mark (folds : Opnd → Bool) (f : PFn) : PFn := Id.run do
  let us := usersOf f
  let code := f.code.map fun i => match i.op with
    | .fbin .fdiv fl .float a b@(.reg _) =>
      if fl.contains "fast" && !folds b && i.dst != 0 && indexPath us i.dst then
        { i with op := .fbin .fdiv (fastFlag :: fl) .float a b, note := i.note &&& ~~~noteApprox }
      else i
    | _ => i
  return { f with code }

end AIRLean.Sem.FastDiv
