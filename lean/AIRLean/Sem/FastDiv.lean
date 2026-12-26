import AIRLean.Sem.Eval
import AIRLean.Sem.Float

/-!
# Fast-math fp32 division as Apple GPUs compute it

`fdiv fast` on fp32 is `x * rcp(y)`, where `rcp(m * 2^e) = rcp(m) * 2^-e` (denormals flushed)
and `rcp(m)` adds the measured per-mantissa offset (-1, 0, +1 ulp) from `t`.
`mark` flags quotients reaching an index (`indexPath`) with non-folded divisors via `fastFlag`.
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
      match op, k, x, y with
      | .fdiv, .float, .flt _ a, .flt _ b =>
        if fl.contains fastFlag then pure (.flt .float (fdiv t a b)) else o.fbin op fl k x y
      | _, _, _, _ => o.fbin op fl k x y }

/-- Values explored from a quotient (half the interpreter's limit of 64). -/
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

/-- Does register `r` reach an address, branch, or float-to-int cast within `limit` values? -/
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

/-- Users of each register: defining destination (or phi dst) and whether the use is a sink. -/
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
      | .switch _ e cs => e :: cs.toList.map Prod.snd
      | _ => []
    for e in edges do
      for (dst, src) in e.moves do
        if let .reg x := src then us := us.modify x (·.push (some dst, false))
  return us

/-- Mark fp32 `fdiv fast` instructions with non-folded divisors on an index path. -/
def mark (folds : Opnd → Bool) (f : PFn) : PFn :=
  let us := usersOf f
  { f with code := f.code.map fun i => match i.op with
    | .fbin .fdiv fl .float a b@(.reg _) =>
      if fl.contains "fast" && !folds b && i.dst != 0 && indexPath us i.dst then
        { i with op := .fbin .fdiv (fastFlag :: fl) .float a b, note := i.note &&& ~~~noteApprox }
      else i
    | _ => i }

end AIRLean.Sem.FastDiv
