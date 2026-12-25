import AIRLean.IR.Parse
import AIRLean.Sem.FastGep
import AIRLean.Sem.GroupEval
import AIRLean.Sem.Tensor
import AIRLean.Check.Texture

/-!
# Stage B support of a kernel (`lake exe airlean-bin coveragecheck` / `AIRLean.Coverage.Support`)

Which constructs of a kernel stop the Lean finder when executed, read from the kernel's AIR
without a launch: an upper bound per kernel (a construct may sit on a path a given launch never
takes), for planning which kernels stage B can analyse.

* a kernel argument the case cannot bind (`Rec.Case.setup`: an argument of kind `other` that is
  used);
* an instruction `Eval.prepare` compiles to a stop (`Fault.unsupported`), in the functions the
  kernel reaches by direct calls;
* a call of a declared function the finder does not model, decided by the dispatch the finder
  runs: a collective by `GroupEval.collOf`, a tensor operation's `run` by `Tensor.runSlots` and
  `Tensor.convRun?`, a texture call by `Texture.call`'s name rules, a call with a pointer
  operand outside address space 0 by `GroupEval.callY`'s (copies, fills, lifetimes, `frexp`,
  `sincos`, and matrix loads and stores), any other call by asking the finder's operations (`FastGep.ops` with `Texture.samplerOps`, as `leaneval` builds them) for
  it with zero operands: the call is not modelled when the answer is a stop that names the
  function (`call of @f`, the intrinsic, or its family), not one about its operands.

Not seen (stops that depend on values): operands outside a modelled case (a float atomic other
than add, sub, exchange, min or max, a transposed matrix load with an origin, a tensor helper
with an unexpected argument count), and limits of a launch.
-/

namespace AIRLean.Coverage.Support
open AIRLean.IR AIRLean.Sem AIRLean.Sem.Eval

/-- A zero value of type `t` (the operands of a probing call). -/
def zeroOf (L : Layout) : Nat → Ty → Val
  | 0, t => .undef t
  | n + 1, t => match t with
    | .int w => if okWide w then .wide w 0 0 else .int w 0
    | .float k => .flt k 0
    | .ptr _ as => .ptr as Ptr.null
    | .vec m e => .vec (Array.replicate m (zeroOf L n e))
    | .arr m e => .agg (Array.replicate m (zeroOf L n e))
    | .struct fs _ => .agg (fs.map (zeroOf L n)).toArray
    | .named _ => zeroOf L n (L.resolve t)
    | t => .undef t

/-- Is stop `m` of a call of `name` about the function itself (it is not modelled), not about
its operands? -/
def namesCallee (name m : String) : Bool :=
  m == name || m == s!"call of @{name}" || name.startsWith (m ++ ".")

/-- The text of a call the finder does not model (`intrinsics._unsupported`). -/
def callText (name : String) : String :=
  if name.startsWith "air." || name.startsWith "llvm." then s!"intrinsic {name}"
  else if name == Parse.indirectCallee then
    "indirect call (a function pointer the recording does not resolve)"
  else if name == "airlean.function_table_entry_not_set" then
    "a visible function table entry the recording has not set, or an index outside the table"
  else s!"external function {name}, defined outside the kernel's AIR (a dynamic library or a " ++
    "linked function the recorder did not record)"

/-- Does the finder model a texture call `name` (`Texture.call`'s rules by name)? `none`: not a
texture call. -/
def textureCall? (name : String) : Option Bool :=
  let parts := name.splitOn "."
  let head := parts.getD 1 ""
  let (op, tname, _) := Check.Texture.splitTexName head
  if parts.head? != some "air" || tname.isEmpty then none else
  let typed := (Check.Texture.type? tname).isSome
  let sample := (op == "sample" || op == "gather" || op == "sample_compare" || op == "gather_compare") && typed
  let atomic := (Check.Texture.texAtomicOp? op).isSome && typed
  some ((op == "fence" && typed) || op == "is_null" || sample || atomic ||
    (typed && (op.startsWith "get_" || op == "read" || op == "write")))

/-- The stop of a call of declared function `name` (result type `rty`, `n` operands, which of
them are constants: `consts`) that the finder does not model; `none` when it models it. -/
def callStop (mod : Module) (L : Layout) (ops : Ops Concrete.Priv) (name : String) (rty : Ty)
    (n : Nat) : Option String :=
  if Tensor.isTensor name then
    let model :=
      if name.startsWith (Tensor.CONV ++ "run_") then (Tensor.convRun? name n).isSome
      else if name.startsWith (Tensor.MM ++ "run") then (Tensor.runSlots name n).isSome
      else true
    if model then none else some s!"intrinsic {name}"
  else if name.startsWith "air.simdgroup_matrix_8x8_load" ||
      name.startsWith "air.simdgroup_matrix_8x8_store" then none
  else match textureCall? name with
  | some true => none
  | some false => some (callText name)
  | none =>
    let tys := match mod.function? name with
      | some f => f.params.map (L.resolve ∘ Param.ty)
      | none => []
    -- a pointer operand outside address space 0 makes the call the scheduler's (`Eval.step`
    -- yields it, `GroupEval.callY`), which models copies, fills, lifetimes, `frexp`, `sincos`,
    -- and (handled above) matrix loads/stores
    if tys.any (fun | .ptr _ as => as != 0 | _ => false) then
      if ["llvm.lifetime", "llvm.memcpy", "llvm.memmove", "llvm.memset",
          "air.frexp", "___metal_frexp_", "air.sincos.", "air.fast_sincos.", "air.precise_sincos."].any (name.startsWith ·)
      then none else some (callText name)
    else
    let args := (tys.map (zeroOf L 16)).toArray
    match ops.call default name rty args default with
    | .error (.unsupported m) => if namesCallee name m then some (callText name) else none
    | _ => none

private def reachAux (p : Prog) : Nat → List Nat → Std.HashSet Nat → Std.HashSet Nat
  | 0, _, s => s
  | _, [], s => s
  | fuel + 1, f :: rest, s =>
    if s.contains f then reachAux p fuel rest s else
    let callees := ((p.fns.getD f default).code.toList.filterMap fun i => match i.op with
      | .call g _ => some g
      | _ => none)
    reachAux p fuel (callees ++ rest) (s.insert f)

/-- The functions kernel `k` of program `p` reaches by direct calls (indices). -/
def reach (p : Prog) (k : Nat) : Std.HashSet Nat :=
  let fuel := p.fns.foldl (fun acc fn => acc + fn.code.size) 2
  reachAux p fuel [k] {}

/-- Drop a trailing ` (line N)`. -/
def noLine (s : String) : String :=
  match s.splitOn " (line " with
  | [a, b] => if b.endsWith ")" && (b.dropEnd 1).all Char.isDigit then a else s
  | _ => s

/-- The stops of the instructions of each prepared function of `mod` (`p`), in program order. -/
def fnStops (mod : Module) (L : Layout) (ops : Ops Concrete.Priv) (p : Prog) : Array (List String) :=
  let memo : Std.HashMap (String × Nat) (Option String) := {}
  (p.fns.foldl (fun (acc, memo) f =>
    let (out, memo) := f.code.foldl (fun (out, memo) i => match i.op with
      | .fault (.unsupported m) => (noLine m :: out, memo)
      | .ext name rty as =>
        let key := (name, as.size)
        let (r, memo) := match memo.get? key with
          | some r => (r, memo)
          | none => let r := callStop mod L ops name rty as.size; (r, memo.insert key r)
        (match r with | some s => s :: out | none => out, memo)
      | .sync (.simd name consts) rty _ _ =>
        match GroupEval.collOf name rty consts false with
        | .error (.unsupported m) => (noLine m :: out, memo)
        | _ => (out, memo)
      | _ => (out, memo)) (([] : List String), memo)
    (acc.push out, memo)) ((#[] : Array (List String)), memo)).1

/-- The kernels of `.ll` text `air` (all, or those named in `only`) with the constructs the
finder stops at, sorted, without duplicates. -/
def scan (air : ByteArray) (only : Option (List String)) : Except String (List (String × List String)) := do
  let mod ← match Parse.parseModule air with
    | .ok m => pure m
    | .error e => throw s!"parse error at line {e.line}: {e.msg}"
  let L := Layout.ofModule mod
  let ops := Check.Texture.samplerOps (FastGep.ops L false)
  -- globals are not set up: no launch (each has an address)
  let p := Eval.prepare ops mod fun _ => some (.ptr 0 Ptr.null)
  let stops := fnStops mod L ops p
  let ks := mod.kernels.filter fun k => only.all (·.contains k.name)
  let one (k : KernelInfo) : List String := Id.run do
    let mut out : List String := []
    for a in k.args do
      if a.kind == .other && !a.unused then out := "kernel argument kind 'other'" :: out
    let some ki := p.names.get? k.name | return ["kernel not defined"]
    for f in (reach p ki).toList do
      out := stops.getD f [] ++ out
    return (out.mergeSort fun a b => decide (a ≤ b)).eraseDups
  return (ks.map fun k => (k.name, one k)).mergeSort fun a b => decide (a.1 ≤ b.1)

end AIRLean.Coverage.Support
