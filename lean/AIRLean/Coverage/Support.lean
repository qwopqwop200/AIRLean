import AIRLean.IR.Parse
import AIRLean.Sem.FastGep
import AIRLean.Sem.GroupEval
import AIRLean.Sem.Tensor
import AIRLean.Check.Texture

/-!
# Stage B support of a kernel (`AIRLean.Coverage.Support`)
-/

namespace AIRLean.Coverage.Support
open AIRLean.IR AIRLean.Sem AIRLean.Sem.Eval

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

def namesCallee (name m : String) : Bool :=
  m == name || m == s!"call of @{name}" || name.startsWith (m ++ ".")

def callText (name : String) : String :=
  if name.startsWith "air." || name.startsWith "llvm." then s!"intrinsic {name}"
  else if name == Parse.indirectCallee then
    "indirect call (a function pointer the recording does not resolve)"
  else if name == "airlean.function_table_entry_not_set" then
    "a visible function table entry the recording has not set, or an index outside the table"
  else s!"external function {name}, defined outside the kernel's AIR (a dynamic library or a " ++
    "linked function the recorder did not record)"

def textureCall? (name : String) : Option Bool :=
  let parts := name.splitOn "."
  let (op, tname, _) := Check.Texture.splitTexName (parts.getD 1 "")
  if parts.head? != some "air" || tname.isEmpty then none else
  let typed := (Check.Texture.type? tname).isSome
  let sample := ["sample", "gather", "sample_compare", "gather_compare"].contains op && typed
  some (op == "is_null" || sample || (typed && (op == "fence" || (Check.Texture.texAtomicOp? op).isSome ||
    op.startsWith "get_" || op == "read" || op == "write")))

private def ptrIntrinsicPrefixes : List String :=
  ["llvm.lifetime", "llvm.memcpy", "llvm.memmove", "llvm.memset",
   "air.frexp", "___metal_frexp_", "air.sincos.", "air.fast_sincos.", "air.precise_sincos."]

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
    let tys := (mod.function? name).elim [] fun f => f.params.map (L.resolve ∘ Param.ty)
    if tys.any (fun | .ptr _ as => as != 0 | _ => false) then
      if ptrIntrinsicPrefixes.any (name.startsWith ·) then none else some (callText name)
    else match ops.call default name rty (tys.map (zeroOf L 16)).toArray default with
      | .error (.unsupported m) => if namesCallee name m then some (callText name) else none
      | _ => none

private def reachAux (p : Prog) : Nat → List Nat → Std.HashSet Nat → Std.HashSet Nat
  | 0, _, s | _, [], s => s
  | fuel + 1, f :: rest, s =>
    if s.contains f then reachAux p fuel rest s else
    let callees := (p.fns.getD f default).code.toList.filterMap fun i => match i.op with
      | .call g _ => some g | _ => none
    reachAux p fuel (callees ++ rest) (s.insert f)

def reach (p : Prog) (k : Nat) : Std.HashSet Nat :=
  reachAux p (p.fns.foldl (fun acc fn => acc + fn.code.size) 2) [k] {}

def noLine (s : String) : String :=
  match s.splitOn " (line " with
  | [a, b] => if b.endsWith ")" && (b.dropEnd 1).all Char.isDigit then a else s
  | _ => s

def fnStops (mod : Module) (L : Layout) (ops : Ops Concrete.Priv) (p : Prog) : Array (List String) :=
  (p.fns.foldl (fun (acc, memo) f =>
    let (out, memo) := f.code.foldl (fun (out, memo) i => match i.op with
      | .fault (.unsupported m) => (noLine m :: out, memo)
      | .ext name rty as =>
        let key := (name, as.size)
        let (r, memo) := match memo.get? key with
          | some r => (r, memo)
          | none => let r := callStop mod L ops name rty as.size; (r, memo.insert key r)
        (r.elim out (· :: out), memo)
      | .sync (.simd name consts) rty _ _ =>
        match GroupEval.collOf name rty consts false with
        | .error (.unsupported m) => (noLine m :: out, memo)
        | _ => (out, memo)
      | _ => (out, memo)) (([] : List String), memo)
    (acc.push out, memo)) ((#[] : Array (List String)), ({} : Std.HashMap (String × Nat) (Option String)))).1

def scan (air : ByteArray) (only : Option (List String)) : Except String (List (String × List String)) := do
  let mod ← match Parse.parseModule air with
    | .ok m => pure m | .error e => throw s!"parse error at line {e.line}: {e.msg}"
  let L := Layout.ofModule mod
  let ops := Check.Texture.samplerOps (FastGep.ops L false)
  let p := Eval.prepare ops mod fun _ => some (.ptr 0 Ptr.null)
  let stops := fnStops mod L ops p
  let ks := mod.kernels.filter fun k => only.all (·.contains k.name)
  let one (k : KernelInfo) : List String := Id.run do
    let mut out := k.args.filterMap fun a => if a.kind == .other && !a.unused then some "kernel argument kind 'other'" else none
    let some ki := p.names.get? k.name | return ["kernel not defined"]
    for f in (reach p ki).toList do out := stops.getD f [] ++ out
    return (out.mergeSort fun a b => decide (a ≤ b)).eraseDups
  return (ks.map fun k => (k.name, one k)).mergeSort fun a b => decide (a.1 ≤ b.1)

end AIRLean.Coverage.Support
