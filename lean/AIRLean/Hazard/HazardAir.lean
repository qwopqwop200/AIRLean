import Lean.Data.Json
import AIRLean.IR.Kernel
import AIRLean.JsonUtil
import AIRLean.Rec.Case
import AIRLean.Sem.RaceDet

/-!
# What a kernel's AIR says about its bindings (`hazardcheck` `air`)

Computes buffer/texture binding modes (`ro`, `declared`, `unused`, `declared_ro`, `types`,
`tg_declared`), `formsPointers`, and `hostSync` from parsed AIR without executing the kernel.
-/

namespace AIRLean.HazardAir
open Lean AIRLean.IR AIRLean.Sem AIRLean.JsonUtil

private def hasPtrAux (m : IR.Module) : Nat → Ty → Bool
  | 0, _ => true
  | fuel + 1, t => match t with
    | .named n => if m.opaqueTypes.contains n then false else
        match m.types.lookup n with | some t' => hasPtrAux m fuel t' | none => true
    | .ptr .. => true
    | .vec _ e | .arr _ e => hasPtrAux m fuel e
    | .struct fs _ => fs.any (hasPtrAux m fuel)
    | _ => false

/-- `has_ptr`: a type holding a pointer (depth > 8 or unknown named type counts as one). -/
def hasPtr (m : IR.Module) (depth : Nat) (t : Ty) : Bool :=
  if depth > 8 then true else hasPtrAux m (9 - depth) t

/-- `const_inttoptr`: a constant value or expression that is, or contains, an `inttoptr`. -/
def constIntToPtr : Value → Bool
  | .agg _ es => es.foldl (fun acc v => acc || constIntToPtr v) false
  | .cexpr _ e => match e with
    | .cast op v => op == "inttoptr" || constIntToPtr v
    | .gep _ _ b idx => idx.foldl (fun acc v => acc || constIntToPtr v) (constIntToPtr b)
    | .bin _ _ a b | .icmp _ a b | .fcmp _ a b => constIntToPtr a || constIntToPtr b
    | .select c a b => constIntToPtr c || constIntToPtr a || constIntToPtr b
  | _ => false

/-- One instruction forms a pointer from data (`_forms_pointers`). -/
def instrForms (m : IR.Module) (i : Instr) : Bool :=
  (match i.op with
    | .cast .inttoptr .. => true
    | .load .. | .atomicrmw .. | .cmpxchg .. => hasPtr m 0 i.ty
    | _ => false) || (Kernel.opVals i.op).any constIntToPtr

/-- `_forms_pointers`: `kernel` or a callee may obtain a pointer other than from args/globals/allocas. -/
def formsPointers (m : IR.Module) (kernel : String) : Bool := Id.run do
  let mut seen : Std.HashSet String := {}
  let mut todo := [kernel]
  repeat
    match todo with
    | [] => return false
    | name :: rest =>
      todo := rest
      if seen.contains name then continue
      seen := seen.insert name
      let some fn := m.functions.find? (·.name == name) | return true
      if fn.isDecl then
        if !(name.startsWith "air." || name.startsWith "llvm.") || hasPtr m 0 fn.ret then return true
        continue
      for b in fn.blocks do
        for i in b.instrs do
          if instrForms m i then return true
          if let .call callee .. := i.op then todo := callee :: todo
  return false

/-- `host._host_sync`: atomics, fences, coherent memory, or a volatile access anywhere. -/
def hostSync (m : IR.Module) : Bool :=
  m.functions.any fun f =>
    if f.isDecl then
      ["air.atomic.", "air.load.system_coherent", "air.store.system_coherent",
       "air.load.device_coherent", "air.store.device_coherent"].any (f.name.startsWith ·)
    else
      f.blocks.any fun b => b.instrs.any fun i =>
        (i.op matches .atomicrmw .. | .cmpxchg .. | .fence _) || i.flags.contains "volatile"

private structure ModeBuckets where
  ro : List Nat := []
  declared : List Nat := []
  unused : List Nat := []
  declaredRo : List Nat := []

private def ModeBuckets.push (b : ModeBuckets) (idx : Nat) (off dro isRo : Bool) : ModeBuckets :=
  { ro := if isRo then idx :: b.ro else b.ro
    declared := idx :: b.declared
    unused := if off then idx :: b.unused else b.unused
    declaredRo := if dro then idx :: b.declaredRo else b.declaredRo }

private def ModeBuckets.toFields (b : ModeBuckets) (pfx : String) : List (String × Json) :=
  [(s!"{pfx}ro", jNatArr b.ro.reverse), (s!"{pfx}declared", jNatArr b.declared.reverse),
   (s!"{pfx}unused", jNatArr b.unused.reverse), (s!"{pfx}declared_ro", jNatArr b.declaredRo.reverse)]

/-- `bindings._binding_modes` of kernel `kname` with the launch's function constants `fcs`. -/
def modes (m : IR.Module) (kname : String) (fcs : Json) : Except String Json := do
  let L := Layout.ofModule m
  let some f := m.functions.find? (·.name == kname) | throw s!"kernel {kname} not in module"
  let some ki := m.kernels.find? (·.name == kname) | throw s!"kernel {kname} not in module"
  let mut buf : ModeBuckets := {}
  let mut tex : ModeBuckets := {}
  let mut types : List (String × Json) := []
  let mut tg : List Nat := []
  for ka in ki.args do
    let some idx := ka.location | continue
    if ka.kind == .threadgroup && !ka.unused then tg := idx :: tg
    let off := ka.unused || Check.Replay.fcGuard m fcs ka == some (some true)
    if ka.kind == .texture then
      let dro := ka.access == some "read" || ka.access == some "sample"
      tex := tex.push idx off dro (off || dro)
    else if ka.kind == .buffer then
      let some p := f.params[ka.index]? | throw s!"argument {ka.index} is not a parameter"
      types := (toString idx, Json.str (Rec.Case.holderType L ka.typeName (L.resolve p.ty))) :: types
      let dro := ka.access == some "read" || ka.addressSpace == some 2
      buf := buf.push idx off dro (off || p.attrs.contains "readonly" || dro)
  let texFields := if tex.declared.isEmpty then [] else tex.toFields "tex_"
  return Json.mkObj (buf.toFields "" ++
    [("types", Json.mkObj types.reverse), ("tg_declared", jNatArr tg.reverse)] ++ texFields)

/-- Normalize optional function-constants JSON to an object. -/
def normFcs : Option Json → Json
  | some (.obj o) => .obj o
  | _ => Json.mkObj []

/-- Format the 3-key AIR facts response (or `"!..."` parse error) from a parsed module. -/
def answerModule (kname : String) (fcs : Json) : Except Parse.Err IR.Module → Json
  | .error e => Json.str s!"!parse error at line {e.line}: {e.msg}"
  | .ok m =>
    let md := match modes m kname fcs with | .ok j => j | .error e => Json.str ("!" ++ e)
    Json.mkObj [("forms_pointers", .bool (formsPointers m kname)),
      ("host_sync", .bool (hostSync m)), ("modes", md)]

/-- The answer to an `air` row `[text, kernel, function constants]`. -/
def answer (r : Json) : Except String Json := do
  let text ← (← r.getArrVal? 0).getStr?
  let kname ← (← r.getArrVal? 1).getStr?
  return answerModule kname (normFcs (r.getArrVal? 2).toOption) (Parse.parseModule text.toUTF8)

end AIRLean.HazardAir
