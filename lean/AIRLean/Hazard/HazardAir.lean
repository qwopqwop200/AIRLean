import Lean.Data.Json
import AIRLean.Rec.Case
import AIRLean.Sem.RaceDet

/-!
# What a kernel's AIR says about its bindings (`hazardcheck` `air`)

The AIR facts the inter-dispatch checker reads without running a kernel (`airlean/hazard/
bindings.py`, `host.py`, `launch.py`), computed from the Lean parse of the kernel's AIR:
* the buffer bindings: read-only (AIR `readonly`, access `read`, the constant address space, or
  unused), declared, unused (`air.arg_unused`, or a `[[function_constant]]` argument whose
  constant is false in the launch: `Check.Replay.fcGuard`), declared read-only (access `read`
  or the constant address space: what Metal's hazard tracking goes by) and each binding's
  element type (`Rec.Case.holderType`);
* `formsPointers`: can the kernel obtain a pointer other than by deriving it from its arguments,
  globals and allocas (a load of a pointer-typed value, `inttoptr`, an atomic returning one, a
  call of something outside the module that is not an AIR / LLVM intrinsic);
* `hostSync`: the module uses atomics, fences, coherent or volatile memory accesses (it may hand
  data to the CPU through a flag the CPU polls);
* the declared, used threadgroup arguments (`launch._declared_tg_memory`).
These facts mostly drop candidate pairs and keep verdicts from DEFINITE when they say "may".
One reaches a DEFINITE verdict: a binding declared read-only adds no may-write edge to the
ordering of a tracked buffer, which is what Metal's hazard tracking goes by (the declaration,
not what the kernel does); `HazardBind.mayWrite_false` states that a binding read as never
written is declared read-only at every index it is bound at, so the edge is dropped only by
the declaration Metal reads. `tests/hazard/test_hazard_air.py` pins them to the Python definitions
they replaced (frozen in `tests/fixtures/lean_answers/hazard_air.json`).
-/

namespace AIRLean.HazardAir
open Lean AIRLean.IR AIRLean.Sem

private def hasPtrAux (m : IR.Module) : Nat → Ty → Bool
  | 0, _ => true
  | fuel + 1, t => match t with
    | .named n => if m.opaqueTypes.contains n then false else
        match m.types.lookup n with
        | some t' => hasPtrAux m fuel t'
        | none => true
    | .ptr .. => true
    | .vec _ e | .arr _ e => hasPtrAux m fuel e
    | .struct fs _ => fs.any (hasPtrAux m fuel)
    | _ => false

/-- `has_ptr`: a type that holds a pointer; deeper than 8 levels, or a named type the module
does not define, counts as one. An opaque struct holds none. -/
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

/-- The operand values of an instruction (Python `Instr.args`, and a phi's incoming values). -/
def opValues : Op → List Value
  | .bin _ a b | .icmp _ a b | .fcmp _ a b | .store a b _ | .extractelement a b
  | .shufflevector a b _ | .insertvalue a b _ | .atomicrmw _ a b _ => [a, b]
  | .fneg a | .freeze a | .cast _ a _ | .load _ a _ | .condbr a _ _ | .switch a _ _
  | .extractvalue a _ => [a]
  | .select a b c | .insertelement a b c | .cmpxchg a b c _ _ _ => [a, b, c]
  | .phi inc => inc.map (·.1)
  | .gep _ b idx => b :: idx
  | .alloca _ c _ => c.toList
  | .call _ _ args _ => args
  | .ret v => v.toList
  | .br _ | .unreachable | .fence _ => []

/-- One instruction forms a pointer from data, or names a callee to follow (`_forms_pointers`). -/
def instrForms (m : IR.Module) (i : Instr) : Bool :=
  (match i.op with
    | .cast .inttoptr .. => true
    | .load .. | .atomicrmw .. | .cmpxchg .. => hasPtr m 0 i.ty
    | _ => false) || (opValues i.op).any constIntToPtr

/-- `_forms_pointers`: `kernel`, or a function it calls, may obtain a pointer other than by
deriving it from its arguments, globals and allocas. A function the module lacks counts. -/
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

def nats (xs : List Nat) : Json := Json.arr (xs.map toJson).toArray

/-- `bindings._binding_modes` of kernel `kname` with the launch's function constants `fcs`. -/
def modes (m : IR.Module) (kname : String) (fcs : Json) : Except String Json := do
  let L := Layout.ofModule m
  let some f := m.functions.find? (·.name == kname) | throw s!"kernel {kname} not in module"
  let some ki := m.kernels.find? (·.name == kname) | throw s!"kernel {kname} not in module"
  let mut ro : List Nat := []
  let mut declared : List Nat := []
  let mut unused : List Nat := []
  let mut declaredRo : List Nat := []
  let mut texRo : List Nat := []
  let mut texDeclared : List Nat := []
  let mut texUnused : List Nat := []
  let mut texDeclaredRo : List Nat := []
  let mut types : List (String × Json) := []
  let mut tg : List Nat := []
  for ka in ki.args do
    let some idx := ka.location | continue
    if ka.kind == .threadgroup && !ka.unused then tg := idx :: tg
    if ka.kind == .texture then
      texDeclared := idx :: texDeclared
      let off := ka.unused || Check.Replay.fcGuard m fcs ka == some (some true)
      if off then texUnused := idx :: texUnused
      let dro := ka.access == some "read" || ka.access == some "sample"
      if dro then texDeclaredRo := idx :: texDeclaredRo
      if off || dro then texRo := idx :: texRo
      continue
    if ka.kind != .buffer then continue
    let some p := f.params[ka.index]? | throw s!"argument {ka.index} is not a parameter"
    declared := idx :: declared
    types := (toString idx, Json.str (Rec.Case.holderType L ka.typeName (L.resolve p.ty))) :: types
    let off := ka.unused || Check.Replay.fcGuard m fcs ka == some (some true)
    if off then unused := idx :: unused
    let dro := ka.access == some "read" || ka.addressSpace == some 2
    if dro then declaredRo := idx :: declaredRo
    if off || p.attrs.contains "readonly" || dro then ro := idx :: ro
  let texFields := if texDeclared.isEmpty then [] else
    [("tex_ro", nats texRo.reverse), ("tex_declared", nats texDeclared.reverse),
     ("tex_unused", nats texUnused.reverse), ("tex_declared_ro", nats texDeclaredRo.reverse)]
  return Json.mkObj ([("ro", nats ro.reverse), ("declared", nats declared.reverse),
    ("unused", nats unused.reverse), ("declared_ro", nats declaredRo.reverse),
    ("types", Json.mkObj types.reverse), ("tg_declared", nats tg.reverse)] ++ texFields)

/-- The answer to an `air` row `[text, kernel, function constants]`: the facts above, or
`"!why"` when the text does not parse. `modes` is `"!why"` when the kernel's metadata cannot be
read. -/
def answer (r : Json) : Except String Json := do
  let text ← (← r.getArrVal? 0).getStr?
  let kname ← (← r.getArrVal? 1).getStr?
  let fcs := match r.getArrVal? 2 with
    | .ok (.obj o) => Json.obj o
    | _ => Json.mkObj []
  match Parse.parseModule text.toUTF8 with
  | .error e => return Json.str s!"!parse error at line {e.line}: {e.msg}"
  | .ok m =>
    let md := match modes m kname fcs with
      | .ok j => j
      | .error e => Json.str ("!" ++ e)
    return Json.mkObj [("forms_pointers", Json.bool (formsPointers m kname)),
      ("host_sync", Json.bool (hostSync m)), ("modes", md)]

end AIRLean.HazardAir
