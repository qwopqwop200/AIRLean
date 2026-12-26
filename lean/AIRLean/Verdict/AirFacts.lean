import AIRLean.IR.Syntax
import AIRLean.IR.Dump
import AIRLean.IR.Kernel
import AIRLean.Verdict.StageA

/-! # Premises of CONFIRMED verdicts read from the AIR (`AIRLean.Verdict.AirFacts`) -/

namespace AIRLean.Verdict.AirFacts
open AIRLean.IR

def opValues : Op → List Value := Kernel.opVals

mutual
private def valueGlobalsAux (fuel : Nat) (v : Value) : List String :=
  match fuel with
  | 0 => []
  | fuel + 1 => match v with
    | .global n _ => [n]
    | .agg _ es => es.flatMap (valueGlobalsAux fuel)
    | .cexpr _ e => exprGlobalsAux fuel e
    | _ => []

private def exprGlobalsAux (fuel : Nat) (e : ConstExpr) : List String :=
  match fuel with
  | 0 => []
  | fuel + 1 => match e with
    | .gep _ _ b idx => (b :: idx).flatMap (valueGlobalsAux fuel)
    | .cast _ v => valueGlobalsAux fuel v
    | .bin _ _ a b | .icmp _ a b | .fcmp _ a b => valueGlobalsAux fuel a ++ valueGlobalsAux fuel b
    | .select c a b => valueGlobalsAux fuel c ++ valueGlobalsAux fuel a ++ valueGlobalsAux fuel b
end

def valueGlobals (v : Value) : List String := valueGlobalsAux 10000 v

def instrRefs (i : Instr) : List String :=
  (match i.op with | .call c .. => [c] | _ => []) ++ (opValues i.op).flatMap valueGlobals

def functionRefs (f : Function) : List String :=
  f.blocks.toList.flatMap fun b => b.instrs.toList.flatMap instrRefs

def reach (m : Module) (roots : List String) : Std.HashSet String := Id.run do
  let fns : Std.HashMap String Function := m.functions.foldl (fun acc f => acc.insert f.name f) {}
  let gvs : Std.HashMap String GlobalVar := m.globals.foldl (fun acc g => acc.insert g.name g) {}
  let mut seen : Std.HashSet String := {}; let mut work := roots
  repeat
    match work with
    | [] => break
    | n :: rest =>
      work := rest
      if seen.contains n then continue
      seen := seen.insert n
      if let some f := fns[n]? then work := functionRefs f ++ work
      if let some g := gvs[n]? then work := g.init.toList.flatMap valueGlobals ++ work
  return seen

def kernelFunctions (m : Module) (kernel : String) : List Function :=
  let r := reach m [kernel]; m.functions.filter (r.contains ·.name)

def intrinsic (n : String) : Bool := startsWith n "air." || startsWith n "llvm."

def atomicName (n : String) : Bool :=
  ["air.atomic.", "air.atomic_", "air.load.system_coherent", "air.store.system_coherent",
   "air.load.device_coherent", "air.store.device_coherent"].any (startsWith n ·)

def atomicInstr (i : Instr) : Bool :=
  match i.op with | .atomicrmw .. | .cmpxchg .. => true | .call c .. => atomicName c | _ => false

def externalCall (defined : String → Bool) (i : Instr) : Bool :=
  match i.op with | .call c .. => !intrinsic c && !defined c | _ => false

def unknownCode (defined : String → Bool) (fs : List Function) : Bool :=
  fs.any fun f => (f.isDecl && !intrinsic f.name) || f.blocks.any (·.instrs.any (externalCall defined))

def atomics (fs : List Function) : Bool :=
  fs.any fun f => (f.isDecl && atomicName f.name) || f.blocks.any (·.instrs.any atomicInstr)

def definedSet (m : Module) : Std.HashSet String :=
  m.functions.foldl (fun acc f => if f.isDecl then acc else acc.insert f.name) {}

def atomicsOf (m : Module) (fs : List Function) : Option Bool :=
  if unknownCode (definedSet m).contains fs then none else some (atomics fs)

/-! ## Stage D's facts of a kernel -/

inductive Fk where
  | float | half | bfloat
  deriving BEq, Repr, DecidableEq, Inhabited

def Fk.name : Fk → String | .float => "float" | .half => "half" | .bfloat => "bfloat"
def Fk.size : Fk → Nat | .float => 4 | .half => 2 | .bfloat => 2
def Fk.ofString? : String → Option Fk
  | "float" => some .float | "half" => some .half | "bfloat" => some .bfloat | _ => none
def Fk.ofIR? : FKind → Option Fk
  | .float => some .float | .half => some .half | .bfloat => some .bfloat | .double => none

def intSizes : List (String × Nat) :=
  [("char", 1), ("uchar", 1), ("bool", 1), ("int8_t", 1), ("uint8_t", 1),
   ("short", 2), ("ushort", 2), ("int16_t", 2), ("uint16_t", 2),
   ("int", 4), ("uint", 4), ("int32_t", 4), ("uint32_t", 4), ("atomic_int", 4),
   ("atomic_uint", 4), ("long", 8), ("ulong", 8), ("int64_t", 8), ("uint64_t", 8), ("size_t", 8)]

def strip (s : String) : String := s.trimAscii.toString

def elemType (tn : String) : String :=
  let t := strip (((tn.replace "const" "").replace "volatile" "").replace "packed_" "")
  String.ofList (t.toList.reverse.dropWhile Char.isDigit).reverse

def bufferArgs (m : Module) (kernel : String) : List (Nat × String) :=
  match m.kernels.find? (·.name == kernel) with
  | some ki => ki.args.filterMap fun a => if a.kind == .buffer then a.location.map (·, a.typeName) else none
  | none => []

def byteTypes : List String := ["char", "uchar", "int8_t", "uint8_t", "void", ""]

def byteBindings (m : Module) (kernel : String) : List Nat :=
  (bufferArgs m kernel).filterMap fun (i, tn) =>
    if byteTypes.contains (strip ((tn.replace "const" "").replace "volatile" "")) then some i else none

def devPtr (v : Value) : Bool := match Dump.valTy v with | .ptr _ 1 => true | _ => false

private def ptrDeps (f : Function) : Array (String × List Value) := Id.run do
  let mut deps : Array (String × List Value) := #[]
  for b in f.blocks do
    for i in b.instrs do
      if let some r := i.res then
        let ds? : Option (List Value) := match i.op with
          | .alloca .. => some []
          | .gep _ base _ => some [base]
          | .cast .bitcast v _ | .cast .addrspacecast v _ | .freeze v => some [v]
          | .select _ t e => some [t, e]
          | .phi inc => if inc.isEmpty then none else some (inc.map (·.1))
          | _ => none
        if let some ds := ds? then deps := deps.push (r, ds)
  return deps

def allocaPtrs (f : Function) : Std.HashSet String := Id.run do
  let deps := ptrDeps f
  let mut cand : Std.HashSet String := deps.foldl (fun acc (r, _) => acc.insert r) {}
  for _ in [0:deps.size] do
    let mut changed := false
    for (r, ds) in deps do
      if cand.contains r && !ds.all (fun | .local n _ => cand.contains n | _ => false) then
        cand := cand.erase r; changed := true
    if !changed then break
  return cand

def isAllocaPtr (allocas : Std.HashSet String) : Value → Bool
  | .local n _ => allocas.contains n | _ => false

def ambiguousDevPtr (allocas : Std.HashSet String) (v : Value) : Bool :=
  match Dump.valTy v with | .ptr _ 0 | .ptr _ 4 => !isAllocaPtr allocas v | _ => false

def readOnlyCall (c : String) : Bool :=
  ["llvm.lifetime", "llvm.prefetch", "llvm.assume", "llvm.dbg"].any (startsWith c ·) ||
    (startsWith c "air." && contains c ".load" && !contains c "atomic")

def storeFloatKind (v : Value) : Option Fk :=
  match (match Dump.valTy v with | .vec _ e => e | t => t) with | .float k => Fk.ofIR? k | _ => none

private def instrWrites (defined : String → Bool) (allocas : Std.HashSet String) (i : Instr) :
    List (Value × Option Fk) :=
  match i.op with
  | .store v p _ =>
    if devPtr p then [(p, storeFloatKind v)]
    else if ambiguousDevPtr allocas p then [(p, none)]
    else []
  | .atomicrmw _ p _ _ | .cmpxchg p .. => [(p, none)]
  | .call c _ args _ =>
    if !defined c && !readOnlyCall c then
      (args.filter fun a => devPtr a || ambiguousDevPtr allocas a).map (·, none)
    else []
  | _ => []

def deviceWrite (defined : String → Bool) (allocas : Std.HashSet String) (i : Instr) : Option (Option Fk) :=
  let ws := instrWrites defined allocas i
  if ws.any (·.2.isNone) then some none else ws.head?.map (·.2)

def deviceStoreKind (fs : List Function) : Option Fk := Id.run do
  let defined : Std.HashSet String := fs.foldl (fun acc f => if f.isDecl then acc else acc.insert f.name) {}
  let mut kinds : List Fk := []
  for f in fs do
    let allocas := allocaPtrs f
    for b in f.blocks do
      for i in b.instrs do
        match deviceWrite defined.contains allocas i with
        | some (some k) => if !kinds.contains k then kinds := k :: kinds
        | some none => return none
        | none => pure ()
  return match kinds with | [k] => some k | _ => none

private def unionList {α : Type} [BEq α] (a b : List α) : List α :=
  b.foldl (fun acc x => if acc.contains x then acc else x :: acc) a

inductive PtrOrigin where
  | known (locs : List Nat) | unknown
  deriving BEq, Repr, Inhabited

def PtrOrigin.join : PtrOrigin → PtrOrigin → PtrOrigin
  | .unknown, _ | _, .unknown => .unknown
  | .known a, .known b => .known (unionList a b)

def PtrOrigin.equiv : PtrOrigin → PtrOrigin → Bool
  | .unknown, .unknown => true
  | .known a, .known b => a.length == b.length && a.all (b.contains ·)
  | _, _ => false

structure BindingStoreInfo where
  floatKinds : List Fk := []
  hasOther : Bool := false
  deriving BEq, Repr, DecidableEq, Inhabited

def BindingStoreInfo.addWrite (info : BindingStoreInfo) : Option Fk → BindingStoreInfo
  | some k => { info with floatKinds := if info.floatKinds.contains k then info.floatKinds else k :: info.floatKinds }
  | none => { info with hasOther := true }

def BindingStoreInfo.merge (a b : BindingStoreInfo) : BindingStoreInfo :=
  { floatKinds := unionList a.floatKinds b.floatKinds, hasOther := a.hasOther || b.hasOther }

def BindingStoreInfo.singleKind? (info : BindingStoreInfo) : Option Fk :=
  if !info.hasOther then match info.floatKinds with | [k] => some k | _ => none else none

private def valOrigin (env : Std.HashMap String PtrOrigin) : Value → PtrOrigin
  | .local n _ => env.getD n .unknown
  | .null _ | .undef _ | .poison _ | .zero _ => .known []
  | _ => .unknown

def ptrOriginsInFn (f : Function) (init : Std.HashMap String PtrOrigin) : Std.HashMap String PtrOrigin := Id.run do
  let deps := ptrDeps f
  let mut env := deps.foldl (fun acc (r, _) => if acc.contains r then acc else acc.insert r (.known [])) init
  let mut stabilized := false
  for _ in [0:deps.size + 1] do
    let mut changed := false
    for (r, ds) in deps do
      let cur := env.getD r .unknown
      let joined := cur.join (ds.foldl (fun acc v => acc.join (valOrigin env v)) (.known []))
      if !PtrOrigin.equiv cur joined then env := env.insert r joined; changed := true
    if !changed then stabilized := true; break
  if !stabilized then for (r, _) in deps do env := env.insert r .unknown
  return env

def bindingStoreKinds (m : Module) (kernel : String) : List (Nat × BindingStoreInfo) := Id.run do
  let some ki := m.kernels.find? (·.name == kernel) | return []
  let fs := kernelFunctions m kernel
  let definedFns : Std.HashMap String Function := fs.foldl (fun acc f => if f.isDecl then acc else acc.insert f.name f) {}
  let mut fnInit : Std.HashMap String (Std.HashMap String PtrOrigin) := {}
  if let some kfn := definedFns[kernel]? then
    let mut kinit : Std.HashMap String PtrOrigin := {}
    for a in ki.args do
      if a.kind == .buffer then
        if let (some loc, some param) := (a.location, kfn.params[a.index]?) then
          kinit := kinit.insert param.name ((kinit.getD param.name (.known [])).join (.known [loc]))
    fnInit := fnInit.insert kernel kinit
  let mut called : Std.HashSet String := ({} : Std.HashSet String).insert kernel
  for _ in [0:fs.length + 1] do
    let mut changed := false
    for f in fs do
      if f.isDecl then continue
      let env := ptrOriginsInFn f (fnInit.getD f.name {})
      for b in f.blocks do
        for i in b.instrs do
          if let .call callee _ args _ := i.op then
            if let some g := definedFns[callee]? then
              if !called.contains callee then called := called.insert callee; changed := true
              let mut ginit := fnInit.getD callee {}
              for (param, arg) in g.params.zip args do
                let cur := ginit.getD param.name (.known [])
                let joined := cur.join (valOrigin env arg)
                if !ginit.contains param.name || !PtrOrigin.equiv cur joined then
                  ginit := ginit.insert param.name joined; changed := true
              fnInit := fnInit.insert callee ginit
    if !changed then break
  for f in fs do
    if !f.isDecl && !called.contains f.name then
      fnInit := fnInit.insert f.name (f.params.foldl (fun acc p => acc.insert p.name .unknown) {})
  let mut perBinding : Std.HashMap Nat BindingStoreInfo := {}
  let mut unattributed : BindingStoreInfo := {}
  for f in fs do
    if f.isDecl then continue
    let allocas := allocaPtrs f
    let env := ptrOriginsInFn f (fnInit.getD f.name {})
    for b in f.blocks do
      for i in b.instrs do
        for (p, wk) in instrWrites definedFns.contains allocas i do
          match valOrigin env p with
          | .known locs => perBinding := locs.foldl (fun acc loc => acc.insert loc ((acc.getD loc {}).addWrite wk)) perBinding
          | .unknown => unattributed := unattributed.addWrite wk
  return ((bufferArgs m kernel).map (·.1) |>.eraseDups).map fun loc =>
    (loc, (perBinding.getD loc {}).merge unattributed)

def bufferTypes (m : Module) (kernel : String) : List (Nat × Option Fk × Nat) :=
  (bufferArgs m kernel).filterMap fun (i, tn) =>
    let t := elemType tn
    match Fk.ofString? t with
    | some k => some (i, some k, k.size)
    | none => (intSizes.lookup t).map fun n => (i, none, n)

def tensorPrefixes : List String :=
  ["__tensorops_impl_matmul2d_op_", "__tensorops_impl_convolution2d_op_",
   "__tensorops_impl_conv2d_cooperative_destination_",
   "air.get_descriptor_size_tensor", "air.init_strided_private_tensor",
   "air.get_extent_private_tensor", "air.get_stride_private_tensor",
   "air.get_stride_bytes_private_tensor", "air.is_null_private_tensor",
   "air.slice_private_tensor_private_tensor",
   "air.get_data_pointer_private_tensor", "air.load_private_tensor",
   "air.store_private_tensor", "air.pack.f.pn", "air.unpack.f.pn"]

def isTensorName (n : String) : Bool := tensorPrefixes.any (startsWith n ·)

def tensorOps (fs : List Function) : Bool :=
  fs.any fun f => isTensorName f.name ||
    f.blocks.any (·.instrs.any fun i => match i.op with | .call c .. => isTensorName c | _ => false)

/-! ## Theorems -/

theorem atomicsOf_false {m : Module} {fs : List Function} (h : atomicsOf m fs = some false) :
    ∀ f ∈ fs, (f.isDecl = true → intrinsic f.name = true ∧ atomicName f.name = false) ∧
      ∀ b ∈ f.blocks, ∀ i ∈ b.instrs, atomicInstr i = false ∧
        externalCall (definedSet m).contains i = false := by
  unfold atomicsOf at h; split at h; · cases h
  rename_i hu
  simp only [Option.some.injEq] at h
  simp only [unknownCode, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    Array.any_eq_true, not_exists, not_and, not_or] at hu
  simp only [atomics, List.any_eq_false, Bool.not_eq_true, Bool.or_eq_false_iff,
    Bool.and_eq_false_iff, Array.any_eq_false] at h
  intro f hf
  obtain ⟨hd, hb⟩ := hu f hf; obtain ⟨ha, hab⟩ := h f hf
  refine ⟨fun hdecl => ⟨by cases hi : intrinsic f.name <;> simp_all,
    ha.resolve_left (by simp [hdecl])⟩, fun b hbm i him => ?_⟩
  obtain ⟨jb, hjb, rfl⟩ := Array.mem_iff_getElem.mp hbm
  obtain ⟨ji, hji, rfl⟩ := Array.mem_iff_getElem.mp him
  exact ⟨hab jb hjb ji hji, Bool.eq_false_iff.mpr (hb jb hjb ji hji)⟩

theorem nondet_atomics_free {m : Module} {exact plainOk differs fixups oob : Bool}
    (h : nondetTier exact plainOk (atomicsOf m m.functions) differs fixups oob = some CONFIRMED) :
    ∀ f ∈ m.functions, (f.isDecl = true → intrinsic f.name = true ∧ atomicName f.name = false) ∧
      ∀ b ∈ f.blocks, ∀ i ∈ b.instrs, atomicInstr i = false ∧
        externalCall (definedSet m).contains i = false :=
  atomicsOf_false (nondet_confirmed h).2.2.1

end AIRLean.Verdict.AirFacts
