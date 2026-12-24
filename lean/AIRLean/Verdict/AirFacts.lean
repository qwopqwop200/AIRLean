import AIRLean.IR.Syntax
import AIRLean.IR.Dump
import AIRLean.Verdict.StageA

/-!
# Premises of CONFIRMED verdicts read from the AIR

Two CONFIRMED verdicts rest on what the kernel's code cannot do. Lean reads them from the `.ll`
file it parses (`AIRLean.IR.Parse.parseModule`), instead of taking them as flags from Python:

* the nondeterminism race (stage A, `nondetTier`): outputs that differ across identical
  replays are a race only in a kernel whose results cannot depend on the order of atomic
  operations. `atomicsOf` over the whole module: `some false` when no function has an atomic
  instruction (`atomicrmw`, `cmpxchg`, a call of `air.atomic.*` or of the system-coherent loads
  and stores) and every called function is in the module or an `air.`/`llvm.` intrinsic; `none`
  (not known) when some code is not in the module (an external function, a linked function, an
  indirect call), which runs only with atomics unknown. Formerly Python's text test for
  `@air.atomic.` (`stage_d_ref.uses_atomics_text`), which this covers (a call of `air.atomic.*` is an
  atomic instruction here).
* stage D (`StageD`): a cap for atomics, and for Metal 4 tensor operations, over the functions
  the kernel reaches (`reach`: its calls and the globals its code and their initialisers name,
  transitively, as `air/parse.load_kernel` loads them); and the float type of `device char*`
  bindings (`deviceStoreKind`, `byteBindings`), the float type and element size of the other
  buffer arguments (`bufferTypes`), from the kernel's `!air.kernel` metadata.

Proved: `atomicsOf_false` (what `some false` means of every function and instruction),
`nondet_atomics_free` (a CONFIRMED nondeterminism race on the module's answer has it).
`tests/lean/test_lean_premises.py` compares the facts with the former Python functions
(`tests/premises_ref.py`) on the test kernels.
-/

namespace AIRLean.Verdict.AirFacts
open AIRLean.IR

/-- The operands of an instruction. -/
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

mutual
private def valueGlobalsAux (fuel : Nat) (v : Value) : List String :=
  match fuel with
  | 0 => []
  | fuel + 1 =>
    match v with
    | .global n _ => [n]
    | .agg _ es => es.flatMap (valueGlobalsAux fuel)
    | .cexpr _ e => exprGlobalsAux fuel e
    | _ => []

private def exprGlobalsAux (fuel : Nat) (e : ConstExpr) : List String :=
  match fuel with
  | 0 => []
  | fuel + 1 =>
    match e with
    | .gep _ _ b idx => (b :: idx).flatMap (valueGlobalsAux fuel)
    | .cast _ v => valueGlobalsAux fuel v
    | .bin _ _ a b | .icmp _ a b | .fcmp _ a b => valueGlobalsAux fuel a ++ valueGlobalsAux fuel b
    | .select c a b => valueGlobalsAux fuel c ++ valueGlobalsAux fuel a ++ valueGlobalsAux fuel b
end

/-- The globals (functions and variables) a value names. -/
def valueGlobals (v : Value) : List String := valueGlobalsAux 10000 v

def exprGlobals (e : ConstExpr) : List String := exprGlobalsAux 10000 e

/-- The names an instruction refers to: its callee and the globals of its operands. -/
def instrRefs (i : Instr) : List String :=
  (match i.op with | .call c .. => [c] | _ => []) ++ (opValues i.op).flatMap valueGlobals

def functionRefs (f : Function) : List String :=
  f.blocks.toList.flatMap fun b => b.instrs.toList.flatMap instrRefs

/-- The names (functions and global variables) `roots` reach through calls and the globals that
code and the reached variables' initialisers name. -/
def reach (m : Module) (roots : List String) : Std.HashSet String := Id.run do
  let fns : Std.HashMap String Function := m.functions.foldl (fun acc f => acc.insert f.name f) {}
  let gvs : Std.HashMap String GlobalVar := m.globals.foldl (fun acc g => acc.insert g.name g) {}
  let mut seen : Std.HashSet String := {}
  let mut work := roots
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

/-- The functions `kernel` reaches (`reach`), in module order. -/
def kernelFunctions (m : Module) (kernel : String) : List Function :=
  let r := reach m [kernel]
  m.functions.filter (r.contains ·.name)

/-- `air.` and `llvm.` functions: intrinsics, whose meaning does not depend on code outside the
module. -/
def intrinsic (n : String) : Bool := startsWith n "air." || startsWith n "llvm."

/-- The atomic functions: `air.atomic.*`, `air.atomic_*`, and the system-coherent loads and stores. -/
def atomicName (n : String) : Bool :=
  ["air.atomic.", "air.atomic_", "air.load.system_coherent", "air.store.system_coherent",
   "air.load.device_coherent", "air.store.device_coherent"].any (startsWith n ·)

def atomicInstr (i : Instr) : Bool :=
  match i.op with
  | .atomicrmw .. | .cmpxchg .. => true
  | .call c .. => atomicName c
  | _ => false

/-- A call of code that is not in the module: not defined (`defined`) and not an intrinsic
(an indirect call is one, `IR.Parse.indirectCallee`). -/
def externalCall (defined : String → Bool) (i : Instr) : Bool :=
  match i.op with
  | .call c .. => !intrinsic c && !defined c
  | _ => false

/-- Some code `fs` may run is not in the module: a non-intrinsic declaration or a call of an
undefined non-intrinsic function. -/
def unknownCode (defined : String → Bool) (fs : List Function) : Bool :=
  fs.any fun f => (f.isDecl && !intrinsic f.name) ||
    f.blocks.any fun b => b.instrs.any (externalCall defined)

/-- An atomic declaration or instruction in `fs`. -/
def atomics (fs : List Function) : Bool :=
  fs.any fun f => (f.isDecl && atomicName f.name) || f.blocks.any fun b => b.instrs.any atomicInstr

/-- The functions module `m` defines. -/
def definedSet (m : Module) : Std.HashSet String :=
  m.functions.foldl (fun acc f => if f.isDecl then acc else acc.insert f.name) {}

/-- Whether code `fs` of module `m` may use atomics: `none` when not all of it is known. -/
def atomicsOf (m : Module) (fs : List Function) : Option Bool :=
  if unknownCode (definedSet m).contains fs then none else some (atomics fs)

/-! ## Stage D's facts of a kernel -/

/-- Float element types stage D compares with a tolerance. -/
inductive Fk where
  | float | half | bfloat
  deriving BEq, Repr, DecidableEq, Inhabited

def Fk.name : Fk → String
  | .float => "float" | .half => "half" | .bfloat => "bfloat"

def Fk.size : Fk → Nat
  | .float => 4 | .half => 2 | .bfloat => 2

def Fk.ofString? : String → Option Fk
  | "float" => some .float | "half" => some .half | "bfloat" => some .bfloat | _ => none

def Fk.ofIR? : FKind → Option Fk
  | .float => some .float | .half => some .half | .bfloat => some .bfloat | .double => none

/-- `stage_d_ref._INT_SIZES`. -/
def intSizes : List (String × Nat) :=
  [("char", 1), ("uchar", 1), ("bool", 1), ("int8_t", 1), ("uint8_t", 1),
   ("short", 2), ("ushort", 2), ("int16_t", 2), ("uint16_t", 2),
   ("int", 4), ("uint", 4), ("int32_t", 4), ("uint32_t", 4), ("atomic_int", 4),
   ("atomic_uint", 4), ("long", 8), ("ulong", 8), ("int64_t", 8), ("uint64_t", 8), ("size_t", 8)]

/-- `str.strip()`. -/
def strip (s : String) : String := s.trimAscii.toString

/-- `stage_d_ref.elem_type` (formerly in `diffexec`): the scalar element
type of an MSL type name, without qualifiers and vector width ('const packed_half4' -> 'half'). -/
def elemType (tn : String) : String :=
  let t := strip (((tn.replace "const" "").replace "volatile" "").replace "packed_" "")
  String.ofList (t.toList.reverse.dropWhile Char.isDigit).reverse

/-- The buffer arguments of `kernel` with a binding index: (index, MSL type name). -/
def bufferArgs (m : Module) (kernel : String) : List (Nat × String) :=
  match m.kernels.find? (·.name == kernel) with
  | some ki => ki.args.filterMap fun a =>
      if a.kind == .buffer then a.location.map (·, a.typeName) else none
  | none => []

/-- `stage_d_ref._BYTE_TYPES`. -/
def byteTypes : List String := ["char", "uchar", "int8_t", "uint8_t", "void", ""]

/-- The buffer arguments declared as bytes (`device char*`). -/
def byteBindings (m : Module) (kernel : String) : List Nat :=
  (bufferArgs m kernel).filterMap fun (i, tn) =>
    if byteTypes.contains (strip ((tn.replace "const" "").replace "volatile" "")) then some i else none

def devPtr (v : Value) : Bool :=
  match Dump.valTy v with
  | .ptr _ 1 => true
  | _ => false

/-- Local pointer names in `f` proven to originate exclusively from local `alloca` instructions
(through `getelementptr`, `bitcast`, `addrspacecast`, `select`, `phi`, `freeze`). -/
def allocaPtrs (f : Function) : Std.HashSet String := Id.run do
  let mut deps : Array (String × List Value) := #[]
  let mut cand : Std.HashSet String := {}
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
        if let some ds := ds? then
          deps := deps.push (r, ds)
          cand := cand.insert r
  for _ in [0:deps.size] do
    let mut changed := false
    for (r, ds) in deps do
      if cand.contains r then
        let ok := ds.all fun
          | .local n _ => cand.contains n
          | _ => false
        if !ok then
          cand := cand.erase r
          changed := true
    if !changed then break
  return cand

def isAllocaPtr (allocas : Std.HashSet String) : Value → Bool
  | .local n _ => allocas.contains n
  | _ => false

/-- A pointer in address space 0 or 4 not proven to originate from a local `alloca` may alias
device memory. -/
def ambiguousDevPtr (allocas : Std.HashSet String) (v : Value) : Bool :=
  match Dump.valTy v with
  | .ptr _ 0 | .ptr _ 4 => !isAllocaPtr allocas v
  | _ => false

/-- `stage_d_ref._READ_ONLY_CALL`. -/
def readOnlyCall (c : String) : Bool :=
  ["llvm.lifetime", "llvm.prefetch", "llvm.assume", "llvm.dbg"].any (startsWith c ·) ||
    (startsWith c "air." && contains c ".load" && !contains c "atomic")

/-- Float kind stored by `v` (scalar or vector), or `none` for non-float / double stores. -/
def storeFloatKind (v : Value) : Option Fk :=
  let t := match Dump.valTy v with
    | .vec _ e => e
    | t => t
  match t with
  | .float k => Fk.ofIR? k
  | _ => none

/-- What a device write of one instruction stores: `some (some k)` a store of float type `k`
(scalar or vector), `some none` any other device write (including stores/calls through address
space 0/4 pointers not proven to come from a local `alloca`), `none` no device write. -/
def deviceWrite (defined : String → Bool) (allocas : Std.HashSet String) (i : Instr) : Option (Option Fk) :=
  match i.op with
  | .store v p _ =>
    if devPtr p then some (storeFloatKind v)
    else if ambiguousDevPtr allocas p then some none
    else none
  | .atomicrmw .. | .cmpxchg .. => some none
  | .call c _ args _ =>
    if !defined c && args.any (fun a => devPtr a || ambiguousDevPtr allocas a) && !readOnlyCall c then
      some none
    else none
  | _ => none

/-- `stage_d_ref.device_store_kind` (formerly in `diffexec`): the
float type when every device write `fs` can make is a store of that one float type. -/
def deviceStoreKind (fs : List Function) : Option Fk := Id.run do
  let defined : Std.HashSet String :=
    fs.foldl (fun acc f => if f.isDecl then acc else acc.insert f.name) {}
  let mut kinds : List Fk := []
  for f in fs do
    let allocas := allocaPtrs f
    for b in f.blocks do
      for i in b.instrs do
        match deviceWrite defined.contains allocas i with
        | some (some k) => if !kinds.contains k then kinds := k :: kinds
        | some none => return none
        | none => pure ()
  match kinds with
  | [k] => return some k
  | _ => return none

/-- Provenance of an SSA pointer value: either a known finite set of `[[buffer(n)]]` binding
indices (empty for local `alloca` / null) or `unknown` (may alias any device binding). -/
inductive PtrOrigin where
  | known (locs : List Nat)
  | unknown
  deriving BEq, Repr, Inhabited

def PtrOrigin.join : PtrOrigin → PtrOrigin → PtrOrigin
  | .unknown, _ | _, .unknown => .unknown
  | .known a, .known b =>
    .known (b.foldl (fun acc x => if acc.contains x then acc else x :: acc) a)

def PtrOrigin.equiv : PtrOrigin → PtrOrigin → Bool
  | .unknown, .unknown => true
  | .known a, .known b => a.length == b.length && a.all (b.contains ·)
  | _, _ => false

/-- Per-binding summary of device writes reaching a buffer binding: the distinct float kinds
stored to it, and whether any non-float or unknown device write may reach it. -/
structure BindingStoreInfo where
  floatKinds : List Fk := []
  hasOther : Bool := false
  deriving BEq, Repr, DecidableEq, Inhabited

def BindingStoreInfo.addWrite (info : BindingStoreInfo) : Option Fk → BindingStoreInfo
  | some k =>
    { info with floatKinds := if info.floatKinds.contains k then info.floatKinds else k :: info.floatKinds }
  | none => { info with hasOther := true }

def BindingStoreInfo.merge (a b : BindingStoreInfo) : BindingStoreInfo :=
  let fks := b.floatKinds.foldl (fun acc k => if acc.contains k then acc else k :: acc) a.floatKinds
  { floatKinds := fks, hasOther := a.hasOther || b.hasOther }

/-- Unique float kind written to a binding when every device write reaching it is of that one float
type (`none` if no float write, multiple float kinds, or any non-float/unknown write). -/
def BindingStoreInfo.singleKind? (info : BindingStoreInfo) : Option Fk :=
  if !info.hasOther then
    match info.floatKinds with
    | [k] => some k
    | _ => none
  else none

private def valOrigin (env : Std.HashMap String PtrOrigin) : Value → PtrOrigin
  | .local n _ => env.getD n .unknown
  | .null _ | .undef _ | .poison _ | .zero _ => .known []
  | _ => .unknown

/-- Intraprocedural pointer-provenance fixpoint for `f`, given initial parameter origins `init`.
Pointers not proven to derive from `init` or local `alloca` (e.g. `load`, `inttoptr`, external call
results) stay `.unknown` (fail-closed). -/
def ptrOriginsInFn (f : Function) (init : Std.HashMap String PtrOrigin) : Std.HashMap String PtrOrigin := Id.run do
  let mut env := init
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
        if let some ds := ds? then
          deps := deps.push (r, ds)
          if !env.contains r then
            env := env.insert r (.known [])
  let mut stabilized := false
  for _ in [0:deps.size + 1] do
    let mut changed := false
    for (r, ds) in deps do
      let cur := env.getD r .unknown
      let nxt := ds.foldl (fun acc v => acc.join (valOrigin env v)) (.known [])
      let joined := cur.join nxt
      if !PtrOrigin.equiv cur joined then
        env := env.insert r joined
        changed := true
    if !changed then
      stabilized := true
      break
  if !stabilized then
    for (r, _) in deps do
      env := env.insert r .unknown
  return env

/-- Per-binding device store float-kind summary for `kernel` over all reached functions.
Attributes each device store / atomic / external call to its target buffer binding(s) via pointer
provenance; writes through pointers of `.unknown` origin are merged conservatively into every
buffer binding. -/
def bindingStoreKinds (m : Module) (kernel : String) : List (Nat × BindingStoreInfo) := Id.run do
  let some ki := m.kernels.find? (·.name == kernel) | return []
  let fs := kernelFunctions m kernel
  let definedFns : Std.HashMap String Function :=
    fs.foldl (fun acc f => if f.isDecl then acc else acc.insert f.name f) {}
  let mut fnInit : Std.HashMap String (Std.HashMap String PtrOrigin) := {}
  if let some kfn := definedFns[kernel]? then
    let mut kinit : Std.HashMap String PtrOrigin := {}
    for a in ki.args do
      if a.kind == .buffer then
        if let (some loc, some param) := (a.location, kfn.params[a.index]?) then
          let cur := kinit.getD param.name (.known [])
          kinit := kinit.insert param.name (cur.join (.known [loc]))
    fnInit := fnInit.insert kernel kinit
  let mut called : Std.HashSet String := ({} : Std.HashSet String).insert kernel
  -- Interprocedural parameter-origin propagation (bounded by `fs.length + 1`, fail-closed).
  for _ in [0:fs.length + 1] do
    let mut changed := false
    for f in fs do
      if f.isDecl then continue
      let env := ptrOriginsInFn f (fnInit.getD f.name {})
      for b in f.blocks do
        for i in b.instrs do
          if let .call callee _ args _ := i.op then
            if let some g := definedFns[callee]? then
              if !called.contains callee then
                called := called.insert callee
                changed := true
              let mut ginit := fnInit.getD callee {}
              for (param, arg) in g.params.zip args do
                let argOrig := valOrigin env arg
                let cur := ginit.getD param.name (.known [])
                let joined := cur.join argOrig
                if !ginit.contains param.name || !PtrOrigin.equiv cur joined then
                  ginit := ginit.insert param.name joined
                  changed := true
              fnInit := fnInit.insert callee ginit
    if !changed then break
  -- Any reached defined helper not called directly (e.g., via global init) gets `.unknown` params.
  for f in fs do
    if !f.isDecl && !called.contains f.name then
      let mut finit : Std.HashMap String PtrOrigin := {}
      for param in f.params do
        finit := finit.insert param.name .unknown
      fnInit := fnInit.insert f.name finit
  let mut perBinding : Std.HashMap Nat BindingStoreInfo := {}
  let mut unattributed : BindingStoreInfo := {}
  let record (orig : PtrOrigin) (wk : Option Fk)
      (pb : Std.HashMap Nat BindingStoreInfo) (ua : BindingStoreInfo) :
      Std.HashMap Nat BindingStoreInfo × BindingStoreInfo :=
    match orig with
    | .known locs =>
      let pb' := locs.foldl (fun acc loc => acc.insert loc ((acc.getD loc {}).addWrite wk)) pb
      (pb', ua)
    | .unknown => (pb, ua.addWrite wk)
  for f in fs do
    if f.isDecl then continue
    let allocas := allocaPtrs f
    let env := ptrOriginsInFn f (fnInit.getD f.name {})
    for b in f.blocks do
      for i in b.instrs do
        match i.op with
        | .store v p _ =>
          if devPtr p then
            let (pb', ua') := record (valOrigin env p) (storeFloatKind v) perBinding unattributed
            perBinding := pb'; unattributed := ua'
          else if ambiguousDevPtr allocas p then
            let (pb', ua') := record (valOrigin env p) none perBinding unattributed
            perBinding := pb'; unattributed := ua'
        | .atomicrmw _ p _ _ | .cmpxchg p .. =>
          let (pb', ua') := record (valOrigin env p) none perBinding unattributed
          perBinding := pb'; unattributed := ua'
        | .call c _ args _ =>
          if !definedFns.contains c && !readOnlyCall c then
            for a in args do
              if devPtr a || ambiguousDevPtr allocas a then
                let (pb', ua') := record (valOrigin env a) none perBinding unattributed
                perBinding := pb'; unattributed := ua'
        | _ => pure ()
  let locs := (bufferArgs m kernel).map (·.1) |>.eraseDups
  return locs.map fun loc =>
    let info := (perBinding.getD loc {}).merge unattributed
    (loc, info)

/-- Per-binding inferred float store kind for each buffer binding of `kernel`. -/
def deviceStoreKindByBinding (m : Module) (kernel : String) : List (Nat × Option Fk) :=
  (bindingStoreKinds m kernel).map fun (loc, info) => (loc, info.singleKind?)

/-- `stage_d_ref._buffer_types` through `binding_float_kinds` and `binding_elem_sizes`: binding index
to (float type, element size) of each buffer argument with a known scalar element type. -/
def bufferTypes (m : Module) (kernel : String) : List (Nat × Option Fk × Nat) :=
  (bufferArgs m kernel).filterMap fun (i, tn) =>
    let t := elemType tn
    match Fk.ofString? t with
    | some k => some (i, some k, k.size)
    | none => (intSizes.lookup t).map fun n => (i, none, n)

/-- Calls of Metal 4 tensor operations (`Sem.Tensor.prefixes`, `findtext.TENSOR_PREFIXES`). -/
def tensorPrefixes : List String :=
  ["__tensorops_impl_matmul2d_op_", "__tensorops_impl_convolution2d_op_",
   "__tensorops_impl_conv2d_cooperative_destination_",
   "air.get_descriptor_size_tensor", "air.init_strided_private_tensor",
   "air.get_extent_private_tensor", "air.get_stride_private_tensor",
   "air.get_stride_bytes_private_tensor", "air.is_null_private_tensor",
   "air.slice_private_tensor_private_tensor",
   "air.get_data_pointer_private_tensor", "air.load_private_tensor",
   "air.store_private_tensor", "air.pack.f.pn", "air.unpack.f.pn"]

def isTensorName (n : String) : Bool :=
  tensorPrefixes.any (startsWith n ·)

def tensorOps (fs : List Function) : Bool :=
  fs.any fun f => isTensorName f.name ||
    f.blocks.any fun b => b.instrs.any fun i =>
      match i.op with
      | .call c .. => isTensorName c
      | _ => false

/-! ## Theorems -/

/-- What `atomicsOf ... = some false` says of the code: no function is an atomic declaration or
an external one, and no instruction is atomic or calls code outside the module. -/
theorem atomicsOf_false {m : Module} {fs : List Function} (h : atomicsOf m fs = some false) :
    ∀ f ∈ fs, (f.isDecl = true → intrinsic f.name = true ∧ atomicName f.name = false) ∧
      ∀ b ∈ f.blocks, ∀ i ∈ b.instrs, atomicInstr i = false ∧
        externalCall (definedSet m).contains i = false := by
  unfold atomicsOf at h
  split at h
  · cases h
  · rename_i hu
    simp only [Option.some.injEq] at h
    simp only [unknownCode, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
      Array.any_eq_true, not_exists, not_and, not_or] at hu
    simp only [atomics, List.any_eq_false, Bool.not_eq_true, Bool.or_eq_false_iff,
      Bool.and_eq_false_iff, Array.any_eq_false] at h
    intro f hf
    obtain ⟨hd, hb⟩ := hu f hf
    obtain ⟨ha, hab⟩ := h f hf
    refine ⟨fun hdecl => ⟨?_, ha.resolve_left (by simp [hdecl])⟩, fun b hbm i him => ⟨?_, ?_⟩⟩
    · cases hi : intrinsic f.name
      · exact absurd hi (hd hdecl)
      · rfl
    · obtain ⟨jb, hjb, rfl⟩ := Array.mem_iff_getElem.mp hbm
      obtain ⟨ji, hji, rfl⟩ := Array.mem_iff_getElem.mp him
      exact hab jb hjb ji hji
    · obtain ⟨jb, hjb, rfl⟩ := Array.mem_iff_getElem.mp hbm
      obtain ⟨ji, hji, rfl⟩ := Array.mem_iff_getElem.mp him
      exact Bool.eq_false_iff.mpr (hb jb hjb ji hji)

/-- The nondeterminism race (`nondetTier`) on the module's own answer: a CONFIRMED race
was seen on a module none of whose functions uses atomics or runs code outside the module. -/
theorem nondet_atomics_free {m : Module} {exact plainOk differs fixups oob : Bool}
    (h : nondetTier exact plainOk (atomicsOf m m.functions) differs fixups oob = some CONFIRMED) :
    ∀ f ∈ m.functions, (f.isDecl = true → intrinsic f.name = true ∧ atomicName f.name = false) ∧
      ∀ b ∈ f.blocks, ∀ i ∈ b.instrs, atomicInstr i = false ∧
        externalCall (definedSet m).contains i = false :=
  atomicsOf_false (nondet_confirmed h).2.2.1

end AIRLean.Verdict.AirFacts
