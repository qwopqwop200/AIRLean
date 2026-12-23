import Lean.Data.Json
import AIRLean.Rec.Recording
import AIRLean.Sem.Sparse
import AIRLean.Check.Replay

/-!
# The taint monitor's case, built from the launch

`monitorcheck` runs the taint monitor on a case (`docs/developer.md`): the kernel, the grid, the
threadgroups and the memory every binding points into right after the interpreter's setup. This
module builds that case from the launch itself: the dispatch line of the recording format
(`Dispatch.to_json`, read by `Rec.parseDispatch`), the parsed AIR and the run's parameters (seed,
threadgroups, options). It is `Machine.setup`'s memory part (`tests/sem_ref/machine.py`:
`_setup_args`, `_setup_pointer_targets`, `_apply_extent`, `texture._place`) followed by
`leandiff._case` with `aliasing`:

* each `MTLBuffer` whose bindings have no logical length is one store of its whole size
  (`alloc_length`), one allocation per address space it is bound in; with a logical length, a
  store over the bindings' span, one allocation (a view: `sbase`, `abase`) per binding; a binding
  without a buffer id is a store of its own;
* the store's bytes: generated values (`Sparse.genFillG`, `random.Random(seed · 1000003 + 17)`
  drawn in setup order) where nothing is recorded, then the snapshots (and the bytes before the
  offset), then every exact snapshot again; byte states 1 (exact), 2 (generated) and 4 outside a
  read-only input tensor's storage (`_apply_extent`);
* `setBytes` data (constant space, exact), absent `[[function_constant]]` buffers (generated),
  the resources a stored pointer points into (`resource <id>`), the pointers the host stored
  (`slots`, in allocation terms; their 8 bytes are rewritten by `monitorcheck`), the recorded GPU
  address ranges (`gpu_addresses`, `non_resident`);
* a texture made from a writable buffer it cannot be placed in taints that buffer (`_place`).

`build` gives the case's JSON and its files (`a<K>.bin`), as `leandiff.export` wrote them; a
launch the setup or the case cannot take is an error with the export's reason. The differential
test `tests/lean/test_lean_case.py` compares the two field by field on the committed cases and on
launches with views, stored pointers, resources, extents and textures.
-/

namespace AIRLean.Rec.Case
open Lean AIRLean.IR AIRLean.Sem AIRLean.Sem.PyRandom

/-- `random.Random(n)` for an integer `n` (`random_seed`: the 32-bit words of `|n|`, least
significant first). -/
def ofInt (n : Int) : MT := Id.run do
  let mut x := n.natAbs
  let mut key : Array UInt32 := #[]
  while x > 0 do
    key := key.push (x % 2 ^ 32).toUInt32
    x := x / 2 ^ 32
  return initByArray (if key.isEmpty then #[0] else key)

/-- Buffers of this span or more are sparse in the interpreter (`runopts.SPARSE_FROM`). -/
def sparseFrom : Nat := 256 <<< 20
/-- Pointer-target buffers larger than this are not modelled (`machine.RESOURCE_MAX`). -/
def resourceMax : Nat := 256 <<< 20

/-! ## Pointer holders (`machine.holder_type`, `_pointer_holder`) -/

/-- (has a leaf, every leaf a non-pointer narrower than 8 bytes, some leaf wider than a byte) of
the scalar leaves of `t` (`Codec._flatten`); none where the codec has none. -/
def leafStats (L : Layout) (fuel : Nat) (t : Ty) : Option (Bool × Bool × Bool) := do
  match fuel with
  | 0 => none
  | fuel + 1 =>
    match L.resolve t with
    | .int b =>
      let n := if b == 1 then 1 else (b + 7) / 8
      some (true, n < 8, n > 1)
    | .float k => let n := k.bits / 8; some (true, n < 8, n > 1)
    | .ptr .. => some (true, false, true)
    | .vec n e =>
      if L.resolve e == .int 1 then none
      if n == 0 then some (false, true, false) else leafStats L fuel e
    | .arr n e => if n == 0 then some (false, true, false) else leafStats L fuel e
    | .struct fs _ =>
      fs.foldlM (fun (a, b, c) f => do
        let (a', b', c') ← leafStats L fuel f
        pure (a || a', b && b', c || c')) (false, true, false)
    | _ => none

def narrowStruct : String := "<struct of numbers narrower than a pointer>"

/-- `holder_type`: `NARROW_STRUCT` for a pointer to a struct or array whose every scalar is a
number narrower than 8 bytes, not all single bytes; else the metadata type name. -/
def holderType (L : Layout) (typeName : String) (pty : Ty) : String :=
  match pty with
  | .ptr t _ =>
    match L.resolve t with
    | .struct .. | .arr .. =>
      if (L.info t).toOption.isNone then typeName else
      match leafStats L 64 t with
      | some (true, true, true) => narrowStruct
      | _ => typeName
    | _ => typeName
  | _ => typeName

/-- `X\d*` for one of `xs`, after an optional `atomic_`. -/
def namedDigits (xs : List String) (tn : String) : Bool :=
  let s := if tn.startsWith "atomic_" then (tn.drop 7).toString else tn
  xs.any fun x => s.startsWith x && ((s.drop x.length).toString.all Char.isDigit)

/-- How a recorded pointer in a holder of element type `tn` is applied (`_pointer_holder`):
`none` (a number), `taint`, `raw` (an 8-byte integer) or `exact`. -/
def pointerHolder (tn : String) : Option String :=
  let tn := tn.trimAscii.toString
  let word (c : Char) := c.isAlphanum || c == '_'
  if tn == narrowStruct then none
  else if ["char", "uchar", "int8_t", "uint8_t", "void", ""].contains tn then some "taint"
  else if namedDigits ["long", "ulong", "int64_t", "uint64_t", "size_t", "ptrdiff_t", "intptr_t",
      "uintptr_t"] tn then some "raw"
  else if namedDigits ["float", "half", "bfloat", "bool", "char", "uchar", "short", "ushort", "int",
      "uint", "int8_t", "int16_t", "int32_t", "uint8_t", "uint16_t", "uint32_t"] tn then none
  else
    let s := if tn.startsWith "atomic_" then (tn.drop 7).toString else tn
    if s.startsWith "packed_" && s.length > 7 && (s.drop 7).toString.all word then none
    else some "exact"

/-! ## The setup -/

/-- A sparse store (`machine.Sparse`: an `MTLBuffer` span of `sparseFrom` bytes or more, the
finder's case only): its pages are filled on first access, as `Sem.Sparse.Spec` says. -/
structure SparseStore where
  /-- `Sparse.key`: the buffer id, or `#<binding index>` for a binding without one. -/
  key : String
  size : Nat
  typeName : String := ""
  typeSize : Nat := 4
  gen : Array (Nat × Nat) := #[]
  windows : Array (Nat × ByteArray × UInt8) := #[]
  ext : Option (Nat × Nat) := none
  deriving Inhabited

/-- Bytes and byte states of one store (an `MTLBuffer`, a `setBytes` argument, ...); a sparse
store's are empty. -/
structure Store where
  data : ByteArray
  state : ByteArray
  sp : Option SparseStore := none
  deriving Inhabited

def Store.size (x : Store) : Nat := match x.sp with
  | some p => p.size
  | none => x.data.size

/-- An allocation of the case (`state.Alloc`), on store `store` from byte `sbase` on. -/
structure Alloc where
  name : String
  kind : String
  space : Nat
  size : Nat
  store : Nat
  sbase : Nat := 0
  abase : Nat := 0
  /-- `Alloc.store_id`: the buffer id; for a binding without one `#<K>` (Python's names the
  interpreter's allocation id, `#<uid>`); none for others. -/
  storeId : Option String := none
  index : Int := -1
  resource : Bool := false
  /-- A whole MTLBuffer's tensor storage (`_apply_extent`): the input extent its bytes outside
  are stale in, whether any binding gave an extent, and where it came from. -/
  extIn : Option (Nat × Nat) := none
  extAny : Bool := false
  extSrc : Option String := none
  deriving Inhabited

/-- A binding of a buffer argument (`Machine.buffer_views`): the allocation, the binding, the
store's writable flag and where the binding starts in the allocation (`view_start`). -/
structure View where
  idx : Nat
  alloc : Nat
  b : Rec.Binding
  wflag : Nat
  start : Nat

/-- The launch as the setup leaves it. -/
structure Setup where
  stores : Array Store := #[]
  allocs : Array Alloc := #[]
  views : Array View := #[]
  wflags : Array Bool := #[]
  rng : MT
  /-- (alloc, offset in it, target alloc, target offset, host bytes) of each pointer stored. -/
  slots : Array (Nat × Nat × Nat × Int × Option Nat) := #[]
  ga : Array (Int × Int × Nat × Nat) := #[]
  /-- (lo, hi, buffer id) of the GPU address ranges of buffers not made resident. -/
  nonres : Array (Int × Int × String) := #[]
  /-- The multi-fill pattern of generated bytes (`Machine.fill`; empty: seeded values). -/
  fillPat : String := ""
  /-- Some bytes were generated (`Machine.generated`). -/
  generated : Bool := false
  /-- The bytes of the dense bound buffers (`Machine.dense_bytes`). -/
  dense : Nat := 0
  /-- The setup's notes (`SemResult.notes`), in its order. -/
  notes : Array String := #[]
  /-- Per texture argument: its index, name, recorded entry and where a 2D texture made from a
  buffer lies (allocation, offset in its store, bytes per row; `texture._place`). -/
  texs : Array (Nat × String × Option Json × Option (Nat × Nat × Nat)) := #[]

def bytesOf : Option Rec.Src → Except String (Option ByteArray)
  | none => pure none
  | some (.bytes b) => pure (some b)
  | some _ => throw "a snapshot outside the dispatch line"

def setRange (s : ByteArray) (lo hi : Nat) (x : UInt8) : ByteArray :=
  if lo < hi then (Sparse.bytesOf (hi - lo) x).copySlice 0 s lo (hi - lo) else s

def Setup.fill (s : Setup) (tn : String) (es n : Nat) : Setup × ByteArray :=
  let (b, g) := Sparse.genFillG { size := n, seed := "", typeName := tn, typeSize := es, fill := s.fillPat } n s.rng
  ({ s with rng := g, generated := s.generated || n > 0 }, b)

def Setup.mkAlloc (s : Setup) (a : Alloc) : Setup × Nat :=
  ({ s with allocs := s.allocs.push a }, s.allocs.size)

/-- A new store and its writable flag. -/
def Setup.newStore (s : Setup) (data state : ByteArray) : Setup × Nat :=
  ({ s with stores := s.stores.push ⟨data, state, none⟩, wflags := s.wflags.push false }, s.stores.size)

/-- A new sparse store (`machine.Sparse`) of `size` bytes, its writable flag false. -/
def Setup.newSparse (s : Setup) (key : String) (size : Nat) : Setup × Nat :=
  ({ s with stores := s.stores.push ⟨.empty, .empty, some { key, size }⟩, wflags := s.wflags.push false },
   s.stores.size)

def Setup.modifyStore (s : Setup) (k : Nat) (f : Store → Store) : Setup :=
  { s with stores := s.stores.modify k f }

def Setup.modifySparse (s : Setup) (k : Nat) (f : SparseStore → SparseStore) : Setup :=
  s.modifyStore k fun x => { x with sp := x.sp.map f }

/-- `_storage_extent` of the bindings `bs` of one `MTLBuffer`: the union of the input extents
(`EXACT_EXTENTS` sources), whether any binding has an extent, and the source named. -/
def storageExtent (bs : Array Rec.Binding) : Option (Nat × Nat) × Bool × Option String :=
  bs.foldl (fun (ein, any, src) b => match b.extent with
    | some (lo, hi) =>
      if lo < 0 || hi < lo then (ein, any, src) else
      let bsrc := b.extentSrc
      if ["torch-input", "kernel-arg", "annotation"].contains (bsrc.getD "") then
        (some (match ein with
          | some (a, c) => (min a lo.toNat, max c hi.toNat)
          | none => (lo.toNat, hi.toNat)), true, if src == some "annotation" then src else bsrc)
      else (ein, true, if src.isNone then bsrc else src)
    | none => (ein, any, src)) (none, false, none)

/-- The integer of a JSON number without a fraction. -/
def intOf? : Json → Option Int
  | .num n => if n.exponent == 0 then some n.mantissa else none
  | _ => none

/-- The notes `Machine.setup` makes before the buffers: a function constant the launch does not
provide (`_init_function_constant`), a threadgroup argument without a length (`_setup_args`). -/
def earlyNotes (mod : IR.Module) (L : Layout) (ki : KernelInfo) (fcs tm : Json) : Array String := Id.run do
  let mut notes := #[]
  let gs := mod.globals.toArray.qsort fun a b => a.line < b.line || (a.line == b.line && a.name < b.name)
  for g in gs do
    if g.name.startsWith "llvm." || g.as == 3 then continue
    if let .func .. := L.resolve g.ty then continue
    if (L.info g.ty).toOption.isNone then continue
    let fc := mod.functionConstants.find? (·.global == some g.name)
    if fc.isNone && !g.externallyInitialized then continue
    let idx := fc.bind (·.index)
    if (idx.bind fun i => (fcs.getObjVal? (toString i)).toOption).isSome then continue
    let name := match fc with
      | some e => e.name.getD "None"
      | none => "None"
    notes := notes.push s!"function constant {name} (index {(idx.map toString).getD "None"}) not provided: using 0 (tainted)"
  for ka in ki.args do
    if ka.kind != .threadgroup || ka.unused then continue
    let idx := ka.location.getD 0
    if (tm.getObjVal? (toString idx)).toOption.isNone then
      notes := notes.push s!"threadgroup({idx}) length not set: size 0"
  return notes

/-- The memory of launch `d` (`o`: its dispatch line) of kernel `kname` of `mod` right after
`Machine.setup` with seed `seed`, or why the setup or the case cannot take it. `sparse`: an
`MTLBuffer` span of `sparseMin` bytes or more (`sparseFrom`, the run's `sparse_from`) is a sparse
store (the finder's case), else the launch is refused; `fill`: the multi-fill pattern of generated
bytes (`Machine.fill`). -/
def setup (mod : IR.Module) (kname : String) (d : Rec.Dispatch) (o : Json) (seed : Int)
    (maxBufferBytes : Nat) (sparse : Bool := false) (fill : String := "")
    (sparseMin : Nat := sparseFrom) : Except String Setup := do
  let L := Layout.ofModule mod
  let some f := mod.functions.find? (·.name == kname) | throw s!"kernel {kname} not in module"
  let some ki := mod.kernels.find? (·.name == kname) | throw s!"kernel {kname} not in module"
  let params := f.params.toArray
  let fcs := (Rec.get? o "function_constants").getD (.obj {})
  let tm := (Rec.get? o "threadgroup_memory").getD (.obj {})
  let early := earlyNotes mod L ki fcs tm
  -- a function constant the launch does not provide is generated (`_init_function_constant`)
  let mut s : Setup := { rng := ofInt (seed * 1000003 + 17), fillPat := fill, notes := early,
                         generated := early.any (·.startsWith "function constant ") }
  -- the buffer parameters, and the bindings of each MTLBuffer in their order
  let mut bufParams : Array (KernelArg × Param × Ty) := #[]
  for ka in ki.args do
    let some p := params[ka.index]? | throw s!"argument {ka.index} is not a parameter"
    let pty := L.resolve p.ty
    match ka.kind with
    | .buffer => bufParams := bufParams.push (ka, p, pty)
    | .threadgroup | .builtin | .texture | .sampler | .raytracing => pure ()
    | .other => if !ka.unused then throw s!"kernel argument kind ({ka.name}) unsupported"
  let mut stores : Array (String × Array Rec.Binding) := #[]
  for (ka, _, _) in bufParams do
    let some b := d.buffer? (Int.ofNat (ka.location.getD 0)) | continue
    if b.bufferId == "" then continue
    stores := match stores.findIdx? (·.1 == b.bufferId) with
      | some i => stores.modify i fun (k, bs) => (k, bs.push b)
      | none => stores.push (b.bufferId, #[b])
  let dlen (b : Rec.Binding) : Except String Nat := do
    pure (((← bytesOf b.data).map (·.size)).getD 0)
  -- (buffer id, lo, store, whole) of each MTLBuffer
  let mut spans : Array (String × Nat × Nat × Bool) := #[]
  let mut need : Array (String × Nat) := #[]
  let put (need : Array (String × Nat)) (k : String) (v : Nat) :=
    match need.findIdx? (·.1 == k) with
    | some i => need.set! i (k, v)
    | none => need.push (k, v)
  for (bid, bs) in stores do
    let some b0 := bs[0]? | continue
    let whole := bs.all (·.logicalLength.isNone)
    let mut lo := 0
    let mut hi := 0
    if whole then
      for b in bs do hi := max hi (max (b.allocLength.getD 0) (b.offset + max b.length (← dlen b)))
    else
      lo := bs.foldl (fun l b => min l b.offset) b0.offset
      for b in bs do hi := max hi (b.offset + max b.length (← dlen b))
    need := put need s!"buffer({b0.index})" (hi - lo)
    let (s', st) ← if hi - lo ≥ sparseMin then
        if sparse then pure (s.newSparse bid (hi - lo))
        else throw s!"buffer({b0.index}): sparse (not in a case)"
      else pure (s.newStore (Sparse.bytesOf (hi - lo) 0) (Sparse.bytesOf (hi - lo) 0))
    s := s'
    spans := spans.push (bid, lo, st, whole)
  for (ka, _, _) in bufParams do
    let some b := d.buffer? (Int.ofNat (ka.location.getD 0)) | continue
    if b.bufferId == "" then need := put need s!"buffer({b.index})" (max b.length (← dlen b))
  -- `_check_dense`
  let dense := (need.filter (·.2 < sparseMin)).foldl (· + ·.2) 0
  if dense > maxBufferBytes then throw "buffer too large"
  s := { s with dense }
  let mut holders : Array (Int × String) := #[]
  let mut bytesAllocs : Array (Int × Nat) := #[]
  let mut prefilled : Array String := #[]
  -- (store, lo, hi, bytes) of every exact snapshot
  let mut exact : Array (Nat × Nat × Nat × ByteArray) := #[]
  -- the whole-MTLBuffer allocations: (buffer id, address space, alloc)
  let mut wholeAllocs : Array (String × Nat × Nat) := #[]
  for (ka, p, pty) in bufParams do
    let idx := ka.location.getD 0
    holders := holders.push (Int.ofNat idx, holderType L ka.typeName pty)
    let space : Nat := match pty with | .ptr _ as => as | _ => (ka.addressSpace.filter (· != 0)).getD 1
    let off := Check.Replay.fcGuard mod fcs ka == some (some true)
    let b? := if off then none else d.buffer? (Int.ofNat idx)
    let some b := b? | do
      let byts := if off then none else (d.bytesArgs.find? (·.1 == Int.ofNat idx)).map (·.2)
      if let some bs := byts then
        let (s', st) := s.newStore bs (Sparse.bytesOf bs.size 1)
        let name := s!"setBytes({idx}) '{ka.name}'"
        let (s', k) := Setup.mkAlloc s'
          { name, kind := "bytes", space := 2, size := bs.size, store := st, index := Int.ofNat idx }
        s := s'
        bytesAllocs := bytesAllocs.push (Int.ofNat idx, k)
        continue
      if ka.unused then continue
      if ka.raw.contains "air.function_constant" then
        let size := [Check.Replay.derefSize p.attrs, ka.bufferSize].findSome? (·.filter (· != 0)) |>.getD 4096
        let (s', data) := s.fill ka.typeName (ka.typeSize.getD 4) size
        let (s', st) := s'.newStore data (Sparse.bytesOf size 2)
        let name := s!"absent buffer({idx}) '{ka.name}'"
        let (s', _) := Setup.mkAlloc s' { name, kind := "absent", space, size, store := st, index := Int.ofNat idx }
        let note := s!"buffer({idx}) '{ka.name}' (function-constant argument) not bound: contents unknown"
        s := { s' with notes := s'.notes.push note }
        continue
      let note := if d.nilBuffers.contains (Int.ofNat idx) then s!"buffer({idx}) '{ka.name}' is bound to nil"
        else s!"buffer({idx}) '{ka.name}' is not bound"
      s := { s with notes := s.notes.push note }
      continue     -- nil or not bound: no memory
    let data? ← bytesOf b.data
    let dsize := (data?.map (·.size)).getD 0
    let phys := max b.length dsize
    let bound ← match b.logicalLength with
      | none => pure b.length
      | some l => if l < 0 then throw s!"buffer({idx}): a negative logical length" else pure l.toNat
    let span := spans.find? (·.1 == b.bufferId)
    let (lo, st, isWhole) ← match span with
      | some (_, lo, st, w) => pure (lo, st, w)
      | none =>
        if phys ≥ sparseMin then
          if !sparse then throw s!"buffer({idx}): sparse (not in a case)"
          let (s', st) := s.newSparse s!"#{idx}" phys
          s := s'
          pure (0, st, false)
        else
          let (s', st) := s.newStore (Sparse.bytesOf phys 0) (Sparse.bytesOf phys 0)
          s := s'
          pure (0, st, false)
    let sbase := b.offset - lo
    let mut gen := !(b.valid && data?.isSome)
    if s.stores[st]!.sp.isSome then
      -- nothing is filled now: the pages are filled on first access (`Machine._fill_page`)
      gen := true
      s := s.modifySparse st fun sp =>
        let sp := if sp.gen.isEmpty then { sp with typeName := ka.typeName, typeSize := ka.typeSize.getD 4 } else sp
        let sp := { sp with gen := sp.gen.push (if isWhole then (0, sp.size) else (sbase, sbase + phys)) }
        match data? with
        | some dd => { sp with windows := sp.windows.push (sbase, dd.extract 0 phys, if b.valid then 1 else 2) }
        | none => sp
      if let some dd := data? then
        if b.valid then
          let n := min dd.size phys
          exact := exact.push (st, sbase, sbase + n, dd.extract 0 n)
    else
      if isWhole && !prefilled.contains b.bufferId then
        prefilled := prefilled.push b.bufferId
        let n := s.stores[st]!.data.size
        let (s', g) := s.fill ka.typeName (ka.typeSize.getD 4) n
        s := s'.modifyStore st fun x => { x with data := g, state := Sparse.bytesOf n 2 }
      if isWhole && sbase > 0 then
        if let some bf ← bytesOf b.before then
          let n0 := min bf.size sbase
          s := s.modifyStore st fun x => { x with data := bf.copySlice 0 x.data 0 n0 }
          if b.valid then exact := exact.push (st, 0, n0, bf.extract 0 n0)
      match data? with
      | some dd =>
        s := s.modifyStore st fun x => { x with data := dd.copySlice 0 x.data sbase dd.size }
        if dd.size < phys then
          let (s', sub) := s.fill ka.typeName (ka.typeSize.getD 4) (phys - dd.size)
          s := s'.modifyStore st fun x => { x with data := sub.copySlice 0 x.data (sbase + dd.size) sub.size }
          gen := true
        if b.valid then
          let nd := min dd.size phys
          exact := exact.push (st, sbase, sbase + nd, dd.extract 0 nd)
      | none =>
        let (s', sub) := s.fill ka.typeName (ka.typeSize.getD 4) phys
        s := s'.modifyStore st fun x => { x with data := sub.copySlice 0 x.data sbase sub.size }
      s := s.modifyStore st fun x => { x with state := setRange x.state sbase (sbase + phys) (if gen then 2 else 1) }
    let name := s!"buffer({idx}) '{ka.name}'"
    if !(p.attrs.contains "readonly" || ka.access == some "read" || space == 2) then
      s := { s with wflags := s.wflags.set! st true }
    if isWhole then
      if let some (_, _, k) := wholeAllocs.find? fun (bid, sp, _) => bid == b.bufferId && sp == space then
        s := { s with allocs := s.allocs.modify k fun a => { a with name := s!"{a.name} = {name}" },
                      views := s.views.push { idx, alloc := k, b, wflag := st, start := b.offset } }
        continue
    let storeId := if b.bufferId != "" then b.bufferId else s!"#{s.allocs.size}"
    let (s', k) := if isWhole then
        Setup.mkAlloc s
          { name, kind := "buffer", space, size := s.stores[st]!.size, store := st, storeId,
            index := Int.ofNat idx }
      else
        Setup.mkAlloc s
          { name, kind := "buffer", space, size := bound, store := st, sbase, abase := b.offset, storeId,
            index := Int.ofNat idx }
    s := s'
    if isWhole then wholeAllocs := wholeAllocs.push (b.bufferId, space, k)
    s := { s with views := s.views.push { idx, alloc := k, b, wflag := st,
                                          start := if isWhole then b.offset else sbase } }
  -- bytes a valid snapshot of any binding covers are exact
  for (st, lo, hi, snap) in exact do
    if s.stores[st]!.sp.isSome then
      s := s.modifySparse st fun sp => { sp with windows := sp.windows.push (lo, snap, 1) }
    else if lo < hi then
      s := s.modifyStore st fun x => { x with data := snap.copySlice 0 x.data lo (hi - lo), state := setRange x.state lo hi 1 }
  -- tensor extents of the whole MTLBuffers (`_apply_extent`)
  for (bid, _, k) in wholeAllocs do
    let some (_, bs) := stores.find? (·.1 == bid) | continue
    let (ein, any, src) := storageExtent bs
    s := { s with allocs := s.allocs.modify k fun a => { a with extAny := any, extSrc := src } }
    let some (lo, hi) := ein | continue
    let a := s.allocs[k]!
    if !(lo ≤ hi && hi ≤ a.size) || (lo == 0 && hi == a.size) then continue
    s := { s with allocs := s.allocs.modify k fun a => { a with extIn := some (lo, hi) } }
    if s.stores[a.store]!.sp.isSome then
      s := s.modifySparse a.store fun sp => { sp with ext := some (lo, hi) }
    else
      s := s.modifyStore a.store fun x => { x with state := setRange (setRange x.state 0 lo 4) hi a.size 4 }
  -- the pointers the host stored (`_setup_pointer_targets`)
  let mut targets : Array (String × Nat × Nat) := #[]
  for v in s.views do
    if v.b.bufferId != "" && !targets.any (·.1 == v.b.bufferId) then
      let a := s.allocs[v.alloc]!
      let whole := wholeAllocs.any fun (bid, sp, k) => bid == v.b.bufferId && sp == a.space && k == v.alloc
      targets := targets.push (v.b.bufferId, v.alloc, if whole then 0 else a.abase)
  for (bid, _, k) in wholeAllocs do
    if !targets.any (·.1 == bid) then targets := targets.push (bid, k, 0)
  let holderOf (i : Int) : String := ((holders.reverse.find? (·.1 == i)).map (·.2)).getD ""
  let rawFixups := match Rec.get? o "pointer_fixups" with | some (.arr a) => a | _ => #[]
  let texs := match Rec.get? o "textures" with | some (.arr a) => a | _ => #[]
  let texBids : Array String := texs.filterMap fun t =>
    match Rec.get? t "buffer" with
    | some (.str bid) => if bid.isEmpty then none else some bid
    | _ => none
  let howOf (f : Json) : Option String :=
    if Rec.get? f "in" == some (.str "resource") then some "taint"
    else pointerHolder (match (Rec.get? f "index").bind intOf? with | some i => holderOf i | none => "")
  let wanted := rawFixups.filterMap fun f => if (howOf f).isSome then Rec.get? f "target" else none
  for r in d.resources do
    let bid := r.bufferId
    let isTexBack := r.resident == some "texture" && texBids.contains bid
    if bid == "" || targets.any (·.1 == bid) || !(wanted.contains (.str bid) || isTexBack) then continue
    if r.resident == some "none" && r.gpuAddress.any (· != 0) then
      let size := max (r.allocLength.getD 0) (r.offset + r.length)
      let lo : Int := (r.gpuAddress.getD 0 : Int) - r.offset
      s := { s with nonres := s.nonres.push (lo, lo + size, bid) }
      continue
    let rdata ← bytesOf r.data
    let size := max (r.allocLength.getD 0) (r.offset + max r.length ((rdata.map (·.size)).getD 0))
    if size > resourceMax then continue
    let mut data := Sparse.bytesOf size 0
    if size ≤ 1 <<< 20 then
      let (s', g) := s.fill "" 4 size
      s := s'
      data := g
    let mut state := Sparse.bytesOf size 2
    if let some bf ← bytesOf r.before then
      if r.offset > 0 then
        let n0 := min bf.size r.offset
        data := bf.copySlice 0 data 0 n0
        if r.valid then state := setRange state 0 n0 1
    if let some dd := rdata then
      let n1 := min dd.size (size - r.offset)
      data := dd.copySlice 0 data r.offset n1
      if r.valid then state := setRange state r.offset (r.offset + n1) 1
    let (s', st) := s.newStore data state
    let (s', k) := Setup.mkAlloc s'
      { name := s!"resource {bid}", kind := "buffer", space := 1, size, store := st, storeId := bid,
        resource := true }
    s := s'
    targets := targets.push (bid, k, 0)
  -- the recorded GPU address ranges (`Machine.ga_table`)
  let mut seen : Array String := #[]
  for b in d.buffers ++ d.resources do
    let some ga := b.gpuAddress | continue
    if ga == 0 || b.bufferId == "" || seen.contains b.bufferId then continue
    let some (_, k, start) := targets.find? (·.1 == b.bufferId) | continue
    seen := seen.push b.bufferId
    let base : Int := (ga : Int) - b.offset
    s := { s with ga := s.ga.push (base, base + max (b.allocLength.getD 0) (b.offset + b.length), k, start) }
  -- each applied pointer: its holder's 8 bytes become a slot; a byte or unknown holder's taints
  let mut written : Array (Nat × Nat × Nat × Int) := #[]
  for f in rawFixups do
    let some how := howOf f | continue
    let some (.str tgt) := Rec.get? f "target" | continue
    let some off := (Rec.get? f "offset").bind intOf? | continue
    let some (_, ta, start) := targets.find? (·.1 == tgt) | continue
    let some toff := (Rec.get? f "target_offset").bind intOf? | continue
    if how == "raw" then continue
    let inBytes := Rec.get? f "in" == some (.str "bytes")
    let inRes := Rec.get? f "in" == some (.str "resource")
    let holder : Option (Nat × Int) :=
      if inRes then
        match Rec.get? f "buffer" with
        | some (.str hbid) =>
          (targets.find? (·.1 == hbid)).map fun (_, ha, _) =>
            let a := s.allocs[ha]!
            (ha, off - ((a.abase : Int) - a.sbase))
        | _ => none
      else
        match (Rec.get? f "index").bind intOf? with
        | some idx =>
          if inBytes then ((bytesAllocs.find? (·.1 == idx)).map (·.2)).map (·, off)
          else (s.views.find? (·.idx == idx)).map fun v => (v.alloc, (v.start : Int) + off)
        | none => none
    let some (ha, pos) := holder | continue
    let a := s.allocs[ha]!
    -- (a sparse store has no bytes here: the finder's case refuses stored pointers with one)
    if pos < 0 || pos.toNat < a.sbase || pos.toNat + 8 > s.stores[a.store]!.data.size then continue
    let pos := pos.toNat
    if how == "taint" then
      s := s.modifyStore a.store fun x => { x with state := (List.range 8).foldl (fun st i =>
        if st[pos + i]! == 1 then st.set! (pos + i) 2 else st) x.state }
    written := (written.filter fun (h, p, _, _) => !(h == a.store && p == pos)).push (a.store, pos, ta, toff - start)
    let rec_ : Option ByteArray :=
      if inRes then
        match Rec.get? f "buffer" with
        | some (.str hbid) => (d.resources.find? (fun b => b.bufferId == hbid)).bind fun b => (bytesOf b.data).toOption.join
        | _ => none
      else match (Rec.get? f "index").bind intOf? with
        | some idx =>
          if inBytes then (d.bytesArgs.find? (fun p => p.1 == idx)).map (·.2)
          else (d.buffers.find? (fun b => b.index == idx)).bind fun b => (bytesOf b.data).toOption.join
        | none => none
    let host := rec_.bind fun r =>
      if r.size > 0 && 0 ≤ off && off.toNat + 8 ≤ r.size then
        some ((List.range 8).foldl (fun acc i => acc + r[off.toNat + i]!.toNat <<< (8 * i)) 0)
      else none
    let tst := s.allocs[ta]!.store
    s := { s with slots := s.slots.push (ha, pos - a.sbase, ta, toff - start, host),
                  wflags := s.wflags.set! tst true }
  -- a slot written twice holds the last pointer
  s := { s with slots := s.slots.map fun (ha, pos, ta, toff, host) =>
    let st := s.allocs[ha]!.store
    match written.find? fun (h, p, _, _) => h == st && p == pos + s.allocs[ha]!.sbase with
    | some (_, _, ta', toff') => (ha, pos, ta', toff', host)
    | none => (ha, pos, ta, toff, host) }
  -- the textures (`texture.setup`): one made from a buffer lies in the first view of it it fits
  -- in (`_place`), or in a backing resource allocation created for a buffer-backed texture;
  -- one that cannot be placed taints that buffer if it may write it
  for ka in ki.args do
    if ka.kind != .texture then continue
    let idx := ka.location.getD 0
    let tname := s!"texture({idx}) '{ka.name}'"
    let e? := texs.find? fun t => (Rec.get? t "index").bind intOf? == some (Int.ofNat idx)
    s := { s with texs := s.texs.push (ka.index, tname, e?, none) }
    let some e := e? | continue
    let some (.str bid) := Rec.get? e "buffer" | continue
    if bid.isEmpty then continue
    let nat (k : String) (dflt : Nat) : Nat :=
      match Rec.get? e k with | some j => (j.getNat?.toOption).getD 0 | none => dflt
    let bpp := ((Check.Texture.format? (nat "pixel_format" 0)).map (·.bpp)).getD 0
    let (w, h, bpr) := (nat "width" 0, nat "height" 0, nat "bytes_per_row" 0)
    let toff := (Rec.get? e "buffer_offset").bind intOf?
    let hasSwizzle := (Rec.get? e "swizzle").isSome
    let nonZeroBase := nat "base_level" 0 != 0 || nat "base_slice" 0 != 0
    let back : Option (Nat × Nat × Nat) :=
      if nat "type" 0 == 2 && nat "mipmap_levels" 1 == 1 && bpp > 0 && bpr > 0 && h > 0 && toff.isSome
         && !hasSwizzle && !nonZeroBase then
        let fromView := s.views.findSome? fun v =>
          if v.b.bufferId != bid then none else
          let a := s.allocs[v.alloc]!
          -- the texel (0, 0) in the allocation: the kernel's pointer is at the binding's offset
          -- in a whole MTLBuffer, at the allocation's start in a view
          let o : Int := toff.getD 0 - (if wholeAllocs.any (·.2.2 == v.alloc) then 0 else (v.b.offset : Int))
          if 0 ≤ o && o + ((h - 1) * bpr + w * bpp) ≤ a.size then some (v.alloc, o.toNat + a.sbase, bpr)
          else none
        fromView.orElse fun _ =>
          targets.findSome? fun (tbid, k, start) =>
            if tbid != bid || start != 0 then none else
            let a := s.allocs[k]!
            if !a.resource || a.space != 1 || s.stores[a.store]!.sp.isSome then none else
            let o : Int := toff.getD 0
            if 0 ≤ o && o + ((h - 1) * bpr + w * bpp) ≤ a.size then some (k, o.toNat + a.sbase, bpr)
            else none
      else none
    let writable := ka.access == some "write" || ka.access == some "read_write"
    if let some (bk, _, _) := back then
      s := { s with texs := s.texs.modify (s.texs.size - 1) fun (i, n, e, _) => (i, n, e, back) }
      if writable then
        let st := s.allocs[bk]!.store
        s := { s with wflags := s.wflags.set! st true }
      continue
    if !writable then continue
    for a in s.allocs do
      if a.kind == "buffer" && a.storeId == some bid then
        if s.stores[a.store]!.sp.isSome then throw s!"{tname} writes the sparse buffer {bid}"
        s := { s with wflags := s.wflags.set! a.store true }
        s := s.modifyStore a.store fun x => { x with state := (List.range a.size).foldl (fun st i =>
          let j := a.sbase + i
          let c := st[j]!
          if c == 0 || c == 1 || c == 4 then st.set! j 2 else st) x.state }
    let note := s!"{tname} writes buffer {bid}, which the interpreter cannot place: that buffer is tainted"
    s := { s with notes := s.notes.push note }
  return s


/-! ## The case -/

/-- The end of the run of bytes `x` in `b` from `i`. -/
def runEnd (b : ByteArray) (x : UInt8) (i : Nat) : Nat :=
  if h : i < b.size then (if b[i] == x then runEnd b x (i + 1) else i) else i
termination_by b.size - i

/-- The maximal runs `(x, lo, hi)` of equal bytes `x` in `b`, in order (a store's byte states may
be hundreds of MiB: a loop per run, not per byte). -/
def valueRuns (b : ByteArray) : Array (UInt8 × Nat × Nat) := Id.run do
  let mut out : Array (UInt8 × Nat × Nat) := #[]
  let mut lo := 0
  for _ in [0:b.size] do
    if lo ≥ b.size then break
    let x := b[lo]!
    let hi := runEnd b x (lo + 1)
    out := out.push (x, lo, hi)
    lo := hi
  return out

/-- The runs `[lo, hi)` of byte value `x` among `valueRuns`. -/
def runs (vr : Array (UInt8 × Nat × Nat)) (x : UInt8) : Array (Nat × Nat) :=
  vr.filterMap fun (v, lo, hi) => if v == x then some (lo, hi) else none

def pairs (rs : Array (Nat × Nat)) : Json := .arr (rs.map fun (a, b) => .arr #[a, b])

/-- The bindings of the case (`leandiff._case`): each buffer binding with its allocation, the
`setBytes` and absent buffers, the nil ones; by index. -/
def bindingsJson (d : Rec.Dispatch) (s : Setup) : Json := Id.run do
  let mut binds : Array (Int × Json) := #[]
  for v in s.views.qsort (·.idx < ·.idx) do
    let a := s.allocs[v.alloc]!
    let whole := a.kind == "buffer" && v.b.bufferId != "" && v.b.logicalLength.isNone
    binds := binds.push (v.idx, Json.mkObj <| [("index", toJson v.idx), ("kind", "buffer"), ("alloc", toJson v.alloc),
      ("whole", toJson whole), ("offset", toJson v.start), ("length", toJson v.b.length),
      ("writable", toJson s.wflags[v.wflag]!)] ++
      (match v.b.extent with
        | some (lo, hi) => [("extent", Json.arr #[toJson lo, toJson hi]),
                            ("extent_src", match v.b.extentSrc with | some x => toJson x | none => .null)]
        | none => []))
  for (a, k) in s.allocs.zipIdx do
    if a.kind == "bytes" || a.kind == "absent" then
      binds := binds.push (a.index, Json.mkObj [("index", toJson a.index), ("kind", toJson a.kind), ("alloc", toJson k)])
  for i in d.nilBuffers do
    if !s.views.any (Int.ofNat ·.idx == i) then
      binds := binds.push (i, Json.mkObj [("index", toJson i), ("kind", "nil")])
  return .arr (binds.zipIdx.qsort (fun ((i, _), m) ((j, _), n) => i < j || (i == j && m < n)) |>.map (·.1.2))

/-- The fields of a case that are the launch's and the run's (`run`: launch.json), the options
with `ftz` decided (the module's compile options when the run does not set it). -/
def header (mod : IR.Module) (kname : String) (d : Rec.Dispatch) (o : Json) (run : Json) :
    List (String × Json) :=
  let get (k : String) : Json := (Rec.get? run k).getD .null
  let opts := match get "options" with | .obj kv => Json.obj kv | _ => Json.mkObj []
  let ftz := match opts.getObjValD "ftz" with
    | .bool b => b
    | _ => mod.compileOptions.contains "air.compile.denorms_disable"
  let nats (xs : Array Nat) : Json := toJson xs
  [("format", toJson (1 : Nat)), ("air", get "air"), ("kernel", toJson kname),
   ("dispatch", toJson d.dispatchKind), ("grid", nats d.grid), ("threadgroup_size", nats d.tpt),
   ("threadgroups_per_grid", nats d.threadgroupsPerGrid), ("threadgroups", get "threadgroups"),
   ("seed", get "seed"), ("max_steps_per_thread", get "max_steps_per_thread"),
   ("options", opts.setObjVal! "ftz" (toJson ftz)),
   ("function_constants", (Rec.get? o "function_constants").getD (Json.mkObj [])),
   ("threadgroup_memory", (Rec.get? o "threadgroup_memory").getD (Json.mkObj []))]

/-- The case of launch `d` (`leandiff._case` with `aliasing`) and its files, from the setup `s`;
`run`: the threadgroups, seed, step budget and options of the run (launch.json). -/
def caseOf (mod : IR.Module) (kname : String) (d : Rec.Dispatch) (o : Json) (s : Setup) (run : Json) :
    Except String (Json × Array (String × ByteArray)) := do
  let mut allocs : Array Json := #[]
  let mut files : Array (String × ByteArray) := #[]
  for (a, k) in s.allocs.zipIdx do
    let st := s.stores[a.store]!
    if a.sbase + a.size > st.data.size then
      throw s!"{a.name}: a view of part of its bytes (logical length or offset)"
    let data := st.data.extract a.sbase (a.sbase + a.size)
    let state := valueRuns (st.state.extract a.sbase (a.sbase + a.size))
    if state.any fun (c, _) => c != 1 && c != 2 && c != 4 then
      throw s!"{a.name}: byte states after setup"
    let shared := a.storeId.any fun sid => (s.allocs.filter (·.storeId == some sid)).size > 1
    allocs := allocs.push (Json.mkObj <| [("id", toJson k), ("name", toJson a.name), ("kind", toJson a.kind),
      ("space", toJson a.space), ("size", toJson a.size), ("file", toJson s!"a{k}.bin"),
      ("generated", pairs (runs state 2)), ("stale", pairs (runs state 4))] ++
      (if a.abase != 0 then [("abase", toJson a.abase)] else []) ++
      (if a.sbase != 0 then [("sbase", toJson a.sbase)] else []) ++
      (match a.storeId with
        | some sid => if shared || a.kind == "buffer" then [("store", toJson sid)] else []
        | none => []) ++
      (if a.resource then [("resource", toJson true)] else []))
    files := files.push (s!"a{k}.bin", data)
  let fixups := (Rec.get? o "pointer_fixups").filter fun j => match j with | .arr a => !a.isEmpty | _ => false
  let texs := (Rec.get? o "textures").filter fun j => match j with | .arr a => !a.isEmpty | _ => false
  let c := Json.mkObj <|
    [("gpu_addresses", Json.arr (s.ga.map fun (lo, hi, k, st) => toJson #[lo, hi, (k : Int), (st : Int)])),
     ("non_resident", Json.arr (s.nonres.map fun (lo, hi, _) => toJson #[lo, hi]))] ++
    (match fixups with
      | some fx => [("slots", Json.arr (s.slots.map fun (h, p, t, toff, host) =>
                      Json.arr (#[toJson h, toJson p, toJson t, toJson toff] ++ (host.map toJson).toArray))),
                    ("pointer_fixups", fx)]
      | none => []) ++
    (match texs with | some t => [("textures", t)] | none => []) ++
    header mod kname d o run ++ [("allocs", Json.arr allocs), ("bindings", bindingsJson d s)]
  return (c, files)

/-- Pure path-confinement predicate for relative paths in launch.json: rejects empty strings,
absolute paths (including leading `/` or `\`), `..` parent-traversal components across `/` or `\`,
and NUL / ASCII control characters (`< 0x20` or `0x7F`). -/
def safeRelPathPure (s : String) : Bool :=
  let p : System.FilePath := s
  !s.isEmpty &&
  !p.isAbsolute &&
  !s.startsWith "/" &&
  !s.startsWith "\\" &&
  !(s.splitOn "/").any (· == "..") &&
  !(s.splitOn "\\").any (· == "..") &&
  s.toList.all fun c => 32 ≤ c.toNat && c.toNat != 127

def safeRelPath (label s : String) : IO System.FilePath := do
  if !safeRelPathPure s then
    throw (IO.userError s!"launch.json: unsafe {label} path {s}")
  return (s : System.FilePath)

/-- The run's launch: launch.json in `dir`, its dispatch line and the dispatch read from it. -/
def readLaunch (dir : System.FilePath) : IO (Json × Json × Rec.Dispatch) := do
  let run ← IO.ofExcept ((Json.parse (← IO.FS.readFile (dir / "launch.json"))).mapError (s!"launch.json: " ++ ·))
  let some (.str dfile) := Rec.get? run "dispatch" | throw (IO.userError "launch.json: no dispatch")
  let dpath ← safeRelPath "dispatch" dfile
  let o ← IO.ofExcept ((Rec.parseLine (← IO.FS.readBinFile (dir / dpath))).mapError (s!"{dfile}: " ++ ·))
  let mut d ← Rec.parseDispatch dfile none o
  -- the snapshots the line leaves out, in files: [buffers or resources, position, field, file]
  for e in ((Rec.get? run "snapshots").bind (·.getArr?.toOption)).getD #[] do
    let .arr #[.str kind, .num i, .str k, .str f] := e
      | throw (IO.userError s!"launch.json: bad snapshot entry {e.compress}")
    unless (kind == "buffers" || kind == "resources") && (k == "data" || k == "data_before") &&
        i.exponent == 0 && i.mantissa ≥ 0 do
      throw (IO.userError s!"launch.json: bad snapshot entry {e.compress}")
    let fpath ← safeRelPath "snapshot" f
    let src := some (Rec.Src.bytes (← IO.FS.readBinFile (dir / fpath)))
    let set (bs : Array Rec.Binding) : Array Rec.Binding :=
      bs.modify i.mantissa.toNat fun b => if k == "data" then { b with data := src } else { b with before := src }
    d := if kind == "buffers" then { d with buffers := set d.buffers } else { d with resources := set d.resources }
  return (run, o, d)

def runSeed (run : Json) : Int := ((Rec.get? run "seed").bind intOf?).getD 0
def runMaxBuf (run : Json) : Nat := ((Rec.get? run "max_buffer_bytes").bind (·.getNat?.toOption)).getD (1 <<< 30)
/-- The interpreter's span from which an `MTLBuffer` is sparse (`runopts.SPARSE_FROM`) and its
page (`runopts.PAGE`), as the run says. -/
def runSparseFrom (run : Json) : Nat := ((Rec.get? run "sparse_from").bind (·.getNat?.toOption)).getD sparseFrom
def runPage (run : Json) : Nat := ((Rec.get? run "page").bind (·.getNat?.toOption)).getD 65536

/-- The case of the launch in directory `dir` (launch.json: `air`, `dispatch` (a file holding
the dispatch line), `threadgroups`, `seed`, `max_steps_per_thread`, `options`, `max_buffer_bytes`)
of the parsed module `mod`, or why the setup or the case cannot take it. A file that cannot be
read is an IO error. -/
def build (dir : System.FilePath) (mod : IR.Module) : IO (Except String (Json × Array (String × ByteArray))) := do
  let (run, o, d) ← readLaunch dir
  return do
    let s ← setup mod d.kernel d o (runSeed run) (runMaxBuf run) (sparseMin := runSparseFrom run)
    caseOf mod d.kernel d o s run

end AIRLean.Rec.Case
