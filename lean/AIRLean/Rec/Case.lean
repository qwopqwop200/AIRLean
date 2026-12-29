import Lean.Data.Json
import AIRLean.Rec.Recording
import AIRLean.Sem.Sparse
import AIRLean.Check.ReplayDefs

/-!
# The taint monitor's case, built from the launch

`monitorcheck` runs the taint monitor on a case (`docs/developer.md`): the kernel, the grid, the
threadgroups and the memory every binding points into right after the interpreter's setup. This
module builds that case from the launch itself: the dispatch line of the recording format
(read by `Rec.parseDispatch`), the parsed AIR and the run's parameters (seed,
threadgroups, options). It sets up memory (arguments, pointer targets, extents, textures)
and produces the aliasing case layout:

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

`build` gives the case's JSON and its files (`a<K>.bin`); a
launch the setup or the case cannot take returns an error explaining why. Covered by
`CmdTest.NativeSuite` and contract tests on launches with views, stored pointers, resources,
extents and textures.
-/

namespace AIRLean.Rec.Case
open Lean AIRLean.IR AIRLean.Sem AIRLean.Sem.PyRandom AIRLean.JsonUtil

/-- `random.Random(n)` for an integer `n`. -/
def ofInt (n : Int) : MT := Id.run do
  let mut x := n.natAbs; let mut key : Array UInt32 := #[]
  while x > 0 do key := key.push (x % 2 ^ 32).toUInt32; x := x / 2 ^ 32
  return initByArray (if key.isEmpty then #[0] else key)

/-- Buffers of this span or more are sparse in the interpreter (`runopts.SPARSE_FROM`). -/
def sparseFrom : Nat := 256 <<< 20
/-- Pointer-target buffers larger than this are not modelled (`machine.RESOURCE_MAX`). -/
def resourceMax : Nat := 256 <<< 20

/-- (has a leaf, every leaf a non-pointer narrower than 8 bytes, some leaf wider than a byte). -/
def leafStats (L : Layout) (fuel : Nat) (t : Ty) : Option (Bool × Bool × Bool) := do
  match fuel with
  | 0 => none
  | fuel + 1 =>
    match L.resolve t with
    | .int b => let n := if b == 1 then 1 else (b + 7) / 8; some (true, n < 8, n > 1)
    | .float k => let n := k.bits / 8; some (true, n < 8, n > 1)
    | .ptr .. => some (true, false, true)
    | .vec n e =>
      if L.resolve e == .int 1 then none
      if n == 0 then some (false, true, false) else leafStats L fuel e
    | .arr n e => if n == 0 then some (false, true, false) else leafStats L fuel e
    | .struct fs _ =>
      fs.foldlM (fun (a, b, c) f => do let (a', b', c') ← leafStats L fuel f; pure (a || a', b && b', c || c')) (false, true, false)
    | _ => none

def narrowStruct : String := "<struct of numbers narrower than a pointer>"

def holderType (L : Layout) (typeName : String) (pty : Ty) : String :=
  match pty with
  | .ptr t _ =>
    match L.resolve t with
    | .struct .. | .arr .. =>
      if (L.info t).toOption.isSome && leafStats L 64 t == some (true, true, true) then narrowStruct else typeName
    | _ => typeName
  | _ => typeName

/-- `X\d*` for one of `xs`, after an optional `atomic_`. -/
def namedDigits (xs : List String) (tn : String) : Bool :=
  let s := if tn.startsWith "atomic_" then (tn.drop 7).toString else tn
  xs.any fun x => s.startsWith x && ((s.drop x.length).toString.all Char.isDigit)

/-- How a recorded pointer in a holder of element type `tn` is applied (`none`, `taint`, `raw`, `exact`). -/
def pointerHolder (tn : String) : Option String :=
  let tn := tn.trimAscii.toString
  if tn == narrowStruct then none
  else if ["char", "uchar", "int8_t", "uint8_t", "void", ""].contains tn then some "taint"
  else if namedDigits ["long", "ulong", "int64_t", "uint64_t", "size_t", "ptrdiff_t", "intptr_t", "uintptr_t"] tn then some "raw"
  else if namedDigits ["float", "half", "bfloat", "bool", "char", "uchar", "short", "ushort", "int",
      "uint", "int8_t", "int16_t", "int32_t", "uint8_t", "uint16_t", "uint32_t"] tn then none
  else
    let s := if tn.startsWith "atomic_" then (tn.drop 7).toString else tn
    if s.startsWith "packed_" && s.length > 7 && (s.drop 7).toString.all (fun c => c.isAlphanum || c == '_') then none
    else some "exact"

structure SparseStore where
  key : String
  size : Nat
  typeName : String := ""
  typeSize : Nat := 4
  gen : Array (Nat × Nat) := #[]
  windows : Array (Nat × ByteArray × UInt8) := #[]
  ext : Option (Nat × Nat) := none
  deriving Inhabited

structure Store where
  data : ByteArray
  state : ByteArray
  sp : Option SparseStore := none
  deriving Inhabited

def Store.size (x : Store) : Nat := match x.sp with | some p => p.size | none => x.data.size

structure Alloc where
  name : String
  kind : String
  space : Nat
  size : Nat
  store : Nat
  sbase : Nat := 0
  abase : Nat := 0
  storeId : Option String := none
  index : Int := -1
  resource : Bool := false
  extIn : Option (Nat × Nat) := none
  extAny : Bool := false
  extSrc : Option String := none
  deriving Inhabited

structure View where
  idx : Nat
  alloc : Nat
  b : Rec.Binding
  wflag : Nat
  start : Nat

structure BindlessTex where
  holderAlloc : Nat
  byteOffset : Nat
  rid : Nat
  name : String
  tex : Json
  back : Option (Nat × Nat × Nat) := none
  deriving Inhabited

structure Setup where
  stores : Array Store := #[]
  allocs : Array Alloc := #[]
  views : Array View := #[]
  wflags : Array Bool := #[]
  rng : MT
  slots : Array (Nat × Nat × Nat × Int × Option Nat) := #[]
  ga : Array (Int × Int × Nat × Nat) := #[]
  nonres : Array (Int × Int × String) := #[]
  fillPat : String := ""
  generated : Bool := false
  dense : Nat := 0
  notes : Array String := #[]
  texs : Array (Nat × String × Option Json × Option (Nat × Nat × Nat)) := #[]
  bindlessTexs : Array BindlessTex := #[]

def bytesOf : Option Rec.Src → Except String (Option ByteArray)
  | none => pure none
  | some (.bytes b) => pure (some b)
  | some _ => throw "a snapshot outside the dispatch line"

def setRange (s : ByteArray) (lo hi : Nat) (x : UInt8) : ByteArray :=
  if lo < hi then (Sparse.bytesOf (hi - lo) x).copySlice 0 s lo (hi - lo) else s

private def taintRange (st : ByteArray) (lo n : Nat) (p : UInt8 → Bool) : ByteArray :=
  (List.range n).foldl (fun s i => let j := lo + i; if p s[j]! then s.set! j 2 else s) st

def Setup.fill (s : Setup) (tn : String) (es n : Nat) : Setup × ByteArray :=
  let (b, g) := Sparse.genFillG { size := n, seed := "", typeName := tn, typeSize := es, fill := s.fillPat } n s.rng
  ({ s with rng := g, generated := s.generated || n > 0 }, b)

def Setup.mkAlloc (s : Setup) (a : Alloc) : Setup × Nat := ({ s with allocs := s.allocs.push a }, s.allocs.size)

def Setup.newStore (s : Setup) (data state : ByteArray) : Setup × Nat :=
  ({ s with stores := s.stores.push ⟨data, state, none⟩, wflags := s.wflags.push false }, s.stores.size)

def Setup.newSparse (s : Setup) (key : String) (size : Nat) : Setup × Nat :=
  ({ s with stores := s.stores.push ⟨.empty, .empty, some { key, size }⟩, wflags := s.wflags.push false }, s.stores.size)

def Setup.modifyStore (s : Setup) (k : Nat) (f : Store → Store) : Setup := { s with stores := s.stores.modify k f }
def Setup.modifySparse (s : Setup) (k : Nat) (f : SparseStore → SparseStore) : Setup :=
  s.modifyStore k fun x => { x with sp := x.sp.map f }

private def allocStore (s : Setup) (sparse : Bool) (sparseMin : Nat) (idx : Int) (key : String) (size : Nat) :
    Except String (Setup × Nat) :=
  if size ≥ sparseMin then
    if sparse then pure (s.newSparse key size) else throw s!"buffer({idx}): sparse (not in a case)"
  else pure (s.newStore (Sparse.bytesOf size 0) (Sparse.bytesOf size 0))

/-- `_storage_extent` of the bindings `bs` of one `MTLBuffer`. -/
def storageExtent (bs : Array Rec.Binding) : Option (Nat × Nat) × Bool × Option String :=
  bs.foldl (fun (ein, any, src) b => match b.extent with
    | some (lo, hi) =>
      if lo < 0 || hi < lo then (ein, any, src) else
      let bsrc := b.extentSrc
      if ["torch-input", "kernel-arg", "annotation"].contains (bsrc.getD "") then
        (some (ein.elim (lo.toNat, hi.toNat) fun (a, c) => (min a lo.toNat, max c hi.toNat)),
         true, if src == some "annotation" then src else bsrc)
      else (ein, true, if src.isNone then bsrc else src)
    | none => (ein, any, src)) (none, false, none)

/-- The integer of a JSON number without a fraction. -/
def intOf? : Json → Option Int
  | .num n => if n.exponent == 0 then some n.mantissa else none
  | _ => none

/-- Notes setup makes before the buffers (missing function constants or threadgroup lengths). -/
def earlyNotes (mod : IR.Module) (L : Layout) (ki : KernelInfo) (fcs tm : Json) : Array String := Id.run do
  let mut notes := #[]
  for g in mod.globals.toArray.qsort (fun a b => a.line < b.line || (a.line == b.line && a.name < b.name)) do
    if g.name.startsWith "llvm." || g.as == 3 then continue
    if let .func .. := L.resolve g.ty then continue
    if (L.info g.ty).toOption.isNone then continue
    let fc := mod.functionConstants.find? (·.global == some g.name)
    if fc.isNone && !g.externallyInitialized then continue
    let idx := fc.bind (·.index)
    if (idx.bind fun i => jGet? fcs (toString i)).isSome then continue
    notes := notes.push s!"function constant {(fc.bind (·.name)).getD "None"} (index {(idx.map toString).getD "None"}) not provided: using 0 (tainted)"
  for ka in ki.args do
    if ka.kind != .threadgroup || ka.unused then continue
    let idx := ka.location.getD 0
    if (jGet? tm (toString idx)).isNone then notes := notes.push s!"threadgroup({idx}) length not set: size 0"
  return notes

private def isToleratedOtherArg (ka : KernelArg) : Bool :=
  ka.unused || ka.raw.any fun r =>
    r == "air.imageblock" || r == "air.imageblock_data" ||
    r == "air.sample_mask" || r == "air.visible_function_table"

private def readLe64? (bs : ByteArray) (off : Int) : Option Nat :=
  if off < 0 || off.toNat + 8 > bs.size then none
  else some ((List.range 8).foldl (fun acc i => acc + bs[off.toNat + i]!.toNat <<< (8 * i)) 0)

/-- Reorder `s.allocs` to match the exact order `EvalDriver.setupArgs` + `setupResources` creates
allocations (by first `ki.args` buffer occurrence, then `resource` allocs), remapping all IDs. -/
def reorderAllocs (ki : KernelInfo) (s : Setup) : Setup := Id.run do
  let n := s.allocs.size
  if n ≤ 1 then return s
  let sortedViews := s.views.qsort (·.idx < ·.idx)
  let firstBindAlloc (idx : Nat) : Option Nat :=
    match sortedViews.find? (·.idx == idx) with
    | some v => some v.alloc
    | none =>
      ((s.allocs.zipIdx.find? fun (a, _) =>
        (a.kind == "bytes" || a.kind == "absent") && a.index == Int.ofNat idx).map (·.2))
  let mut perm : Array Nat := #[]
  for ka in ki.args do
    if ka.kind != .buffer then continue
    let idx := ka.location.getD 0
    if let some k := firstBindAlloc idx then
      if k < n && !perm.contains k then perm := perm.push k
  for k in [0:n] do
    if s.allocs[k]!.resource && !perm.contains k then perm := perm.push k
  for k in [0:n] do
    if !perm.contains k then perm := perm.push k
  if perm == Array.range n then return s
  let mut inv : Array Nat := Array.replicate n 0
  for (oldK, newK) in perm.zipIdx do inv := inv.set! oldK newK
  let remap (k : Nat) : Nat := inv.getD k k
  return { s with
    allocs := perm.map fun oldK => s.allocs[oldK]!
    views := s.views.map fun v => { v with alloc := remap v.alloc }
    slots := s.slots.map fun (h, p, t, toff, host) => (remap h, p, remap t, toff, host)
    ga := s.ga.map fun (lo, hi, k, st) => (lo, hi, remap k, st)
    texs := s.texs.map fun (arg, nm, e?, bk) =>
      (arg, nm, e?, bk.map fun (k, o, bpr) => (remap k, o, bpr))
    bindlessTexs := s.bindlessTexs.map fun bt =>
      { bt with holderAlloc := remap bt.holderAlloc,
                back := bt.back.map fun (k, o, bpr) => (remap k, o, bpr) } }

/-- The memory of launch `d` of kernel `kname` of `mod` right after setup with `seed`. -/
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
  let mut s : Setup := { rng := ofInt (seed * 1000003 + 17), fillPat := fill, notes := early,
                         generated := early.any (·.startsWith "function constant ") }
  let mut bufParams : Array (KernelArg × Param × Ty) := #[]
  for ka in ki.args do
    let some p := params[ka.index]? | throw s!"argument {ka.index} is not a parameter"
    match ka.kind with
    | .buffer => bufParams := bufParams.push (ka, p, L.resolve p.ty)
    | .threadgroup | .builtin | .texture | .sampler | .raytracing => pure ()
    | .other => if !isToleratedOtherArg ka then throw s!"kernel argument kind ({ka.name}) unsupported"
  let dlen (b : Rec.Binding) : Except String Nat := do pure (((← bytesOf b.data).map (·.size)).getD 0)
  let put (need : Array (String × Nat)) (k : String) (v : Nat) :=
    match need.findIdx? (·.1 == k) with | some i => need.set! i (k, v) | none => need.push (k, v)
  let mut stores : Array (String × Array Rec.Binding) := #[]
  let mut need : Array (String × Nat) := #[]
  for (ka, _, _) in bufParams do
    let some b := d.buffer? (Int.ofNat (ka.location.getD 0)) | continue
    if b.bufferId == "" then need := put need s!"buffer({b.index})" (max b.length (← dlen b))
    else stores := match stores.findIdx? (·.1 == b.bufferId) with
      | some i => stores.modify i fun (k, bs) => (k, bs.push b)
      | none => stores.push (b.bufferId, #[b])
  let mut spans : Array (String × Nat × Nat × Bool) := #[]
  for (bid, bs) in stores do
    let some b0 := bs[0]? | continue
    let whole := bs.all (·.logicalLength.isNone)
    let lo := if whole then 0 else bs.foldl (fun l b => min l b.offset) b0.offset
    let mut hi := 0
    for b in bs do
      let end_ := b.offset + max b.length (← dlen b)
      hi := max hi (if whole then max (b.allocLength.getD 0) end_ else end_)
    need := put need s!"buffer({b0.index})" (hi - lo)
    let (s', st) ← allocStore s sparse sparseMin b0.index bid (hi - lo)
    s := s'; spans := spans.push (bid, lo, st, whole)
  let dense := (need.filter (·.2 < sparseMin)).foldl (· + ·.2) 0
  if dense > maxBufferBytes then throw "buffer too large"
  s := { s with dense }
  let mut holders : Array (Int × String) := #[]
  let mut bytesAllocs : Array (Int × Nat) := #[]
  let mut absentSlots : Array Nat := #[]
  let mut prefilled : Array String := #[]
  let mut exact : Array (Nat × Nat × Nat × ByteArray) := #[]
  let mut wholeAllocs : Array (String × Nat × Nat) := #[]
  let hasActiveAt (idx : Nat) : Bool :=
    bufParams.any fun (ka', _, _) =>
      ka'.location.getD 0 == idx &&
      Check.Replay.fcGuard mod fcs ka' != some (some true) &&
      ((d.buffer? (Int.ofNat idx)).isSome || (d.bytesArgs.find? (·.1 == Int.ofNat idx)).isSome)
  for (ka, p, pty) in bufParams do
    let idx := ka.location.getD 0
    holders := holders.push (Int.ofNat idx, holderType L ka.typeName pty)
    let space : Nat := match pty with | .ptr _ as => as | _ => (ka.addressSpace.filter (· != 0)).getD 1
    let off := Check.Replay.fcGuard mod fcs ka == some (some true)
    let b? := if off then none else d.buffer? (Int.ofNat idx)
    let some b := b? | do
      if let some bs := if off then none else (d.bytesArgs.find? (·.1 == Int.ofNat idx)).map (·.2) then
        if bytesAllocs.any (·.1 == Int.ofNat idx) || s.views.any (·.idx == idx) then continue
        let (s', st) := s.newStore bs (Sparse.bytesOf bs.size 1)
        let (s', k) := s'.mkAlloc {
          name := s!"setBytes({idx}) '{ka.name}'", kind := "bytes", space := 2,
          size := bs.size, store := st, index := Int.ofNat idx
        }
        s := s'; bytesAllocs := bytesAllocs.push (Int.ofNat idx, k); continue
      if ka.unused then continue
      if ka.raw.contains "air.function_constant" then
        if (off && hasActiveAt idx) || absentSlots.contains idx || s.views.any (·.idx == idx) ||
            bytesAllocs.any (·.1 == Int.ofNat idx) then continue
        let size := [Check.Replay.derefSize p.attrs, ka.bufferSize].findSome? (·.filter (· != 0)) |>.getD 4096
        let (s', data) := s.fill ka.typeName (ka.typeSize.getD 4) size
        let (s', st) := s'.newStore data (Sparse.bytesOf size 2)
        let (s', _) := s'.mkAlloc {
          name := s!"absent buffer({idx}) '{ka.name}'", kind := "absent",
          space, size, store := st, index := Int.ofNat idx
        }
        absentSlots := absentSlots.push idx
        s := { s' with notes := s'.notes.push s!"buffer({idx}) '{ka.name}' (function-constant argument) not bound: contents unknown" }
        continue
      let note := if d.nilBuffers.contains (Int.ofNat idx) then s!"buffer({idx}) '{ka.name}' is bound to nil"
        else s!"buffer({idx}) '{ka.name}' is not bound"
      s := { s with notes := s.notes.push note }; continue
    if s.views.any (·.idx == idx) then continue
    let data? ← bytesOf b.data
    let phys := max b.length ((data?.map (·.size)).getD 0)
    let bound ← match b.logicalLength with
      | none => pure b.length
      | some l => if l < 0 then throw s!"buffer({idx}): a negative logical length" else pure l.toNat
    let (lo, st, isWhole) ← match spans.find? (·.1 == b.bufferId) with
      | some (_, lo, st, w) => pure (lo, st, w)
      | none =>
        let (s', st) ← allocStore s sparse sparseMin (Int.ofNat idx) s!"#{idx}" phys
        s := s'; pure (0, st, false)
    let sbase := b.offset - lo
    let mut gen := !(b.valid && data?.isSome)
    if s.stores[st]!.sp.isSome then
      gen := true
      s := s.modifySparse st fun sp =>
        let sp := if sp.gen.isEmpty then { sp with typeName := ka.typeName, typeSize := ka.typeSize.getD 4 } else sp
        let sp := { sp with gen := sp.gen.push (if isWhole then (0, sp.size) else (sbase, sbase + phys)) }
        match data? with
        | some dd => { sp with windows := sp.windows.push (sbase, dd.extract 0 phys, if b.valid then 1 else 2) }
        | none => sp
      if let some dd := data? then
        if b.valid then let n := min dd.size phys; exact := exact.push (st, sbase, sbase + n, dd.extract 0 n)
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
        if b.valid then let nd := min dd.size phys; exact := exact.push (st, sbase, sbase + nd, dd.extract 0 nd)
      | none =>
        let (s', sub) := s.fill ka.typeName (ka.typeSize.getD 4) phys
        s := s'.modifyStore st fun x => { x with data := sub.copySlice 0 x.data sbase sub.size }
      s := s.modifyStore st fun x => { x with state := setRange x.state sbase (sbase + phys) (if gen then 2 else 1) }
    let name := s!"buffer({idx}) '{ka.name}'"
    if !(p.attrs.contains "readonly" || ka.access == some "read" || space == 2) then
      s := { s with wflags := s.wflags.set! st true }
    if isWhole then
      if let some (_, _, k) := wholeAllocs.find? fun (bid, sp, _) => bid == b.bufferId && sp == space then
        let v : View := { idx, alloc := k, b, wflag := st, start := b.offset }
        s := { s with allocs := s.allocs.modify k (fun a => { a with name := s!"{a.name} = {name}" }),
                      views := s.views.push v }
        continue
    let storeId := if b.bufferId != "" then b.bufferId else s!"#{s.allocs.size}"
    let (s', k) := s.mkAlloc {
      name, kind := "buffer", space, size := if isWhole then s.stores[st]!.size else bound,
      store := st, sbase := if isWhole then 0 else sbase, abase := if isWhole then 0 else b.offset,
      storeId, index := Int.ofNat idx }
    s := s'
    if isWhole then wholeAllocs := wholeAllocs.push (b.bufferId, space, k)
    s := { s with views := s.views.push { idx, alloc := k, b, wflag := st, start := if isWhole then b.offset else sbase } }
  for (st, lo, hi, snap) in exact do
    if s.stores[st]!.sp.isSome then s := s.modifySparse st fun sp => { sp with windows := sp.windows.push (lo, snap, 1) }
    else if lo < hi then
      s := s.modifyStore st fun x => { x with data := snap.copySlice 0 x.data lo (hi - lo), state := setRange x.state lo hi 1 }
  for (bid, _, k) in wholeAllocs do
    let some (_, bs) := stores.find? (·.1 == bid) | continue
    let (ein, any, src) := storageExtent bs
    s := { s with allocs := s.allocs.modify k fun a => { a with extAny := any, extSrc := src } }
    let some (lo, hi) := ein | continue
    let a := s.allocs[k]!
    if !(lo ≤ hi && hi ≤ a.size) || (lo == 0 && hi == a.size) then continue
    s := { s with allocs := s.allocs.modify k fun a => { a with extIn := some (lo, hi) } }
    if s.stores[a.store]!.sp.isSome then s := s.modifySparse a.store fun sp => { sp with ext := some (lo, hi) }
    else s := s.modifyStore a.store fun x => { x with state := setRange (setRange x.state 0 lo 4) hi a.size 4 }
  let mut targets : Array (String × Nat × Nat) := #[]
  for v in s.views do
    if v.b.bufferId != "" && !targets.any (·.1 == v.b.bufferId) then
      let a := s.allocs[v.alloc]!
      let whole := wholeAllocs.any fun (bid, sp, k) => bid == v.b.bufferId && sp == a.space && k == v.alloc
      targets := targets.push (v.b.bufferId, v.alloc, if whole then 0 else a.abase)
  for (bid, _, k) in wholeAllocs do
    if !targets.any (·.1 == bid) then targets := targets.push (bid, k, 0)
  let holderOf (i : Int) : String := ((holders.reverse.find? (·.1 == i)).map (·.2)).getD ""
  let rawFixups := (jArr o "pointer_fixups").toArray
  let texs := (jArr o "textures").toArray
  let texBids : Array String := texs.filterMap (jStrNE? · "buffer") ++
    d.texFixups.toArray.filterMap (fun tf => jStrNE? tf.tex "buffer")
  let texHolderBids : Array String := d.texFixups.toArray.filterMap fun tf =>
    if tf.inResource && tf.buffer != "" then some tf.buffer else none
  let howOf (f : Json) : Option String :=
    if Rec.get? f "in" == some (.str "resource") then some "taint"
    else pointerHolder (((Rec.get? f "index").bind intOf?).elim "" holderOf)
  let wanted := rawFixups.filterMap fun f => if (howOf f).isSome then Rec.get? f "target" else none
  for r in d.resources do
    let bid := r.bufferId
    let isTexBack := r.resident == some "texture" && texBids.contains bid
    let isTexHolder := texHolderBids.contains bid
    if bid == "" || targets.any (·.1 == bid) || !(wanted.contains (.str bid) || isTexBack || isTexHolder) then continue
    if r.resident == some "none" && r.gpuAddress.any (· != 0) then
      let size := max (r.allocLength.getD 0) (r.offset + r.length)
      let lo : Int := (r.gpuAddress.getD 0 : Int) - r.offset
      s := { s with nonres := s.nonres.push (lo, lo + size, bid) }; continue
    let rdata ← bytesOf r.data
    let size := max (r.allocLength.getD 0) (r.offset + max r.length ((rdata.map (·.size)).getD 0))
    if size > resourceMax then continue
    let mut data := Sparse.bytesOf size 0
    if size ≤ 1 <<< 20 then let (s', g) := s.fill "" 4 size; s := s'; data := g
    let mut state := Sparse.bytesOf size 2
    let blit (src? : Option ByteArray) (off lim : Nat) (d st : ByteArray) : ByteArray × ByteArray :=
      match src? with
      | some src =>
        let n := min src.size lim
        (src.copySlice 0 d off n, if r.valid then setRange st off (off + n) 1 else st)
      | none => (d, st)
    if r.offset > 0 then (data, state) := blit (← bytesOf r.before) 0 r.offset data state
    (data, state) := blit rdata r.offset (size - r.offset) data state
    let (s', st) := s.newStore data state
    let (s', k) := s'.mkAlloc { name := s!"resource {bid}", kind := "buffer", space := 1, size, store := st, storeId := bid, resource := true }
    s := s'; targets := targets.push (bid, k, 0)
  let mut seen : Array String := #[]
  for b in d.buffers ++ d.resources do
    let some ga := b.gpuAddress | continue
    if ga == 0 || b.bufferId == "" || seen.contains b.bufferId then continue
    let some (_, k, start) := targets.find? (·.1 == b.bufferId) | continue
    seen := seen.push b.bufferId
    let base : Int := (ga : Int) - b.offset
    s := { s with ga := s.ga.push (base, base + max (b.allocLength.getD 0) (b.offset + b.length), k, start) }
  let rawBytes? (b : Rec.Binding) := (bytesOf b.data).toOption.join
  let mut written : Array (Nat × Nat × Nat × Int) := #[]
  for f in rawFixups do
    let some how := howOf f | continue
    let some (.str tgt) := Rec.get? f "target" | continue
    let some off := (Rec.get? f "offset").bind intOf? | continue
    let some (_, ta, start) := targets.find? (·.1 == tgt) | continue
    let some toff := (Rec.get? f "target_offset").bind intOf? | continue
    if how == "raw" then continue
    let resolved : Option (Nat × Int × (Unit → Option ByteArray)) :=
      match jStr? f "in" with
      | some "resource" =>
        (jStr? f "buffer").bind fun hbid =>
          (targets.find? (·.1 == hbid)).map fun (_, ha, _) =>
            let a := s.allocs[ha]!
            (ha, off - ((a.abase : Int) - a.sbase), fun () => (d.resources.find? (·.bufferId == hbid)).bind rawBytes?)
      | some "bytes" =>
        ((Rec.get? f "index").bind intOf?).bind fun idx =>
          ((bytesAllocs.find? (·.1 == idx)).map (·.2)).map fun ha =>
            (ha, off, fun () => (d.bytesArgs.find? (·.1 == idx)).map (·.2))
      | _ =>
        ((Rec.get? f "index").bind intOf?).bind fun idx =>
          (s.views.find? (·.idx == idx)).map fun v =>
            (v.alloc, (v.start : Int) + off, fun () => (d.buffers.find? (·.index == idx)).bind rawBytes?)
    let some (ha, pos, getRec) := resolved | continue
    let a := s.allocs[ha]!
    if pos < 0 || pos.toNat < a.sbase || pos.toNat + 8 > s.stores[a.store]!.data.size then continue
    let pos := pos.toNat
    if how == "taint" then s := s.modifyStore a.store fun x => { x with state := taintRange x.state pos 8 (· == 1) }
    written := (written.filter fun (h, p, _, _) => !(h == a.store && p == pos)).push (a.store, pos, ta, toff - start)
    let host := (getRec ()).bind fun r =>
      if r.size > 0 && 0 ≤ off && off.toNat + 8 ≤ r.size then
        some ((List.range 8).foldl (fun acc i => acc + r[off.toNat + i]!.toNat <<< (8 * i)) 0)
      else none
    s := { s with slots := s.slots.push (ha, pos - a.sbase, ta, toff - start, host),
                  wflags := s.wflags.set! s.allocs[ta]!.store true }
  s := { s with slots := s.slots.map fun (ha, pos, ta, toff, host) =>
    let st := s.allocs[ha]!.store
    match written.find? fun (h, p, _, _) => h == st && p == pos + s.allocs[ha]!.sbase with
    | some (_, _, ta', toff') => (ha, pos, ta', toff', host)
    | none => (ha, pos, ta, toff, host) }
  let resolveTexBack (s : Setup) (e : Json) : Option (Nat × Nat × Nat) :=
    match jStrNE? e "buffer" with
    | none => none
    | some bid =>
      let nat (k : String) (dflt : Nat) : Nat := match Rec.get? e k with | some j => (j.getNat?.toOption).getD 0 | none => dflt
      let bpp := ((Check.Texture.format? (nat "pixel_format" 0)).map (·.bpp)).getD 0
      let (w, h, bpr) := (nat "width" 0, nat "height" 0, nat "bytes_per_row" 0)
      let toff := (Rec.get? e "buffer_offset").bind intOf?
      if nat "type" 0 == 2 && nat "mipmap_levels" 1 == 1 && bpp > 0 && bpr > 0 && h > 0 && toff.isSome &&
         (Rec.get? e "swizzle").isNone && nat "base_level" 0 == 0 && nat "base_slice" 0 == 0 then
        let span := (h - 1) * bpr + w * bpp
        let fits (k : Nat) (o : Int) : Option (Nat × Nat × Nat) :=
          let a := s.allocs[k]!
          if 0 ≤ o && o + span ≤ a.size then some (k, o.toNat + a.sbase, bpr) else none
        (s.views.findSome? fun v =>
          if v.b.bufferId != bid then none else
          fits v.alloc (toff.getD 0 - (if wholeAllocs.any (·.2.2 == v.alloc) then 0 else (v.b.offset : Int))))
        <|> targets.findSome? fun (tbid, k, start) =>
          let a := s.allocs[k]!
          if tbid != bid || start != 0 || !a.resource || a.space != 1 || s.stores[a.store]!.sp.isSome then none
          else fits k (toff.getD 0)
      else none
  for ka in ki.args do
    if ka.kind != .texture then continue
    let idx := ka.location.getD 0
    let tname := s!"texture({idx}) '{ka.name}'"
    let e? := texs.find? fun t => (Rec.get? t "index").bind intOf? == some (Int.ofNat idx)
    s := { s with texs := s.texs.push (ka.index, tname, e?, none) }
    let some e := e? | continue
    let some bid := jStrNE? e "buffer" | continue
    let back := resolveTexBack s e
    let writable := ka.access == some "write" || ka.access == some "read_write"
    if let some (bk, _, _) := back then
      s := { s with texs := s.texs.modify (s.texs.size - 1) fun (i, n, e, _) => (i, n, e, back) }
      if writable then s := { s with wflags := s.wflags.set! s.allocs[bk]!.store true }
      continue
    if !writable then continue
    for a in s.allocs do
      if a.kind == "buffer" && a.storeId == some bid then
        if s.stores[a.store]!.sp.isSome then throw s!"{tname} writes the sparse buffer {bid}"
        s := { s with wflags := s.wflags.set! a.store true }
        s := s.modifyStore a.store fun x => { x with state := taintRange x.state a.sbase a.size (fun c => c == 0 || c == 1 || c == 4) }
    s := { s with notes := s.notes.push s!"{tname} writes buffer {bid}, which the interpreter cannot place: that buffer is tainted" }
  let recBytesAt? (b : Rec.Binding) (off : Nat) : Option ByteArray :=
    let data? := (bytesOf b.data).toOption.join
    let before? := (bytesOf b.before).toOption.join
    if off ≥ b.offset then
      let rel := off - b.offset
      data?.bind fun dd => if rel + 8 ≤ dd.size then some (dd.extract rel (rel + 8)) else none
    else
      match before? with
      | some bf =>
        if off + 8 ≤ bf.size then some (bf.extract off (off + 8))
        else if bf.size == b.offset then
          data?.bind fun dd =>
            let need := off + 8 - bf.size
            if need ≤ dd.size then some (bf.extract off bf.size ++ dd.extract 0 need) else none
        else none
      | none => none
  for (tf, ti) in d.texFixups.zipIdx do
    if tf.rid == 0 || tf.offset < 0 then continue
    let resolved : Option (Nat × Int × (Unit → Option ByteArray)) :=
      if tf.inResource then
        (targets.find? (·.1 == tf.buffer)).map fun (_, ha, _) =>
          let a := s.allocs[ha]!
          (ha, tf.offset - ((a.abase : Int) - a.sbase), fun () =>
            ((d.resources.filter (·.bufferId == tf.buffer)).findSome? (recBytesAt? · tf.offset.toNat)) <|>
            ((d.buffers.filter (·.bufferId == tf.buffer)).findSome? (recBytesAt? · tf.offset.toNat)))
      else if tf.inBytes then
        ((bytesAllocs.find? (·.1 == tf.index)).map (·.2)).map fun ha =>
          (ha, tf.offset, fun () =>
            (d.bytesArgs.find? (·.1 == tf.index)).bind fun (_, bs) =>
              if tf.offset.toNat + 8 ≤ bs.size then some (bs.extract tf.offset.toNat (tf.offset.toNat + 8)) else none)
      else
        (s.views.find? (·.idx == tf.index)).map fun v =>
          (v.alloc, (v.start : Int) + tf.offset, fun () =>
            (d.buffers.find? (·.index == tf.index)).bind fun b =>
              (rawBytes? b).bind fun bs =>
                if tf.offset.toNat + 8 ≤ bs.size then some (bs.extract tf.offset.toNat (tf.offset.toNat + 8)) else none)
    let some (ha, pos, getRec8) := resolved | continue
    let a := s.allocs[ha]!
    let st := s.stores[a.store]!
    if st.sp.isSome || pos < 0 || pos.toNat < a.sbase || pos.toNat + 8 > st.data.size then continue
    -- ZFP-2: verify 8B snapshot bytes in both recorded buffer and store match rid before patching.
    let some recVal := (getRec8 ()).bind (readLe64? · 0) | continue
    let some storeVal := readLe64? st.data pos | continue
    if recVal != tf.rid || storeVal != tf.rid then continue
    let back := resolveTexBack s tf.tex
    let bname := (jStrNE? tf.tex "name").getD s!"bindless_texture({ti})"
    s := { s with bindlessTexs := s.bindlessTexs.push {
      holderAlloc := ha, byteOffset := pos.toNat - a.sbase, rid := tf.rid,
      name := bname, tex := tf.tex, back } }
  return reorderAllocs ki s

/-! ## The case -/

def runEnd (b : ByteArray) (x : UInt8) (i : Nat) : Nat :=
  if h : i < b.size then (if b[i] == x then runEnd b x (i + 1) else i) else i
termination_by b.size - i

def valueRuns (b : ByteArray) : Array (UInt8 × Nat × Nat) := Id.run do
  let mut out : Array (UInt8 × Nat × Nat) := #[]; let mut lo := 0
  for _ in [0:b.size] do
    if lo ≥ b.size then break
    let x := b[lo]!; let hi := runEnd b x (lo + 1)
    out := out.push (x, lo, hi); lo := hi
  return out

def runs (vr : Array (UInt8 × Nat × Nat)) (x : UInt8) : Array (Nat × Nat) :=
  vr.filterMap fun (v, lo, hi) => if v == x then some (lo, hi) else none

def pairs (rs : Array (Nat × Nat)) : Json := .arr (rs.map fun (a, b) => .arr #[a, b])

def checkByteStates (name : String) (state : Array (UInt8 × Nat × Nat)) (uninit : Bool := false) : Except String Unit :=
  if state.any fun (c, _) => c != 1 && c != 2 && c != 4 && !(uninit && c == 0) then
    throw s!"{name}: byte states after setup"
  else pure ()

def bindingsJson (d : Rec.Dispatch) (s : Setup) : Json := Id.run do
  let mut binds : Array (Int × Json) := #[]
  for v in s.views.qsort (·.idx < ·.idx) do
    let a := s.allocs[v.alloc]!
    let whole := a.kind == "buffer" && v.b.bufferId != "" && v.b.logicalLength.isNone
    binds := binds.push (v.idx, Json.mkObj <| [("index", toJson v.idx), ("kind", "buffer"), ("alloc", toJson v.alloc),
      ("whole", toJson whole), ("offset", toJson v.start), ("length", toJson v.b.length),
      ("writable", toJson s.wflags[v.wflag]!)] ++
      v.b.extent.elim [] fun (lo, hi) => [("extent", Json.arr #[toJson lo, toJson hi]), ("extent_src", jOptStr v.b.extentSrc)])
  for (a, k) in s.allocs.zipIdx do
    if a.kind == "bytes" || a.kind == "absent" then
      binds := binds.push (a.index, Json.mkObj [("index", toJson a.index), ("kind", toJson a.kind), ("alloc", toJson k)])
  for i in d.nilBuffers do
    if !s.views.any (Int.ofNat ·.idx == i) &&
       !s.allocs.any (fun a => (a.kind == "bytes" || a.kind == "absent") && a.index == i) then
      binds := binds.push (i, Json.mkObj [("index", toJson i), ("kind", "nil")])
  return .arr (binds.zipIdx.qsort (fun ((i, _), m) ((j, _), n) => i < j || (i == j && m < n)) |>.map (·.1.2))

private def renderHeaderFields (d : Rec.Dispatch) (o : Json) : List (String × Json) :=
  let renderObj? := Rec.get? o "render"
  if !(d.dispatchKind == "render" || d.dispatchKind == "tile" || renderObj?.isSome) then []
  else
    let ro := renderObj?.getD (.obj {})
    let optField (k : String) : Option Json := (Rec.get? ro k).orElse fun () => Rec.get? o k
    let drawKind? := d.drawKind.orElse fun () => jStrNE? ro "draw_kind"
    let ib? := optField "index_buffer"
    let ibHasBytes (ib : Json) : Bool :=
      (jStr? ib "data").isSome || (jStr? ib "file").isSome
    let ibValid : Bool := match ib? with
      | some ib => jBool ib "data_valid" && ibHasBytes ib
      | none => false
    let vertexIdTainted : Bool := drawKind? == some "indexed" && !ibValid
    (drawKind?.elim [] fun dk => [("draw_kind", toJson dk)]) ++
    ((optField "vertex_start").elim [] fun v => [("vertex_start", v)]) ++
    ((optField "base_vertex").elim [] fun v => [("base_vertex", v)]) ++
    ((optField "base_instance").elim [] fun v => [("base_instance", v)]) ++
    ((optField "index_type").elim [] fun v => [("index_type", v)]) ++
    (ib?.elim [] fun v => [("index_buffer", v)]) ++
    (if vertexIdTainted then [("vertex_id_tainted", toJson true)] else []) ++
    ((optField "imageblock_width").elim [] fun v => [("imageblock_width", v)]) ++
    ((optField "imageblock_height").elim [] fun v => [("imageblock_height", v)])

def header (mod : IR.Module) (kname : String) (d : Rec.Dispatch) (o : Json) (run : Json) : List (String × Json) :=
  let get (k : String) : Json := jGet run k
  let opts := match get "options" with | .obj kv => Json.obj kv | _ => Json.mkObj []
  let ftz := match opts.getObjValD "ftz" with | .bool b => b | _ => mod.compileOptions.contains "air.compile.denorms_disable"
  [("format", toJson (1 : Nat)), ("air", get "air"), ("kernel", toJson kname),
   ("dispatch", toJson d.dispatchKind), ("grid", toJson d.grid), ("threadgroup_size", toJson d.tpt),
   ("threadgroups_per_grid", toJson d.threadgroupsPerGrid), ("threadgroups", get "threadgroups"),
   ("seed", get "seed"), ("max_steps_per_thread", get "max_steps_per_thread"),
   ("options", opts.setObjVal! "ftz" (toJson ftz)),
   ("function_constants", (Rec.get? o "function_constants").getD (Json.mkObj [])),
   ("threadgroup_memory", (Rec.get? o "threadgroup_memory").getD (Json.mkObj []))] ++
  renderHeaderFields d o

def caseEnvelope (mod : IR.Module) (kname : String) (d : Rec.Dispatch) (o : Json) (s : Setup) (run : Json)
    (mid : List (String × Json)) (allocs : Array Json) : Json :=
  Json.mkObj <|
    [("gpu_addresses", Json.arr (s.ga.map fun (lo, hi, k, st) => toJson #[lo, hi, (k : Int), (st : Int)])),
     ("non_resident", Json.arr (s.nonres.map fun (lo, hi, _) => toJson #[lo, hi]))] ++
    mid ++ header mod kname d o run ++ [("allocs", Json.arr allocs), ("bindings", bindingsJson d s)]

def caseOf (mod : IR.Module) (kname : String) (d : Rec.Dispatch) (o : Json) (s : Setup) (run : Json) :
    Except String (Json × Array (String × ByteArray)) := do
  let optWhen (c : Bool) (kv : String × Json) := if c then [kv] else []
  let mut allocs : Array Json := #[]; let mut files : Array (String × ByteArray) := #[]
  for (a, k) in s.allocs.zipIdx do
    let st := s.stores[a.store]!
    if a.sbase + a.size > st.data.size then
      throw s!"{a.name}: a view of part of its bytes (logical length or offset)"
    let state := valueRuns (st.state.extract a.sbase (a.sbase + a.size))
    checkByteStates a.name state
    let shared := a.storeId.any fun sid => (s.allocs.filter (·.storeId == some sid)).size > 1
    allocs := allocs.push (Json.mkObj <| [("id", toJson k), ("name", toJson a.name), ("kind", toJson a.kind),
      ("space", toJson a.space), ("size", toJson a.size), ("file", toJson s!"a{k}.bin"),
      ("generated", pairs (runs state 2)), ("stale", pairs (runs state 4))] ++
      optWhen (a.abase != 0) ("abase", toJson a.abase) ++ optWhen (a.sbase != 0) ("sbase", toJson a.sbase) ++
      jOptField "store" toJson (a.storeId.filter fun _ => shared || a.kind == "buffer") ++
      optWhen a.resource ("resource", toJson true))
    files := files.push (s!"a{k}.bin", st.data.extract a.sbase (a.sbase + a.size))
  let nonEmptyArr (k : String) := (Rec.get? o k).filter fun | .arr a => !a.isEmpty | _ => false
  let mid := (nonEmptyArr "pointer_fixups").elim [] (fun fx =>
      [("slots", Json.arr (s.slots.map fun (h, p, t, toff, host) =>
          Json.arr (#[toJson h, toJson p, toJson t, toJson toff] ++ (host.map toJson).toArray))),
       ("pointer_fixups", fx)]) ++
    (nonEmptyArr "textures").elim [] (fun t => [("textures", t)]) ++
    (nonEmptyArr "texture_fixups").elim [] fun tf => [("texture_fixups", tf)]
  return (caseEnvelope mod kname d o s run mid allocs, files)

/-- Pure path-confinement predicate for relative paths in launch.json. -/
def safeRelPathPure (s : String) : Bool :=
  let p : System.FilePath := s
  !s.isEmpty && !p.isAbsolute && !s.startsWith "/" && !s.startsWith "\\" &&
  !(s.splitOn "/").any (· == "..") && !(s.splitOn "\\").any (· == "..") &&
  s.toList.all fun c => 32 ≤ c.toNat && c.toNat != 127

def safeRelPath (label s : String) : IO System.FilePath := do
  if !safeRelPathPure s then throw (IO.userError s!"launch.json: unsafe {label} path {s}")
  return (s : System.FilePath)

def readLaunch (dir : System.FilePath) : IO (Json × Json × Rec.Dispatch) := do
  let run ← IO.ofExcept ((Json.parse (← IO.FS.readFile (dir / "launch.json"))).mapError (s!"launch.json: " ++ ·))
  let some dfile := jStr? run "dispatch" | throw (IO.userError "launch.json: no dispatch")
  let dpath ← safeRelPath "dispatch" dfile
  let o ← IO.ofExcept ((Rec.parseLine (← IO.FS.readBinFile (dir / dpath))).mapError (s!"{dfile}: " ++ ·))
  let mut d ← Rec.parseDispatch dfile none o
  for e in (jArr run "snapshots").toArray do
    let .arr #[.str kind, .num i, .str k, .str f] := e
      | throw (IO.userError s!"launch.json: bad snapshot entry {e.compress}")
    unless (kind == "buffers" || kind == "resources") && (k == "data" || k == "data_before") &&
        i.exponent == 0 && i.mantissa ≥ 0 do
      throw (IO.userError s!"launch.json: bad snapshot entry {e.compress}")
    let src := some (Rec.Src.bytes (← IO.FS.readBinFile (dir / (← safeRelPath "snapshot" f))))
    let set (bs : Array Rec.Binding) :=
      bs.modify i.mantissa.toNat fun b => if k == "data" then { b with data := src } else { b with before := src }
    d := if kind == "buffers" then { d with buffers := set d.buffers } else { d with resources := set d.resources }
  return (run, o, d)

private def runNat (run : Json) (k : String) (dflt : Nat) : Nat :=
  ((Rec.get? run k).bind (·.getNat?.toOption)).getD dflt

def runSeed (run : Json) : Int := ((Rec.get? run "seed").bind intOf?).getD 0
def runMaxBuf (run : Json) : Nat := runNat run "max_buffer_bytes" (1 <<< 30)
def runSparseFrom (run : Json) : Nat := runNat run "sparse_from" sparseFrom
def runPage (run : Json) : Nat := runNat run "page" 65536

def build (dir : System.FilePath) (mod : IR.Module) : IO (Except String (Json × Array (String × ByteArray))) := do
  let (run, o, d) ← readLaunch dir
  return do
    let s ← setup mod d.kernel d o (runSeed run) (runMaxBuf run) (sparseMin := runSparseFrom run)
    caseOf mod d.kernel d o s run

end AIRLean.Rec.Case
