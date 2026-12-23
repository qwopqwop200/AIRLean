import AIRLean.Rec.Recording
import AIRLean.Rec.Trace
import AIRLean.Rec.Launches

/-!
# Launch signatures and Apple code

For the coverage block (`lean/Cmd/CoverageCheck.lean`): which launches the interpreter runs once (their
launch signature) and which run Apple code, read from the recording itself.

**Signature.** Two launches have one signature when they run the same code on the same launch
shape and scalar arguments (`airlean/engine/pipeline.py` `launch_signature`): kernel; code identity (the source when
there is one, else the library path, and the linked functions and groups of a pipeline that has
them); dispatch kind, grid and threads per threadgroup (as the reader resolves an indirect grid);
threadgroup memory; the `bytes` arguments (index and bytes, in index order); the buffers (index,
length, offset, in index order); nil buffers; the resources (length and offset, as a set);
pointer fixups (`in`, `index`, `offset`, `target_offset`, as a multiset); tensor extents (index,
extent, source, in index order); function constants; the bound textures (index and the
recorder's texture signature keys); and the origin words ending in `(unsupported)`. Each part is
the value the reader gives (`Recording.dispatch`: blob-store sources, the table and GPU-copy
rules, attached extents) or the line's JSON value; sources and linked-function specs are
compared by content (interned, `SigTab.texts`). The signature numbers are given in file order.

**Apple code** (`airlean/engine/pipeline.py` `apple_origin`): the library path, the image that created the library
or pipeline (`caller_image`) or a library its linked functions come from (`linked_libraries`)
lies under `/System/`.

A report's own launch is found by its key; where one key names launches of different
signatures (an exec recorded before format 1.1), the report carries its dispatch line
(`Dispatch.to_json`) and its signature is computed from that line (`SigTab.ofLine`).
`tests/lean/test_lean_rec_read.py` pins the partition and the Apple flags to Python's on every
recording the tests ship and those under out/.
-/

namespace AIRLean.Rec
open Lean Std

/-- `o` without key `k`. -/
def dropKey (o : Json) (k : String) : Json :=
  match o with
  | .obj kv => .obj (kv.erase k)
  | x => x

/-- Interned texts (sources, linked-function specs) and the signature numbers. -/
structure SigTab where
  texts : HashMap String Nat := {}
  sigs : HashMap String Nat := {}
  /-- linked-function specs by blob id, expanded -/
  linked : HashMap String Json := {}

def SigTab.intern (t : SigTab) (s : String) : Nat × SigTab :=
  match t.texts.get? s with
  | some n => (n, t)
  | none => (t.texts.size, { t with texts := t.texts.insert s t.texts.size })

def SigTab.number (t : SigTab) (key : String) : Nat × SigTab :=
  match t.sigs.get? key with
  | some n => (n, t)
  | none => (t.sigs.size, { t with sigs := t.sigs.insert key t.sigs.size })

/-- A text the recorder put in the blob store. -/
def blobText (store : Option Store) (w : String) (v : Json) : IO String := do
  let id ← lift (blobId w v)
  let some s := store | corrupt s!"{w}: a text is in the blob store, which is missing"
  match String.fromUTF8? (← s.read id 0 (← s.size id)) with
  | some t => pure t
  | none => corrupt s!"{w}: a text in the blob store is not UTF-8"

/-- Maximum nesting depth for linked-function expansion (`dag_functions` / `stitched.functions`). -/
def maxLinkedDepth : Nat := 64

/-- `airlean/record/reader.py` `_linked`: the spec's linked functions with the texts of their entries
(`source_blob`, `dag_blob`) read in, through `dag_functions` and `stitched.functions`. -/
def expandEntry (store : Option Store) (w : String) : Nat → Json → IO Json
  | 0, _ => corrupt s!"{w}: linked_functions nesting exceeds {maxLinkedDepth}"
  | fuel + 1, e => do
    let .obj _ := e | corrupt s!"{w}: a linked function is not an object"
    let mut e := e
    for k in ["source", "dag"] do
      if let some v := get? e (k ++ "_blob") then
        e := dropKey (e.setObjVal! k (.str (← blobText store w v))) (k ++ "_blob")
    match get? e "dag_functions" with
    | none | some .null => pure ()
    | some (.arr xs) =>
      e := e.setObjVal! "dag_functions" (.arr (← xs.mapM (expandEntry store w fuel)))
    | some _ => corrupt s!"{w}: dag_functions is not a list"
    match get? e "stitched" with
    | none | some .null => pure ()
    | some st@(.obj _) =>
      match get? st "functions" with
      | none | some .null => pure ()
      | some (.arr xs) =>
        e := e.setObjVal! "stitched" (st.setObjVal! "functions" (.arr (← xs.mapM (expandEntry store w fuel))))
      | some _ => corrupt s!"{w}: stitched.functions is not a list"
    | some _ => corrupt s!"{w}: stitched is not an object"
    return e

/-- Line `o` with the spec of its `linked_blob` merged in, expanded (`obj.update(_linked(...))`). -/
def withLinked (store : Option Store) (w : String) (t : SigTab) (o : Json) : IO (Json × SigTab) := do
  let some v := get? o "linked_blob" | return (o, t)
  let id ← lift (blobId w v)
  let (spec, t) ← match t.linked.get? id with
    | some s => pure (s, t)
    | none => do
      let spec ← lift (Json.parse (← blobText store w v))
      let .obj _ := spec | corrupt s!"{w}: the linked-function spec is not an object"
      let some (.arr fs) := get? spec "linked_functions"
        | corrupt s!"{w}: linked_functions is not a list"
      let groups? ← match get? spec "linked_groups" with
        | none => pure none
        | some g@(.obj _) => pure (some g)
        | some _ => corrupt s!"{w}: linked_groups is not an object"
      let expanded ← fs.mapM (expandEntry store w maxLinkedDepth)
      let filtered := Json.mkObj <|
        [("linked_functions", .arr expanded)] ++
        (match groups? with | some g => [("linked_groups", g)] | none => [])
      pure (filtered, { t with linked := t.linked.insert id filtered })
  let .obj kv := spec | corrupt s!"{w}: the linked-function spec is not an object"
  let o := kv.foldl (fun o k x => o.setObjVal! k x) (dropKey o "linked_blob")
  return (o, t)

private def expandDynLibsAux (fuel : Nat) (store : Option Store) (w : String) (v : Json) : IO Json := do
  match fuel with
  | 0 => corrupt s!"{w}: dynamic library nesting exceeds depth limit"
  | fuel + 1 =>
    match v with
    | .arr xs =>
      pure (.arr (← xs.mapM fun e => do
        let .obj _ := e | corrupt s!"{w}: a dynamic library is not an object"
        let mut e := e
        if let some sb := get? e "source_blob" then
          e := dropKey (e.setObjVal! "source" (.str (← blobText store w sb))) "source_blob"
        match get? e "compile_options" with
        | some co@(.obj _) =>
          match get? co "libraries" with
          | some libs@(.arr _) =>
            e := e.setObjVal! "compile_options" (co.setObjVal! "libraries" (← expandDynLibsAux fuel store w libs))
          | some .null | none => pure ()
          | _ => corrupt s!"{w}: libraries is not a list"
        | some .null | none => pure ()
        | _ => corrupt s!"{w}: compile_options is not an object"
        pure e))
    | .null => pure .null
    | _ => corrupt s!"{w}: dynamic libraries is not a list"

/-- Expand `source_blob` inside dynamic library entries (`airlean/record/reader.py` `dynamic_library_entries`):
`compile_options.libraries`, `preloaded_libraries`, and nested `compile_options.libraries`. -/
def expandDynLibs (store : Option Store) (w : String) (v : Json) : IO Json :=
  expandDynLibsAux 1000 store w v

def withDynLibs (store : Option Store) (w : String) (o : Json) : IO Json := do
  let mut o := o
  match get? o "compile_options" with
  | some co@(.obj _) =>
    match get? co "libraries" with
    | some libs@(.arr _) =>
      o := o.setObjVal! "compile_options" (co.setObjVal! "libraries" (← expandDynLibs store w libs))
    | some .null | none => pure ()
    | _ => corrupt s!"{w}: libraries is not a list"
  | some .null | none => pure ()
  | _ => corrupt s!"{w}: compile_options is not an object"
  match get? o "preloaded_libraries" with
  | some libs@(.arr _) =>
    o := o.setObjVal! "preloaded_libraries" (← expandDynLibs store w libs)
  | some .null | none => pure ()
  | _ => corrupt s!"{w}: preloaded_libraries is not a list"
  return o

/-- Python's `str.split()`: the words of `s`. -/
def pyWords (s : String) : List String :=
  let (ws, cur) := s.toList.foldl (fun (ws, cur) c =>
    if pySpace c then (if cur.isEmpty then ws else String.ofList cur.reverse :: ws, [])
    else (ws, c :: cur)) (([] : List String), ([] : List Char))
  (if cur.isEmpty then ws else String.ofList cur.reverse :: ws).reverse

def sortStr (xs : List String) : List String := xs.mergeSort (fun a b => decide (a ≤ b))

/-- The recorder's texture signature keys (`airlean/engine/pipeline.py` `TEX_SIG_KEYS`), after `index`. -/
def texKeys : List String := ["index", "type", "pixel_format", "width", "height", "depth",
  "mipmap_levels", "array_length", "buffer_offset", "bytes_per_row"]

def hexBytes (b : ByteArray) : String :=
  b.foldl (fun s x => s ++ String.ofList ((Nat.toDigits 16 (x.toNat + 256)).drop 1)) ""

/-- An object value of `o` (`{}` when missing or not an object). -/
def objD (o : Json) (k : String) : Json :=
  match get? o k with
  | some x@(.obj _) => x
  | _ => Json.mkObj []

/-- The signature key of launch `d` read from line `o` (the spec of its linked functions merged
in): a canonical JSON text, the source and linked spec interned. -/
def sigKey (t : SigTab) (o : Json) (d : Dispatch) : String × SigTab := Id.run do
  let mut t := t
  let code : Json ← match d.source with
    | some s =>
      if s.isEmpty then pure (Json.arr #["lib", .str (d.libraryPath.getD "")]) else
      let (n, t') := t.intern s
      t := t'
      pure (Json.arr #["src", toJson n])
    | none => pure (Json.arr #["lib", .str (d.libraryPath.getD "")])
  let lf := field o "linked_functions"
  let linked : Json ← if truthy lf then do
      let (n, t') := t.intern (Json.arr #[lf, field o "linked_groups"]).compress
      t := t'
      pure (toJson n)
    else pure .null
  let co := objD o "compile_options"
  let copts : Json ← if truthy co then do
      let (n, t') := t.intern co.compress
      t := t'
      pure (toJson n)
    else pure .null
  let pre := field o "preloaded_libraries"
  let preloaded : Json ← if truthy pre then do
      let (n, t') := t.intern pre.compress
      t := t'
      pure (toJson n)
    else pure .null
  let ft := field o "function_tables"
  let ftables : Json ← if truthy ft then do
      let (n, t') := t.intern ft.compress
      t := t'
      pure (toJson n)
    else pure .null
  let nats (a : Array Nat) : Json := .arr (a.map toJson)
  let byIdx {α} (f : α → Int) (xs : Array α) : List α := xs.toList.mergeSort fun a b => decide (f a ≤ f b)
  let optNatJson : Option Nat → Json | some n => toJson n | none => .null
  let optIntJson : Option Int → Json | some n => toJson n | none => .null
  let bytesEntries : Array (Int × ByteArray × Option Nat) :=
    (List.range d.bytesArgs.size).toArray.map fun idx =>
      let (i, b) := d.bytesArgs[idx]!
      (i, b, (d.bytesArgStrides[idx]?).getD none)
  let bytes := (byIdx (·.1) bytesEntries).map fun (i, b, st) =>
    Json.arr #[toJson i, .str (hexBytes b), optNatJson st]
  let sortedBufs := byIdx (·.index) d.buffers
  let mut aliasMap : HashMap String Nat := {}
  let aliasId (m : HashMap String Nat) (bid : String) : Option Nat × HashMap String Nat :=
    if bid.isEmpty then (none, m)
    else match m.get? bid with
      | some n => (some n, m)
      | none => (some m.size, m.insert bid m.size)
  let mut bufs : Array Json := #[]
  for b in sortedBufs do
    let (aid, m') := aliasId aliasMap b.bufferId
    aliasMap := m'
    bufs := bufs.push (Json.arr #[
      toJson b.index, toJson b.length, toJson b.offset,
      optNatJson b.allocLength, optIntJson b.logicalLength, optNatJson aid])
  let nils := (d.nilBuffers.toList.mergeSort fun a b => decide (a ≤ b)).map toJson
  let optNatLe (a b : Option Nat) : Bool := match a, b with
    | none, _ => true
    | some _, none => false
    | some x, some y => decide (x ≤ y)
  let optIntLe (a b : Option Int) : Bool := match a, b with
    | none, _ => true
    | some _, none => false
    | some x, some y => decide (x ≤ y)
  let resKeyLe (a b : Binding) : Bool :=
    decide (a.length < b.length) || (a.length == b.length &&
      (decide (a.offset < b.offset) || (a.offset == b.offset &&
        ((a.allocLength != b.allocLength && optNatLe a.allocLength b.allocLength) ||
          (a.allocLength == b.allocLength && optIntLe a.logicalLength b.logicalLength)))))
  let sortedRes := d.resources.toList.mergeSort resKeyLe
  let mut resEntries : List String := []
  for r in sortedRes do
    let (aid, m') := aliasId aliasMap r.bufferId
    aliasMap := m'
    resEntries := (Json.arr #[
      toJson r.length, toJson r.offset, optNatJson r.allocLength,
      optIntJson r.logicalLength, optNatJson aid]).compress :: resEntries
  let res := sortStr resEntries
  let mut fixEntries : List String := []
  if let .arr fs := field o "pointer_fixups" then
    for f in fs do
      let fin := match field f "in" with | .str s => s | _ => ""
      let fidx := match field f "index" with | .null => toJson (-1 : Int) | v => v
      let bufStr := match field f "buffer" with | .str s => s | _ => ""
      let (bufAid, m1) := aliasId aliasMap bufStr
      aliasMap := m1
      let tgtStr := match field f "target" with | .str s => s | _ => ""
      let (tgtAid, m2) := aliasId aliasMap tgtStr
      aliasMap := m2
      let foff := match field f "offset" with | .null => toJson (0 : Int) | v => v
      let ftoff := match field f "target_offset" with | .null => toJson (0 : Int) | v => v
      fixEntries := (Json.arr #[
        .str fin, fidx, optNatJson bufAid, foff, optNatJson tgtAid, ftoff]).compress :: fixEntries
  let fix := sortStr fixEntries
  let ext := sortedBufs.filterMap fun b => b.extent.map fun (lo, hi) =>
    Json.arr #[toJson b.index, .arr #[toJson lo, toJson hi], match b.extentSrc with
      | some s => .str s
      | none => .null]
  let tex := match field o "textures" with
    | .arr ts => ts.toList.map fun x => Json.arr (texKeys.map (field x ·)).toArray
    | _ => []
  let uns := sortStr ((pyWords d.origin).filter (·.endsWith "(unsupported)"))
  let key := Json.arr #[.str d.kernel, code, copts, linked, preloaded, .str d.dispatchKind, nats d.grid, nats d.tpt,
    objD o "threadgroup_memory", .arr bytes.toArray, .arr bufs, .arr nils.toArray,
    .arr (res.map Json.str).toArray, .arr (fix.map Json.str).toArray, .arr ext.toArray,
    objD o "function_constants", .arr tex.toArray, ftables, .arr (uns.map Json.str).toArray]
  return (key.compress, t)

/-- A path under `/System/` among `v` (a path or a list of paths). -/
def underSystem (v : Json) : Bool :=
  let sys : Json → Bool
    | .str p => p.startsWith "/System/"
    | _ => false
  match v with
  | .arr ps => ps.any sys
  | p => sys p

/-- `airlean/engine/pipeline.py` `apple_origin(d) is not None`. -/
def appleOf (o : Json) (d : Dispatch) : Bool :=
  d.libraryPath.any (·.startsWith "/System/") || underSystem (field o "caller_image") ||
    underSystem (field o "linked_libraries")

/-- The line without its bindings' snapshot bytes (not part of a signature). -/
def bare (o : Json) : Json :=
  let strip (k : String) (o : Json) : Json := match get? o k with
    | some (.arr bs) => o.setObjVal! k (.arr (bs.map fun b =>
        dropKey (dropKey b "data") "data_before"))
    | _ => o
  strip "resources" (strip "buffers" o)

/-- What the coverage block takes from one recorded launch. -/
structure LaunchSig where
  key : Nat × Nat × Nat
  total : Nat
  skipped : Bool
  sig : Nat
  apple : Bool

/-- The launches of recording `rec` in file order with their signatures and Apple flags. -/
def launchSigs (rec : String) : IO (Array LaunchSig × SigTab) := do
  let r ← Recording.open rec
  forLines rec r.notes (#[], {}) fun (ls, t) no _ _ o => do
    let w := s!"{rec}:{no}"
    if !(← lift (icbRan r.ranges w o)) then return (ls, t)
    let (o, t) ← withLinked r.store w t (bare o)
    let o ← withDynLibs r.store w o
    let d ← r.dispatch w o
    let tablesKept := match d.tables with
      | some ts =>
        r.md.checked.contains (d.pid, d.epoch) &&
          !ts.any (fun tidx => r.md.tableChanged.contains (d.pid, d.epoch, d.seq, tidx))
      | none => false
    let o := if tablesKept then o else dropKey o "function_tables"
    let (k, t) := sigKey t o d
    let (n, t) := t.number k
    return (ls.push { key := d.key, total := tgTotal d.dispatchKind d.grid d.tpt,
                      skipped := truthy (field o "skipped"), sig := n, apple := appleOf o d }, t)

/-- The signature of a report's dispatch line (`Dispatch.to_json`, its texts inline): the
number of a recorded launch's signature, or a new one. -/
def SigTab.ofLine (t : SigTab) (o : Json) : IO (Nat × SigTab) := do
  let d ← parseDispatch "a report's dispatch" none (bare o)
  let (k, t) := sigKey t o d
  return t.number k

end AIRLean.Rec
