import Std.Data.HashMap
import Std.Data.HashSet
import AIRLean.Rec.Blobs

/-!
# Recordings (format 2.5 and every older version)

The reading side of `airlean/record/reader.py` that the checker needs, on the files of
`docs/recording-format.md`: the dispatch lines (`forDispatches`) with their bindings, grid and
threadgroup size, the snapshot bytes of every binding (base64 in the line, the blob store, or a
GPU line), the kernel source (`source_blob`), the snapshot validity rules, GPU-side snapshots and
indirect grids, the indirect commands of calls whose range the GPU wrote (kept only when the GPU
copy of the range holds them, `icbRan`), the format checks of the meta file and its library manifest, and the ordering
events (`forEvents`). Streaming: one line at a time, plus the meta file's validity sets and an
index of the GPU lines, as in Python.

Tensor extents: a binding's `extent` / `extent_src` from its line, and the
`extent` lines of the meta file attached as `airlean/record/reader.py` `attach_output_extents` does
("torch-output"), and the custom-kernel call marks for the extents of a custom kernel's arrays
("kernel-arg", `attachKernelExtents`). Not read here (the checker does not need them yet): Python
sites, linked functions (`linked_blob`; the certificate's line hash pins them), the gap and
counter checks (`airlean/record/reader.py` `gaps`) and after snapshots. Which GPU copies taken with unordered
dispatches are exact needs the AIR too: `HazardBind.untaint` (`hazardcheck` `untaint`).
Numbers must be non-negative integers and fields have their documented JSON types; Python also
accepts some values of other types (a bool as an integer, non-strict base64). Such a recording
is refused here: fail closed.
-/

namespace AIRLean.Rec
open Lean Std

def FORMAT : String := "airlean-recording"
def MAJOR : Nat := 2
def FEATURES : List String := ["snapshot-validity", "blob-store", "icb-range", "mtl4-order", "aligned-chunks"]

/-- A process image: (pid, epoch). -/
abbrev Image := Nat × Nat

/-! ## JSON fields -/

def get? (j : Json) (k : String) : Option Json := (j.getObjVal? k).toOption

def asNat (where_ k : String) : Json → Except String Nat
  | .num n => if n.exponent == 0 && n.mantissa ≥ 0 then pure n.mantissa.toNat
              else throw s!"{where_}: {k} is not a non-negative integer"
  | _ => throw s!"{where_}: {k} is not an integer"

def asInt (where_ k : String) : Json → Except String Int
  | .num n => if n.exponent == 0 then pure n.mantissa else throw s!"{where_}: {k} is not an integer"
  | _ => throw s!"{where_}: {k} is not an integer"

def asStr (where_ k : String) : Json → Except String String
  | .str s => pure s
  | _ => throw s!"{where_}: {k} is not a string"

def natD (w : String) (j : Json) (k : String) (d : Nat) : Except String Nat :=
  match get? j k with | none => pure d | some v => asNat w k v

def strD (w : String) (j : Json) (k : String) (d : String) : Except String String :=
  match get? j k with | none => pure d | some v => asStr w k v

def optNat (w : String) (j : Json) (k : String) : Except String (Option Nat) :=
  match get? j k with | none | some .null => pure none | some v => some <$> asNat w k v

def optStr (w : String) (j : Json) (k : String) : Except String (Option String) :=
  match get? j k with | none | some .null => pure none | some v => some <$> asStr w k v

def arrD (w : String) (j : Json) (k : String) : Except String (Array Json) :=
  match get? j k with
  | none => pure #[]
  | some (.arr a) => pure a
  | some _ => throw s!"{w}: {k} is not a list"

/-- Element `i` of a JSON row (a list), as a natural number. -/
def natAt (r : Json) (i : Nat) : Except String Nat := r.getArrVal? i >>= Json.getNat?

/-- Element `i` of a JSON row, as a bool. -/
def boolAt (r : Json) (i : Nat) : Except String Bool := r.getArrVal? i >>= Json.getBool?

/-- Element `i` of a JSON row, a natural number or null. -/
def optAt (r : Json) (i : Nat) : Except String (Option Nat) := do
  match ← r.getArrVal? i with
  | Json.null => pure none
  | v => some <$> v.getNat?

def lift {α} (e : Except String α) : IO α :=
  match e with | .ok a => pure a | .error m => corrupt m

/-! ## Format checks -/

private def versionStrGe12 (s : String) : Bool :=
  match ((s.splitOn ".").mapM (·.toNat?) : Option (List Nat)) with
  | some (maj :: min :: _) => decide (maj > 1) || (maj == 1 && decide (min ≥ 2))
  | some [maj] => decide (maj > 1)
  | _ => false

/-- Whether a `format_version` value is at least `(1, 2)` (`reader.py` `_version(v) >= (1, 2)`). -/
def versionGe12 : Option Json → Bool
  | some (.str s) => versionStrGe12 s
  | some (.num n) => if n.exponent == 0 then decide (n.mantissa ≥ 2) else versionStrGe12 (toString n)
  | _ => false

/-- The major version of a `format_version` or `fmt` value. -/
def majorOf : Json → Option Nat
  | .str s => (s.splitOn ".").head!.toNat?
  | .num n => if n.exponent == 0 && n.mantissa ≥ 0 then some n.mantissa.toNat
              else (toString n |>.splitOn ".").head!.toNat?
  | _ => none

/-- Refuse a recording this reader cannot read correctly (`airlean/record/reader.py` `check_format`). -/
def checkFormat (m : Json) (where_ : String) : IO Unit := do
  let cannot := s!"AIRLean cannot use this recording: {where_}"
  match get? m "format" with
  | none | some .null => pure ()
  | some (.str s) => if s != FORMAT then throw (IO.userError s!"{cannot}: format {s}, not {FORMAT}")
  | some _ => throw (IO.userError s!"{cannot}: unreadable format")
  match get? m "format_version" with
  | none | some .null => pure ()
  | some v => match majorOf v with
    | none => throw (IO.userError s!"{cannot}: unreadable format_version")
    | some k => if k > MAJOR then
        throw (IO.userError s!"{cannot}: format version {v.compress} is newer than this AIRLean reads ({MAJOR}.x); update AIRLean")
  match get? m "requires" with
  | none | some .null => pure ()
  | some (.arr rs) =>
    let unknown := rs.filter fun r => !(match r with | .str s => FEATURES.contains s | _ => false)
    unless unknown.isEmpty do
      throw (IO.userError s!"{cannot}: it requires {(unknown.map (·.compress)).toList}, which this AIRLean does not implement; update AIRLean")
  | some r => throw (IO.userError s!"{cannot}: `requires` is not a list: {r.compress}")

/-! ## The meta file -/

/-- The parameter sizes ({param: nbytes}) of a custom-kernel call. -/
abbrev Sizes := Array (String × Int)

/-- The custom-kernel calls of one name and grid in one image (`tests/recording_ref.py` `kernel_calls`): their
sequence numbers in order and, for each, the sizes every call up to it agrees on (`none`: none at
all). `name` none: a record without a name (any kernel); `grid` none: any grid. -/
structure Calls where
  name : Option String
  grid : Option (Array Nat)
  seqs : Array Nat := #[]
  agreed : Array (Option Sizes) := #[]
deriving Inhabited

/-- Launches per (pid, epoch, kernel) of the dispatch file. -/
abbrev Launches := HashMap (Nat × Nat × String) Nat


structure Meta where
  /-- Whether `REC.meta.jsonl` existed when opened. -/
  hasMeta : Bool := false
  /-- Start lines per image. -/
  starts : HashMap Image Nat := {}
  /-- Starting dispatch count declared on `start` line per image (`V05-meta`). -/
  startSeq : HashMap Image (Option Nat) := {}
  /-- Exit/exec dispatch count per image (`V05-meta`). -/
  exits : HashMap Image (Option Nat) := {}
  /-- Images that recorded an `exit` or `exec` line (`V05-meta`). -/
  exited : HashSet Image := {}
  /-- Images that recorded a `exec` line (`V05-meta`). -/
  execd : HashSet Image := {}
  /-- Images whose recorder writes `exec` lines (`format_version >= (1, 2)`). -/
  execs : HashSet Image := {}
  /-- Images that recorded a crash (`V05-meta`): image -> signal/reason. -/
  crashed : HashMap Image String := {}
  /-- Recorder `write-failed` notes: `(file, image, seq_or_n)` (`V05-meta`). -/
  writeFailed : Array (String × Image × Option Nat) := #[]
  /-- GPU features the recorder saw but did not record (`V05-meta`). -/
  unrecorded : Array String := #[]
  /-- PIDs where the recorder was loaded after program start (`V05-meta`). -/
  lateLoad : Array Nat := #[]
  /-- Images whose start line requires snapshot validity. -/
  checked : HashSet Image := {}
  /-- Images whose start line sets `commit_recheck: true` (format 2.5+). -/
  commitRecheck : HashSet Image := {}
  /-- (pid, epoch, cb) pairs confirmed checked at commit by a `cb-checked` meta line. -/
  cbChecked : HashSet (Nat × Nat × Nat) := {}
  /-- (pid, epoch, seq, buffer_id) of the `invalid` lines. -/
  invalid : HashSet (Nat × Nat × Nat × String) := {}
  /-- (pid, epoch, seq, table index) of the `table-changed` lines (format 2.1). -/
  tableChanged : HashSet (Nat × Nat × Nat × Nat) := {}
  /-- (pid, epoch, buffer_id) -> (seq_lo, seq_hi, nbytes) of the `extent` lines (storages of op
  results), in file order. -/
  extents : HashMap (Nat × Nat × String) (Array (Nat × Nat × Nat)) := {}
  /-- (image, seq, record) of the custom-kernel call marks (`airlean:args`), in file order. -/
  marks : Array (Image × Nat × Json) := #[]
  /-- The custom-kernel calls of the images with one start line (`kernelCalls`). -/
  calls : HashMap Image (Array Calls) := {}
  /-- Shared blob store path declared on a `start` line (`blobs_path`), when used. -/
  blobsPath : Option String := none

def imageOf (w : String) (m : Json) : Except String Image :=
  return (← natD w m "pid" 0, ← natD w m "epoch" 0)

/-- Whether `path` resolves inside `libs` (and `libs` itself is not a symbolic link). -/
def untrustedAllowedPath (libs path : System.FilePath) : IO (Except String System.FilePath) := do
  let lmd ← try libs.symlinkMetadata catch _ =>
    return .error s!"{path} lies outside the recording's libs/ folder (refused with --untrusted)"
  if lmd.type == .symlink then
    return .error s!"{path}: the recording's libs/ folder is a symbolic link (refused with --untrusted)"
  let rlibs ← try IO.FS.realPath libs catch _ =>
    return .error s!"{path} lies outside the recording's libs/ folder (refused with --untrusted)"
  let rpath ← try IO.FS.realPath path catch _ =>
    return .error s!"{path} lies outside the recording's libs/ folder (refused with --untrusted)"
  let ls := rlibs.toString
  let ps := rpath.toString
  if ps == ls || ps.startsWith (ls ++ "/") then
    return .ok rpath
  return .error s!"{path} lies outside the recording's libs/ folder (refused with --untrusted)"

/-- Under `AIRLEAN_UNTRUSTED`, whether shared blob store `bp` resolves to a regular file inside
`rec`'s (non-symlink) parent directory. -/
def untrustedAllowedBlobs (rec bp : String) : IO (Option System.FilePath) := do
  let parent := (System.FilePath.mk rec).parent.getD (System.FilePath.mk ".")
  let pmd ← try parent.symlinkMetadata catch _ => return none
  if pmd.type == .symlink then return none
  let rparent ← try IO.FS.realPath parent catch _ => return none
  let rpath ← try IO.FS.realPath bp catch _ => return none
  let ls := rparent.toString
  let ps := rpath.toString
  let inside := if ls == "/" then ps.startsWith "/" else ps.startsWith (ls ++ "/")
  if !inside then return none
  let fmd ← try rpath.metadata catch _ => return none
  if fmd.type != .file then return none
  return some rpath

/-- Read `blobs_path` from `<rec>.meta.jsonl`'s `start` line when present. -/
def readBlobsPath (rec : String) (notes : IO.Ref (Array String)) : IO (Option String) := do
  let p := rec ++ ".meta.jsonl"
  if !(← System.FilePath.pathExists p) then return none
  forLines p notes none fun acc _ _ _ m => do
    match get? m "phase" with
    | some (.str "start") =>
      match get? m "blobs_path" with
      | some (.str s) => if s.isEmpty then return acc else return some s
      | _ => return acc
    | _ => return acc

/-- Open `<rec>.blobs` or (when absent) shared `blobsPath`, enforcing `AIRLEAN_UNTRUSTED`
confinement against `rec`'s parent directory. -/
def openSharedStore (rec : String) (blobsPath : Option String) (notes : IO.Ref (Array String)) :
    IO (Option Store) := do
  let untrusted := ((← IO.getEnv "AIRLEAN_UNTRUSTED").map (!·.isEmpty)).getD false
  let bp := rec ++ ".blobs"
  if untrusted then
    let bpExists ← try
      let _ ← (System.FilePath.mk bp).symlinkMetadata
      pure true
    catch _ =>
      pure false
    if bpExists then
      match ← untrustedAllowedBlobs rec bp with
      | some rp => return some (← Store.open rp.toString notes)
      | none => return none
  else if ← System.FilePath.pathExists bp then
    return some (← Store.open bp notes)
  let some sp := blobsPath | return none
  if untrusted then
    match ← untrustedAllowedBlobs rec sp with
    | some rp => return some (← Store.open rp.toString notes)
    | none => return none
  else if ← System.FilePath.pathExists sp then
    return some (← Store.open sp notes)
  else
    return none

/-- Resolve a recording-relative library path (e.g. `libs/...`) against `rec`'s folder. -/
def resolveLibraryPath (rawPath : String) (rec : String) : System.FilePath :=
  let p : System.FilePath := rawPath
  if rawPath.isEmpty || p.isAbsolute then p
  else
    let dir := (System.FilePath.mk rec).parent.getD (System.FilePath.mk ".")
    dir / p

/-- Refuse a library file whose contents are not the recorded ones (`airlean/record/reader.py` `check_library`);
a file that is gone is only noted. Under `AIRLEAN_UNTRUSTED`, paths outside `libs/` are never
opened or hashed; non-regular files (e.g. `/dev/zero`) are always refused. -/
def checkLibrary (m : Json) (where_ : String) (notes : IO.Ref (Array String))
    (rec : Option String := none) : IO Unit := do
  let (path, size, want) ← lift (do
    return (← asStr where_ "path" ((get? m "path").getD .null), ← asNat where_ "size" ((get? m "size").getD .null),
      ← asStr where_ "sha256" ((get? m "sha256").getD .null)) : Except String _)
  let resolved : System.FilePath := match rec with
    | some r => resolveLibraryPath path r
    | none => System.FilePath.mk path
  let untrusted ← IO.getEnv "AIRLEAN_UNTRUSTED"
  let mut checkPath : System.FilePath := resolved
  if let some libs := untrusted then
    if !libs.isEmpty then
      match ← untrustedAllowedPath libs resolved with
      | .error msg =>
        notes.modify (·.push s!"{msg} ({where_})")
        return
      | .ok rp => checkPath := rp
  if !(← checkPath.pathExists) then
    notes.modify (·.push s!"{path}, a library of the recorded program, is gone ({where_})")
    return
  let md ← checkPath.metadata
  if md.type != .file then
    throw (IO.userError s!"{path} is not a regular file ({where_})")
  if let some libs := untrusted then
    if !libs.isEmpty && md.byteSize.toNat > (256 * 1024 * 1024) then
      notes.modify (·.push s!"{path} has {md.byteSize.toNat} bytes, above the --untrusted cap ({where_})")
      return
  let same := md.byteSize.toNat == size &&
    Sha256.hex (← fileSha256 checkPath.toString) == want
  unless same do
    throw (IO.userError s!"{path} changed since it was recorded ({where_}): its kernels would be analysed in a version that did not run; record the program again")

/-- A custom-kernel call mark (`airlean/record/pyhook/_airlean_mlx_kernels.py`). -/
def ARGS_MARK : String := "airlean:args "

/-- `tests/recording_ref.py` `_agree`: the sizes two calls agree on. -/
def agree : Option Sizes → Option Sizes → Option Sizes
  | some a, some b => some (a.filter fun (p, n) => b.any (· == (p, n)))
  | _, _ => none

/-- The name, grid and sizes of a call record; grid and sizes none for one that cannot be read
(`tests/recording_ref.py` `kernel_calls`). A grid entry that is not a non-negative integer makes the record
unreadable (Python compares it by value: a record standing for any grid and agreeing on no size
is the safe side). -/
def callOf (r : Json) : Option String × Option (Array Nat) × Option Sizes :=
  let name := match get? r "name" with | some (.str s) => some s | _ => none
  let read : Option (Array Nat × Sizes) := do
    let n ← name
    if n.isEmpty then none
    let .arr g ← get? r "grid" | none
    let grid ← g.mapM fun
      | .num x => if x.exponent == 0 && x.mantissa ≥ 0 then some x.mantissa.toNat else none
      | _ => none
    let .obj kv ← get? r "args" | none
    let sizes ← kv.toArray.filterMapM fun (k, v) => match v with
      | .null => some none
      | .num x => if x.exponent == 0 && x.mantissa ≥ 0 then some (some (k, x.mantissa)) else none
      | _ => none
    pure (grid, sizes)
  match read with
  | some (g, a) => (name, some g, some a)
  | none => (name, none, none)

/-- `tests/recording_ref.py` `kernel_calls`: image -> the calls by (name, grid), from (image, seq, record) of
their marks in file order (sorted by seq, stably). -/
def kernelCalls (marks : Array (Image × Nat × Json)) : HashMap Image (Array Calls) :=
  (marks.toList.mergeSort (fun a b => a.2.1 ≤ b.2.1)).foldl (init := {}) fun out (image, seq, r) =>
    let (name, grid, args) := callOf r
    out.alter image fun cs =>
      let cs := cs.getD #[]
      let i := cs.findIdx? fun c => c.name == name && c.grid == grid
      let c := match i with | some i => cs[i]! | none => { name, grid }
      let c := { c with seqs := c.seqs.push seq,
                        agreed := c.agreed.push (match c.agreed.back? with
                          | some prev => agree prev args
                          | none => args) }
      some (match i with | some i => cs.set! i c | none => cs.push c)

/-- Whether a recorder `unsupported` string describes unrecorded GPU work (`reader.UNRECORDED`). -/
def isUnrecordedFeature (s : String) : Bool :=
  (s.splitOn "not recorded").length > 1 || (s.splitOn "outside the hooked").length > 1

def readMeta (rec : String) (notes : IO.Ref (Array String)) : IO Meta := do
  let p := rec ++ ".meta.jsonl"
  if !(← System.FilePath.pathExists p) then return {}
  let (md, _) ← forLines p notes (({ hasMeta := true } : Meta), ({} : HashSet (String × String))) fun (md, libs) no _ _ m => do
    let w := s!"{p}:{no}"
    let image ← lift (imageOf w m)
    match get? m "phase" with
    | some (.str "start") =>
      checkFormat m w
      let req := match get? m "requires" with | some (.arr rs) => rs | _ => #[]
      let checked := req.any (· == .str "snapshot-validity")
      let cr := get? m "commit_recheck" == some (.bool true)
      let bp := match get? m "blobs_path" with
        | some (.str s) => if s.isEmpty then md.blobsPath else some s
        | _ => md.blobsPath
      let startDisp := match get? m "dispatches" with
        | some (.num n) => if n.exponent == 0 && n.mantissa ≥ 0 then some n.mantissa.toNat else none
        | _ => none
      let prevStarts := md.starts.getD image 0
      let startSeq := if prevStarts == 0 then md.startSeq.insert image startDisp
                      else md.startSeq.insert image none
      let lateLoad := if get? m "late_load" == some (.bool true) && !md.lateLoad.contains image.1 then
          md.lateLoad.push image.1 else md.lateLoad
      let execs := if versionGe12 (get? m "format_version") then md.execs.insert image else md.execs.erase image
      return ({ md with starts := md.starts.insert image (prevStarts + 1),
                          startSeq, lateLoad, execs,
                          checked := if checked then md.checked.insert image else md.checked,
                          commitRecheck := if cr then md.commitRecheck.insert image else md.commitRecheck,
                          blobsPath := bp }, libs)
    | some (.str "exit") =>
      let exitDisp := match get? m "dispatches" with
        | some (.num n) => if n.exponent == 0 && n.mantissa ≥ 0 then some n.mantissa.toNat else none
        | _ => none
      let unrec := match get? m "unsupported" with
        | some (.arr xs) => xs.foldl (init := md.unrecorded) fun acc v => match v with
            | .str s => if isUnrecordedFeature s && !acc.contains s then acc.push s else acc
            | _ => acc
        | _ => md.unrecorded
      return ({ md with exits := md.exits.insert image exitDisp,
                          exited := md.exited.insert image,
                          unrecorded := unrec }, libs)
    | some (.str "exec") =>
      let exitDisp := match get? m "dispatches" with
        | some (.num n) => if n.exponent == 0 && n.mantissa ≥ 0 then some n.mantissa.toNat else none
        | _ => none
      return ({ md with exits := md.exits.insert image exitDisp,
                          exited := md.exited.insert image,
                          execd := md.execd.insert image }, libs)
    | some (.str "exec-failed") =>
      return ({ md with exited := md.exited.erase image,
                          exits := md.exits.erase image }, libs)
    | some (.str "crashed") =>
      let sig := match get? m "signal" with
        | some (.str s) => if s.isEmpty then "signal" else s
        | _ => "signal"
      let exitDisp := match get? m "dispatches" with
        | some (.num n) => if n.exponent == 0 && n.mantissa ≥ 0 then some n.mantissa.toNat else none
        | _ => none
      return ({ md with crashed := md.crashed.insert image sig,
                          exits := md.exits.insert image exitDisp }, libs)
    | some (.str "note") =>
      match get? m "what" with
      | some (.str "write-failed") =>
        let f := match get? m "file" with | some (.str s) => s | _ => "unknown"
        let idx := match get? m "seq", get? m "n" with
          | some (.num n), _ => if n.exponent == 0 && n.mantissa ≥ 0 then some n.mantissa.toNat else none
          | _, some (.num n) => if n.exponent == 0 && n.mantissa ≥ 0 then some n.mantissa.toNat else none
          | _, _ => none
        return ({ md with writeFailed := md.writeFailed.push (f, image, idx) }, libs)
      | some (.str "late-load") =>
        let lateLoad := if md.lateLoad.contains image.1 then md.lateLoad else md.lateLoad.push image.1
        return ({ md with lateLoad }, libs)
      | _ => return (md, libs)
    | some (.str "cb-checked") =>
      match get? m "cb" with
      | some (.num cb) =>
        if cb.exponent == 0 && cb.mantissa > 0 then
          return ({ md with cbChecked := md.cbChecked.insert (image.1, image.2, cb.mantissa.toNat) }, libs)
        else return (md, libs)
      | _ => return (md, libs)
    | some (.str "invalid") =>
      match get? m "seq", get? m "buffer" with
      | some (.num s), some (.str b) =>
        if s.exponent == 0 && s.mantissa ≥ 0 then
          return ({ md with invalid := md.invalid.insert (image.1, image.2, s.mantissa.toNat, b) }, libs)
        else return (md, libs)
      | _, _ => return (md, libs)
    | some (.str "table-changed") =>
      match get? m "seq", get? m "table" with
      | some (.num s), some (.num t) =>
        if s.exponent == 0 && s.mantissa ≥ 0 && t.exponent == 0 && t.mantissa ≥ 0 then
          let k := (image.1, image.2, s.mantissa.toNat, t.mantissa.toNat)
          return ({ md with tableChanged := md.tableChanged.insert k }, libs)
        else return (md, libs)
      | _, _ => return (md, libs)
    | some (.str "extent") =>
      -- `airlean/record/reader.py` `_read_meta`: a bad extent line is corruption
      let e ← lift (do
        let n k := match get? m k with | some v => asNat w k v | none => throw s!"{w}: bad extent line"
        let some (.str b) := get? m "buffer" | throw s!"{w}: bad extent line"
        return (b, ← n "seq_lo", ← n "seq_hi", ← n "nbytes") : Except String _)
      let k := (image.1, image.2, e.1)
      return ({ md with extents := md.extents.alter k fun l => some ((l.getD #[]).push e.2) }, libs)
    | some (.str "library") =>
      let k := ((get? m "path").getD .null |>.compress, (get? m "sha256").getD .null |>.compress)
      if libs.contains k then return (md, libs)
      checkLibrary m p notes (some rec)
      return (md, libs.insert k)
    | some (.str "mark") =>
      match get? m "label" with
      | some (.str l) =>
        if !l.startsWith ARGS_MARK then return (md, libs)
        let r := match Json.parse (l.drop ARGS_MARK.length).toString with
          | .ok r@(.obj _) => r
          | _ => Json.mkObj []
        let seq := match get? m "seq" with
          | some (.num n) => if n.exponent == 0 && n.mantissa ≥ 0 then n.mantissa.toNat else 0
          | _ => 0
        return ({ md with marks := md.marks.push (image, seq, r) }, libs)
      | _ => return (md, libs)
    | _ => return (md, libs)
  return { md with calls := kernelCalls (md.marks.filter fun (i, _) => md.starts.getD i 0 ≤ 1) }

/-! ## Snapshot bytes -/

/-- Where the bytes of a snapshot are: decoded already (base64 in a dispatch line), bytes
`[lo, lo + n)` of a blob store record, or of the base64 `data` of the GPU line at byte `at`. -/
inductive Src where
  | bytes (b : ByteArray)
  | blob (id : String) (lo n : Nat)
  | gpuLine (ofs lo n : Nat)

def Src.size : Src → Nat
  | .bytes b => b.size
  | .blob _ _ n | .gpuLine _ _ n => n

/-- Bytes `[lo, lo + n)` of these, cut at their end (`airlean/record/reader.py` `sub`). -/
def Src.sub (s : Src) (lo n : Nat) : Src :=
  match s with
  | .bytes b => .bytes (b.extract lo (lo + n))
  | .blob id lo' n' => .blob id (lo' + lo) (min n (n' - lo))
  | .gpuLine ofs lo' n' => .gpuLine ofs (lo' + lo) (min n (n' - lo))

/-- A copy of MTLBuffer `buffer` bytes `[start, start + src.size)` made on the GPU right before
its dispatch; `unordered`: dispatches that may have run in between. -/
structure Copy where
  buffer : String
  start : Nat
  src : Src
  unordered : Array Int

structure Binding where
  index : Int
  length : Nat
  offset : Nat := 0
  bufferId : String := ""
  allocLength : Option Nat := none
  logicalLength : Option Int := none
  gpuAddress : Option Nat := none
  valid : Bool := false
  data : Option Src := none
  before : Option Src := none
  snapGpu : Bool := false
  unordered : Option (Array Int) := none
  /-- How a resource was made resident for the launch (`use`, `bound`, `heap`, `set`, `none`). -/
  resident : Option String := none
  /-- `[start, end)` bytes of the MTLBuffer that hold the tensor bound here, and where that came
  from (`BufferBinding.extent`, `extent_src`). -/
  extent : Option (Int × Int) := none
  extentSrc : Option String := none

/-- A GPU address the host stored in memory (`pointer_fixups`): 8 bytes at `offset` of the
`setBytes` data (`inBytes`), the visible bytes of buffer `index`, or resource buffer `buffer`
(`inResource`), pointing `targetOffset` bytes into MTLBuffer `target`. -/
structure Fixup where
  inBytes : Bool
  inResource : Bool := false
  index : Int := 0
  buffer : String := ""
  offset : Int
  target : String
  targetOffset : Int

structure Dispatch where
  pid : Nat
  epoch : Nat
  seq : Nat
  kernel : String
  libraryKind : String
  libraryPath : Option String
  source : Option String
  dispatchKind : String
  grid : Array Nat
  tpt : Array Nat
  commandBuffer : Nat
  origin : String
  buffers : Array Binding
  resources : Array Binding
  bytesArgs : Array (Int × ByteArray)
  /-- Optional `attribute_stride` per `bytesArgs` entry (aligned by index). -/
  bytesArgStrides : Array (Option Nat) := #[]
  /-- `target` buffer ids of the pointer fixups. -/
  fixupTargets : Array String
  /-- Every pointer fixup; `none` for one the reader cannot read (`Dispatch.pointer_fixups` keeps
  it, the interpreter skips it). -/
  fixups : Array (Option Fixup) := #[]
  /-- Indices bound with `setBuffer:nil` (`Dispatch.nil_buffers`): the kernel sees a null pointer. -/
  nilBuffers : Array Int := #[]
  /-- `indirect_args`: buffer, offset and length (12, or 24 for a Metal 4
  `dispatchThreadsWithIndirectBuffer:`, "len"). -/
  indirectArgs : Option (String × Nat × Nat)
  /-- The buffer indices of the visible function tables (format 2.1 `function_tables`), when
  there are some and every one has a natural index. -/
  tables : Option (Array Nat) := none

def Dispatch.key (d : Dispatch) : Nat × Nat × Nat := (d.pid, d.epoch, d.seq)

def Dispatch.buffer? (d : Dispatch) (i : Int) : Option Binding := d.buffers.find? (·.index == i)

/-- The resources a stored pointer points into (`Dispatch.pointer_targets`). -/
def Dispatch.pointerTargets (d : Dispatch) : Array Binding :=
  d.resources.filter (d.fixupTargets.contains ·.bufferId)

def Dispatch.threadgroupsPerGrid (d : Dispatch) : Array Nat :=
  if d.dispatchKind == "threadgroups" then d.grid
  else (d.grid.zip d.tpt).map fun (g, t) => if t == 0 then 0 else (g + t - 1) / t

def Dispatch.threadsPerGrid (d : Dispatch) : Array Nat :=
  if d.dispatchKind == "threads" then d.grid else (d.grid.zip d.tpt).map fun (g, t) => g * t

/-- The pid a dispatch line without one takes from its origin (`rec:pid=N`). -/
def pidOfOrigin (origin : String) : Nat :=
  match (origin.splitOn " ").find? (·.startsWith "rec:pid=") with
  | some w => ((w.drop 8).toString.toNat?).getD 0
  | none => 0

def blobId (w : String) : Json → Except String String
  | .str s =>
    let hexChar (c : Char) : Bool := c.isDigit || ('a' ≤ c.toLower && c.toLower ≤ 'f')
    if s.length == 32 && s.toList.all hexChar then pure s.toLower
    else throw s!"{w}: not a blob id: {s}"
  | v => throw s!"{w}: not a blob id: {v.compress}"

def b64Field (w k : String) : Json → Except String (Option Src)
  | .null => pure none
  | .str s => match Codec.base64 s with
    | .ok b => pure (some (.bytes b))
    | .error _ => throw s!"{w}: a snapshot is not base64"
  | _ => throw s!"{w}: {k} is not base64"

def parseBinding (w : String) (hasStore : Bool) (b : Json) : Except String Binding := do
  let .obj _ := b | throw s!"{w}: a binding is not an object"
  let req k := match get? b k with | some v => pure v | none => throw s!"{w}: a binding has no {k}"
  let index ← asInt w "index" (← req "index")
  let length ← asNat w "length" (← req "length")
  let offset ← natD w b "offset" 0
  let mut x : Binding := {
    index, length, offset,
    bufferId := ← strD w b "buffer_id" "",
    allocLength := ← optNat w b "alloc_length",
    logicalLength := ← match get? b "logical_length" with
      | none | some .null => pure none | some v => some <$> asInt w "logical_length" v,
    gpuAddress := ← optNat w b "gpu_address",
    valid := ← match get? b "data_valid" with
      | none => pure false | some (.bool v) => pure v | some _ => throw s!"{w}: data_valid is not a bool",
    data := ← b64Field w "data" ((get? b "data").getD .null),
    before := ← b64Field w "data_before" ((get? b "data_before").getD .null),
    snapGpu := get? b "snap" == some (.str "gpu"),
    unordered := ← match get? b "unordered" with
      | none => pure none
      | some v => do some <$> ((← v.getArr?).mapM (asInt w "unordered")),
    resident := match get? b "resident" with | some (.str r) => some r | _ => none,
    extent := ← match get? b "extent" with
      | none | some .null => pure none
      | some (.arr #[lo, hi]) => do pure (some (← asInt w "extent" lo, ← asInt w "extent" hi))
      | some _ => throw s!"{w}: extent is not [start, end]",
    extentSrc := ← optStr w b "extent_src" }
  if let some r := get? b "blob" then
    unless hasStore do throw s!"{w}: a snapshot is in the blob store, which is missing"
    let rq k := match get? r k with | some v => asNat w s!"blob {k}" v | none => throw s!"{w}: blob has no {k}"
    let start ← rq "start"
    let n ← rq "len"
    let id ← blobId w ((get? r "id").getD .null)
    unless start ≤ offset && offset ≤ start + n do throw s!"{w}: bad blob reference {r.compress}"
    let src := Src.blob id 0 (start + n)
    x := { x with data := some (src.sub (offset - start) (min length (start + n - offset))),
                  before := if start == 0 && offset > 0 then some (src.sub 0 offset) else none }
  return x

/-- The dispatch of a recorder line (`Dispatch.from_json` and `airlean/record/reader.py` `_dispatch`), its
source read from the blob store, without validity or GPU copies yet. -/
def parseDispatch (w : String) (store : Option Store) (o : Json) : IO Dispatch := do
  let src ← match get? o "source_blob" with
    | none => lift (optStr w o "source")
    | some v => do
      let id ← lift (blobId w v)
      let some s := store | corrupt s!"{w}: the source is in the blob store, which is missing"
      let bytes ← s.read id 0 (← s.size id)
      match String.fromUTF8? bytes with
      | some t => pure (some t)
      | none => corrupt s!"{w}: the source is not UTF-8"
  lift do
    let origin ← strD w o "origin" ""
    let kernel ← match get? o "kernel" with
      | some v => asStr w "kernel" v | none => throw s!"{w}: not a dispatch: no kernel"
    let nats k := do (← arrD w o k).mapM (asNat w k)
    let bind k := do (← arrD w o k).mapM (parseBinding w store.isSome)
    let bytesPairs ← (← arrD w o "bytes_args").mapM fun b => do
      let i ← asInt w "bytes_args index" ((get? b "index").getD .null)
      let some d ← b64Field w "bytes_args data" ((get? b "data").getD .null)
        | throw s!"{w}: bytes_args data is null"
      let stride ← optNat w b "attribute_stride"
      match d with
      | .bytes x => pure ((i, x), stride)
      | _ => pure ((i, .empty), stride)
    let bytesArgs := bytesPairs.map (·.1)
    let bytesArgStrides := bytesPairs.map (·.2)
    let targets := (← arrD w o "pointer_fixups").filterMap fun f =>
      match get? f "target" with | some (.str t) => some t | _ => none
    let fixups := (← arrD w o "pointer_fixups").map fun f => do
      let int k := (get? f k).bind fun | .num n => if n.exponent == 0 then some n.mantissa else none | _ => none
      let .str t ← get? f "target" | none
      let .str i ← get? f "in" | none
      if i == "resource" then
        let .str buf ← get? f "buffer" | none
        pure ({ inBytes := false, inResource := true, buffer := buf,
                offset := ← int "offset", target := t, targetOffset := ← int "target_offset" } : Fixup)
      else if i == "bytes" || i == "buffer" then
        pure ({ inBytes := i == "bytes", inResource := false, index := ← int "index",
                offset := ← int "offset", target := t, targetOffset := ← int "target_offset" } : Fixup)
      else none
    let indirect := match get? o "indirect_args" with
      | some a@(.obj _) => match get? a "buffer", get? a "offset", get? a "len" with
        | some (.str b), some (.num n), none => if n.exponent == 0 && n.mantissa ≥ 0 then some (b, n.mantissa.toNat, 12) else none
        | some (.str b), some (.num n), some (.num 12) => if n.exponent == 0 && n.mantissa ≥ 0 then some (b, n.mantissa.toNat, 12) else none
        | some (.str b), some (.num n), some (.num 24) => if n.exponent == 0 && n.mantissa ≥ 0 then some (b, n.mantissa.toNat, 24) else none
        | _, _, _ => none
      | _ => none
    let tables := match get? o "function_tables" with
      | some (.arr ts) => if ts.isEmpty then none else ts.mapM fun t => match get? t "index" with
        | some (.num n) => if n.exponent == 0 && n.mantissa ≥ 0 then some n.mantissa.toNat else none
        | _ => none
      | _ => none
    return {
      pid := ← natD w o "pid" (pidOfOrigin origin), epoch := ← natD w o "epoch" 0, seq := ← natD w o "seq" 0,
      kernel, origin, source := src,
      libraryKind := ← strD w o "library_kind" "unknown",
      libraryPath := ← optStr w o "library_path",
      dispatchKind := ← strD w o "dispatch_kind" "threadgroups",
      grid := ← if (get? o "grid").isSome then nats "grid" else pure #[1, 1, 1],
      tpt := ← if (get? o "threads_per_threadgroup").isSome then nats "threads_per_threadgroup" else pure #[1, 1, 1],
      commandBuffer := ← natD w o "command_buffer" 0,
      buffers := ← bind "buffers", resources := ← bind "resources",
      bytesArgs, bytesArgStrides, fixupTargets := targets, fixups, indirectArgs := indirect, tables,
      nilBuffers := ← (← arrD w o "nil_buffers").mapM (asInt w "nil_buffers") }

/-! ## Validity and GPU copies -/

/-- Snapshot validity (`airlean/record/reader.py` `apply_validity`); `fmt`: the line was written by the recorder. -/
def applyValidity (m : Meta) (fmt : Bool) (d : Dispatch) : Dispatch :=
  let image := (d.pid, d.epoch)
  let uncommitted :=
    m.commitRecheck.contains image && d.commandBuffer != 0 &&
    !m.cbChecked.contains (d.pid, d.epoch, d.commandBuffer)
  let icbChanged := m.checked.contains image && m.invalid.contains (d.pid, d.epoch, d.seq, "*icb*")
  let d := if m.checked.contains image && m.invalid.contains (d.pid, d.epoch, d.seq, "*indirect*") then
    { d with dispatchKind := "indirect", grid := #[0, 0, 0],
             origin := if d.origin.isEmpty then "indirect(changed-before-commit)"
                       else d.origin ++ " indirect(changed-before-commit)" }
  else d
  let d := if icbChanged then
    { d with origin := if d.origin.isEmpty then "icb(changed-before-commit)"
                       else d.origin ++ " icb(changed-before-commit)" }
  else d
  let inexact (b : Binding) : Bool :=
    if uncommitted || icbChanged then true
    else if m.checked.contains image then m.invalid.contains (d.pid, d.epoch, d.seq, b.bufferId)
    else m.starts.contains image || fmt
  let f (b : Binding) := if inexact b then { b with valid := false } else b
  { d with buffers := d.buffers.map f, resources := d.resources.map f }

/-- The recorded visible function tables are taken (`airlean/record/reader.py` `apply_function_tables`): in an
image that requires snapshot validity, with no `table-changed` line for one of them, the origin
word `function-table(unsupported)` becomes `function-table`. -/
def applyTables (m : Meta) (d : Dispatch) : Dispatch :=
  match d.tables with
  | some ts =>
    if m.checked.contains (d.pid, d.epoch) && !ts.any (fun t => m.tableChanged.contains (d.pid, d.epoch, d.seq, t)) then
      { d with origin := d.origin.replace "function-table(unsupported)" "function-table" }
    else d
  | none => d

/-- Give binding `b` the GPU copy of bytes `[start, ...)` of its MTLBuffer (`airlean/record/reader.py` `_overlay`);
none when the copy does not touch `b` (including a 0-byte right-edge touch for non-empty `b`). -/
def overlay (b : Binding) (c : Copy) : Option Binding :=
  if b.offset < c.start then none
  else
    let k := b.offset - c.start
    if k > c.src.size || (b.length > 0 && k == c.src.size) then none
    else
      some { b with data := some (c.src.sub k b.length),
                    before := if c.start == 0 && k > 0 then some (c.src.sub 0 k) else none,
                    valid := c.unordered.isEmpty,
                    unordered := if c.unordered.isEmpty then none else some c.unordered }

def copyCovers (b : Binding) (c : Copy) : Option Nat :=
  if b.offset < c.start then none
  else
    let k := b.offset - c.start
    if k > c.src.size || (b.length > 0 && k == c.src.size) then none
    else some (min b.length (c.src.size - k))

/-- Pure per-binding GPU snapshot overlay pass of `applyGpu`. -/
def applyGpuBindings (marked : Binding → Bool) (indirectSpec : Option (String × Nat × Nat))
    (copies : Array Copy) (bs : Array Binding) : Array Binding :=
  bs.map fun b =>
    if !marked b then b
    else
      let touching : Array (Copy × Nat) := copies.filterMap fun c =>
        if c.buffer == b.bufferId then (copyCovers b c).map (c, ·) else none
      let maxCov : Nat := touching.foldl (fun acc (_, cov) => max acc cov) 0
      (touching.foldl (fun (acc : Option Nat × Binding) (x : Copy × Nat) =>
        let (c, cov) := x
        let isIa := match indirectSpec with
          | some (buf, off, n) => c.buffer == buf && c.start == off && c.src.size == n
          | none => false
        if isIa && maxCov > cov then acc
        else if acc.1.all (· < c.start) then
          match overlay b c with
          | some nb => (some c.start, nb)
          | none => acc
        else acc) (none, b)).2

/-- `airlean/record/reader.py` `apply_gpu_snapshots` for one dispatch and its copies in GPU-file order; `read`
gives the bytes of a copy (for an indirect grid). -/
def applyGpu (m : Meta) (read : Src → IO ByteArray) (copies : Array Copy) (d : Dispatch) : IO Dispatch := do
  let image := (d.pid, d.epoch)
  let uncommitted :=
    m.commitRecheck.contains image && d.commandBuffer != 0 &&
    !m.cbChecked.contains (d.pid, d.epoch, d.commandBuffer)
  let icbChanged := m.checked.contains image && m.invalid.contains (d.pid, d.epoch, d.seq, "*icb*")
  let marked (b : Binding) := m.checked.contains image && !uncommitted && !icbChanged && b.snapGpu &&
    !m.invalid.contains (d.pid, d.epoch, d.seq, b.bufferId)
  let indirectSpec :=
    if d.dispatchKind == "indirect" && m.checked.contains image && !uncommitted && !icbChanged then
      d.indirectArgs
    else none
  let mut d := d
  if let some (buf, off, n) := indirectSpec then
    for c in copies do
      if c.buffer == buf && c.start == off && c.src.size == n && c.unordered.isEmpty then
        let g ← read c.src
        if g.size != n then
          corrupt s!"indirect_args GPU copy holds {g.size} bytes, not {n}"
        d := { d with grid := #[Codec.le32 g 0, Codec.le32 g 4, Codec.le32 g 8],
                      tpt := if n == 24 then #[Codec.le32 g 12, Codec.le32 g 16, Codec.le32 g 20] else d.tpt,
                      dispatchKind := if n == 24 then "threads" else "threadgroups",
                      origin := d.origin.replace "indirect(unresolved)" "indirect(resolved-on-gpu)" }
  let apply := applyGpuBindings marked indirectSpec copies
  return { d with buffers := apply d.buffers, resources := apply d.resources }

/-! ## Indirect command buffer calls whose range the GPU wrote (format 2.3)

`airlean/record/reader.py` (`icb_ranges`, `icb_ran`, `icb_event_kept`): the commands of such a call are recorded
as candidates (`icb_range_pending` {call, cmd} on their dispatch lines, `icb_pending` [lo, hi) on
their events), and a `gpu.jsonl` line with `icb_call` holds the GPU copy of the range (location,
length as uint32). A candidate is kept only when that copy is usable (its command buffer
completed, nothing ran unordered with it, the range lies within the buffer's `count` commands)
and its range holds the command; a barrier event of such a call is kept unless the range is
known and misses it. -/

/-- (pid, epoch, call) → the commands `[lo, hi)` the call ran (none: not known). -/
abbrev IcbRanges := HashMap (Nat × Nat × Nat) (Option (Nat × Nat))

/-- Full metadata of an `executeCommandsInBuffer` call whose range the GPU wrote (`reader.IcbRange`). -/
structure IcbCall where
  range : Option (Nat × Nat)
  why : String
  cmds : Array (Nat × Nat)
  unseen : Array (Nat × Nat)
  deriving Inhabited

/-- The `icb_call` lines of `REC.gpu.jsonl` (`airlean/record/reader.py` `icb_ranges`), the keys of
commands recorded for them that did not run (`IcbRange.gone`), and full `IcbCall` metadata;
`store`: the recording's blob store if open (else opened via `<rec>.blobs` or meta `blobs_path`). -/
def readIcbCallDetails (rec : String) (store : Option Store) (notes : IO.Ref (Array String)) :
    IO (IcbRanges × HashSet (Nat × Nat × Nat) × HashMap (Nat × Nat × Nat) IcbCall) := do
  let p := rec ++ ".gpu.jsonl"
  if !(← System.FilePath.pathExists p) then return ({}, {}, {})
  let (out, gone, details, _) ← forLines p notes
      (({} : IcbRanges), ({} : HashSet (Nat × Nat × Nat)), ({} : HashMap (Nat × Nat × Nat) IcbCall), store)
      fun (acc, gone, det, st) no _ _ g => do
    if (get? g "icb_call").isNone then return (acc, gone, det, st)
    let w := s!"{p}:{no}"
    let bad {α} : IO α := corrupt s!"{w}: not the range copy of an indirect command buffer call"
    let nat k := asNat w k ((get? g k).getD .null)
    let run (r : Json) : Except String (Nat × Nat) := do
      let .arr #[a, b] := r | throw "run"
      let lo ← asNat w "unseen" a
      let hi ← asNat w "unseen" b
      if lo ≥ hi then throw "run"
      return (lo, hi)
    let cmd (c : Json) : Except String (Nat × Nat) := do
      let .arr #[i, q] := c | throw "cmds"
      return (← asNat w "cmds" i, ← asNat w "cmds" q)
    let fields : Except String _ := do
      let call ← nat "icb_call"
      let count ← nat "count"
      let _ ← nat "start"
      let _ ← asStr w "buffer" ((get? g "buffer").getD .null)
      let image ← imageOf w g
      let .arr us := (get? g "unseen").getD .null | throw "unseen"
      let unseen ← us.mapM run
      let .arr cs := (get? g "cmds").getD .null | throw "cmds"
      let cmds ← cs.mapM cmd
      let unordered ← (← arrD w g "unordered").mapM (asInt w "unordered")
      let blob ← match get? g "blob" with
        | none | some .null => pure none
        | some v => pure (some (← blobId w v, ← nat "len"))
      return (call, count, image, unordered, blob, cmds, unseen)
    let .ok (call, count, image, unordered, blob, cmds, unseen) := fields | bad
    let key := (image.1, image.2, call)
    if acc.contains key then corrupt s!"{w}: a second range copy of call {call}"
    match blob with
    | some (id, 8) =>
      if get? g "status" != some (.num 4) then
        let why := "the GPU copy of its range is missing (its command buffer did not complete)"
        return (acc.insert key none, gone, det.insert key { range := none, why, cmds, unseen }, st)
      if !unordered.isEmpty then
        let why := "dispatches that ran unordered with the GPU copy of its range may have changed it"
        return (acc.insert key none, gone, det.insert key { range := none, why, cmds, unseen }, st)
      let s ← match st with
        | some s => pure s
        | none =>
          let sp ← readBlobsPath rec notes
          match ← openSharedStore rec sp notes with
          | some s => pure s
          | none => corrupt s!"the range copy of call {call} is in the blob store, which is missing"
      let b ← s.read id 0 8
      let lo := Codec.le32 b 0
      let hi := lo + Codec.le32 b 4
      if hi > count then
        let why := s!"its range [{lo}, {hi}) is past the {count} commands of the buffer"
        return (acc.insert key none, gone, det.insert key { range := none, why, cmds, unseen }, some s)
      let gone := cmds.foldl (fun gs (i, q) => if lo ≤ i && i < hi then gs else gs.insert (image.1, image.2, q)) gone
      return (acc.insert key (some (lo, hi)), gone,
              det.insert key { range := some (lo, hi), why := "", cmds, unseen }, some s)
    | _ =>
      let why := "the GPU copy of its range is missing (its command buffer did not complete)"
      return (acc.insert key none, gone, det.insert key { range := none, why, cmds, unseen }, st)
  return (out, gone, details)

/-- The `icb_call` lines of `REC.gpu.jsonl` (`airlean/record/reader.py` `icb_ranges`), and the keys of
commands recorded for them that did not run (`IcbRange.gone`). -/
def readIcbCalls (rec : String) (store : Option Store) (notes : IO.Ref (Array String)) :
    IO (IcbRanges × HashSet (Nat × Nat × Nat)) := do
  let (out, gone, _) ← readIcbCallDetails rec store notes
  return (out, gone)

def readIcbRanges (rec : String) (store : Option Store) (notes : IO.Ref (Array String)) : IO IcbRanges :=
  (·.1) <$> readIcbCalls rec store notes

/-- Whether dispatch line `o` ran (`airlean/record/reader.py` `ran`): not a candidate, or a candidate whose call's
range holds it. -/
def icbRan (ranges : IcbRanges) (w : String) (o : Json) : Except String Bool := do
  match get? o "icb_range_pending" with
  | none | some .null => pure true
  | some p =>
    let bad : Except String Bool := throw s!"{w}: icb_range_pending {p.compress}"
    let (some c, some i) := (get? p "call", get? p "cmd") | bad
    let (.ok call, .ok cmd) := (asNat w "call" c, asNat w "cmd" i) | bad
    let origin ← strD w o "origin" ""
    let key := (← natD w o "pid" (pidOfOrigin origin), ← natD w o "epoch" 0, call)
    match ranges.getD key none with
    | some (lo, hi) => pure (lo ≤ cmd && cmd < hi)
    | none => pure false

/-- Whether event `e` is kept (`airlean/record/reader.py` `icb_event_kept`). -/
def icbEventKept (ranges : IcbRanges) (w : String) (e : Json) : Except String Bool := do
  match get? e "icb_pending" with
  | none | some .null => pure true
  | some p =>
    let bad {α} : Except String α := throw s!"{w}: icb_pending {p.compress}"
    let .arr #[a, b] := p | bad
    let (.ok lo, .ok hi) := (asNat w "icb_pending" a, asNat w "icb_pending" b) | bad
    if lo ≥ hi then bad
    let .ok call := asNat w "icb_call" ((get? e "icb_call").getD .null) | bad
    let key := (← natD w e "pid" 0, ← natD w e "epoch" 0, call)
    match ranges.getD key none with
    | none => pure (get? e "ev" != some (.str "dispatch"))
    | some (rl, rh) => pure (rl < rh && lo < rh && rl < hi)

/-! ## Reading a recording -/

structure Recording where
  path : String
  md : Meta
  store : Option Store
  /-- Usable GPU copies by dispatch key, in file order. -/
  copies : HashMap (Nat × Nat × Nat) (Array Copy)
  gpu : Option Reader
  notes : IO.Ref (Array String)
  /-- `countLaunches`, once a custom kernel's launch needs it. -/
  launches : IO.Ref (Option Launches)
  /-- The calls whose range the GPU wrote (`readIcbRanges`). -/
  ranges : IcbRanges := {}
  /-- Full ICB call range metadata (`readIcbCallDetails`), used by `Recording.gaps`. -/
  icbCalls : HashMap (Nat × Nat × Nat) IcbCall := {}

/-- The usable copies of `REC.gpu.jsonl` (`airlean/record/reader.py` `gpu_snapshot_lines`, `_gpu_copy`). -/
def readCopies (rec : String) (store : Option Store) (notes : IO.Ref (Array String)) :
    IO (HashMap (Nat × Nat × Nat) (Array Copy)) := do
  let p := rec ++ ".gpu.jsonl"
  if !(← System.FilePath.pathExists p) then return {}
  forLines p notes {} fun acc no ofs _ g => do
    let w := s!"{p}:{no}"
    let bad {α} : IO α := corrupt s!"{w}: not a GPU snapshot"
    let ok := (get? g "icb_call").isSome || (match get? g "seq" with | some (.num _) => true | _ => false) &&
      (match get? g "buffer" with | some (.str _) => true | _ => false) &&
      (match get? g "data" with | none | some .null | some (.str _) => true | _ => false)
    unless ok do bad
    if (get? g "icb_call").isSome then return acc   -- a call's range (`readIcbRanges`)
    let some (key, start, buffer) := (do
        let seq ← (asNat w "seq" ((get? g "seq").getD .null)).toOption
        let start ← (asNat w "start" ((get? g "start").getD .null)).toOption
        let (pid, epoch) ← (imageOf w g).toOption
        let buffer ← (asStr w "buffer" ((get? g "buffer").getD .null)).toOption
        return ((pid, epoch, seq), start, buffer)) | bad
    let blob ← match get? g "blob" with
      | none | some .null => pure none
      | some v => match blobId w v, get? g "len" with
        | .ok id, some l => match asNat w "len" l with
          | .ok n => pure (some (id, n))
          | .error _ => bad
        | _, _ => bad
    let unordered ← match get? g "unordered" with
      | none => pure #[]
      | some (.arr a) => match a.mapM (asInt w "unordered") with
        | .ok u => pure u
        | .error _ => bad
      | some _ => bad
    let data := get? g "data"
    let usable := get? g "status" == some (.num 4) &&
      ((match data with | some (.str _) => true | _ => false) || blob.isSome)
    if !usable then return acc
    let src ← match blob, data with
      | some (id, n), _ =>
        if store.isNone then
          corrupt s!"the GPU snapshot of seq {key.2.2} is in the blob store, which is missing"
        pure (Src.blob id 0 n)
      | none, some (.str s) => pure (Src.gpuLine ofs 0 (Codec.base64Len s))
      | _, _ => bad
    return acc.alter key fun l => some ((l.getD #[]).push { buffer, start, src, unordered })

/-- Bindings without an extent get the extent of the op result that occupied their MTLBuffer when
the dispatch was encoded ("torch-output", `airlean/record/reader.py` `attach_output_extents`); an image with two
start lines gets none. -/
def attachOutputExtents (m : Meta) (d : Dispatch) : Dispatch :=
  if m.extents.isEmpty || m.starts.getD (d.pid, d.epoch) 0 > 1 then d else
  { d with buffers := d.buffers.map fun b =>
      if b.extent.isSome then b else
      match (m.extents.get? (d.pid, d.epoch, b.bufferId)).bind (·.find? fun (lo, hi, nb) =>
          lo ≤ d.seq && d.seq < hi && b.allocLength.all (nb ≤ ·)) with
      | some (_, _, nb) => { b with extent := some (0, nb), extentSrc := some "torch-output" }
      | none => b }

/-! ## Extents of custom-kernel arrays

`tests/recording_ref.py` `attach_kernel_extents` (formerly Python's rule; `hazardcheck`
`kernel_extents` now gives these to Python, `Bounds/KernelExtent.lean`): a binding of an
`mx.fast.metal_kernel` launch gets the extent
of the array passed for its parameter ("kernel-arg"), `[offset, offset + nbytes)` of the
MTLBuffer, from the call marks of the pyhook (`airlean/record/pyhook/_airlean_mlx_kernels.py`). A launch of
`custom_kernel_NAME...` with grid G comes from a call of NAME with grid G made before it; MLX
evaluates lazily, so a parameter gets an extent only when every candidate call before the launch
gave it the same size, and only when the image recorded as many launches of NAME as calls. A
buffer also bound without an extent at an index the source names gets none. The source is
scanned as Python's regular expressions do (`_buffer_params`); a source in which a match may
depend on a character past ASCII gets no extents (Python's classes are Unicode ones there). -/

/-- Python's `\s` and `\w` on ASCII characters. -/
def pySpace (c : Char) : Bool := c == ' ' || ('\t' ≤ c && c ≤ '\r') || ('\x1c' ≤ c && c ≤ '\x1f')
def pyWord (c : Char) : Bool := c.isAlphanum || c == '_'

def skipWhile (s : Array Char) (p : Char → Bool) (j : Nat) : Nat := Id.run do
  let mut j := j
  while h : j < s.size do
    if p s[j] then j := j + 1 else break
  return j

/-- Is the character at `j` past ASCII? There Python's classes are Unicode ones (`\s`, `\w`,
`\d`), which this scan does not model: a match next to one is ambiguous. -/
def wide (s : Array Char) (j : Nat) : Bool := s[j]?.any (·.val ≥ 128)

/-- `buffer\s*\(\s*(\d+)` at `i`: the number and the position after its digits; `none`:
ambiguous (`wide`). -/
def bufferAt (s : Array Char) (i : Nat) : Option (Option (Nat × Nat)) :=
  if (s.extract i (i + 6)).toList != "buffer".toList then some none else
  let j := skipWhile s pySpace (i + 6)
  if wide s j then none else
  if s[j]? != some '(' then some none else
  let k := skipWhile s pySpace (j + 1)
  let e := skipWhile s Char.isDigit k
  if wide s e then none else
  if e == k then some none else
  some (some ((s.extract k e).foldl (fun n c => n * 10 + (c.toNat - '0'.toNat)) 0, e))

/-- `tests/recording_ref.py` `_buffer_params`: (name, index) of the `NAME [[buffer(i)]]` parameters, in order of
first appearance, without a name declared at two indices; none when a match is ambiguous. -/
def bufferParams (s : Array Char) : Option (Array (String × Nat)) := do
  let mut seen : Array (String × Nat) := #[]
  for i in [0:s.size] do
    if s[i]! != '[' || s[i + 1]? != some '[' then continue
    let j := skipWhile s pySpace (i + 2)
    if wide s j then none
    let some (idx, e) ← bufferAt s j | continue
    let e := skipWhile s pySpace e
    if wide s e then none
    if s[e]? != some ')' then continue
    let e := skipWhile s pySpace (e + 1)
    if wide s e then none
    if s[e]? != some ']' || s[e + 1]? != some ']' then continue
    let mut b := i
    while 0 < b && pySpace s[b - 1]! do b := b - 1
    let mut a := b
    while 0 < a && pyWord s[a - 1]! do a := a - 1
    if 0 < a && wide s (a - 1) then none
    if a < b then seen := seen.push (String.ofList (s.extract a b).toList, idx)
  let one := seen.filter fun (n, i) => seen.all fun (m, j) => m != n || j == i
  return one.foldl (fun acc x => if acc.any (·.1 == x.1) then acc else acc.push x) #[]

/-- The indices `buffer\s*\(\s*(\d+)` names anywhere in the source; none when ambiguous. -/
def namedIndices (s : Array Char) : Option (List Nat) :=
  (List.range s.size).filterMapM fun i => (bufferAt s i).map (·.map (·.1))

/-- Whether `kernel` can be a launch of custom kernel `name` (MLX appends a hash and types). -/
def ofKernel (kernel name : String) : Bool :=
  kernel == "custom_kernel_" ++ name || kernel.startsWith ("custom_kernel_" ++ name ++ "_")

/-- `tests/recording_ref.py` `attach_kernel_extents` for one dispatch; `launches` of the whole recording. -/
def attachKernelExtents (m : Meta) (launches : Launches) (d : Dispatch) : Dispatch := Id.run do
  let some cs := m.calls.get? (d.pid, d.epoch) | return d
  let src := d.source.getD ""
  if cs.isEmpty || src.isEmpty || !d.kernel.startsWith "custom_kernel_" then return d
  let names := (cs.filterMap (·.name)).filter (ofKernel d.kernel)
  if names.isEmpty then return d
  for nm in names do
    let calls := (cs.filter (·.name == some nm)).foldl (· + ·.seqs.size) 0
    let n := launches.fold (fun n (pid, ep, k) c =>
      if pid == d.pid && ep == d.epoch && ofKernel k nm then n + c else n) 0
    if calls != n then return d
  -- the sizes every candidate call agrees on; none: no candidate
  let mut agreed : Option (Option Sizes) := none
  for c in cs do
    if c.name.any (!ofKernel d.kernel ·) then continue
    let k := (c.seqs.filter (· ≤ d.seq)).size
    if 0 < k && c.grid.all (· == d.grid) then
      let a := c.agreed[k - 1]!
      agreed := some (match agreed with | some s => agree s a | none => a)
  let some (some sizes) := agreed | return d
  if sizes.isEmpty then return d
  let s := src.toList.toArray
  let some params := bufferParams s | return d
  let mut ext : Array (Int × Int × Int) := #[]
  for (p, i) in params do
    let some b := d.buffer? i | continue
    let some (_, nb) := sizes.find? (·.1 == p) | continue
    if nb > 0 && b.extent.isNone && b.offset + nb ≤ b.allocLength.getD 0 then
      ext := ext.push (i, b.offset, b.offset + nb)
  let some named := namedIndices s | return d
  let extOf (i : Int) := (ext.reverse.find? (·.1 == i)).map (·.2)
  let reach (o : Binding) : Bool := o.index ≥ 0 && named.contains o.index.toNat
  let set (b : Binding) : Binding :=
    match extOf b.index with
    | some e =>
      if d.buffers.all fun o => o.bufferId != b.bufferId || !reach o || (extOf o.index).isSome then
        { b with extent := some e, extentSrc := some "kernel-arg" }
      else b
    | none => b
  return { d with buffers := d.buffers.map set }

/-- Launches per (pid, epoch, kernel) of the lines of dispatch file `rec`. -/
def countLaunches (rec : String) (ranges : IcbRanges) : IO Launches := do
  let notes ← IO.mkRef #[]
  forLines rec notes {} fun acc no _ _ o => do
    let w := s!"{rec}:{no}"
    -- as Python's counting pass: a line it cannot read is counted, not refused
    if !((icbRan ranges w o).toOption.getD true) then return acc
    let origin := match get? o "origin" with | some (.str s) => s | _ => ""
    let k ← lift (do
      return (← natD w o "pid" (pidOfOrigin origin), ← natD w o "epoch" 0,
        ← match get? o "kernel" with
          | some v => asStr w "kernel" v | none => throw s!"{w}: not a dispatch: no kernel") : Except String _)
    return acc.alter k (some <| ·.getD 0 + 1)

/-- Open recording `rec`: its meta file (format and library checks), blob store and GPU index. -/
def Recording.open (rec : String) : IO Recording := do
  let notes ← IO.mkRef #[]
  let md ← readMeta rec notes
  let store ← openSharedStore rec md.blobsPath notes
  let (ranges, gone, icbCalls) ← readIcbCallDetails rec store notes
  -- commands that did not run ran unordered with no copy
  let copies := (← readCopies rec store notes).map fun (p, e, _) cs => if gone.isEmpty then cs else
    cs.map fun c => { c with unordered := c.unordered.filter fun q => q < 0 || !gone.contains (p, e, q.toNat) }
  let gp := rec ++ ".gpu.jsonl"
  let gpu ← if ← System.FilePath.pathExists gp then some <$> Reader.open gp else pure none
  return { path := rec, md, store, copies, gpu, notes, launches := ← IO.mkRef none, ranges, icbCalls }

/-- The bytes a `Src` names. -/
def Recording.bytes (r : Recording) : Src → IO ByteArray
  | .bytes b => pure b
  | .blob id lo n => match r.store with
    | some s => s.read id lo n
    | none => corrupt s!"{r.path}: a snapshot is in the blob store, which is missing"
  | .gpuLine ofs lo n => do
    let some g := r.gpu | corrupt s!"{r.path}.gpu.jsonl is missing"
    g.seek ofs
    let line ← g.line
    let w := s!"{r.path}.gpu.jsonl (byte {ofs})"
    let j ← lift (parseLine line |>.mapError (s!"cannot read a snapshot of {w}: " ++ ·))
    let raw ← match get? j "data" with
      | some (.str s) => lift (Codec.base64 s |>.mapError fun _ => s!"{w}: a snapshot is not base64")
      | _ => corrupt s!"{w}: a GPU snapshot line has no base64 data"
    if lo + n > raw.size then
      corrupt s!"{w}: GPU snapshot holds {raw.size} bytes, shorter than expected {lo + n}"
    return raw.extract lo (lo + n)

/-- The dispatch of a dispatch-file line, as `airlean/record/reader.py` `iter_dispatches` gives it (validity and
GPU copies applied). -/
def Recording.dispatch (r : Recording) (w : String) (o : Json) : IO Dispatch := do
  let fmt := (get? o "fmt").isSome
  if let some v := get? o "fmt" then checkFormat (Json.mkObj [("format_version", v)]) w
  let d ← parseDispatch w r.store o
  let d := applyTables r.md (applyValidity r.md fmt d)
  let d ← applyGpu r.md r.bytes ((r.copies.get? d.key).getD #[]) d
  let d ← if r.md.calls.isEmpty || !d.kernel.startsWith "custom_kernel_" then pure d else do
    let n ← match ← r.launches.get with
      | some n => pure n
      | none => do let n ← countLaunches r.path r.ranges; r.launches.set (some n); pure n
    pure (attachKernelExtents r.md n d)
  return attachOutputExtents r.md d

/-- Fold `f` over (byte offset, raw line, dispatch) of every dispatch line, in file order; an
indirect command not known to have run (`icbRan`) is left out. -/
def Recording.forDispatches {σ} (r : Recording) (init : σ)
    (f : σ → Nat → ByteArray → Dispatch → IO σ) : IO σ :=
  forLines r.path r.notes init fun acc no ofs raw o => do
    let w := s!"{r.path}:{no}"
    if !(← lift (icbRan r.ranges w o)) then return acc
    f acc ofs raw (← r.dispatch w o)

/-- The raw line at byte `at` of the dispatch file and its dispatch. -/
def Recording.dispatchAt (r : Recording) (ofs : Nat) : IO (ByteArray × Dispatch) := do
  let rd ← Reader.open r.path
  rd.seek ofs
  let raw ← rd.line
  let w := s!"{r.path} (byte {ofs})"
  let o ← lift (parseLine raw |>.mapError (s!"{w}: " ++ ·))
  if !(← lift (icbRan r.ranges w o)) then
    throw (IO.userError s!"{w}: an indirect command not known to have run (its call's range was written by the GPU)")
  return (raw, ← r.dispatch w o)

/-- Fold `f` over the lines of `REC.events.jsonl` (none when missing): the ordering trace of
`airlean/hazard/`. Each event keeps its JSON object; `ev`, `pid`, `epoch` and `n` name it. -/
def forEvents {σ} (rec : String) (notes : IO.Ref (Array String)) (init : σ) (f : σ → Json → IO σ) : IO σ := do
  let p := rec ++ ".events.jsonl"
  if !(← System.FilePath.pathExists p) then return init
  forLines p notes init fun acc _ _ _ e => f acc e

/-! ## Structured recording gaps metadata (`V05-meta`)

Collects structured incompleteness metadata (`Gap`) without hard-rejecting incomplete recordings
(preserving the exit-3 incomplete-recording contract). -/

/-- A structured recording gap or truncation record. -/
structure Gap where
  kind : String
  file : String := ""
  pid : Option Nat := none
  epoch : Option Nat := none
  runs : Array (Nat × Nat) := #[]
  count : Nat := 0
  detail : String := ""
  deriving Inhabited, BEq, Repr

def Gap.toJson (g : Gap) : Json :=
  let optN : Option Nat → Json | some n => (n : Json) | none => .null
  Json.mkObj [
    ("kind", .str g.kind),
    ("file", .str g.file),
    ("pid", optN g.pid),
    ("epoch", optN g.epoch),
    ("runs", .arr (g.runs.map fun (a, b) => .arr #[(a : Json), (b : Json)])),
    ("count", (g.count : Json)),
    ("detail", .str g.detail)]

/-- Missing `[a, b]` runs in a sorted list of sequence numbers (`missingSeqRuns`). -/
def missingSeqRunsAux : List Nat → Option Nat → List (Nat × Nat) → List (Nat × Nat)
  | [], _, acc => acc.reverse
  | v :: vs, nxt, acc =>
    let acc := match nxt with | some x => if v > x then (x, v - 1) :: acc else acc | none => acc
    missingSeqRunsAux vs (some (match nxt with | some x => max x (v + 1) | none => v + 1)) acc

/-- Missing inclusive `[a, b]` runs in sorted `seen`, optionally bounded by `[lo, hi)`. -/
def missingSeqRuns (seen : List Nat) (lo hi : Option Nat := none) : List (Nat × Nat) :=
  let base := missingSeqRunsAux seen lo []
  match hi with
  | none => base
  | some h =>
    let nxt := match seen.getLast?, lo with
      | some last, some l => some (max l (last + 1))
      | some last, none => some (last + 1)
      | none, some l => some l
      | none, none => none
    match nxt with
    | some x => if h > x then base ++ [(x, h - 1)] else base
    | none => base

private theorem missingSeqRunsAux_valid (seen : List Nat) (nxt : Option Nat) (acc : List (Nat × Nat))
    (hacc : ∀ p ∈ acc, p.1 ≤ p.2) :
    ∀ p ∈ missingSeqRunsAux seen nxt acc, p.1 ≤ p.2 := by
  induction seen generalizing nxt acc with
  | nil =>
    intro p hp
    simp only [missingSeqRunsAux, List.mem_reverse] at hp
    exact hacc p hp
  | cons v vs ih =>
    simp only [missingSeqRunsAux]
    apply ih
    intro p hp
    cases nxt with
    | none => exact hacc p hp
    | some x =>
      by_cases hvx : v > x
      · simp only [hvx, ↓reduceIte, List.mem_cons] at hp
        rcases hp with rfl | hp'
        · omega
        · exact hacc p hp'
      · simp only [hvx, ↓reduceIte] at hp
        exact hacc p hp

/-- Every inclusive run `(a, b)` returned by `missingSeqRuns` is non-empty (`a ≤ b`). -/
theorem missingSeqRuns_valid (seen : List Nat) (lo hi : Option Nat) :
    ∀ p ∈ missingSeqRuns seen lo hi, p.1 ≤ p.2 := by
  unfold missingSeqRuns
  have hbase := missingSeqRunsAux_valid seen lo [] (fun _ h => nomatch h)
  cases hi with
  | none => exact hbase
  | some h =>
    dsimp only
    cases seen.getLast? <;> cases lo <;> dsimp only
    · exact hbase
    · split
      · intro p hp
        rcases List.mem_append.mp hp with hp1 | hp2
        · exact hbase p hp1
        · simp only [List.mem_singleton] at hp2; subst hp2; omega
      · exact hbase
    · split
      · intro p hp
        rcases List.mem_append.mp hp with hp1 | hp2
        · exact hbase p hp1
        · simp only [List.mem_singleton] at hp2; subst hp2; omega
      · exact hbase
    · split
      · intro p hp
        rcases List.mem_append.mp hp with hp1 | hp2
        · exact hbase p hp1
        · simp only [List.mem_singleton] at hp2; subst hp2; omega
      · exact hbase

/-- Group a sorted list of natural numbers into inclusive `[a, b]` runs. -/
def runsOfSorted : List Nat → List (Nat × Nat)
  | [] => []
  | x :: xs => go x x xs []
where
  go (lo hi : Nat) : List Nat → List (Nat × Nat) → List (Nat × Nat)
    | [], acc => ((lo, hi) :: acc).reverse
    | v :: vs, acc =>
      if v ≤ hi + 1 then go lo (max hi v) vs acc
      else go v v vs ((lo, hi) :: acc)

private def sumRuns (rs : List (Nat × Nat)) : Nat :=
  rs.foldl (fun acc (a, b) => acc + (b + 1 - a)) 0

/-- Extract the file path prefix from a `"torn last"` note (`File.forLines` writes
`"{path}:{line}: torn last line dropped (...)"`; `Blobs.Store.open` writes
`"{path}: torn last blob record dropped (...)"`), falling back to `fallback`. -/
def tornNoteFile (note fallback : String) : String :=
  match note.splitOn ": torn last " with
  | head :: rest :: _ =>
    if head.isEmpty then fallback
    else if rest.startsWith "line dropped" then
      let parts := head.splitOn ":"
      match parts.getLast? with
      | some last =>
        if parts.length ≥ 2 && !last.isEmpty && last.all Char.isDigit then
          let path := ":".intercalate parts.dropLast
          if path.isEmpty then fallback else path
        else head
      | none => fallback
    else head
  | _ => fallback

/-- Compute structured recording gaps for `r` without rejecting incomplete recordings (`V05-meta`). -/
def Recording.gaps (r : Recording) : IO (Array Gap) := do
  let mut out : Array Gap := #[]
  let notesRef ← IO.mkRef (← r.notes.get)
  -- 1. Collect dispatch seqs per image (non-rejecting: torn last line goes into `notesRef`).
  let mut dispByImg : HashMap Image (Array Nat) := {}
  if ← System.FilePath.pathExists r.path then
    dispByImg ← forLines r.path notesRef {} fun acc no _ _ o => do
      let w := s!"{r.path}:{no}"
      let origin := match get? o "origin" with | some (.str s) => s | _ => ""
      let pid ← lift (natD w o "pid" (pidOfOrigin origin))
      let ep ← lift (natD w o "epoch" 0)
      let seq ← lift (natD w o "seq" 0)
      return acc.alter (pid, ep) fun xs => some ((xs.getD #[]).push seq)
  -- 2. Collect event `n` counters per image if `.events.jsonl` exists.
  let mut evByImg : HashMap Image (Array Nat) := {}
  let evPath := r.path ++ ".events.jsonl"
  if ← System.FilePath.pathExists evPath then
    evByImg ← forLines evPath notesRef {} fun acc no _ _ e => do
      let w := s!"{evPath}:{no}"
      let img ← lift (imageOf w e)
      let n ← lift (natD w e "n" 0)
      return acc.alter img fun xs => some ((xs.getD #[]).push n)
  -- 3. Torn lines / torn blob records captured in `notesRef`.
  let mut seenTorn : HashSet String := {}
  let notes ← notesRef.get
  for note in notes do
    if (note.splitOn "torn last").length > 1 && !seenTorn.contains note then
      seenTorn := seenTorn.insert note
      out := out.push { kind := "torn-record", file := tornNoteFile note r.path, count := 1, detail := note }
  -- 4. Meta file without any start line.
  if r.md.hasMeta && r.md.starts.isEmpty then
    out := out.push {
      kind := "missing-start", file := r.path ++ ".meta.jsonl", count := 1,
      detail := "the meta file has no start line (it was cut or damaged)" }
  -- 5. Recorder write-failed notes.
  let mut lostDisp : HashMap Image (List Nat) := {}
  let mut lostEv : HashMap Image (List Nat) := {}
  for (file, img, idx?) in r.md.writeFailed do
    if file == "dispatches" then
      if let some q := idx? then
        lostDisp := lostDisp.insert img (q :: lostDisp.getD img [])
    else if file == "events" then
      if let some q := idx? then
        lostEv := lostEv.insert img (q :: lostEv.getD img [])
    out := out.push {
      kind := "write-failed", file, pid := some img.1, epoch := some img.2,
      runs := match idx? with | some q => #[(q, q)] | none => #[],
      count := 1, detail := s!"recorder write-failed in {file}" }
  -- 5b. GPU-written ICB ranges: fold recorded candidate seqs into `dispByImg` and report unknown/unseen ranges.
  let sortedIcb := r.icbCalls.toList.mergeSort fun a b =>
    a.1.1 < b.1.1 || (a.1.1 == b.1.1 && (a.1.2.1 < b.1.2.1 || (a.1.2.1 == b.1.2.1 && a.1.2.2 ≤ b.1.2.2)))
  for ((pid, ep, call), ic) in sortedIcb do
    for (_, q) in ic.cmds do
      dispByImg := dispByImg.alter (pid, ep) fun xs =>
        let arr := xs.getD #[]
        some (if arr.contains q then arr else arr.push q)
    let who := s!"executeCommandsInBuffer call {call} of process {pid} (epoch {ep})"
    match ic.range with
    | none =>
      if !ic.cmds.isEmpty || !ic.unseen.isEmpty then
        let uRuns := ic.unseen.map fun (lo, hi) => (lo, hi - 1)
        let cnt := if ic.cmds.isEmpty then ic.unseen.foldl (fun acc (lo, hi) => acc + (hi - lo)) 0
                   else ic.cmds.size
        out := out.push {
          kind := "icb-range-unknown", file := r.path ++ ".gpu.jsonl",
          pid := some pid, epoch := some ep, runs := uRuns, count := cnt,
          detail := s!"the commands of {who} were not analysed: the GPU wrote its range, and {ic.why}" }
    | some (rl, rh) =>
      let hitRuns := ic.unseen.filterMap fun (lo, hi) =>
        if rl < rh && lo < rh && rl < hi then some (max lo rl, min hi rh - 1) else none
      if !hitRuns.isEmpty then
        out := out.push {
          kind := "icb-unseen-commands", file := r.path ++ ".gpu.jsonl",
          pid := some pid, epoch := some ep, runs := hitRuns, count := sumRuns hitRuns.toList,
          detail := s!"{who} ran indirect commands the recorder did not see encoded (GPU-encoded, changed by a blit, or never set): their GPU work was not recorded" }
  -- 6. Per-image dispatch seq holes, late dispatches, crashes, and missing exits.
  let mut allImgs : HashSet Image := {}
  for (k, _) in dispByImg.toList do allImgs := allImgs.insert k
  for (k, _) in r.md.starts.toList do allImgs := allImgs.insert k
  for (k, _) in r.md.exits.toList do allImgs := allImgs.insert k
  for (k, _) in r.md.crashed.toList do allImgs := allImgs.insert k
  let sortedImgs := allImgs.toList.mergeSort fun a b => a.1 < b.1 || (a.1 == b.1 && a.2 ≤ b.2)
  for k in sortedImgs do
    let seenArr := dispByImg.getD k #[]
    let multiStart := r.md.starts.getD k 0 > 1
    let start? := if multiStart then none else r.md.startSeq.getD k none
    let exit? := if multiStart then none else r.md.exits.getD k none
    let lost := lostDisp.getD k []
    if !seenArr.isEmpty || (start?.isSome && exit?.isSome) then
      let seen := (seenArr.toList ++ lost).mergeSort (· ≤ ·)
      let holes := missingSeqRuns seen start? exit?
      if !holes.isEmpty then
        out := out.push {
          kind := "missing-dispatches", file := r.path, pid := some k.1, epoch := some k.2,
          runs := holes.toArray, count := sumRuns holes,
          detail := s!"{sumRuns holes} dispatch line(s) missing" }
    if let some ex := exit? then
      let late := (seenArr.toList.filter (· ≥ ex)).mergeSort (· ≤ ·)
      if !late.isEmpty then
        let lrs := runsOfSorted late
        out := out.push {
          kind := "late-dispatches", file := r.path, pid := some k.1, epoch := some k.2,
          runs := lrs.toArray, count := late.length,
          detail := s!"{late.length} dispatch line(s) after exit" }
    let execdLater := !r.md.execs.contains k && sortedImgs.any fun (p, e) => p == k.1 && e > k.2
    if let some sig := r.md.crashed.get? k then
      out := out.push {
        kind := "crashed", file := r.path ++ ".meta.jsonl", pid := some k.1, epoch := some k.2,
        count := 1, detail := s!"process crashed ({sig})" }
    else if (!seenArr.isEmpty || r.md.starts.getD k 0 > 0) && r.md.hasMeta &&
        !r.md.exited.contains k && !execdLater then
      out := out.push {
        kind := "missing-exit", file := r.path ++ ".meta.jsonl", pid := some k.1, epoch := some k.2,
        count := 1, detail := "process has no exit line" }
  -- 7. Per-image events `n` holes.
  let sortedEvImgs := evByImg.toList.mergeSort fun a b => a.1.1 < b.1.1 || (a.1.1 == b.1.1 && a.1.2 ≤ b.1.2)
  for (k, ns) in sortedEvImgs do
    let seen := (ns.toList ++ lostEv.getD k []).mergeSort (· ≤ ·)
    let lo := if r.md.starts.getD k 0 == 1 then some 0 else none
    let holes := missingSeqRuns seen lo none
    if !holes.isEmpty then
      out := out.push {
        kind := "missing-events", file := evPath, pid := some k.1, epoch := some k.2,
        runs := holes.toArray, count := sumRuns holes,
        detail := s!"{sumRuns holes} events line(s) missing" }
  -- 8. Late load and unrecorded GPU features.
  for pid in r.md.lateLoad do
    out := out.push {
      kind := "late-load", file := r.path ++ ".meta.jsonl", pid := some pid, count := 1,
      detail := "recorder loaded after program start" }
  for feat in r.md.unrecorded do
    out := out.push {
      kind := "unrecorded-feature", file := r.path ++ ".meta.jsonl", count := 1,
      detail := feat }
  return out

/-- Open recording `rec` and return `(gaps, incomplete)` without rejecting incomplete recordings. -/
def recordingGaps (rec : String) : IO (Array Gap × Bool) := do
  let r ← Recording.open rec
  let gs ← r.gaps
  return (gs, !gs.isEmpty)

end AIRLean.Rec
