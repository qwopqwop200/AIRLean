import Lean.Data.Json
import AIRLean.JsonUtil
import AIRLean.Verdict.JsonLax

/-!
# Pure Lean 4 Recording-v2 JSONL Schema & Integrity Validator (Definitions)

Runtime definitions for `AIRLean.Rec.Validate` (`Validate.lean` holds the formal proofs):
- JSON object parsing and truncated trailing-line detection (torn last lines become gaps, exit 3;
  mid-file corruption becomes errors, exit 4).
- Schema version (`fmt` / `format` / `format_version`) and `requires` feature-gate checks.
- Required dispatch fields (`seq`, `kernel`, `grid`, `threads_per_threadgroup` / `threadgroup`),
  known `dispatch_kind`, `library_kind`, meta `phase`, and event `ev` vocabularies.
- Buffer/resource binding shape sanity (`index`, `offset + length ≤ alloc_length`, base64
  validation & length bounds, 32-hex `blob` references, `extent` bounds, duplicate indices,
  `pointer_fixups`, `bytes_args`, `threadgroup_memory`, `textures`, `samplers`, `function_tables`).
- Monotonic per-`(pid, epoch)` dispatch `seq` tracking (detects duplicates, non-monotonic order,
  and strict sequence gaps).
-/

namespace AIRLean.Rec.Validate
open Lean AIRLean.JsonUtil

/-! ## Format Constants & Vocabularies (`docs/architecture.md`) -/

def maxU64 : Nat := 1 <<< 64
def maxBytes : Nat := 1 <<< 40
def maxStrLen : Nat := 1 <<< 16
def maxMarkStrLen : Nat := 1 <<< 19
def maxSourceLen : Nat := 1 <<< 28
def maxIndex : Nat := 1 <<< 32
def maxMajorVersion : Nat := 2
def maxProblems : Nat := 100

def formatName : String := "airlean-recording"

def supportedFeatures : List String :=
  ["snapshot-validity", "blob-store", "icb-range", "mtl4-order", "aligned-chunks"]

def knownDispatchKinds : List String :=
  ["threads", "threadgroups", "indirect", "icb_exec", "render", "tile"]

def knownLibraryKinds : List String :=
  ["metallib", "source", "unknown"]

def knownMetaPhases : List String :=
  [ "start", "exit", "crashed", "exec", "exec-failed", "library", "invalid",
    "cb-checked", "table-changed", "mark", "extent", "build-failed",
    "program-exit", "ml_dispatch", "note" ]

def knownEventKinds : List String :=
  [ "buffer", "cb", "enc", "dispatch", "barrier", "q_barrier",
    "fence_update", "fence_wait", "signal", "wait", "q_signal", "q_wait",
    "blit", "mtl4", "end", "enqueue", "commit", "complete", "wait_enter",
    "present", "host_wait", "host_event", "host_signal", "argbuf_slot",
    "purgeable", "release", "buffer_free", "aliasable", "allocator_reset",
    "indirect_read", "sparse_map", "concurrent", "opaque_pass",
    "ml_dispatch", "host_access", "guard_efault",
    "render_pass", "render_draw", "render_barrier",
    "accel_op", "ift_create", "ift_set" ]

/-! ## Core Data Types -/

inductive RecordKind where
  | dispatch
  | metaRec
  | event
  | gpu
  | after
  | unknown (raw : String)
  deriving Repr, BEq, DecidableEq

private def recordKindTable : List (RecordKind × String) :=
  [(.dispatch, "dispatch"), (.metaRec, "meta"), (.event, "event"), (.gpu, "gpu"), (.after, "after")]

def RecordKind.toString : RecordKind → String
  | .unknown s => s
  | k => (recordKindTable.lookup k).getD ""

def RecordKind.ofString (s : String) : RecordKind :=
  (recordKindTable.find? (·.2 == s)).map (·.1) |>.getD (.unknown s)

inductive IssueKind where
  | invalidJson | notObject | truncatedTrailingLine | unknownKind | missingField | invalidField
  | invalidSchemaVersion | unsupportedFeature | invalidBinding | duplicateSeq | seqGap | nonMonotonicSeq
  deriving Repr, BEq, DecidableEq

private def issueKindTable : List (IssueKind × String) :=
  [(.invalidJson, "invalid_json"), (.notObject, "not_object"),
   (.truncatedTrailingLine, "truncated_trailing_line"), (.unknownKind, "unknown_kind"),
   (.missingField, "missing_field"), (.invalidField, "invalid_field"),
   (.invalidSchemaVersion, "invalid_schema_version"), (.unsupportedFeature, "unsupported_feature"),
   (.invalidBinding, "invalid_binding"), (.duplicateSeq, "duplicate_seq"),
   (.seqGap, "seq_gap"), (.nonMonotonicSeq, "non_monotonic_seq")]

def IssueKind.toString (k : IssueKind) : String := (issueKindTable.lookup k).getD ""

structure ValidationIssue where
  line : Nat
  kind : IssueKind
  message : String
  isGap : Bool := false
  deriving Repr, BEq, DecidableEq

def ValidationIssue.toJson (i : ValidationIssue) : Json :=
  Json.mkObj [("line", .num i.line), ("kind", .str i.kind.toString), ("message", .str i.message), ("is_gap", .bool i.isGap)]

structure BindingSpec where
  index : Int
  length : Nat
  offset : Nat := 0
  allocLength : Option Nat := none
  dataLen : Option Nat := none
  dataBeforeLen : Option Nat := none
  extent : Option (Nat × Nat) := none
  gpuAddress : Option Nat := none
  isResource : Bool := false
  deriving Repr, BEq, DecidableEq

structure RecRecord where
  line : Nat := 1
  kind : RecordKind := .dispatch
  pid : Nat := 0
  epoch : Nat := 0
  seq : Nat := 0
  fmt : Option Nat := none
  kernel : String := ""
  dispatchKind : String := "threadgroups"
  libraryKind : String := "unknown"
  grid : List Nat := [1, 1, 1]
  threadgroup : List Nat := [1, 1, 1]
  bindings : List BindingSpec := []
  metaPhase : String := ""
  formatVersionMajor : Option Nat := none
  requires : List String := []
  eventKind : String := ""
  deriving Repr, BEq, DecidableEq

structure SeqEntry where
  pid : Nat
  epoch : Nat
  lastSeq : Nat
  seen : List Nat
  deriving Repr, BEq, DecidableEq

structure ValState where
  errors : List ValidationIssue := []
  gaps : List ValidationIssue := []
  seqMap : List SeqEntry := []
  deriving Repr, BEq

structure ValidationReport where
  errors : List ValidationIssue := []
  gaps : List ValidationIssue := []
  lineCount : Nat := 0
  recordCount : Nat := 0
  deriving Repr, BEq

def ValidationReport.isClean (r : ValidationReport) : Bool := r.errors.isEmpty && r.gaps.isEmpty
def ValidationReport.isValid (r : ValidationReport) : Bool := r.errors.isEmpty
/-- Exit code for validation results (`TOOL=4`, `UNTRUSTED=3`, `OK=0`). -/
def ValidationReport.exitCode (r : ValidationReport) : Nat :=
  if !r.errors.isEmpty then 4 else if !r.gaps.isEmpty then 3 else 0
def ValidationReport.hasIssueKind (r : ValidationReport) (k : IssueKind) : Bool :=
  r.errors.any (·.kind == k) || r.gaps.any (·.kind == k)

def ValidationReport.toFields (r : ValidationReport) : List (String × Json) :=
  [("valid", .bool r.isValid), ("clean", .bool r.isClean), ("exit_code", .num r.exitCode),
   ("line_count", .num r.lineCount), ("record_count", .num r.recordCount),
   ("error_count", .num r.errors.length), ("gap_count", .num r.gaps.length),
   ("errors", .arr ((r.errors.take maxProblems).map ValidationIssue.toJson).toArray),
   ("gaps", .arr ((r.gaps.take maxProblems).map ValidationIssue.toJson).toArray)]

def ValidationReport.toJson (r : ValidationReport) : Json := Json.mkObj r.toFields

/-! ## Pure Structural Validation Logic -/

def findSeqEntry : List SeqEntry → Nat → Nat → Option SeqEntry
  | [], _, _ => none
  | e :: rest, pid, epoch => if e.pid == pid && e.epoch == epoch then some e else findSeqEntry rest pid epoch

def upsertSeqEntry : List SeqEntry → Nat → Nat → Nat → List Nat → List SeqEntry
  | [], pid, epoch, lastSeq, seen => [{ pid, epoch, lastSeq, seen }]
  | e :: rest, pid, epoch, lastSeq, seen =>
    if e.pid == pid && e.epoch == epoch then { pid, epoch, lastSeq, seen } :: rest
    else e :: upsertSeqEntry rest pid epoch lastSeq seen

def bindingWellFormed (b : BindingSpec) : Bool :=
  decide (b.index ≥ -1) && decide (b.index < (maxIndex : Int)) &&
  decide (b.length ≤ maxBytes) && decide (b.offset ≤ maxBytes) &&
  b.allocLength.all (fun a => decide (a ≤ maxBytes) && decide (b.offset + b.length ≤ a)) &&
  b.dataLen.all (fun n => decide (n ≤ b.length)) &&
  b.dataBeforeLen.all (fun n => decide (n ≤ b.offset)) &&
  b.extent.all (fun (lo, hi) => decide (lo ≤ hi) && decide (hi ≤ b.allocLength.getD maxBytes)) &&
  b.gpuAddress.all (fun g => decide (g < maxU64))

def mkIssue (line : Nat) (kind : IssueKind) (message : String) (isGap : Bool := false) : ValidationIssue :=
  { line, kind, message, isGap }

def checkBindings (line : Nat) (bs : List BindingSpec) : List ValidationIssue :=
  let rec loop (seen : List Int) (i : Nat) : List BindingSpec → List ValidationIssue
    | [] => []
    | b :: rest =>
      (if bindingWellFormed b then []
        else [mkIssue line .invalidBinding s!"binding[{i}] has invalid shape or out-of-bounds offset/length"]) ++
      (if !b.isResource && seen.contains b.index then [mkIssue line .invalidBinding s!"two buffers bound at index {b.index}"]
        else []) ++
      loop (if !b.isResource then b.index :: seen else seen) (i + 1) rest
  loop [] 0 bs

def dimsValid (dims : List Nat) : Bool := dims.length == 3 && dims.all (fun d => decide (d < maxU64))

def checkRecordFields (r : RecRecord) : List ValidationIssue :=
  let errIf (ok : Bool) (kind : IssueKind) (msg : String) : List ValidationIssue :=
    if ok then [] else [mkIssue r.line kind msg]
  let fmtErrs := r.fmt.elim [] fun v =>
    errIf (v ≤ maxMajorVersion) .invalidSchemaVersion s!"unsupported recording format version {v} (max {maxMajorVersion})"
  match r.kind with
  | .unknown raw => fmtErrs ++ [mkIssue r.line .unknownKind s!"unknown record kind '{raw}'"]
  | .dispatch =>
    fmtErrs ++
    errIf (!r.kernel.isEmpty && r.kernel.length ≤ maxStrLen) .missingField "kernel is missing or exceeds max length" ++
    errIf (knownDispatchKinds.contains r.dispatchKind) .invalidField s!"dispatch_kind '{r.dispatchKind}' is not known" ++
    errIf (knownLibraryKinds.contains r.libraryKind) .invalidField s!"library_kind '{r.libraryKind}' is not known" ++
    errIf (dimsValid r.grid) .invalidField "grid is not 3 u64 sizes" ++
    errIf (dimsValid r.threadgroup) .invalidField "threads_per_threadgroup is not 3 u64 sizes" ++
    errIf (r.seq < maxU64 && r.pid < maxU64 && r.epoch < maxU64) .invalidField "seq/pid/epoch exceeds u64" ++
    checkBindings r.line r.bindings
  | .metaRec =>
    fmtErrs ++
    errIf (knownMetaPhases.contains r.metaPhase) .unknownKind s!"unknown meta phase '{r.metaPhase}'" ++
    (r.formatVersionMajor.elim [] fun maj =>
      errIf (maj ≤ maxMajorVersion) .invalidSchemaVersion s!"unsupported meta format_version major {maj}") ++
    (r.requires.filter (!supportedFeatures.contains ·)).map (mkIssue r.line .unsupportedFeature s!"unsupported required feature '{·}'")
  | .event =>
    fmtErrs ++ errIf (knownEventKinds.contains r.eventKind) .unknownKind s!"unknown event kind '{r.eventKind}'"
  | .gpu | .after => fmtErrs

def mkDupSeqIssue (line pid epoch seq : Nat) : ValidationIssue :=
  mkIssue line .duplicateSeq s!"duplicate dispatch seq {seq} for pid {pid} (epoch {epoch})"

def mkNonMonoSeqIssue (line pid epoch prev seq : Nat) : ValidationIssue :=
  mkIssue line .nonMonotonicSeq s!"non-monotonic dispatch seq {seq} after {prev} for pid {pid} (epoch {epoch})"

def mkSeqGapIssue (line pid epoch expected actual : Nat) : ValidationIssue :=
  mkIssue line .seqGap s!"dispatch seq gap for pid {pid} (epoch {epoch}): expected {expected}, got {actual}" true

def stepRecord (st : ValState) (r : RecRecord) : ValState :=
  let fieldErrs := checkRecordFields r
  match r.kind with
  | .dispatch =>
    match findSeqEntry st.seqMap r.pid r.epoch with
    | none =>
      let gapIssues := if r.seq == 0 then [] else [mkSeqGapIssue r.line r.pid r.epoch 0 r.seq]
      { errors := st.errors ++ fieldErrs, gaps := st.gaps ++ gapIssues,
        seqMap := upsertSeqEntry st.seqMap r.pid r.epoch r.seq [r.seq] }
    | some e =>
      if e.seen.contains r.seq then
        { errors := st.errors ++ fieldErrs ++ [mkDupSeqIssue r.line r.pid r.epoch r.seq], gaps := st.gaps,
          seqMap := upsertSeqEntry st.seqMap r.pid r.epoch e.lastSeq e.seen }
      else if r.seq < e.lastSeq then
        { errors := st.errors ++ fieldErrs ++ [mkNonMonoSeqIssue r.line r.pid r.epoch e.lastSeq r.seq], gaps := st.gaps,
          seqMap := upsertSeqEntry st.seqMap r.pid r.epoch e.lastSeq (r.seq :: e.seen) }
      else if r.seq > e.lastSeq + 1 then
        { errors := st.errors ++ fieldErrs, gaps := st.gaps ++ [mkSeqGapIssue r.line r.pid r.epoch (e.lastSeq + 1) r.seq],
          seqMap := upsertSeqEntry st.seqMap r.pid r.epoch r.seq (r.seq :: e.seen) }
      else
        { errors := st.errors ++ fieldErrs, gaps := st.gaps,
          seqMap := upsertSeqEntry st.seqMap r.pid r.epoch r.seq (r.seq :: e.seen) }
  | _ => { st with errors := st.errors ++ fieldErrs }

def validateRecords (recs : List RecRecord) : ValidationReport :=
  let finalSt := recs.foldl stepRecord {}
  { errors := finalSt.errors, gaps := finalSt.gaps, lineCount := recs.length, recordCount := recs.length }

/-! ## JSONL Parsing & Full Recording-v2 Validation -/

private def isHexLowerChar (c : Char) : Bool := ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f')
def isBlobId (s : String) : Bool := s.length == 32 && s.toList.all isHexLowerChar
def isSha256Hex (s : String) : Bool := s.length == 64 && s.toList.all isHexLowerChar
private def isB64DataChar (c : Char) : Bool :=
  ('A' ≤ c && c ≤ 'Z') || ('a' ≤ c && c ≤ 'z') || ('0' ≤ c && c ≤ '9') || c == '+' || c == '/'

/-- Validate strict base64 text and compute decoded byte length without decoding. -/
def base64DecodedLen? (s : String) : Option Nat :=
  let cs := s.toList; let n := cs.length
  if n % 4 != 0 || n > (maxBytes * 4 / 3 + 4) then none
  else if n == 0 then some 0
  else
    let rec checkChars : List Char → Bool
      | [] | ['='] | ['=', '='] => true
      | c :: rest => isB64DataChar c && checkChars rest
    if !checkChars cs then none
    else some ((n / 4) * 3 - (if s.endsWith "==" then 2 else if s.endsWith "=" then 1 else 0))

private def isCountJson (j : Json) (hi : Nat := maxU64) : Bool := (asNat? j).any (· < hi)
private def isSizeJson (j : Json) : Bool := isCountJson j (maxBytes + 1)
private def isStrJson (j : Json) (cap : Nat := maxStrLen) : Bool := (asStr? j).any (·.length ≤ cap)

private def parseMajorVersion? : Json → Option Nat
  | j@(.num _) => asNat? j
  | .str s => (s.splitOn ".").head?.bind String.toNat?
  | _ => none

private def parseDims3 (j : Json) : Option (List Nat) :=
  (asArr? j).bind fun xs =>
    if xs.length != 3 then none
    else (xs.mapM asNat?).bind fun ds => if ds.all (· < maxU64) then some ds else none

/-- Validate a single JSON buffer/resource binding object and produce `(issues, spec?)`. -/
def validateBindingJson (line : Nat) (what : String) (isResource : Bool) (b : Json) :
    List ValidationIssue × Option BindingSpec :=
  match b with
  | .obj _ => Id.run do
    let mut errs : Array ValidationIssue := #[]
    let addErr (msg : String) (es : Array ValidationIssue) := es.push (mkIssue line .invalidBinding s!"{what}: {msg}")
    let idx? := jInt? b "index"
    match idx? with
    | some i => if !(i ≥ -1 && i < (maxIndex : Int)) then errs := addErr s!"index {i} out of range" errs
    | none => errs := addErr "missing or non-integer index" errs
    let len? := jNat? b "length"
    match len? with
    | some l => if l > maxBytes then errs := addErr s!"length {l} exceeds MAX_BYTES" errs
    | none => errs := addErr "missing or invalid length" errs
    let off? := match jGet? b "offset" with | none => some 0 | some v => asNat? v
    match off? with
    | some o => if o > maxBytes then errs := addErr s!"offset {o} exceeds MAX_BYTES" errs
    | none => errs := addErr "invalid offset" errs
    let alloc? := match jGet? b "alloc_length" with | none | some .null => some none | some v => (asNat? v).map some
    match alloc? with
    | none => errs := addErr "invalid alloc_length" errs
    | some none => pure ()
    | some (some a) =>
      if a > maxBytes then errs := addErr s!"alloc_length {a} exceeds MAX_BYTES" errs
      if let (some o, some l) := (off?, len?) then
        if o + l > a then errs := addErr s!"offset {o} + length {l} exceeds alloc_length {a}" errs
    if let some v := jGet? b "buffer_id" then
      if !isStrJson v then errs := addErr "buffer_id is not a string" errs
    if let some v := jGet? b "data_valid" then
      if (asBool? v).isNone then errs := addErr "data_valid is not boolean" errs
    let checkB64 (field bytesLbl boundLbl : String) (bound? : Option Nat) (es : Array ValidationIssue) :
        Array ValidationIssue × Option Nat :=
      match jGet? b field with
      | none | some .null => (es, none)
      | some (.str s) =>
        match base64DecodedLen? s with
        | none => (addErr s!"{field} is not valid base64" es, none)
        | some n =>
          let es' := match bound? with
            | some hi => if n ≤ hi then es else addErr s!"{n} {bytesLbl} bytes exceed {boundLbl} {hi}" es
            | none => es
          (es', some n)
      | some _ => (addErr s!"{field} is not base64 string" es, none)
    let (errs1, dataLen?) := checkB64 "data" "snapshot" "length" len? errs
    let (errs2, beforeLen?) := checkB64 "data_before" "data_before" "offset" off? errs1
    errs := errs2
    if let some bl := jGet? b "blob" then
      if dataLen?.isSome || beforeLen?.isSome then errs := addErr "both base64 data and blob ref present" errs
      match bl with
      | .obj _ =>
        if !((jStr? bl "id").any isBlobId) then errs := addErr "blob.id is not 32-char lowercase hex" errs
        match jNat? bl "start", jNat? bl "len" with
        | some st, some ln =>
          if st > maxBytes || ln > maxBytes then errs := addErr "blob start/len exceeds MAX_BYTES" errs
          else
            if let some (some a) := alloc? then
              if st + ln > a then errs := addErr s!"blob ends at {st + ln}, beyond alloc_length {a}" errs
            if let some o := off? then
              if !(st ≤ o && o ≤ st + ln) then errs := addErr s!"blob [{st}, {st + ln}) does not reach offset {o}" errs
        | _, _ => errs := addErr "blob missing start/len" errs
      | _ => errs := addErr "blob is not an object" errs
    let mut ext? : Option (Nat × Nat) := none
    match jGet? b "extent" with
    | none | some .null => pure ()
    | some (.arr arr) =>
      if arr.size != 2 then errs := addErr "extent must be 2 elements" errs
      else match asNat? arr[0]!, asNat? arr[1]! with
        | some lo, some hi =>
          let top := match alloc? with | some (some a) => a | _ => maxBytes
          if lo ≤ hi && hi ≤ top then ext? := some (lo, hi)
          else errs := addErr s!"extent [{lo}, {hi}] out of bounds" errs
        | _, _ => errs := addErr "extent elements not integers" errs
    | some _ => errs := addErr "extent is not a list" errs
    if let some v := jGet? b "snap" then
      if v != .str "gpu" then errs := addErr "snap must be 'gpu'" errs
    let mut ga? : Option Nat := none
    match jGet? b "gpu_address" with
    | none | some .null => pure ()
    | some v =>
      match asNat? v with
      | some ga => if ga < maxU64 then ga? := some ga else errs := addErr "gpu_address exceeds u64" errs
      | none => errs := addErr "gpu_address is not u64" errs
    let spec? := match idx?, len?, off?, alloc? with
      | some i, some l, some o, some al =>
        some { index := i, length := l, offset := o, allocLength := al,
               dataLen := dataLen?, dataBeforeLen := beforeLen?, extent := ext?, gpuAddress := ga?, isResource }
      | _, _, _, _ => none
    return (errs.toList, spec?)
  | _ => ([mkIssue line .invalidBinding s!"{what} is not an object"], none)

/-- Extract pid from `origin` (`rec:pid=N ...`) as fallback when `pid` field is omitted. -/
def pidFromOrigin (origin : String) : Nat :=
  match (origin.splitOn " ").find? (·.startsWith "rec:pid=") with
  | some w => ((w.drop 8).toString.toNat?).getD 0
  | none => 0

private def isDigitsStr (s : String) : Bool := !s.isEmpty && s.toList.all fun c => '0' ≤ c && c ≤ '9'

private def checkOptBlobId (line : Nat) (j : Json) (field pfx : String) (allowNull : Bool) : List ValidationIssue :=
  match jGet? j field with
  | none => []
  | some .null => if allowNull then [] else [mkIssue line .invalidField s!"{pfx}{field} is not a string"]
  | some (.str s) =>
    if isBlobId s then []
    else [mkIssue line .invalidField (if allowNull then s!"{pfx}{field} is not a 32-char lowercase hex id"
      else s!"{pfx}{field} is not a 32-char lowercase hex blob id")]
  | some _ => [mkIssue line .invalidField s!"{pfx}{field} is not a string"]

/-- Validate extra JSON-only fields of a dispatch line and construct a `RecRecord`. -/
def parseAndCheckDispatchJson (line : Nat) (j : Json) : List ValidationIssue × Option RecRecord := Id.run do
  let mut errs : Array ValidationIssue := #[]
  let emit (k : IssueKind) (m : String) (es : Array ValidationIssue) := es.push (mkIssue line k m)
  let mut fmt? : Option Nat := none
  if let some v := jGet? j "fmt" then
    match asNat? v with
    | some n => fmt? := some n
    | none => errs := emit .invalidSchemaVersion "fmt is not a non-negative integer" errs
  let mut kernel := ""
  match jGet? j "kernel" with
  | some (.str s) =>
    if s.isEmpty || s.length > maxStrLen then errs := emit .missingField "kernel is empty or too long" errs
    kernel := s
  | _ => errs := emit .missingField "missing required string field 'kernel'" errs
  let checkOptStr (key capLbl : String) (cap : Nat) (es : Array ValidationIssue) : Array ValidationIssue × String :=
    match jGet? j key with
    | none | some .null => (es, "")
    | some (.str s) => (if s.length > cap then emit .invalidField s!"{key} exceeds {capLbl}" es else es, s)
    | some _ => (emit .invalidField s!"{key} is not a string" es, "")
  let (e1, origin) := checkOptStr "origin" "MAX_STR" maxStrLen errs; errs := e1
  let checkEnum (key default : String) (known : List String) (es : Array ValidationIssue) : Array ValidationIssue × String :=
    match jGet? j key with
    | none => (es, default)
    | some (.str s) => (if known.contains s then es else emit .invalidField s!"unknown {key} '{s}'" es, s)
    | some _ => (emit .invalidField s!"{key} is not a string" es, "")
  let (e2, dispatchKind) := checkEnum "dispatch_kind" "threadgroups" knownDispatchKinds errs
  let (e3, libraryKind) := checkEnum "library_kind" "unknown" knownLibraryKinds e2; errs := e3
  let checkU64 (key : String) (req : Bool) (default : Nat) (es : Array ValidationIssue) : Array ValidationIssue × Nat :=
    match jGet? j key with
    | none => (if req then emit .missingField s!"missing required field '{key}'" es else es, default)
    | some v =>
      match asNat? v with
      | some n => (if n ≥ maxU64 then emit .invalidField s!"{key} exceeds u64" es else es, n)
      | none => (emit .invalidField s!"{key} is not a non-negative integer" es, 0)
  let (e4, seq) := checkU64 "seq" true 0 errs
  let (e5, pid) := checkU64 "pid" false (pidFromOrigin origin) e4
  let (e6, epoch) := checkU64 "epoch" false 0 e5; errs := e6
  let checkDims (v? : Option Json) (missMsg badMsg : String) (es : Array ValidationIssue) : Array ValidationIssue × List Nat :=
    match v? with
    | none => (emit .missingField missMsg es, [])
    | some v => match parseDims3 v with | some ds => (es, ds) | none => (emit .invalidField badMsg es, [])
  let (e7, grid) := checkDims (jGet? j "grid") "missing required field 'grid'" "grid is not 3 u64 sizes" errs
  let tgField := (jGet? j "threads_per_threadgroup").orElse fun () => jGet? j "threadgroup"
  let (e8, threadgroup) := checkDims tgField
    "missing required field 'threads_per_threadgroup' / 'threadgroup'" "threads_per_threadgroup is not 3 u64 sizes" e7
  errs := e8
  errs := errs ++ (checkOptBlobId line j "source_blob" "" false).toArray
  if let (some (.str _), some (.str _)) := (jGet? j "source_blob", jGet? j "source") then
    errs := emit .invalidField "both source and source_blob present" errs
  let (e9, _) := checkOptStr "source" "MAX_SOURCE" maxSourceLen errs; errs := e9
  errs := errs ++ (checkOptBlobId line j "linked_blob" "" false).toArray
  match jGet? j "threadgroup_memory" with
  | none => pure ()
  | some (.obj kvs) =>
    for (k, v) in kvs.toList do
      if !isDigitsStr k || !isSizeJson v then
        errs := emit .invalidField s!"threadgroup_memory[{k}] is not digit-index -> byte count" errs
  | some _ => errs := emit .invalidField "threadgroup_memory is not an object" errs
  let mut bytesLens : List (Nat × Nat) := []
  match jGet? j "bytes_args" with
  | none => pure ()
  | some (.arr arr) =>
    let mut i := 0
    for item in arr.toList do
      match jNat? item "index", jStr? item "data" with
      | some idx, some b64 =>
        if idx ≥ maxIndex then errs := emit .invalidField s!"bytes_args[{i}]: index out of range" errs
        else match base64DecodedLen? b64 with
          | none => errs := emit .invalidField s!"bytes_args[{i}]: data is not valid base64" errs
          | some n =>
            if bytesLens.any (·.1 == idx) then errs := emit .invalidField s!"two bytes_args at index {idx}" errs
            bytesLens := (idx, n) :: bytesLens
      | _, _ => errs := emit .invalidField s!"bytes_args[{i}] is not (index, data)" errs
      i := i + 1
  | some _ => errs := emit .invalidField "bytes_args is not a list" errs
  let mut bindings : Array BindingSpec := #[]
  let mut bufLens : List (Int × Nat) := []
  let mut resLens : List (String × Nat) := []
  for (key, isRes) in [("buffers", false), ("resources", true)] do
    match jGet? j key with
    | none => pure ()
    | some (.arr arr) =>
      let mut i := 0
      for b in arr.toList do
        let (bErrs, spec?) := validateBindingJson line s!"{key}[{i}]" isRes b
        errs := errs ++ bErrs.toArray
        if let some sp := spec? then
          if !isRes then
            if bufLens.any (·.1 == sp.index) then errs := emit .invalidBinding s!"two buffers at index {sp.index}" errs
            bufLens := (sp.index, sp.length) :: bufLens
          if let some bid := jStrNE? b "buffer_id" then resLens := (bid, sp.length) :: resLens
          bindings := bindings.push sp
        i := i + 1
    | some _ => errs := emit .invalidBinding s!"{key} is not a list" errs
  match jGet? j "pointer_fixups" with
  | none => pure ()
  | some (.arr arr) =>
    let mut i := 0
    for fx in arr.toList do
      let size? : Option Nat := match jStr? fx "in" with
        | some "bytes" => (jNat? fx "index").bind fun idx => (bytesLens.find? (·.1 == idx)).map (·.2)
        | some "buffer" => (jInt? fx "index").bind fun idx => (bufLens.find? (·.1 == idx)).map (·.2)
        | some "resource" => (jStr? fx "buffer").bind fun buf =>
            let ms := resLens.filter (·.1 == buf)
            if ms.isEmpty then none else some (ms.foldl (fun acc p => max acc p.2) 0)
        | _ => none
      let okFx := match jNat? fx "offset", jNat? fx "target_offset", jGet? fx "target", size? with
        | some off, some toff, some tgt, some sz => off ≤ maxBytes && toff ≤ maxBytes && isStrJson tgt && off + 8 ≤ sz
        | _, _, _, _ => false
      if !okFx then errs := emit .invalidBinding s!"pointer_fixups[{i}] does not patch 8 bytes of a recorded binding" errs
      i := i + 1
  | some _ => errs := emit .invalidBinding "pointer_fixups is not a list" errs
  match jGet? j "texture_fixups" with
  | none | some .null => pure ()
  | some (.arr arr) =>
    let mut i := 0
    for fx in arr.toList do
      match fx with
      | .obj _ =>
        let inOk := match jStr? fx "in" with
          | some "bytes" => (jNat? fx "index").isSome
          | some "buffer" => (jInt? fx "index").isSome
          | some "resource" => (jStr? fx "buffer").isSome
          | _ => false
        let offOk := (jNat? fx "offset").any (· ≤ maxBytes)
        if !inOk || !offOk then
          errs := emit .invalidBinding s!"texture_fixups[{i}] has invalid holder or offset" errs
      | _ => errs := emit .invalidBinding s!"texture_fixups[{i}] is not an object" errs
      i := i + 1
  | some _ => errs := emit .invalidBinding "texture_fixups is not a list" errs
  match jGet? j "intersection_function_tables" with
  | none | some .null => pure ()
  | some (.arr arr) =>
    let mut i := 0
    for t in arr.toList do
      match t with
      | .obj _ =>
        if (jNat? t "index").isNone then
          errs := emit .invalidField s!"intersection_function_tables[{i}] missing index" errs
      | _ => errs := emit .invalidField s!"intersection_function_tables[{i}] is not an object" errs
      i := i + 1
  | some _ => errs := emit .invalidField "intersection_function_tables is not a list" errs
  let recObj : RecRecord := {
    line, kind := .dispatch, pid, epoch, seq, fmt := fmt?, kernel, dispatchKind, libraryKind,
    grid, threadgroup, bindings := bindings.toList }
  return (errs.toList, some recObj)

def parseAndCheckMetaJson (line : Nat) (j : Json) : List ValidationIssue × Option RecRecord := Id.run do
  let mut errs : Array ValidationIssue := #[]
  let emit (k : IssueKind) (m : String) (es : Array ValidationIssue) := es.push (mkIssue line k m)
  let phase := match jStr? j "phase" with | some p => p | none => ""
  if (jStr? j "phase").isNone then errs := emit .missingField "meta line missing string 'phase'" errs
  let mut fmtMaj : Option Nat := none; let mut reqs : Array String := #[]
  match phase with
  | "start" =>
    match jGet? j "format" with
    | none => pure ()
    | some (.str s) => if s != formatName then errs := emit .invalidSchemaVersion s!"unexpected format '{s}'" errs
    | some _ => errs := emit .invalidSchemaVersion "format is not a string" errs
    if let some v := jGet? j "format_version" then
      match parseMajorVersion? v with
      | some maj => fmtMaj := some maj
      | none => errs := emit .invalidSchemaVersion "invalid format_version" errs
    match jGet? j "requires" with
    | none | some .null => pure ()
    | some (.arr arr) =>
      for item in arr.toList do
        match asStr? item with
        | some f => reqs := reqs.push f
        | none => errs := emit .unsupportedFeature "requires entry is not a string" errs
    | some _ => errs := emit .unsupportedFeature "requires is not a list" errs
  | "extent" =>
    match jNat? j "seq_lo", jNat? j "seq_hi" with
    | some lo, some hi => if lo > hi then errs := emit .invalidField "extent line: seq_lo is above seq_hi" errs
    | _, _ => errs := emit .missingField "extent line needs seq_lo and seq_hi" errs
  | "library" =>
    match jStr? j "sha256" with
    | some h => if !isSha256Hex h then errs := emit .invalidField "library line: sha256 is not 64 lowercase hex chars" errs
    | none => errs := emit .missingField "library line missing sha256" errs
    match jGet? j "size" with
    | some v => if !isSizeJson v then errs := emit .invalidField "library line: invalid size" errs
    | none => errs := emit .missingField "library line missing size" errs
  | "mark" =>
    match jGet? j "label" with
    | some v => if !isStrJson v maxMarkStrLen then errs := emit .invalidField "mark line: label exceeds MAX_MARK_STR" errs
    | none => errs := emit .missingField "mark line missing label" errs
  | _ => pure ()
  let recObj : RecRecord := {
    line, kind := .metaRec, pid := jNat j "pid", epoch := jNat j "epoch",
    metaPhase := phase, formatVersionMajor := fmtMaj, requires := reqs.toList }
  return (errs.toList, some recObj)

def parseAndCheckEventJson (line : Nat) (j : Json) : List ValidationIssue × Option RecRecord :=
  let ev? := jStr? j "ev"; let n? := jNat? j "n"
  let errs := (if ev?.isNone then [mkIssue line .missingField "event line missing string 'ev'"] else []) ++
    (if n?.isNone then [mkIssue line .missingField "event line missing non-negative integer 'n'"] else [])
  let recObj : RecRecord := {
    line, kind := .event, pid := jNat j "pid", epoch := jNat j "epoch",
    seq := n?.getD 0, eventKind := ev?.getD "" }
  (errs, some recObj)

def parseAndCheckGpuOrAfterJson (line : Nat) (kind : RecordKind) (j : Json) :
    List ValidationIssue × Option RecRecord := Id.run do
  let mut errs : Array ValidationIssue := #[]
  let emit (k : IssueKind) (m : String) (es : Array ValidationIssue) := es.push (mkIssue line k m)
  let seq? := jNat? j "seq"
  if seq?.isNone && !(kind == .gpu && (jGet? j "icb_call").isSome) then
    errs := emit .missingField s!"{kind.toString} line missing seq" errs
  if kind == .gpu && (jGet? j "icb_call").isNone then
    match jStr? j "buffer", jGet? j "start" with
    | some _, some st => if !isSizeJson st then errs := emit .invalidField "gpu line: invalid start" errs
    | _, _ => errs := emit .missingField "gpu line missing buffer or start" errs
  else if kind == .after && (jInt? j "index").isNone then
    errs := emit .missingField "after line missing integer index" errs
  match jGet? j "data" with
  | none | some .null => pure ()
  | some (.str s) =>
    if (base64DecodedLen? s).isNone then errs := emit .invalidField s!"{kind.toString} line: data is not valid base64" errs
  | some _ => errs := emit .invalidField s!"{kind.toString} line: data is not a string" errs
  errs := errs ++ (checkOptBlobId line j "blob" s!"{kind.toString} line: " true).toArray
  return (errs.toList, some { line, kind, pid := jNat j "pid", epoch := jNat j "epoch", seq := seq?.getD 0 })

/-- Split text into `(1-based line number, trimmed non-empty line)` pairs. -/
def splitNonEmptyLines (text : String) : List (Nat × String) :=
  let rec go (no : Nat) : List String → List (Nat × String)
    | [] => []
    | l :: rest => let t := l.trimAscii.toString; if t.isEmpty then go (no + 1) rest else (no, t) :: go (no + 1) rest
  go 1 (text.splitOn "\n")

/-- Validate a complete JSONL recording stream (dispatches, meta, events, gpu, or after). -/
def validateJsonl (text : String) (kind : RecordKind := .dispatch) : ValidationReport :=
  let lines := splitNonEmptyLines text
  let rec processLines (errRev gapRev : List ValidationIssue) (recsRev : List RecRecord) :
      List (Nat × String) → (List ValidationIssue × List ValidationIssue × List RecRecord)
    | [] => (errRev.reverse, gapRev.reverse, recsRev.reverse)
    | (lineNo, raw) :: rest =>
      match AIRLean.Verdict.JsonLax.parse raw with
      | .error e =>
        if rest.isEmpty then
          let g := mkIssue lineNo .truncatedTrailingLine s!"line {lineNo}: truncated trailing line dropped ({e})" true
          processLines errRev (g :: gapRev) recsRev rest
        else
          let err := mkIssue lineNo .invalidJson s!"line {lineNo}: invalid JSON ({e})"
          processLines (err :: errRev) gapRev recsRev rest
      | .ok (.obj kvs) =>
        let j := Json.obj kvs
        let (lineErrs, rec?) := match kind with
          | .dispatch => parseAndCheckDispatchJson lineNo j
          | .metaRec => parseAndCheckMetaJson lineNo j
          | .event => parseAndCheckEventJson lineNo j
          | .gpu => parseAndCheckGpuOrAfterJson lineNo .gpu j
          | .after => parseAndCheckGpuOrAfterJson lineNo .after j
          | .unknown s => ([mkIssue lineNo .unknownKind s!"unknown kind '{s}'"], none)
        processLines (lineErrs.reverse ++ errRev) gapRev (rec?.elim recsRev (· :: recsRev)) rest
      | .ok _ =>
        let err := mkIssue lineNo .notObject s!"line {lineNo}: JSON value is not an object"
        processLines (err :: errRev) gapRev recsRev rest
  let (parseErrs, parseGaps, recs) := processLines [] [] [] lines
  let structRep := validateRecords recs
  let seqAndSchemaErrs := structRep.errors.filter fun i =>
    [.duplicateSeq, .nonMonotonicSeq, .invalidSchemaVersion, .unsupportedFeature, .unknownKind].contains i.kind
  let eventDupErrs :=
    if kind == .event then
      let rec checkEv (seen : List (Nat × Nat × Nat)) : List RecRecord → List ValidationIssue
        | [] => []
        | r :: rest =>
          let k := (r.pid, r.epoch, r.seq)
          if r.epoch != 0 && seen.contains k then
            mkIssue r.line .duplicateSeq s!"duplicate event n {r.seq} for pid {r.pid} (epoch {r.epoch})" :: checkEv seen rest
          else checkEv (k :: seen) rest
      checkEv [] recs
    else []
  { errors := parseErrs ++ seqAndSchemaErrs ++ eventDupErrs,
    gaps := parseGaps ++ structRep.gaps, lineCount := lines.length, recordCount := recs.length }

end AIRLean.Rec.Validate
