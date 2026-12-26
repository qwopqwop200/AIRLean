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
  ["threads", "threadgroups", "indirect", "icb_exec", "render"]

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
    "ml_dispatch", "host_access", "guard_efault" ]

/-! ## Core Data Types -/

inductive RecordKind where
  | dispatch
  | metaRec
  | event
  | gpu
  | after
  | unknown (raw : String)
  deriving Repr, BEq, DecidableEq

def RecordKind.toString : RecordKind → String
  | .dispatch => "dispatch"
  | .metaRec => "meta"
  | .event => "event"
  | .gpu => "gpu"
  | .after => "after"
  | .unknown s => s

def RecordKind.ofString : String → RecordKind
  | "dispatch" => .dispatch
  | "meta" => .metaRec
  | "event" => .event
  | "gpu" => .gpu
  | "after" => .after
  | s => .unknown s

inductive IssueKind where
  | invalidJson
  | notObject
  | truncatedTrailingLine
  | unknownKind
  | missingField
  | invalidField
  | invalidSchemaVersion
  | unsupportedFeature
  | invalidBinding
  | duplicateSeq
  | seqGap
  | nonMonotonicSeq
  deriving Repr, BEq, DecidableEq

def IssueKind.toString : IssueKind → String
  | .invalidJson => "invalid_json"
  | .notObject => "not_object"
  | .truncatedTrailingLine => "truncated_trailing_line"
  | .unknownKind => "unknown_kind"
  | .missingField => "missing_field"
  | .invalidField => "invalid_field"
  | .invalidSchemaVersion => "invalid_schema_version"
  | .unsupportedFeature => "unsupported_feature"
  | .invalidBinding => "invalid_binding"
  | .duplicateSeq => "duplicate_seq"
  | .seqGap => "seq_gap"
  | .nonMonotonicSeq => "non_monotonic_seq"

structure ValidationIssue where
  line : Nat
  kind : IssueKind
  message : String
  isGap : Bool := false
  deriving Repr, BEq, DecidableEq

def ValidationIssue.toJson (i : ValidationIssue) : Json :=
  Json.mkObj [
    ("line", .num i.line),
    ("kind", .str i.kind.toString),
    ("message", .str i.message),
    ("is_gap", .bool i.isGap)
  ]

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

def ValidationReport.isClean (r : ValidationReport) : Bool :=
  r.errors.isEmpty && r.gaps.isEmpty

def ValidationReport.isValid (r : ValidationReport) : Bool :=
  r.errors.isEmpty

/-- Exit code for validation results (`TOOL=4`, `UNTRUSTED=3`, `OK=0`). -/
def ValidationReport.exitCode (r : ValidationReport) : Nat :=
  if !r.errors.isEmpty then 4
  else if !r.gaps.isEmpty then 3
  else 0

def ValidationReport.hasIssueKind (r : ValidationReport) (k : IssueKind) : Bool :=
  r.errors.any (fun i => i.kind == k) || r.gaps.any (fun i => i.kind == k)

def ValidationReport.toJson (r : ValidationReport) : Json :=
  Json.mkObj [
    ("valid", .bool r.isValid),
    ("clean", .bool r.isClean),
    ("exit_code", .num r.exitCode),
    ("line_count", .num r.lineCount),
    ("record_count", .num r.recordCount),
    ("error_count", .num r.errors.length),
    ("gap_count", .num r.gaps.length),
    ("errors", .arr ((r.errors.take maxProblems).map ValidationIssue.toJson).toArray),
    ("gaps", .arr ((r.gaps.take maxProblems).map ValidationIssue.toJson).toArray)
  ]

/-! ## Pure Structural Validation Logic -/

def findSeqEntry : List SeqEntry → Nat → Nat → Option SeqEntry
  | [], _, _ => none
  | e :: rest, pid, epoch =>
    if e.pid == pid && e.epoch == epoch then some e else findSeqEntry rest pid epoch

def upsertSeqEntry : List SeqEntry → Nat → Nat → Nat → List Nat → List SeqEntry
  | [], pid, epoch, lastSeq, seen => [{ pid, epoch, lastSeq, seen }]
  | e :: rest, pid, epoch, lastSeq, seen =>
    if e.pid == pid && e.epoch == epoch then
      { pid, epoch, lastSeq, seen } :: rest
    else
      e :: upsertSeqEntry rest pid epoch lastSeq seen

def bindingWellFormed (b : BindingSpec) : Bool :=
  let idxOk := decide (b.index ≥ -1) && decide (b.index < (maxIndex : Int))
  let lenOk := decide (b.length ≤ maxBytes) && decide (b.offset ≤ maxBytes)
  let allocOk := match b.allocLength with
    | none => true
    | some a => decide (a ≤ maxBytes) && decide (b.offset + b.length ≤ a)
  let dataOk := match b.dataLen with
    | none => true
    | some n => decide (n ≤ b.length)
  let beforeOk := match b.dataBeforeLen with
    | none => true
    | some n => decide (n ≤ b.offset)
  let extOk := match b.extent with
    | none => true
    | some (lo, hi) =>
      let top := b.allocLength.getD maxBytes
      decide (lo ≤ hi) && decide (hi ≤ top)
  let gaOk := match b.gpuAddress with
    | none => true
    | some g => decide (g < maxU64)
  idxOk && lenOk && allocOk && dataOk && beforeOk && extOk && gaOk

def checkBindings (line : Nat) (bs : List BindingSpec) : List ValidationIssue :=
  let rec loop (seenBufIdx : List Int) (i : Nat) : List BindingSpec → List ValidationIssue
    | [] => []
    | b :: rest =>
      let e1 :=
        if bindingWellFormed b then []
        else [{ line, kind := .invalidBinding,
                message := s!"binding[{i}] has invalid shape or out-of-bounds offset/length" }]
      let e2 :=
        if !b.isResource && seenBufIdx.contains b.index then
          [{ line, kind := .invalidBinding,
             message := s!"two buffers bound at index {b.index}" }]
        else []
      let nextSeen := if !b.isResource then b.index :: seenBufIdx else seenBufIdx
      e1 ++ e2 ++ loop nextSeen (i + 1) rest
  loop [] 0 bs

def dimsValid (dims : List Nat) : Bool :=
  dims.length == 3 && dims.all (fun d => decide (d < maxU64))

def checkRecordFields (r : RecRecord) : List ValidationIssue :=
  let fmtErrs := match r.fmt with
    | none => []
    | some v =>
      if v ≤ maxMajorVersion then []
      else [{ line := r.line, kind := .invalidSchemaVersion,
              message := s!"unsupported recording format version {v} (max {maxMajorVersion})" }]
  match r.kind with
  | .unknown raw =>
    fmtErrs ++ [{ line := r.line, kind := .unknownKind,
                  message := s!"unknown record kind '{raw}'" }]
  | .dispatch =>
    let kErr :=
      if !r.kernel.isEmpty && r.kernel.length ≤ maxStrLen then []
      else [{ line := r.line, kind := .missingField, message := "kernel is missing or exceeds max length" }]
    let dkErr :=
      if knownDispatchKinds.contains r.dispatchKind then []
      else [{ line := r.line, kind := .invalidField,
              message := s!"dispatch_kind '{r.dispatchKind}' is not known" }]
    let lkErr :=
      if knownLibraryKinds.contains r.libraryKind then []
      else [{ line := r.line, kind := .invalidField,
              message := s!"library_kind '{r.libraryKind}' is not known" }]
    let gErr :=
      if dimsValid r.grid then []
      else [{ line := r.line, kind := .invalidField, message := "grid is not 3 u64 sizes" }]
    let tgErr :=
      if dimsValid r.threadgroup then []
      else [{ line := r.line, kind := .invalidField,
              message := "threads_per_threadgroup is not 3 u64 sizes" }]
    let idErr :=
      if r.seq < maxU64 && r.pid < maxU64 && r.epoch < maxU64 then []
      else [{ line := r.line, kind := .invalidField, message := "seq/pid/epoch exceeds u64" }]
    let bErrs := checkBindings r.line r.bindings
    fmtErrs ++ kErr ++ dkErr ++ lkErr ++ gErr ++ tgErr ++ idErr ++ bErrs
  | .metaRec =>
    let pErr :=
      if knownMetaPhases.contains r.metaPhase then []
      else [{ line := r.line, kind := .unknownKind,
              message := s!"unknown meta phase '{r.metaPhase}'" }]
    let vErr := match r.formatVersionMajor with
      | none => []
      | some maj =>
        if maj ≤ maxMajorVersion then []
        else [{ line := r.line, kind := .invalidSchemaVersion,
                message := s!"unsupported meta format_version major {maj}" }]
    let featErrs := (r.requires.filter (fun f => !supportedFeatures.contains f)).map fun f =>
      { line := r.line, kind := .unsupportedFeature,
        message := s!"unsupported required feature '{f}'" }
    fmtErrs ++ pErr ++ vErr ++ featErrs
  | .event =>
    let evErr :=
      if knownEventKinds.contains r.eventKind then []
      else [{ line := r.line, kind := .unknownKind,
              message := s!"unknown event kind '{r.eventKind}'" }]
    fmtErrs ++ evErr
  | .gpu => fmtErrs
  | .after => fmtErrs

def mkDupSeqIssue (line pid epoch seq : Nat) : ValidationIssue :=
  { line, kind := .duplicateSeq,
    message := s!"duplicate dispatch seq {seq} for pid {pid} (epoch {epoch})",
    isGap := false }

def mkNonMonoSeqIssue (line pid epoch prev seq : Nat) : ValidationIssue :=
  { line, kind := .nonMonotonicSeq,
    message := s!"non-monotonic dispatch seq {seq} after {prev} for pid {pid} (epoch {epoch})",
    isGap := false }

def mkSeqGapIssue (line pid epoch expected actual : Nat) : ValidationIssue :=
  { line, kind := .seqGap,
    message := s!"dispatch seq gap for pid {pid} (epoch {epoch}): expected {expected}, got {actual}",
    isGap := true }

def stepRecord (st : ValState) (r : RecRecord) : ValState :=
  let fieldErrs := checkRecordFields r
  match r.kind with
  | .dispatch =>
    match findSeqEntry st.seqMap r.pid r.epoch with
    | none =>
      let gapIssues :=
        if r.seq == 0 then [] else [mkSeqGapIssue r.line r.pid r.epoch 0 r.seq]
      { errors := st.errors ++ fieldErrs,
        gaps := st.gaps ++ gapIssues,
        seqMap := upsertSeqEntry st.seqMap r.pid r.epoch r.seq [r.seq] }
    | some e =>
      if e.seen.contains r.seq then
        { errors := st.errors ++ fieldErrs ++ [mkDupSeqIssue r.line r.pid r.epoch r.seq],
          gaps := st.gaps,
          seqMap := upsertSeqEntry st.seqMap r.pid r.epoch e.lastSeq e.seen }
      else if r.seq < e.lastSeq then
        { errors := st.errors ++ fieldErrs ++ [mkNonMonoSeqIssue r.line r.pid r.epoch e.lastSeq r.seq],
          gaps := st.gaps,
          seqMap := upsertSeqEntry st.seqMap r.pid r.epoch e.lastSeq (r.seq :: e.seen) }
      else if r.seq > e.lastSeq + 1 then
        { errors := st.errors ++ fieldErrs,
          gaps := st.gaps ++ [mkSeqGapIssue r.line r.pid r.epoch (e.lastSeq + 1) r.seq],
          seqMap := upsertSeqEntry st.seqMap r.pid r.epoch r.seq (r.seq :: e.seen) }
      else
        { errors := st.errors ++ fieldErrs,
          gaps := st.gaps,
          seqMap := upsertSeqEntry st.seqMap r.pid r.epoch r.seq (r.seq :: e.seen) }
  | _ =>
    { st with errors := st.errors ++ fieldErrs }

def validateRecords (recs : List RecRecord) : ValidationReport :=
  let finalSt := recs.foldl stepRecord {}
  { errors := finalSt.errors,
    gaps := finalSt.gaps,
    lineCount := recs.length,
    recordCount := recs.length }

/-! ## JSONL Parsing & Full Recording-v2 Validation -/

private def isHexLowerChar (c : Char) : Bool :=
  ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f')

def isBlobId (s : String) : Bool :=
  s.length == 32 && s.toList.all isHexLowerChar

def isSha256Hex (s : String) : Bool :=
  s.length == 64 && s.toList.all isHexLowerChar

private def isB64DataChar (c : Char) : Bool :=
  ('A' ≤ c && c ≤ 'Z') || ('a' ≤ c && c ≤ 'z') || ('0' ≤ c && c ≤ '9') || c == '+' || c == '/'

/-- Validate strict base64 text and compute decoded byte length without decoding. -/
def base64DecodedLen? (s : String) : Option Nat :=
  let cs := s.toList
  let n := cs.length
  if n % 4 != 0 || n > (maxBytes * 4 / 3 + 4) then none
  else if n == 0 then some 0
  else
    let rec checkChars : List Char → Bool
      | [] => true
      | ['='] => true
      | ['=', '='] => true
      | c :: rest => isB64DataChar c && checkChars rest
    if !checkChars cs then none
    else
      let pad :=
        if s.endsWith "==" then 2
        else if s.endsWith "=" then 1
        else 0
      some ((n / 4) * 3 - pad)

private def isCountJson (j : Json) (hi : Nat := maxU64) : Bool :=
  match asNat? j with
  | some n => n < hi
  | none => false

private def isSizeJson (j : Json) : Bool :=
  isCountJson j (maxBytes + 1)

private def isStrJson (j : Json) (cap : Nat := maxStrLen) : Bool :=
  match asStr? j with
  | some s => s.length ≤ cap
  | none => false

private def parseMajorVersion? : Json → Option Nat
  | j@(.num _) => asNat? j
  | .str s =>
    match s.splitOn "." with
    | maj :: _ => maj.toNat?
    | [] => none
  | _ => none

private def parseDims3 (j : Json) : Option (List Nat) :=
  match asArr? j with
  | some xs =>
    if xs.length != 3 then none
    else
      match xs.mapM asNat? with
      | some ds => if ds.all (fun x => x < maxU64) then some ds else none
      | none => none
  | none => none

private def mkIssue (line : Nat) (kind : IssueKind) (message : String) : ValidationIssue :=
  { line, kind, message }

/-- Validate a single JSON buffer/resource binding object and produce `(issues, spec?)`. -/
def validateBindingJson (line : Nat) (what : String) (isResource : Bool) (b : Json) :
    List ValidationIssue × Option BindingSpec :=
  match b with
  | .obj _ =>
    let errs0 : List ValidationIssue := []
    let idx? := jInt? b "index"
    let errs1 : List ValidationIssue := match idx? with
      | some i =>
        if i ≥ -1 && i < (maxIndex : Int) then errs0
        else errs0 ++ [mkIssue line .invalidBinding s!"{what}: index {i} out of range"]
      | none => errs0 ++ [mkIssue line .invalidBinding s!"{what}: missing or non-integer index"]
    let len? := jNat? b "length"
    let errs2 : List ValidationIssue := match len? with
      | some l =>
        if l ≤ maxBytes then errs1
        else errs1 ++ [mkIssue line .invalidBinding s!"{what}: length {l} exceeds MAX_BYTES"]
      | none => errs1 ++ [mkIssue line .invalidBinding s!"{what}: missing or invalid length"]
    let off? := match jGet? b "offset" with
      | none => some 0
      | some v => asNat? v
    let errs3 : List ValidationIssue := match off? with
      | some o =>
        if o ≤ maxBytes then errs2
        else errs2 ++ [mkIssue line .invalidBinding s!"{what}: offset {o} exceeds MAX_BYTES"]
      | none => errs2 ++ [mkIssue line .invalidBinding s!"{what}: invalid offset"]
    let alloc? := match jGet? b "alloc_length" with
      | none | some .null => some none
      | some v => (asNat? v).map some
    let errs4 : List ValidationIssue := match alloc? with
      | none => errs3 ++ [mkIssue line .invalidBinding s!"{what}: invalid alloc_length"]
      | some none => errs3
      | some (some a) =>
        let eA : List ValidationIssue := if a ≤ maxBytes then [] else
          [mkIssue line .invalidBinding s!"{what}: alloc_length {a} exceeds MAX_BYTES"]
        let eFit : List ValidationIssue := match off?, len? with
          | some o, some l =>
            if o + l ≤ a then []
            else [mkIssue line .invalidBinding s!"{what}: offset {o} + length {l} exceeds alloc_length {a}"]
          | _, _ => []
        errs3 ++ eA ++ eFit
    let errs5 : List ValidationIssue := match jGet? b "buffer_id" with
      | none => errs4
      | some v =>
        if isStrJson v then errs4
        else errs4 ++ [mkIssue line .invalidBinding s!"{what}: buffer_id is not a string"]
    let errs6 : List ValidationIssue := match jGet? b "data_valid" with
      | none => errs5
      | some v =>
        match asBool? v with
        | some _ => errs5
        | none => errs5 ++ [mkIssue line .invalidBinding s!"{what}: data_valid is not boolean"]
    let (errs7, dataLen?) : List ValidationIssue × Option Nat := match jGet? b "data" with
      | none | some .null => (errs6, none)
      | some (.str s) =>
        match base64DecodedLen? s with
        | none => (errs6 ++ [mkIssue line .invalidBinding s!"{what}: data is not valid base64"], none)
        | some n =>
          let eLen : List ValidationIssue := match len? with
            | some l =>
              if n ≤ l then []
              else [mkIssue line .invalidBinding s!"{what}: {n} snapshot bytes exceed length {l}"]
            | none => []
          (errs6 ++ eLen, some n)
      | some _ => (errs6 ++ [mkIssue line .invalidBinding s!"{what}: data is not base64 string"], none)
    let (errs8, beforeLen?) : List ValidationIssue × Option Nat := match jGet? b "data_before" with
      | none | some .null => (errs7, none)
      | some (.str s) =>
        match base64DecodedLen? s with
        | none => (errs7 ++ [mkIssue line .invalidBinding s!"{what}: data_before is not valid base64"], none)
        | some n =>
          let eLen : List ValidationIssue := match off? with
            | some o =>
              if n ≤ o then []
              else [mkIssue line .invalidBinding s!"{what}: {n} data_before bytes exceed offset {o}"]
            | none => []
          (errs7 ++ eLen, some n)
      | some _ => (errs7 ++ [mkIssue line .invalidBinding s!"{what}: data_before is not base64 string"], none)
    let errs9 : List ValidationIssue := match jGet? b "blob" with
      | none => errs8
      | some bl =>
        let eBoth : List ValidationIssue := if dataLen?.isSome || beforeLen?.isSome then
          [mkIssue line .invalidBinding s!"{what}: both base64 data and blob ref present"]
        else []
        let eShape : List ValidationIssue := match bl with
          | .obj _ =>
            let idOk := match jStr? bl "id" with
              | some id => isBlobId id
              | none => false
            let st? := jNat? bl "start"
            let ln? := jNat? bl "len"
            let eId : List ValidationIssue := if idOk then [] else
              [mkIssue line .invalidBinding s!"{what}: blob.id is not 32-char lowercase hex"]
            let eRange : List ValidationIssue := match st?, ln? with
              | some st, some ln =>
                if st > maxBytes || ln > maxBytes then
                  [mkIssue line .invalidBinding s!"{what}: blob start/len exceeds MAX_BYTES"]
                else
                  let eAlloc : List ValidationIssue := match alloc? with
                    | some (some a) =>
                      if st + ln ≤ a then []
                      else [mkIssue line .invalidBinding s!"{what}: blob ends at {st + ln}, beyond alloc_length {a}"]
                    | _ => []
                  let eOff : List ValidationIssue := match off? with
                    | some o =>
                      if st ≤ o && o ≤ st + ln then []
                      else [mkIssue line .invalidBinding s!"{what}: blob [{st}, {st + ln}) does not reach offset {o}"]
                    | none => []
                  eAlloc ++ eOff
              | _, _ => [mkIssue line .invalidBinding s!"{what}: blob missing start/len"]
            eId ++ eRange
          | _ => [mkIssue line .invalidBinding s!"{what}: blob is not an object"]
        errs8 ++ eBoth ++ eShape
    let (errs10, ext?) : List ValidationIssue × Option (Nat × Nat) := match jGet? b "extent" with
      | none | some .null => (errs9, none)
      | some (.arr arr) =>
        if arr.size == 2 then
          match asNat? arr[0]!, asNat? arr[1]! with
          | some lo, some hi =>
            let top := match alloc? with | some (some a) => a | _ => maxBytes
            if lo ≤ hi && hi ≤ top then (errs9, some (lo, hi))
            else (errs9 ++ [mkIssue line .invalidBinding s!"{what}: extent [{lo}, {hi}] out of bounds"], none)
          | _, _ => (errs9 ++ [mkIssue line .invalidBinding s!"{what}: extent elements not integers"], none)
        else (errs9 ++ [mkIssue line .invalidBinding s!"{what}: extent must be 2 elements"], none)
      | some _ => (errs9 ++ [mkIssue line .invalidBinding s!"{what}: extent is not a list"], none)
    let errs11 : List ValidationIssue := match jGet? b "snap" with
      | none => errs10
      | some (.str "gpu") => errs10
      | some _ => errs10 ++ [mkIssue line .invalidBinding s!"{what}: snap must be 'gpu'"]
    let (errs12, ga?) : List ValidationIssue × Option Nat := match jGet? b "gpu_address" with
      | none | some .null => (errs11, none)
      | some v =>
        match asNat? v with
        | some ga =>
          if ga < maxU64 then (errs11, some ga)
          else (errs11 ++ [mkIssue line .invalidBinding s!"{what}: gpu_address exceeds u64"], none)
        | none => (errs11 ++ [mkIssue line .invalidBinding s!"{what}: gpu_address is not u64"], none)
    let spec? := match idx?, len?, off?, alloc? with
      | some i, some l, some o, some al =>
        some { index := i, length := l, offset := o, allocLength := al,
               dataLen := dataLen?, dataBeforeLen := beforeLen?,
               extent := ext?, gpuAddress := ga?, isResource }
      | _, _, _, _ => none
    (errs12, spec?)
  | _ => ([mkIssue line .invalidBinding s!"{what} is not an object"], none)

/-- Extract pid from `origin` (`rec:pid=N ...`) as fallback when `pid` field is omitted. -/
def pidFromOrigin (origin : String) : Nat :=
  match (origin.splitOn " ").find? (·.startsWith "rec:pid=") with
  | some w => ((w.drop 8).toString.toNat?).getD 0
  | none => 0

private def isDigitsStr (s : String) : Bool :=
  !s.isEmpty && s.toList.all (fun c => '0' ≤ c && c ≤ '9')

/-- Validate extra JSON-only fields of a dispatch line and construct a `RecRecord`. -/
def parseAndCheckDispatchJson (line : Nat) (j : Json) : List ValidationIssue × Option RecRecord := Id.run do
  let mut errs : List ValidationIssue := []
  let mut fmt? : Option Nat := none
  match jGet? j "fmt" with
  | none => pure ()
  | some v =>
    match asNat? v with
    | some n => fmt? := some n
    | none => errs := errs ++ [mkIssue line .invalidSchemaVersion "fmt is not a non-negative integer"]
  let mut kernel : String := ""
  match jGet? j "kernel" with
  | some (.str s) =>
    if s.isEmpty || s.length > maxStrLen then
      errs := errs ++ [mkIssue line .missingField "kernel is empty or too long"]
    kernel := s
  | _ =>
    errs := errs ++ [mkIssue line .missingField "missing required string field 'kernel'"]
  let mut origin : String := ""
  match jGet? j "origin" with
  | none | some .null => pure ()
  | some (.str s) =>
    if s.length > maxStrLen then
      errs := errs ++ [mkIssue line .invalidField "origin exceeds MAX_STR"]
    origin := s
  | some _ =>
    errs := errs ++ [mkIssue line .invalidField "origin is not a string"]
  let mut dispatchKind : String := "threadgroups"
  match jGet? j "dispatch_kind" with
  | none => pure ()
  | some (.str s) =>
    if !knownDispatchKinds.contains s then
      errs := errs ++ [mkIssue line .invalidField s!"unknown dispatch_kind '{s}'"]
    dispatchKind := s
  | some _ =>
    errs := errs ++ [mkIssue line .invalidField "dispatch_kind is not a string"]
    dispatchKind := ""
  let mut libraryKind : String := "unknown"
  match jGet? j "library_kind" with
  | none => pure ()
  | some (.str s) =>
    if !knownLibraryKinds.contains s then
      errs := errs ++ [mkIssue line .invalidField s!"unknown library_kind '{s}'"]
    libraryKind := s
  | some _ =>
    errs := errs ++ [mkIssue line .invalidField "library_kind is not a string"]
    libraryKind := ""
  let mut seq : Nat := 0
  match jGet? j "seq" with
  | some v =>
    match asNat? v with
    | some n =>
      if n ≥ maxU64 then
        errs := errs ++ [mkIssue line .invalidField "seq exceeds u64"]
      seq := n
    | none =>
      errs := errs ++ [mkIssue line .invalidField "seq is not a non-negative integer"]
  | none =>
    errs := errs ++ [mkIssue line .missingField "missing required field 'seq'"]
  let mut pid : Nat := pidFromOrigin origin
  match jGet? j "pid" with
  | none => pure ()
  | some v =>
    match asNat? v with
    | some n =>
      if n ≥ maxU64 then
        errs := errs ++ [mkIssue line .invalidField "pid exceeds u64"]
      pid := n
    | none =>
      errs := errs ++ [mkIssue line .invalidField "pid is not a non-negative integer"]
      pid := 0
  let mut epoch : Nat := 0
  match jGet? j "epoch" with
  | none => pure ()
  | some v =>
    match asNat? v with
    | some n =>
      if n ≥ maxU64 then
        errs := errs ++ [mkIssue line .invalidField "epoch exceeds u64"]
      epoch := n
    | none =>
      errs := errs ++ [mkIssue line .invalidField "epoch is not a non-negative integer"]
  let mut grid : List Nat := []
  match jGet? j "grid" with
  | none =>
    errs := errs ++ [mkIssue line .missingField "missing required field 'grid'"]
  | some v =>
    match parseDims3 v with
    | some ds => grid := ds
    | none => errs := errs ++ [mkIssue line .invalidField "grid is not 3 u64 sizes"]
  let tgField := (jGet? j "threads_per_threadgroup").orElse fun () => jGet? j "threadgroup"
  let mut threadgroup : List Nat := []
  match tgField with
  | none =>
    errs := errs ++ [mkIssue line .missingField "missing required field 'threads_per_threadgroup' / 'threadgroup'"]
  | some v =>
    match parseDims3 v with
    | some ds => threadgroup := ds
    | none => errs := errs ++ [mkIssue line .invalidField "threads_per_threadgroup is not 3 u64 sizes"]
  -- Check source / source_blob / linked_blob
  match jGet? j "source_blob" with
  | none => pure ()
  | some (.str s) =>
    if !isBlobId s then
      errs := errs ++ [{ line, kind := .invalidField, message := "source_blob is not a 32-char lowercase hex blob id" }]
    match jGet? j "source" with
    | some (.str _) =>
      errs := errs ++ [{ line, kind := .invalidField, message := "both source and source_blob present" }]
    | _ => pure ()
  | some _ =>
    errs := errs ++ [{ line, kind := .invalidField, message := "source_blob is not a string" }]
  match jGet? j "source" with
  | none | some .null => pure ()
  | some (.str s) =>
    if s.length > maxSourceLen then
      errs := errs ++ [{ line, kind := .invalidField, message := "source exceeds MAX_SOURCE" }]
  | some _ =>
    errs := errs ++ [{ line, kind := .invalidField, message := "source is not a string" }]
  match jGet? j "linked_blob" with
  | none => pure ()
  | some (.str s) =>
    if !isBlobId s then
      errs := errs ++ [{ line, kind := .invalidField, message := "linked_blob is not a 32-char lowercase hex blob id" }]
  | some _ =>
    errs := errs ++ [{ line, kind := .invalidField, message := "linked_blob is not a string" }]
  -- Validate threadgroup_memory
  match jGet? j "threadgroup_memory" with
  | none => pure ()
  | some (.obj kvs) =>
    for (k, v) in kvs.toList do
      if !isDigitsStr k || !isSizeJson v then
        errs := errs ++ [{ line, kind := .invalidField, message := s!"threadgroup_memory[{k}] is not digit-index -> byte count" }]
  | some _ =>
    errs := errs ++ [{ line, kind := .invalidField, message := "threadgroup_memory is not an object" }]
  -- Validate bytes_args
  let mut bytesLens : List (Nat × Nat) := []
  match jGet? j "bytes_args" with
  | none => pure ()
  | some (.arr arr) =>
    let mut i := 0
    for item in arr.toList do
      match jNat? item "index", jStr? item "data" with
      | some idx, some b64 =>
        if idx ≥ maxIndex then
          errs := errs ++ [{ line, kind := .invalidField, message := s!"bytes_args[{i}]: index out of range" }]
        else
          match base64DecodedLen? b64 with
          | none =>
            errs := errs ++ [{ line, kind := .invalidField, message := s!"bytes_args[{i}]: data is not valid base64" }]
          | some n =>
            if bytesLens.any (fun p => p.1 == idx) then
              errs := errs ++ [{ line, kind := .invalidField, message := s!"two bytes_args at index {idx}" }]
            bytesLens := (idx, n) :: bytesLens
      | _, _ =>
        errs := errs ++ [mkIssue line .invalidField s!"bytes_args[{i}] is not (index, data)"]
      i := i + 1
  | some _ =>
    errs := errs ++ [{ line, kind := .invalidField, message := "bytes_args is not a list" }]
  -- Validate buffers & resources bindings
  let mut bindings : List BindingSpec := []
  let mut bufLens : List (Int × Nat) := []
  let mut resLens : List (String × Nat) := []
  for (key, isRes) in [("buffers", false), ("resources", true)] do
    match jGet? j key with
    | none => pure ()
    | some (.arr arr) =>
      let mut i := 0
      for b in arr.toList do
        let (bErrs, spec?) := validateBindingJson line s!"{key}[{i}]" isRes b
        errs := errs ++ bErrs
        if let some sp := spec? then
          if !isRes then
            if bufLens.any (fun p => p.1 == sp.index) then
              errs := errs ++ [{ line, kind := .invalidBinding, message := s!"two buffers at index {sp.index}" }]
            bufLens := (sp.index, sp.length) :: bufLens
          if let some bid := jStrNE? b "buffer_id" then
            resLens := (bid, sp.length) :: resLens
          bindings := bindings ++ [sp]
        i := i + 1
    | some _ =>
      errs := errs ++ [{ line, kind := .invalidBinding, message := s!"{key} is not a list" }]
  -- Validate pointer_fixups
  match jGet? j "pointer_fixups" with
  | none => pure ()
  | some (.arr arr) =>
    let mut i := 0
    for fx in arr.toList do
      let size? : Option Nat := match jStr? fx "in" with
        | some "bytes" =>
          match jNat? fx "index" with
          | some idx => (bytesLens.find? (fun p => p.1 == idx)).map (·.2)
          | none => none
        | some "buffer" =>
          match jInt? fx "index" with
          | some idx => (bufLens.find? (fun p => p.1 == idx)).map (·.2)
          | none => none
        | some "resource" =>
          match jStr? fx "buffer" with
          | some buf =>
            let matches_ := resLens.filter (fun p => p.1 == buf)
            if matches_.isEmpty then none
            else some (matches_.foldl (fun acc p => max acc p.2) 0)
          | none => none
        | _ => none
      let okFx := match jNat? fx "offset", jNat? fx "target_offset", jGet? fx "target", size? with
        | some off, some toff, some tgt, some sz =>
          off ≤ maxBytes && toff ≤ maxBytes && isStrJson tgt && off + 8 ≤ sz
        | _, _, _, _ => false
      if !okFx then
        errs := errs ++ [{ line, kind := .invalidBinding,
                           message := s!"pointer_fixups[{i}] does not patch 8 bytes of a recorded binding" }]
      i := i + 1
  | some _ =>
    errs := errs ++ [{ line, kind := .invalidBinding, message := "pointer_fixups is not a list" }]
  let recObj : RecRecord := {
    line, kind := .dispatch, pid, epoch, seq, fmt := fmt?,
    kernel, dispatchKind, libraryKind, grid, threadgroup, bindings
  }
  return (errs, some recObj)

def parseAndCheckMetaJson (line : Nat) (j : Json) : List ValidationIssue × Option RecRecord := Id.run do
  let mut errs : List ValidationIssue := []
  let mut phase : String := ""
  match jStr? j "phase" with
  | some p => phase := p
  | none => errs := errs ++ [mkIssue line .missingField "meta line missing string 'phase'"]
  let pid := jNat j "pid"
  let epoch := jNat j "epoch"
  let mut fmtMaj : Option Nat := none
  let mut reqs : List String := []
  if phase == "start" then
    match jGet? j "format" with
    | none => pure ()
    | some (.str s) =>
      if s != formatName then
        errs := errs ++ [mkIssue line .invalidSchemaVersion s!"unexpected format '{s}'"]
    | some _ =>
      errs := errs ++ [mkIssue line .invalidSchemaVersion "format is not a string"]
    match jGet? j "format_version" with
    | none => pure ()
    | some v =>
      match parseMajorVersion? v with
      | some maj => fmtMaj := some maj
      | none => errs := errs ++ [mkIssue line .invalidSchemaVersion "invalid format_version"]
    match jGet? j "requires" with
    | none | some .null => pure ()
    | some (.arr arr) =>
      for item in arr.toList do
        match asStr? item with
        | some f => reqs := reqs ++ [f]
        | none => errs := errs ++ [mkIssue line .unsupportedFeature "requires entry is not a string"]
    | some _ =>
      errs := errs ++ [mkIssue line .unsupportedFeature "requires is not a list"]
  else if phase == "extent" then
    match jNat? j "seq_lo", jNat? j "seq_hi" with
    | some lo, some hi =>
      if lo > hi then
        errs := errs ++ [mkIssue line .invalidField "extent line: seq_lo is above seq_hi"]
    | _, _ =>
      errs := errs ++ [mkIssue line .missingField "extent line needs seq_lo and seq_hi"]
  else if phase == "library" then
    match jStr? j "sha256" with
    | some h =>
      if !isSha256Hex h then
        errs := errs ++ [mkIssue line .invalidField "library line: sha256 is not 64 lowercase hex chars"]
    | none =>
      errs := errs ++ [mkIssue line .missingField "library line missing sha256"]
    match jGet? j "size" with
    | some v =>
      if !isSizeJson v then
        errs := errs ++ [mkIssue line .invalidField "library line: invalid size"]
    | none =>
      errs := errs ++ [mkIssue line .missingField "library line missing size"]
  else if phase == "mark" then
    match jGet? j "label" with
    | some v =>
      if !isStrJson v maxMarkStrLen then
        errs := errs ++ [mkIssue line .invalidField "mark line: label exceeds MAX_MARK_STR"]
    | none =>
      errs := errs ++ [mkIssue line .missingField "mark line missing label"]
  let recObj : RecRecord := {
    line, kind := .metaRec, pid, epoch, metaPhase := phase,
    formatVersionMajor := fmtMaj, requires := reqs
  }
  return (errs, some recObj)

def parseAndCheckEventJson (line : Nat) (j : Json) : List ValidationIssue × Option RecRecord := Id.run do
  let mut errs : List ValidationIssue := []
  let mut ev : String := ""
  match jStr? j "ev" with
  | some s => ev := s
  | none => errs := errs ++ [mkIssue line .missingField "event line missing string 'ev'"]
  let mut n : Nat := 0
  match jNat? j "n" with
  | some x => n := x
  | none => errs := errs ++ [mkIssue line .missingField "event line missing non-negative integer 'n'"]
  let pid := jNat j "pid"
  let epoch := jNat j "epoch"
  let recObj : RecRecord := {
    line, kind := .event, pid, epoch, seq := n, eventKind := ev
  }
  return (errs, some recObj)

def parseAndCheckGpuOrAfterJson (line : Nat) (kind : RecordKind) (j : Json) :
    List ValidationIssue × Option RecRecord := Id.run do
  let mut errs : List ValidationIssue := []
  let pid := jNat j "pid"
  let epoch := jNat j "epoch"
  let mut seq : Nat := 0
  match jNat? j "seq" with
  | some s => seq := s
  | none =>
    if !(kind == RecordKind.gpu && (jGet? j "icb_call").isSome) then
      errs := errs ++ [mkIssue line .missingField s!"{kind.toString} line missing seq"]
  if kind == RecordKind.gpu && (jGet? j "icb_call").isNone then
    match jStr? j "buffer", jGet? j "start" with
    | some _, some st =>
      if !isSizeJson st then
        errs := errs ++ [mkIssue line .invalidField "gpu line: invalid start"]
    | _, _ =>
      errs := errs ++ [mkIssue line .missingField "gpu line missing buffer or start"]
  else if kind == RecordKind.after then
    match jInt? j "index" with
    | some _ => pure ()
    | none =>
      errs := errs ++ [mkIssue line .missingField "after line missing integer index"]
  match jGet? j "data" with
  | none | some .null => pure ()
  | some (.str s) =>
    if (base64DecodedLen? s).isNone then
      errs := errs ++ [mkIssue line .invalidField s!"{kind.toString} line: data is not valid base64"]
  | some _ =>
    errs := errs ++ [mkIssue line .invalidField s!"{kind.toString} line: data is not a string"]
  match jGet? j "blob" with
  | none | some .null => pure ()
  | some (.str s) =>
    if !isBlobId s then
      errs := errs ++ [mkIssue line .invalidField s!"{kind.toString} line: blob is not a 32-char lowercase hex id"]
  | some _ =>
    errs := errs ++ [mkIssue line .invalidField s!"{kind.toString} line: blob is not a string"]
  let recObj : RecRecord := { line, kind, pid, epoch, seq }
  return (errs, some recObj)

/-- Split text into `(1-based line number, trimmed non-empty line)` pairs. -/
def splitNonEmptyLines (text : String) : List (Nat × String) :=
  let rawLines := text.splitOn "\n"
  let rec go (no : Nat) : List String → List (Nat × String)
    | [] => []
    | l :: rest =>
      let t := l.trimAscii.toString
      if t.isEmpty then go (no + 1) rest
      else (no, t) :: go (no + 1) rest
  go 1 rawLines

/-- Validate a complete JSONL recording stream (dispatches, meta, events, gpu, or after).
A malformed last non-empty line is reported as a `truncatedTrailingLine` gap (the
recording-format torn-last-line policy), whereas any malformed non-final line is an error. -/
def validateJsonl (text : String) (kind : RecordKind := .dispatch) : ValidationReport :=
  let lines := splitNonEmptyLines text
  let total := lines.length
  let rec processLines (idx : Nat) (extraErrs extraGaps : List ValidationIssue)
      (recsRev : List RecRecord) : List (Nat × String) →
      (List ValidationIssue × List ValidationIssue × List RecRecord)
    | [] => (extraErrs, extraGaps, recsRev.reverse)
    | (lineNo, raw) :: rest =>
      let isLast := rest.isEmpty
      match AIRLean.Verdict.JsonLax.parse raw with
      | .error e =>
        if isLast then
          let gap : ValidationIssue := {
            line := lineNo, kind := .truncatedTrailingLine,
            message := s!"line {lineNo}: truncated trailing line dropped ({e})",
            isGap := true
          }
          processLines (idx + 1) extraErrs (extraGaps ++ [gap]) recsRev rest
        else
          let err : ValidationIssue := {
            line := lineNo, kind := .invalidJson,
            message := s!"line {lineNo}: invalid JSON ({e})",
            isGap := false
          }
          processLines (idx + 1) (extraErrs ++ [err]) extraGaps recsRev rest
      | .ok j =>
        match j with
        | .obj _ =>
          let (lineErrs, rec?) := match kind with
            | .dispatch => parseAndCheckDispatchJson lineNo j
            | .metaRec => parseAndCheckMetaJson lineNo j
            | .event => parseAndCheckEventJson lineNo j
            | .gpu => parseAndCheckGpuOrAfterJson lineNo .gpu j
            | .after => parseAndCheckGpuOrAfterJson lineNo .after j
            | .unknown s => ([{ line := lineNo, kind := .unknownKind, message := s!"unknown kind '{s}'" }], none)
          let recsRev' := match rec? with | some r => r :: recsRev | none => recsRev
          processLines (idx + 1) (extraErrs ++ lineErrs) extraGaps recsRev' rest
        | _ =>
          let err : ValidationIssue := {
            line := lineNo, kind := .notObject,
            message := s!"line {lineNo}: JSON value is not an object",
            isGap := false
          }
          processLines (idx + 1) (extraErrs ++ [err]) extraGaps recsRev rest
  let (parseErrs, parseGaps, recs) := processLines 0 [] [] [] lines
  let structRep := validateRecords recs
  -- Deduplicate overlapping field errors (keep parseErrs + structural seq errors/gaps + unknown/schema errors)
  let seqAndSchemaErrs := structRep.errors.filter fun i =>
    i.kind == .duplicateSeq || i.kind == .nonMonotonicSeq ||
    i.kind == .invalidSchemaVersion || i.kind == .unsupportedFeature || i.kind == .unknownKind
  -- Also check duplicate event (pid, epoch, n) when kind == .event
  let eventDupErrs :=
    if kind == .event then
      let rec checkEv (seen : List (Nat × Nat × Nat)) : List RecRecord → List ValidationIssue
        | [] => []
        | r :: rest =>
          let k := (r.pid, r.epoch, r.seq)
          if r.epoch != 0 && seen.contains k then
            { line := r.line, kind := .duplicateSeq,
              message := s!"duplicate event n {r.seq} for pid {r.pid} (epoch {r.epoch})" } ::
              checkEv seen rest
          else
            checkEv (k :: seen) rest
      checkEv [] recs
    else []
  { errors := parseErrs ++ seqAndSchemaErrs ++ eventDupErrs,
    gaps := parseGaps ++ structRep.gaps,
    lineCount := total,
    recordCount := recs.length }

end AIRLean.Rec.Validate
