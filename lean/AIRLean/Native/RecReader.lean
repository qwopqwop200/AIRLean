import Lean.Data.Json
import AIRLean.JsonUtil
import AIRLean.Verdict.JsonLax
import AIRLean.Rec.Blobs
import AIRLean.Rec.Info

/-!
# Pure Lean 4 Recording-v2 Reader & Dispatch Filter (`AIRLean.Native.RecReader`)

100% pure, total Lean 4 recording-v2 JSONL parser, schema-compatible `DispatchRec`
serializer/deserializer, deterministic dispatch filter (glob/pattern kernel allow/deny,
mark window, per-kernel cap, deterministic shard partition), and IO helpers for
reading recording files and resolving `.blobs` content-addressed byte ranges.

TCB / proof invariants:
- Zero `sorry`, zero `partial def`, zero `unsafe`/`extern`/`implemented_by`/`native_decide`.
- Standard 3 axioms only (`propext`, `Classical.choice`, `Quot.sound`).

Headline theorems (for `AxiomAudit.lean`):
- `filterDispatches_length_le`
- `filterDispatches_respects_kernel_allow`
- `filterDispatches_respects_skip`
- `filterDispatches_shard_disjoint`
- `filterDispatches_maxPerKernel_bound`
- `parseRecordingText_empty`
-/

namespace AIRLean.Native.RecReader
open Lean
open AIRLean.JsonUtil

/-! ## Core Recording-v2 Structures -/

/-- A buffer or resource binding on a recorded dispatch (`airlean.dispatch.BufferBinding`). -/
structure BufferBinding where
  index : Int := 0
  length : Nat := 0
  offset : Nat := 0
  bufferId : String := ""
  allocLength : Option Nat := none
  dataB64 : Option String := none
  dataValid : Bool := false
  logicalLength : Option Nat := none
  gpuAddress : Option Nat := none
  dataBeforeB64 : Option String := none
  extent : Option (Nat × Nat) := none
  extentSrc : Option String := none
  blobId : Option String := none
  blobStart : Nat := 0
  blobLen : Nat := 0
  snap : Option String := none
  extra : List (String × String) := []
  deriving Repr, BEq, DecidableEq

/-- An inline `setBytes` argument (`airlean.dispatch.BytesBinding`). -/
structure BytesArg where
  index : Nat := 0
  dataB64 : String := ""
  attributeStride : Option Nat := none
  deriving Repr, BEq, DecidableEq

/-- A recorded compute dispatch (`airlean.dispatch.Dispatch`). -/
structure DispatchRec where
  kernel : String := ""
  libraryKind : String := "unknown"
  libraryPath : Option String := none
  source : Option String := none
  sourceBlob : Option String := none
  compileOptionsJson : String := "{}"
  functionConstantsJson : String := "{}"
  dispatchKind : String := "threadgroups"
  grid : Nat × Nat × Nat := (1, 1, 1)
  threadsPerThreadgroup : Nat × Nat × Nat := (1, 1, 1)
  threadgroupMemory : List (String × Nat) := []
  buffers : List BufferBinding := []
  bytesArgs : List BytesArg := []
  origin : String := ""
  seq : Nat := 0
  commandBuffer : Nat := 0
  pid : Nat := 0
  epoch : Nat := 0
  resources : List BufferBinding := []
  pointerFixupsJson : List String := []
  nilBuffers : List Nat := []
  fmt : Option Nat := none
  extra : List (String × String) := []
  deriving Repr, BEq, DecidableEq

/-- A recorded `mtlrec_mark(label)` entry from `.meta.jsonl`. -/
structure MarkRec where
  label : String := ""
  seq : Nat := 0
  pid : Nat := 0
  epoch : Nat := 0
  tsNs : Option Nat := none
  deriving Repr, BEq, DecidableEq

/-- A metadata entry from `.meta.jsonl` (`start`, `exit`, `exec`, `library`, `invalid`, `note`, ...). -/
structure MetaRec where
  phase : String := ""
  pid : Nat := 0
  epoch : Nat := 0
  format : Option String := none
  formatVersion : Option String := none
  requires : List String := []
  dispatches : Option Nat := none
  libraryPath : Option String := none
  sha256 : Option String := none
  noteWhat : Option String := none
  rawJson : String := "{}"
  deriving Repr, BEq, DecidableEq

/-- Summary of a parsed recording. -/
structure RecordingSummary where
  dispatchCount : Nat := 0
  uniqueKernels : List String := []
  pids : List Nat := []
  markLabels : List String := []
  metaCount : Nat := 0
  warningCount : Nat := 0
  formatVersion : Option String := none
  deriving Repr, BEq, DecidableEq

/-- Options controlling `filterDispatches`. -/
structure FilterOpts where
  kernels : List String := []
  skipKernels : List String := []
  afterMark : Option String := none
  beforeMark : Option String := none
  maxPerKernel : Option Nat := none
  shardIdx : Option Nat := none
  shardTotal : Option Nat := none
  deriving Repr, BEq, DecidableEq

/-- Tagged result of parsing a single recording JSONL line. -/
inductive RecordEntry where
  | blank
  | dispatch (d : DispatchRec)
  | metaRec (m : MetaRec)
  | mark (mk : MarkRec)
  | blob (id : String) (start : Nat) (len : Nat) (rawJson : String)
  | event (ev : String) (pid : Nat) (epoch : Nat) (n : Nat) (rawJson : String)
  deriving Repr, BEq, DecidableEq

/-! ## JSON Helpers -/

private def parseDim3 (j : Json) (k : String) : Except String (Nat × Nat × Nat) :=
  match jGet? j k with
  | none => .ok (1, 1, 1)
  | some (.arr arr) =>
    let xs := arr.toList
    match xs with
    | [] => .ok (1, 1, 1)
    | [a] =>
      match asNat? a with
      | some x => .ok (x, 1, 1)
      | none => .error s!"{k}: expected non-negative integer"
    | [a, b] =>
      match asNat? a, asNat? b with
      | some x, some y => .ok (x, y, 1)
      | _, _ => .error s!"{k}: expected non-negative integers"
    | [a, b, c] =>
      match asNat? a, asNat? b, asNat? c with
      | some x, some y, some z => .ok (x, y, z)
      | _, _, _ => .error s!"{k}: expected non-negative integers"
    | _ => .error s!"{k}: expected at most 3 dimensions"
  | some _ => .error s!"{k}: expected JSON array"

private def pidOfOrigin (origin : String) : Nat :=
  let rec go : List String → Nat
    | [] => 0
    | w :: ws =>
      if w.startsWith "rec:pid=" then
        ((w.drop 8).toString.toNat?).getD 0
      else
        go ws
  go (origin.splitOn " ")

private def bindingKnownKeys : List String :=
  [ "index", "length", "offset", "buffer_id", "alloc_length", "data", "data_valid",
    "logical_length", "gpu_address", "data_before", "extent", "extent_src", "blob", "snap" ]

private def dispatchKnownKeys : List String :=
  [ "kernel", "library_kind", "library_path", "source", "source_blob", "compile_options",
    "function_constants", "dispatch_kind", "grid", "threads_per_threadgroup",
    "threadgroup_memory", "buffers", "bytes_args", "origin", "seq", "command_buffer",
    "pid", "epoch", "resources", "pointer_fixups", "nil_buffers", "fmt" ]

private def extractExtra (j : Json) (known : List String) : List (String × String) :=
  (jObjEntries j).filterMap fun (k, v) =>
    if known.contains k then none else some (k, v.compress)

private def parseJsonOrNull (s : String) : Json :=
  match AIRLean.Verdict.JsonLax.parse s with
  | .ok j => j
  | .error _ => .null

private def parseJsonOrObj (s : String) : Json :=
  match AIRLean.Verdict.JsonLax.parse s with
  | .ok j => j
  | .error _ => Json.mkObj []

/-! ## BufferBinding & BytesArg JSON Codecs -/

def BufferBinding.fromJson (j : Json) : Except String BufferBinding := do
  match j with
  | .obj _ =>
    let idx ← match jInt? j "index" with
      | some i => pure i
      | none => .error "buffer binding missing integer 'index'"
    let len ← match jNat? j "length" with
      | some n => pure n
      | none => .error "buffer binding missing non-negative integer 'length'"
    let extent? : Option (Nat × Nat) :=
      match jGet? j "extent" with
      | some (.arr #[a, b]) =>
        match asNat? a, asNat? b with
        | some lo, some hi => some (lo, hi)
        | _, _ => none
      | _ => none
    let (blobId?, blobStart, blobLen) : Option String × Nat × Nat :=
      match jGet? j "blob" with
      | some bObj@(.obj _) =>
        (jStr? bObj "id", jNat bObj "start", jNat bObj "len")
      | some (.str s) => (some s, 0, len)
      | _ => (none, 0, 0)
    .ok {
      index := idx
      length := len
      offset := jNat j "offset"
      bufferId := jStr j "buffer_id"
      allocLength := jNat? j "alloc_length"
      dataB64 := jStr? j "data"
      dataValid := jBool j "data_valid"
      logicalLength := jNat? j "logical_length"
      gpuAddress := jNat? j "gpu_address"
      dataBeforeB64 := jStr? j "data_before"
      extent := extent?
      extentSrc := jStr? j "extent_src"
      blobId := blobId?
      blobStart := blobStart
      blobLen := blobLen
      snap := jStr? j "snap"
      extra := extractExtra j bindingKnownKeys
    }
  | _ => .error "buffer binding must be a JSON object"

def BufferBinding.toJson (b : BufferBinding) : Json :=
  let base : List (String × Json) := [
    ("index", Json.num b.index),
    ("length", Json.num b.length),
    ("offset", Json.num b.offset),
    ("buffer_id", .str b.bufferId),
    ("alloc_length", jOptNat b.allocLength),
    ("data", jOptStr b.dataB64),
    ("data_valid", .bool b.dataValid),
    ("logical_length", jOptNat b.logicalLength),
    ("gpu_address", jOptNat b.gpuAddress),
    ("data_before", jOptStr b.dataBeforeB64),
    ("extent", jOpt (fun (lo, hi) => .arr #[Json.num lo, Json.num hi]) b.extent),
    ("extent_src", jOptStr b.extentSrc)
  ]
  let blobFields := jOptField "blob"
    (fun bid => Json.mkObj [("id", .str bid), ("start", Json.num b.blobStart), ("len", Json.num b.blobLen)])
    b.blobId
  let snapFields := jOptField "snap" .str b.snap
  let extraFields : List (String × Json) :=
    b.extra.map fun (k, v) => (k, parseJsonOrNull v)
  Json.mkObj (base ++ blobFields ++ snapFields ++ extraFields)

def BytesArg.fromJson (j : Json) : Except String BytesArg := do
  match j with
  | .obj _ =>
    let idx ← match jNat? j "index" with
      | some n => pure n
      | none => .error "bytes_args entry missing non-negative integer 'index'"
    let data ← match jStr? j "data" with
      | some s => pure s
      | none => .error "bytes_args entry missing string 'data'"
    .ok {
      index := idx
      dataB64 := data
      attributeStride := jNat? j "attribute_stride"
    }
  | _ => .error "bytes_args entry must be a JSON object"

def BytesArg.toJson (b : BytesArg) : Json :=
  let base : List (String × Json) := [
    ("index", Json.num b.index),
    ("data", .str b.dataB64)
  ]
  Json.mkObj (base ++ jOptField "attribute_stride" (fun n => Json.num n) b.attributeStride)

/-! ## DispatchRec JSON Codec (compatible with `airlean.dispatch.Dispatch`) -/

private def parseBindingsArray (j : Json) (k : String) : Except String (List BufferBinding) :=
  match jFirst? j [k] with
  | none => .ok []
  | some (.arr arr) => arr.toList.mapM BufferBinding.fromJson
  | some _ => .error s!"{k}: expected JSON array"

private def parseBytesArgsArray (j : Json) : Except String (List BytesArg) :=
  match jFirst? j ["bytes_args"] with
  | none => .ok []
  | some (.arr arr) => arr.toList.mapM BytesArg.fromJson
  | some _ => .error "bytes_args: expected JSON array"

private def parseTgMem (j : Json) : List (String × Nat) :=
  (jObjEntries (jGet j "threadgroup_memory")).filterMap fun (k, v) => (asNat? v).map fun n => (k, n)

private def parsePointerFixups (j : Json) : List String :=
  (jArr j "pointer_fixups").map Json.compress

/-- Deserialize a `DispatchRec` from a `Lean.Json` object (full `airlean.dispatch.Dispatch` schema). -/
def DispatchRec.fromJson (j : Json) : Except String DispatchRec := do
  match j with
  | .obj _ =>
    let kernel ← match jStr? j "kernel" with
      | some k => pure k
      | none => .error "dispatch missing string 'kernel'"
    let grid ← parseDim3 j "grid"
    let tpt ← parseDim3 j "threads_per_threadgroup"
    let bufs ← parseBindingsArray j "buffers"
    let ress ← parseBindingsArray j "resources"
    let bargs ← parseBytesArgsArray j
    let origin := jStr j "origin"
    let pid := jNat j "pid" (pidOfOrigin origin)
    let compOpts := match jGet? j "compile_options" with
      | some v => v.compress
      | none => "{}"
    let funcConsts := match jGet? j "function_constants" with
      | some v => v.compress
      | none => "{}"
    .ok {
      kernel := kernel
      libraryKind := jStr j "library_kind" "unknown"
      libraryPath := jStr? j "library_path"
      source := jStr? j "source"
      sourceBlob := jStr? j "source_blob"
      compileOptionsJson := compOpts
      functionConstantsJson := funcConsts
      dispatchKind := jStr j "dispatch_kind" "threadgroups"
      grid := grid
      threadsPerThreadgroup := tpt
      threadgroupMemory := parseTgMem j
      buffers := bufs
      bytesArgs := bargs
      origin := origin
      seq := jNat j "seq"
      commandBuffer := jNat j "command_buffer"
      pid := pid
      epoch := jNat j "epoch"
      resources := ress
      pointerFixupsJson := parsePointerFixups j
      nilBuffers := jNatList j "nil_buffers"
      fmt := jNat? j "fmt"
      extra := extractExtra j dispatchKnownKeys
    }
  | _ => .error "dispatch must be a JSON object"

/-- Serialize a `DispatchRec` to `Lean.Json` matching `airlean.dispatch.Dispatch.to_dict()`. -/
def DispatchRec.toJson (d : DispatchRec) : Json :=
  let (gx, gy, gz) := d.grid
  let (tx, ty, tz) := d.threadsPerThreadgroup
  let base : List (String × Json) := [
    ("kernel", .str d.kernel),
    ("library_kind", .str d.libraryKind),
    ("library_path", jOptStr d.libraryPath),
    ("source", jOptStr d.source),
    ("compile_options", parseJsonOrObj d.compileOptionsJson),
    ("function_constants", parseJsonOrObj d.functionConstantsJson),
    ("dispatch_kind", .str d.dispatchKind),
    ("grid", .arr #[Json.num gx, Json.num gy, Json.num gz]),
    ("threads_per_threadgroup", .arr #[Json.num tx, Json.num ty, Json.num tz]),
    ("threadgroup_memory", Json.mkObj (d.threadgroupMemory.map fun (k, n) => (k, Json.num n))),
    ("buffers", .arr (d.buffers.map BufferBinding.toJson).toArray),
    ("bytes_args", .arr (d.bytesArgs.map BytesArg.toJson).toArray),
    ("origin", .str d.origin),
    ("seq", Json.num d.seq),
    ("command_buffer", Json.num d.commandBuffer),
    ("pid", Json.num d.pid),
    ("epoch", Json.num d.epoch),
    ("resources", .arr (d.resources.map BufferBinding.toJson).toArray),
    ("pointer_fixups", .arr (d.pointerFixupsJson.map parseJsonOrObj).toArray),
    ("nil_buffers", jNatArr d.nilBuffers)
  ]
  let srcBlobField := jOptField "source_blob" .str d.sourceBlob
  let fmtField := jOptField "fmt" (fun n => Json.num n) d.fmt
  let extraFields : List (String × Json) :=
    d.extra.map fun (k, v) => (k, parseJsonOrNull v)
  Json.mkObj (base ++ srcBlobField ++ fmtField ++ extraFields)

/-! ## Meta, Mark, Event, Blob & Line Parsers -/

private def parseMarkRec (j : Json) : MarkRec :=
  {
    label := jStr j "label"
    seq := jNat j "seq"
    pid := jNat j "pid"
    epoch := jNat j "epoch"
    tsNs := jNat? j "ts_ns"
  }

private def parseMetaRec (phase : String) (j : Json) : MetaRec :=
  {
    phase := phase
    pid := jNat j "pid"
    epoch := jNat j "epoch"
    format := jStr? j "format"
    formatVersion := jStr? j "format_version"
    requires := jStrList j "requires"
    dispatches := jNat? j "dispatches"
    libraryPath := jStr? j "path"
    sha256 := jStr? j "sha256"
    noteWhat := jStr? j "what"
    rawJson := j.compress
  }

/-- Parse a single recording-v2 JSONL line (`dispatch`, `meta`, `mark`, `blob`, `event`, or blank). -/
def parseRecordingLine (line : String) : Except String RecordEntry :=
  let trimmed := line.trimAscii.toString
  if trimmed.isEmpty then
    .ok .blank
  else
    match AIRLean.Verdict.JsonLax.parse trimmed with
    | .error e => .error s!"invalid JSON: {e}"
    | .ok j =>
      match j with
      | .obj _ =>
        match jStr? j "phase" with
        | some "mark" => .ok (.mark (parseMarkRec j))
        | some phase => .ok (.metaRec (parseMetaRec phase j))
        | none =>
          match jStr? j "ev" with
          | some ev =>
            .ok (.event ev (jNat j "pid") (jNat j "epoch") (jNat j "n") j.compress)
          | none =>
            match jStr? j "kernel" with
            | some _ => (DispatchRec.fromJson j).map RecordEntry.dispatch
            | none =>
              match jGet? j "blob" with
              | some (.str bid) =>
                .ok (.blob bid (jNat j "start") (jNat j "len") j.compress)
              | some bObj@(.obj _) =>
                .ok (.blob (jStr bObj "id") (jNat bObj "start") (jNat bObj "len") j.compress)
              | _ =>
                match jStr? j "kind" with
                | some "mark" => .ok (.mark (parseMarkRec j))
                | some "meta" => .ok (.metaRec (parseMetaRec (jStr j "phase" "meta") j))
                | some "event" =>
                  .ok (.event (jStr j "ev" "event") (jNat j "pid")
                    (jNat j "epoch") (jNat j "n") j.compress)
                | some "blob" =>
                  .ok (.blob (jStr j "id") (jNat j "start")
                    (jNat j "len") j.compress)
                | _ => .error "unrecognized recording JSONL entry"
      | _ => .error "recording line is not a JSON object"

private def parseLinesAux (lineNo : Nat)
    (ds : List DispatchRec) (ms : List MetaRec) (mks : List MarkRec) (ws : List String) :
    List String → (List DispatchRec × List MetaRec × List MarkRec × List String)
  | [] => (ds.reverse, ms.reverse, mks.reverse, ws.reverse)
  | ln :: rest =>
    match parseRecordingLine ln with
    | .ok .blank => parseLinesAux (lineNo + 1) ds ms mks ws rest
    | .ok (.dispatch d) => parseLinesAux (lineNo + 1) (d :: ds) ms mks ws rest
    | .ok (.metaRec m) => parseLinesAux (lineNo + 1) ds (m :: ms) mks ws rest
    | .ok (.mark mk) => parseLinesAux (lineNo + 1) ds ms (mk :: mks) ws rest
    | .ok (.blob _ _ _ _) => parseLinesAux (lineNo + 1) ds ms mks ws rest
    | .ok (.event _ _ _ _ _) => parseLinesAux (lineNo + 1) ds ms mks ws rest
    | .error msg => parseLinesAux (lineNo + 1) ds ms mks (s!"line {lineNo}: {msg}" :: ws) rest

/-- Parse recording-v2 JSONL text into `(dispatches, metas, marks, warnings)`. -/
def parseRecordingText (jsonl : String) :
    (List DispatchRec × List MetaRec × List MarkRec × List String) :=
  if jsonl.isEmpty then ([], [], [], [])
  else parseLinesAux 1 [] [] [] [] (jsonl.splitOn "\n")

/-! ## Recording Summary -/

private def insertUnique {α : Type} [BEq α] (x : α) (xs : List α) : List α :=
  if xs.contains x then xs else xs ++ [x]

def summarizeRecording (ds : List DispatchRec) (metas : List MetaRec)
    (marks : List MarkRec) (warnings : List String) : RecordingSummary :=
  let kernels := ds.foldl (fun acc d => insertUnique d.kernel acc) []
  let pids := ds.foldl (fun acc d => insertUnique d.pid acc) []
  let labels := marks.foldl (fun acc m => insertUnique m.label acc) []
  let fmtVer := metas.findSome? fun m => m.formatVersion
  {
    dispatchCount := ds.length
    uniqueKernels := kernels
    pids := pids
    markLabels := labels
    metaCount := metas.length
    warningCount := warnings.length
    formatVersion := fmtVer
  }

def RecordingSummary.toJson (s : RecordingSummary) : Json :=
  Json.mkObj [
    ("dispatch_count", Json.num s.dispatchCount),
    ("unique_kernels", jStrArr s.uniqueKernels),
    ("pids", jNatArr s.pids),
    ("mark_labels", jStrArr s.markLabels),
    ("meta_count", Json.num s.metaCount),
    ("warning_count", Json.num s.warningCount),
    ("format_version", jOptStr s.formatVersion)
  ]

/-! ## Deterministic Dispatch Filtering -/

/-- Find the first mark matching `(label, pid, epoch)` and return its `seq`. -/
def findMarkSeq (marks : List MarkRec) (label : String) (pid epoch : Nat) : Option Nat :=
  match marks.find? (fun m => m.label == label && m.pid == pid && m.epoch == epoch) with
  | some m => some m.seq
  | none => none

/-- Glob/pattern kernel allow/deny check via `AIRLean.Rec.Info.matchKernelPattern`. -/
def matchesKernelFilter (opts : FilterOpts) (d : DispatchRec) : Bool :=
  let allowOk := opts.kernels.isEmpty ||
    opts.kernels.any (fun pat => AIRLean.Rec.Info.matchKernelPattern pat d.kernel)
  let denyOk := !opts.skipKernels.any (fun pat => AIRLean.Rec.Info.matchKernelPattern pat d.kernel)
  allowOk && denyOk

/-- Mark window check (`--after-mark` and `--before-mark` within the marking `(pid, epoch)`). -/
def matchesMarkWindow (marks : List MarkRec) (opts : FilterOpts) (d : DispatchRec) : Bool :=
  let afterOk := match opts.afterMark with
    | none => true
    | some lbl =>
      match findMarkSeq marks lbl d.pid d.epoch with
      | some mseq => decide (mseq ≤ d.seq)
      | none => false
  let beforeOk := match opts.beforeMark with
    | none => true
    | some lbl =>
      match findMarkSeq marks lbl d.pid d.epoch with
      | some mseq => decide (d.seq < mseq)
      | none => false
  afterOk && beforeOk

private def lookupCount (k : String) : List (String × Nat) → Nat
  | [] => 0
  | (k', n) :: rest => if k' == k then n else lookupCount k rest

private def incCount (k : String) : List (String × Nat) → List (String × Nat)
  | [] => [(k, 1)]
  | (k', n) :: rest => if k' == k then (k', n + 1) :: rest else (k', n) :: incCount k rest

/-- Enforce at most `cap` dispatches per kernel, preserving recording order. -/
def capPerKernelAux (cap : Nat) (counts : List (String × Nat)) : List DispatchRec → List DispatchRec
  | [] => []
  | d :: rest =>
    let cur := lookupCount d.kernel counts
    if cur < cap then
      d :: capPerKernelAux cap (incCount d.kernel counts) rest
    else
      capPerKernelAux cap counts rest

def applyMaxPerKernel (maxPerKernel : Option Nat) (ds : List DispatchRec) : List DispatchRec :=
  match maxPerKernel with
  | none => ds
  | some cap => capPerKernelAux cap [] ds

/-- Deterministic 1-based shard bucket of a dispatch (`1 .. total`). -/
def shardBucket (d : DispatchRec) (total : Nat) : Nat :=
  if total == 0 then 0 else (d.seq % total) + 1

/-- Predicate selecting dispatches belonging to shard `shardIdx` of `shardTotal`. -/
def matchesShard (shardIdx shardTotal : Option Nat) (d : DispatchRec) : Bool :=
  match shardIdx, shardTotal with
  | some idx, some total =>
    if total > 0 then shardBucket d total == idx else true
  | _, _ => true

/-- Pure total dispatch filter: glob/pattern kernel allow/deny, mark window, max-per-kernel cap,
and deterministic shard partition. -/
def filterDispatches (ds : List DispatchRec) (marks : List MarkRec) (opts : FilterOpts) :
    List DispatchRec :=
  let base := ds.filter (fun d => matchesKernelFilter opts d && matchesMarkWindow marks opts d)
  let capped := applyMaxPerKernel opts.maxPerKernel base
  capped.filter (matchesShard opts.shardIdx opts.shardTotal)

/-! ## IO Helpers (Blob Resolution & Recording File Loading) -/

private def parseBlobRefSpec (blobRef : String) : Option (String × Option (Nat × Nat)) :=
  match blobRef.splitOn ":" with
  | [bid] => if bid.isEmpty then none else some (bid, none)
  | [bid, startStr, lenStr] =>
    match startStr.toNat?, lenStr.toNat? with
    | some lo, some n => if bid.isEmpty then none else some (bid, some (lo, n))
    | _, _ => none
  | ["pack", bid, startStr, lenStr] =>
    match startStr.toNat?, lenStr.toNat? with
    | some lo, some n => if bid.isEmpty then none else some (bid, some (lo, n))
    | _, _ => none
  | _ => none

/-- Resolve bytes for `blobRef` (`"<id>"` or `"<id>:<start>:<len>"` or `"pack:<id>:<start>:<len>"`)
from `<recPath>.blobs` (or `recPath` directly if it already ends with `.blobs`). -/
def resolveBlobBytes (recPath : System.FilePath) (blobRef : String) : IO (Option ByteArray) := do
  match parseBlobRefSpec blobRef with
  | none => pure none
  | some (bid, range?) =>
    let blobsPath : System.FilePath :=
      if recPath.toString.endsWith ".blobs" then recPath
      else System.FilePath.mk s!"{recPath}.blobs"
    if !(← blobsPath.pathExists) then
      return none
    try
      let notes ← IO.mkRef #[]
      let store ← AIRLean.Rec.Store.open blobsPath notes
      let (lo, n) ← match range? with
        | some (lo, n) => pure (lo, n)
        | none => do
          let sz ← store.size bid
          pure (0, sz)
      let bytes ← store.read bid lo n
      pure (some bytes)
    catch _ =>
      pure none

/-- Read a recording JSONL file (and optional `<path>.meta.jsonl` sidecar) into
`(dispatches, metas, marks, warnings)`. -/
def readRecordingFile (path : String) :
    IO (Except String (List DispatchRec × List MetaRec × List MarkRec × List String)) := do
  try
    let mainText ← IO.FS.readFile path
    let (ds, ms, mks, ws) := parseRecordingText mainText
    let metaPath : System.FilePath := System.FilePath.mk s!"{path}.meta.jsonl"
    if ← metaPath.pathExists then
      let metaText ← IO.FS.readFile metaPath
      let (ds2, ms2, mks2, ws2) := parseRecordingText metaText
      pure (.ok (ds ++ ds2, ms ++ ms2, mks ++ mks2, ws ++ ws2))
    else
      pure (.ok (ds, ms, mks, ws))
  catch e =>
    pure (.error s!"cannot read recording '{path}': {e}")

/-! ## Headline Theorems (Standard 3 Axioms Only, Zero `sorry`, Zero `partial def`) -/

private theorem capPerKernelAux_length_le (cap : Nat) (counts : List (String × Nat))
    (ds : List DispatchRec) :
    (capPerKernelAux cap counts ds).length ≤ ds.length := by
  induction ds generalizing counts with
  | nil => simp [capPerKernelAux]
  | cons d rest ih =>
    simp only [capPerKernelAux]
    split
    · simp only [List.length_cons]
      have h := ih (incCount d.kernel counts)
      omega
    · simp only [List.length_cons]
      have h := ih counts
      omega

private theorem capPerKernelAux_mem (cap : Nat) (counts : List (String × Nat))
    (ds : List DispatchRec) (d : DispatchRec) (h : d ∈ capPerKernelAux cap counts ds) :
    d ∈ ds := by
  induction ds generalizing counts with
  | nil => simp [capPerKernelAux] at h
  | cons x rest ih =>
    simp only [capPerKernelAux] at h
    split at h
    · simp only [List.mem_cons] at h ⊢
      cases h with
      | inl heq => exact Or.inl heq
      | inr hrest => exact Or.inr (ih (incCount x.kernel counts) hrest)
    · exact List.mem_cons_of_mem x (ih counts h)

private theorem applyMaxPerKernel_length_le (maxPerKernel : Option Nat) (ds : List DispatchRec) :
    (applyMaxPerKernel maxPerKernel ds).length ≤ ds.length := by
  cases maxPerKernel with
  | none => simp [applyMaxPerKernel]
  | some cap => exact capPerKernelAux_length_le cap [] ds

private theorem applyMaxPerKernel_mem (maxPerKernel : Option Nat) (ds : List DispatchRec)
    (d : DispatchRec) (h : d ∈ applyMaxPerKernel maxPerKernel ds) :
    d ∈ ds := by
  cases maxPerKernel with
  | none => exact h
  | some cap => exact capPerKernelAux_mem cap [] ds d h

private theorem lookupCount_incCount_self (k : String) (counts : List (String × Nat)) :
    lookupCount k (incCount k counts) = lookupCount k counts + 1 := by
  induction counts with
  | nil => simp [incCount, lookupCount]
  | cons kv rest ih =>
    rcases kv with ⟨k', n⟩
    by_cases h : (k' == k) = true
    · simp [incCount, lookupCount, h]
    · simp [incCount, lookupCount, h, ih]

private theorem lookupCount_incCount_ne (k k2 : String) (hne : k2 ≠ k)
    (counts : List (String × Nat)) :
    lookupCount k (incCount k2 counts) = lookupCount k counts := by
  induction counts with
  | nil =>
    have hbeq : (k2 == k) = false := beq_false_of_ne hne
    simp [incCount, lookupCount, hbeq]
  | cons kv rest ih =>
    rcases kv with ⟨k', n⟩
    by_cases h1 : (k' == k2) = true
    · have hk' : k' = k2 := eq_of_beq h1
      have hbeq : (k' == k) = false := beq_false_of_ne (hk' ▸ hne)
      simp [incCount, lookupCount, h1, hbeq]
    · by_cases h2 : (k' == k) = true
      · simp [incCount, lookupCount, h1, h2]
      · simp [incCount, lookupCount, h1, h2, ih]

private theorem capPerKernelAux_count_bound (cap : Nat) (k : String)
    (counts : List (String × Nat)) (ds : List DispatchRec)
    (hinit : lookupCount k counts ≤ cap) :
    ((capPerKernelAux cap counts ds).filter (fun d => d.kernel == k)).length +
      lookupCount k counts ≤ cap := by
  induction ds generalizing counts with
  | nil =>
    simp [capPerKernelAux]
    exact hinit
  | cons d rest ih =>
    simp only [capPerKernelAux]
    by_cases hlt : lookupCount d.kernel counts < cap
    · simp only [hlt, ↓reduceIte, List.filter_cons]
      by_cases heq : d.kernel = k
      · have hbeq : (d.kernel == k) = true := beq_iff_eq.mpr heq
        simp only [hbeq, ↓reduceIte, List.length_cons]
        have hstep : lookupCount k (incCount d.kernel counts) = lookupCount k counts + 1 := by
          rw [heq]
          exact lookupCount_incCount_self k counts
        have hlt' : lookupCount k counts < cap := heq ▸ hlt
        have hrec := ih (incCount d.kernel counts) (by omega)
        rw [hstep] at hrec
        omega
      · have hbeq : (d.kernel == k) = false := beq_false_of_ne heq
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
        have hsame : lookupCount k (incCount d.kernel counts) = lookupCount k counts :=
          lookupCount_incCount_ne k d.kernel heq counts
        have hrec := ih (incCount d.kernel counts) (by rw [hsame]; exact hinit)
        rw [hsame] at hrec
        exact hrec
    · simp only [hlt, ↓reduceIte]
      exact ih counts hinit

/-- Headline theorem 1: filtering never increases the number of dispatches. -/
theorem filterDispatches_length_le (ds : List DispatchRec) (marks : List MarkRec)
    (opts : FilterOpts) :
    (filterDispatches ds marks opts).length ≤ ds.length := by
  unfold filterDispatches
  dsimp only
  have h1 : ((applyMaxPerKernel opts.maxPerKernel
      (ds.filter (fun d => matchesKernelFilter opts d && matchesMarkWindow marks opts d))).filter
      (matchesShard opts.shardIdx opts.shardTotal)).length ≤
      (applyMaxPerKernel opts.maxPerKernel
        (ds.filter (fun d => matchesKernelFilter opts d && matchesMarkWindow marks opts d))).length :=
    List.length_filter_le ..
  have h2 := applyMaxPerKernel_length_le opts.maxPerKernel
    (ds.filter (fun d => matchesKernelFilter opts d && matchesMarkWindow marks opts d))
  have h3 : (ds.filter (fun d => matchesKernelFilter opts d && matchesMarkWindow marks opts d)).length ≤
      ds.length := List.length_filter_le ..
  omega

/-- Headline theorem 2: when `opts.kernels` is nonempty, every kept dispatch matches at least one
pattern in `opts.kernels`. -/
theorem filterDispatches_respects_kernel_allow (ds : List DispatchRec) (marks : List MarkRec)
    (opts : FilterOpts) (hne : opts.kernels ≠ []) (d : DispatchRec)
    (h : d ∈ filterDispatches ds marks opts) :
    ∃ pat ∈ opts.kernels, AIRLean.Rec.Info.matchKernelPattern pat d.kernel = true := by
  unfold filterDispatches at h
  have h1 := (List.mem_filter.mp h).1
  have h2 := applyMaxPerKernel_mem opts.maxPerKernel _ d h1
  have hpred := (List.mem_filter.mp h2).2
  have hkf : matchesKernelFilter opts d = true := (Bool.and_eq_true _ _ |>.mp hpred).1
  unfold matchesKernelFilter at hkf
  have hallow : (opts.kernels.isEmpty ||
      opts.kernels.any (fun pat => AIRLean.Rec.Info.matchKernelPattern pat d.kernel)) = true :=
    (Bool.and_eq_true _ _ |>.mp hkf).1
  have hempty : opts.kernels.isEmpty = false := by
    cases hk : opts.kernels with
    | nil => exact absurd hk hne
    | cons _ _ => rfl
  simp only [hempty, Bool.false_or] at hallow
  exact List.any_eq_true.mp hallow

/-- Headline theorem 3: no kept dispatch matches any pattern in `opts.skipKernels`. -/
theorem filterDispatches_respects_skip (ds : List DispatchRec) (marks : List MarkRec)
    (opts : FilterOpts) (d : DispatchRec) (h : d ∈ filterDispatches ds marks opts) :
    ∀ pat ∈ opts.skipKernels, AIRLean.Rec.Info.matchKernelPattern pat d.kernel = false := by
  unfold filterDispatches at h
  have h1 := (List.mem_filter.mp h).1
  have h2 := applyMaxPerKernel_mem opts.maxPerKernel _ d h1
  have hpred := (List.mem_filter.mp h2).2
  have hkf : matchesKernelFilter opts d = true := (Bool.and_eq_true _ _ |>.mp hpred).1
  unfold matchesKernelFilter at hkf
  have hdeny : (!opts.skipKernels.any (fun pat => AIRLean.Rec.Info.matchKernelPattern pat d.kernel)) = true :=
    (Bool.and_eq_true _ _ |>.mp hkf).2
  intro pat hmem
  cases hm : AIRLean.Rec.Info.matchKernelPattern pat d.kernel with
  | false => rfl
  | true =>
    have hany : opts.skipKernels.any (fun pat => AIRLean.Rec.Info.matchKernelPattern pat d.kernel) = true :=
      List.any_eq_true.mpr ⟨pat, hmem, hm⟩
    rw [hany] at hdeny
    cases hdeny

/-- Headline theorem 4: distinct shard indices produce disjoint dispatch sequence indices. -/
theorem filterDispatches_shard_disjoint (ds : List DispatchRec) (marks : List MarkRec)
    (opts : FilterOpts) (i1 i2 n : Nat) (hn : n > 0) (hne : i1 ≠ i2)
    (d1 d2 : DispatchRec)
    (h1 : d1 ∈ filterDispatches ds marks { opts with shardIdx := some i1, shardTotal := some n })
    (h2 : d2 ∈ filterDispatches ds marks { opts with shardIdx := some i2, shardTotal := some n }) :
    d1.seq ≠ d2.seq := by
  unfold filterDispatches at h1 h2
  have hs1 := (List.mem_filter.mp h1).2
  have hs2 := (List.mem_filter.mp h2).2
  simp only [matchesShard, hn, ↓reduceIte, beq_iff_eq] at hs1 hs2
  intro hseq
  have hb : shardBucket d1 n = shardBucket d2 n := by
    unfold shardBucket
    rw [hseq]
  rw [hs1, hs2] at hb
  exact hne hb

/-- Headline theorem 5: when `opts.maxPerKernel = some cap`, at most `cap` dispatches of any
given kernel `k` survive `filterDispatches`. -/
theorem filterDispatches_maxPerKernel_bound (ds : List DispatchRec) (marks : List MarkRec)
    (opts : FilterOpts) (cap : Nat) (hcap : opts.maxPerKernel = some cap) (k : String) :
    ((filterDispatches ds marks opts).filter (fun d => d.kernel == k)).length ≤ cap := by
  unfold filterDispatches
  rw [hcap]
  simp only [applyMaxPerKernel]
  let base := ds.filter (fun d => matchesKernelFilter opts d && matchesMarkWindow marks opts d)
  let capped := capPerKernelAux cap [] base
  change ((capped.filter (matchesShard opts.shardIdx opts.shardTotal)).filter
      (fun d => d.kernel == k)).length ≤ cap
  have hcomm : (capped.filter (matchesShard opts.shardIdx opts.shardTotal)).filter
      (fun d => d.kernel == k) =
      (capped.filter (fun d => d.kernel == k)).filter
        (matchesShard opts.shardIdx opts.shardTotal) := by
    rw [List.filter_filter, List.filter_filter]
    congr 1
    funext d
    exact Bool.and_comm _ _
  rw [hcomm]
  have hsh : ((capped.filter (fun d => d.kernel == k)).filter
      (matchesShard opts.shardIdx opts.shardTotal)).length ≤
      (capped.filter (fun d => d.kernel == k)).length :=
    List.length_filter_le ..
  have hbound := capPerKernelAux_count_bound cap k [] base (by simp [lookupCount])
  simp only [lookupCount, Nat.add_zero] at hbound
  exact Nat.le_trans hsh hbound

/-- Headline theorem 6: parsing empty recording text yields empty dispatches, metas, marks, and warnings. -/
theorem parseRecordingText_empty :
    parseRecordingText "" = ([], [], [], []) := rfl

end AIRLean.Native.RecReader
