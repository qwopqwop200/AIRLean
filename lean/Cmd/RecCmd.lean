import Lean.Data.Json
import AIRLean.JsonUtil
import AIRLean.Rec.ValidateDefs
import AIRLean.Rec.Info
import AIRLean.Rec.Redact
import Cmd.JsonRpc

/-!
# Pure Lean 4 Recording Validator, Query/Info, Stream & Redaction JSON-RPC Command (`AIRLean.Cmd.RecCmd`)

Persistent newline-delimited JSON-RPC server (`handleRequest : Json → IO Json` + `main : IO UInt32`)
reading JSONL files directly in Lean (`IO.FS.readFile`) with zero `partial def` and zero ObjC:

Supported `op`s:
- `"ping"` — liveness check & supported op inventory
- `"rec_validate"` — validate an inline JSONL recording string
- `"rec_validate_file"` — read & validate a JSONL recording file (and optional sidecars)
- `"rec_info"` — compute recording info (PIDs, launches, kernels, events, gaps, time span, bytes)
- `"rec_info_file"` — read a recording file (plus optional `.meta.jsonl`/`.events.jsonl`) and compute info
- `"rec_kernels"` — sorted kernel frequency census from inline JSONL or file (with optional filter / `top_n`)
- `"rec_redact"` — deterministic path/username/hostname/env/payload redaction on JSON, JSONL, file, env, or text
- `"stream_plan"` — rotated segment completion & backpressure planner (`open` / `closed` / `processed` / `dropped`)
-/

namespace AIRLean.Cmd.RecCmd
open Lean
open AIRLean.JsonUtil
open AIRLean.Cmd.JsonRpc (errJson notJsonErr okJson runJsonLoopIO)
open AIRLean.Rec.Validate
open AIRLean.Rec.Info
open AIRLean.Rec.Redact

def supportedOps : List String :=
  [ "ping", "rec_validate", "rec_validate_file",
    "rec_info", "rec_info_file", "rec_kernels",
    "rec_redact", "stream_plan" ]

private def readTextFile? (path : String) : IO (Except String String) := do
  try
    pure (.ok (← IO.FS.readFile path))
  catch e =>
    pure (.error s!"cannot read '{path}': {e}")

private def readOptionalSidecar (path : String) : IO (Option String) := do
  let fp : System.FilePath := path
  if ← fp.pathExists then
    try pure (some (← IO.FS.readFile fp)) catch _ => pure none
  else
    pure none

private def parseRecordKind (j : Json) : RecordKind :=
  match jStr? j "kind" with
  | some k => RecordKind.ofString k
  | none => .dispatch

private def parseFilter (j : Json) : DispatchFilter :=
  { seqMin := jNat? j "seq_min",
    seqMax := jNat? j "seq_max",
    pid := jNat? j "pid",
    epoch := jNat? j "epoch",
    kernelPattern := jStr? j "kernel_pattern",
    dispatchKind := jStr? j "dispatch_kind",
    limit := jNat? j "limit" }

private def parseRedactConfig (j : Json) : RedactConfig :=
  { redactPaths := jBool j "redact_paths" true,
    redactUsernames := jBool j "redact_usernames" true,
    redactHostnames := jBool j "redact_hostnames" true,
    redactEnvVars := jBool j "redact_env_vars" true,
    redactPayloads := jBool j "redact_payloads" false,
    payloadMinBytes := jNat j "payload_min_bytes" 65536 }

private def parseSegmentInfo (j : Json) : Option SegmentInfo :=
  (jStr? j "name").map fun name =>
    { name,
      hasExitOrCrashMeta := jBool j "has_exit_or_crash_meta",
      hasMetaFile := jBool j "has_meta_file",
      mtimeMs := jNat j "mtime_ms",
      isLatest := jBool j "is_latest" }

private def parseTracker (j : Json) (defaultMaxPending : Nat) : StreamTracker :=
  { processed := jStrList j "processed",
    states := [],
    maxPending := jNat j "max_pending" defaultMaxPending,
    analysedCount := jNat j "analysed_count",
    droppedCount := jNat j "dropped_count" }

private def reportResponse (rep : ValidationReport) (extra : List (String × Json) := []) : Json :=
  okJson ([
    ("valid", .bool rep.isValid),
    ("clean", .bool rep.isClean),
    ("exit_code", .num rep.exitCode),
    ("line_count", .num rep.lineCount),
    ("record_count", .num rep.recordCount),
    ("error_count", .num rep.errors.length),
    ("gap_count", .num rep.gaps.length),
    ("errors", .arr ((rep.errors.take maxProblems).map ValidationIssue.toJson).toArray),
    ("gaps", .arr ((rep.gaps.take maxProblems).map ValidationIssue.toJson).toArray)
  ] ++ extra)

private def handleRecValidate (j : Json) : Json :=
  match jStr? j "jsonl" with
  | none => errJson "rec_validate: missing string 'jsonl'"
  | some text => reportResponse (validateJsonl text (parseRecordKind j))

private def handleRecValidateFile (j : Json) : IO Json := do
  match jStr? j "path" with
  | none => pure (errJson "rec_validate_file: missing string 'path'")
  | some path =>
    match ← readTextFile? path with
    | .error e => pure (errJson e)
    | .ok text =>
      let mainRep := validateJsonl text (parseRecordKind j)
      if !jBool j "include_sidecars" then
        pure (reportResponse mainRep [("path", .str path)])
      else
        let meta? ← readOptionalSidecar (path ++ ".meta.jsonl")
        let ev? ← readOptionalSidecar (path ++ ".events.jsonl")
        let metaRep := match meta? with | some t => validateJsonl t .metaRec | none => {}
        let evRep := match ev? with | some t => validateJsonl t .event | none => {}
        let combined : ValidationReport := {
          errors := mainRep.errors ++ metaRep.errors ++ evRep.errors,
          gaps := mainRep.gaps ++ metaRep.gaps ++ evRep.gaps,
          lineCount := mainRep.lineCount + metaRep.lineCount + evRep.lineCount,
          recordCount := mainRep.recordCount + metaRep.recordCount + evRep.recordCount
        }
        pure (reportResponse combined [("path", .str path), ("include_sidecars", .bool true)])

private def buildInfoResponse (dispText : String) (meta? ev? : Option String)
    (flt? : Option DispatchFilter) (extra : List (String × Json) := []) : Json :=
  let info := computeInfoFromJsonl dispText meta? ev?
  match flt? with
  | none => okJson ([("info", info.toJson)] ++ extra)
  | some flt =>
    let filtered := filterDispatches flt (parseDispatchesJsonl dispText)
    okJson ([
      ("info", info.toJson),
      ("filtered_count", .num filtered.length),
      ("filtered_dispatches", .arr (filtered.map DispatchSummary.toJson).toArray)
    ] ++ extra)

private def handleRecInfo (j : Json) : Json :=
  match jStr? j "jsonl" with
  | none => errJson "rec_info: missing string 'jsonl'"
  | some text =>
    buildInfoResponse text (jStr? j "meta_jsonl") (jStr? j "events_jsonl")
      ((jGet? j "filter").map parseFilter)

private def handleRecInfoFile (j : Json) : IO Json := do
  match jStr? j "path" with
  | none => pure (errJson "rec_info_file: missing string 'path'")
  | some path =>
    match ← readTextFile? path with
    | .error e => pure (errJson e)
    | .ok text =>
      let meta? ← readOptionalSidecar (path ++ ".meta.jsonl")
      let ev? ← readOptionalSidecar (path ++ ".events.jsonl")
      pure (buildInfoResponse text meta? ev? ((jGet? j "filter").map parseFilter) [("path", .str path)])

private def handleRecKernels (j : Json) : IO Json := do
  let textRes ← match jStr? j "jsonl", jStr? j "path" with
    | some text, _ => pure (.ok text)
    | none, some path => readTextFile? path
    | none, none => pure (.error "rec_kernels: provide string 'jsonl' or 'path'")
  match textRes with
  | .error e => pure (errJson e)
  | .ok text =>
    let ds0 := parseDispatchesJsonl text
    let ds := match jGet? j "filter" with
      | some fj => filterDispatches (parseFilter fj) ds0
      | none => ds0
    let census := kernelCensus ds
    let shown := match jNat? j "top_n" with | some n => census.take n | none => census
    pure (okJson [
      ("launch_count", .num ds.length),
      ("unique_kernels", .num census.length),
      ("kernels", .arr (shown.map KernelCount.toJson).toArray)
    ])

private def handleRecRedact (j : Json) : IO Json := do
  let cfg := parseRedactConfig ((jGet? j "config").getD j)
  match jGet? j "json", jStr? j "jsonl", jStr? j "path", jStr? j "text", jGet? j "env" with
  | some payload, _, _, _, _ =>
    pure (okJson [("redacted", redactJson cfg payload)])
  | none, some text, _, _, _ =>
    pure (okJson [("redacted_jsonl", .str (redactJsonl cfg text))])
  | none, none, some path, _, _ =>
    match ← readTextFile? path with
    | .error e => pure (errJson e)
    | .ok text =>
      pure (okJson [("path", .str path), ("redacted_jsonl", .str (redactJsonl cfg text))])
  | none, none, none, some text, _ =>
    let out := if cfg.redactPaths then redactEmbeddedPaths text else text
    pure (okJson [("redacted_text", .str out)])
  | none, none, none, none, some (.obj kvs) =>
    let pairs := kvs.toList.filterMap fun (k, v) => (asStr? v).map (k, ·)
    let obj := Json.mkObj ((redactEnv pairs).map fun (k, v) => (k, .str v))
    pure (okJson [("redacted_env", obj)])
  | _, _, _, _, _ =>
    pure (errJson "rec_redact: provide one of 'json', 'jsonl', 'path', 'text', or 'env'")

private def handleStreamPlan (j : Json) : Json :=
  let maxPending := jNat j "max_pending" 8
  let tracker := match jGet? j "tracker" with
    | some tj => parseTracker tj maxPending
    | none => { maxPending }
  match jArr? j "segments" with
  | some arr =>
    let segs := arr.filterMap parseSegmentInfo
    let plan := planStreamPoll tracker segs (jNat j "now_ms") (jNat j "settle_ms" 250) (jBool j "force_all")
    okJson [
      ("to_process", jStrArr plan.toProcess),
      ("to_drop", .arr (plan.toDrop.map fun (n, r) =>
        Json.mkObj [("segment", .str n), ("reason", .str r)]).toArray),
      ("still_open", jStrArr plan.stillOpen),
      ("skipped_already_processed", jStrArr plan.skippedAlreadyProcessed),
      ("tracker", plan.nextTracker.toJson)
    ]
  | none => errJson "stream_plan: missing array 'segments'"

/-- Single JSON-RPC request dispatcher (`handleRequest : Json → IO Json`). -/
def handleRequest (j : Json) : IO Json := do
  match jGet? j "op" with
  | some (.str "ping") =>
    pure (okJson [("op", .str "ping"), ("version", .str "1"), ("ops", jStrArr supportedOps)])
  | some (.str "rec_validate") => pure (handleRecValidate j)
  | some (.str "rec_validate_file") => handleRecValidateFile j
  | some (.str "rec_info") => pure (handleRecInfo j)
  | some (.str "rec_info_file") => handleRecInfoFile j
  | some (.str "rec_kernels") => handleRecKernels j
  | some (.str "rec_redact") => handleRecRedact j
  | some (.str "stream_plan") => pure (handleStreamPlan j)
  | some (.str op) => pure (errJson s!"reccmd: unknown op '{op}'")
  | some other => pure (errJson s!"reccmd: op must be a string, got {other.compress}")
  | none => pure (errJson "reccmd: missing 'op' field")

/-- Persistent newline-delimited JSON-RPC loop (zero `partial def`). -/
def main : IO UInt32 :=
  runJsonLoopIO handleRequest (onParseErr := notJsonErr)

end AIRLean.Cmd.RecCmd
