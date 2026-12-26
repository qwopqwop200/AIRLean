import Lean.Data.Json
import AIRLean.JsonUtil
import AIRLean.Rec.ValidateDefs
import AIRLean.Rec.Info
import AIRLean.Rec.Redact
import Cmd.JsonRpc

/-! # Pure Lean 4 Recording Validator, Query/Info, Stream & Redaction JSON-RPC Command (`AIRLean.Cmd.RecCmd`) -/

namespace AIRLean.Cmd.RecCmd
open Lean AIRLean.JsonUtil
open AIRLean.Cmd.JsonRpc (errJson notJsonErr okJson runJsonLoopIO)
open AIRLean.Rec.Validate AIRLean.Rec.Info AIRLean.Rec.Redact

def readTextFile? (path : String) : IO (Except String String) := do
  try pure (.ok (← IO.FS.readFile path))
  catch e => pure (.error s!"cannot read '{path}': {e}")

private def readOptionalSidecar (path : String) : IO (Option String) := do
  let fp : System.FilePath := path
  if ← fp.pathExists then try pure (some (← IO.FS.readFile fp)) catch _ => pure none
  else pure none

private def readSidecars (path : String) : IO (Option String × Option String) := do
  pure (← readOptionalSidecar (path ++ ".meta.jsonl"), ← readOptionalSidecar (path ++ ".events.jsonl"))

private def withFileText (op : String) (j : Json) (k : String → String → IO Json) : IO Json := do
  let some path := jStr? j "path" | return errJson s!"{op}: missing string 'path'"
  match ← readTextFile? path with
  | .error e => pure (errJson e)
  | .ok text => k path text

private def parseRecordKind (j : Json) : RecordKind :=
  (jStr? j "kind").map RecordKind.ofString |>.getD .dispatch

private def parseFilter (j : Json) : DispatchFilter :=
  { seqMin := jNat? j "seq_min", seqMax := jNat? j "seq_max", pid := jNat? j "pid",
    epoch := jNat? j "epoch", kernelPattern := jStr? j "kernel_pattern",
    dispatchKind := jStr? j "dispatch_kind", limit := jNat? j "limit" }

private def parseRedactConfig (j : Json) : RedactConfig :=
  { redactPaths := jBool j "redact_paths" true, redactUsernames := jBool j "redact_usernames" true,
    redactHostnames := jBool j "redact_hostnames" true, redactEnvVars := jBool j "redact_env_vars" true,
    redactPayloads := jBool j "redact_payloads" false, payloadMinBytes := jNat j "payload_min_bytes" 65536 }

private def parseSegmentInfo (j : Json) : Option SegmentInfo :=
  (jStr? j "name").map fun name =>
    { name, hasExitOrCrashMeta := jBool j "has_exit_or_crash_meta",
      hasMetaFile := jBool j "has_meta_file", mtimeMs := jNat j "mtime_ms", isLatest := jBool j "is_latest" }

private def parseTracker (j : Json) (defaultMaxPending : Nat) : StreamTracker :=
  { processed := jStrList j "processed", states := [], maxPending := jNat j "max_pending" defaultMaxPending,
    analysedCount := jNat j "analysed_count", droppedCount := jNat j "dropped_count" }

private def reportResponse (rep : ValidationReport) (extra : List (String × Json) := []) : Json :=
  okJson ([
    ("valid", .bool rep.isValid), ("clean", .bool rep.isClean), ("exit_code", .num rep.exitCode),
    ("line_count", .num rep.lineCount), ("record_count", .num rep.recordCount),
    ("error_count", .num rep.errors.length), ("gap_count", .num rep.gaps.length),
    ("errors", .arr ((rep.errors.take maxProblems).map ValidationIssue.toJson).toArray),
    ("gaps", .arr ((rep.gaps.take maxProblems).map ValidationIssue.toJson).toArray)
  ] ++ extra)

private def handleRecValidate (j : Json) : Json :=
  match jStr? j "jsonl" with
  | none => errJson "rec_validate: missing string 'jsonl'"
  | some text => reportResponse (validateJsonl text (parseRecordKind j))

private def handleRecValidateFile (j : Json) : IO Json :=
  withFileText "rec_validate_file" j fun path text => do
    let mainRep := validateJsonl text (parseRecordKind j)
    if !jBool j "include_sidecars" then return reportResponse mainRep [("path", .str path)]
    let (meta?, ev?) ← readSidecars path
    let metaRep := meta?.map (validateJsonl · .metaRec) |>.getD {}
    let evRep := ev?.map (validateJsonl · .event) |>.getD {}
    pure (reportResponse {
      errors := mainRep.errors ++ metaRep.errors ++ evRep.errors
      gaps := mainRep.gaps ++ metaRep.gaps ++ evRep.gaps
      lineCount := mainRep.lineCount + metaRep.lineCount + evRep.lineCount
      recordCount := mainRep.recordCount + metaRep.recordCount + evRep.recordCount
    } [("path", .str path), ("include_sidecars", .bool true)])

private def buildInfoResponse (dispText : String) (meta? ev? : Option String)
    (flt? : Option DispatchFilter) (extra : List (String × Json) := []) : Json :=
  let info := computeInfoFromJsonl dispText meta? ev?
  let fltFields := match flt? with
    | none => []
    | some flt =>
      let filtered := filterDispatches flt (parseDispatchesJsonl dispText)
      [("filtered_count", .num filtered.length),
       ("filtered_dispatches", .arr (filtered.map DispatchSummary.toJson).toArray)]
  okJson ([("info", info.toJson)] ++ fltFields ++ extra)

private def handleRecInfo (j : Json) : Json :=
  match jStr? j "jsonl" with
  | none => errJson "rec_info: missing string 'jsonl'"
  | some text =>
    buildInfoResponse text (jStr? j "meta_jsonl") (jStr? j "events_jsonl")
      ((jGet? j "filter").map parseFilter)

private def handleRecInfoFile (j : Json) : IO Json :=
  withFileText "rec_info_file" j fun path text => do
    let (meta?, ev?) ← readSidecars path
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
    let ds := (jGet? j "filter").elim ds0 fun fj => filterDispatches (parseFilter fj) ds0
    let census := kernelCensus ds
    let shown := (jNat? j "top_n").elim census census.take
    pure (okJson [("launch_count", .num ds.length), ("unique_kernels", .num census.length),
      ("kernels", .arr (shown.map KernelCount.toJson).toArray)])

private def handleRecRedact (j : Json) : IO Json := do
  let cfg := parseRedactConfig ((jGet? j "config").getD j)
  match jGet? j "json", jStr? j "jsonl", jStr? j "path", jStr? j "text", jGet? j "env" with
  | some payload, _, _, _, _ => pure (okJson [("redacted", redactJson cfg payload)])
  | none, some text, _, _, _ => pure (okJson [("redacted_jsonl", .str (redactJsonl cfg text))])
  | none, none, some _, _, _ =>
    withFileText "rec_redact" j fun path text =>
      pure (okJson [("path", .str path), ("redacted_jsonl", .str (redactJsonl cfg text))])
  | none, none, none, some text, _ =>
    pure (okJson [("redacted_text", .str (if cfg.redactPaths then redactEmbeddedPaths text else text))])
  | none, none, none, none, some (.obj kvs) =>
    let pairs := kvs.toList.filterMap fun (k, v) => (asStr? v).map (k, ·)
    pure (okJson [("redacted_env", Json.mkObj ((redactEnv pairs).map fun (k, v) => (k, .str v)))])
  | _, _, _, _, _ =>
    pure (errJson "rec_redact: provide one of 'json', 'jsonl', 'path', 'text', or 'env'")

private def handleStreamPlan (j : Json) : Json :=
  let maxPending := jNat j "max_pending" 8
  let tracker := (jGet? j "tracker").elim { maxPending } (parseTracker · maxPending)
  match jArr? j "segments" with
  | none => errJson "stream_plan: missing array 'segments'"
  | some arr =>
    let plan := planStreamPoll tracker (arr.filterMap parseSegmentInfo)
      (jNat j "now_ms") (jNat j "settle_ms" 250) (jBool j "force_all")
    okJson [
      ("to_process", jStrArr plan.toProcess),
      ("to_drop", .arr (plan.toDrop.map fun (n, r) => Json.mkObj [("segment", .str n), ("reason", .str r)]).toArray),
      ("still_open", jStrArr plan.stillOpen),
      ("skipped_already_processed", jStrArr plan.skippedAlreadyProcessed),
      ("tracker", plan.nextTracker.toJson)]

private def opHandlers : List (String × (Json → IO Json)) := [
  ("rec_validate", pure ∘ handleRecValidate),
  ("rec_validate_file", handleRecValidateFile),
  ("rec_info", pure ∘ handleRecInfo),
  ("rec_info_file", handleRecInfoFile),
  ("rec_kernels", handleRecKernels),
  ("rec_redact", handleRecRedact),
  ("stream_plan", pure ∘ handleStreamPlan)
]

def supportedOps : List String := "ping" :: opHandlers.map Prod.fst

/-- Single JSON-RPC request dispatcher (`handleRequest : Json → IO Json`). -/
def handleRequest (j : Json) : IO Json := do
  match jGet? j "op" with
  | some (.str "ping") =>
    pure (okJson [("op", .str "ping"), ("version", .str "1"), ("ops", jStrArr supportedOps)])
  | some (.str op) =>
    match opHandlers.lookup op with
    | some h => h j
    | none => pure (errJson s!"reccmd: unknown op '{op}'")
  | some other => pure (errJson s!"reccmd: op must be a string, got {other.compress}")
  | none => pure (errJson "reccmd: missing 'op' field")

/-- Persistent newline-delimited JSON-RPC loop (zero `partial def`). -/
def main : IO UInt32 := runJsonLoopIO handleRequest (onParseErr := notJsonErr)

end AIRLean.Cmd.RecCmd
