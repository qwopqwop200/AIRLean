import Lean.Data.Json
import AIRLean.Verdict.JsonLax
import AIRLean.Rec.Validate
import AIRLean.Rec.Info
import AIRLean.Rec.Redact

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
open AIRLean.Rec.Validate
open AIRLean.Rec.Info
open AIRLean.Rec.Redact

def supportedOps : List String :=
  [ "ping", "rec_validate", "rec_validate_file",
    "rec_info", "rec_info_file", "rec_kernels",
    "rec_redact", "stream_plan" ]

private def getObj? (j : Json) (k : String) : Option Json :=
  (j.getObjVal? k).toOption

private def getStr? (j : Json) (k : String) : Option String :=
  match getObj? j k with
  | some (.str s) => some s
  | _ => none

private def getBool? (j : Json) (k : String) : Option Bool :=
  match getObj? j k with
  | some (.bool b) => some b
  | _ => none

private def getNat? (j : Json) (k : String) : Option Nat :=
  match getObj? j k with
  | some (.num n) => if n.exponent == 0 && n.mantissa ≥ 0 then some n.mantissa.toNat else none
  | _ => none

private def errJson (msg : String) : Json :=
  Json.mkObj [("ok", .bool false), ("error", .str msg)]

private def readTextFile? (path : String) : IO (Except String String) := do
  try
    let text ← IO.FS.readFile path
    pure (.ok text)
  catch e =>
    pure (.error s!"cannot read '{path}': {e}")

private def readOptionalSidecar (path : String) : IO (Option String) := do
  let fp : System.FilePath := path
  if ← fp.pathExists then
    try
      let text ← IO.FS.readFile fp
      pure (some text)
    catch _ =>
      pure none
  else
    pure none

private def parseRecordKind (j : Json) : RecordKind :=
  match getStr? j "kind" with
  | some k => RecordKind.ofString k
  | none => .dispatch

private def parseFilter (j : Json) : DispatchFilter :=
  { seqMin := getNat? j "seq_min",
    seqMax := getNat? j "seq_max",
    pid := getNat? j "pid",
    epoch := getNat? j "epoch",
    kernelPattern := getStr? j "kernel_pattern",
    dispatchKind := getStr? j "dispatch_kind",
    limit := getNat? j "limit" }

private def parseRedactConfig (j : Json) : RedactConfig :=
  { redactPaths := (getBool? j "redact_paths").getD true,
    redactUsernames := (getBool? j "redact_usernames").getD true,
    redactHostnames := (getBool? j "redact_hostnames").getD true,
    redactEnvVars := (getBool? j "redact_env_vars").getD true,
    redactPayloads := (getBool? j "redact_payloads").getD false,
    payloadMinBytes := (getNat? j "payload_min_bytes").getD 65536 }

private def parseSegmentInfo (j : Json) : Option SegmentInfo :=
  match getStr? j "name" with
  | none => none
  | some name =>
    some {
      name,
      hasExitOrCrashMeta := (getBool? j "has_exit_or_crash_meta").getD false,
      hasMetaFile := (getBool? j "has_meta_file").getD false,
      mtimeMs := (getNat? j "mtime_ms").getD 0,
      isLatest := (getBool? j "is_latest").getD false
    }

private def parseTracker (j : Json) (defaultMaxPending : Nat) : StreamTracker :=
  let processed : List String := match getObj? j "processed" with
    | some (.arr a) => a.toList.filterMap fun x => match x with | .str s => some s | _ => none
    | _ => []
  let maxPending := (getNat? j "max_pending").getD defaultMaxPending
  let analysedCount := (getNat? j "analysed_count").getD 0
  let droppedCount := (getNat? j "dropped_count").getD 0
  { processed, states := [], maxPending, analysedCount, droppedCount }

private def reportResponse (rep : ValidationReport) (extra : List (String × Json) := []) : Json :=
  Json.mkObj ([
    ("ok", .bool true),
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
  match getStr? j "jsonl" with
  | none => errJson "rec_validate: missing string 'jsonl'"
  | some text =>
    let rep := validateJsonl text (parseRecordKind j)
    reportResponse rep

private def handleRecValidateFile (j : Json) : IO Json := do
  match getStr? j "path" with
  | none => pure (errJson "rec_validate_file: missing string 'path'")
  | some path =>
    match ← readTextFile? path with
    | .error e => pure (errJson e)
    | .ok text =>
      let mainRep := validateJsonl text (parseRecordKind j)
      let includeSidecars := (getBool? j "include_sidecars").getD false
      if !includeSidecars then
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
  | none =>
    Json.mkObj ([("ok", .bool true), ("info", info.toJson)] ++ extra)
  | some flt =>
    let ds := parseDispatchesJsonl dispText
    let filtered := filterDispatches flt ds
    Json.mkObj ([
      ("ok", .bool true),
      ("info", info.toJson),
      ("filtered_count", .num filtered.length),
      ("filtered_dispatches", .arr (filtered.map DispatchSummary.toJson).toArray)
    ] ++ extra)

private def handleRecInfo (j : Json) : Json :=
  match getStr? j "jsonl" with
  | none => errJson "rec_info: missing string 'jsonl'"
  | some text =>
    let meta? := getStr? j "meta_jsonl"
    let ev? := getStr? j "events_jsonl"
    let flt? := (getObj? j "filter").map parseFilter
    buildInfoResponse text meta? ev? flt?

private def handleRecInfoFile (j : Json) : IO Json := do
  match getStr? j "path" with
  | none => pure (errJson "rec_info_file: missing string 'path'")
  | some path =>
    match ← readTextFile? path with
    | .error e => pure (errJson e)
    | .ok text =>
      let meta? ← readOptionalSidecar (path ++ ".meta.jsonl")
      let ev? ← readOptionalSidecar (path ++ ".events.jsonl")
      let flt? := (getObj? j "filter").map parseFilter
      pure (buildInfoResponse text meta? ev? flt? [("path", .str path)])

private def handleRecKernels (j : Json) : IO Json := do
  let textRes ← match getStr? j "jsonl", getStr? j "path" with
    | some text, _ => pure (.ok text)
    | none, some path => readTextFile? path
    | none, none => pure (.error "rec_kernels: provide string 'jsonl' or 'path'")
  match textRes with
  | .error e => pure (errJson e)
  | .ok text =>
    let ds0 := parseDispatchesJsonl text
    let ds := match getObj? j "filter" with
      | some fj => filterDispatches (parseFilter fj) ds0
      | none => ds0
    let census := kernelCensus ds
    let shown := match getNat? j "top_n" with
      | some n => census.take n
      | none => census
    pure (Json.mkObj [
      ("ok", .bool true),
      ("launch_count", .num ds.length),
      ("unique_kernels", .num census.length),
      ("kernels", .arr (shown.map KernelCount.toJson).toArray)
    ])

private def handleRecRedact (j : Json) : IO Json := do
  let cfg := match getObj? j "config" with
    | some cj => parseRedactConfig cj
    | none => parseRedactConfig j
  match getObj? j "json", getStr? j "jsonl", getStr? j "path", getStr? j "text", getObj? j "env" with
  | some payload, _, _, _, _ =>
    pure (Json.mkObj [("ok", .bool true), ("redacted", redactJson cfg payload)])
  | none, some text, _, _, _ =>
    pure (Json.mkObj [("ok", .bool true), ("redacted_jsonl", .str (redactJsonl cfg text))])
  | none, none, some path, _, _ =>
    match ← readTextFile? path with
    | .error e => pure (errJson e)
    | .ok text =>
      pure (Json.mkObj [("ok", .bool true), ("path", .str path),
                        ("redacted_jsonl", .str (redactJsonl cfg text))])
  | none, none, none, some text, _ =>
    let out := if cfg.redactPaths then redactEmbeddedPaths text else text
    pure (Json.mkObj [("ok", .bool true), ("redacted_text", .str out)])
  | none, none, none, none, some (.obj kvs) =>
    let pairs := kvs.toList.filterMap fun (k, v) =>
      match v with
      | .str s => some (k, s)
      | _ => none
    let red := redactEnv pairs
    let obj := Json.mkObj (red.map fun (k, v) => (k, .str v))
    pure (Json.mkObj [("ok", .bool true), ("redacted_env", obj)])
  | _, _, _, _, _ =>
    pure (errJson "rec_redact: provide one of 'json', 'jsonl', 'path', 'text', or 'env'")

private def handleStreamPlan (j : Json) : Json :=
  let maxPending := (getNat? j "max_pending").getD 8
  let tracker := match getObj? j "tracker" with
    | some tj => parseTracker tj maxPending
    | none => { maxPending }
  let nowMs := (getNat? j "now_ms").getD 0
  let settleMs := (getNat? j "settle_ms").getD 250
  let forceAll := (getBool? j "force_all").getD false
  match getObj? j "segments" with
  | some (.arr arr) =>
    let segs := arr.toList.filterMap parseSegmentInfo
    let plan := planStreamPoll tracker segs nowMs settleMs forceAll
    Json.mkObj [
      ("ok", .bool true),
      ("to_process", .arr (plan.toProcess.map Json.str).toArray),
      ("to_drop", .arr (plan.toDrop.map fun (n, r) =>
        Json.mkObj [("segment", .str n), ("reason", .str r)]).toArray),
      ("still_open", .arr (plan.stillOpen.map Json.str).toArray),
      ("skipped_already_processed", .arr (plan.skippedAlreadyProcessed.map Json.str).toArray),
      ("tracker", plan.nextTracker.toJson)
    ]
  | _ => errJson "stream_plan: missing array 'segments'"

/-- Single JSON-RPC request dispatcher (`handleRequest : Json → IO Json`). -/
def handleRequest (j : Json) : IO Json := do
  match getObj? j "op" with
  | some (.str "ping") =>
    pure (Json.mkObj [
      ("ok", .bool true),
      ("op", .str "ping"),
      ("version", .str "1"),
      ("ops", .arr (supportedOps.map Json.str).toArray)
    ])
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
def main : IO UInt32 := do
  let inp ← IO.getStdin
  let out ← IO.getStdout
  while true do
    let line ← inp.getLine
    if line.isEmpty then
      break
    let t := line.trimAscii.toString
    unless t.isEmpty do
      let res ← match AIRLean.Verdict.JsonLax.parse t with
        | .ok j => handleRequest j
        | .error e => pure (errJson s!"not JSON: {e}")
      out.putStrLn res.compress
      out.flush
  return 0

end AIRLean.Cmd.RecCmd
