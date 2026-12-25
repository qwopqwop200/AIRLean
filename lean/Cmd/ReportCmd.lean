import Lean.Data.Json
import AIRLean.Verdict.JsonLax
import AIRLean.Verdict.DiffCheck
import AIRLean.Verdict.ReportLint
import AIRLean.Report.Formats
import AIRLean.Report.Osv
import AIRLean.Report.AssumptionsDiff
import AIRLean.Report.Diagnostics

/-!
# Pure Lean 4 Persistent Report Engine JSON-RPC Server (`AIRLean.Cmd.ReportCmd`)

Persistent newline-delimited JSON-RPC handler (`handleRequest : Json → IO Json` + `main : IO UInt32`)
dispatching all pure-Lean reporting, diffing, report linting, receipt verification, OSV 1.6.0,
assumptions-diff, and operational diagnostics operations:
* `"ping"`
* `"render_sarif"`
* `"render_junit"`
* `"render_github"`
* `"render_markdown"`
* `"render_xcode"`
* `"render_suppress_toml"`
* `"render_html"`
* `"diff"` (delegating to `AIRLean.Verdict.DiffCheck`)
* `"report_lint"` (delegating to `AIRLean.Verdict.ReportLint`)
* `"verify_receipt"` (delegating to `AIRLean.Verdict.ReportLint`)
* `"osv_export"` (delegating to `AIRLean.Report.Osv`)
* `"osv_check"` (delegating to `AIRLean.Report.Osv`)
* `"assumptions_diff"` (delegating to `AIRLean.Report.AssumptionsDiff`)
* `"diagnostics"` (delegating to `AIRLean.Report.Diagnostics`)

100% pure Lean 4 + standard `IO`: zero `sorry`, zero `partial def`, zero FFI, standard axioms only.
-/

namespace AIRLean.Cmd.ReportCmd
open Lean
open AIRLean.Report.Formats
open AIRLean.Report.Osv
open AIRLean.Report.AssumptionsDiff
open AIRLean.Report.Diagnostics
open AIRLean.Verdict.DiffCheck
open AIRLean.Verdict.ReportLint

def supportedOps : List String := [
  "ping",
  "render_sarif",
  "render_junit",
  "render_github",
  "render_markdown",
  "render_xcode",
  "render_suppress_toml",
  "render_html",
  "diff",
  "report_lint",
  "verify_receipt",
  "osv_export",
  "osv_check",
  "assumptions_diff",
  "diagnostics"
]

private def errJson (msg : String) : Json :=
  Json.mkObj [("ok", .bool false), ("error", .str msg)]

private def getField (j : Json) (k : String) : Option Json :=
  match j.getObjVal? k with
  | .ok v => some v
  | .error _ => none

private def getFirstField (j : Json) : List String → Option Json
  | [] => none
  | k :: ks =>
    match getField j k with
    | some v => some v
    | none => getFirstField j ks

private def getOptStr (j : Json) (k : String) : Option String :=
  match j.getObjVal? k with
  | .ok (.str s) => if s.isEmpty then none else some s
  | _ => none

private def getOptBool (j : Json) (k : String) (d : Bool := false) : Bool :=
  match j.getObjVal? k with
  | .ok (.bool b) => b
  | _ => d

private def getDocArg (j : Json) : Except String Json :=
  match getFirstField j ["doc", "findings_doc"] with
  | some (.obj kv) => .ok (.obj kv)
  | some _ => .error "reportcmd: 'doc' must be a JSON object"
  | none => .error "reportcmd: missing required object field 'doc'"

private def handleDiff (j : Json) : Except String Json := do
  let oldJson ← match getFirstField j ["old", "baseline"] with
    | some v => .ok v
    | none => .error "diff: missing required field 'old' (or 'baseline')"
  let newJson ← match getFirstField j ["new", "current"] with
    | some v => .ok v
    | none => .error "diff: missing required field 'new' (or 'current')"
  let oldDoc ← FindingsDoc.ofJson oldJson
  let newDoc ← FindingsDoc.ofJson newJson
  let includeSuppressed := getOptBool j "include_suppressed" false
  let failOnCoverageDrop := getOptBool j "fail_on_coverage_drop" false
  let failOnTiers : List Tier := match j.getObjVal? "fail_on" with
    | .ok (.arr a) =>
      let ts := a.toList.filterMap fun v => match v with | .str s => some (Tier.ofString s) | _ => none
      if ts.isEmpty then defaultFailOnTiers else ts
    | _ => defaultFailOnTiers
  let res := diffDocs oldDoc newDoc includeSuppressed
  let exitNat := decideDiffExit failOnTiers failOnCoverageDrop res
  pure (Json.mkObj [
    ("ok", .bool true),
    ("exit_code", .num exitNat),
    ("diff", res.toJson exitNat)
  ])

private def handleReportLint (j : Json) : Except String Json := do
  let docJson ← match getFirstField j ["doc", "findings_doc", "findings"] with
    | some v => .ok v
    | none => .error "report_lint: missing required field 'doc'"
  let reportText ← match getFirstField j ["report", "report_text", "markdown"] with
    | some (.str s) => .ok s
    | some _ => .error "report_lint: 'report' must be a string"
    | none => .error "report_lint: missing required string field 'report'"
  let gt ← extractGroundTruth docJson
  let errs := checkReportGT reportText gt
  pure (Json.mkObj [
    ("ok", .bool errs.isEmpty),
    ("error_count", .num errs.length),
    ("errors", .arr (errs.map LintError.toJson).toArray),
    ("ground_truth", gt.toJson)
  ])

private def handleVerifyReceipt (j : Json) : Except String Json := do
  let receiptJson ← match getFirstField j ["receipt", "doc"] with
    | some v => .ok v
    | none => .error "verify_receipt: missing required field 'receipt'"
  let rc ← verifyOptReceipt receiptJson
  pure (Json.mkObj [
    ("ok", .bool true),
    ("receipt", rc.toJson)
  ])

private def handleOsvExport (j : Json) : Except String Json := do
  let bugsJson ← match getFirstField j ["bugs", "known_bugs"] with
    | some (.arr a) => .ok a.toList
    | some _ => .error "osv_export: 'bugs' must be a JSON array"
    | none => .ok []
  let rows ← bugsJson.mapM KnownBugRow.ofJson
  let entries := exportOsvEntries rows
  let bundle := exportOsvBundleJson rows
  pure (Json.mkObj [
    ("ok", .bool true),
    ("schema_version", .str osvSchemaVersion),
    ("count", .num entries.length),
    ("bundle", bundle),
    ("vulnerabilities", .arr (entries.map OsvEntry.toJson).toArray)
  ])

private def handleOsvCheck (j : Json) : Except String Json := do
  let instJson := (getFirstField j ["installed", "versions"]).getD (Json.mkObj [])
  let installed ← parseInstalledJson instJson
  let entries ← match getFirstField j ["records", "vulnerabilities"] with
    | some (.arr a) => a.toList.mapM OsvEntry.ofJson
    | some _ => .error "osv_check: 'records' must be a JSON array"
    | none =>
      match getFirstField j ["bugs", "known_bugs"] with
      | some (.arr a) => do
        let rows ← a.toList.mapM KnownBugRow.ofJson
        pure (exportOsvEntries rows)
      | some _ => .error "osv_check: 'bugs' must be a JSON array"
      | none => .ok []
  let rep := checkInstalledVersions installed entries
  pure (Json.mkObj [
    ("ok", .bool true),
    ("result", rep.toJson)
  ])

private def handleAssumptionsDiff (j : Json) : Except String Json := do
  let curJson ← match getField j "current" with
    | some v => .ok v
    | none => .error "assumptions_diff: missing required field 'current'"
  let baseJson ← match getField j "baseline" with
    | some v => .ok v
    | none => .error "assumptions_diff: missing required field 'baseline'"
  let diffJson := compareAssumptionFootprintsJson curJson baseJson
  pure (Json.mkObj [
    ("ok", .bool true),
    ("result", diffJson)
  ])

private def handleDiagnostics (j : Json) : Except String Json := do
  let recJson ← match getFirstField j ["recording", "rec", "doc"] with
    | some v => .ok v
    | none => .ok j
  let cmpJson? := getFirstField j ["compare_to", "compare"]
  let resJson := diagnoseRecordingJson recJson cmpJson?
  pure (Json.mkObj [
    ("ok", .bool true),
    ("result", resJson)
  ])

/-- Pure JSON-RPC request dispatcher for `ReportCmd`. -/
def handleRequestPure (j : Json) : Except String Json := do
  let op ← match j.getObjVal? "op" with
    | .ok (.str s) => .ok s
    | _ => .error "reportcmd: missing string field 'op'"
  match op with
  | "ping" =>
    pure (Json.mkObj [
      ("ok", .bool true),
      ("engine", .str "airlean-report"),
      ("ops", .arr (supportedOps.map .str).toArray)
    ])
  | "render_sarif" =>
    let doc ← getDocArg j
    let sarifObj := renderSarif doc
    pure (Json.mkObj [
      ("ok", .bool true),
      ("sarif", sarifObj),
      ("output", .str (sarifObj.pretty ++ "\n"))
    ])
  | "render_junit" =>
    let doc ← getDocArg j
    pure (Json.mkObj [
      ("ok", .bool true),
      ("output", .str (renderJunit doc))
    ])
  | "render_github" =>
    let doc ← getDocArg j
    pure (Json.mkObj [
      ("ok", .bool true),
      ("output", .str (renderGithub doc))
    ])
  | "render_markdown" =>
    let doc ← getDocArg j
    pure (Json.mkObj [
      ("ok", .bool true),
      ("output", .str (renderMarkdown doc))
    ])
  | "render_xcode" =>
    let doc ← getDocArg j
    let cwd? := getOptStr j "cwd"
    pure (Json.mkObj [
      ("ok", .bool true),
      ("output", .str (renderXcode doc cwd?))
    ])
  | "render_suppress_toml" =>
    let doc ← getDocArg j
    let reason := (getOptStr j "reason").getD "TODO: explain why this finding is accepted"
    let expires? := getOptStr j "expires"
    pure (Json.mkObj [
      ("ok", .bool true),
      ("output", .str (renderSuppressToml doc reason expires?))
    ])
  | "render_html" =>
    let doc ← getDocArg j
    pure (Json.mkObj [
      ("ok", .bool true),
      ("output", .str (renderHtml doc))
    ])
  | "diff" => handleDiff j
  | "report_lint" => handleReportLint j
  | "verify_receipt" => handleVerifyReceipt j
  | "osv_export" => handleOsvExport j
  | "osv_check" => handleOsvCheck j
  | "assumptions_diff" => handleAssumptionsDiff j
  | "diagnostics" => handleDiagnostics j
  | other => .error s!"reportcmd: unknown op '{other}'"

/-- IO-capable JSON-RPC request handler (never throws; errors become `{"ok": false, "error": ...}`). -/
def handleRequest (j : Json) : IO Json := do
  match handleRequestPure j with
  | .ok res => pure res
  | .error e => pure (errJson e)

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

end AIRLean.Cmd.ReportCmd
