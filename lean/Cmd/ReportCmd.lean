import Lean.Data.Json
import AIRLean.JsonUtil
import AIRLean.Verdict.DiffCheck
import AIRLean.Verdict.ReportLint
import AIRLean.Report.Formats
import AIRLean.Report.Osv
import AIRLean.Report.AssumptionsDiff
import AIRLean.Report.Diagnostics
import Cmd.JsonRpc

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
open AIRLean.JsonUtil
open AIRLean.Cmd.JsonRpc (errJson notJsonErr okJson pingJson runJsonLoopIO)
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

private def getDocArg (j : Json) : Except String Json :=
  match jFirst? j ["doc", "findings_doc"] with
  | some (.obj kv) => .ok (.obj kv)
  | some _ => .error "reportcmd: 'doc' must be a JSON object"
  | none => .error "reportcmd: missing required object field 'doc'"

private def handleDiff (j : Json) : Except String Json := do
  let oldJson ← match jFirst? j ["old", "baseline"] with
    | some v => .ok v
    | none => .error "diff: missing required field 'old' (or 'baseline')"
  let newJson ← match jFirst? j ["new", "current"] with
    | some v => .ok v
    | none => .error "diff: missing required field 'new' (or 'current')"
  let oldDoc ← FindingsDoc.ofJson oldJson
  let newDoc ← FindingsDoc.ofJson newJson
  let includeSuppressed := jBool j "include_suppressed"
  let failOnCoverageDrop := jBool j "fail_on_coverage_drop"
  let failOnTiers : List Tier :=
    let ts := (jStrList j "fail_on").map Tier.ofString
    if ts.isEmpty then defaultFailOnTiers else ts
  let res := diffDocs oldDoc newDoc includeSuppressed
  let exitNat := decideDiffExit failOnTiers failOnCoverageDrop res
  pure (okJson [
    ("exit_code", .num exitNat),
    ("diff", res.toJson exitNat)
  ])

private def handleReportLint (j : Json) : Except String Json := do
  let docJson ← match jFirst? j ["doc", "findings_doc", "findings"] with
    | some v => .ok v
    | none => .error "report_lint: missing required field 'doc'"
  let reportText ← match jFirst? j ["report", "report_text", "markdown"] with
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
  let receiptJson ← match jFirst? j ["receipt", "doc"] with
    | some v => .ok v
    | none => .error "verify_receipt: missing required field 'receipt'"
  let rc ← verifyOptReceipt receiptJson
  pure (okJson [("receipt", rc.toJson)])

private def handleOsvExport (j : Json) : Except String Json := do
  let bugsJson ← match jFirst? j ["bugs", "known_bugs"] with
    | some (.arr a) => .ok a.toList
    | some _ => .error "osv_export: 'bugs' must be a JSON array"
    | none => .ok []
  let rows ← bugsJson.mapM KnownBugRow.ofJson
  let entries := exportOsvEntries rows
  let bundle := exportOsvBundleJson rows
  pure (okJson [
    ("schema_version", .str osvSchemaVersion),
    ("count", .num entries.length),
    ("bundle", bundle),
    ("vulnerabilities", .arr (entries.map OsvEntry.toJson).toArray)
  ])

private def handleOsvCheck (j : Json) : Except String Json := do
  let instJson := (jFirst? j ["installed", "versions"]).getD (Json.mkObj [])
  let installed ← parseInstalledJson instJson
  let entries ← match jFirst? j ["records", "vulnerabilities"] with
    | some (.arr a) => a.toList.mapM OsvEntry.ofJson
    | some _ => .error "osv_check: 'records' must be a JSON array"
    | none =>
      match jFirst? j ["bugs", "known_bugs"] with
      | some (.arr a) => do
        let rows ← a.toList.mapM KnownBugRow.ofJson
        pure (exportOsvEntries rows)
      | some _ => .error "osv_check: 'bugs' must be a JSON array"
      | none => .ok []
  let rep := checkInstalledVersions installed entries
  pure (okJson [("result", rep.toJson)])

private def handleAssumptionsDiff (j : Json) : Except String Json := do
  let curJson ← match jGet? j "current" with
    | some v => .ok v
    | none => .error "assumptions_diff: missing required field 'current'"
  let baseJson ← match jGet? j "baseline" with
    | some v => .ok v
    | none => .error "assumptions_diff: missing required field 'baseline'"
  pure (okJson [("result", compareAssumptionFootprintsJson curJson baseJson)])

private def handleDiagnostics (j : Json) : Except String Json := do
  let recJson := (jFirst? j ["recording", "rec", "doc"]).getD j
  let cmpJson? := jFirst? j ["compare_to", "compare"]
  pure (okJson [("result", diagnoseRecordingJson recJson cmpJson?)])

/-- Pure JSON-RPC request dispatcher for `ReportCmd`. -/
def handleRequestPure (j : Json) : Except String Json := do
  let op ← match jStr? j "op" with
    | some s => .ok s
    | none => .error "reportcmd: missing string field 'op'"
  match op with
  | "ping" => pure (pingJson "airlean-report" supportedOps)
  | "render_sarif" =>
    let sarifObj := renderSarif (← getDocArg j)
    pure (okJson [("sarif", sarifObj), ("output", .str (sarifObj.pretty ++ "\n"))])
  | "render_junit" => pure (okJson [("output", .str (renderJunit (← getDocArg j)))])
  | "render_github" => pure (okJson [("output", .str (renderGithub (← getDocArg j)))])
  | "render_markdown" => pure (okJson [("output", .str (renderMarkdown (← getDocArg j)))])
  | "render_xcode" =>
    pure (okJson [("output", .str (renderXcode (← getDocArg j) (jStrNE? j "cwd")))])
  | "render_suppress_toml" =>
    let reason := (jStrNE? j "reason").getD "TODO: explain why this finding is accepted"
    pure (okJson [("output", .str (renderSuppressToml (← getDocArg j) reason (jStrNE? j "expires")))])
  | "render_html" => pure (okJson [("output", .str (renderHtml (← getDocArg j)))])
  | "diff" => handleDiff j
  | "report_lint" => handleReportLint j
  | "verify_receipt" => handleVerifyReceipt j
  | "osv_export" => handleOsvExport j
  | "osv_check" => handleOsvCheck j
  | "assumptions_diff" => handleAssumptionsDiff j
  | "diagnostics" => handleDiagnostics j
  | other => .error s!"reportcmd: unknown op '{other}'"

/-- IO-capable JSON-RPC request handler (never throws; errors become `{"ok": false, "error": ...}`). -/
def handleRequest (j : Json) : IO Json :=
  pure (match handleRequestPure j with | .ok res => res | .error e => errJson e)

/-- Persistent newline-delimited JSON-RPC loop (zero `partial def`). -/
def main : IO UInt32 :=
  runJsonLoopIO handleRequest (onParseErr := notJsonErr)

end AIRLean.Cmd.ReportCmd
