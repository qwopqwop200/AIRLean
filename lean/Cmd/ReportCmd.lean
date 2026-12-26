import Lean.Data.Json
import AIRLean.JsonUtil
import AIRLean.Verdict.DiffCheck
import AIRLean.Verdict.ReportLint
import AIRLean.Report.Formats
import AIRLean.Report.Osv
import AIRLean.Report.AssumptionsDiff
import AIRLean.Report.Diagnostics
import Cmd.JsonRpc

/-! # Pure Lean 4 Persistent Report Engine JSON-RPC Server (`AIRLean.Cmd.ReportCmd`)
Dispatches SARIF/JUnit/GitHub/Markdown/Xcode/Suppress-TOML/HTML rendering, diff, report lint,
receipt verification, OSV 1.6.0, assumptions-diff, and recording diagnostics. -/

namespace AIRLean.Cmd.ReportCmd
open Lean AIRLean.JsonUtil
open AIRLean.Cmd.JsonRpc (errJson notJsonErr okJson pingJson runJsonLoopIO)
open AIRLean.Report.Formats AIRLean.Report.Osv AIRLean.Report.AssumptionsDiff
open AIRLean.Report.Diagnostics AIRLean.Verdict.DiffCheck AIRLean.Verdict.ReportLint

private def reqFirst (j : Json) (keys : List String) (err : String) : Except String Json :=
  (jFirst? j keys).elim (.error err) .ok

private def reqFirstStr (j : Json) (keys : List String) (missErr typeErr : String) : Except String String :=
  match jFirst? j keys with
  | some (.str s) => .ok s
  | some _ => .error typeErr
  | none => .error missErr

private def optFirstArr (j : Json) (keys : List String) (typeErr : String) : Except String (Option (List Json)) :=
  match jFirst? j keys with
  | some (.arr a) => .ok (some a.toList)
  | some _ => .error typeErr
  | none => .ok none

private def getDocArg (j : Json) : Except String Json :=
  match jFirst? j ["doc", "findings_doc"] with
  | some (.obj kv) => .ok (.obj kv)
  | some _ => .error "reportcmd: 'doc' must be a JSON object"
  | none => .error "reportcmd: missing required object field 'doc'"

private def handleDiff (j : Json) : Except String Json := do
  let oldDoc ← FindingsDoc.ofJson (← reqFirst j ["old", "baseline"] "diff: missing required field 'old' (or 'baseline')")
  let newDoc ← FindingsDoc.ofJson (← reqFirst j ["new", "current"] "diff: missing required field 'new' (or 'current')")
  let failOnTiers : List Tier :=
    let ts := (jStrList j "fail_on").map Tier.ofString
    if ts.isEmpty then defaultFailOnTiers else ts
  let res := diffDocs oldDoc newDoc (jBool j "include_suppressed")
  let exitNat := decideDiffExit failOnTiers (jBool j "fail_on_coverage_drop") res
  pure (okJson [("exit_code", .num exitNat), ("diff", res.toJson exitNat)])

private def handleReportLint (j : Json) : Except String Json := do
  let gt ← extractGroundTruth (← reqFirst j ["doc", "findings_doc", "findings"] "report_lint: missing required field 'doc'")
  let reportText ← reqFirstStr j ["report", "report_text", "markdown"]
    "report_lint: missing required string field 'report'" "report_lint: 'report' must be a string"
  let errs := checkReportGT reportText gt
  pure (Json.mkObj [("ok", .bool errs.isEmpty), ("error_count", .num errs.length),
    ("errors", .arr (errs.map LintError.toJson).toArray), ("ground_truth", gt.toJson)])

private def handleVerifyReceipt (j : Json) : Except String Json := do
  let rc ← verifyOptReceipt (← reqFirst j ["receipt", "doc"] "verify_receipt: missing required field 'receipt'")
  pure (okJson [("receipt", rc.toJson)])

private def handleOsvExport (j : Json) : Except String Json := do
  let bugsJson := (← optFirstArr j ["bugs", "known_bugs"] "osv_export: 'bugs' must be a JSON array").getD []
  let rows ← bugsJson.mapM KnownBugRow.ofJson
  let entries := exportOsvEntries rows
  pure (okJson [("schema_version", .str osvSchemaVersion), ("count", .num entries.length),
    ("bundle", exportOsvBundleJson rows), ("vulnerabilities", .arr (entries.map OsvEntry.toJson).toArray)])

private def handleOsvCheck (j : Json) : Except String Json := do
  let installed ← parseInstalledJson ((jFirst? j ["installed", "versions"]).getD (Json.mkObj []))
  let entries ← match ← optFirstArr j ["records", "vulnerabilities"] "osv_check: 'records' must be a JSON array" with
    | some rs => rs.mapM OsvEntry.ofJson
    | none =>
      let bs := (← optFirstArr j ["bugs", "known_bugs"] "osv_check: 'bugs' must be a JSON array").getD []
      exportOsvEntries <$> bs.mapM KnownBugRow.ofJson
  pure (okJson [("result", (checkInstalledVersions installed entries).toJson)])

private def handleAssumptionsDiff (j : Json) : Except String Json := do
  let curJson ← (jGet? j "current").elim (.error "assumptions_diff: missing required field 'current'") .ok
  let baseJson ← (jGet? j "baseline").elim (.error "assumptions_diff: missing required field 'baseline'") .ok
  pure (okJson [("result", compareAssumptionFootprintsJson curJson baseJson)])

private def handleDiagnostics (j : Json) : Except String Json :=
  pure (okJson [("result", diagnoseRecordingJson ((jFirst? j ["recording", "rec", "doc"]).getD j)
    (jFirst? j ["compare_to", "compare"]))])

private def renderDocOp (f : Json → Json → String) (j : Json) : Except String Json := do
  pure (okJson [("output", .str (f (← getDocArg j) j))])

private def opTable : List (String × (Json → Except String Json)) := [
  ("render_sarif", fun j => do
    let s := renderSarif (← getDocArg j)
    pure (okJson [("sarif", s), ("output", .str (s.pretty ++ "\n"))])),
  ("render_junit", renderDocOp fun d _ => renderJunit d),
  ("render_github", renderDocOp fun d _ => renderGithub d),
  ("render_markdown", renderDocOp fun d _ => renderMarkdown d),
  ("render_xcode", renderDocOp fun d j => renderXcode d (jStrNE? j "cwd")),
  ("render_suppress_toml", renderDocOp fun d j =>
    renderSuppressToml d ((jStrNE? j "reason").getD "TODO: explain why this finding is accepted") (jStrNE? j "expires")),
  ("render_html", renderDocOp fun d _ => renderHtml d),
  ("diff", handleDiff),
  ("report_lint", handleReportLint),
  ("verify_receipt", handleVerifyReceipt),
  ("osv_export", handleOsvExport),
  ("osv_check", handleOsvCheck),
  ("assumptions_diff", handleAssumptionsDiff),
  ("diagnostics", handleDiagnostics)
]

def supportedOps : List String := "ping" :: opTable.map Prod.fst

/-- Pure JSON-RPC request dispatcher for `ReportCmd`. -/
def handleRequestPure (j : Json) : Except String Json := do
  let op ← (jStr? j "op").elim (.error "reportcmd: missing string field 'op'") .ok
  if op == "ping" then pure (pingJson "airlean-report" supportedOps)
  else match opTable.lookup op with
    | some h => h j
    | none => .error s!"reportcmd: unknown op '{op}'"

/-- IO-capable JSON-RPC request handler (never throws; errors become `{"ok": false, "error": ...}`). -/
def handleRequest (j : Json) : IO Json :=
  pure (match handleRequestPure j with | .ok res => res | .error e => errJson e)

/-- Persistent newline-delimited JSON-RPC loop (zero `partial def`). -/
def main : IO UInt32 := runJsonLoopIO handleRequest (onParseErr := notJsonErr)

end AIRLean.Cmd.ReportCmd
