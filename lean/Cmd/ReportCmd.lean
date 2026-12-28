import Lean.Data.Json
import AIRLean.JsonUtil
import AIRLean.Verdict.DiffCheck
import AIRLean.Verdict.ReportLint
import AIRLean.Report.Formats
import AIRLean.Report.AssumptionsDiff
import AIRLean.Report.Diagnostics
import Cmd.JsonRpc

/-! # Pure Lean 4 Persistent Report Engine JSON-RPC Server (`AIRLean.Cmd.ReportCmd`)
Dispatches SARIF/JUnit/GitHub/Markdown/Xcode/Suppress-TOML/HTML rendering, diff, report lint,
assumptions-diff, and recording diagnostics. -/

namespace AIRLean.Cmd.ReportCmd
open Lean AIRLean.JsonUtil
open AIRLean.Cmd.JsonRpc (errJson notJsonErr okJson pingJson runJsonLoopIO)
open AIRLean.Report.Formats AIRLean.Report.AssumptionsDiff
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
    renderSuppressToml d ((jStrNE? j "reason").getD "replace with justification") (jStrNE? j "expires")),
  ("render_html", renderDocOp fun d _ => renderHtml d),
  ("diff", handleDiff),
  ("report_lint", handleReportLint),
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
