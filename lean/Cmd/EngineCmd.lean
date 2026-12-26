import Lean.Data.Json
import AIRLean.JsonUtil
import AIRLean.Engine.ShardMerge
import AIRLean.Engine.ConfigParse
import AIRLean.Engine.Sampling
import AIRLean.Engine.FindingsCore
import Cmd.JsonRpc

/-!
# Persistent Compiled Native JSON-RPC Engine Core (`Cmd.EngineCmd`)

Dispatches pure Lean 4 Engine Core operations over a persistent newline-delimited JSON-RPC loop
(one JSON request line in -> one JSON response line out):
- `"ping"`
- `"shard_merge"`
- `"config_parse"`
- `"config_validate"`
- `"sample_tgs"`
- `"group_findings"`
- `"apply_suppressions"`
- `"fingerprint_finding"`
- `"telemetry_summary"`

All definitions are total (zero `sorry`, zero `partial def`, standard 3 axioms only).
-/

namespace AIRLean.Cmd.EngineCmd

open Lean
open AIRLean.JsonUtil
open AIRLean.Cmd.JsonRpc (errJson notJsonErr okJson pingJson runJsonLoopIO)
open AIRLean.Engine.ShardMerge
open AIRLean.Engine.ConfigParse
open AIRLean.Engine.Sampling
open AIRLean.Engine.FindingsCore

def supportedOps : List String := [
  "ping",
  "shard_merge",
  "config_parse",
  "config_validate",
  "sample_tgs",
  "group_findings",
  "apply_suppressions",
  "fingerprint_finding",
  "telemetry_summary"
]

/-! ## Individual operation handlers -/

private def handlePing : Json :=
  pingJson "airlean-engine-core" supportedOps

private def handleShardMerge (j : Json) : Except String Json := do
  let rawReports ← reqArr j "reports"
  let reports := rawReports.map ShardReport.fromJson
  let failOn : List Tier :=
    match jArr? j "fail_on" with
    | some xs => (xs.filterMap asStr?).map Tier.ofString
    | none => [.confirmed, .definite]
  let merged := mergeShards reports failOn
  .ok (okJson [("report", merged.toJson)])

private def handleConfigParse (j : Json) : Except String Json := do
  let text ← reqStr j "text"
  match parseToml text with
  | .error e => .error s!"config_parse: {e}"
  | .ok doc =>
    let defaults ← configMapFromJson (jGet j "defaults")
    let cli ← configMapFromJson (jGet j "cli")
    let merged := configMerge defaults (docToConfigMap doc) cli
    .ok (okJson [
      ("doc", doc.toJson),
      ("merged", configMapToJson merged)
    ])

private def handleConfigValidate (j : Json) : Except String Json := do
  let text ← reqStr j "text"
  match parseToml text with
  | .error e =>
    .ok (okJson [("valid", .bool false), ("errors", jStrArr [e])])
  | .ok doc =>
    match configValidate doc with
    | .ok validDoc =>
      .ok (okJson [("valid", .bool true), ("errors", .arr #[]), ("doc", validDoc.toJson)])
    | .error errs =>
      .ok (okJson [("valid", .bool false), ("errors", jStrArr errs)])

private def handleSampleTgs (j : Json) : Except String Json := do
  let grid ← Dim3.fromJson (jGet j "grid")
  let tg ← match jGet? j "tg" with
    | some v => Dim3.fromJson v
    | none => .ok ⟨1, 1, 1⟩
  let budget := jNat j "budget" 16
  let structural := jBool j "structural"
  let dims := gridTgDims grid tg
  let sampled := if structural then sampleStructuralTgs grid tg budget else sampleTgs grid tg budget
  .ok (okJson [
    ("tg_dims", dims.toJson),
    ("count", .num sampled.length),
    ("tgs", .arr (sampled.map Dim3.toJson).toArray)
  ])

private def handleGroupFindings (j : Json) : Except String Json := do
  let rawFindings ← reqArr j "findings"
  let findings := rawFindings.map EngineFinding.fromJson
  let ordered := if jBool j "sort" true then sortFindings findings else findings
  let groups := groupFindings ordered
  .ok (okJson [
    ("total", .num ordered.length),
    ("group_count", .num groups.length),
    ("groups", .arr (groups.map FindingGroup.toJson).toArray),
    ("sorted", .arr (ordered.map EngineFinding.toJson).toArray)
  ])

private def handleApplySuppressions (j : Json) : Except String Json := do
  let findings := (← reqArr j "findings").map EngineFinding.fromJson
  let rules := (← reqArr j "rules").map SuppressionRule.fromJson
  let result := applySuppressions rules findings
  let suppressedCount := (result.filter (·.suppressed)).length
  .ok (okJson [
    ("total", .num result.length),
    ("suppressed_count", .num suppressedCount),
    ("findings", .arr (result.map EngineFinding.toJson).toArray)
  ])

private def handleFingerprintFinding (j : Json) : Except String Json := do
  let f := EngineFinding.fromJson ((jGet? j "finding").getD j)
  .ok (okJson [
    ("fingerprint", .str (fingerprintFinding f)),
    ("place", .str (canonicalPlace f.src f.line f.airAnchor))
  ])

private def handleTelemetrySummary (j : Json) : Except String Json := do
  let records := (← reqArr j "records").map StageTiming.fromJson
  .ok (okJson [("summary", (summarizeTelemetry records).toJson)])

/-! ## Top-level JSON-RPC dispatcher -/

/-- Pure JSON-RPC request dispatcher. -/
def handleRequestPure (j : Json) : Except String Json :=
  match jGet j "op" with
  | .str "ping" => .ok handlePing
  | .str "shard_merge" => handleShardMerge j
  | .str "config_parse" => handleConfigParse j
  | .str "config_validate" => handleConfigValidate j
  | .str "sample_tgs" => handleSampleTgs j
  | .str "group_findings" => handleGroupFindings j
  | .str "apply_suppressions" => handleApplySuppressions j
  | .str "fingerprint_finding" => handleFingerprintFinding j
  | .str "telemetry_summary" => handleTelemetrySummary j
  | .str op => .error s!"enginecmd: unknown op '{op}'"
  | other => .error s!"enginecmd: op must be a string, got {other.compress}"

/-- IO JSON-RPC request handler returning structured `{ok: false, error: ...}` on failure. -/
def handleRequest (j : Json) : IO Json :=
  pure (match handleRequestPure j with | .ok res => res | .error e => errJson e)

/-- Persistent newline-delimited JSON-RPC loop (zero `partial def`). -/
def main : IO UInt32 :=
  runJsonLoopIO handleRequest (onParseErr := notJsonErr)

end AIRLean.Cmd.EngineCmd
