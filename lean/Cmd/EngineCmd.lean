import Lean.Data.Json
import AIRLean.JsonUtil
import AIRLean.Engine.ShardMerge
import AIRLean.Engine.ConfigParse
import AIRLean.Engine.Sampling
import AIRLean.Engine.FindingsCore
import Cmd.JsonRpc

/-! Persistent compiled native JSON-RPC Engine Core (`Cmd.EngineCmd`). Total (zero `partial def`). -/

namespace AIRLean.Cmd.EngineCmd

open Lean AIRLean.JsonUtil
open AIRLean.Cmd.JsonRpc (errJson liftEx jArrMap notJsonErr okJson pingJson runJsonLoopIO)
open AIRLean.Engine.ShardMerge AIRLean.Engine.ConfigParse AIRLean.Engine.Sampling AIRLean.Engine.FindingsCore

private def reqMap {α : Type} (j : Json) (k : String) (f : Json → α) : Except String (List α) :=
  (·.map f) <$> reqArr j k

private def handleShardMerge (j : Json) : Except String Json := do
  let reports ← (← reqArr j "reports").mapM ShardReport.fromJsonChecked
  let failOn := ((jArr? j "fail_on").map fun xs => (xs.filterMap asStr?).map Tier.ofString).getD [.confirmed, .definite]
  .ok (okJson [("report", (mergeShards reports failOn).toJson)])

private def handleConfigParse (j : Json) : Except String Json := do
  let doc ← (parseToml (← reqStr j "text")).mapError (s!"config_parse: {·}")
  let merged := configMerge (← configMapFromJson (jGet j "defaults")) (docToConfigMap doc) (← configMapFromJson (jGet j "cli"))
  .ok (okJson [("doc", doc.toJson), ("merged", configMapToJson merged)])

private def handleConfigValidate (j : Json) : Except String Json := do
  let bad (es : List String) := okJson [("valid", .bool false), ("errors", jStrArr es)]
  match parseToml (← reqStr j "text") with
  | .error e => .ok (bad [e])
  | .ok doc => match configValidate doc with
    | .ok validDoc => .ok (okJson [("valid", .bool true), ("errors", .arr #[]), ("doc", validDoc.toJson)])
    | .error errs => .ok (bad errs)

private def handleSampleTgs (j : Json) : Except String Json := do
  let grid ← Dim3.fromJson (jGet j "grid")
  let tg ← match jGet? j "tg" with | some v => Dim3.fromJson v | none => .ok ⟨1, 1, 1⟩
  let (budget, structural) := (jNat j "budget" 16, jBool j "structural")
  let sampled := (if structural then sampleStructuralTgs else sampleTgs) grid tg budget
  .ok (okJson [("tg_dims", (gridTgDims grid tg).toJson), ("count", .num sampled.length),
    ("tgs", jArrMap sampled Dim3.toJson)])

private def handleGroupFindings (j : Json) : Except String Json := do
  let findings ← reqMap j "findings" EngineFinding.fromJson
  let ordered := if jBool j "sort" true then sortFindings findings else findings
  let groups := groupFindings ordered
  .ok (okJson [("total", .num ordered.length), ("group_count", .num groups.length),
    ("groups", jArrMap groups FindingGroup.toJson), ("sorted", jArrMap ordered EngineFinding.toJson)])

private def handleApplySuppressions (j : Json) : Except String Json := do
  let result := applySuppressions (← reqMap j "rules" SuppressionRule.fromJson) (← reqMap j "findings" EngineFinding.fromJson)
  .ok (okJson [("total", .num result.length), ("suppressed_count", .num (result.filter (·.suppressed)).length),
    ("findings", jArrMap result EngineFinding.toJson)])

private def handleFingerprintFinding (j : Json) : Except String Json := do
  let f := EngineFinding.fromJson ((jGet? j "finding").getD j)
  .ok (okJson [("fingerprint", .str (fingerprintFinding f)), ("place", .str (canonicalPlace f.src f.line f.airAnchor))])

private def handleTelemetrySummary (j : Json) : Except String Json := do
  .ok (okJson [("summary", (summarizeTelemetry (← reqMap j "records" StageTiming.fromJson)).toJson)])

private def opTable : List (String × (Json → Except String Json)) := [
  ("shard_merge", handleShardMerge), ("config_parse", handleConfigParse),
  ("config_validate", handleConfigValidate), ("sample_tgs", handleSampleTgs),
  ("group_findings", handleGroupFindings), ("apply_suppressions", handleApplySuppressions),
  ("fingerprint_finding", handleFingerprintFinding), ("telemetry_summary", handleTelemetrySummary)]

def supportedOps : List String := "ping" :: opTable.map Prod.fst

def handleRequestPure (j : Json) : Except String Json :=
  match jGet j "op" with
  | .str "ping" => .ok (pingJson "airlean-engine-core" supportedOps)
  | .str op => match opTable.lookup op with | some h => h j | none => .error s!"enginecmd: unknown op '{op}'"
  | other => .error s!"enginecmd: op must be a string, got {other.compress}"

def handleRequest (j : Json) : IO Json := liftEx (handleRequestPure j)

def main : IO UInt32 := runJsonLoopIO handleRequest (onParseErr := notJsonErr)

end AIRLean.Cmd.EngineCmd
