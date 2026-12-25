import Lean.Data.Json
import AIRLean.Verdict.JsonLax
import AIRLean.Engine.ShardMerge
import AIRLean.Engine.ConfigParse
import AIRLean.Engine.Sampling
import AIRLean.Engine.FindingsCore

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
open AIRLean.Engine.ShardMerge
open AIRLean.Engine.ConfigParse
open AIRLean.Engine.Sampling
open AIRLean.Engine.FindingsCore

private def getField (j : Json) (k : String) : Json :=
  (j.getObjVal? k).toOption.getD .null

private def parseNatField (j : Json) (k : String) (default : Nat := 0) : Nat :=
  match getField j k with
  | .num ⟨m, 0⟩ => if m ≥ 0 then m.toNat else default
  | _ => default

private def parseStrField (j : Json) (k : String) : Except String String :=
  match getField j k with
  | .str s => .ok s
  | other => .error s!"expected string field '{k}', got {other.compress}"

private def parseArrField (j : Json) (k : String) : Except String (List Json) :=
  match getField j k with
  | .arr a => .ok a.toList
  | other => .error s!"expected array field '{k}', got {other.compress}"

/-! ## Individual operation handlers -/

private def handlePing : Json :=
  Json.mkObj [
    ("ok", .bool true),
    ("engine", .str "airlean-engine-core"),
    ("ops", .arr #[
      .str "ping",
      .str "shard_merge",
      .str "config_parse",
      .str "config_validate",
      .str "sample_tgs",
      .str "group_findings",
      .str "apply_suppressions",
      .str "fingerprint_finding",
      .str "telemetry_summary"
    ])
  ]

private def handleShardMerge (j : Json) : Except String Json := do
  let rawReports ← parseArrField j "reports"
  let reports := rawReports.map ShardReport.fromJson
  let failOn : List Tier :=
    match getField j "fail_on" with
    | .arr a =>
      a.toList.filterMap fun x =>
        match x with
        | .str s => some (Tier.ofString s)
        | _ => none
    | _ => [.confirmed, .definite]
  let merged := mergeShards reports failOn
  .ok (Json.mkObj [("ok", .bool true), ("report", merged.toJson)])

private def handleConfigParse (j : Json) : Except String Json := do
  let text ← parseStrField j "text"
  match parseToml text with
  | .error e => .error s!"config_parse: {e}"
  | .ok doc =>
    let defaults ← configMapFromJson (getField j "defaults")
    let cli ← configMapFromJson (getField j "cli")
    let merged := configMerge defaults (docToConfigMap doc) cli
    .ok (Json.mkObj [
      ("ok", .bool true),
      ("doc", doc.toJson),
      ("merged", configMapToJson merged)
    ])

private def handleConfigValidate (j : Json) : Except String Json := do
  let text ← parseStrField j "text"
  match parseToml text with
  | .error e =>
    .ok (Json.mkObj [
      ("ok", .bool true),
      ("valid", .bool false),
      ("errors", .arr #[.str e])
    ])
  | .ok doc =>
    match configValidate doc with
    | .ok validDoc =>
      .ok (Json.mkObj [
        ("ok", .bool true),
        ("valid", .bool true),
        ("errors", .arr #[]),
        ("doc", validDoc.toJson)
      ])
    | .error errs =>
      .ok (Json.mkObj [
        ("ok", .bool true),
        ("valid", .bool false),
        ("errors", .arr (errs.map Json.str).toArray)
      ])

private def handleSampleTgs (j : Json) : Except String Json := do
  let grid ← Dim3.fromJson (getField j "grid")
  let tg ←
    match (j.getObjVal? "tg").toOption with
    | some v => Dim3.fromJson v
    | none => .ok ⟨1, 1, 1⟩
  let budget := parseNatField j "budget" 16
  let structural := match (j.getObjVal? "structural").toOption with
    | some (.bool b) => b
    | _ => false
  let dims := gridTgDims grid tg
  let sampled := if structural then sampleStructuralTgs grid tg budget else sampleTgs grid tg budget
  .ok (Json.mkObj [
    ("ok", .bool true),
    ("tg_dims", dims.toJson),
    ("count", .num sampled.length),
    ("tgs", .arr (sampled.map Dim3.toJson).toArray)
  ])

private def handleGroupFindings (j : Json) : Except String Json := do
  let rawFindings ← parseArrField j "findings"
  let findings := rawFindings.map EngineFinding.fromJson
  let doSort := match getField j "sort" with
    | .bool b => b
    | _ => true
  let ordered := if doSort then sortFindings findings else findings
  let groups := groupFindings ordered
  .ok (Json.mkObj [
    ("ok", .bool true),
    ("total", .num ordered.length),
    ("group_count", .num groups.length),
    ("groups", .arr (groups.map FindingGroup.toJson).toArray),
    ("sorted", .arr (ordered.map EngineFinding.toJson).toArray)
  ])

private def handleApplySuppressions (j : Json) : Except String Json := do
  let rawFindings ← parseArrField j "findings"
  let rawRules ← parseArrField j "rules"
  let findings := rawFindings.map EngineFinding.fromJson
  let rules := rawRules.map SuppressionRule.fromJson
  let result := applySuppressions rules findings
  let suppressedCount := (result.filter (·.suppressed)).length
  .ok (Json.mkObj [
    ("ok", .bool true),
    ("total", .num result.length),
    ("suppressed_count", .num suppressedCount),
    ("findings", .arr (result.map EngineFinding.toJson).toArray)
  ])

private def handleFingerprintFinding (j : Json) : Except String Json := do
  let target := match (j.getObjVal? "finding").toOption with
    | some f => f
    | none => j
  let f := EngineFinding.fromJson target
  let fp := fingerprintFinding f
  .ok (Json.mkObj [
    ("ok", .bool true),
    ("fingerprint", .str fp),
    ("place", .str (canonicalPlace f.src f.line f.airAnchor))
  ])

private def handleTelemetrySummary (j : Json) : Except String Json := do
  let rawRecords ← parseArrField j "records"
  let records := rawRecords.map StageTiming.fromJson
  let summary := summarizeTelemetry records
  .ok (Json.mkObj [
    ("ok", .bool true),
    ("summary", summary.toJson)
  ])

/-! ## Top-level JSON-RPC dispatcher -/

/-- Pure JSON-RPC request dispatcher. -/
def handleRequestPure (j : Json) : Except String Json :=
  match getField j "op" with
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
  match handleRequestPure j with
  | .ok res => pure res
  | .error e => pure (Json.mkObj [("ok", .bool false), ("error", .str e)])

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
        | .error e => pure (Json.mkObj [("ok", .bool false), ("error", .str s!"not JSON: {e}")])
      out.putStrLn res.compress
      out.flush
  return 0

end AIRLean.Cmd.EngineCmd
