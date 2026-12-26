import Lean.Data.Json
import AIRLean.JsonUtil
import AIRLean.Engine.InitGen
import AIRLean.Engine.MutateCore
import AIRLean.Engine.CacheKey
import AIRLean.Engine.CliFormat
import Cmd.JsonRpc

/-! # Persistent Compiled Native JSON-RPC Dispatcher (`lean/Cmd/UtilCmd.lean`)
Dispatches `InitGen`, `MutateCore`, `CacheKey`, and `CliFormat` ops plus `ping`. -/

namespace AIRLean.Cmd.UtilCmd

open Lean AIRLean.JsonUtil AIRLean.Engine
open AIRLean.Cmd.JsonRpc (notJsonErr runJsonLoopIO)

private def jsonValToString : Json → String
  | .str s => s
  | .bool b => if b then "true" else "false"
  | .num n => toString n
  | .null => "null"
  | other => other.compress

private def parsePairs : Json → List (String × String)
  | .obj m => m.toList.map fun (k, v) => (k, jsonValToString v)
  | .arr arr => arr.toList.filterMap fun
      | .arr #[k, v] => some (jsonValToString k, jsonValToString v)
      | _ => none
  | _ => []

private def optOrErr {α : Type} (o : Option α) (msg : String) (k : α → Json) : Json :=
  o.elim (jErr msg) k

private def projectInputOfJson (j : Json) : InitGen.ProjectInput :=
  { files := jStrList j "files", dependencies := jStrList j "dependencies", hasPytest := jBool j "has_pytest" }

private def projectInfoOfJson (j : Json) : InitGen.ProjectInfo :=
  match jStr? j "project_type" >>= InitGen.ProjectType.ofString? with
  | some ptype =>
    let base := InitGen.defaultInfoForType ptype
    { base with
      kind := jStr j "kind" base.kind, label := jStr j "label" base.label,
      suggestedCommand := jStr j "suggested_command" base.suggestedCommand,
      nextCommand := jStr j "next_command" base.nextCommand,
      metalFiles := (jGet? j "metal_files").elim base.metalFiles asStrList }
  | none => InitGen.detectProjectInfo (projectInputOfJson j)

private def handleInitDetect (j : Json) : Json :=
  let info := InitGen.detectProjectInfo (projectInputOfJson j)
  jOk [("project_type", .str info.projectType.toString), ("kind", .str info.kind),
    ("frameworks", jStrArr info.frameworks), ("metal_files", jStrArr info.metalFiles),
    ("suggested_command", .str info.suggestedCommand), ("next_command", .str info.nextCommand),
    ("label", .str info.label)]

private def handleInitToml (j : Json) : Json :=
  let info := projectInfoOfJson j
  jOk [("project_type", .str info.projectType.toString), ("label", .str info.label),
    ("toml", .str (InitGen.renderAirleanToml info))]

private def handleInitCi (j : Json) : Json :=
  let info := projectInfoOfJson j
  jOk [("project_type", .str info.projectType.toString),
    ("suggested_command", .str info.suggestedCommand), ("yaml", .str (InitGen.renderCiYaml info))]

private def handleMutateGen (j : Json) : Json :=
  optOrErr (jStr? j "source") "mutate_gen: missing string field 'source'" fun src =>
    let mutants := MutateCore.generateMutants src (jStr? j "kernel") (jNat? j "max_mutants")
    jOk [("count", .num mutants.length), ("mutants", .arr (mutants.map fun m =>
      Json.mkObj [("name", .str m.name), ("kind", .str m.kind.toString),
        ("line", .num m.line), ("source", .str m.source)]).toArray)]

private def handleMutateClassify (j : Json) : Json :=
  let inp : MutateCore.MutantEvalInput :=
    { status := MutateCore.EvalStatus.ofString (jStr j "status" "unknown"),
      hasBuildError := jBool j "has_build_error", hasSyntaxError := jBool j "has_syntax_error",
      hasCounterexample := jBool j "has_counterexample", hasProofRefutation := jBool j "has_proof_refutation",
      reason := jStr j "reason" }
  let cls := MutateCore.classifyMutant inp
  jOk [("classification", .str cls.toString), ("killed", .bool cls.isKilled), ("reason", .str inp.reason)]

private def handleCacheKey (j : Json) : Json :=
  optOrErr (do pure (← jStr? j "kernel_name", ← jStr? j "air_sha256"))
    "cache_key: missing string fields 'kernel_name' and 'air_sha256'" fun (kernelName, airSha256) =>
      let inp : CacheKey.CacheKeyInput :=
        { schemaVersion := jNat j "schema_version" 1, kernelName, airSha256,
          launchParams := parsePairs (jGet j "launch_params"), flags := parsePairs (jGet j "flags") }
      jOk [("cache_key", .str (CacheKey.cacheKey inp)), ("canonical", .str (CacheKey.canonicalPayload inp))]

private def parseCacheEntry? (j : Json) : Option CacheKey.CacheEntry :=
  (jStr? j "key").map fun key =>
    { key, sizeBytes := jNat j "size_bytes", lastAccessSec := jNat j "last_access_sec",
      pinned := jBool j "pinned" }

private def entryToJson (e : CacheKey.CacheEntry) : Json :=
  Json.mkObj [("key", .str e.key), ("size_bytes", .num e.sizeBytes),
    ("last_access_sec", .num e.lastAccessSec), ("pinned", .bool e.pinned)]

private def handleCacheEvictPlan (j : Json) : Json :=
  optOrErr (jNat? j "max_bytes") "cache_evict_plan: missing integer field 'max_bytes'" fun maxBytes =>
    let policy : CacheKey.EvictPolicy :=
      { maxBytes, maxAgeDays := jNat j "max_age_days", nowSec := jNat j "now_sec" }
    let plan := CacheKey.planEviction policy ((jArr j "entries").filterMap parseCacheEntry?)
    jOk [("evict", .arr (plan.evict.map entryToJson).toArray),
      ("keep", .arr (plan.keep.map entryToJson).toArray),
      ("evict_keys", jStrArr (plan.evict.map (·.key))), ("keep_keys", jStrArr (plan.keep.map (·.key))),
      ("freed_bytes", .num plan.freedBytes), ("remaining_bytes", .num plan.remainingBytes)]

private def handleDemangle (j : Json) : Json :=
  optOrErr (jStr? j "symbol" <|> jStr? j "text") "demangle: missing string field 'symbol' or 'text'" fun s =>
    let out := if jStr j "mode" "symbol" == "text" then CliFormat.demangleText s else CliFormat.demangle s
    jOk [("symbol", .str s), ("demangled", .str out)]

private def handleFormatSummary (j : Json) : Json :=
  let summary := CliFormat.summaryLine (jNat j "full_launches") (jNat j "total_launches")
    (jNat j "suspect_count") (jNat j "suspect_groups") (jBool j "suspect_shown")
  let sizeField := jOptField "size_text" (fun n => .str (CliFormat.sizeText n)) (jNat? j "size_bytes")
  let envField : List (String × Json) :=
    if jBool j "build_findings_v1" then
      [("findings_v1", CliFormat.buildFindingsV1
        { airleanVersion := jStr j "airlean_version" "1.2.1", cwd := jStr j "cwd" ".",
          exitCode := jNat j "exit_code", docs := jStr j "docs" "docs/findings.md",
          notes := jStrList j "notes", command := jStr? j "command", repo := jStr? j "repo" })]
    else []
  jOk ([("summary", .str summary)] ++ sizeField ++ envField)

private def handleSanitizeText (j : Json) : Json :=
  optOrErr (jStr? j "text") "sanitize_text: missing string field 'text'" fun text =>
    let sanitized := if jBool j "block" then CliFormat.sanitizeBlock text (jStr j "gutter" "  | ")
      else CliFormat.sanitizeInline text
    let mdField := if jBool j "markdown" then [("markdown", .str (CliFormat.mdEscape sanitized))] else []
    jOk ([("sanitized", .str sanitized)] ++ mdField)

private def opHandlers : List (String × (Json → Json)) := [
  ("init_detect", handleInitDetect), ("init_toml", handleInitToml), ("init_ci", handleInitCi),
  ("mutate_gen", handleMutateGen), ("mutate_classify", handleMutateClassify),
  ("cache_key", handleCacheKey), ("cache_evict_plan", handleCacheEvictPlan),
  ("demangle", handleDemangle), ("format_summary", handleFormatSummary), ("sanitize_text", handleSanitizeText)
]

/-- All supported JSON-RPC operations in `UtilCmd`. -/
def supportedOps : List String := "ping" :: opHandlers.map Prod.fst

/-- Pure JSON-RPC request dispatcher. -/
def handleRequestPure (j : Json) : Json :=
  match jGet j "op" with
  | .str "ping" => jOk [("pong", .bool true), ("module", .str "utilcmd"), ("ops", jStrArr supportedOps)]
  | .str op => (opHandlers.lookup op).elim (jErr s!"unknown op: {op}") (· j)
  | _ => jErr "missing string field 'op'"

/-- IO JSON-RPC request handler. -/
def handleRequest (j : Json) : IO Json := pure (handleRequestPure j)

/-- Persistent newline-delimited JSON-RPC loop (zero `partial def`). -/
def main : IO UInt32 := runJsonLoopIO handleRequest (onParseErr := notJsonErr)

end AIRLean.Cmd.UtilCmd
