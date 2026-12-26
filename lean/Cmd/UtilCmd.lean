import Lean.Data.Json
import AIRLean.JsonUtil
import AIRLean.Engine.InitGen
import AIRLean.Engine.MutateCore
import AIRLean.Engine.CacheKey
import AIRLean.Engine.CliFormat
import Cmd.JsonRpc

/-!
# Persistent Compiled Native JSON-RPC Dispatcher (`lean/Cmd/UtilCmd.lean`)

Dispatches pure-Lean utility operations for:
- `AIRLean.Engine.InitGen` (`init_detect`, `init_toml`, `init_ci`)
- `AIRLean.Engine.MutateCore` (`mutate_gen`, `mutate_classify`)
- `AIRLean.Engine.CacheKey` (`cache_key`, `cache_evict_plan`)
- `AIRLean.Engine.CliFormat` (`demangle`, `format_summary`, `sanitize_text`)
plus `ping` health-check over newline-delimited JSON-RPC.

All definitions are total (zero `sorry`, zero `partial def`).
-/

namespace AIRLean.Cmd.UtilCmd

open Lean
open AIRLean.JsonUtil
open AIRLean.Cmd.JsonRpc (notJsonErr okJson runJsonLoopIO)
open AIRLean.Engine

/-! ## JSON Parsing Helpers -/

private def jsonValToString : Json → String
  | .str s => s
  | .bool b => if b then "true" else "false"
  | .num n => toString n
  | .null => "null"
  | other => other.compress

/-- Parse a list of `(key, val)` string pairs from either a JSON object or an array of 2-element arrays. -/
private def parsePairs (j : Json) : List (String × String) :=
  match j with
  | .obj m => m.toList.map fun (k, v) => (k, jsonValToString v)
  | .arr arr =>
    arr.toList.filterMap fun
      | .arr pair => match pair.toList with | [k, v] => some (jsonValToString k, jsonValToString v) | _ => none
      | _ => none
  | _ => []

/-! ## Operation Handlers -/

private def projectInputOfJson (j : Json) : InitGen.ProjectInput :=
  { files := jStrList j "files"
  , dependencies := jStrList j "dependencies"
  , hasPytest := jBool j "has_pytest"
  }

private def projectInfoOfJson (j : Json) : InitGen.ProjectInfo :=
  match jStr? j "project_type" >>= InitGen.ProjectType.ofString? with
  | some ptype =>
    let base := InitGen.defaultInfoForType ptype
    { base with
      kind := jStr j "kind" base.kind
    , label := jStr j "label" base.label
    , suggestedCommand := jStr j "suggested_command" base.suggestedCommand
    , nextCommand := jStr j "next_command" base.nextCommand
    , metalFiles := match jGet? j "metal_files" with | some mf => asStrList mf | none => base.metalFiles
    }
  | none =>
    InitGen.detectProjectInfo (projectInputOfJson j)

private def handleInitDetect (j : Json) : Json :=
  let info := InitGen.detectProjectInfo (projectInputOfJson j)
  okJson
    [ ("project_type", .str info.projectType.toString)
    , ("kind", .str info.kind)
    , ("frameworks", jStrArr info.frameworks)
    , ("metal_files", jStrArr info.metalFiles)
    , ("suggested_command", .str info.suggestedCommand)
    , ("next_command", .str info.nextCommand)
    , ("label", .str info.label)
    ]

private def handleInitToml (j : Json) : Json :=
  let info := projectInfoOfJson j
  okJson
    [ ("project_type", .str info.projectType.toString)
    , ("label", .str info.label)
    , ("toml", .str (InitGen.renderAirleanToml info))
    ]

private def handleInitCi (j : Json) : Json :=
  let info := projectInfoOfJson j
  okJson
    [ ("project_type", .str info.projectType.toString)
    , ("suggested_command", .str info.suggestedCommand)
    , ("yaml", .str (InitGen.renderCiYaml info))
    ]

private def handleMutateGen (j : Json) : Json :=
  match jStr? j "source" with
  | none => jErr "mutate_gen: missing string field 'source'"
  | some src =>
    let mutants := MutateCore.generateMutants src (jStr? j "kernel") (jNat? j "max_mutants")
    let mutJson := mutants.map fun m =>
      Json.mkObj
        [ ("name", .str m.name)
        , ("kind", .str m.kind.toString)
        , ("line", .num m.line)
        , ("source", .str m.source)
        ]
    okJson [("count", .num mutants.length), ("mutants", .arr mutJson.toArray)]

private def handleMutateClassify (j : Json) : Json :=
  let inp : MutateCore.MutantEvalInput :=
    { status := MutateCore.EvalStatus.ofString (jStr j "status" "unknown")
    , hasBuildError := jBool j "has_build_error"
    , hasSyntaxError := jBool j "has_syntax_error"
    , hasCounterexample := jBool j "has_counterexample"
    , hasProofRefutation := jBool j "has_proof_refutation"
    , reason := jStr j "reason"
    }
  let cls := MutateCore.classifyMutant inp
  okJson
    [ ("classification", .str cls.toString)
    , ("killed", .bool cls.isKilled)
    , ("reason", .str inp.reason)
    ]

private def handleCacheKey (j : Json) : Json :=
  match jStr? j "kernel_name", jStr? j "air_sha256" with
  | some kernelName, some airSha256 =>
    let inp : CacheKey.CacheKeyInput :=
      { schemaVersion := jNat j "schema_version" 1
      , kernelName
      , airSha256
      , launchParams := parsePairs (jGet j "launch_params")
      , flags := parsePairs (jGet j "flags")
      }
    okJson
      [ ("cache_key", .str (CacheKey.cacheKey inp))
      , ("canonical", .str (CacheKey.canonicalPayload inp))
      ]
  | _, _ => jErr "cache_key: missing string fields 'kernel_name' and 'air_sha256'"

private def parseCacheEntry? (j : Json) : Option CacheKey.CacheEntry :=
  (jStr? j "key").map fun key =>
    { key
    , sizeBytes := jNat j "size_bytes"
    , lastAccessSec := jNat j "last_access_sec"
    , pinned := jBool j "pinned"
    }

private def entryToJson (e : CacheKey.CacheEntry) : Json :=
  Json.mkObj
    [ ("key", .str e.key)
    , ("size_bytes", .num e.sizeBytes)
    , ("last_access_sec", .num e.lastAccessSec)
    , ("pinned", .bool e.pinned)
    ]

private def handleCacheEvictPlan (j : Json) : Json :=
  match jNat? j "max_bytes" with
  | none => jErr "cache_evict_plan: missing integer field 'max_bytes'"
  | some maxBytes =>
    let policy : CacheKey.EvictPolicy :=
      { maxBytes
      , maxAgeDays := jNat j "max_age_days"
      , nowSec := jNat j "now_sec"
      }
    let entries := (jArr j "entries").filterMap parseCacheEntry?
    let plan := CacheKey.planEviction policy entries
    okJson
      [ ("evict", .arr (plan.evict.map entryToJson).toArray)
      , ("keep", .arr (plan.keep.map entryToJson).toArray)
      , ("evict_keys", jStrArr (plan.evict.map (·.key)))
      , ("keep_keys", jStrArr (plan.keep.map (·.key)))
      , ("freed_bytes", .num plan.freedBytes)
      , ("remaining_bytes", .num plan.remainingBytes)
      ]

private def handleDemangle (j : Json) : Json :=
  let mode := jStr j "mode" "symbol"
  match jStr? j "symbol" <|> jStr? j "text" with
  | none => jErr "demangle: missing string field 'symbol' or 'text'"
  | some s =>
    let out := if mode == "text" then CliFormat.demangleText s else CliFormat.demangle s
    okJson [("symbol", .str s), ("demangled", .str out)]

private def handleFormatSummary (j : Json) : Json :=
  let summary := CliFormat.summaryLine
    (jNat j "full_launches") (jNat j "total_launches")
    (jNat j "suspect_count") (jNat j "suspect_groups") (jBool j "suspect_shown")
  let sizeField := jOptField "size_text" (fun n => .str (CliFormat.sizeText n)) (jNat? j "size_bytes")
  let envelopeField : List (String × Json) :=
    if jBool j "build_findings_v1" then
      let doc := CliFormat.buildFindingsV1
        { airleanVersion := jStr j "airlean_version" "1.2.1"
        , cwd := jStr j "cwd" "."
        , exitCode := jNat j "exit_code"
        , docs := jStr j "docs" "docs/findings.md"
        , notes := jStrList j "notes"
        , command := jStr? j "command"
        , repo := jStr? j "repo"
        }
      [("findings_v1", doc)]
    else []
  okJson ([("summary", .str summary)] ++ sizeField ++ envelopeField)

private def handleSanitizeText (j : Json) : Json :=
  match jStr? j "text" with
  | none => jErr "sanitize_text: missing string field 'text'"
  | some text =>
    let sanitized :=
      if jBool j "block" then CliFormat.sanitizeBlock text (jStr j "gutter" "  | ")
      else CliFormat.sanitizeInline text
    let mdField : List (String × Json) :=
      if jBool j "markdown" then [("markdown", .str (CliFormat.mdEscape sanitized))] else []
    okJson ([("sanitized", .str sanitized)] ++ mdField)

/-- All supported JSON-RPC operations in `UtilCmd`. -/
def supportedOps : List String :=
  [ "ping"
  , "init_detect"
  , "init_toml"
  , "init_ci"
  , "mutate_gen"
  , "mutate_classify"
  , "cache_key"
  , "cache_evict_plan"
  , "demangle"
  , "format_summary"
  , "sanitize_text"
  ]

/-- Pure JSON-RPC request dispatcher. -/
def handleRequestPure (j : Json) : Json :=
  match jGet j "op" with
  | .str "ping" =>
    okJson [("pong", .bool true), ("module", .str "utilcmd"), ("ops", jStrArr supportedOps)]
  | .str "init_detect" => handleInitDetect j
  | .str "init_toml" => handleInitToml j
  | .str "init_ci" => handleInitCi j
  | .str "mutate_gen" => handleMutateGen j
  | .str "mutate_classify" => handleMutateClassify j
  | .str "cache_key" => handleCacheKey j
  | .str "cache_evict_plan" => handleCacheEvictPlan j
  | .str "demangle" => handleDemangle j
  | .str "format_summary" => handleFormatSummary j
  | .str "sanitize_text" => handleSanitizeText j
  | .str other => jErr s!"unknown op: {other}"
  | _ => jErr "missing string field 'op'"

/-- IO JSON-RPC request handler. -/
def handleRequest (j : Json) : IO Json :=
  pure (handleRequestPure j)

/-- Persistent newline-delimited JSON-RPC loop (zero `partial def`). -/
def main : IO UInt32 :=
  runJsonLoopIO handleRequest (onParseErr := notJsonErr)

end AIRLean.Cmd.UtilCmd
