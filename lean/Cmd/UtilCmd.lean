import Lean.Data.Json
import AIRLean.Verdict.JsonLax
import AIRLean.Verdict.Py
import AIRLean.Engine.InitGen
import AIRLean.Engine.MutateCore
import AIRLean.Engine.CacheKey
import AIRLean.Engine.CliFormat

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
open AIRLean.Verdict (get get? int?)
open AIRLean.Engine

/-! ## JSON Parsing Helpers -/

private def jErr (msg : String) : Json :=
  Json.mkObj [("ok", .bool false), ("error", .str msg)]

private def jStrList (xs : List String) : Json :=
  .arr (xs.map Json.str).toArray

private def parseStrList (j : Json) : List String :=
  match j with
  | .arr arr =>
    arr.toList.filterMap fun item =>
      match item with
      | .str s => some s
      | _ => none
  | _ => []

private def parseBoolD (j : Json) (d : Bool) : Bool :=
  match j with
  | .bool b => b
  | _ => d

private def parseNat? (j : Json) : Option Nat :=
  match int? j with
  | some i => if i ≥ 0 then some i.toNat else none
  | none => none

private def parseNatD (j : Json) (d : Nat) : Nat :=
  (parseNat? j).getD d

private def parseStr? (j : Json) : Option String :=
  match j with
  | .str s => some s
  | _ => none

private def parseStrD (j : Json) (d : String) : String :=
  (parseStr? j).getD d

private def jsonValToString : Json → String
  | .str s => s
  | .bool b => if b then "true" else "false"
  | .num n => toString n
  | .null => "null"
  | other => other.compress

/-- Parse a list of `(key, val)` string pairs from either a JSON object or an array of 2-element arrays. -/
private def parsePairs (j : Json) : List (String × String) :=
  match j with
  | .obj m =>
    m.toList.map fun (k, v) => (k, jsonValToString v)
  | .arr arr =>
    arr.toList.filterMap fun item =>
      match item with
      | .arr pair =>
        match pair.toList with
        | [k, v] => some (jsonValToString k, jsonValToString v)
        | _ => none
      | _ => none
  | _ => []

/-! ## Operation Handlers -/

private def projectInputOfJson (j : Json) : InitGen.ProjectInput :=
  { files := parseStrList (get j "files")
  , dependencies := parseStrList (get j "dependencies")
  , hasPytest := parseBoolD (get j "has_pytest") false
  }

private def projectInfoOfJson (j : Json) : InitGen.ProjectInfo :=
  match parseStr? (get j "project_type") >>= InitGen.ProjectType.ofString? with
  | some ptype =>
    let base := InitGen.defaultInfoForType ptype
    let kind := parseStrD (get j "kind") base.kind
    let label := parseStrD (get j "label") base.label
    let suggestedCommand := parseStrD (get j "suggested_command") base.suggestedCommand
    let nextCommand := parseStrD (get j "next_command") base.nextCommand
    let metalFiles :=
      match get? j "metal_files" with
      | some mf => parseStrList mf
      | none => base.metalFiles
    { base with kind, label, suggestedCommand, nextCommand, metalFiles }
  | none =>
    InitGen.detectProjectInfo (projectInputOfJson j)

private def handleInitDetect (j : Json) : Json :=
  let info := InitGen.detectProjectInfo (projectInputOfJson j)
  Json.mkObj
    [ ("ok", .bool true)
    , ("project_type", .str info.projectType.toString)
    , ("kind", .str info.kind)
    , ("frameworks", jStrList info.frameworks)
    , ("metal_files", jStrList info.metalFiles)
    , ("suggested_command", .str info.suggestedCommand)
    , ("next_command", .str info.nextCommand)
    , ("label", .str info.label)
    ]

private def handleInitToml (j : Json) : Json :=
  let info := projectInfoOfJson j
  let toml := InitGen.renderAirleanToml info
  Json.mkObj
    [ ("ok", .bool true)
    , ("project_type", .str info.projectType.toString)
    , ("label", .str info.label)
    , ("toml", .str toml)
    ]

private def handleInitCi (j : Json) : Json :=
  let info := projectInfoOfJson j
  let yaml := InitGen.renderCiYaml info
  Json.mkObj
    [ ("ok", .bool true)
    , ("project_type", .str info.projectType.toString)
    , ("suggested_command", .str info.suggestedCommand)
    , ("yaml", .str yaml)
    ]

private def handleMutateGen (j : Json) : Json :=
  match parseStr? (get j "source") with
  | none => jErr "mutate_gen: missing string field 'source'"
  | some src =>
    let kernel := parseStr? (get j "kernel")
    let maxMutants := parseNat? (get j "max_mutants")
    let mutants := MutateCore.generateMutants src kernel maxMutants
    let mutJson := mutants.map fun m =>
      Json.mkObj
        [ ("name", .str m.name)
        , ("kind", .str m.kind.toString)
        , ("line", .num m.line)
        , ("source", .str m.source)
        ]
    Json.mkObj
      [ ("ok", .bool true)
      , ("count", .num mutants.length)
      , ("mutants", .arr mutJson.toArray)
      ]

private def handleMutateClassify (j : Json) : Json :=
  let statusStr := parseStrD (get j "status") "unknown"
  let inp : MutateCore.MutantEvalInput :=
    { status := MutateCore.EvalStatus.ofString statusStr
    , hasBuildError := parseBoolD (get j "has_build_error") false
    , hasSyntaxError := parseBoolD (get j "has_syntax_error") false
    , hasCounterexample := parseBoolD (get j "has_counterexample") false
    , hasProofRefutation := parseBoolD (get j "has_proof_refutation") false
    , reason := parseStrD (get j "reason") ""
    }
  let cls := MutateCore.classifyMutant inp
  Json.mkObj
    [ ("ok", .bool true)
    , ("classification", .str cls.toString)
    , ("killed", .bool cls.isKilled)
    , ("reason", .str inp.reason)
    ]

private def handleCacheKey (j : Json) : Json :=
  match parseStr? (get j "kernel_name"), parseStr? (get j "air_sha256") with
  | some kernelName, some airSha256 =>
    let inp : CacheKey.CacheKeyInput :=
      { schemaVersion := parseNatD (get j "schema_version") 1
      , kernelName
      , airSha256
      , launchParams := parsePairs (get j "launch_params")
      , flags := parsePairs (get j "flags")
      }
    Json.mkObj
      [ ("ok", .bool true)
      , ("cache_key", .str (CacheKey.cacheKey inp))
      , ("canonical", .str (CacheKey.canonicalPayload inp))
      ]
  | _, _ => jErr "cache_key: missing string fields 'kernel_name' and 'air_sha256'"

private def parseCacheEntry? (j : Json) : Option CacheKey.CacheEntry :=
  match parseStr? (get j "key") with
  | none => none
  | some key =>
    some
      { key
      , sizeBytes := parseNatD (get j "size_bytes") 0
      , lastAccessSec := parseNatD (get j "last_access_sec") 0
      , pinned := parseBoolD (get j "pinned") false
      }

private def entryToJson (e : CacheKey.CacheEntry) : Json :=
  Json.mkObj
    [ ("key", .str e.key)
    , ("size_bytes", .num e.sizeBytes)
    , ("last_access_sec", .num e.lastAccessSec)
    , ("pinned", .bool e.pinned)
    ]

private def handleCacheEvictPlan (j : Json) : Json :=
  match parseNat? (get j "max_bytes") with
  | none => jErr "cache_evict_plan: missing integer field 'max_bytes'"
  | some maxBytes =>
    let policy : CacheKey.EvictPolicy :=
      { maxBytes
      , maxAgeDays := parseNatD (get j "max_age_days") 0
      , nowSec := parseNatD (get j "now_sec") 0
      }
    let entries : List CacheKey.CacheEntry :=
      match get j "entries" with
      | .arr arr => arr.toList.filterMap parseCacheEntry?
      | _ => []
    let plan := CacheKey.planEviction policy entries
    Json.mkObj
      [ ("ok", .bool true)
      , ("evict", .arr (plan.evict.map entryToJson).toArray)
      , ("keep", .arr (plan.keep.map entryToJson).toArray)
      , ("evict_keys", jStrList (plan.evict.map (·.key)))
      , ("keep_keys", jStrList (plan.keep.map (·.key)))
      , ("freed_bytes", .num plan.freedBytes)
      , ("remaining_bytes", .num plan.remainingBytes)
      ]

private def handleDemangle (j : Json) : Json :=
  let mode := parseStrD (get j "mode") "symbol"
  match parseStr? (get j "symbol") <|> parseStr? (get j "text") with
  | none => jErr "demangle: missing string field 'symbol' or 'text'"
  | some s =>
    let out := if mode == "text" then CliFormat.demangleText s else CliFormat.demangle s
    Json.mkObj
      [ ("ok", .bool true)
      , ("symbol", .str s)
      , ("demangled", .str out)
      ]

private def handleFormatSummary (j : Json) : Json :=
  let full := parseNatD (get j "full_launches") 0
  let total := parseNatD (get j "total_launches") 0
  let suspectCount := parseNatD (get j "suspect_count") 0
  let suspectGroups := parseNatD (get j "suspect_groups") 0
  let suspectShown := parseBoolD (get j "suspect_shown") false
  let summary := CliFormat.summaryLine full total suspectCount suspectGroups suspectShown
  let sizeField : List (String × Json) :=
    match parseNat? (get j "size_bytes") with
    | some n => [("size_text", .str (CliFormat.sizeText n))]
    | none => []
  let envelopeField : List (String × Json) :=
    if parseBoolD (get j "build_findings_v1") false then
      let doc := CliFormat.buildFindingsV1
        { airleanVersion := parseStrD (get j "airlean_version") "1.2.1"
        , cwd := parseStrD (get j "cwd") "."
        , exitCode := parseNatD (get j "exit_code") 0
        , docs := parseStrD (get j "docs") "docs/findings.md"
        , notes := parseStrList (get j "notes")
        , command := parseStr? (get j "command")
        , repo := parseStr? (get j "repo")
        }
      [("findings_v1", doc)]
    else []
  Json.mkObj ([("ok", .bool true), ("summary", .str summary)] ++ sizeField ++ envelopeField)

private def handleSanitizeText (j : Json) : Json :=
  match parseStr? (get j "text") with
  | none => jErr "sanitize_text: missing string field 'text'"
  | some text =>
    let isBlock := parseBoolD (get j "block") false
    let gutter := parseStrD (get j "gutter") "  | "
    let sanitized :=
      if isBlock then CliFormat.sanitizeBlock text gutter
      else CliFormat.sanitizeInline text
    let mdField : List (String × Json) :=
      if parseBoolD (get j "markdown") false then
        [("markdown", .str (CliFormat.mdEscape sanitized))]
      else []
    Json.mkObj ([("ok", .bool true), ("sanitized", .str sanitized)] ++ mdField)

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
  match get j "op" with
  | .str "ping" =>
    Json.mkObj
      [ ("ok", .bool true)
      , ("pong", .bool true)
      , ("module", .str "utilcmd")
      , ("ops", jStrList supportedOps)
      ]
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
        | .error e => pure (jErr s!"not JSON: {e}")
      out.putStrLn res.compress
      out.flush
  return 0

end AIRLean.Cmd.UtilCmd
