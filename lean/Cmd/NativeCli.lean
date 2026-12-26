import Lean.Data.Json
import AIRLean.Verdict.JsonLax
import AIRLean.Verdict.ReportLint
import AIRLean.Verdict.DiffCheck
import AIRLean.Engine.ConfigParse
import AIRLean.Engine.FindingsCore
import AIRLean.Native.CliArgs
import AIRLean.Native.MetalHost
import AIRLean.Native.MetalToolchain
import AIRLean.Native.Pipeline
import AIRLean.Native.RecReader
import Cmd.WaveCheck
import Cmd.NativeChecks

/-!
# Pure Lean 4 Native CLI Dispatcher (`AIRLean.Cmd.NativeCli`)

Standalone Python-free native CLI core exposing kernel-checked Lean 4 checkers:
* `report-lint <findings.json> <report.md>` — lint a Markdown report against `findings-v1`
  ground truth and `AIRLean.Verdict.Assumptions.validIds` (JSON stdout, exit 0/1).
* `verify-receipt <receipt.json>` — verify structural, badge, taint, exit-code, digest,
  and assumption integrity of an `airlean-verify-opt` receipt (JSON stdout, exit 0/1).
* `diff <old.json> <new.json> [--fail-on-coverage-drop] [--fail-on <tiers>] [--include-suppressed]`
  — diff two `findings-v1` documents and compute canonical CI exit code (JSON stdout, exit 0/1/3).
* `metal-info [--host-bin <path>]` — query the standalone ObjC Metal host binary
  (`out/bin/airlean-metal-host`) via `IO.Process` for native GPU device properties with zero Python.

**TCB invariant**: 100% pure Lean 4 + standard `IO`/`IO.Process` (zero `sorry`, zero `partial def`,
zero `unsafe`, zero `@[extern]`, zero `@[export]`, zero `@[init]`). All Metal/OS FFI lives
strictly outside Lean's TCB in the separate `airlean-metal-host` binary (`lean/ffi/metal_host.m`).
-/

namespace AIRLean.Cmd.NativeCli
open Lean
open AIRLean.Verdict.ReportLint
open AIRLean.Verdict.DiffCheck

private def usageText : String :=
  String.intercalate "\n" [
    "usage: nativecli <subcommand> [args...]",
    "  report-lint <findings.json> <report.md>",
    "  verify-receipt <receipt.json>",
    "  diff <old.json> <new.json> [--fail-on-coverage-drop] [--fail-on <t1,t2>] [--include-suppressed]",
    "  metal-info [--host-bin <path>]",
    "  metallib-audit <file.metallib>",
    "  wavecheck <op> [json-file]"
  ]

private def readJsonFile (path : String) : IO (Except String Json) := do
  try
    let text ← IO.FS.readFile path
    pure (AIRLean.Verdict.JsonLax.parse text)
  catch e =>
    pure (.error s!"cannot read '{path}': {e}")

private def readTextFile (path : String) : IO (Except String String) := do
  try
    let text ← IO.FS.readFile path
    pure (.ok text)
  catch e =>
    pure (.error s!"cannot read '{path}': {e}")

private def emitJson (j : Json) : IO Unit :=
  IO.println j.compress

private def runReportLint (findingsPath reportPath : String) : IO UInt32 := do
  match ← readJsonFile findingsPath with
  | .error e =>
    emitJson (Json.mkObj [("ok", .bool false), ("error", .str e)])
    pure 2
  | .ok doc =>
    match ← readTextFile reportPath with
    | .error e =>
      emitJson (Json.mkObj [("ok", .bool false), ("error", .str e)])
      pure 2
    | .ok reportText =>
      match extractGroundTruth doc with
      | .error e =>
        emitJson (Json.mkObj [("ok", .bool false), ("error", .str e)])
        pure 2
      | .ok gt =>
        let errs := checkReportGT reportText gt
        let ok := errs.isEmpty
        emitJson (Json.mkObj [
          ("ok", .bool ok),
          ("error_count", .num errs.length),
          ("errors", .arr (errs.map LintError.toJson).toArray),
          ("ground_truth", gt.toJson)
        ])
        pure (if ok then 0 else 1)

private def runVerifyReceipt (receiptPath : String) : IO UInt32 := do
  match ← readJsonFile receiptPath with
  | .error e =>
    emitJson (Json.mkObj [("ok", .bool false), ("error", .str e)])
    pure 2
  | .ok doc =>
    match verifyOptReceipt doc with
    | .ok rc =>
      emitJson (Json.mkObj [
        ("ok", .bool true),
        ("receipt", rc.toJson)
      ])
      pure 0
    | .error e =>
      emitJson (Json.mkObj [
        ("ok", .bool false),
        ("error", .str e)
      ])
      pure 1

private structure DiffFlags where
  failOnTiers : List Tier := defaultFailOnTiers
  failOnCoverageDrop : Bool := false
  includeSuppressed : Bool := false

private def parseTierList (raw : String) : List Tier :=
  (raw.splitOn ",").filterMap fun part =>
    let t := part.trimAscii.toString
    if t.isEmpty then none else some (Tier.ofString t)

private def parseDiffFlags (flags : DiffFlags) : List String → Except String DiffFlags
  | [] => .ok flags
  | "--fail-on-coverage-drop" :: rest =>
    parseDiffFlags { flags with failOnCoverageDrop := true } rest
  | "--include-suppressed" :: rest =>
    parseDiffFlags { flags with includeSuppressed := true } rest
  | "--fail-on" :: val :: rest =>
    let tiers := parseTierList val
    if tiers.isEmpty then
      .error "diff: --fail-on requires at least one tier (e.g. confirmed,definite)"
    else
      parseDiffFlags { flags with failOnTiers := tiers } rest
  | "--fail-on" :: [] =>
    .error "diff: --fail-on requires a value"
  | arg :: _ =>
    .error s!"diff: unknown option '{arg}'"

private def runDiff (oldPath newPath : String) (flagArgs : List String) : IO UInt32 := do
  match parseDiffFlags {} flagArgs with
  | .error e =>
    emitJson (Json.mkObj [("ok", .bool false), ("error", .str e)])
    pure 2
  | .ok flags =>
    match ← readJsonFile oldPath with
    | .error e =>
      emitJson (Json.mkObj [("ok", .bool false), ("error", .str e)])
      pure 2
    | .ok oldJson =>
      match ← readJsonFile newPath with
      | .error e =>
        emitJson (Json.mkObj [("ok", .bool false), ("error", .str e)])
        pure 2
      | .ok newJson =>
        match FindingsDoc.ofJson oldJson, FindingsDoc.ofJson newJson with
        | .error e, _ =>
          emitJson (Json.mkObj [("ok", .bool false), ("error", .str s!"{oldPath}: {e}")])
          pure 2
        | _, .error e =>
          emitJson (Json.mkObj [("ok", .bool false), ("error", .str s!"{newPath}: {e}")])
          pure 2
        | .ok oldDoc, .ok newDoc =>
          let result := diffDocs oldDoc newDoc flags.includeSuppressed
          let exitNat := decideDiffExit flags.failOnTiers flags.failOnCoverageDrop result
          emitJson (result.toJson exitNat)
          pure exitNat.toUInt32

private def findExistingPath : List System.FilePath → IO (Option System.FilePath)
  | [] => pure none
  | p :: ps => do
    if ← p.pathExists then pure (some p)
    else findExistingPath ps

private def locateMetalHost (explicit? : Option String) : IO (Option System.FilePath) := do
  match explicit? with
  | some p =>
    let fp : System.FilePath := p
    if ← fp.pathExists then pure (some fp) else pure none
  | none =>
    let envPath? ← IO.getEnv "AIRLEAN_METAL_HOST"
    let envCandidates : List System.FilePath := match envPath? with
      | some p => if p.isEmpty then [] else [p]
      | none => []
    let appCandidates : List System.FilePath ← try
        match (← IO.appPath).parent with
        | some dir => pure [dir / "airlean-metal-host"]
        | none => pure []
      catch _ => pure []
    let defaultCandidates : List System.FilePath := [
      System.FilePath.mk "out/bin/airlean-metal-host",
      System.FilePath.mk "../out/bin/airlean-metal-host"
    ]
    findExistingPath (envCandidates ++ appCandidates ++ defaultCandidates)

private def runMetalInfo (explicitBin? : Option String) : IO UInt32 := do
  match ← locateMetalHost explicitBin? with
  | none =>
    emitJson (Json.mkObj [
      ("ok", .bool false),
      ("available", .bool false),
      ("error", .str "airlean-metal-host binary not found; compile lean/ffi/metal_host.m into out/bin/airlean-metal-host")
    ])
    pure 1
  | some hostBin =>
    try
      let out ← IO.Process.output {
        cmd := hostBin.toString
        args := #["--info"]
      }
      let trimmed := out.stdout.trimAscii.toString
      if out.exitCode == 0 && !trimmed.isEmpty then
        IO.println trimmed
        pure 0
      else if !trimmed.isEmpty then
        IO.println trimmed
        pure 1
      else
        let errMsg :=
          if out.stderr.trimAscii.toString.isEmpty then
            s!"airlean-metal-host exited with status {out.exitCode}"
          else
            out.stderr.trimAscii.toString
        emitJson (Json.mkObj [
          ("ok", .bool false),
          ("available", .bool false),
          ("error", .str errMsg)
        ])
        pure 1
    catch e =>
      emitJson (Json.mkObj [
        ("ok", .bool false),
        ("available", .bool false),
        ("error", .str s!"failed to execute airlean-metal-host: {e}")
      ])
      pure 1

private def runMetallibAudit (path : String) : IO UInt32 := do
  let res ← AIRLean.Cmd.WaveCheck.auditMetallibPath path
  emitJson res
  match res.getObjVal? "ok" with
  | .ok (.bool true) => pure 0
  | _ => pure 1

private def attachOp (op : String) (j : Json) : Json :=
  match j with
  | .obj kv => .obj (kv.insert "op" (.str op))
  | _ => Json.mkObj [("op", .str op)]

private def runWavecheckOneShot (op : String) (jsonPath? : Option String) : IO UInt32 := do
  let req? : Except String Json ← match jsonPath? with
    | none => pure (.ok (Json.mkObj [("op", .str op)]))
    | some p => do
      match ← readJsonFile p with
      | .error e => pure (.error e)
      | .ok j => pure (.ok (attachOp op j))
  match req? with
  | .error e =>
    emitJson (Json.mkObj [("ok", .bool false), ("error", .str e)])
    pure 2
  | .ok req =>
    let res ← AIRLean.Cmd.WaveCheck.answerIO req
    emitJson res
    match res.getObjVal? "error" with
    | .ok _ => pure 1
    | .error _ => pure 0

/-- Main entrypoint for the pure Lean 4 native CLI dispatcher. -/
def main (args : List String) : IO UInt32 := do
  match args with
  | ["--help"] | ["-h"] | ["help"] =>
    IO.println usageText
    pure 0
  | ["report-lint", findingsPath, reportPath] =>
    runReportLint findingsPath reportPath
  | "report-lint" :: _ =>
    IO.eprintln "usage: nativecli report-lint <findings.json> <report.md>"
    pure 2
  | ["verify-receipt", receiptPath] =>
    runVerifyReceipt receiptPath
  | "verify-receipt" :: _ =>
    IO.eprintln "usage: nativecli verify-receipt <receipt.json>"
    pure 2
  | "diff" :: oldPath :: newPath :: flagArgs =>
    runDiff oldPath newPath flagArgs
  | "diff" :: _ =>
    IO.eprintln "usage: nativecli diff <old.json> <new.json> [--fail-on-coverage-drop] [--fail-on <t1,t2>] [--include-suppressed]"
    pure 2
  | ["metal-info"] =>
    runMetalInfo none
  | ["metal-info", "--host-bin", hostBin] =>
    runMetalInfo (some hostBin)
  | "metal-info" :: _ =>
    IO.eprintln "usage: nativecli metal-info [--host-bin <path>]"
    pure 2
  | ["metallib-audit", path] =>
    runMetallibAudit path
  | "metallib-audit" :: _ =>
    IO.eprintln "usage: nativecli metallib-audit <file.metallib>"
    pure 2
  | ["wavecheck", op] =>
    runWavecheckOneShot op none
  | ["wavecheck", op, jsonPath] =>
    runWavecheckOneShot op (some jsonPath)
  | "wavecheck" :: _ =>
    IO.eprintln "usage: nativecli wavecheck <op> [json-file]"
    pure 2
  | _ =>
    IO.eprintln usageText
    pure 2

/-! ## Full Native `airlean` Top-Level CLI (`airlean-bin cli <args...>`) -/

private def parseGridArg (raw : Option String) (fallback : List Nat) : List Nat :=
  match raw with
  | none => fallback
  | some s =>
    let parts := (s.replace "x" ",").replace "X" "," |>.splitOn ","
    let nums := parts.filterMap fun p => p.trimAscii.toString.toNat?
    if nums.isEmpty then fallback else nums

private def parseFailOnArg (raw : Option String) : List AIRLean.Engine.ShardMerge.Tier :=
  match raw with
  | none => [.confirmed, .definite]
  | some s =>
    let ts := (s.splitOn ",").filterMap fun p =>
      let t := p.trimAscii.toString
      if t.isEmpty then none else some (AIRLean.Native.Pipeline.normalizeTier t)
    if ts.isEmpty then [.confirmed, .definite] else ts

private def parsedFlagsToJson (c : AIRLean.Native.CliArgs.ParsedCmd) : Json :=
  let normKey (k : String) : String :=
    (AIRLean.Native.CliArgs.normalizeFlagKey k).replace "-" "_"
  let singles := c.flags.map fun (k, v) =>
    let nk := normKey k
    if v == "true" then (nk, .bool true)
    else if v == "false" then (nk, .bool false)
    else match v.toNat? with
      | some n => (nk, .num n)
      | none => (nk, .str v)
  let multis := c.multiFlags.map fun (k, vs) =>
    (normKey k, .arr (vs.map Json.str).toArray)
  Json.mkObj (singles ++ multis ++ [("positionals", .arr (c.positionals.map Json.str).toArray)])

private def jsonStdoutMode (cmd : AIRLean.Native.CliArgs.ParsedCmd) : Bool :=
  match cmd.getFlag? "json" with
  | some v => v.isEmpty || v == "-" || v == "true"
  | none => false

private def jsonFilePath? (cmd : AIRLean.Native.CliArgs.ParsedCmd) : Option String :=
  match cmd.getFlag? "json" with
  | some v => if v.isEmpty || v == "-" || v == "true" then none else some v
  | none => none

private def splitFormatSpec (spec : String) : String × Option String :=
  match spec.splitOn ":" with
  | [] => ("text", none)
  | [fmt] => (fmt.trimAscii.toString, none)
  | fmt :: rest =>
    let filePath := (String.intercalate ":" rest).trimAscii.toString
    (fmt.trimAscii.toString, if filePath.isEmpty || filePath == "-" then none else some filePath)

private def tomlValStr? : AIRLean.Engine.ConfigParse.TomlVal → Option String
  | .str s => some s
  | _ => none

private def tomlValBool? : AIRLean.Engine.ConfigParse.TomlVal → Option Bool
  | .bool b => some b
  | _ => none

private def buildSuppressionRule (entries : List AIRLean.Engine.ConfigParse.TomlEntry) :
    AIRLean.Engine.FindingsCore.SuppressionRule :=
  entries.foldl (fun (acc : AIRLean.Engine.FindingsCore.SuppressionRule) e =>
    match e.key with
    | "reason" => { acc with reason := (tomlValStr? e.value).getD acc.reason }
    | "fingerprint" => { acc with fingerprint := tomlValStr? e.value }
    | "kind" => { acc with kind := tomlValStr? e.value }
    | "kernel" => { acc with kernel := tomlValStr? e.value }
    | "rule" => { acc with rule := tomlValStr? e.value }
    | "expired" => { acc with expired := (tomlValBool? e.value).getD acc.expired }
    | _ => acc) { reason := "" }

private def loadSuppressionsIO (path? : Option String) :
    IO (Except String (List AIRLean.Engine.FindingsCore.SuppressionRule)) := do
  match path? with
  | none => pure (.ok [])
  | some path =>
    match ← readTextFile path with
    | .error e => pure (.error e)
    | .ok text =>
      match AIRLean.Engine.ConfigParse.parseToml text with
      | .error e => pure (.error s!"cannot parse suppression file '{path}': {e}")
      | .ok doc =>
        let supEntries := doc.entries.filter (fun e => e.sec == "suppress")
        let keys : List (Bool × Nat) :=
          supEntries.foldl (fun acc e =>
            let k := (e.isArrayTable, e.tableIdx)
            if acc.contains k then acc else acc ++ [k]) []
        let rules := keys.map fun (isArr, idx) =>
          buildSuppressionRule (supEntries.filter fun e => e.isArrayTable == isArr && e.tableIdx == idx)
        pure (.ok rules)

private def writeOptionalFile (path? : Option String) (content : String) : IO Unit := do
  match path? with
  | some p =>
    if !p.isEmpty && p != "-" && p != "true" then
      IO.FS.writeFile p content
  | none => pure ()

private def printWithNewline (s : String) : IO Unit :=
  if s.isEmpty then pure ()
  else if s.endsWith "\n" then IO.print s
  else IO.println s

private def emitPipelineOutputs (cmd : AIRLean.Native.CliArgs.ParsedCmd)
    (res : AIRLean.Native.Pipeline.PipelineResult) : IO Unit := do
  let jsonText := res.toJson.compress
  writeOptionalFile (jsonFilePath? cmd) (jsonText ++ "\n")
  match cmd.getFlag? "report" with
  | some p =>
    if !p.isEmpty && p != "-" && p != "true" then
      let md := AIRLean.Native.Pipeline.formatPipelineResult "markdown" res
      IO.FS.writeFile p md
  | none => pure ()
  let formatSpecs := (cmd.getMultiFlag "format").map splitFormatSpec
  let mut stdoutFmts : List String := []
  for (fmtName, filePath?) in formatSpecs do
    let content := AIRLean.Native.Pipeline.formatPipelineResult fmtName res
    match filePath? with
    | some p => IO.FS.writeFile p content
    | none => stdoutFmts := stdoutFmts ++ [fmtName]
  if jsonStdoutMode cmd then
    IO.println jsonText
  else if !stdoutFmts.isEmpty then
    for fmtName in stdoutFmts do
      printWithNewline (AIRLean.Native.Pipeline.formatPipelineResult fmtName res)
  else
    printWithNewline (AIRLean.Native.Pipeline.formatPipelineResult "text" res)

private def emitCheckResult (asJson : Bool) (jsonPath? : Option String)
    (code : UInt32) (j : Json) : IO UInt32 := do
  writeOptionalFile jsonPath? (j.compress ++ "\n")
  if asJson then
    emitJson j
  else
    match j.getObjValAs? String "text" with
    | .ok txt => IO.println txt
    | .error _ =>
      match j.getObjValAs? String "rendered" with
      | .ok txt => IO.println txt
      | .error _ =>
        match j.getObjValAs? String "markdown" with
        | .ok txt => IO.println txt
        | .error _ => emitJson j
  pure code

/-- Full native top-level CLI entrypoint (`airlean-bin cli <args...>`). -/
def mainCli (args : List String) : IO UInt32 := do
  match AIRLean.Native.CliArgs.parseCliArgs args with
  | .error e =>
    IO.eprintln s!"airlean: {e}"
    pure 2
  | .ok cmd =>
    if cmd.showVersion then
      IO.println "airlean 1.2.1"
      pure 0
    else if cmd.showHelp then
      IO.println (AIRLean.Native.CliArgs.renderHelp cmd.cmdPath)
      pure 0
    else
      let wantJsonStdout := jsonStdoutMode cmd
      let jsonOutPath? := jsonFilePath? cmd
      let firstStdoutFmt : String :=
        match ((cmd.getMultiFlag "format").map splitFormatSpec).find? (fun p => p.2.isNone) with
        | some (f, _) => f
        | none => "text"
      let fmt := if wantJsonStdout then "json" else firstStdoutFmt
      match cmd.cmdPath with
      | ["demo"] =>
        let (code, text) ← AIRLean.Cmd.NativeChecks.runDemoIO
        IO.println text
        pure code
      | ["analyze"] | ["analyse"] =>
        match cmd.positionals.head? with
        | none =>
          IO.eprintln "airlean analyze: missing recording path"
          pure 2
        | some recPath =>
          match ← loadSuppressionsIO (cmd.getFlag? "suppress") with
          | .error e =>
            IO.eprintln s!"airlean analyze: {e}"
            pure 2
          | .ok suppressions =>
            let opts : AIRLean.Native.Pipeline.PipelineOpts := {
              gpu := !cmd.hasFlag "no-gpu"
              sem := !cmd.hasFlag "no-sem"
              symbolic := cmd.hasFlag "symbolic"
              noHazard := cmd.hasFlag "no-hazard"
              failOn := parseFailOnArg (cmd.getFlag? "fail-on")
              format := fmt
              kernelFilter := cmd.getMultiFlag "kernel"
              skipKernel := cmd.getMultiFlag "skip-kernel"
              maxPerKernel := cmd.getFlagNat? "max-per-kernel"
              maxTgs := if cmd.hasFlag "quick" then 4 else 16
              strictComplete := cmd.hasFlag "strict-complete"
              suppressions := suppressions
            }
            match ← AIRLean.Native.Pipeline.analyzeRecordingIO recPath opts with
            | .error e =>
              IO.eprintln s!"airlean: tool failure: {e}"
              pure 4
            | .ok res =>
              emitPipelineOutputs cmd res
              pure res.exitCode.toUInt32
      | ["record"] =>
        let (outPath, restPos) :=
          match cmd.getFlag? "out" with
          | some p => (p, cmd.positionals)
          | none =>
            match cmd.positionals with
            | p :: rest => (p, rest)
            | [] => ("out/recordings/cli.jsonl", [])
        let targetCmd :=
          match cmd.getFlag? "code" with
          | some code => ["python3", "-c", code]
          | none =>
            if !cmd.passthrough.isEmpty then cmd.passthrough
            else restPos
        if targetCmd.isEmpty then
          IO.eprintln "airlean record: missing command (pass -- <cmd> or -c <code>)"
          pure 2
        else
          match ← AIRLean.Native.MetalHost.runRecord outPath none targetCmd with
          | .ok j =>
            match j.getObjValAs? Bool "ok" with
            | .ok true => emitJson j; pure 0
            | _ =>
              let errMsg := (j.getObjValAs? String "error").toOption.getD "recording failed"
              IO.eprintln s!"airlean record: {errMsg}"; pure 4
          | .error e => IO.eprintln s!"airlean record: {e}"; pure 4
      | ["check"] =>
        let outPath := (cmd.getFlag? "out").getD "out/recordings/check.jsonl"
        let targetCmd :=
          match cmd.getFlag? "code" with
          | some code => ["python3", "-c", code]
          | none =>
            if !cmd.passthrough.isEmpty then cmd.passthrough
            else cmd.positionals
        if targetCmd.isEmpty then
          IO.eprintln "airlean check: missing command (pass -- <cmd> or -c <code>)"
          pure 2
        else
          match ← loadSuppressionsIO (cmd.getFlag? "suppress") with
          | .error e =>
            IO.eprintln s!"airlean check: {e}"
            pure 2
          | .ok suppressions =>
            match ← AIRLean.Native.MetalHost.runRecord outPath none targetCmd with
            | .error e => IO.eprintln s!"airlean check: {e}"; pure 4
            | .ok j =>
              match j.getObjValAs? Bool "ok" with
              | .ok true =>
                let opts : AIRLean.Native.Pipeline.PipelineOpts := {
                  gpu := !cmd.hasFlag "no-gpu"
                  sem := !cmd.hasFlag "no-sem"
                  symbolic := cmd.hasFlag "symbolic"
                  noHazard := cmd.hasFlag "no-hazard"
                  failOn := parseFailOnArg (cmd.getFlag? "fail-on")
                  format := fmt
                  kernelFilter := cmd.getMultiFlag "kernel"
                  skipKernel := cmd.getMultiFlag "skip-kernel"
                  maxPerKernel := cmd.getFlagNat? "max-per-kernel"
                  maxTgs := if cmd.hasFlag "quick" then 4 else 16
                  strictComplete := cmd.hasFlag "strict-complete"
                  suppressions := suppressions
                }
                match ← AIRLean.Native.Pipeline.analyzeRecordingIO outPath opts with
                | .error e => IO.eprintln s!"airlean: tool failure: {e}"; pure 4
                | .ok res =>
                  emitPipelineOutputs cmd res
                  pure res.exitCode.toUInt32
              | _ =>
                let errMsg := (j.getObjValAs? String "error").toOption.getD "recording failed"
                IO.eprintln s!"airlean check: {errMsg}"; pure 4
      | ["kernel"] =>
        match cmd.positionals.head? with
        | none => IO.eprintln "airlean kernel: missing .metal or .metallib path"; pure 2
        | some path =>
          let grid := parseGridArg (cmd.getFlag? "grid") [64, 1, 1]
          let tg := parseGridArg (cmd.getFlag? "threadgroup") [64, 1, 1]
          let (code, j) ← AIRLean.Cmd.NativeChecks.runKernelIO path (cmd.getFlag? "kernel") grid tg (parsedFlagsToJson cmd)
          emitCheckResult wantJsonStdout jsonOutPath? code j
      | ["metallib-audit"] =>
        match cmd.positionals.head? with
        | none => IO.eprintln "airlean metallib-audit: missing .metallib path"; pure 2
        | some path =>
          let (code, j) ← AIRLean.Cmd.NativeChecks.runMetallibAuditIO path (cmd.getFlag? "kernel") (cmd.hasFlag "no-lints")
          emitCheckResult wantJsonStdout jsonOutPath? code j
      | ["hw-litmus"] =>
        let (code, j) ← AIRLean.Cmd.NativeChecks.runHwLitmusIO (parsedFlagsToJson cmd)
        emitCheckResult wantJsonStdout jsonOutPath? code j
      | ["verify-opt"] =>
        match cmd.positionals with
        | refPath :: optPath :: _ =>
          let (code, j) ← AIRLean.Cmd.NativeChecks.runVerifyOptIO refPath optPath (parsedFlagsToJson cmd)
          emitCheckResult wantJsonStdout jsonOutPath? code j
        | _ => IO.eprintln "airlean verify-opt: requires <ref.metal> <opt.metal>"; pure 2
      | ["prove"] =>
        let (code, j) ← AIRLean.Cmd.NativeChecks.runProveIO (parsedFlagsToJson cmd)
        emitCheckResult wantJsonStdout jsonOutPath? code j
      | ["verify-det"] =>
        let (code, j) ← AIRLean.Cmd.NativeChecks.runVerifyDetIO (parsedFlagsToJson cmd)
        emitCheckResult wantJsonStdout jsonOutPath? code j
      | ["webgpu-gate"] =>
        let (code, j) ← AIRLean.Cmd.NativeChecks.runWebgpuGateIO (parsedFlagsToJson cmd)
        emitCheckResult wantJsonStdout jsonOutPath? code j
      | ["const-time"] =>
        let (code, j) ← AIRLean.Cmd.NativeChecks.runConstTimeIO (parsedFlagsToJson cmd)
        emitCheckResult wantJsonStdout jsonOutPath? code j
      | ["air-reduce"] =>
        let (code, j) ← AIRLean.Cmd.NativeChecks.runAirReduceIO (parsedFlagsToJson cmd)
        emitCheckResult wantJsonStdout jsonOutPath? code j
      | ["check-batch-invariant"] =>
        let (code, j) ← AIRLean.Cmd.NativeChecks.runCheckBatchInvariantIO (parsedFlagsToJson cmd)
        emitCheckResult wantJsonStdout jsonOutPath? code j
      | ["diff"] =>
        match cmd.positionals with
        | oldPath :: newPath :: _ =>
          let (code, j) ← AIRLean.Cmd.NativeChecks.runDiffIO oldPath newPath (parsedFlagsToJson cmd)
          emitCheckResult wantJsonStdout jsonOutPath? code j
        | _ => IO.eprintln "airlean diff: requires <old.json> <new.json>"; pure 2
      | ["report"] =>
        let (code, j) ← AIRLean.Cmd.NativeChecks.runReportIO (parsedFlagsToJson cmd)
        emitCheckResult wantJsonStdout jsonOutPath? code j
      | ["osv", sub] =>
        let req := attachOp (if sub == "export" then "osv_export" else "osv_check") (parsedFlagsToJson cmd)
        let (code, j) ← AIRLean.Cmd.NativeChecks.runOsvIO req
        emitCheckResult wantJsonStdout jsonOutPath? code j
      | ["rec", sub] =>
        let baseReq := parsedFlagsToJson cmd
        let withPath (j : Json) (p : String) : Json :=
          match j with
          | .obj kv => .obj (kv.insert "path" (.str p))
          | _ => Json.mkObj [("path", .str p)]
        match sub with
        | "info" =>
          match cmd.positionals.head? with
          | some path =>
            let req := attachOp "rec_info_file" (withPath baseReq path)
            let (code, j) ← AIRLean.Cmd.NativeChecks.runRecIO req
            emitCheckResult wantJsonStdout jsonOutPath? code j
          | none =>
            if (baseReq.getObjVal? "jsonl").isOk then
              let req := attachOp "rec_info" baseReq
              let (code, j) ← AIRLean.Cmd.NativeChecks.runRecIO req
              emitCheckResult wantJsonStdout jsonOutPath? code j
            else
              IO.eprintln "airlean rec info: missing recording path"
              pure 2
        | "validate" =>
          match cmd.positionals.head? with
          | some path =>
            let req := attachOp "rec_validate_file" (withPath baseReq path)
            let (code, j) ← AIRLean.Cmd.NativeChecks.runRecIO req
            emitCheckResult wantJsonStdout jsonOutPath? code j
          | none =>
            if (baseReq.getObjVal? "jsonl").isOk then
              let req := attachOp "rec_validate" baseReq
              let (code, j) ← AIRLean.Cmd.NativeChecks.runRecIO req
              emitCheckResult wantJsonStdout jsonOutPath? code j
            else
              IO.eprintln "airlean rec validate: missing recording path"
              pure 2
        | "kernels" =>
          match cmd.positionals.head? with
          | some path =>
            let req := attachOp "rec_kernels" (withPath baseReq path)
            let (code, j) ← AIRLean.Cmd.NativeChecks.runRecIO req
            emitCheckResult wantJsonStdout jsonOutPath? code j
          | none =>
            IO.eprintln "airlean rec kernels: missing recording path"
            pure 2
        | "redact" =>
          match cmd.positionals.head? with
          | some path =>
            let req := attachOp "rec_redact" (withPath baseReq path)
            let (code, j) ← AIRLean.Cmd.NativeChecks.runRecIO req
            emitCheckResult wantJsonStdout jsonOutPath? code j
          | none =>
            IO.eprintln "airlean rec redact: missing recording path"
            pure 2
        | "rotate" | "pack" | "unpack" =>
          IO.eprintln s!"airlean rec {sub}: subcommand '{sub}' is not yet implemented in the native Lean CLI"
          pure 2
        | other =>
          IO.eprintln s!"airlean rec: unknown subcommand '{other}' (expected: info, validate, kernels, redact)"
          pure 2
      | ["explain"] =>
        let (code, j) ← AIRLean.Cmd.NativeChecks.runExplainIO (parsedFlagsToJson cmd)
        emitCheckResult wantJsonStdout jsonOutPath? code j
      | ["merge"] =>
        let (code, j) ← AIRLean.Cmd.NativeChecks.runMergeIO (parsedFlagsToJson cmd)
        emitCheckResult wantJsonStdout jsonOutPath? code j
      | ["init"] =>
        let (code, j) ← AIRLean.Cmd.NativeChecks.runInitIO (parsedFlagsToJson cmd)
        emitCheckResult wantJsonStdout jsonOutPath? code j
      | ["doctor"] =>
        let (code, j) ← AIRLean.Cmd.NativeChecks.runDoctorIO (parsedFlagsToJson cmd)
        emitCheckResult wantJsonStdout jsonOutPath? code j
      | ["clean"] =>
        let (code, j) ← AIRLean.Cmd.NativeChecks.runCleanIO (parsedFlagsToJson cmd)
        emitCheckResult wantJsonStdout jsonOutPath? code j
      | ["env"] =>
        let (code, script) ← AIRLean.Cmd.NativeChecks.runEnvIO (cmd.getFlag? "out") none
        IO.println script
        pure code
      | ["completion"] =>
        let shell := (cmd.positionals.head?).getD "zsh"
        let (code, script) ← AIRLean.Cmd.NativeChecks.runCompletionIO shell
        IO.println script
        pure code
      | ["setup"] =>
        let (code, j) ← AIRLean.Cmd.NativeChecks.runSetupIO (parsedFlagsToJson cmd)
        emitCheckResult wantJsonStdout jsonOutPath? code j
      | ["nan-origin"] =>
        let (code, j) ← AIRLean.Cmd.NativeChecks.runNanOriginIO (parsedFlagsToJson cmd)
        emitCheckResult wantJsonStdout jsonOutPath? code j
      | ["verify"] =>
        match cmd.positionals.head? with
        | none => IO.eprintln "airlean verify: missing certificate path"; pure 2
        | some certPath =>
          let (code, j) ← AIRLean.Cmd.NativeChecks.runVerifyCertIO certPath (cmd.getFlag? "recording")
          emitCheckResult wantJsonStdout jsonOutPath? code j
      | ["lint-report"] | ["report-lint"] =>
        match cmd.positionals with
        | fPath :: rPath :: _ => runReportLint fPath rPath
        | _ => IO.eprintln "airlean lint-report: requires <findings.json> <report.md>"; pure 2
      | ["verify-receipt"] =>
        match cmd.positionals.head? with
        | some rPath => runVerifyReceipt rPath
        | none => IO.eprintln "airlean verify-receipt: requires <receipt.json>"; pure 2
      | ["metal-info"] =>
        runMetalInfo (cmd.getFlag? "host-bin")
      | ["wavecheck"] =>
        match cmd.positionals with
        | op :: jsonPath :: _ => runWavecheckOneShot op (some jsonPath)
        | [op] => runWavecheckOneShot op none
        | [] => IO.eprintln "airlean wavecheck: requires <op> [json-file]"; pure 2
      | ["selftest"] =>
        let (code, text) ← AIRLean.Cmd.NativeChecks.runDemoIO
        IO.println text
        pure code
      | ["diagnose"] | ["perf"] | ["stream"] | ["export"] | ["report-fp"] =>
        let sub := String.intercalate " " cmd.cmdPath
        IO.eprintln s!"airlean {sub}: not yet implemented in the native Lean CLI"
        pure 2
      | _ =>
        IO.println (AIRLean.Native.CliArgs.renderHelp cmd.cmdPath)
        pure 0

end AIRLean.Cmd.NativeCli
