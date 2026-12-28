import Lean.Data.Json
import AIRLean.JsonUtil
import AIRLean.Verdict.ReportLint
import AIRLean.Verdict.DiffCheck
import AIRLean.Engine.ConfigParse
import AIRLean.Engine.FindingsCore
import AIRLean.Native.CliArgs
import AIRLean.Native.MetalHost
import AIRLean.Native.Pipeline
import AIRLean.Native.FuzzRunner
import Cmd.JsonRpc
import Cmd.WaveCheck
import Cmd.NativeChecks

/-! # Pure Lean 4 Native CLI Dispatcher (`AIRLean.Cmd.NativeCli`)
Exposes `nativecli` (`report-lint`, `verify-receipt`, `diff`, `metal-info`, `metallib-audit`,
`wavecheck`) and the full top-level `airlean-bin cli` dispatcher with zero Python. -/

namespace AIRLean.Cmd.NativeCli
open Lean AIRLean.JsonUtil AIRLean.Verdict.ReportLint AIRLean.Verdict.DiffCheck
open AIRLean.Cmd.JsonRpc (errJson okJson)
open AIRLean.Cmd.NativeChecks (readJsonFile readTextFile withFields withOp splitCsv)

private def subUsage : List (String × String) := [
  ("report-lint", "<findings.json> <report.md>"),
  ("verify-receipt", "<receipt.json>"),
  ("diff", "<old.json> <new.json> [--fail-on-coverage-drop] [--fail-on <t1,t2>] [--include-suppressed]"),
  ("metal-info", "[--host-bin <path>]"),
  ("metallib-audit", "<file.metallib>"),
  ("wavecheck", "<op> [json-file]")]

private def usageText : String :=
  String.intercalate "\n" ("usage: nativecli <subcommand> [args...]" :: subUsage.map fun (c, u) => s!"  {c} {u}")

private def emitJson (j : Json) : IO Unit := IO.println j.compress
private def failJson (code : UInt32) (msg : String) : IO UInt32 := do emitJson (errJson msg); pure code

private def runReportLint (findingsPath reportPath : String) : IO UInt32 := do
  let doc ← match ← readJsonFile findingsPath with | .ok j => pure j | .error e => return ← failJson 2 e
  let reportText ← match ← readTextFile reportPath with | .ok t => pure t | .error e => return ← failJson 2 e
  match extractGroundTruth doc with
  | .error e => failJson 2 e
  | .ok gt =>
    let errs := checkReportGT reportText gt; let ok := errs.isEmpty
    emitJson (Json.mkObj [("ok", .bool ok), ("error_count", .num errs.length),
      ("errors", .arr (errs.map LintError.toJson).toArray), ("ground_truth", gt.toJson)])
    pure (if ok then 0 else 1)

private def runVerifyReceipt (receiptPath : String) : IO UInt32 := do
  let doc ← match ← readJsonFile receiptPath with | .ok j => pure j | .error e => return ← failJson 2 e
  match verifyOptReceipt doc with
  | .ok rc => emitJson (okJson [("receipt", rc.toJson)]); pure 0
  | .error e => failJson 1 e

private structure DiffFlags where
  failOnTiers : List String := []
  failOnCoverageDrop : Bool := false
  includeSuppressed : Bool := false

private def parseDiffFlags (flags : DiffFlags) : List String → Except String DiffFlags
  | [] => .ok flags
  | "--fail-on-coverage-drop" :: rest => parseDiffFlags { flags with failOnCoverageDrop := true } rest
  | "--include-suppressed" :: rest => parseDiffFlags { flags with includeSuppressed := true } rest
  | "--fail-on" :: val :: rest =>
    let tiers := splitCsv val
    if tiers.isEmpty then .error "diff: --fail-on requires at least one tier (e.g. confirmed,definite)"
    else parseDiffFlags { flags with failOnTiers := tiers } rest
  | ["--fail-on"] => .error "diff: --fail-on requires a value"
  | arg :: _ => .error s!"diff: unknown option '{arg}'"

private def runDiff (oldPath newPath : String) (flagArgs : List String) : IO UInt32 := do
  match parseDiffFlags {} flagArgs with
  | .error e => failJson 2 e
  | .ok flags =>
    let opts := Json.mkObj ([("fail_on_coverage_drop", .bool flags.failOnCoverageDrop),
      ("include_suppressed", .bool flags.includeSuppressed)] ++
      if flags.failOnTiers.isEmpty then [] else [("fail_on", jStrArr flags.failOnTiers)])
    let (code, j) ← AIRLean.Cmd.NativeChecks.runDiffIO oldPath newPath opts
    emitJson j; pure code

private def locateMetalHost (explicit? : Option String) : IO (Option System.FilePath) := do
  let cands ← match explicit? with
    | some p => pure [System.FilePath.mk p]
    | none =>
      let envC := (← IO.getEnv "AIRLEAN_METAL_HOST").elim [] fun p => if p.isEmpty then [] else [System.FilePath.mk p]
      let appC ← try pure ((← IO.appPath).parent.elim [] fun d => [d / "airlean-metal-host"]) catch _ => pure []
      pure (envC ++ appC ++ [System.FilePath.mk "out/bin/airlean-metal-host", System.FilePath.mk "../out/bin/airlean-metal-host"])
  for p in cands do if ← p.pathExists then return some p
  pure none

private def metalHostErr (msg : String) : IO UInt32 := do
  emitJson (Json.mkObj [("ok", .bool false), ("available", .bool false), ("error", .str msg)]); pure 1

private def runMetalInfo (explicitBin? : Option String) : IO UInt32 := do
  let some hostBin ← locateMetalHost explicitBin?
    | return ← metalHostErr "airlean-metal-host binary not found; compile lean/ffi/metal_host.m into out/bin/airlean-metal-host"
  try
    let out ← IO.Process.output { cmd := hostBin.toString, args := #["--info"] }
    let trimmed := out.stdout.trimAscii.toString
    if !trimmed.isEmpty then IO.println trimmed; pure (if out.exitCode == 0 then 0 else 1)
    else
      let stderrTrim := out.stderr.trimAscii.toString
      metalHostErr (if stderrTrim.isEmpty then s!"airlean-metal-host exited with status {out.exitCode}" else stderrTrim)
  catch e => metalHostErr s!"failed to execute airlean-metal-host: {e}"

private def runMetallibAudit (path : String) : IO UInt32 := do
  let res ← AIRLean.Cmd.WaveCheck.auditMetallibPath path
  emitJson res; pure (if jBool res "ok" then 0 else 1)

private def runWavecheckOneShot (op : String) (jsonPath? : Option String) : IO UInt32 := do
  let req? ← match jsonPath? with
    | none => pure (.ok (Json.mkObj [("op", .str op)]))
    | some p => (·.map (withOp op)) <$> readJsonFile p
  match req? with
  | .error e => failJson 2 e
  | .ok req =>
    let res ← AIRLean.Cmd.WaveCheck.answerIO req
    emitJson res; pure (if (jGet? res "error").isSome then 1 else 0)

def main (args : List String) : IO UInt32 := do
  match args with
  | ["--help"] | ["-h"] | ["help"] => IO.println usageText; pure 0
  | ["report-lint", findingsPath, reportPath] => runReportLint findingsPath reportPath
  | ["verify-receipt", receiptPath] => runVerifyReceipt receiptPath
  | "diff" :: oldPath :: newPath :: flagArgs => runDiff oldPath newPath flagArgs
  | ["metal-info"] => runMetalInfo none
  | ["metal-info", "--host-bin", hostBin] => runMetalInfo (some hostBin)
  | ["metallib-audit", path] => runMetallibAudit path
  | ["wavecheck", op] => runWavecheckOneShot op none
  | ["wavecheck", op, jsonPath] => runWavecheckOneShot op (some jsonPath)
  | cmd :: _ =>
    IO.eprintln ((subUsage.lookup cmd).elim usageText fun u => s!"usage: nativecli {cmd} {u}")
    pure 2
  | [] => IO.eprintln usageText; pure 2

/-! ## Full Native `airlean` Top-Level CLI (`airlean-bin cli <args...>`) -/

private def parseGridArg (raw : Option String) (fallback : List Nat) : List Nat :=
  raw.elim fallback fun s =>
    let nums := (((s.replace "x" ",").replace "X" ",").splitOn ",").filterMap fun p => p.trimAscii.toString.toNat?
    if nums.isEmpty then fallback else nums

private def parseFailOnArg (raw : Option String) : List AIRLean.Engine.ShardMerge.Tier :=
  match raw.map (fun s => (splitCsv s).map AIRLean.Native.Pipeline.normalizeTier) with
  | some ts@(_ :: _) => ts
  | _ => [.confirmed, .definite]

private def parsedFlagsToJson (c : AIRLean.Native.CliArgs.ParsedCmd) : Json :=
  let normKey (k : String) := (AIRLean.Native.CliArgs.normalizeFlagKey k).replace "-" "_"
  let singles := c.flags.map fun (k, v) =>
    let nk := normKey k
    (nk, if v == "true" then .bool true else if v == "false" then .bool false
         else match v.toNat? with | some n => .num n | none => .str v)
  Json.mkObj (singles ++ c.multiFlags.map (fun (k, vs) => (normKey k, jStrArr vs)) ++
    [("positionals", jStrArr c.positionals)])

private def isRealFilePath (p : String) : Bool := !p.isEmpty && p != "-" && p != "true"
private def jsonStdoutMode (cmd : AIRLean.Native.CliArgs.ParsedCmd) : Bool :=
  (cmd.getFlag? "json").any (!isRealFilePath ·)
private def jsonFilePath? (cmd : AIRLean.Native.CliArgs.ParsedCmd) : Option String :=
  (cmd.getFlag? "json").bind fun v => if isRealFilePath v then some v else none

private def splitFormatSpec (spec : String) : String × Option String :=
  match spec.splitOn ":" with
  | [] => ("text", none)
  | [fmt] => (fmt.trimAscii.toString, none)
  | fmt :: rest =>
    let filePath := (String.intercalate ":" rest).trimAscii.toString
    (fmt.trimAscii.toString, if filePath.isEmpty || filePath == "-" then none else some filePath)

private def loadSuppressionsIO (path? : Option String) :
    IO (Except String (List AIRLean.Engine.FindingsCore.SuppressionRule)) := do
  let some path := path? | return .ok []
  let text ← match ← readTextFile path with | .ok t => pure t | .error e => return .error e
  let doc ← match AIRLean.Engine.ConfigParse.parseToml text with
    | .ok d => pure d | .error e => return .error s!"cannot parse suppression file '{path}': {e}"
  let supEntries := doc.entries.filter (·.sec == "suppress")
  let keys := supEntries.foldl (fun acc e => let k := (e.isArrayTable, e.tableIdx); if acc.contains k then acc else acc ++ [k]) []
  let toStr : AIRLean.Engine.ConfigParse.TomlVal → Option String | .str s => some s | _ => none
  let toBool : AIRLean.Engine.ConfigParse.TomlVal → Option Bool | .bool b => some b | _ => none
  pure <| .ok <| keys.map fun (isArr, idx) =>
    (supEntries.filter fun e => e.isArrayTable == isArr && e.tableIdx == idx).foldl
      (fun (acc : AIRLean.Engine.FindingsCore.SuppressionRule) e => match e.key with
        | "reason" => { acc with reason := (toStr e.value).getD acc.reason }
        | "fingerprint" => { acc with fingerprint := toStr e.value }
        | "kind" => { acc with kind := toStr e.value }
        | "kernel" => { acc with kernel := toStr e.value }
        | "rule" => { acc with rule := toStr e.value }
        | "expired" => { acc with expired := (toBool e.value).getD acc.expired }
        | _ => acc) { reason := "" }

private def writeOptionalFile (path? : Option String) (content : String) : IO Unit := do
  if let some p := path? then if isRealFilePath p then IO.FS.writeFile p content

private def printWithNewline (s : String) : IO Unit :=
  if s.isEmpty then pure () else if s.endsWith "\n" then IO.print s else IO.println s

private def emitPipelineOutputs (cmd : AIRLean.Native.CliArgs.ParsedCmd)
    (res : AIRLean.Native.Pipeline.PipelineResult) : IO Unit := do
  let showAll := cmd.hasFlag "all"
  let jsonText := res.toJson.compress
  writeOptionalFile (jsonFilePath? cmd) (jsonText ++ "\n")
  if let some p := cmd.getFlag? "report" then
    if isRealFilePath p then IO.FS.writeFile p (AIRLean.Native.Pipeline.formatPipelineResult "markdown" res none showAll)
  let mut stdoutFmts : List String := []
  for (fmtName, filePath?) in (cmd.getMultiFlag "format").map splitFormatSpec do
    match filePath? with
    | some p => IO.FS.writeFile p (AIRLean.Native.Pipeline.formatPipelineResult fmtName res none showAll)
    | none => stdoutFmts := stdoutFmts ++ [fmtName]
  if jsonStdoutMode cmd then IO.println jsonText
  else if !stdoutFmts.isEmpty then
    for fmtName in stdoutFmts do printWithNewline (AIRLean.Native.Pipeline.formatPipelineResult fmtName res none showAll)
  else printWithNewline (AIRLean.Native.Pipeline.formatPipelineResult "text" res none showAll)

private def emitCheckResult (asJson : Bool) (jsonPath? : Option String) (code : UInt32) (j : Json) : IO UInt32 := do
  writeOptionalFile jsonPath? (j.compress ++ "\n")
  if asJson then emitJson j
  else match jStr? j "text" <|> jStr? j "rendered" <|> jStr? j "markdown" with
    | some txt => IO.println txt | none => emitJson j
  pure code

private def parseRequireCoverageArg (raw : Option String) : Option (Nat × Nat) :=
  raw.bind fun s0 =>
    let s := s0.trimAscii.toString
    if s.endsWith "%" then
      ((s.dropEnd 1).toString.trimAscii.toString.toNat?).map fun p => (min p 100, 100)
    else match s.splitOn "/" with
      | [a, b] =>
        match a.trimAscii.toString.toNat?, b.trimAscii.toString.toNat? with
        | some num, some den => if den > 0 then some (num, den) else none
        | _, _ => none
      | _ => match s.splitOn "." with
        | [w, frac] =>
          match w.trimAscii.toString.toNat?, frac.trimAscii.toString.toNat? with
          | some wn, some fn =>
            let scale := Nat.pow 10 frac.trimAscii.toString.length
            some (wn * scale + fn, scale)
          | _, _ => none
        | _ => s.toNat?.map fun n => if n ≤ 1 then (n, 1) else (min n 100, 100)

private def parseShardArg (raw : Option String) : Option (Nat × Nat) :=
  raw.bind fun s0 =>
    match s0.trimAscii.toString.splitOn "/" with
    | [a, b] =>
      match a.trimAscii.toString.toNat?, b.trimAscii.toString.toNat? with
      | some i, some n => if n > 0 && i ≥ 1 && i ≤ n then some (i, n) else none
      | _, _ => none
    | _ => none

private def buildPipelineOpts (cmd : AIRLean.Native.CliArgs.ParsedCmd) (fmt : String)
    (suppressions : List AIRLean.Engine.FindingsCore.SuppressionRule) : AIRLean.Native.Pipeline.PipelineOpts :=
  { gpu := !cmd.hasFlag "no-gpu", sem := !cmd.hasFlag "no-sem", symbolic := cmd.hasFlag "symbolic",
    noHazard := cmd.hasFlag "no-hazard", failOn := parseFailOnArg (cmd.getFlag? "fail-on"),
    format := fmt, kernelFilter := cmd.getMultiFlag "kernel", skipKernel := cmd.getMultiFlag "skip-kernel",
    maxPerKernel := cmd.getFlagNat? "max-per-kernel", maxTgs := if cmd.hasFlag "quick" then 4 else 16,
    maxStepsPerThread := (cmd.getFlagNat? "max-steps").getD 100000,
    seed := (cmd.getFlagNat? "seed").getD 1,
    hostBin := cmd.getFlag? "host-bin", cadical := cmd.getFlag? "cadical",
    requireCoverage := parseRequireCoverageArg (cmd.getFlag? "require-coverage"),
    strictComplete := cmd.hasFlag "strict-complete", suppressions,
    showAll := cmd.hasFlag "all", preview := cmd.hasFlag "preview",
    diffexec := cmd.hasFlag "diffexec", diffexecMax := cmd.getFlagNat? "diffexec-max",
    repeats := (cmd.getFlagNat? "repeats").getD 1,
    workers := (cmd.getFlagNat? "workers").getD 4,
    allowEmpty := cmd.hasFlag "allow-empty", appleAir := cmd.hasFlag "apple-air",
    shard := parseShardArg (cmd.getFlag? "shard"),
    targetProfile := cmd.getFlag? "target-profile" }

private def simpleChecks : List (String × (Json → IO (UInt32 × Json))) := [
  ("hw-litmus", AIRLean.Cmd.NativeChecks.runHwLitmusIO),
  ("prove", AIRLean.Cmd.NativeChecks.runProveIO),
  ("verify-det", AIRLean.Cmd.NativeChecks.runVerifyDetIO),
  ("webgpu-gate", AIRLean.Cmd.NativeChecks.runWebgpuGateIO),
  ("const-time", AIRLean.Cmd.NativeChecks.runConstTimeIO),
  ("air-reduce", AIRLean.Cmd.NativeChecks.runAirReduceIO),
  ("check-batch-invariant", AIRLean.Cmd.NativeChecks.runCheckBatchInvariantIO),
  ("report", AIRLean.Cmd.NativeChecks.runReportIO),
  ("explain", AIRLean.Cmd.NativeChecks.runExplainIO),
  ("merge", AIRLean.Cmd.NativeChecks.runMergeIO),
  ("init", AIRLean.Cmd.NativeChecks.runInitIO),
  ("doctor", fun j => AIRLean.Cmd.NativeChecks.runDoctorIO j),
  ("clean", AIRLean.Cmd.NativeChecks.runCleanIO),
  ("setup", fun j => AIRLean.Cmd.NativeChecks.runSetupIO j),
  ("nan-origin", AIRLean.Cmd.NativeChecks.runNanOriginIO),
  ("diagnose", AIRLean.Cmd.NativeChecks.runDiagnoseIO),
  ("perf", AIRLean.Cmd.NativeChecks.runPerfIO),
  ("stream", AIRLean.Cmd.NativeChecks.runStreamIO),
  ("export", AIRLean.Cmd.NativeChecks.runExportIO),
  ("report-fp", AIRLean.Cmd.NativeChecks.runReportFpIO),
  ("fuzz", AIRLean.Native.FuzzRunner.runFuzzIO)]

def mainCli (args : List String) : IO UInt32 := do
  match AIRLean.Native.CliArgs.parseCliArgs args with
  | .error e => IO.eprintln s!"airlean: {e}"; pure 2
  | .ok cmd =>
    if cmd.showVersion then IO.println "airlean 1.4.0"; return 0
    if cmd.showHelp then IO.println (AIRLean.Native.CliArgs.renderHelp cmd.cmdPath); return 0
    let wantJsonStdout := jsonStdoutMode cmd; let jsonOutPath? := jsonFilePath? cmd
    let firstStdoutFmt := (((cmd.getMultiFlag "format").map splitFormatSpec).find? (·.2.isNone)).elim "text" (·.1)
    let fmt := if wantJsonStdout then "json" else firstStdoutFmt
    let emit (act : IO (UInt32 × Json)) : IO UInt32 := do
      let (code, j) ← act; emitCheckResult wantJsonStdout jsonOutPath? code j
    let withOnePos (err : String) (k : String → IO UInt32) : IO UInt32 :=
      match cmd.positionals.head? with | some p => k p | none => do IO.eprintln err; pure 2
    let withTwoPos (err : String) (k : String → String → IO UInt32) : IO UInt32 :=
      match cmd.positionals with | a :: b :: _ => k a b | _ => do IO.eprintln err; pure 2
    let resolveTargetCmd (fallbackPos : List String) : List String :=
      match cmd.getFlag? "code" with
      | some code => ["python3", "-c", code]
      | none => if !cmd.passthrough.isEmpty then cmd.passthrough else fallbackPos
    let runAnalyze (recPath : String) (suppressions : List AIRLean.Engine.FindingsCore.SuppressionRule) : IO UInt32 := do
      match ← AIRLean.Native.Pipeline.analyzeRecordingIO recPath (buildPipelineOpts cmd fmt suppressions) with
      | .error e => IO.eprintln s!"airlean: tool failure: {e}"; pure 4
      | .ok res => emitPipelineOutputs cmd res; pure res.exitCode.toUInt32
    match cmd.cmdPath with
    | ["demo"] | ["selftest"] =>
      let (code, text) ← AIRLean.Cmd.NativeChecks.runDemoIO; IO.println text; pure code
    | ["analyze"] | ["analyse"] =>
      withOnePos "airlean analyze: missing recording path" fun recPath => do
        match ← loadSuppressionsIO (cmd.getFlag? "suppress") with
        | .error e => IO.eprintln s!"airlean analyze: {e}"; pure 2
        | .ok sups => runAnalyze recPath sups
    | ["record"] =>
      let (outPath, restPos) := match cmd.getFlag? "out" with
        | some p => (p, cmd.positionals)
        | none => match cmd.positionals with | p :: rest => (p, rest) | [] => ("out/recordings/cli.jsonl", [])
      let targetCmd := resolveTargetCmd restPos
      if targetCmd.isEmpty then IO.eprintln "airlean record: missing command (pass -- <cmd> or -c <code>)"; pure 2
      else match ← AIRLean.Native.MetalHost.runRecord outPath none targetCmd with
        | .ok j => if jBool j "ok" then emitJson j; pure 0
                   else IO.eprintln s!"airlean record: {jStr j "error" "recording failed"}"; pure 4
        | .error e => IO.eprintln s!"airlean record: {e}"; pure 4
    | ["check"] =>
      let outPath := (cmd.getFlag? "out").getD "out/recordings/check.jsonl"
      let targetCmd := resolveTargetCmd cmd.positionals
      if targetCmd.isEmpty then IO.eprintln "airlean check: missing command (pass -- <cmd> or -c <code>)"; pure 2
      else match ← loadSuppressionsIO (cmd.getFlag? "suppress") with
        | .error e => IO.eprintln s!"airlean check: {e}"; pure 2
        | .ok sups => match ← AIRLean.Native.MetalHost.runRecord outPath none targetCmd with
          | .error e => IO.eprintln s!"airlean check: {e}"; pure 4
          | .ok j => if jBool j "ok" then runAnalyze outPath sups
                     else IO.eprintln s!"airlean check: {jStr j "error" "recording failed"}"; pure 4
    | ["kernel"] =>
      withOnePos "airlean kernel: missing .metal or .metallib path" fun path =>
        emit (AIRLean.Cmd.NativeChecks.runKernelIO path (cmd.getFlag? "kernel")
          (parseGridArg (cmd.getFlag? "grid") [64, 1, 1]) (parseGridArg (cmd.getFlag? "threadgroup") [64, 1, 1])
          (parsedFlagsToJson cmd))
    | ["metallib-audit"] =>
      withOnePos "airlean metallib-audit: missing .metallib path" fun path =>
        emit (AIRLean.Cmd.NativeChecks.runMetallibAuditIO path (cmd.getFlag? "kernel") (cmd.hasFlag "no-lints"))
    | ["verify-opt"] =>
      withTwoPos "airlean verify-opt: requires <ref.metal> <opt.metal>" fun refPath optPath =>
        emit (AIRLean.Cmd.NativeChecks.runVerifyOptIO refPath optPath (parsedFlagsToJson cmd))
    | ["diff"] =>
      withTwoPos "airlean diff: requires <old.json> <new.json>" fun oldPath newPath =>
        emit (AIRLean.Cmd.NativeChecks.runDiffIO oldPath newPath (parsedFlagsToJson cmd))
    | ["osv", sub] =>
      emit (AIRLean.Cmd.NativeChecks.runOsvIO (withOp (if sub == "export" then "osv_export" else "osv_check") (parsedFlagsToJson cmd)))
    | ["rec", sub] =>
      let baseReq := parsedFlagsToJson cmd
      let runRecOp (op : String) (req : Json) := emit (AIRLean.Cmd.NativeChecks.runRecIO (withOp op req))
      match sub with
      | "info" | "validate" =>
        let (fileOp, inlineOp) := if sub == "info" then ("rec_info_file", "rec_info") else ("rec_validate_file", "rec_validate")
        match cmd.positionals.head? with
        | some path => runRecOp fileOp (withFields baseReq [("path", .str path)])
        | none => if (jGet? baseReq "jsonl").isSome then runRecOp inlineOp baseReq
                  else IO.eprintln s!"airlean rec {sub}: missing recording path"; pure 2
      | "kernels" | "redact" =>
        withOnePos s!"airlean rec {sub}: missing recording path" fun path =>
          runRecOp s!"rec_{sub}" (withFields baseReq [("path", .str path)])
      | "rotate" => emit (AIRLean.Cmd.NativeChecks.runRecRotateIO baseReq)
      | "pack" => emit (AIRLean.Cmd.NativeChecks.runRecPackIO baseReq)
      | "unpack" => emit (AIRLean.Cmd.NativeChecks.runRecUnpackIO baseReq)
      | other => IO.eprintln s!"airlean rec: unknown subcommand '{other}' (expected: info, validate, kernels, redact, rotate, pack, unpack)"; pure 2
    | ["env"] =>
      let (code, script) ← AIRLean.Cmd.NativeChecks.runEnvIO (cmd.getFlag? "out") none; IO.println script; pure code
    | ["completion"] =>
      let (code, script) ← AIRLean.Cmd.NativeChecks.runCompletionIO (cmd.positionals.head?.getD "zsh"); IO.println script; pure code
    | ["verify"] =>
      withOnePos "airlean verify: missing certificate path" fun certPath =>
        emit (AIRLean.Cmd.NativeChecks.runVerifyCertIO certPath (cmd.getFlag? "recording") (parsedFlagsToJson cmd))
    | ["lint-report"] | ["report-lint"] =>
      withTwoPos "airlean lint-report: requires <findings.json> <report.md>" runReportLint
    | ["verify-receipt"] =>
      withOnePos "airlean verify-receipt: requires <receipt.json>" runVerifyReceipt
    | ["metal-info"] => runMetalInfo (cmd.getFlag? "host-bin")
    | ["wavecheck"] =>
      match cmd.positionals with
      | op :: jsonPath :: _ => runWavecheckOneShot op (some jsonPath)
      | [op] => runWavecheckOneShot op none
      | [] => IO.eprintln "airlean wavecheck: requires <op> [json-file]"; pure 2
    | [name] =>
      match simpleChecks.lookup name with
      | some handler => emit (handler (parsedFlagsToJson cmd))
      | none => IO.println (AIRLean.Native.CliArgs.renderHelp cmd.cmdPath); pure 0
    | _ => IO.println (AIRLean.Native.CliArgs.renderHelp cmd.cmdPath); pure 0

end AIRLean.Cmd.NativeCli
