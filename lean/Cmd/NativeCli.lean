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
import Cmd.NativeChecks

/-! # Pure Lean 4 Native CLI Dispatcher (`AIRLean.Cmd.NativeCli`)
Exposes `nativecli` (`report-lint`, `diff`, `metal-info`, `metallib-audit`)
and the full top-level `airlean-bin cli` dispatcher with zero Python. -/

namespace AIRLean.Cmd.NativeCli
open Lean AIRLean.JsonUtil AIRLean.Verdict.ReportLint AIRLean.Verdict.DiffCheck
open AIRLean.Cmd.JsonRpc (errJson okJson)
open AIRLean.Cmd.NativeChecks (readJsonFile readTextFile withFields withOp splitCsv)

private def subUsage : List (String × String) := [
  ("report-lint", "<findings.json> <report.md>"),
  ("diff", "<old.json> <new.json> [--fail-on-coverage-drop] [--fail-on <t1,t2>] [--include-suppressed]"),
  ("metal-info", "[--host-bin <path>]"),
  ("metallib-audit", "<file.metallib>")]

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
  match explicit? with
  | some p =>
    let fp : System.FilePath := p
    pure (if ← fp.pathExists then some fp else none)
  | none =>
    let envC := (← IO.getEnv "AIRLEAN_METAL_HOST").elim [] fun p => if p.isEmpty then [] else [System.FilePath.mk p]
    let appC ← do
      match ← IO.appPath.toBaseIO with
      | .error _ => pure []
      | .ok ap =>
        let mut cands : List System.FilePath := []
        let mut cur : Option System.FilePath := ap.parent
        for _ in [0:7] do
          let some d := cur | break
          for p in [d / "airlean-metal-host", d / "out" / "bin" / "airlean-metal-host", d / "bin" / "airlean-metal-host"] do
            if !cands.contains p then cands := cands ++ [p]
          if d.parent == some d then break
          cur := d.parent
        pure cands
    let cands := envC ++ appC ++ [
      System.FilePath.mk "out/bin/airlean-metal-host",
      System.FilePath.mk "../out/bin/airlean-metal-host",
      System.FilePath.mk ".build/airlean-metal-host"
    ]
    for p in cands do if ← p.pathExists then return some p
    pure none

private def metalHostErr (msg : String) : IO UInt32 := do
  emitJson (Json.mkObj [("ok", .bool false), ("available", .bool false), ("error", .str msg)]); pure 1

private def runMetalInfo (explicitBin? : Option String) (jsonOutPath? : Option String := none) : IO UInt32 := do
  let some hostBin ← locateMetalHost explicitBin?
    | return ← metalHostErr "airlean-metal-host binary not found; compile lean/ffi/metal_host.m into out/bin/airlean-metal-host"
  try
    let out ← IO.Process.output { cmd := hostBin.toString, args := #["--info"] }
    let trimmed := out.stdout.trimAscii.toString
    if !trimmed.isEmpty then
      if let some p := jsonOutPath? then
        if !p.isEmpty && p != "-" && p != "true" then
          if let some parent := (System.FilePath.mk p).parent then
            if !parent.toString.isEmpty then IO.FS.createDirAll parent
          IO.FS.writeFile p (trimmed ++ "\n")
      IO.println trimmed
      pure (if out.exitCode == 0 then 0 else 1)
    else
      let stderrTrim := out.stderr.trimAscii.toString
      metalHostErr (if stderrTrim.isEmpty then s!"airlean-metal-host exited with status {out.exitCode}" else stderrTrim)
  catch e => metalHostErr s!"failed to execute airlean-metal-host: {e}"

private def runMetallibAudit (path : String) : IO UInt32 := do
  let (code, res) ← AIRLean.Cmd.NativeChecks.runMetallibAuditIO path
  emitJson res; pure code

def main (args : List String) : IO UInt32 := do
  match args with
  | ["--help"] | ["-h"] | ["help"] => IO.println usageText; pure 0
  | ["report-lint", findingsPath, reportPath] => runReportLint findingsPath reportPath
  | "diff" :: oldPath :: newPath :: flagArgs => runDiff oldPath newPath flagArgs
  | ["metal-info"] => runMetalInfo none
  | ["metal-info", "--host-bin", hostBin] => runMetalInfo (some hostBin)
  | ["metallib-audit", path] => runMetallibAudit path
  | cmd :: _ =>
    IO.eprintln ((subUsage.lookup cmd).elim usageText fun u => s!"usage: nativecli {cmd} {u}")
    pure 2
  | [] => IO.eprintln usageText; pure 2

/-! ## Full Native `airlean` Top-Level CLI (`airlean-bin cli <args...>`) -/

private def parseGridArgStrict (flagName : String) (raw : Option String) (fallback : List Nat) :
    Except String (List Nat) :=
  match raw with
  | none => .ok fallback
  | some s =>
    let parts := ((s.replace "x" ",").replace "X" ",").splitOn ","
    let parsed : Except String (List Nat) := parts.mapM fun p =>
      let t := p.trimAscii.toString
      match t.toNat? with
      | some n => if n > 0 then .ok n else .error s!"invalid {flagName} '{s}' (dimensions must be positive)"
      | none => .error s!"invalid {flagName} '{s}' (expected X[,Y,Z] positive integers)"
    match parsed with
    | .error e => .error e
    | .ok ns =>
      if ns.isEmpty || ns.length > 3 then
        .error s!"invalid {flagName} '{s}' (expected 1..3 positive integers)"
      else .ok ns

private def validateNumericFlags (cmd : AIRLean.Native.CliArgs.ParsedCmd) : Except String Unit := do
  let checkNat (flag : String) (mustPos : Bool := false) (maxVal? : Option Nat := none) : Except String Unit :=
    match cmd.getFlag? flag with
    | none => .ok ()
    | some raw =>
      match raw.trimAscii.toString.toNat? with
      | some n =>
        if mustPos && n == 0 then .error s!"invalid --{flag} '{raw}' (must be positive)"
        else if maxVal?.any (n > ·) then
          .error s!"invalid --{flag} '{raw}' (exceeds max {maxVal?.getD 0})"
        else .ok ()
      | none => .error s!"invalid --{flag} '{raw}' (expected non-negative integer)"
  checkNat "repeats" true (some 100)
  checkNat "workers" true (some 256)
  checkNat "max-per-kernel" true (some 1000000)
  checkNat "max-steps" true (some 100000000)
  checkNat "seed" false none
  checkNat "diffexec-max" false (some 1000000)
  checkNat "max-pending" true (some 100000)
  checkNat "max-tgs" true (some 1000000)
  checkNat "max-bytes" true (some (4 * 1024 * 1024 * 1024))
  checkNat "max-moves" true (some 100000000)
  checkNat "max-trace" true (some 100000000)
  checkNat "max-releases" true (some 1000000)
  checkNat "seq" false none
  checkNat "weight-min-bytes" false (some (4 * 1024 * 1024 * 1024))
  checkNat "top-n" true (some 1000000)
  checkNat "trials" true (some 100000)
  if let some g := cmd.getFlag? "grid" then
    let _ ← parseGridArgStrict "--grid" (some g) [16, 1, 1]
  if let some tg := cmd.getFlag? "threadgroup" then
    let _ ← parseGridArgStrict "--threadgroup" (some tg) [16, 1, 1]
  if let some bs := cmd.getFlag? "buffer-sizes" then
    let trimmed := bs.trimAscii.toString
    if trimmed.isEmpty then
      throw "invalid --buffer-sizes '' (expected comma-separated positive byte counts)"
    for part in trimmed.splitOn "," do
      let p := part.trimAscii.toString
      match p.toNat? with
      | some n =>
        if n == 0 then
          throw s!"invalid --buffer-sizes '{bs}' (byte counts must be positive)"
      | none =>
        throw s!"invalid --buffer-sizes '{bs}' (expected comma-separated positive byte counts)"

private def parseFailOnArg (raw : Option String) : Except String (List AIRLean.Engine.ShardMerge.Tier) :=
  match raw with
  | none => .ok [.confirmed, .definite]
  | some s =>
    let parts := splitCsv s
    if parts.isEmpty then .error s!"invalid --fail-on value '{s}' (expected comma-separated confirmed,definite,suspect)"
    else
      parts.mapM fun p =>
        match p.trimAscii.toString.toLower with
        | "confirmed" => .ok .confirmed
        | "definite" => .ok .definite
        | "suspect" => .ok .suspect
        | other => .error s!"invalid --fail-on tier '{other}' (expected confirmed, definite, or suspect)"

private def numericFlagKeys : List String := [
  "top_n", "trials", "seed", "repeats", "max_pending", "max_tgs", "max_steps",
  "max_bytes", "max_moves", "max_trace", "max_releases", "max_per_kernel",
  "seq", "weight_min_bytes", "timeout", "workers"
]

private def parsedFlagsToJson (c : AIRLean.Native.CliArgs.ParsedCmd) : Json :=
  let normKey (k : String) := (AIRLean.Native.CliArgs.normalizeFlagKey k).replace "-" "_"
  let specs := match AIRLean.Native.CliArgs.Subcommand.ofPath? c.cmdPath with
    | some sc => AIRLean.Native.CliArgs.flagSpecsOf sc
    | none => []
  let isBoolSpec (k : String) : Bool :=
    specs.any fun s =>
      s.kind == .boolFlag &&
        (normKey s.canonical == normKey k || s.names.any (fun n => normKey n == normKey k))
  let singles := c.flags.map fun (k, v) =>
    let nk := normKey k
    if isBoolSpec k then
      (nk, .bool (v == "true"))
    else if numericFlagKeys.contains nk then
      (nk, match v.trimAscii.toString.toNat? with | some n => .num n | none => .str v)
    else
      (nk, .str v)
  Json.mkObj (singles ++ c.multiFlags.map (fun (k, vs) => (normKey k, jStrArr vs)) ++
    [("positionals", jStrArr c.positionals)])

private def isRealFilePath (p : String) : Bool :=
  let t := p.trimAscii.toString.toLower
  !t.isEmpty && t != "-" && t != "true"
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
  if let some p := path? then
    if isRealFilePath p then
      if let some parent := (System.FilePath.mk p).parent then
        if !parent.toString.isEmpty then IO.FS.createDirAll parent
      IO.FS.writeFile p content

private def printWithNewline (s : String) : IO Unit :=
  if s.isEmpty then pure () else if s.endsWith "\n" then IO.print s else IO.println s

private def emitPipelineOutputs (cmd : AIRLean.Native.CliArgs.ParsedCmd)
    (res : AIRLean.Native.Pipeline.PipelineResult) : IO UInt32 := do
  let showAll := cmd.hasFlag "all"
  let stdoutFmts := ((cmd.getMultiFlag "format").map splitFormatSpec).filterMap fun (fmtName, filePath?) =>
    if filePath?.isNone then some fmtName else none
  if jsonStdoutMode cmd && !stdoutFmts.isEmpty then
    IO.eprintln "airlean: cannot combine stdout --json with stdout --format (use --json=FILE or --format FMT:FILE)"
    return 2
  let jsonText := res.toJson.compress
  try
    writeOptionalFile (jsonFilePath? cmd) (jsonText ++ "\n")
    if let some p := cmd.getFlag? "report" then
      writeOptionalFile (some p) (AIRLean.Native.Pipeline.formatPipelineResult "markdown" res none showAll)
    for (fmtName, filePath?) in (cmd.getMultiFlag "format").map splitFormatSpec do
      if let some p := filePath? then
        writeOptionalFile (some p) (AIRLean.Native.Pipeline.formatPipelineResult fmtName res none showAll)
  catch e =>
    IO.eprintln s!"airlean: cannot write output file: {e}"
    return 4
  if jsonStdoutMode cmd then IO.println jsonText
  else if !stdoutFmts.isEmpty then
    for fmtName in stdoutFmts do printWithNewline (AIRLean.Native.Pipeline.formatPipelineResult fmtName res none showAll)
  else printWithNewline (AIRLean.Native.Pipeline.formatPipelineResult "text" res none showAll)
  pure res.exitCode.toUInt32

private def emitCheckResult (asJson : Bool) (jsonPath? : Option String) (code : UInt32) (j : Json) : IO UInt32 := do
  try
    writeOptionalFile jsonPath? (j.compress ++ "\n")
  catch e =>
    IO.eprintln s!"airlean: cannot write output file: {e}"
    return 4
  if asJson then emitJson j
  else match jStr? j "text" <|> jStr? j "rendered" <|> jStr? j "markdown" with
    | some txt => IO.println txt | none => emitJson j
  pure code

private def parseRequireCoverageArg (raw : Option String) : Except String (Option (Nat × Nat)) :=
  match raw with
  | none => .ok none
  | some s0 =>
    let s := s0.trimAscii.toString
    if s.endsWith "%" then
      match (s.dropEnd 1).toString.trimAscii.toString.toNat? with
      | some p => if p ≤ 100 then .ok (some (p, 100)) else .error s!"invalid --require-coverage '{s}' (> 100%)"
      | none => .error s!"invalid --require-coverage '{s}'"
    else match s.splitOn "/" with
      | [a, b] =>
        match a.trimAscii.toString.toNat?, b.trimAscii.toString.toNat? with
        | some num, some den =>
          if den > 0 && num ≤ den then .ok (some (num, den))
          else .error s!"invalid --require-coverage '{s}'"
        | _, _ => .error s!"invalid --require-coverage '{s}'"
      | _ => match s.splitOn "." with
        | [w, frac] =>
          let fracStr := frac.trimAscii.toString
          if fracStr.length > 9 then
            .error s!"invalid --require-coverage '{s}' (too many fractional digits; max 9)"
          else
            match w.trimAscii.toString.toNat?, fracStr.toNat? with
            | some wn, some fn =>
              let scale := Nat.pow 10 fracStr.length
              let num := wn * scale + fn
              if num ≤ scale then .ok (some (num, scale)) else .error s!"invalid --require-coverage '{s}' (> 1.0)"
            | _, _ => .error s!"invalid --require-coverage '{s}'"
        | _ => match s.toNat? with
          | some n =>
            if n ≤ 1 then .ok (some (n, 1))
            else if n ≤ 100 then .ok (some (n, 100))
            else .error s!"invalid --require-coverage '{s}'"
          | none => .error s!"invalid --require-coverage '{s}'"

private def parseShardArg (raw : Option String) : Except String (Option (Nat × Nat)) :=
  match raw with
  | none => .ok none
  | some s0 =>
    match s0.trimAscii.toString.splitOn "/" with
    | [a, b] =>
      match a.trimAscii.toString.toNat?, b.trimAscii.toString.toNat? with
      | some i, some n =>
        if n > 0 && i ≥ 1 && i ≤ n then .ok (some (i, n))
        else .error s!"invalid --shard '{s0}' (expected I/N with 1 <= I <= N)"
      | _, _ => .error s!"invalid --shard '{s0}' (expected I/N with 1 <= I <= N)"
    | _ => .error s!"invalid --shard '{s0}' (expected I/N with 1 <= I <= N)"

private def validateTargetProfileArg (raw : Option String) : Except String (Option String) :=
  match raw with
  | none => .ok none
  | some slug =>
    let norm := slug.trimAscii.toString.toLower
    if AIRLean.Verdict.testedProfiles.any (fun p => p.id.toLower == norm) then .ok (some slug)
    else .error s!"unknown --target-profile '{slug}'"

private def buildPipelineOpts (cmd : AIRLean.Native.CliArgs.ParsedCmd) (fmt : String)
    (suppressions : List AIRLean.Engine.FindingsCore.SuppressionRule) :
    Except String AIRLean.Native.Pipeline.PipelineOpts := do
  validateNumericFlags cmd
  let failOn ← parseFailOnArg (cmd.getFlag? "fail-on")
  let requireCoverage ← parseRequireCoverageArg (cmd.getFlag? "require-coverage")
  let shard ← parseShardArg (cmd.getFlag? "shard")
  let targetProfile ← validateTargetProfileArg (cmd.getFlag? "target-profile")
  let diffexec := cmd.hasFlag "diffexec" && !cmd.hasFlag "no-diffexec"
  if cmd.hasFlag "no-gpu" && diffexec then
    throw "cannot combine --no-gpu with --diffexec"
  let quick := cmd.hasFlag "quick"
  pure {
    gpu := !cmd.hasFlag "no-gpu", sem := !cmd.hasFlag "no-sem", symbolic := cmd.hasFlag "symbolic",
    noHazard := cmd.hasFlag "no-hazard", failOn,
    format := fmt, kernelFilter := cmd.getMultiFlag "kernel", skipKernel := cmd.getMultiFlag "skip-kernel",
    maxPerKernel := cmd.getFlagNat? "max-per-kernel" <|> (if quick then some 2 else none),
    maxTgs := if quick then 4 else 16,
    maxStepsPerThread := (cmd.getFlagNat? "max-steps").getD 100000,
    seed := (cmd.getFlagNat? "seed").getD 1,
    hostBin := cmd.getFlag? "host-bin", cadical := cmd.getFlag? "cadical",
    requireCoverage,
    strictComplete := cmd.hasFlag "strict-complete", suppressions,
    showAll := cmd.hasFlag "all", preview := cmd.hasFlag "preview",
    diffexec, diffexecMax := cmd.getFlagNat? "diffexec-max",
    repeats := (cmd.getFlagNat? "repeats").getD 3,
    workers := (cmd.getFlagNat? "workers").getD 8,
    quick,
    allowEmpty := cmd.hasFlag "allow-empty", appleAir := cmd.hasFlag "apple-air",
    shard, targetProfile,
    untrusted := cmd.hasFlag "untrusted", allowGpu := cmd.hasFlag "allow-gpu" }

private def simpleChecks : List (String × (Json → IO (UInt32 × Json))) := [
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
    if cmd.showVersion then IO.println "airlean 2.2.0"; return 0
    if cmd.showHelp then IO.println (AIRLean.Native.CliArgs.renderHelp cmd.cmdPath); return 0
    if let .error e := validateNumericFlags cmd then
      IO.eprintln s!"airlean: {e}"; return 2
    let wantJsonStdout := jsonStdoutMode cmd; let jsonOutPath? := jsonFilePath? cmd
    let firstStdoutFmt := (((cmd.getMultiFlag "format").map splitFormatSpec).find? (·.2.isNone)).elim "text" (·.1)
    let fmt := if wantJsonStdout then "json" else firstStdoutFmt
    let emit (act : IO (UInt32 × Json)) : IO UInt32 := do
      let (code, j) ← act; emitCheckResult wantJsonStdout jsonOutPath? code j
    let withOnePos (err : String) (k : String → IO UInt32) : IO UInt32 :=
      match cmd.positionals.head? with | some p => k p | none => do IO.eprintln err; pure 2
    let withTwoPos (err : String) (k : String → String → IO UInt32) : IO UInt32 :=
      match cmd.positionals with | a :: b :: _ => k a b | _ => do IO.eprintln err; pure 2
    let resolveTargetCmd (fallbackPos : List String) : IO (Except String (List String)) := do
      match cmd.getFlag? "code" with
      | some code =>
        if !cmd.passthrough.isEmpty || !fallbackPos.isEmpty then
          return .error "cannot combine -c/--code with positional or '-- <cmd>' arguments"
        match ← AIRLean.Cmd.NativeChecks.resolveNonSipPythonIO with
        | .ok py => pure (.ok [py, "-c", code])
        | .error e => pure (.error e)
      | none =>
        if !cmd.passthrough.isEmpty && !fallbackPos.isEmpty then
          pure (.error "cannot combine positional arguments with '-- <cmd>'")
        else
          pure (.ok (if !cmd.passthrough.isEmpty then cmd.passthrough else fallbackPos))
    let runAnalyze (recPath : String) (suppressions : List AIRLean.Engine.FindingsCore.SuppressionRule) : IO UInt32 := do
      let opts ← match buildPipelineOpts cmd fmt suppressions with
        | .ok o => pure o
        | .error e => IO.eprintln s!"airlean: {e}"; return 2
      let stdoutFmtCount := (((cmd.getMultiFlag "format").map splitFormatSpec).filter (·.2.isNone)).length
      if wantJsonStdout && stdoutFmtCount > 0 then
        IO.eprintln "airlean: cannot combine stdout --json with stdout --format (use --json=FILE or --format FMT:FILE)"
        return 2
      match ← AIRLean.Native.Pipeline.analyzeRecordingIO recPath opts with
      | .error e => IO.eprintln s!"airlean: tool failure: {e}"; pure 4
      | .ok res => emitPipelineOutputs cmd res
    let parseTimeoutOpt : Except String (Option Nat) :=
      match cmd.getFlag? "timeout" with
      | none => .ok none
      | some s => match s.trimAscii.toString.toNat? with
        | some n =>
          if n > 0 && n ≤ 86400 then .ok (some n)
          else .error s!"invalid --timeout '{s}' (must be in 1..86400 seconds)"
        | none => .error s!"invalid --timeout '{s}' (must be positive integer seconds)"
    match cmd.cmdPath with
    | ["demo"] =>
      let (code, text) ← AIRLean.Cmd.NativeChecks.runDemoIO; IO.println text; pure code
    | ["selftest"] =>
      let (demoCode, demoText) ← AIRLean.Cmd.NativeChecks.runDemoIO
      IO.println demoText
      if cmd.hasFlag "no-gpu" then pure demoCode
      else
        let gpuCode ← runMetalInfo (cmd.getFlag? "host-bin")
        pure (if demoCode != 0 then demoCode else gpuCode)
    | ["analyze"] | ["analyse"] =>
      withOnePos "airlean analyze: missing recording path" fun recPath => do
        match ← loadSuppressionsIO (cmd.getFlag? "suppress") with
        | .error e => IO.eprintln s!"airlean analyze: {e}"; pure 2
        | .ok sups => runAnalyze recPath sups
    | ["record"] =>
      let (outPath, restPos) := match cmd.getFlag? "out" with
        | some p => (p, cmd.positionals)
        | none => match cmd.positionals with | p :: rest => (p, rest) | [] => ("out/recordings/cli.jsonl", [])
      let timeoutSec? ← match parseTimeoutOpt with
        | .ok t => pure t | .error e => IO.eprintln s!"airlean record: {e}"; return 2
      let targetCmd ← match ← resolveTargetCmd restPos with
        | .ok c => pure c | .error e => IO.eprintln s!"airlean record: {e}"; return 2
      if targetCmd.isEmpty then IO.eprintln "airlean record: missing command (pass -- <cmd> or -c <code>)"; pure 2
      else match ← AIRLean.Native.MetalHost.runRecord outPath none targetCmd (cmd.getFlag? "host-bin")
            (cmd.hasFlag "quiet") (cmd.hasFlag "no-snapshot") timeoutSec? with
        | .ok j =>
          if jBool j "ok" then
            match ← AIRLean.Cmd.NativeChecks.readTextFile outPath with
            | .error e =>
              IO.eprintln s!"airlean record: cannot read recording '{outPath}': {e}"
              emitJson (AIRLean.Cmd.NativeChecks.withFields j [("ok", .bool false), ("error", .str e)])
              pure 4
            | .ok txt =>
              let dispCount := (AIRLean.Rec.Info.parseDispatchesJsonl txt).length
              if dispCount == 0 && !cmd.hasFlag "allow-empty" then
                IO.eprintln s!"airlean record: no compute dispatches recorded into '{outPath}' (pass --allow-empty to accept)"
                emitJson (AIRLean.Cmd.NativeChecks.withFields j [("ok", .bool false), ("dispatches", .num 0)])
                pure 3
              else
                emitJson (AIRLean.Cmd.NativeChecks.withFields j [("dispatches", .num dispCount)])
                pure 0
          else IO.eprintln s!"airlean record: {jStr j "error" "recording failed"}"; pure 4
        | .error e => IO.eprintln s!"airlean record: {e}"; pure 4
    | ["check"] =>
      let timeoutSec? ← match parseTimeoutOpt with
        | .ok t => pure t | .error e => IO.eprintln s!"airlean check: {e}"; return 2
      let targetCmd ← match ← resolveTargetCmd cmd.positionals with
        | .ok c => pure c | .error e => IO.eprintln s!"airlean check: {e}"; return 2
      if targetCmd.isEmpty then IO.eprintln "airlean check: missing command (pass -- <cmd> or -c <code>)"; pure 2
      else match ← loadSuppressionsIO (cmd.getFlag? "suppress") with
        | .error e => IO.eprintln s!"airlean check: {e}"; pure 2
        | .ok sups =>
          let keep := cmd.hasFlag "keep"
          let (outPath, tmpDir?) ← match cmd.getFlag? "out" with
            | some p => pure (p, none)
            | none =>
              let td ← IO.FS.createTempDir
              pure ((td / "check.jsonl").toString, some td)
          try
            match ← AIRLean.Native.MetalHost.runRecord outPath none targetCmd (cmd.getFlag? "host-bin")
                (cmd.hasFlag "quiet") (cmd.hasFlag "no-snapshot") timeoutSec? with
            | .error e => IO.eprintln s!"airlean check: {e}"; pure 4
            | .ok j => if jBool j "ok" then runAnalyze outPath sups
                       else IO.eprintln s!"airlean check: {jStr j "error" "recording failed"}"; pure 4
          finally
            if !keep then
              if let some td := tmpDir? then try IO.FS.removeDirAll td catch _ => pure ()
    | ["kernel"] =>
      withOnePos "airlean kernel: missing .metal or .metallib path" fun path => do
        let g ← match parseGridArgStrict "--grid" (cmd.getFlag? "grid") [64, 1, 1] with
          | .ok xs => pure xs | .error e => IO.eprintln s!"airlean kernel: {e}"; return 2
        let tg ← match parseGridArgStrict "--threadgroup" (cmd.getFlag? "threadgroup") [64, 1, 1] with
          | .ok xs => pure xs | .error e => IO.eprintln s!"airlean kernel: {e}"; return 2
        emit (AIRLean.Cmd.NativeChecks.runKernelIO path (cmd.getFlag? "kernel") g tg (parsedFlagsToJson cmd))
    | ["metallib-audit"] =>
      withOnePos "airlean metallib-audit: missing .metallib path" fun path =>
        emit (AIRLean.Cmd.NativeChecks.runMetallibAuditIO path (cmd.getFlag? "kernel") (cmd.hasFlag "no-lints") (cmd.getMultiFlag "kind"))
    | ["diff"] =>
      withTwoPos "airlean diff: requires <old.json> <new.json>" fun oldPath newPath =>
        emit (AIRLean.Cmd.NativeChecks.runDiffIO oldPath newPath (parsedFlagsToJson cmd))
    | ["rec", sub] =>
      let baseReq := withFields (parsedFlagsToJson cmd) [("include_sidecars", .bool true)]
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
      if cmd.positionals.isEmpty then IO.eprintln "airlean verify: missing certificate path"; pure 2
      else do
        let rankExit (e : UInt32) : Nat := match e with | 1 => 4 | 4 => 3 | 3 => 2 | 2 => 1 | _ => 0
        let mut worstCode : UInt32 := 0
        let mut results : Array Json := #[]
        for certPath in cmd.positionals do
          let (code, res) ← AIRLean.Cmd.NativeChecks.runVerifyCertIO certPath (cmd.getFlag? "recording") (parsedFlagsToJson cmd)
          if rankExit code > rankExit worstCode then worstCode := code
          results := results.push (withFields res [("cert", .str certPath)])
        if cmd.positionals.length == 1 then
          emitCheckResult wantJsonStdout jsonOutPath? worstCode results[0]!
        else
          emitCheckResult wantJsonStdout jsonOutPath? worstCode
            (Json.mkObj [("ok", .bool (worstCode == 0)), ("exit_code", .num worstCode.toNat), ("results", .arr results)])
    | ["lint-report"] | ["report-lint"] =>
      withTwoPos "airlean lint-report: requires <findings.json> <report.md>" runReportLint
    | ["metal-info"] => runMetalInfo (cmd.getFlag? "host-bin") jsonOutPath?
    | ["stream"] =>
      match buildPipelineOpts cmd fmt [] with
      | .error e => IO.eprintln s!"airlean stream: {e}"; pure 2
      | .ok pipeOpts => emit (AIRLean.Cmd.NativeChecks.runStreamIO (parsedFlagsToJson cmd) (some pipeOpts))
    | [name] =>
      match simpleChecks.lookup name with
      | some handler => emit (handler (parsedFlagsToJson cmd))
      | none => IO.println (AIRLean.Native.CliArgs.renderHelp cmd.cmdPath); pure 0
    | _ => IO.println (AIRLean.Native.CliArgs.renderHelp cmd.cmdPath); pure 0

end AIRLean.Cmd.NativeCli
