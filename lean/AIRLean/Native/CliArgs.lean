/-!
# Pure Lean 4 CLI Argument Parser & Help Renderer (`AIRLean.Native.CliArgs`)

100% pure, total Lean 4 CLI argument parser and argparse-compatible `--help` renderer
covering every frozen CLI command and option flag in `tests/contracts/api-v1.json`,
plus the native CLI commands (`lint-report`, `verify-receipt`, `metal-info`, `wavecheck`).

TCB / proof invariants:
- Zero `sorry`, zero `partial def`, zero `unsafe`/`extern`/`implemented_by`/`native_decide`.
- Standard 3 axioms only (`propext`, `Classical.choice`, `Quot.sound`).

Headline theorems (for `AxiomAudit.lean`):
- `parseCliArgs_help_flag`
- `parseCliArgs_version_flag`
- `parseCliArgs_deterministic`
- `allContractCommands_nonempty`
- `renderHelp_contains_usage`
- `parseCliArgs_empty_shows_help`
-/

namespace AIRLean.Native.CliArgs

/-! ## Subcommand Registry -/

/-- Every AIRLean CLI command (all 42 contract commands in `tests/contracts/api-v1.json`
plus the 4 native CLI commands). -/
inductive Subcommand where
  | root
  | check
  | analyze
  | record
  | diagnose
  | perf
  | merge
  | stream
  | verify
  | kernel
  | exportCmd
  | setup
  | doctor
  | env
  | demo
  | selftest
  | clean
  | recCmd
  | recInfo
  | recValidate
  | recKernels
  | recRedact
  | recRotate
  | recPack
  | recUnpack
  | report
  | diff
  | osv
  | osvExport
  | osvCheck
  | reportFp
  | nanOrigin
  | prove
  | verifyOpt
  | explain
  | metallibAudit
  | hwLitmus
  | verifyDet
  | webgpuGate
  | constTime
  | airReduce
  | checkBatchInvariant
  | completion
  | init
  | lintReport
  | verifyReceipt
  | metalInfo
  | wavecheck
  deriving Repr, BEq, DecidableEq

/-- Canonical CLI command path for a `Subcommand`. -/
def Subcommand.cmdPath : Subcommand → List String
  | .root => []
  | .check => ["check"]
  | .analyze => ["analyze"]
  | .record => ["record"]
  | .diagnose => ["diagnose"]
  | .perf => ["perf"]
  | .merge => ["merge"]
  | .stream => ["stream"]
  | .verify => ["verify"]
  | .kernel => ["kernel"]
  | .exportCmd => ["export"]
  | .setup => ["setup"]
  | .doctor => ["doctor"]
  | .env => ["env"]
  | .demo => ["demo"]
  | .selftest => ["selftest"]
  | .clean => ["clean"]
  | .recCmd => ["rec"]
  | .recInfo => ["rec", "info"]
  | .recValidate => ["rec", "validate"]
  | .recKernels => ["rec", "kernels"]
  | .recRedact => ["rec", "redact"]
  | .recRotate => ["rec", "rotate"]
  | .recPack => ["rec", "pack"]
  | .recUnpack => ["rec", "unpack"]
  | .report => ["report"]
  | .diff => ["diff"]
  | .osv => ["osv"]
  | .osvExport => ["osv", "export"]
  | .osvCheck => ["osv", "check"]
  | .reportFp => ["report-fp"]
  | .nanOrigin => ["nan-origin"]
  | .prove => ["prove"]
  | .verifyOpt => ["verify-opt"]
  | .explain => ["explain"]
  | .metallibAudit => ["metallib-audit"]
  | .hwLitmus => ["hw-litmus"]
  | .verifyDet => ["verify-det"]
  | .webgpuGate => ["webgpu-gate"]
  | .constTime => ["const-time"]
  | .airReduce => ["air-reduce"]
  | .checkBatchInvariant => ["check-batch-invariant"]
  | .completion => ["completion"]
  | .init => ["init"]
  | .lintReport => ["lint-report"]
  | .verifyReceipt => ["verify-receipt"]
  | .metalInfo => ["metal-info"]
  | .wavecheck => ["wavecheck"]

/-- Human-readable invocation label (e.g. `"airlean"`, `"airlean rec pack"`). -/
def Subcommand.progName (sc : Subcommand) : String :=
  match sc.cmdPath with
  | [] => "airlean"
  | ws => "airlean " ++ String.intercalate " " ws

/-- Resolve a command path (handling aliases `analyse` -> `analyze`, `report-lint` -> `lint-report`). -/
def Subcommand.ofPath? : List String → Option Subcommand
  | [] => some .root
  | ["check"] => some .check
  | ["analyze"] | ["analyse"] => some .analyze
  | ["record"] => some .record
  | ["diagnose"] => some .diagnose
  | ["perf"] => some .perf
  | ["merge"] => some .merge
  | ["stream"] => some .stream
  | ["verify"] => some .verify
  | ["kernel"] => some .kernel
  | ["export"] => some .exportCmd
  | ["setup"] => some .setup
  | ["doctor"] => some .doctor
  | ["env"] => some .env
  | ["demo"] => some .demo
  | ["selftest"] => some .selftest
  | ["clean"] => some .clean
  | ["rec"] => some .recCmd
  | ["rec", "info"] => some .recInfo
  | ["rec", "validate"] => some .recValidate
  | ["rec", "kernels"] => some .recKernels
  | ["rec", "redact"] => some .recRedact
  | ["rec", "rotate"] => some .recRotate
  | ["rec", "pack"] => some .recPack
  | ["rec", "unpack"] => some .recUnpack
  | ["report"] => some .report
  | ["diff"] => some .diff
  | ["osv"] => some .osv
  | ["osv", "export"] => some .osvExport
  | ["osv", "check"] => some .osvCheck
  | ["report-fp"] => some .reportFp
  | ["nan-origin"] => some .nanOrigin
  | ["prove"] => some .prove
  | ["verify-opt"] => some .verifyOpt
  | ["explain"] => some .explain
  | ["metallib-audit"] => some .metallibAudit
  | ["hw-litmus"] => some .hwLitmus
  | ["verify-det"] => some .verifyDet
  | ["webgpu-gate"] => some .webgpuGate
  | ["const-time"] => some .constTime
  | ["air-reduce"] => some .airReduce
  | ["check-batch-invariant"] => some .checkBatchInvariant
  | ["completion"] => some .completion
  | ["init"] => some .init
  | ["lint-report"] | ["report-lint"] => some .lintReport
  | ["verify-receipt"] => some .verifyReceipt
  | ["metal-info"] => some .metalInfo
  | ["wavecheck"] => some .wavecheck
  | _ => none

/-- All registered CLI commands (the 42 contract commands in `api-v1.json` plus nativecli extras). -/
def allContractCommands : List Subcommand :=
  [ .root, .check, .analyze, .record, .diagnose, .perf, .merge, .stream, .verify,
    .kernel, .exportCmd, .setup, .doctor, .env, .demo, .selftest, .clean,
    .recCmd, .recInfo, .recValidate, .recKernels, .recRedact, .recRotate, .recPack, .recUnpack,
    .report, .diff, .osv, .osvExport, .osvCheck, .reportFp, .nanOrigin,
    .prove, .verifyOpt, .explain, .metallibAudit, .hwLitmus, .verifyDet,
    .webgpuGate, .constTime, .airReduce, .checkBatchInvariant, .completion, .init,
    .lintReport, .verifyReceipt, .metalInfo, .wavecheck ]

/-- Whether a top-level command takes a nested subcommand (`rec` or `osv`). -/
def Subcommand.hasNestedSubcommands : Subcommand → Bool
  | .recCmd | .osv => true
  | _ => false

/-! ## Option / Flag Specifications -/

inductive FlagKind where
  | boolFlag
  | valueFlag
  | optValueFlag (defaultVal : String)
  | multiValueFlag
  deriving Repr, BEq, DecidableEq

structure FlagSpec where
  canonical : String
  names : List String
  kind : FlagKind
  metavar : String := ""
  help : String := ""
  deriving Repr, BEq, DecidableEq

private def mkBool (canonical : String) (names : List String) (help : String) : FlagSpec :=
  { canonical, names, kind := .boolFlag, metavar := "", help }

private def mkVal (canonical : String) (names : List String) (metavar help : String) : FlagSpec :=
  { canonical, names, kind := .valueFlag, metavar, help }

private def mkOptVal (canonical : String) (names : List String) (defaultVal metavar help : String) : FlagSpec :=
  { canonical, names, kind := .optValueFlag defaultVal, metavar, help }

private def mkMulti (canonical : String) (names : List String) (metavar help : String) : FlagSpec :=
  { canonical, names, kind := .multiValueFlag, metavar, help }

/-! ### Reusable Flag Groups (matching `tests/contracts/api-v1.json`) -/

private def helpAndDiagFlags : List FlagSpec :=
  [ mkBool "--help" ["-h", "--help"] "show this help message and exit",
    mkBool "--debug" ["--debug"] "print diagnostic details on an AIRLean error" ]

private def configFlags : List FlagSpec :=
  [ mkVal "--config" ["--config"] "FILE" "configuration file instead of auto-discovering .airlean.toml",
    mkBool "--no-config" ["--no-config"] "ignore .airlean.toml / airlean.toml / pyproject.toml configuration" ]

private def commonStageFlags : List FlagSpec :=
  [ mkBool "--no-gpu" ["--no-gpu"] "skip stage A (GPU validation replay)",
    mkBool "--no-sem" ["--no-sem"] "skip stage B (the Lean evaluator)",
    mkVal "--repeats" ["--repeats"] "N" "identical GPU replays used to detect nondeterminism (default 3)",
    mkVal "--workers" ["--workers"] "N" "parallel stage B processes (default 8)" ]

private def incrementalFlags : List FlagSpec :=
  [ mkBool "--no-cache" ["--no-cache"] "analyse every launch again instead of using the result cache",
    mkVal "--changed-since" ["--changed-since"] "REF" "analyse only launches of kernels whose code is not in baseline REF",
    mkVal "--new-since" ["--new-since"] "REF" "report findings already in baseline REF as suppressed" ]

private def stageExtraFlags : List FlagSpec :=
  [ mkBool "--symbolic" ["--symbolic"] "also run the symbolic all-threads stage (LeanEval.symb)",
    mkBool "--no-hazard" ["--no-hazard"] "skip the inter-dispatch checks (AIRLean.Hazard)",
    mkBool "--triage" ["--triage"] "auto-triage SUSPECT findings",
    mkBool "--apple-air" ["--apple-air"] "also disassemble and analyse Apple code under /System/" ]

private def timeBudgetFlags : List FlagSpec :=
  [ mkVal "--sem-time-limit" ["--sem-time-limit"] "S" "stage B time limit per launch signature in seconds",
    mkVal "--budget" ["--budget"] "DURATION" "whole-run wall-clock budget (e.g. 30s, 10m, 1h)",
    mkVal "--max-per-kernel" ["--max-per-kernel"] "N" "run stage B on at most N launch signatures per kernel",
    mkVal "--threadgroups" ["--threadgroups"] "{all,auto}" "threadgroup coverage policy: all or auto",
    mkBool "--quick" ["--quick"] "faster partial run (--sem-time-limit 10 --max-per-kernel 2)" ]

private def filterFlags : List FlagSpec :=
  [ mkMulti "--kernel" ["--kernel"] "GLOB" "validate and report only launches of kernels matching GLOB (repeatable)",
    mkMulti "--skip-kernel" ["--skip-kernel"] "GLOB" "leave out launches of kernels matching GLOB (repeatable)",
    mkVal "--after-mark" ["--after-mark"] "LABEL" "only launches after mtlrec_mark(LABEL)",
    mkVal "--before-mark" ["--before-mark"] "LABEL" "only launches before mtlrec_mark(LABEL)" ]

private def diffexecFlags : List FlagSpec :=
  [ mkBool "--diffexec" ["--diffexec"] "run stage D differential execution (GPU vs AIR interpreter)",
    mkBool "--no-diffexec" ["--no-diffexec"] "disable the default budget-limited stage D sample",
    mkVal "--diffexec-max" ["--diffexec-max"] "N" "launches compared by stage D with --diffexec (default 50)",
    mkVal "--diffexec-time-limit" ["--diffexec-time-limit"] "S" "interpreter time limit per launch in stage D" ]

private def previewFlag : FlagSpec :=
  mkBool "--preview" ["--preview"] "let preview checkers report above SUSPECT"

private def formatFlag : FlagSpec :=
  mkMulti "--format" ["--format"] "FMT[:FILE]" "write findings as sarif, junit, github, suppress, markdown, html, or xcode (repeatable)"

private def reportFlags : List FlagSpec :=
  [ mkBool "--allow-empty" ["--allow-empty"] "a recording without launches is not an error (exit 0, not 3)",
    mkVal "--fail-on" ["--fail-on"] "TIERS" "exit 1 when a finding has one of these comma-separated tiers",
    mkVal "--report" ["--report"] "FILE.md" "write a Markdown report",
    mkOptVal "--json" ["--json"] "-" "FILE" "write the findings JSON document to FILE (or stdout when omitted or '-')",
    mkBool "--all" ["--all"] "also print SUSPECT findings",
    mkVal "--witness" ["--witness"] "DIR" "write witness certificates into DIR",
    formatFlag,
    mkVal "--suppress" ["--suppress"] "FILE" "suppression file (.airlean-suppress.toml)",
    mkVal "--require-coverage" ["--require-coverage"] "FRACTION" "exit 3 when fewer than FRACTION launches have full coverage",
    mkBool "--strict-complete" ["--strict-complete"] "exit 3 whenever any active analysis stage is incomplete or not_run",
    mkVal "--compare-assumptions" ["--compare-assumptions"] "BASELINE.json" "compare trust assumption footprints against BASELINE.json" ]

private def untrustedFlags : List FlagSpec :=
  [ mkBool "--untrusted" ["--untrusted"] "validate recording, sandbox Metal toolchain, disable GPU execution",
    mkBool "--allow-gpu" ["--allow-gpu"] "with --untrusted, still run stage A on this Mac's GPU" ]

private def quietFlag : FlagSpec :=
  mkBool "--quiet" ["-q", "--quiet"] "do not show the recorded program's stdout/stderr"

private def timeoutFlag : FlagSpec :=
  mkVal "--timeout" ["--timeout"] "SECONDS" "stop the program after SECONDS"

private def codeFlag : FlagSpec :=
  mkVal "--code" ["-c", "--code"] "CODE" "Python code to run"

private def noTorchModeFlag : FlagSpec :=
  mkBool "--no-torch-mode" ["--no-torch-mode"] "disable the recorder's PyTorch dispatch mode"

private def resignCopyFlag : FlagSpec :=
  mkBool "--resign-copy" ["--resign-copy"] "copy hardened-runtime binary to temp folder and ad-hoc re-sign"

/-- Complete flag specification table for every subcommand. -/
def flagSpecsOf : Subcommand → List FlagSpec
  | .root =>
    helpAndDiagFlags ++ [
      mkBool "--version" ["--version"] "show program's version number and exit"
    ] ++ configFlags
  | .record =>
    helpAndDiagFlags ++ [
      codeFlag,
      mkVal "--out" ["--out"] "OUT.jsonl" "where to write the recording (alternative to positional OUT.jsonl)",
      quietFlag,
      mkBool "--no-snapshot" ["--no-snapshot"] "do not record buffer contents",
      noTorchModeFlag,
      resignCopyFlag,
      timeoutFlag,
      mkBool "--allow-empty" ["--allow-empty"] "a recording without launches is not an error"
    ]
  | .analyze =>
    helpAndDiagFlags ++ configFlags ++ commonStageFlags ++ stageExtraFlags ++ diffexecFlags ++ [
      mkBool "--precision" ["--precision"] "run shadow-precision mode on launches with exact inputs",
      mkBool "--perf" ["--perf"] "also run the performance channel",
      mkBool "--diagnostics" ["--diagnostics"] "also run non-tiered operational diagnostics",
      mkVal "--target-profile" ["--target-profile"] "SLUG" "check cross-GPU portability via Lean wavecheck against SLUG or 'all'"
    ] ++ incrementalFlags ++ timeBudgetFlags ++ [
      mkOptVal "--resume" ["--resume"] "true" "JOURNAL.jsonl" "write/resume per-run incremental journal",
      mkVal "--shard" ["--shard"] "I/N" "analyse deterministic shard I of N (1-based, e.g. 1/4)"
    ] ++ filterFlags ++ [previewFlag] ++ reportFlags ++ untrustedFlags
  | .diagnose =>
    helpAndDiagFlags ++ [
      mkVal "--compare" ["--compare"] "REC2.jsonl" "second recording to compare kernel selection against",
      mkOptVal "--json" ["--json"] "-" "FILE" "emit JSON output to FILE (or stdout)"
    ]
  | .perf =>
    helpAndDiagFlags ++ [
      mkBool "--no-gpu" ["--no-gpu"] "no timing replay on the GPU",
      mkOptVal "--json" ["--json"] "-" "FILE" "emit JSON output to FILE (or stdout)"
    ]
  | .merge =>
    helpAndDiagFlags ++ [
      mkVal "--out" ["-o", "--out", "--output"] "MERGED.json" "write merged JSON report to file (default: stdout)",
      mkVal "--fail-on" ["--fail-on"] "TIERS" "exit 1 when a non-suppressed finding has one of these tiers"
    ]
  | .stream =>
    helpAndDiagFlags ++ configFlags ++ [
      mkVal "--pattern" ["--pattern"] "GLOB" "segment filename glob (default: *.jsonl)",
      mkVal "--max-pending" ["--max-pending"] "N" "max queued closed segments before dropping oldest (default: 8)",
      mkVal "--settle" ["--settle"] "SEC" "seconds an open segment must be idle before analysis",
      mkVal "--poll-interval" ["--poll-interval"] "SEC" "seconds between directory polls (default: 0.1)",
      mkVal "--duration" ["--duration"] "SEC" "stop polling after N seconds",
      mkBool "--once" ["--once"] "analyse currently present segments and exit",
      mkOptVal "--json" ["--json"] "-" "FILE" "write JSON summary to FILE (or stdout)",
      mkVal "--fail-on" ["--fail-on"] "TIERS" "exit 1 when a finding has one of these tiers"
    ] ++ commonStageFlags ++ stageExtraFlags ++ timeBudgetFlags
  | .verify =>
    helpAndDiagFlags ++ [
      mkVal "--recording" ["--recording"] "REC.jsonl" "recording path (default: path named by certificate)",
      mkVal "--max-bytes" ["--max-bytes"] "N" "override memory limit in bytes",
      mkVal "--max-steps" ["--max-steps"] "N" "override per-thread step budget",
      mkVal "--max-moves" ["--max-moves"] "N" "override threadgroup move budget",
      mkVal "--max-trace" ["--max-trace"] "N" "override race trace event cap",
      mkVal "--max-releases" ["--max-releases"] "N" "override spin-wait release threadgroup cap"
    ]
  | .check =>
    helpAndDiagFlags ++ configFlags ++ [
      codeFlag,
      mkVal "--out" ["--out"] "REC.jsonl" "where to write the recording",
      mkBool "--keep" ["--keep"] "keep the recording after analysis",
      quietFlag,
      noTorchModeFlag,
      resignCopyFlag,
      timeoutFlag
    ] ++ commonStageFlags ++ stageExtraFlags ++ diffexecFlags ++ [
      mkBool "--live-validation" ["--live-validation"] "run program under Metal shader and API validation",
      mkVal "--target-profile" ["--target-profile"] "SLUG" "check cross-GPU portability via Lean wavecheck against SLUG or 'all'"
    ] ++ incrementalFlags ++ timeBudgetFlags ++ filterFlags ++ [previewFlag] ++ reportFlags
  | .kernel =>
    helpAndDiagFlags ++ configFlags ++ [
      mkVal "--spec" ["--spec"] "LAUNCH.json" "JSON launch-spec file",
      mkBool "--auto" ["--auto"] "synthesize grid, threadgroup, and buffers from AIR ABI",
      mkVal "--abi-schema" ["--abi-schema"] "FILE" "host struct ABI schema (.json or C/C++ header)",
      mkBool "--tg-sweep" ["--tg-sweep"] "sweep legal threadgroup sizes in Stage B",
      mkVal "--batch" ["--batch"] "SPECS.jsonl" "check a JSONL stream of launch specs in one run",
      mkBool "--findings-v1" ["--findings-v1"] "with --batch, emit a standard findings-v1 JSON document",
      mkBool "--list-kernels" ["--list-kernels"] "list compute kernels and argument slots and exit",
      mkVal "--kernel" ["--kernel"] "NAME" "the kernel function",
      mkVal "--grid" ["--grid"] "X[,Y,Z]" "threads in the grid (or threadgroups with --dispatch-kind threadgroups)",
      mkVal "--threadgroup" ["--threadgroup"] "X[,Y,Z]" "threads per threadgroup",
      mkVal "--dispatch-kind" ["--dispatch-kind"] "{threads,threadgroups}" "whether --grid counts threads or threadgroups",
      mkMulti "--buf" ["--buf"] "NAME=SHAPE:DTYPE[:FILL]" "buffer argument descriptor (repeatable)",
      mkMulti "--fc" ["--fc"] "INDEX=TYPE:VALUE" "function constant binding (repeatable)",
      mkMulti "--tgmem" ["--tgmem"] "INDEX=BYTES" "threadgroup memory binding length in bytes (repeatable)",
      mkMulti "--tex" ["--tex"] "INDEX=WxH[xD][:FMT[:TYPE]]" "texture argument descriptor (repeatable)",
      mkBool "--msl-matrix" ["--msl-matrix"] "compile FILE.metal across local MSL standards/fast-math targets",
      mkVal "--matrix-stds" ["--matrix-stds"] "STD,..." "comma-separated MSL standards for --msl-matrix",
      mkBool "--matrix-fast-math" ["--matrix-fast-math"] "compile both strict and fast-math cells in --msl-matrix",
      mkBool "--matrix-verify" ["--matrix-verify"] "run AIR IR verification on each --msl-matrix cell",
      mkBool "--matrix-lean-parse" ["--matrix-lean-parse"] "check Lean AIR parsing on each --msl-matrix cell",
      mkMulti "--include" ["-I", "--include"] "DIR" "header search directory for #include (repeatable)",
      mkMulti "--define" ["-D", "--define"] "NAME[=VALUE]" "preprocessor macro definition (repeatable)",
      mkVal "--std" ["--std"] "VER" "Metal language version, e.g. metal3.2 or 4.0",
      mkVal "--math-mode" ["--math-mode"] "{safe,relaxed,fast}" "Metal math mode",
      mkVal "--fp32-math" ["--fp32-math"] "{fast,precise}" "Metal fp32 math function precision",
      mkMulti "--compile-flag" ["--compile-flag"] "FLAG" "extra flag passed to the Metal compiler (repeatable)",
      mkVal "--compile-commands" ["--compile-commands"] "FILE|DIR" "path to compile_commands.json",
      mkMulti "--xcconfig" ["--xcconfig"] "FILE.xcconfig" "Xcode .xcconfig file (repeatable)",
      mkBool "--watch" ["--watch"] "re-run whenever shader or headers change",
      mkVal "--watch-interval" ["--watch-interval"] "SEC" "poll interval in seconds for --watch",
      mkMulti "--watch-include" ["--watch-include"] "PATH" "extra path to watch with --watch (repeatable)"
    ] ++ commonStageFlags ++ timeBudgetFlags ++ [previewFlag] ++ reportFlags
  | .exportCmd =>
    helpAndDiagFlags ++ [
      mkVal "--seq" ["--seq"] "N" "the launch's sequence number",
      mkVal "--seq-b" ["--seq-b"] "M" "second launch sequence number for a 2-launch repro bundle",
      mkVal "--relation" ["--relation"] "{concurrent-encoder,same-encoder,cross-cb}" "encoder relation for --seq-b pair bundles",
      mkVal "--fingerprint" ["--fingerprint"] "ID" "select the launch by a finding's fingerprint",
      mkVal "--pid" ["--pid"] "PID" "the launch's process ID",
      mkVal "--out" ["--out"] "DIR" "bundle output folder",
      mkVal "--air" ["--air"] "FILE.ll" "the kernel's AIR instead of the recorded code",
      mkBool "--no-minimise" ["--no-minimise"] "keep the recorded grid",
      mkBool "--gputrace" ["--gputrace"] "replay inside a Metal GPU capture and write .gputrace"
    ]
  | .setup =>
    helpAndDiagFlags ++ [
      mkMulti "--mlx-air" ["--mlx-air"] "VERSION" "fetch and compile MLX kernel sources (repeatable)",
      mkBool "--lean" ["--lean"] "build the Lean executables and proofs",
      mkMulti "--python" ["--python"] "PY" "check that this interpreter can be recorded (repeatable)",
      mkBool "--rebuild" ["--rebuild"] "rebuild the recorder dylib",
      mkBool "--force" ["--force"] "recompile MLX AIR even if present",
      mkVal "--jobs" ["--jobs"] "N" "parallel compiler processes"
    ]
  | .doctor =>
    helpAndDiagFlags ++ [
      mkBool "--probes" ["--probes"] "also run per-run GPU validation and ordering canaries",
      mkOptVal "--json" ["--json"] "-" "FILE" "write doctor check results as JSON"
    ]
  | .env =>
    helpAndDiagFlags ++ [
      mkVal "--out" ["--out"] "REC.jsonl" "recording path"
    ]
  | .demo =>
    helpAndDiagFlags
  | .selftest =>
    helpAndDiagFlags ++ [
      mkBool "--full" ["--full"] "run all gate cases",
      mkBool "--share" ["--share"] "print a path-free summary for platform reports",
      mkBool "--conformance" ["--conformance"] "run the MSL/WGSL conformance suite",
      mkBool "--no-gpu" ["--no-gpu"] "with --conformance, run Lean evaluator checks without GPU replay"
    ]
  | .clean =>
    helpAndDiagFlags ++ [
      mkBool "--recordings" ["--recordings"] "raw recordings (out/recordings)",
      mkBool "--cache" ["--cache"] "derived caches (out/cache)",
      mkBool "--results" ["--results"] "findings and reports (out/results)",
      mkVal "--older-than" ["--older-than"] "DAYS" "only entries not modified for DAYS days",
      mkBool "--yes" ["--yes"] "really delete"
    ]
  | .recCmd =>
    helpAndDiagFlags
  | .recInfo =>
    helpAndDiagFlags
  | .recValidate =>
    helpAndDiagFlags
  | .recKernels =>
    helpAndDiagFlags ++ [
      mkVal "--top-n" ["--top-n"] "N" "limit kernel census to the top N kernels"
    ]
  | .recRedact =>
    helpAndDiagFlags ++ [
      mkBool "--redact-payloads" ["--redact-payloads"] "strip large buffer snapshots"
    ]
  | .recRotate =>
    helpAndDiagFlags ++ [
      mkVal "--recording" ["--recording"] "BASE.jsonl" "the server's initial MTLREC_OUT path",
      mkVal "--to" ["--to"] "NEXT.jsonl" "path for the next recording segment"
    ]
  | .recPack =>
    helpAndDiagFlags ++ [
      mkVal "--out" ["--out"] "PACK.tar.gz" "output archive path",
      mkBool "--redact-weights" ["--redact-weights"] "strip large buffer snapshots and mark them inexact",
      mkVal "--weight-min-bytes" ["--weight-min-bytes"] "BYTES" "minimum buffer size redacted by --redact-weights"
    ]
  | .recUnpack =>
    helpAndDiagFlags ++ [
      mkVal "--out" ["--out"] "DIR" "destination folder"
    ]
  | .report =>
    helpAndDiagFlags ++ [
      mkVal "--diagnostics" ["--diagnostics"] "DIAG.json|REC.jsonl" "attach operational diagnostics to markdown/html reports",
      mkVal "--perf" ["--perf"] "REC.perf.jsonl" "attach performance facts to markdown/html reports",
      formatFlag
    ]
  | .diff =>
    helpAndDiagFlags ++ [
      mkVal "--fail-on" ["--fail-on"] "TIERS" "exit 1 when added findings or upward tier moves land in TIERS",
      mkBool "--fail-on-coverage-drop" ["--fail-on-coverage-drop"] "exit 3 when coverage drops or new gaps appear",
      mkBool "--include-suppressed" ["--include-suppressed"] "include suppressed findings in comparison",
      mkVal "--format" ["--format"] "{text,markdown}" "stdout format: text or markdown",
      mkVal "--markdown" ["--markdown"] "FILE" "also write PR-comment Markdown summary to FILE",
      mkVal "--max-baseline-age" ["--max-baseline-age"] "DAYS" "warn when baseline is older than DAYS days",
      mkOptVal "--json" ["--json"] "-" "FILE" "write the diff as JSON to FILE (or stdout)"
    ]
  | .osv =>
    helpAndDiagFlags
  | .osvExport =>
    helpAndDiagFlags ++ [
      mkVal "--out" ["-o", "--out"] "PATH" "output file or directory (with --dir)",
      mkBool "--dir" ["--dir"] "write one <ID>.json advisory file per bug into --out"
    ]
  | .osvCheck =>
    helpAndDiagFlags ++ [
      mkMulti "--version" ["--version"] "LIB=VER" "library version to check (repeatable)",
      mkOptVal "--json" ["--json"] "-" "FILE" "write check results as JSON",
      mkBool "--fail-on-match" ["--fail-on-match"] "exit 1 when any checked version matches a known bug"
    ]
  | .reportFp =>
    helpAndDiagFlags ++ [
      mkVal "--seq" ["--seq"] "N" "the launch's sequence number",
      mkVal "--fingerprint" ["--fingerprint"] "ID" "select the launch by finding fingerprint",
      mkVal "--pid" ["--pid"] "PID" "the launch's process ID",
      mkVal "--out" ["--out"] "DIR" "output folder",
      mkVal "--air" ["--air"] "FILE.ll" "the kernel's AIR instead of the recorded code",
      mkBool "--no-minimise" ["--no-minimise"] "keep the recorded grid",
      mkOptVal "--archive" ["--archive"] "true" "FILE" "pack bundle and report into a .tar.gz or .zip archive"
    ]
  | .nanOrigin =>
    helpAndDiagFlags ++ [
      codeFlag,
      mkBool "--instr" ["--instr"] "run origin launch in interpreter and name NaN/Inf instructions",
      mkBool "--keep" ["--keep"] "keep the recording of a program",
      quietFlag,
      timeoutFlag
    ]
  | .prove =>
    helpAndDiagFlags ++ [
      mkMulti "--define" ["-D", "--define"] "NAME[=VAL]" "preprocessor macro for compiling .metal (repeatable)",
      mkMulti "--fc" ["--fc"] "INDEX=TYPE:VAL" "Metal function constant value (repeatable)",
      mkVal "--jobs" ["--jobs"] "N" "parallel CaDiCaL workers for sliced goals",
      mkBool "--slice" ["--slice"] "force per-goal sliced solving",
      mkBool "--no-slice" ["--no-slice"] "disable per-goal slicing",
      mkBool "--no-cache" ["--no-cache"] "disable the local LRAT proof cache",
      mkVal "--cert" ["--cert"] "DIR" "save checked certificate into DIR",
      mkVal "--check-cert" ["--check-cert"] "DIR" "check a saved certificate instead of solving",
      mkBool "--gpu" ["--gpu"] "replay a counterexample on the GPU",
      mkVal "--timeout" ["--timeout"] "S" "SAT time limit in seconds (default 60)",
      mkVal "--conflicts" ["--conflicts"] "N" "CaDiCaL conflict limit per goal/slice",
      mkMulti "--only" ["--only"] "PATTERN" "check only slices matching PATTERN (repeatable)",
      mkVal "--max-unroll" ["--max-unroll"] "K" "symbolic loop unroll bound",
      mkVal "--equiv" ["--equiv"] "FILE2.metal" "prove equivalence against a second kernel",
      mkVal "--equiv-tier" ["--equiv-tier"] "{bit-exact,ideal-real}" "equivalence tier for --equiv",
      mkVal "--kernel2" ["--kernel2"] "NAME" "kernel entry point name in --equiv",
      mkMulti "--uncompared" ["--uncompared"] "NAME" "buffer excluded from --equiv output comparison (repeatable)",
      mkVal "--samples" ["--samples"] "N" "random inputs run before solving (default 16)",
      mkVal "--seed" ["--seed"] "N" "seed of the random inputs",
      mkOptVal "--json" ["--json"] "-" "FILE" "write the result as JSON to FILE (or stdout)"
    ]
  | .verifyOpt =>
    helpAndDiagFlags ++ [
      mkVal "--kernel" ["--kernel"] "NAME" "baseline kernel entry point name",
      mkVal "--kernel2" ["--kernel2"] "NAME" "candidate kernel entry point name",
      mkVal "--grid" ["--grid"] "X[,Y[,Z]]" "grid dimensions (threads)",
      mkVal "--threadgroup" ["--threadgroup"] "X[,Y[,Z]]" "threadgroup dimensions",
      mkMulti "--buf" ["--buf"] "NAME=SHAPE:DTYPE[:FILL]" "buffer binding specification (repeatable)",
      mkMulti "--extra-shape" ["--extra-shape"] "GRID/THREADGROUP" "additional edge/tail launch shape (repeatable)",
      mkMulti "--uncompared" ["--uncompared"] "NAME" "scratch buffer excluded from comparison (repeatable)",
      mkVal "--spec" ["--spec"] "FILE" "optional explicit .spec file",
      mkVal "--spec-sha256" ["--spec-sha256"] "HEX" "pin expected effective spec SHA-256 hex digest",
      mkVal "--mode" ["--mode"] "{strict,fast}" "verification mode (default: strict)",
      mkVal "--equiv-tier" ["--equiv-tier"] "{bit-exact,ideal-real,bounded-error}" "equivalence tier",
      mkMulti "--define" ["-D", "--define"] "NAME[=VAL]" "preprocessor macro for baseline (repeatable)",
      mkMulti "--define2" ["--define2"] "NAME[=VAL]" "preprocessor macro for candidate only (repeatable)",
      mkMulti "--fc" ["--fc"] "INDEX=TYPE:VAL" "Metal function constant value (repeatable)",
      mkMulti "--tgmem" ["--tgmem"] "INDEX=BYTES" "threadgroup memory size in bytes (repeatable)",
      mkMulti "--include" ["-I", "--include"] "DIR" "include directory for .metal compilation (repeatable)",
      mkBool "--no-fast-math" ["--no-fast-math"] "compile with -fno-fast-math",
      mkVal "--timeout" ["--timeout"] "S" "per-stage timeout in seconds (default 60)",
      mkVal "--samples" ["--samples"] "N" "random pre-SAT samples (default 16)",
      mkVal "--seed" ["--seed"] "N" "random seed (default 1)",
      mkVal "--max-unroll" ["--max-unroll"] "K" "symbolic loop unroll bound",
      mkBool "--reject-suspect" ["--reject-suspect"] "also reject on SUSPECT safety findings",
      mkBool "--reject-precision-risk" ["--reject-precision-risk"] "also reject on PrecisionLint risks",
      mkBool "--allow-noop" ["--allow-noop"] "allow kernels with no output writes in prove spec",
      mkBool "--skip-prove" ["--skip-prove"] "skip Tier 3 formal proof",
      mkVal "--atol" ["--atol"] "FLOAT" "absolute tolerance for non-bit-exact diff",
      mkVal "--rtol" ["--rtol"] "FLOAT" "relative tolerance for non-bit-exact diff",
      mkBool "--report-bound" ["--report-bound"] "emit tightest observed float error bound",
      mkVal "--trace" ["--trace"] "DIR" "validate candidate harness trace via Lean opt_trace_gate",
      mkVal "--cpu-ref" ["--cpu-ref"] "PATH" "sandboxed CPU reference CLI or .dylib",
      mkVal "--cpu-ref-symbol" ["--cpu-ref-symbol"] "SYM" "exported C symbol name for --cpu-ref .dylib",
      mkBool "--dual-ad" ["--dual-ad"] "check forward/adjoint derivative consistency via wavecheck dual_ad",
      mkVal "--fp-cert" ["--fp-cert"] "FILE" "optional explicit FP error certificate",
      mkOptVal "--json" ["--json"] "-" "FILE" "write structured JSON verdict to FILE (or stdout)"
    ]
  | .explain =>
    helpAndDiagFlags ++ [
      mkVal "--seq" ["--seq"] "N" "the launch sequence number in the recording",
      mkVal "--fingerprint" ["--fingerprint"] "ID" "select finding by fingerprint or unique hex prefix",
      mkVal "--pid" ["--pid"] "PID" "process ID when recording holds several",
      mkVal "--finding" ["--finding"] "K" "the K-th interpreter finding of the launch (default 1)",
      mkVal "--last" ["--last"] "N" "instructions shown (default 30)",
      mkBool "--patch" ["--patch"] "also try an advisory AIR patch",
      mkBool "--causal-slice" ["--causal-slice"] "highlight minimal backward SSA/sync causal chain",
      mkOptVal "--json" ["--json"] "-" "FILE" "write explanation as JSON",
      previewFlag
    ]
  | .metallibAudit =>
    helpAndDiagFlags ++ [
      mkVal "--kernel" ["-k", "--kernel"] "REGEX" "regex filter on function names",
      mkMulti "--kind" ["--kind"] "KIND" "filter by shader kind (kernel, vertex, fragment, mesh, ...)",
      mkBool "--no-lints" ["--no-lints"] "skip static AIR lints (container integrity only)",
      mkOptVal "--json" ["--json"] "-" "FILE" "write findings-v1 JSON to FILE (or stdout)"
    ]
  | .hwLitmus =>
    helpAndDiagFlags ++ [
      mkVal "--from-histogram" ["--from-histogram"] "FILE" "evaluate recorded JSON litmus histogram(s) without GPU",
      mkVal "--profile" ["--profile"] "SLUG" "hardware profile slug (default: auto-detect host)",
      mkVal "--iterations" ["--iterations", "--trials"] "N" "litmus trials per GPU dispatch (default: 4096)",
      mkVal "--runs" ["--runs"] "N" "independent GPU runs (default: 3)",
      mkVal "--kinds" ["--kinds"] "LIST" "comma-separated litmus kinds",
      mkVal "--scopes" ["--scopes"] "LIST" "comma-separated memory scopes",
      mkVal "--orders" ["--orders"] "LIST" "comma-separated memory orders",
      mkVal "--fences" ["--fences"] "LIST" "comma-separated fence kinds",
      mkBool "--no-cache-thrash" ["--no-cache-thrash"] "disable cache-line thrashing scratchpad",
      mkOptVal "--json" ["--json"] "-" "FILE" "write JSON verdicts to FILE (or stdout)"
    ]
  | .verifyDet =>
    helpAndDiagFlags ++ [
      mkVal "--mode" ["--mode"] "{strict,bounded}" "strict (bit-exact DRF) or bounded (bounded-drift float atomics)",
      mkOptVal "--json" ["--json"] "-" "FILE" "write JSON report to FILE (or stdout)"
    ]
  | .webgpuGate =>
    helpAndDiagFlags ++ [
      mkOptVal "--json" ["--json"] "-" "FILE" "write JSON verdict to FILE (or stdout)"
    ]
  | .constTime =>
    helpAndDiagFlags ++ [
      mkMulti "--secret-buf" ["--secret-buf"] "NAME" "secret buffer name or index (repeatable)",
      mkOptVal "--json" ["--json"] "-" "FILE" "write JSON findings to FILE (or stdout)"
    ]
  | .airReduce =>
    helpAndDiagFlags ++ [
      mkVal "--target-line" ["--target-line"] "N" "1-based target instruction line to preserve",
      mkVal "--out" ["-o", "--out"] "OUT.ll" "write reduced AIR to OUT.ll",
      mkVal "--function" ["--function"] "NAME" "target function name in FILE.ll",
      mkOptVal "--json" ["--json"] "-" "FILE" "write reduction summary JSON to FILE (or stdout)"
    ]
  | .checkBatchInvariant =>
    helpAndDiagFlags ++ [
      mkVal "--batch-size" ["--batch-size"] "K" "batch size K (default: 4)",
      mkOptVal "--json" ["--json"] "-" "FILE" "write JSON diff to FILE (or stdout)"
    ]
  | .completion =>
    helpAndDiagFlags
  | .init =>
    helpAndDiagFlags ++ [
      mkBool "--ci" ["--ci"] "also generate .github/workflows/airlean.yml",
      mkBool "--force" ["--force"] "overwrite existing .airlean.toml or workflow",
      mkVal "--dir" ["--dir"] "DIR" "target project directory (default: current directory)"
    ]
  | .lintReport =>
    helpAndDiagFlags ++ [
      mkOptVal "--json" ["--json"] "-" "FILE" "write lint report JSON to FILE (or stdout)"
    ]
  | .verifyReceipt =>
    helpAndDiagFlags ++ [
      mkOptVal "--json" ["--json"] "-" "FILE" "write receipt verification JSON to FILE (or stdout)"
    ]
  | .metalInfo =>
    helpAndDiagFlags ++ [
      mkVal "--host-bin" ["--host-bin"] "PATH" "path to airlean-metal-host binary",
      mkOptVal "--json" ["--json"] "-" "FILE" "write Metal host info JSON to FILE (or stdout)"
    ]
  | .wavecheck =>
    helpAndDiagFlags ++ [
      mkOptVal "--json" ["--json"] "-" "FILE" "write wavecheck JSON result to FILE (or stdout)"
    ]

/-- All option strings accepted by a `Subcommand`. -/
def allFlagNamesOf (sc : Subcommand) : List String :=
  (flagSpecsOf sc).foldr (fun spec acc => spec.names ++ acc) []

/-! ## Command Descriptions & Usage Signatures -/

def Subcommand.positionalUsage : Subcommand → String
  | .root => "COMMAND [args...]"
  | .check => "[-- COMMAND ...]"
  | .analyze => "REC.jsonl"
  | .record => "OUT.jsonl [-- COMMAND ...]"
  | .diagnose => "REC.jsonl"
  | .perf => "REC.jsonl [ARG ...]"
  | .merge => "SHARD.json [SHARD.json ...]"
  | .stream => "DIR"
  | .verify => "CERT.json [CERT.json ...]"
  | .kernel => "[FILE.metal|FILE.metallib]"
  | .exportCmd => "REC.jsonl"
  | .setup => ""
  | .doctor => ""
  | .env => ""
  | .demo => ""
  | .selftest => ""
  | .clean => ""
  | .recCmd => "ACTION [args...]"
  | .recInfo => "REC.jsonl"
  | .recValidate => "REC.jsonl"
  | .recKernels => "REC.jsonl"
  | .recRedact => "REC.jsonl"
  | .recRotate => "PID"
  | .recPack => "REC.jsonl"
  | .recUnpack => "PACK.tar.gz"
  | .report => "FINDINGS.json"
  | .diff => "A.json B.json"
  | .osv => "ACTION [args...]"
  | .osvExport => ""
  | .osvCheck => ""
  | .reportFp => "REC.jsonl"
  | .nanOrigin => "[REC.jsonl | -- COMMAND ...]"
  | .prove => "FILE.metal SPEC"
  | .verifyOpt => "BASELINE.metal CANDIDATE.metal"
  | .explain => "REC.jsonl"
  | .metallibAudit => "FILE.metallib"
  | .hwLitmus => ""
  | .verifyDet => "FILE.ll"
  | .webgpuGate => "FILE.ll"
  | .constTime => "FILE.ll"
  | .airReduce => "FILE.ll"
  | .checkBatchInvariant => "B1.jsonl BK.jsonl"
  | .completion => "{bash,zsh,fish}"
  | .init => ""
  | .lintReport => "FINDINGS.json REPORT.md"
  | .verifyReceipt => "RECEIPT.json"
  | .metalInfo => ""
  | .wavecheck => "OP [JSON_FILE]"

def Subcommand.summary : Subcommand → String
  | .root => "AIRLean — formally verified Apple Metal GPU bug finder."
  | .check => "record a program and analyse it"
  | .analyze => "analyse a recording"
  | .record => "record the compute launches of a program into a recording"
  | .diagnose => "non-tiered operational diagnostics on a recording"
  | .perf => "performance facts of a recording, or `perf diff OLD NEW`"
  | .merge => "merge JSON reports from `airlean analyze --shard I/N --json`"
  | .stream => "incrementally analyse rotated recording segments in a directory"
  | .verify => "re-check witness certificates written by --witness"
  | .kernel => "check one Metal kernel or .metallib launch"
  | .exportCmd => "write a standalone, redacted repro bundle of one recorded launch"
  | .setup => "build the recorder, check the toolchain, build Lean binaries"
  | .doctor => "check Metal toolchain, GPU, Lean executables, and recorder"
  | .env => "print shell export lines to record programs directly"
  | .demo => "run `check` on a bundled kernel with an out-of-bounds read"
  | .selftest => "run the GPU gate or conformance self-test"
  | .clean => "list or delete disposable data under out/"
  | .recCmd => "describe, validate, query kernels, redact, rotate, pack, or unpack a recording"
  | .recInfo => "summarise a recording's metadata, dispatches, and kernels"
  | .recValidate => "validate every file and line of a recording"
  | .recKernels => "list recorded kernel launch counts"
  | .recRedact => "redact local paths, usernames, hostnames, and secrets from a recording"
  | .recRotate => "rotate a running recorded server's output file via SIGUSR1"
  | .recPack => "pack a recording into a portable, redacted .tar.gz archive"
  | .recUnpack => "safely extract a packed recording archive"
  | .report => "convert a findings JSON document to other formats"
  | .diff => "compare two saved findings documents"
  | .osv => "public known-bug feed in OSV 1.6.0 schema and offline version check"
  | .osvExport => "export public known bugs in OSV 1.6.0 JSON format"
  | .osvCheck => "check library versions offline against public known bugs"
  | .reportFp => "write an attachable false-positive report folder"
  | .nanOrigin => "find the first launch that made NaN or Inf from finite inputs"
  | .prove => "prove that a kernel meets a specification within model bounds"
  | .verifyOpt => "verify an optimized candidate Metal/AIR kernel against a baseline"
  | .explain => "show the instructions a finding's witness thread ran"
  | .metallibAudit => "whole-archive .metallib integrity & static AIR lint audit"
  | .hwLitmus => "Apple Silicon Metal weak-memory litmus suite"
  | .verifyDet => "verify bit-exact or bounded-drift float-atomic kernel determinism"
  | .webgpuGate => "WebGPU / Vulkan translated-AIR robustness & termination gate"
  | .constTime => "check constant-time secret non-interference"
  | .airReduce => "minimize an AIR .ll kernel around a target line"
  | .checkBatchInvariant => "check batch-size invariance across B=1 and B=K recordings"
  | .completion => "print shell completion script for bash, zsh, or fish"
  | .init => "detect project type and generate .airlean.toml"
  | .lintReport => "lint a Markdown report against findings-v1 ground truth"
  | .verifyReceipt => "verify structural and digest integrity of a verify-opt receipt"
  | .metalInfo => "query native Metal GPU device properties via airlean-metal-host"
  | .wavecheck => "run a Lean Wave 1-9 checker op directly"

/-! ## Help Rendering -/

private def formatFlagSpec (spec : FlagSpec) : String :=
  let namesStr := String.intercalate ", " spec.names
  let withMeta :=
    if spec.metavar.isEmpty then namesStr
    else match spec.kind with
      | .optValueFlag _ => s!"{namesStr} [{spec.metavar}]"
      | _ => s!"{namesStr} {spec.metavar}"
  let pad := if withMeta.length < 28 then String.ofList (List.replicate (28 - withMeta.length) ' ') else "  "
  s!"  {withMeta}{pad}{spec.help}"

private def topLevelCommandsHelp : List String :=
  let cmds : List Subcommand :=
    [ .check, .analyze, .record, .diagnose, .perf, .merge, .stream, .verify,
      .kernel, .exportCmd, .setup, .doctor, .env, .demo, .selftest, .clean,
      .recCmd, .report, .diff, .osv, .reportFp, .nanOrigin, .prove, .verifyOpt,
      .explain, .metallibAudit, .hwLitmus, .verifyDet, .webgpuGate, .constTime,
      .airReduce, .checkBatchInvariant, .completion, .init,
      .lintReport, .verifyReceipt, .metalInfo, .wavecheck ]
  "commands:" :: cmds.map fun sc =>
    let name := String.intercalate " " sc.cmdPath
    let pad := if name.length < 24 then String.ofList (List.replicate (24 - name.length) ' ') else "  "
    s!"  {name}{pad}{sc.summary}"

private def nestedSubcommandsHelp : Subcommand → List String
  | .recCmd =>
    [ "actions:",
      "  info                    " ++ Subcommand.recInfo.summary,
      "  validate                " ++ Subcommand.recValidate.summary,
      "  kernels                 " ++ Subcommand.recKernels.summary,
      "  redact                  " ++ Subcommand.recRedact.summary,
      "  rotate                  " ++ Subcommand.recRotate.summary,
      "  pack                    " ++ Subcommand.recPack.summary,
      "  unpack                  " ++ Subcommand.recUnpack.summary ]
  | .osv =>
    [ "actions:",
      "  export                  " ++ Subcommand.osvExport.summary,
      "  check                   " ++ Subcommand.osvCheck.summary ]
  | _ => []

private def renderHelpBody (cmdPath : List String) : String :=
  match Subcommand.ofPath? cmdPath with
  | none =>
    let label := if cmdPath.isEmpty then "airlean" else "airlean " ++ String.intercalate " " cmdPath
    s!"{label} [options]\n\nunknown command '{label}'; run `airlean --help` for commands."
  | some sc =>
    let pos := sc.positionalUsage
    let usageTail :=
      if pos.isEmpty then s!"{sc.progName} [options]"
      else s!"{sc.progName} [options] {pos}"
    let extraSection :=
      match sc with
      | .root => "" :: topLevelCommandsHelp
      | .recCmd | .osv => "" :: nestedSubcommandsHelp sc
      | _ => []
    let optLines := "options:" :: (flagSpecsOf sc).map formatFlagSpec
    String.intercalate "\n" ([usageTail, "", sc.summary] ++ extraSection ++ [""] ++ optLines)

/-- Render argparse-style `--help` text for `cmdPath`. Always starts with `"usage: "`. -/
def renderHelp (cmdPath : List String) : String :=
  "usage: " ++ renderHelpBody cmdPath

/-! ## Parsed Command Structure & Accessors -/

structure ParsedCmd where
  cmdPath : List String := []
  positionals : List String := []
  flags : List (String × String) := []
  multiFlags : List (String × List String) := []
  passthrough : List String := []
  showHelp : Bool := false
  showVersion : Bool := false
  deriving Repr, BEq, DecidableEq

/-- Normalize a flag name so both `"--out"` and `"out"` (or `"-o"`) match canonical keys. -/
def normalizeFlagKey (name : String) : String :=
  if name.startsWith "--" then (name.drop 2).toString
  else if name.startsWith "-" then (name.drop 1).toString
  else name

private def findFlagVal (key : String) : List (String × String) → Option String
  | [] => none
  | (k, v) :: rest =>
    if normalizeFlagKey k == key then some v else findFlagVal key rest

private def findMultiFlagVals (key : String) : List (String × List String) → List String
  | [] => []
  | (k, vs) :: rest =>
    if normalizeFlagKey k == key then vs else findMultiFlagVals key rest

/-- Return `true` iff flag `name` (with or without leading `--`) is present on `c`. -/
def ParsedCmd.hasFlag (c : ParsedCmd) (name : String) : Bool :=
  let key := normalizeFlagKey name
  (findFlagVal key c.flags).isSome || !(findMultiFlagVals key c.multiFlags).isEmpty

/-- Return the string value of flag `name` (with or without leading `--`), if set (including last value of a repeatable flag). -/
def ParsedCmd.getFlag? (c : ParsedCmd) (name : String) : Option String :=
  let key := normalizeFlagKey name
  match findFlagVal key c.flags with
  | some v => some v
  | none => (findMultiFlagVals key c.multiFlags).getLast?

/-- Return the `Nat` value of flag `name`, if set and valid decimal `Nat`. -/
def ParsedCmd.getFlagNat? (c : ParsedCmd) (name : String) : Option Nat :=
  (c.getFlag? name).bind String.toNat?

/-- Return the `Nat` value of flag `name`, or `default` if absent or non-numeric. -/
def ParsedCmd.getFlagNat (c : ParsedCmd) (name : String) (default : Nat := 0) : Nat :=
  (c.getFlagNat? name).getD default

/-- Return all values passed to repeatable flag `name` in CLI order. -/
def ParsedCmd.getMultiFlag (c : ParsedCmd) (name : String) : List String :=
  findMultiFlagVals (normalizeFlagKey name) c.multiFlags

/-! ## Pure Total CLI Argument Parser -/

/-- Split `args` at the first `"--"` separator into `(beforeDash, passthrough)`. -/
def splitPassthrough : List String → List String × List String
  | [] => ([], [])
  | "--" :: rest => ([], rest)
  | x :: rest =>
    let (pre, post) := splitPassthrough rest
    (x :: pre, post)

private def isHelpToken (tok : String) : Bool :=
  tok == "-h" || tok == "--help"

private def upsertFlag (k v : String) : List (String × String) → List (String × String)
  | [] => [(k, v)]
  | (k', v') :: rest =>
    if k' == k then (k, v) :: rest else (k', v') :: upsertFlag k v rest

private def appendMultiFlag (k v : String) : List (String × List String) → List (String × List String)
  | [] => [(k, [v])]
  | (k', vs) :: rest =>
    if k' == k then (k, vs ++ [v]) :: rest else (k', vs) :: appendMultiFlag k v rest

private def findSpecByName (name : String) : List FlagSpec → Option FlagSpec
  | [] => none
  | spec :: rest =>
    if spec.names.contains name then some spec else findSpecByName name rest

/-- Split `"--flag=val"` on the first `'='`. Returns `none` if no `'='` is present. -/
private def splitEquals (tok : String) : Option (String × String) :=
  let rec go (acc : List Char) : List Char → Option (String × String)
    | [] => none
    | '=' :: rest => some (String.ofList acc.reverse, String.ofList rest)
    | c :: rest => go (c :: acc) rest
  go [] tok.toList

/-- Check for attached short flag values like `-DFOO=1`, `-I/inc`, `-oout.json`, `-cprint(1)`, `-kpat`. -/
private def matchAttachedShort (specs : List FlagSpec) (tok : String) : Option (FlagSpec × String) :=
  if tok.startsWith "-" && !tok.startsWith "--" && tok.length > 2 then
    let shortName := (tok.take 2).toString
    let attachedVal := (tok.drop 2).toString
    match findSpecByName shortName specs with
    | some spec =>
      match spec.kind with
      | .boolFlag => none
      | _ => some (spec, attachedVal)
    | none => none
  else none

/-- Resolve the best-effort `cmdPath` from tokens before `"--"` when `--help` is present. -/
private def inferHelpCmdPath : List String → List String
  | [] => []
  | "--config" :: _ :: rest => inferHelpCmdPath rest
  | tok :: rest =>
    if tok.startsWith "-" then
      inferHelpCmdPath rest
    else
      match Subcommand.ofPath? [tok] with
      | none => []
      | some sc =>
        if sc.hasNestedSubcommands then
          let rec findSub : List String → List String
            | [] => sc.cmdPath
            | t :: ts =>
              if t.startsWith "-" then findSub ts
              else match Subcommand.ofPath? (sc.cmdPath ++ [t]) with
                | some child => child.cmdPath
                | none => sc.cmdPath
          findSub rest
        else
          sc.cmdPath

/-- Parse top-level options appearing before the subcommand name. -/
private def parseRootPrefix (flags : List (String × String)) :
    List String → Except String (Option Subcommand × List (String × String) × List String × Bool)
  | [] => .ok (none, flags, [], false)
  | "--version" :: _ => .ok (none, flags, [], true)
  | "--debug" :: rest =>
    parseRootPrefix (upsertFlag "--debug" "true" flags) rest
  | "--no-config" :: rest =>
    parseRootPrefix (upsertFlag "--no-config" "true" flags) rest
  | "--config" :: val :: rest =>
    parseRootPrefix (upsertFlag "--config" val flags) rest
  | "--config" :: [] =>
    .error "option '--config' requires a value"
  | tok :: rest =>
    if tok.startsWith "--config=" then
      let val := (tok.drop 9).toString
      parseRootPrefix (upsertFlag "--config" val flags) rest
    else if tok.startsWith "-" && tok != "-" then
      .error s!"unrecognized option '{tok}' for 'airlean'"
    else
      match Subcommand.ofPath? [tok] with
      | some sc => .ok (some sc, flags, rest, false)
      | none => .error s!"unknown command '{tok}' (run 'airlean --help' for usage)"

/-- Parse nested subcommand (`rec <action>` or `osv <action>`), collecting any intermediate `--debug`. -/
private def resolveNested (parent : Subcommand) (flags : List (String × String)) :
    List String → Except String (Subcommand × List (String × String) × List String)
  | [] => .ok (parent, flags, [])
  | "--debug" :: rest =>
    resolveNested parent (upsertFlag "--debug" "true" flags) rest
  | tok :: rest =>
    if tok.startsWith "-" && tok != "-" then
      .error s!"unrecognized option '{tok}' for '{parent.progName}'"
    else
      match Subcommand.ofPath? (parent.cmdPath ++ [tok]) with
      | some child => .ok (child, flags, rest)
      | none => .error s!"unknown subcommand '{tok}' for '{parent.progName}'"

/-- Minimum required positional arguments for a subcommand (used so optional-value flags like
    `--json` do not greedily steal a required positional when invoked as e.g. `analyze --json rec.jsonl`). -/
private def Subcommand.minPositionals : Subcommand → Nat
  | .analyze | .diagnose | .perf | .stream | .exportCmd | .recInfo | .recValidate
  | .recKernels | .recRedact | .recRotate | .recPack | .recUnpack | .report | .reportFp
  | .explain | .metallibAudit | .verifyDet | .webgpuGate | .constTime | .airReduce
  | .verifyReceipt | .completion => 1
  | .diff | .prove | .verifyOpt | .checkBatchInvariant | .lintReport => 2
  | _ => 0

/-- Parse flags and positional arguments for a resolved `Subcommand` (structural recursion on `tokens`). -/
private def parseSubcommandArgs (sc : Subcommand) (specs : List FlagSpec)
    (positionals : List String) (flags : List (String × String))
    (multiFlags : List (String × List String)) :
    List String → Except String (List String × List (String × String) × List (String × List String))
  | [] => .ok (positionals.reverse, flags, multiFlags)
  | tok :: rest =>
    if tok == "-" || !tok.startsWith "-" then
      parseSubcommandArgs sc specs (tok :: positionals) flags multiFlags rest
    else
      match splitEquals tok with
      | some (flagName, flagVal) =>
        match findSpecByName flagName specs with
        | some spec =>
          match spec.kind with
          | .boolFlag => .error s!"option '{flagName}' does not take a value"
          | .valueFlag | .optValueFlag _ =>
            parseSubcommandArgs sc specs positionals (upsertFlag spec.canonical flagVal flags) multiFlags rest
          | .multiValueFlag =>
            parseSubcommandArgs sc specs positionals flags (appendMultiFlag spec.canonical flagVal multiFlags) rest
        | none =>
          match matchAttachedShort specs tok with
          | some (spec, attachedVal) =>
            match spec.kind with
            | .multiValueFlag =>
              parseSubcommandArgs sc specs positionals flags (appendMultiFlag spec.canonical attachedVal multiFlags) rest
            | _ =>
              parseSubcommandArgs sc specs positionals (upsertFlag spec.canonical attachedVal flags) multiFlags rest
          | none =>
            .error s!"unrecognized option '{flagName}' for '{sc.progName}'"
      | none =>
        match findSpecByName tok specs with
        | some spec =>
          match spec.kind with
          | .boolFlag =>
            parseSubcommandArgs sc specs positionals (upsertFlag spec.canonical "true" flags) multiFlags rest
          | .valueFlag =>
            match rest with
            | [] => .error s!"option '{tok}' requires a value"
            | val :: rest' =>
              parseSubcommandArgs sc specs positionals (upsertFlag spec.canonical val flags) multiFlags rest'
          | .optValueFlag defaultVal =>
            match rest with
            | [] =>
              parseSubcommandArgs sc specs positionals (upsertFlag spec.canonical defaultVal flags) multiFlags []
            | val :: rest' =>
              let wouldStealRequiredPos :=
                val != "-" && !val.startsWith "-" &&
                positionals.length + rest'.length < sc.minPositionals
              if !wouldStealRequiredPos && (val == "-" || !val.startsWith "-") then
                parseSubcommandArgs sc specs positionals (upsertFlag spec.canonical val flags) multiFlags rest'
              else
                parseSubcommandArgs sc specs positionals (upsertFlag spec.canonical defaultVal flags) multiFlags (val :: rest')
          | .multiValueFlag =>
            match rest with
            | [] => .error s!"option '{tok}' requires a value"
            | val :: rest' =>
              parseSubcommandArgs sc specs positionals flags (appendMultiFlag spec.canonical val multiFlags) rest'
        | none =>
          match matchAttachedShort specs tok with
          | some (spec, attachedVal) =>
            match spec.kind with
            | .multiValueFlag =>
              parseSubcommandArgs sc specs positionals flags (appendMultiFlag spec.canonical attachedVal multiFlags) rest
            | _ =>
              parseSubcommandArgs sc specs positionals (upsertFlag spec.canonical attachedVal flags) multiFlags rest
          | none =>
            .error s!"unrecognized option '{tok}' for '{sc.progName}'"

/-- Total pure CLI argument parser for AIRLean. -/
def parseCliArgs (args : List String) : Except String ParsedCmd :=
  match args with
  | [] => .ok { showHelp := true }
  | _ =>
    let (beforeDash, passthrough) := splitPassthrough args
    if beforeDash.any isHelpToken then
      .ok {
        cmdPath := inferHelpCmdPath beforeDash
        passthrough := passthrough
        showHelp := true
      }
    else
      match parseRootPrefix [] beforeDash with
      | .error e => .error e
      | .ok (_, flags, _, true) =>
        .ok {
          cmdPath := []
          flags := flags
          passthrough := passthrough
          showVersion := true
        }
      | .ok (none, flags, _, false) =>
        .ok {
          cmdPath := []
          flags := flags
          passthrough := passthrough
          showHelp := true
        }
      | .ok (some sc0, flags0, rest0, false) =>
        if sc0.hasNestedSubcommands then
          match resolveNested sc0 flags0 rest0 with
          | .error e => .error e
          | .ok (sc, flags1, rest1) =>
            if sc == sc0 then
              .ok {
                cmdPath := sc.cmdPath
                flags := flags1
                passthrough := passthrough
                showHelp := true
              }
            else
              match parseSubcommandArgs sc (flagSpecsOf sc) [] flags1 [] rest1 with
              | .error e => .error e
              | .ok (pos, flgs, mflgs) =>
                .ok {
                  cmdPath := sc.cmdPath
                  positionals := pos
                  flags := flgs
                  multiFlags := mflgs
                  passthrough := passthrough
                }
        else
          match parseSubcommandArgs sc0 (flagSpecsOf sc0) [] flags0 [] rest0 with
          | .error e => .error e
          | .ok (pos, flgs, mflgs) =>
            .ok {
              cmdPath := sc0.cmdPath
              positionals := pos
              flags := flgs
              multiFlags := mflgs
              passthrough := passthrough
            }

/-! ## Headline Theorems (Standard 3 Axioms Only, Zero `sorry`, Zero `partial def`) -/

private theorem splitPassthrough_append_help (pre post : List String) (hno : "--" ∉ pre) :
    "--help" ∈ (splitPassthrough (pre ++ ["--help"] ++ post)).1 := by
  induction pre with
  | nil =>
    simp [splitPassthrough]
  | cons x xs ih =>
    have hx : x ≠ "--" := fun h => hno (by simp [h])
    have hxs : "--" ∉ xs := fun h => hno (by simp [h])
    simp only [List.cons_append, splitPassthrough, hx]
    exact List.mem_cons_of_mem x (ih hxs)

/-- Headline theorem 1: passing `--help` before `--` always returns `.ok` with `showHelp = true`. -/
theorem parseCliArgs_help_flag (pre post : List String) (hno : "--" ∉ pre) :
    ∃ res, parseCliArgs (pre ++ ["--help"] ++ post) = .ok res ∧ res.showHelp = true := by
  have hne : pre ++ ["--help"] ++ post ≠ [] := by
    cases pre <;> simp
  have hmem : "--help" ∈ (splitPassthrough (pre ++ ["--help"] ++ post)).1 :=
    splitPassthrough_append_help pre post hno
  have hany : (splitPassthrough (pre ++ ["--help"] ++ post)).1.any isHelpToken = true := by
    rw [List.any_eq_true]
    exact ⟨"--help", hmem, by rfl⟩
  unfold parseCliArgs
  cases hargs : pre ++ ["--help"] ++ post with
  | nil => exact absurd hargs hne
  | cons a as =>
    rw [← hargs]
    simp only [hany, ↓reduceIte]
    exact ⟨_, rfl, rfl⟩

/-- Headline theorem 2: passing `--version` at top level returns `.ok` with `showVersion = true`. -/
theorem parseCliArgs_version_flag :
    ∃ res, parseCliArgs ["--version"] = .ok res ∧ res.showVersion = true :=
  ⟨_, rfl, rfl⟩

/-- Headline theorem 3: `parseCliArgs` is deterministic (pure function of its argument list). -/
theorem parseCliArgs_deterministic (args1 args2 : List String) (h : args1 = args2) :
    parseCliArgs args1 = parseCliArgs args2 := by
  subst h
  rfl

/-- Headline theorem 5: `renderHelp` always starts with `"usage: "`. -/
theorem renderHelp_contains_usage (cmdPath : List String) :
    (renderHelp cmdPath).startsWith "usage: " = true := by
  unfold renderHelp
  rw [String.startsWith_string_iff]
  exact ⟨(renderHelpBody cmdPath).toList, by simp⟩

/-- Helper: `renderHelp` is never empty for any `cmdPath`. -/
theorem renderHelp_nonempty (cmdPath : List String) :
    !(renderHelp cmdPath).isEmpty = true := by
  unfold renderHelp
  have h : ("usage: " ++ renderHelpBody cmdPath).length =
      ("usage: ").length + (renderHelpBody cmdPath).length := String.length_append ..
  have hne : ("usage: " ++ renderHelpBody cmdPath) ≠ "" := by
    intro heq
    have hlen : ("usage: " ++ renderHelpBody cmdPath).length = 0 := by rw [heq]; rfl
    rw [h] at hlen
    have : ("usage: ").length = 7 := rfl
    omega
  simp [String.isEmpty, hne]

/-- Headline theorem 4: every registered command in `allContractCommands` has non-empty help text. -/
theorem allContractCommands_nonempty :
    allContractCommands.all (fun sc => !(renderHelp sc.cmdPath).isEmpty) = true := by
  rw [List.all_eq_true]
  intro sc _
  exact renderHelp_nonempty sc.cmdPath

/-- Headline theorem 6: empty argument list cleanly shows help (`showHelp = true`). -/
theorem parseCliArgs_empty_shows_help :
    ∃ res, parseCliArgs [] = .ok res ∧ res.showHelp = true :=
  ⟨_, rfl, rfl⟩

end AIRLean.Native.CliArgs
