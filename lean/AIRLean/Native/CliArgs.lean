/-!
# Pure Lean 4 CLI Argument Parser & Help Renderer (`AIRLean.Native.CliArgs`)

100% pure, total Lean 4 CLI argument parser and argparse-compatible `--help` renderer
covering every frozen CLI command and option flag in `tests/contracts/api-v1.json`,
plus the native CLI commands (`lint-report`, `verify-receipt`, `metal-info`, `wavecheck`).

TCB / proof invariants:
- Zero `sorry`, zero `partial def`, zero `unsafe`/`extern`/`implemented_by`/`native_decide`.
- Standard 3 axioms only (`propext`, `Classical.choice`, `Quot.sound`).

Basic parser helper lemmas (checked by `AxiomAudit.lean`):
- `parseCliArgs_help_flag`, `parseCliArgs_version_flag`, `parseCliArgs_deterministic`,
  `allContractCommands_nonempty`, `renderHelp_contains_usage`, `parseCliArgs_empty_shows_help`.
-/

namespace AIRLean.Native.CliArgs

/-! ## Subcommand Registry -/

/-- Every AIRLean CLI command (all 42 contract commands in `tests/contracts/api-v1.json`
plus the 4 native CLI commands). -/
inductive Subcommand where
  | root | check | analyze | record | diagnose | perf | merge | stream | verify
  | kernel | exportCmd | setup | doctor | env | demo | selftest | clean
  | recCmd | recInfo | recValidate | recKernels | recRedact | recRotate | recPack | recUnpack
  | report | diff | osv | osvExport | osvCheck | reportFp | nanOrigin
  | prove | verifyOpt | explain | metallibAudit | hwLitmus | verifyDet
  | webgpuGate | constTime | airReduce | checkBatchInvariant | completion | init | fuzz
  | lintReport | verifyReceipt | metalInfo | wavecheck
  deriving Repr, BEq, DecidableEq

private structure CommandMeta where
  cmd : Subcommand
  path : List String
  pos : String := ""
  minPos : Nat := 0
  summary : String
  aliases : List (List String) := []

private def commandTable : List CommandMeta := [
  { cmd := .root, path := [], pos := "COMMAND [args...]", summary := "AIRLean — formally verified Apple Metal GPU bug finder." },
  { cmd := .check, path := ["check"], pos := "[-- COMMAND ...]", summary := "record a program and analyse it" },
  { cmd := .analyze, path := ["analyze"], pos := "REC.jsonl", minPos := 1, summary := "analyse a recording", aliases := [["analyse"]] },
  { cmd := .record, path := ["record"], pos := "OUT.jsonl [-- COMMAND ...]", summary := "record the compute launches of a program into a recording" },
  { cmd := .diagnose, path := ["diagnose"], pos := "REC.jsonl", minPos := 1, summary := "non-tiered operational diagnostics on a recording" },
  { cmd := .perf, path := ["perf"], pos := "REC.jsonl [ARG ...]", minPos := 1, summary := "performance facts of a recording, or `perf diff OLD NEW`" },
  { cmd := .merge, path := ["merge"], pos := "SHARD.json [SHARD.json ...]", summary := "merge JSON reports from `airlean analyze --shard I/N --json`" },
  { cmd := .stream, path := ["stream"], pos := "DIR", minPos := 1, summary := "incrementally analyse rotated recording segments in a directory" },
  { cmd := .verify, path := ["verify"], pos := "CERT.json [CERT.json ...]", summary := "re-check witness certificates written by --witness" },
  { cmd := .kernel, path := ["kernel"], pos := "[FILE.metal|FILE.metallib]", summary := "check one Metal kernel or .metallib launch" },
  { cmd := .exportCmd, path := ["export"], pos := "REC.jsonl", minPos := 1, summary := "write a standalone, redacted repro bundle of one recorded launch" },
  { cmd := .setup, path := ["setup"], summary := "build the recorder, check the toolchain, build Lean binaries" },
  { cmd := .doctor, path := ["doctor"], summary := "check Metal toolchain, GPU, Lean executables, and recorder" },
  { cmd := .env, path := ["env"], summary := "print shell export lines to record programs directly" },
  { cmd := .demo, path := ["demo"], summary := "run `check` on a bundled kernel with an out-of-bounds read" },
  { cmd := .selftest, path := ["selftest"], summary := "run the GPU gate or conformance self-test" },
  { cmd := .clean, path := ["clean"], summary := "list or delete disposable data under out/" },
  { cmd := .recCmd, path := ["rec"], pos := "ACTION [args...]", summary := "describe, validate, query kernels, redact, rotate, pack, or unpack a recording" },
  { cmd := .recInfo, path := ["rec", "info"], pos := "REC.jsonl", minPos := 1, summary := "summarise a recording's metadata, dispatches, and kernels" },
  { cmd := .recValidate, path := ["rec", "validate"], pos := "REC.jsonl", minPos := 1, summary := "validate every file and line of a recording" },
  { cmd := .recKernels, path := ["rec", "kernels"], pos := "REC.jsonl", minPos := 1, summary := "list recorded kernel launch counts" },
  { cmd := .recRedact, path := ["rec", "redact"], pos := "REC.jsonl", minPos := 1, summary := "redact local paths, usernames, hostnames, and secrets from a recording" },
  { cmd := .recRotate, path := ["rec", "rotate"], pos := "PID", minPos := 1, summary := "rotate a running recorded server's output file via SIGUSR1" },
  { cmd := .recPack, path := ["rec", "pack"], pos := "REC.jsonl", minPos := 1, summary := "pack a recording into a portable, redacted .tar.gz archive" },
  { cmd := .recUnpack, path := ["rec", "unpack"], pos := "PACK.tar.gz", minPos := 1, summary := "safely extract a packed recording archive" },
  { cmd := .report, path := ["report"], pos := "FINDINGS.json", minPos := 1, summary := "convert a findings JSON document to other formats" },
  { cmd := .diff, path := ["diff"], pos := "A.json B.json", minPos := 2, summary := "compare two saved findings documents" },
  { cmd := .osv, path := ["osv"], pos := "ACTION [args...]", summary := "public known-bug feed in OSV 1.6.0 schema and offline version check" },
  { cmd := .osvExport, path := ["osv", "export"], summary := "export public known bugs in OSV 1.6.0 JSON format" },
  { cmd := .osvCheck, path := ["osv", "check"], summary := "check library versions offline against public known bugs" },
  { cmd := .reportFp, path := ["report-fp"], pos := "REC.jsonl", minPos := 1, summary := "write an attachable false-positive report folder" },
  { cmd := .nanOrigin, path := ["nan-origin"], pos := "[REC.jsonl | -- COMMAND ...]", summary := "find the first launch that made NaN or Inf from finite inputs" },
  { cmd := .prove, path := ["prove"], pos := "FILE.metal SPEC", minPos := 2, summary := "prove that a kernel meets a specification within model bounds" },
  { cmd := .verifyOpt, path := ["verify-opt"], pos := "BASELINE.metal CANDIDATE.metal", minPos := 2, summary := "verify an optimized candidate Metal/AIR kernel against a baseline" },
  { cmd := .explain, path := ["explain"], pos := "REC.jsonl", minPos := 1, summary := "show the instructions a finding's witness thread ran" },
  { cmd := .metallibAudit, path := ["metallib-audit"], pos := "FILE.metallib", minPos := 1, summary := "whole-archive .metallib integrity & static AIR lint audit" },
  { cmd := .hwLitmus, path := ["hw-litmus"], summary := "Apple Silicon Metal weak-memory litmus suite" },
  { cmd := .verifyDet, path := ["verify-det"], pos := "FILE.ll", minPos := 1, summary := "verify bit-exact or bounded-drift float-atomic kernel determinism" },
  { cmd := .webgpuGate, path := ["webgpu-gate"], pos := "FILE.ll", minPos := 1, summary := "WebGPU / Vulkan translated-AIR robustness & termination gate" },
  { cmd := .constTime, path := ["const-time"], pos := "FILE.ll", minPos := 1, summary := "check constant-time secret non-interference" },
  { cmd := .airReduce, path := ["air-reduce"], pos := "FILE.ll", minPos := 1, summary := "minimize an AIR .ll kernel around a target line" },
  { cmd := .checkBatchInvariant, path := ["check-batch-invariant"], pos := "B1.jsonl BK.jsonl", minPos := 2, summary := "check batch-size invariance across B=1 and B=K recordings" },
  { cmd := .completion, path := ["completion"], pos := "{bash,zsh,fish}", minPos := 1, summary := "print shell completion script for bash, zsh, or fish" },
  { cmd := .init, path := ["init"], summary := "detect project type and generate .airlean.toml" },
  { cmd := .fuzz, path := ["fuzz"], pos := "[FILE.metal|FILE.metallib]", summary := "differential fuzzer for Metal kernels or PyTorch MPS / MLX ops (Lean fuzzcheck)" },
  { cmd := .lintReport, path := ["lint-report"], pos := "FINDINGS.json REPORT.md", minPos := 2, summary := "lint a Markdown report against findings-v1 ground truth", aliases := [["report-lint"]] },
  { cmd := .verifyReceipt, path := ["verify-receipt"], pos := "RECEIPT.json", minPos := 1, summary := "verify structural and digest integrity of a verify-opt receipt" },
  { cmd := .metalInfo, path := ["metal-info"], summary := "query native Metal GPU device properties via airlean-metal-host" },
  { cmd := .wavecheck, path := ["wavecheck"], pos := "OP [JSON_FILE]", summary := "run a Lean Wave 1-9 checker op directly" }
]

private def metaOf (sc : Subcommand) : CommandMeta :=
  (commandTable.find? (·.cmd == sc)).getD { cmd := sc, path := [], summary := "" }

/-- Canonical CLI command path for a `Subcommand`. -/
def Subcommand.cmdPath (sc : Subcommand) : List String := (metaOf sc).path

/-- Human-readable invocation label (e.g. `"airlean"`, `"airlean rec pack"`). -/
def Subcommand.progName (sc : Subcommand) : String :=
  match sc.cmdPath with
  | [] => "airlean"
  | ws => "airlean " ++ String.intercalate " " ws

/-- Resolve a command path (handling aliases `analyse` -> `analyze`, `report-lint` -> `lint-report`). -/
def Subcommand.ofPath? (p : List String) : Option Subcommand :=
  (commandTable.find? fun m => m.path == p || m.aliases.contains p).map (·.cmd)

/-- All registered CLI commands (the 42 contract commands in `api-v1.json` plus nativecli extras). -/
def allContractCommands : List Subcommand := commandTable.map (·.cmd)

/-- Whether a top-level command takes a nested subcommand (`rec` or `osv`). -/
def Subcommand.hasNestedSubcommands : Subcommand → Bool
  | .recCmd | .osv => true
  | _ => false

def Subcommand.positionalUsage (sc : Subcommand) : String := (metaOf sc).pos
def Subcommand.summary (sc : Subcommand) : String := (metaOf sc).summary
private def Subcommand.minPositionals (sc : Subcommand) : Nat := (metaOf sc).minPos

/-! ## Option / Flag Specifications -/

inductive FlagKind where
  | boolFlag | valueFlag | optValueFlag (defaultVal : String) | multiValueFlag
  deriving Repr, BEq, DecidableEq

structure FlagSpec where
  canonical : String
  names : List String
  kind : FlagKind
  metavar : String := ""
  help : String := ""
  deriving Repr, BEq, DecidableEq

private def flBool (c help : String) (names : List String := [c]) : FlagSpec :=
  { canonical := c, names, kind := .boolFlag, help }

private def flVal (c metavar help : String) (names : List String := [c]) : FlagSpec :=
  { canonical := c, names, kind := .valueFlag, metavar, help }

private def flOpt (c defaultVal metavar help : String) (names : List String := [c]) : FlagSpec :=
  { canonical := c, names, kind := .optValueFlag defaultVal, metavar, help }

private def flMulti (c metavar help : String) (names : List String := [c]) : FlagSpec :=
  { canonical := c, names, kind := .multiValueFlag, metavar, help }

private def flJson (help : String) : FlagSpec := flOpt "--json" "-" "FILE" help

/-! ### Reusable Flag Groups (matching `tests/contracts/api-v1.json`) -/

private def helpAndDiagFlags : List FlagSpec := [
  flBool "--help" "show this help message and exit" ["-h", "--help"],
  flBool "--debug" "print diagnostic details on an AIRLean error"
]

private def configFlags : List FlagSpec := [
  flVal "--config" "FILE" "configuration file instead of auto-discovering .airlean.toml",
  flBool "--no-config" "ignore .airlean.toml / airlean.toml / pyproject.toml configuration"
]

private def commonStageFlags : List FlagSpec := [
  flBool "--no-gpu" "skip stage A (GPU validation replay)",
  flBool "--no-sem" "skip stage B (the Lean evaluator)",
  flVal "--repeats" "N" "identical GPU replays used to detect nondeterminism (default 3)",
  flVal "--workers" "N" "parallel stage B processes (default 8)"
]

private def incrementalFlags : List FlagSpec := [
  flBool "--no-cache" "analyse every launch again instead of using the result cache",
  flVal "--changed-since" "REF" "analyse only launches of kernels whose code is not in baseline REF",
  flVal "--new-since" "REF" "report findings already in baseline REF as suppressed"
]

private def stageExtraFlags : List FlagSpec := [
  flBool "--symbolic" "also run the symbolic all-threads stage (LeanEval.symb)",
  flBool "--no-hazard" "skip the inter-dispatch checks (AIRLean.Hazard)",
  flBool "--triage" "auto-triage SUSPECT findings",
  flBool "--apple-air" "also disassemble and analyse Apple code under /System/"
]

private def timeBudgetFlags : List FlagSpec := [
  flVal "--sem-time-limit" "S" "stage B time limit per launch signature in seconds",
  flVal "--budget" "DURATION" "whole-run wall-clock budget (e.g. 30s, 10m, 1h)",
  flVal "--max-per-kernel" "N" "run stage B on at most N launch signatures per kernel",
  flVal "--threadgroups" "{all,auto}" "threadgroup coverage policy: all or auto",
  flBool "--quick" "faster partial run (--sem-time-limit 10 --max-per-kernel 2)"
]

private def filterFlags : List FlagSpec := [
  flMulti "--kernel" "GLOB" "validate and report only launches of kernels matching GLOB (repeatable)",
  flMulti "--skip-kernel" "GLOB" "leave out launches of kernels matching GLOB (repeatable)",
  flVal "--after-mark" "LABEL" "only launches after mtlrec_mark(LABEL)",
  flVal "--before-mark" "LABEL" "only launches before mtlrec_mark(LABEL)"
]

private def diffexecFlags : List FlagSpec := [
  flBool "--diffexec" "run stage D differential execution (GPU vs AIR interpreter)",
  flBool "--no-diffexec" "disable the default budget-limited stage D sample",
  flVal "--diffexec-max" "N" "launches compared by stage D with --diffexec (default 50)",
  flVal "--diffexec-time-limit" "S" "interpreter time limit per launch in stage D"
]

private def previewFlag : FlagSpec :=
  flBool "--preview" "let preview checkers report above SUSPECT"

private def formatFlag : FlagSpec :=
  flMulti "--format" "FMT[:FILE]" "write findings as sarif, junit, github, suppress, markdown, html, or xcode (repeatable)"

private def targetProfileFlag : FlagSpec :=
  flVal "--target-profile" "SLUG" "check cross-GPU portability via Lean wavecheck against SLUG or 'all'"

private def reportFlags : List FlagSpec := [
  flBool "--allow-empty" "a recording without launches is not an error (exit 0, not 3)",
  flVal "--fail-on" "TIERS" "exit 1 when a finding has one of these comma-separated tiers",
  flVal "--report" "FILE.md" "write a Markdown report",
  flJson "write the findings JSON document to FILE (or stdout when omitted or '-')",
  flBool "--all" "also print SUSPECT findings",
  flVal "--witness" "DIR" "write witness certificates into DIR",
  formatFlag,
  flVal "--suppress" "FILE" "suppression file (.airlean-suppress.toml)",
  flVal "--require-coverage" "FRACTION" "exit 3 when fewer than FRACTION launches have full coverage",
  flBool "--strict-complete" "exit 3 whenever any active analysis stage is incomplete or not_run",
  flVal "--compare-assumptions" "BASELINE.json" "compare trust assumption footprints against BASELINE.json"
]

private def untrustedFlags : List FlagSpec := [
  flBool "--untrusted" "validate recording, sandbox Metal toolchain, disable GPU execution",
  flBool "--allow-gpu" "with --untrusted, still run stage A on this Mac's GPU"
]

private def quietFlag : FlagSpec := flBool "--quiet" "do not show the recorded program's stdout/stderr" ["-q", "--quiet"]
private def timeoutFlag : FlagSpec := flVal "--timeout" "SECONDS" "stop the program after SECONDS"
private def codeFlag : FlagSpec := flVal "--code" "CODE" "Python code to run" ["-c", "--code"]
private def recordExecFlags : List FlagSpec := [
  flBool "--no-torch-mode" "disable the recorder's PyTorch dispatch mode",
  flBool "--resign-copy" "copy hardened-runtime binary to temp folder and ad-hoc re-sign",
  timeoutFlag
]
private def pidFlag : FlagSpec := flVal "--pid" "PID" "the launch's process ID"
private def airFlag : FlagSpec := flVal "--air" "FILE.ll" "the kernel's AIR instead of the recorded code"
private def noMinFlag : FlagSpec := flBool "--no-minimise" "keep the recorded grid"
private def seqFlag : FlagSpec := flVal "--seq" "N" "the launch's sequence number"
private def fcMultiFlag : FlagSpec := flMulti "--fc" "INDEX=TYPE:VAL" "Metal function constant value (repeatable)"
private def maxUnrollFlag : FlagSpec := flVal "--max-unroll" "K" "symbolic loop unroll bound"

private def extraFlagsOf : Subcommand → List FlagSpec
  | .root => [flBool "--version" "show program's version number and exit"] ++ configFlags
  | .record => [codeFlag, flVal "--out" "OUT.jsonl" "where to write the recording (alternative to positional OUT.jsonl)",
      quietFlag, flBool "--no-snapshot" "do not record buffer contents"] ++ recordExecFlags ++
      [flBool "--allow-empty" "a recording without launches is not an error"]
  | .analyze =>
    configFlags ++ commonStageFlags ++ stageExtraFlags ++ diffexecFlags ++ [
      flBool "--precision" "run shadow-precision mode on launches with exact inputs",
      flBool "--perf" "also run the performance channel",
      flBool "--diagnostics" "also run non-tiered operational diagnostics",
      targetProfileFlag
    ] ++ incrementalFlags ++ timeBudgetFlags ++ [
      flOpt "--resume" "true" "JOURNAL.jsonl" "write/resume per-run incremental journal",
      flVal "--shard" "I/N" "analyse deterministic shard I of N (1-based, e.g. 1/4)"
    ] ++ filterFlags ++ [previewFlag] ++ reportFlags ++ untrustedFlags
  | .diagnose => [flVal "--compare" "REC2.jsonl" "second recording to compare kernel selection against", flJson "emit JSON output to FILE (or stdout)"]
  | .perf => [flBool "--no-gpu" "no timing replay on the GPU", flJson "emit JSON output to FILE (or stdout)"]
  | .merge => [flVal "--out" "MERGED.json" "write merged JSON report to file (default: stdout)" ["-o", "--out", "--output"],
      flVal "--fail-on" "TIERS" "exit 1 when a non-suppressed finding has one of these tiers"]
  | .stream =>
    configFlags ++ [
      flVal "--pattern" "GLOB" "segment filename glob (default: *.jsonl)",
      flVal "--max-pending" "N" "max queued closed segments before dropping oldest (default: 8)",
      flVal "--settle" "SEC" "seconds an open segment must be idle before analysis",
      flVal "--poll-interval" "SEC" "seconds between directory polls (default: 0.1)",
      flVal "--duration" "SEC" "stop polling after N seconds",
      flBool "--once" "analyse currently present segments and exit",
      flJson "write JSON summary to FILE (or stdout)",
      flVal "--fail-on" "TIERS" "exit 1 when a finding has one of these tiers"
    ] ++ commonStageFlags ++ stageExtraFlags ++ timeBudgetFlags
  | .verify => [
      flVal "--recording" "REC.jsonl" "recording path (default: path named by certificate)",
      flVal "--max-bytes" "N" "override memory limit in bytes",
      flVal "--max-steps" "N" "override per-thread step budget",
      flVal "--max-moves" "N" "override threadgroup move budget",
      flVal "--max-trace" "N" "override race trace event cap",
      flVal "--max-releases" "N" "override spin-wait release threadgroup cap"
    ]
  | .check =>
    configFlags ++ [codeFlag, flVal "--out" "REC.jsonl" "where to write the recording",
      flBool "--keep" "keep the recording after analysis", quietFlag] ++ recordExecFlags ++
    commonStageFlags ++ stageExtraFlags ++ diffexecFlags ++ [
      flBool "--live-validation" "run program under Metal shader and API validation",
      targetProfileFlag
    ] ++ incrementalFlags ++ timeBudgetFlags ++ filterFlags ++ [previewFlag] ++ reportFlags
  | .kernel =>
    configFlags ++ [
      flVal "--spec" "LAUNCH.json" "JSON launch-spec file",
      flBool "--auto" "synthesize grid, threadgroup, and buffers from AIR ABI",
      flVal "--abi-schema" "FILE" "host struct ABI schema (.json or C/C++ header)",
      flBool "--tg-sweep" "sweep legal threadgroup sizes in Stage B",
      flVal "--batch" "SPECS.jsonl" "check a JSONL stream of launch specs in one run",
      flBool "--findings-v1" "with --batch, emit a standard findings-v1 JSON document",
      flBool "--list-kernels" "list compute kernels and argument slots and exit",
      flVal "--kernel" "NAME" "the kernel function",
      flVal "--grid" "X[,Y,Z]" "threads in the grid (or threadgroups with --dispatch-kind threadgroups)",
      flVal "--threadgroup" "X[,Y,Z]" "threads per threadgroup",
      flVal "--dispatch-kind" "{threads,threadgroups}" "whether --grid counts threads or threadgroups",
      flMulti "--buf" "NAME=SHAPE:DTYPE[:FILL]" "buffer argument descriptor (repeatable)",
      flMulti "--fc" "INDEX=TYPE:VALUE" "function constant binding (repeatable)",
      flMulti "--tgmem" "INDEX=BYTES" "threadgroup memory binding length in bytes (repeatable)",
      flMulti "--tex" "INDEX=WxH[xD][:FMT[:TYPE]]" "texture argument descriptor (repeatable)",
      flBool "--msl-matrix" "compile FILE.metal across local MSL standards/fast-math targets",
      flVal "--matrix-stds" "STD,..." "comma-separated MSL standards for --msl-matrix",
      flBool "--matrix-fast-math" "compile both strict and fast-math cells in --msl-matrix",
      flBool "--matrix-verify" "run AIR IR verification on each --msl-matrix cell",
      flBool "--matrix-lean-parse" "check Lean AIR parsing on each --msl-matrix cell",
      flMulti "--include" "DIR" "header search directory for #include (repeatable)" ["-I", "--include"],
      flMulti "--define" "NAME[=VALUE]" "preprocessor macro definition (repeatable)" ["-D", "--define"],
      flVal "--std" "VER" "Metal language version, e.g. metal3.2 or 4.0",
      flVal "--math-mode" "{safe,relaxed,fast}" "Metal math mode",
      flVal "--fp32-math" "{fast,precise}" "Metal fp32 math function precision",
      flMulti "--compile-flag" "FLAG" "extra flag passed to the Metal compiler (repeatable)",
      flVal "--compile-commands" "FILE|DIR" "path to compile_commands.json",
      flMulti "--xcconfig" "FILE.xcconfig" "Xcode .xcconfig file (repeatable)",
      flBool "--watch" "re-run whenever shader or headers change",
      flVal "--watch-interval" "SEC" "poll interval in seconds for --watch",
      flMulti "--watch-include" "PATH" "extra path to watch with --watch (repeatable)"
    ] ++ commonStageFlags ++ diffexecFlags ++ timeBudgetFlags ++ [previewFlag] ++ reportFlags
  | .exportCmd => [
      seqFlag, flVal "--seq-b" "M" "second launch sequence number for a 2-launch repro bundle",
      flVal "--relation" "{concurrent-encoder,same-encoder,cross-cb}" "encoder relation for --seq-b pair bundles",
      flVal "--fingerprint" "ID" "select the launch by a finding's fingerprint",
      pidFlag, flVal "--out" "DIR" "bundle output folder", airFlag, noMinFlag,
      flBool "--gputrace" "replay inside a Metal GPU capture and write .gputrace"
    ]
  | .setup => [
      flMulti "--mlx-air" "VERSION" "fetch and compile MLX kernel sources (repeatable)",
      flBool "--lean" "build the Lean executables and proofs",
      flMulti "--python" "PY" "check that this interpreter can be recorded (repeatable)",
      flBool "--rebuild" "rebuild the recorder dylib",
      flBool "--force" "recompile MLX AIR even if present",
      flVal "--jobs" "N" "parallel compiler processes"
    ]
  | .doctor => [flBool "--probes" "also run per-run GPU validation and ordering canaries", flJson "write doctor check results as JSON"]
  | .env => [flVal "--out" "REC.jsonl" "recording path"]
  | .selftest => [flBool "--full" "run all gate cases", flBool "--share" "print a path-free summary for platform reports",
      flBool "--conformance" "run the MSL/WGSL conformance suite",
      flBool "--no-gpu" "with --conformance, run Lean evaluator checks without GPU replay"]
  | .clean => [flBool "--recordings" "raw recordings (out/recordings)", flBool "--cache" "derived caches (out/cache)",
      flBool "--results" "findings and reports (out/results)",
      flVal "--older-than" "DAYS" "only entries not modified for DAYS days", flBool "--yes" "really delete"]
  | .recKernels => [flVal "--top-n" "N" "limit kernel census to the top N kernels"]
  | .recRedact => [flBool "--redact-payloads" "strip large buffer snapshots"]
  | .recRotate => [flVal "--recording" "BASE.jsonl" "the server's initial MTLREC_OUT path",
      flVal "--to" "NEXT.jsonl" "path for the next recording segment"]
  | .recPack => [flVal "--out" "PACK.tar.gz" "output archive path",
      flBool "--redact-weights" "strip large buffer snapshots and mark them inexact",
      flVal "--weight-min-bytes" "BYTES" "minimum buffer size redacted by --redact-weights"]
  | .recUnpack => [flVal "--out" "DIR" "destination folder"]
  | .report => [flVal "--diagnostics" "DIAG.json|REC.jsonl" "attach operational diagnostics to markdown/html reports",
      flVal "--perf" "REC.perf.jsonl" "attach performance facts to markdown/html reports", formatFlag]
  | .diff => [
      flVal "--fail-on" "TIERS" "exit 1 when added findings or upward tier moves land in TIERS",
      flBool "--fail-on-coverage-drop" "exit 3 when coverage drops or new gaps appear",
      flBool "--include-suppressed" "include suppressed findings in comparison",
      flVal "--format" "{text,markdown}" "stdout format: text or markdown",
      flVal "--markdown" "FILE" "also write PR-comment Markdown summary to FILE",
      flVal "--max-baseline-age" "DAYS" "warn when baseline is older than DAYS days",
      flJson "write the diff as JSON to FILE (or stdout)"
    ]
  | .osvExport => [flVal "--out" "PATH" "output file or directory (with --dir)" ["-o", "--out"],
      flBool "--dir" "write one <ID>.json advisory file per bug into --out"]
  | .osvCheck => [flMulti "--version" "LIB=VER" "library version to check (repeatable)",
      flJson "write check results as JSON", flBool "--fail-on-match" "exit 1 when any checked version matches a known bug"]
  | .reportFp => [seqFlag, flVal "--fingerprint" "ID" "select the launch by finding fingerprint",
      pidFlag, flVal "--out" "DIR" "output folder", airFlag, noMinFlag,
      flOpt "--archive" "true" "FILE" "pack bundle and report into a .tar.gz or .zip archive"]
  | .nanOrigin => [codeFlag, flBool "--instr" "run origin launch in interpreter and name NaN/Inf instructions",
      flBool "--keep" "keep the recording of a program", quietFlag, timeoutFlag]
  | .prove => [
      flMulti "--define" "NAME[=VAL]" "preprocessor macro for compiling .metal (repeatable)" ["-D", "--define"],
      fcMultiFlag, flVal "--jobs" "N" "parallel CaDiCaL workers for sliced goals",
      flBool "--slice" "force per-goal sliced solving", flBool "--no-slice" "disable per-goal slicing",
      flBool "--no-cache" "disable the local LRAT proof cache",
      flVal "--cert" "DIR" "save checked certificate into DIR",
      flVal "--check-cert" "DIR" "check a saved certificate instead of solving",
      flBool "--gpu" "replay a counterexample on the GPU",
      flVal "--timeout" "S" "SAT time limit in seconds (default 60)",
      flVal "--conflicts" "N" "CaDiCaL conflict limit per goal/slice",
      flMulti "--only" "PATTERN" "check only slices matching PATTERN (repeatable)",
      maxUnrollFlag, flVal "--equiv" "FILE2.metal" "prove equivalence against a second kernel",
      flVal "--equiv-tier" "{bit-exact,ideal-real}" "equivalence tier for --equiv",
      flVal "--kernel2" "NAME" "kernel entry point name in --equiv",
      flMulti "--uncompared" "NAME" "buffer excluded from --equiv output comparison (repeatable)",
      flVal "--samples" "N" "random inputs run before solving (default 16)",
      flVal "--seed" "N" "seed of the random inputs",
      flJson "write the result as JSON to FILE (or stdout)"
    ]
  | .verifyOpt => [
      flVal "--kernel" "NAME" "baseline kernel entry point name",
      flVal "--kernel2" "NAME" "candidate kernel entry point name",
      flVal "--grid" "X[,Y[,Z]]" "grid dimensions (threads)",
      flVal "--threadgroup" "X[,Y[,Z]]" "threadgroup dimensions",
      flMulti "--buf" "NAME=SHAPE:DTYPE[:FILL]" "buffer binding specification (repeatable)",
      flMulti "--extra-shape" "GRID/THREADGROUP" "additional edge/tail launch shape (repeatable)",
      flMulti "--uncompared" "NAME" "scratch buffer excluded from comparison (repeatable)",
      flVal "--spec" "FILE" "optional explicit .spec file",
      flVal "--spec-sha256" "HEX" "pin expected effective spec SHA-256 hex digest",
      flVal "--mode" "{strict,fast}" "verification mode (default: strict)",
      flVal "--equiv-tier" "{bit-exact,ideal-real,bounded-error}" "equivalence tier",
      flMulti "--define" "NAME[=VAL]" "preprocessor macro for baseline (repeatable)" ["-D", "--define"],
      flMulti "--define2" "NAME[=VAL]" "preprocessor macro for candidate only (repeatable)",
      fcMultiFlag, flMulti "--tgmem" "INDEX=BYTES" "threadgroup memory size in bytes (repeatable)",
      flMulti "--include" "DIR" "include directory for .metal compilation (repeatable)" ["-I", "--include"],
      flBool "--no-fast-math" "compile with -fno-fast-math",
      flVal "--timeout" "S" "per-stage timeout in seconds (default 60)",
      flVal "--samples" "N" "random pre-SAT samples (default 16)",
      flVal "--seed" "N" "random seed (default 1)", maxUnrollFlag,
      flBool "--reject-suspect" "also reject on SUSPECT safety findings",
      flBool "--reject-precision-risk" "also reject on PrecisionLint risks",
      flBool "--allow-noop" "allow kernels with no output writes in prove spec",
      flBool "--skip-prove" "skip Tier 3 formal proof",
      flVal "--atol" "FLOAT" "absolute tolerance for non-bit-exact diff",
      flVal "--rtol" "FLOAT" "relative tolerance for non-bit-exact diff",
      flBool "--report-bound" "emit tightest observed float error bound",
      flVal "--trace" "DIR" "validate candidate harness trace via Lean opt_trace_gate",
      flVal "--cpu-ref" "PATH" "sandboxed CPU reference CLI or .dylib",
      flVal "--cpu-ref-symbol" "SYM" "exported C symbol name for --cpu-ref .dylib",
      flBool "--dual-ad" "check forward/adjoint derivative consistency via wavecheck dual_ad",
      flVal "--fp-cert" "FILE" "optional explicit FP error certificate",
      flJson "write structured JSON verdict to FILE (or stdout)"
    ]
  | .explain => [
      flVal "--seq" "N" "the launch sequence number in the recording",
      flVal "--fingerprint" "ID" "select finding by fingerprint or unique hex prefix",
      flVal "--pid" "PID" "process ID when recording holds several",
      flVal "--finding" "K" "the K-th interpreter finding of the launch (default 1)",
      flVal "--last" "N" "instructions shown (default 30)",
      flBool "--patch" "also try an advisory AIR patch",
      flBool "--causal-slice" "highlight minimal backward SSA/sync causal chain",
      flJson "write explanation as JSON", previewFlag
    ]
  | .metallibAudit => [flVal "--kernel" "REGEX" "regex filter on function names" ["-k", "--kernel"],
      flMulti "--kind" "KIND" "filter by shader kind (kernel, vertex, fragment, mesh, ...)",
      flBool "--no-lints" "skip static AIR lints (container integrity only)",
      flJson "write findings-v1 JSON to FILE (or stdout)"]
  | .hwLitmus => [
      flVal "--from-histogram" "FILE" "evaluate recorded JSON litmus histogram(s) without GPU",
      flVal "--profile" "SLUG" "hardware profile slug (default: auto-detect host)",
      flVal "--iterations" "N" "litmus trials per GPU dispatch (default: 4096)" ["--iterations", "--trials"],
      flVal "--runs" "N" "independent GPU runs (default: 3)",
      flVal "--kinds" "LIST" "comma-separated litmus kinds", flVal "--scopes" "LIST" "comma-separated memory scopes",
      flVal "--orders" "LIST" "comma-separated memory orders", flVal "--fences" "LIST" "comma-separated fence kinds",
      flBool "--no-cache-thrash" "disable cache-line thrashing scratchpad",
      flJson "write JSON verdicts to FILE (or stdout)"
    ]
  | .verifyDet => [flVal "--mode" "{strict,bounded}" "strict (bit-exact DRF) or bounded (bounded-drift float atomics)",
      flJson "write JSON report to FILE (or stdout)"]
  | .webgpuGate => [flJson "write JSON verdict to FILE (or stdout)"]
  | .constTime => [flMulti "--secret-buf" "NAME" "secret buffer name or index (repeatable)",
      flJson "write JSON findings to FILE (or stdout)"]
  | .airReduce => [flVal "--target-line" "N" "1-based target instruction line to preserve",
      flVal "--out" "OUT.ll" "write reduced AIR to OUT.ll" ["-o", "--out"],
      flVal "--function" "NAME" "target function name in FILE.ll",
      flJson "write reduction summary JSON to FILE (or stdout)"]
  | .checkBatchInvariant => [flVal "--batch-size" "K" "batch size K (default: 4)",
      flJson "write JSON diff to FILE (or stdout)"]
  | .init => [flBool "--ci" "also generate .github/workflows/airlean.yml",
      flBool "--force" "overwrite existing .airlean.toml or workflow",
      flVal "--dir" "DIR" "target project directory (default: current directory)"]
  | .fuzz => [
      flVal "--target" "{torch,mlx}" "framework target for CPU-vs-GPU differential fuzzing",
      flVal "--ops" "OP,..." "comma-separated list of ops to fuzz for --target",
      flVal "--trials" "N" "number of fuzz trials (default: 8 for kernels, 4 for framework targets)",
      flVal "--seed" "N" "deterministic PRNG seed (default: 1)",
      flVal "--kernel" "NAME" "kernel entry point name for standalone .metal/.metallib fuzzing",
      flVal "--grid" "X[,Y,Z]" "grid dimensions for kernel fuzzing (default: 16,1,1)",
      flVal "--threadgroup" "X[,Y,Z]" "threadgroup dimensions for kernel fuzzing (default: 16,1,1)",
      flVal "--repeats" "N" "identical GPU replays per trial for nondeterminism detection (default: 2)",
      flBool "--no-gpu" "skip GPU replay during kernel fuzzing",
      flBool "--no-diffexec" "skip Stage D GPU-vs-interpreter output comparison",
      flVal "--python" "PY" "Python interpreter for --target torch|mlx",
      targetProfileFlag, previewFlag, flBool "--all" "also print SUSPECT findings",
      flJson "write fuzz results as JSON to FILE (or stdout)"
    ]
  | .lintReport => [flJson "write lint report JSON to FILE (or stdout)"]
  | .verifyReceipt => [flJson "write receipt verification JSON to FILE (or stdout)"]
  | .metalInfo => [flVal "--host-bin" "PATH" "path to airlean-metal-host binary",
      flJson "write Metal host info JSON to FILE (or stdout)"]
  | .wavecheck => [flJson "write wavecheck JSON result to FILE (or stdout)"]
  | _ => []

/-- Complete flag specification table for every subcommand. -/
def flagSpecsOf (sc : Subcommand) : List FlagSpec :=
  helpAndDiagFlags ++ extraFlagsOf sc

/-! ## Help Rendering -/

private def padRight (width : Nat) (s : String) : String :=
  if s.length < width then String.ofList (List.replicate (width - s.length) ' ') else "  "

private def formatHelpRow (name summary : String) : String :=
  s!"  {name}{padRight 24 name}{summary}"

private def formatFlagSpec (spec : FlagSpec) : String :=
  let namesStr := String.intercalate ", " spec.names
  let withMeta :=
    if spec.metavar.isEmpty then namesStr
    else match spec.kind with
      | .optValueFlag _ => s!"{namesStr} [{spec.metavar}]"
      | _ => s!"{namesStr} {spec.metavar}"
  s!"  {withMeta}{padRight 28 withMeta}{spec.help}"

private def topLevelCommandsHelp : List String :=
  "commands:" :: (commandTable.filter (·.path.length == 1)).map fun m =>
    formatHelpRow (String.intercalate " " m.path) m.summary

private def nestedSubcommandsHelp (sc : Subcommand) : List String :=
  let p := sc.cmdPath
  let kids := commandTable.filter fun m => m.path.length == p.length + 1 && m.path.take p.length == p
  if kids.isEmpty then []
  else "actions:" :: kids.map fun m => formatHelpRow (m.path.getLastD "") m.summary

private def renderHelpBody (cmdPath : List String) : String :=
  match Subcommand.ofPath? cmdPath with
  | none =>
    let label := if cmdPath.isEmpty then "airlean" else "airlean " ++ String.intercalate " " cmdPath
    s!"{label} [options]\n\nunknown command '{label}'; run `airlean --help` for commands."
  | some sc =>
    let pos := sc.positionalUsage
    let usageTail := if pos.isEmpty then s!"{sc.progName} [options]" else s!"{sc.progName} [options] {pos}"
    let extraSection := match sc with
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

private def findFlagVal (key : String) (xs : List (String × String)) : Option String :=
  (xs.find? fun (k, _) => normalizeFlagKey k == key).map (·.2)

private def findMultiFlagVals (key : String) (xs : List (String × List String)) : List String :=
  ((xs.find? fun (k, _) => normalizeFlagKey k == key).map (·.2)).getD []

/-- Return `true` iff flag `name` (with or without leading `--`) is present on `c`. -/
def ParsedCmd.hasFlag (c : ParsedCmd) (name : String) : Bool :=
  let key := normalizeFlagKey name
  (findFlagVal key c.flags).isSome || !(findMultiFlagVals key c.multiFlags).isEmpty

/-- Return the string value of flag `name` (with or without leading `--`), if set (including last value of a repeatable flag). -/
def ParsedCmd.getFlag? (c : ParsedCmd) (name : String) : Option String :=
  let key := normalizeFlagKey name
  (findFlagVal key c.flags) <|> (findMultiFlagVals key c.multiFlags).getLast?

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
  | x :: rest => let (pre, post) := splitPassthrough rest; (x :: pre, post)

private def isHelpToken (tok : String) : Bool := tok == "-h" || tok == "--help"

private def upsertFlag (k v : String) : List (String × String) → List (String × String)
  | [] => [(k, v)]
  | (k', v') :: rest => if k' == k then (k, v) :: rest else (k', v') :: upsertFlag k v rest

private def appendMultiFlag (k v : String) : List (String × List String) → List (String × List String)
  | [] => [(k, [v])]
  | (k', vs) :: rest => if k' == k then (k, vs ++ [v]) :: rest else (k', vs) :: appendMultiFlag k v rest

private def findSpecByName (name : String) (specs : List FlagSpec) : Option FlagSpec :=
  specs.find? (·.names.contains name)

/-- Split `"--flag=val"` on the first `'='`. Returns `none` if no `'='` is present. -/
private def splitEquals (tok : String) : Option (String × String) :=
  match tok.splitOn "=" with
  | [_] | [] => none
  | k :: rest => some (k, String.intercalate "=" rest)

/-- Check for attached short flag values like `-DFOO=1`, `-I/inc`, `-oout.json`, `-cprint(1)`, `-kpat`. -/
private def matchAttachedShort (specs : List FlagSpec) (tok : String) : Option (FlagSpec × String) :=
  if tok.startsWith "-" && !tok.startsWith "--" && tok.length > 2 then
    match findSpecByName (tok.take 2).toString specs with
    | some spec => if spec.kind == .boolFlag then none else some (spec, (tok.drop 2).toString)
    | none => none
  else none

/-- Resolve the best-effort `cmdPath` from tokens before `"--"` when `--help` is present. -/
private def inferHelpCmdPath : List String → List String
  | [] => []
  | "--config" :: _ :: rest => inferHelpCmdPath rest
  | tok :: rest =>
    if tok.startsWith "-" then inferHelpCmdPath rest
    else match Subcommand.ofPath? [tok] with
      | none => []
      | some sc =>
        if !sc.hasNestedSubcommands then sc.cmdPath
        else match rest.find? (!·.startsWith "-") with
          | some t => (Subcommand.ofPath? (sc.cmdPath ++ [t])).map (·.cmdPath) |>.getD sc.cmdPath
          | none => sc.cmdPath

/-- Parse top-level options appearing before the subcommand name. -/
private def parseRootPrefix (flags : List (String × String)) :
    List String → Except String (Option Subcommand × List (String × String) × List String × Bool)
  | [] => .ok (none, flags, [], false)
  | "--version" :: _ => .ok (none, flags, [], true)
  | "--debug" :: rest => parseRootPrefix (upsertFlag "--debug" "true" flags) rest
  | "--no-config" :: rest => parseRootPrefix (upsertFlag "--no-config" "true" flags) rest
  | "--config" :: val :: rest => parseRootPrefix (upsertFlag "--config" val flags) rest
  | "--config" :: [] => .error "option '--config' requires a value"
  | tok :: rest =>
    if tok.startsWith "--config=" then
      parseRootPrefix (upsertFlag "--config" (tok.drop 9).toString flags) rest
    else if tok.startsWith "-" && tok != "-" then
      .error s!"unrecognized option '{tok}' for 'airlean'"
    else match Subcommand.ofPath? [tok] with
      | some sc => .ok (some sc, flags, rest, false)
      | none => .error s!"unknown command '{tok}' (run 'airlean --help' for usage)"

/-- Parse nested subcommand (`rec <action>` or `osv <action>`), collecting any intermediate `--debug`. -/
private def resolveNested (parent : Subcommand) (flags : List (String × String)) :
    List String → Except String (Subcommand × List (String × String) × List String)
  | [] => .ok (parent, flags, [])
  | "--debug" :: rest => resolveNested parent (upsertFlag "--debug" "true" flags) rest
  | tok :: rest =>
    if tok.startsWith "-" && tok != "-" then
      .error s!"unrecognized option '{tok}' for '{parent.progName}'"
    else match Subcommand.ofPath? (parent.cmdPath ++ [tok]) with
      | some child => .ok (child, flags, rest)
      | none => .error s!"unknown subcommand '{tok}' for '{parent.progName}'"

private def recordFlag (spec : FlagSpec) (val : String)
    (flags : List (String × String)) (multiFlags : List (String × List String)) :
    List (String × String) × List (String × List String) :=
  match spec.kind with
  | .multiValueFlag => (flags, appendMultiFlag spec.canonical val multiFlags)
  | _ => (upsertFlag spec.canonical val flags, multiFlags)

private def tryAttachedShort (sc : Subcommand) (specs : List FlagSpec) (tok errName : String)
    (flags : List (String × String)) (multiFlags : List (String × List String)) :
    Except String (List (String × String) × List (String × List String)) :=
  match matchAttachedShort specs tok with
  | some (spec, attachedVal) => .ok (recordFlag spec attachedVal flags multiFlags)
  | none => .error s!"unrecognized option '{errName}' for '{sc.progName}'"

/-- Parse flags and positional arguments for a resolved `Subcommand` (structural recursion on `tokens`). -/
private def parseSubcommandArgs (sc : Subcommand) (specs : List FlagSpec)
    (positionals : List String) (flags : List (String × String))
    (multiFlags : List (String × List String)) :
    List String → Except String (List String × List (String × String) × List (String × List String))
  | [] => .ok (positionals.reverse, flags, multiFlags)
  | tok :: rest =>
    if tok == "-" || !tok.startsWith "-" then
      parseSubcommandArgs sc specs (tok :: positionals) flags multiFlags rest
    else match splitEquals tok with
      | some (flagName, flagVal) =>
        match findSpecByName flagName specs with
        | some spec =>
          if spec.kind == .boolFlag then .error s!"option '{flagName}' does not take a value"
          else
            let (f, m) := recordFlag spec flagVal flags multiFlags
            parseSubcommandArgs sc specs positionals f m rest
        | none => do
          let (f, m) ← tryAttachedShort sc specs tok flagName flags multiFlags
          parseSubcommandArgs sc specs positionals f m rest
      | none =>
        match findSpecByName tok specs with
        | some spec =>
          match spec.kind with
          | .boolFlag =>
            parseSubcommandArgs sc specs positionals (upsertFlag spec.canonical "true" flags) multiFlags rest
          | .valueFlag | .multiValueFlag =>
            match rest with
            | [] => .error s!"option '{tok}' requires a value"
            | val :: rest' =>
              let (f, m) := recordFlag spec val flags multiFlags
              parseSubcommandArgs sc specs positionals f m rest'
          | .optValueFlag defaultVal =>
            match rest with
            | [] =>
              parseSubcommandArgs sc specs positionals (upsertFlag spec.canonical defaultVal flags) multiFlags []
            | val :: rest' =>
              let wouldStealRequiredPos :=
                val != "-" && !val.startsWith "-" && positionals.length + rest'.length < sc.minPositionals
              if !wouldStealRequiredPos && (val == "-" || !val.startsWith "-") then
                parseSubcommandArgs sc specs positionals (upsertFlag spec.canonical val flags) multiFlags rest'
              else
                parseSubcommandArgs sc specs positionals (upsertFlag spec.canonical defaultVal flags) multiFlags (val :: rest')
        | none => do
          let (f, m) ← tryAttachedShort sc specs tok tok flags multiFlags
          parseSubcommandArgs sc specs positionals f m rest

/-- Total pure CLI argument parser for AIRLean. -/
def parseCliArgs (args : List String) : Except String ParsedCmd :=
  match args with
  | [] => .ok { showHelp := true }
  | _ =>
    let (beforeDash, passthrough) := splitPassthrough args
    if beforeDash.any isHelpToken then
      .ok { cmdPath := inferHelpCmdPath beforeDash, passthrough, showHelp := true }
    else do
      match ← parseRootPrefix [] beforeDash with
      | (_, flags, _, true) => .ok { flags, passthrough, showVersion := true }
      | (none, flags, _, false) => .ok { flags, passthrough, showHelp := true }
      | (some sc0, flags0, rest0, false) =>
        let (sc, flags1, rest1) ←
          if sc0.hasNestedSubcommands then resolveNested sc0 flags0 rest0
          else .ok (sc0, flags0, rest0)
        if sc0.hasNestedSubcommands && sc == sc0 then
          .ok { cmdPath := sc.cmdPath, flags := flags1, passthrough, showHelp := true }
        else
          let (positionals, flags, multiFlags) ← parseSubcommandArgs sc (flagSpecsOf sc) [] flags1 [] rest1
          .ok { cmdPath := sc.cmdPath, positionals, flags, multiFlags, passthrough }

/-! ## Headline Theorems (Standard 3 Axioms Only, Zero `sorry`, Zero `partial def`) -/

private theorem splitPassthrough_append_help (pre post : List String) (hno : "--" ∉ pre) :
    "--help" ∈ (splitPassthrough (pre ++ ["--help"] ++ post)).1 := by
  induction pre with
  | nil => simp [splitPassthrough]
  | cons x xs ih =>
    simp only [List.mem_cons, not_or] at hno
    have hx : x ≠ "--" := fun h => hno.1 h.symm
    simp only [List.cons_append, splitPassthrough, hx]
    exact List.mem_cons_of_mem x (ih hno.2)

/-- Headline theorem 1: passing `--help` before `--` always returns `.ok` with `showHelp = true`. -/
theorem parseCliArgs_help_flag (pre post : List String) (hno : "--" ∉ pre) :
    ∃ res, parseCliArgs (pre ++ ["--help"] ++ post) = .ok res ∧ res.showHelp = true := by
  have hany : (splitPassthrough (pre ++ ["--help"] ++ post)).1.any isHelpToken = true :=
    List.any_eq_true.mpr ⟨"--help", splitPassthrough_append_help pre post hno, rfl⟩
  unfold parseCliArgs
  cases hargs : pre ++ ["--help"] ++ post with
  | nil => cases pre <;> simp at hargs
  | cons a as =>
    rw [hargs] at hany
    simp only [hany, ↓reduceIte]
    exact ⟨_, rfl, rfl⟩

/-- Headline theorem 2: passing `--version` at top level returns `.ok` with `showVersion = true`. -/
theorem parseCliArgs_version_flag :
    ∃ res, parseCliArgs ["--version"] = .ok res ∧ res.showVersion = true := ⟨_, rfl, rfl⟩

/-- Headline theorem 3: `parseCliArgs` is deterministic (pure function of its argument list). -/
theorem parseCliArgs_deterministic (args1 args2 : List String) (h : args1 = args2) :
    parseCliArgs args1 = parseCliArgs args2 := congrArg parseCliArgs h

/-- Headline theorem 5: `renderHelp` always starts with `"usage: "`. -/
theorem renderHelp_contains_usage (cmdPath : List String) :
    (renderHelp cmdPath).startsWith "usage: " = true := by
  unfold renderHelp; rw [String.startsWith_string_iff]; exact ⟨(renderHelpBody cmdPath).toList, by simp⟩

/-- Helper: `renderHelp` is never empty for any `cmdPath`. -/
theorem renderHelp_nonempty (cmdPath : List String) :
    !(renderHelp cmdPath).isEmpty = true := by
  unfold renderHelp
  have h : ("usage: " ++ renderHelpBody cmdPath) ≠ "" := fun heq => by
    have hlen := congrArg String.length heq
    rw [String.length_append] at hlen
    have : ("usage: ").length = 7 := rfl
    have : "".length = 0 := rfl
    omega
  simp [String.isEmpty, h]

/-- Headline theorem 4: every registered command in `allContractCommands` has non-empty help text. -/
theorem allContractCommands_nonempty :
    allContractCommands.all (fun sc => !(renderHelp sc.cmdPath).isEmpty) = true :=
  List.all_eq_true.mpr fun sc _ => renderHelp_nonempty sc.cmdPath

/-- Headline theorem 6: empty argument list cleanly shows help (`showHelp = true`). -/
theorem parseCliArgs_empty_shows_help :
    ∃ res, parseCliArgs [] = .ok res ∧ res.showHelp = true := ⟨_, rfl, rfl⟩

end AIRLean.Native.CliArgs
