/-!
# Pure Lean 4 CLI Argument Parser & Help Renderer (`AIRLean.Native.CliArgs`)

100% pure, total Lean 4 CLI argument parser and argparse-compatible `--help` renderer
covering every core CLI command and option flag in `tests/api-v1.json`,
plus the native CLI utilities (`lint-report`, `metal-info`).

TCB / proof invariants:
- Zero `sorry`, zero `partial def`, zero `unsafe`/`extern`/`implemented_by`/`native_decide`.
- Standard 3 axioms only (`propext`, `Classical.choice`, `Quot.sound`).

Basic parser helper lemmas (checked by `AxiomAudit.lean`):
- `parseCliArgs_help_flag`, `parseCliArgs_version_flag`,
  `allContractCommands_nonempty`, `renderHelp_contains_usage`, `parseCliArgs_empty_shows_help`.
-/

namespace AIRLean.Native.CliArgs

/-! ## Subcommand Registry -/

/-- Every AIRLean CLI command (core Metal bug-finding commands plus native utilities). -/
inductive Subcommand where
  | root | check | analyze | record | diagnose | perf | merge | stream | verify
  | kernel | exportCmd | setup | doctor | env | demo | selftest | clean
  | recCmd | recInfo | recValidate | recKernels | recRedact | recRotate | recPack | recUnpack
  | report | diff | reportFp | nanOrigin
  | explain | metallibAudit | completion | init | fuzz
  | lintReport | metalInfo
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
  { cmd := .verify, path := ["verify"], pos := "CERT.json [CERT.json ...]", minPos := 1, summary := "re-check witness certificates written by --witness" },
  { cmd := .kernel, path := ["kernel"], pos := "[FILE.metal|FILE.metallib]", minPos := 1, summary := "check one Metal kernel or .metallib launch" },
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
  { cmd := .reportFp, path := ["report-fp"], pos := "REC.jsonl", minPos := 1, summary := "write an attachable false-positive report folder" },
  { cmd := .nanOrigin, path := ["nan-origin"], pos := "LAUNCHES.json", minPos := 1, summary := "find the first launch that made NaN or Inf from finite inputs (from prepared launches JSON)" },
  { cmd := .explain, path := ["explain"], pos := "REC.jsonl", minPos := 1, summary := "show the instructions a finding's witness thread ran" },
  { cmd := .metallibAudit, path := ["metallib-audit"], pos := "FILE.metallib", minPos := 1, summary := "whole-archive .metallib integrity & static AIR lint audit" },
  { cmd := .completion, path := ["completion"], pos := "{bash,zsh,fish}", minPos := 1, summary := "print shell completion script for bash, zsh, or fish" },
  { cmd := .init, path := ["init"], summary := "detect project type and generate .airlean.toml" },
  { cmd := .fuzz, path := ["fuzz"], pos := "[FILE.metal|FILE.metallib]", summary := "differential fuzzer for Metal kernels or PyTorch MPS / MLX ops (Lean fuzzcheck)" },
  { cmd := .lintReport, path := ["lint-report"], pos := "FINDINGS.json REPORT.md", minPos := 2, summary := "lint a Markdown report against findings-v1 ground truth", aliases := [["report-lint"]] },
  { cmd := .metalInfo, path := ["metal-info"], summary := "query native Metal GPU device properties via airlean-metal-host" }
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

/-- All registered CLI commands (36 commands total, including native utilities). -/
def allContractCommands : List Subcommand := commandTable.map (·.cmd)

/-- Whether a top-level command takes a nested subcommand (`rec`). -/
def Subcommand.hasNestedSubcommands : Subcommand → Bool
  | .recCmd => true
  | _ => false

def Subcommand.positionalUsage (sc : Subcommand) : String := (metaOf sc).pos
def Subcommand.summary (sc : Subcommand) : String := (metaOf sc).summary
private def Subcommand.minPositionals (sc : Subcommand) : Nat := (metaOf sc).minPos

/-! ## Option / Flag Specifications -/

inductive FlagKind where
  | boolFlag | valueFlag | optValueFlag (defaultVal : String) | eqOrBoolFlag (defaultVal : String) | multiValueFlag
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
private def flJsonBool (help : String) : FlagSpec :=
  { canonical := "--json", names := ["--json"], kind := .eqOrBoolFlag "-", metavar := "FILE", help }

/-! ### Reusable Flag Groups -/

private def helpAndDiagFlags : List FlagSpec := [
  flBool "--help" "show this help message and exit" ["-h", "--help"]
]

private def commonStageFlags : List FlagSpec := [
  flBool "--no-gpu" "skip stage A (GPU validation replay)",
  flBool "--no-sem" "skip stage B (the Lean evaluator)",
  flVal "--repeats" "N" "identical GPU replays used to detect nondeterminism (default 3)",
  flVal "--workers" "N" "parallel stage B processes (default 8)"
]

private def stageExtraFlags : List FlagSpec := [
  flBool "--symbolic" "also run the symbolic all-threads stage (LeanEval.symb)",
  flBool "--no-hazard" "skip the inter-dispatch checks (AIRLean.Hazard)",
  flBool "--apple-air" "also disassemble and analyse Apple code under /System/"
]

private def timeBudgetFlags : List FlagSpec := [
  flVal "--max-per-kernel" "N" "run stage B on at most N launch signatures per kernel",
  flVal "--max-steps" "N" "per-thread step budget in stage B",
  flVal "--seed" "N" "deterministic PRNG seed",
  flVal "--cadical" "PATH" "path to CaDiCaL SAT solver binary for stage C",
  flVal "--host-bin" "PATH" "path to airlean-metal-host binary",
  flBool "--quick" "faster partial run (--max-per-kernel 2, fewer threadgroups)"
]

private def filterFlags : List FlagSpec := [
  flMulti "--kernel" "GLOB" "validate and report only launches of kernels matching GLOB (repeatable)",
  flMulti "--skip-kernel" "GLOB" "leave out launches of kernels matching GLOB (repeatable)"
]

private def diffexecFlags : List FlagSpec := [
  flBool "--diffexec" "run stage D differential execution (GPU vs AIR interpreter)",
  flBool "--no-diffexec" "disable stage D differential execution",
  flVal "--diffexec-max" "N" "launches compared by stage D with --diffexec (default 50)"
]

private def previewFlag : FlagSpec :=
  flBool "--preview" "let preview checkers report above SUSPECT"

private def formatFlag : FlagSpec :=
  flMulti "--format" "FMT[:FILE]" "write findings as sarif, junit, github, suppress, markdown, html, or xcode (repeatable)"

private def targetProfileFlag : FlagSpec :=
  flVal "--target-profile" "SLUG" "target Apple Silicon hardware profile slug (e.g. apple-m4-pro-macos-27.2-26b123)"

private def reportFlags : List FlagSpec := [
  flBool "--allow-empty" "a recording without launches is not an error (exit 0, not 3)",
  flVal "--fail-on" "TIERS" "exit 1 when a finding has one of these comma-separated tiers",
  flVal "--report" "FILE.md" "write a Markdown report",
  flJson "write the findings JSON document to FILE (or stdout when omitted or '-')",
  flBool "--all" "also print SUSPECT findings",
  formatFlag,
  flVal "--suppress" "FILE" "suppression file (.airlean-suppress.toml)",
  flVal "--require-coverage" "FRACTION" "exit 3 when fewer than FRACTION launches have full coverage",
  flBool "--strict-complete" "exit 3 whenever any active analysis stage is incomplete or not_run"
]

private def untrustedFlags : List FlagSpec := [
  flBool "--untrusted" "validate recording, disable GPU execution unless --allow-gpu",
  flBool "--allow-gpu" "with --untrusted, still run stage A on this Mac's GPU"
]

private def quietFlag : FlagSpec := flBool "--quiet" "do not show the recorded program's stdout/stderr" ["-q", "--quiet"]
private def timeoutFlag : FlagSpec := flVal "--timeout" "SECONDS" "stop the program after SECONDS"
private def codeFlag : FlagSpec := flVal "--code" "CODE" "Python code to run" ["-c", "--code"]
private def seqFlag : FlagSpec := flVal "--seq" "N" "the launch's sequence number"

private def extraFlagsOf : Subcommand → List FlagSpec
  | .root => [flBool "--version" "show program's version number and exit"]
  | .record => [codeFlag, flVal "--out" "OUT.jsonl" "where to write the recording (alternative to positional OUT.jsonl)",
      quietFlag, flBool "--no-snapshot" "do not record buffer contents", timeoutFlag,
      flBool "--allow-empty" "a recording without launches is not an error"]
  | .analyze =>
    commonStageFlags ++ stageExtraFlags ++ diffexecFlags ++ [
      targetProfileFlag
    ] ++ timeBudgetFlags ++ [
      flVal "--shard" "I/N" "analyse deterministic shard I of N (1-based, e.g. 1/4)"
    ] ++ filterFlags ++ [previewFlag] ++ reportFlags ++ untrustedFlags
  | .diagnose => [flVal "--compare" "REC2.jsonl" "second recording to compare kernel selection against", flJson "emit JSON output to FILE (or stdout)"]
  | .perf => [flJsonBool "emit JSON output (or --json=FILE)"]
  | .merge => [flVal "--out" "MERGED.json" "write merged JSON report to file (default: stdout)" ["-o", "--out", "--output"],
      flVal "--fail-on" "TIERS" "exit 1 when a non-suppressed finding has one of these tiers"]
  | .stream =>
    [
      flVal "--max-pending" "N" "max queued closed segments before dropping oldest (default: 8)",
      flJson "write JSON summary to FILE (or stdout)",
      flVal "--fail-on" "TIERS" "exit 1 when a finding has one of these tiers"
    ] ++ commonStageFlags ++ stageExtraFlags ++ timeBudgetFlags
  | .verify => [
      flVal "--recording" "REC.jsonl" "recording path (default: path named by certificate)",
      flVal "--max-bytes" "N" "override memory limit in bytes",
      flVal "--max-steps" "N" "override per-thread step budget",
      flVal "--max-moves" "N" "override threadgroup move budget",
      flVal "--max-trace" "N" "override race trace event cap",
      flVal "--max-releases" "N" "override spin-wait release threadgroup cap",
      flJsonBool "write verification result JSON (or --json=FILE)"
    ]
  | .check =>
    [codeFlag, flVal "--out" "REC.jsonl" "where to write the recording",
      flBool "--keep" "keep the recording after analysis", quietFlag,
      flBool "--no-snapshot" "do not record buffer contents", timeoutFlag] ++
    commonStageFlags ++ stageExtraFlags ++ diffexecFlags ++ [
      targetProfileFlag
    ] ++ timeBudgetFlags ++ filterFlags ++ [previewFlag] ++ reportFlags
  | .kernel =>
    [
      flBool "--auto" "synthesize grid, threadgroup, and buffers from AIR ABI",
      flVal "--abi-schema" "FILE" "host struct ABI schema (.json)",
      flBool "--tg-sweep" "sweep legal threadgroup sizes in Stage B",
      flBool "--list-kernels" "list compute kernels and argument slots and exit",
      flVal "--kernel" "NAME" "the kernel function",
      flVal "--grid" "X[,Y,Z]" "threads in the grid (or threadgroups with --dispatch-kind threadgroups)",
      flVal "--threadgroup" "X[,Y,Z]" "threads per threadgroup",
      flVal "--dispatch-kind" "{threads,threadgroups}" "whether --grid counts threads or threadgroups",
      flMulti "--fc" "INDEX=TYPE:VALUE" "function constant binding (repeatable)",
      flMulti "--tgmem" "INDEX=BYTES" "threadgroup memory binding length in bytes (repeatable)",
      flVal "--buffer-sizes" "BYTES,..." "comma-separated buffer sizes in bytes for standalone kernel buffers",
      flBool "--msl-matrix" "compile FILE.metal across local MSL standards",
      flVal "--matrix-stds" "STD,..." "comma-separated MSL standards for --msl-matrix",
      flMulti "--include" "DIR" "header search directory for #include (repeatable)" ["-I", "--include"],
      flMulti "--define" "NAME[=VALUE]" "preprocessor macro definition (repeatable)" ["-D", "--define"],
      flVal "--std" "VER" "Metal language version, e.g. metal3.2 or 4.0",
      flVal "--math-mode" "{safe,relaxed,fast}" "Metal math mode",
      flVal "--fp32-math" "{fast,precise}" "Metal fp32 math function precision",
      flMulti "--compile-flag" "FLAG" "extra flag passed to the Metal compiler (repeatable)",
      flBool "--no-gpu" "skip stage A (GPU validation replay)",
      flBool "--no-sem" "skip stage B (the Lean evaluator)",
      flVal "--repeats" "N" "identical GPU replays used to detect nondeterminism (default 3)",
      flBool "--symbolic" "also run the symbolic all-threads stage (LeanEval.symb)",
      flBool "--diffexec" "run stage D differential execution (GPU vs AIR interpreter)",
      flBool "--no-diffexec" "disable stage D differential execution",
      flVal "--max-steps" "N" "per-thread step budget in stage B",
      flVal "--seed" "N" "deterministic PRNG seed",
      flVal "--cadical" "PATH" "path to CaDiCaL SAT solver binary for stage C",
      flVal "--host-bin" "PATH" "path to airlean-metal-host binary",
      flBool "--quick" "faster partial run (fewer threadgroups)",
      previewFlag, targetProfileFlag,
      flVal "--fail-on" "TIERS" "exit 1 when a finding has one of these comma-separated tiers",
      flJsonBool "write the findings JSON document (or --json=FILE)",
      flBool "--strict-complete" "exit 3 whenever any active analysis stage is incomplete or not_run"
    ]
  | .exportCmd => [
      seqFlag, flVal "--out" "DIR" "bundle output folder"
    ]
  | .setup => [
      flBool "--lean" "build the Lean executables and proofs",
      flMulti "--python" "PY" "check that this interpreter can be recorded (repeatable)",
      flBool "--force" "rebuild even if present"
    ]
  | .doctor => [flBool "--probes" "also run per-run GPU validation and demo self-check", flJson "write doctor check results as JSON"]
  | .env => [flVal "--out" "REC.jsonl" "recording path"]
  | .selftest => [flBool "--no-gpu" "skip GPU metal-info probe during selftest"]
  | .clean => [flBool "--recordings" "raw recordings (out/recordings)", flBool "--cache" "derived caches (out/cache)",
      flBool "--results" "findings and reports (out/results)", flBool "--yes" "really delete"]
  | .recKernels => [flVal "--top-n" "N" "limit kernel census to the top N kernels"]
  | .recRedact => [flBool "--redact-payloads" "strip large buffer snapshots"]
  | .recRotate => [flVal "--recording" "BASE.jsonl" "the server's initial MTLREC_OUT path",
      flVal "--to" "NEXT.jsonl" "path for the next recording segment"]
  | .recPack => [flVal "--out" "PACK.tar.gz" "output archive path",
      flBool "--redact-weights" "strip large buffer snapshots and mark them inexact",
      flVal "--weight-min-bytes" "BYTES" "minimum buffer size redacted by --redact-weights"]
  | .recUnpack => [flVal "--out" "DIR" "destination folder"]
  | .report => [formatFlag]
  | .diff => [
      flVal "--fail-on" "TIERS" "exit 1 when added findings or upward tier moves land in TIERS",
      flBool "--fail-on-coverage-drop" "exit 3 when coverage drops or new gaps appear",
      flBool "--include-suppressed" "include suppressed findings in comparison",
      flVal "--format" "{text,markdown}" "stdout format: text or markdown",
      flVal "--markdown" "FILE" "also write PR-comment Markdown summary to FILE",
      flJson "write the diff as JSON to FILE (or stdout)"
    ]
  | .reportFp => [seqFlag, flVal "--out" "DIR" "output folder",
      flOpt "--archive" "true" "FILE" "pack bundle and report into a .tar.gz or .zip archive"]
  | .nanOrigin => []
  | .explain => [
      flVal "--seq" "N" "the launch sequence number in the recording",
      flJson "write explanation as JSON", previewFlag
    ]
  | .metallibAudit => [flVal "--kernel" "NAME" "filter on function name" ["-k", "--kernel"],
      flMulti "--kind" "KIND" "filter by shader kind (kernel, vertex, fragment, mesh, ...)",
      flBool "--no-lints" "skip static AIR lints (container integrity only)",
      flJson "write metallib audit JSON to FILE (or stdout)"]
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
      flVal "--host-bin" "PATH" "path to airlean-metal-host binary",
      targetProfileFlag, previewFlag, flBool "--all" "also print SUSPECT findings",
      flJsonBool "write fuzz results as JSON (or --json=FILE)"
    ]
  | .lintReport => [flJson "write lint report JSON to FILE (or stdout)"]
  | .metalInfo => [flVal "--host-bin" "PATH" "path to airlean-metal-host binary",
      flJson "write Metal host info JSON to FILE (or stdout)"]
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
      | .optValueFlag _ | .eqOrBoolFlag _ => s!"{namesStr} [{spec.metavar}]"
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
      | .recCmd => "" :: nestedSubcommandsHelp sc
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
  | ["--version"] => .ok (none, flags, [], true)
  | "--version" :: tok :: _ => .error s!"unrecognized option '{tok}' after '--version'"
  | tok :: rest =>
    if tok.startsWith "-" && tok != "-" then
      .error s!"unrecognized option '{tok}' for 'airlean'"
    else match Subcommand.ofPath? [tok] with
      | some sc => .ok (some sc, flags, rest, false)
      | none => .error s!"unknown command '{tok}' (run 'airlean --help' for usage)"

/-- Parse nested subcommand (`rec <action>`). -/
private def resolveNested (parent : Subcommand) (flags : List (String × String)) :
    List String → Except String (Subcommand × List (String × String) × List String)
  | [] => .ok (parent, flags, [])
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

private def countRemainingPos (specs : List FlagSpec) : List String → Nat
  | [] => 0
  | t :: ts =>
    if t == "-" || !t.startsWith "-" then 1 + countRemainingPos specs ts
    else if (splitEquals t).isSome || (matchAttachedShort specs t).isSome then
      countRemainingPos specs ts
    else match findSpecByName t specs with
      | some spec =>
        match spec.kind with
        | .valueFlag | .multiValueFlag =>
          match ts with
          | [] => 0
          | _ :: ts' => countRemainingPos specs ts'
        | _ => countRemainingPos specs ts
      | none => countRemainingPos specs ts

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
          else if spec.canonical == "--json" &&
              (let fv := flagVal.trimAscii.toString.toLower; fv.isEmpty || fv == "false" || fv == "true") then
            .error s!"option '{flagName}' does not accept '{flagVal}' (omit --json to disable, or pass --json=FILE)"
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
          | .eqOrBoolFlag defaultVal =>
            match rest with
            | val :: _ =>
              if spec.canonical == "--json" &&
                  (let vl := val.trimAscii.toString.toLower; vl == "false" || vl == "true") then
                .error s!"option '{tok}' does not accept '{val}' (omit --json to disable, or pass --json=FILE)"
              else
                parseSubcommandArgs sc specs positionals (upsertFlag spec.canonical defaultVal flags) multiFlags rest
            | [] =>
              parseSubcommandArgs sc specs positionals (upsertFlag spec.canonical defaultVal flags) multiFlags rest
          | .optValueFlag defaultVal =>
            match rest with
            | [] =>
              parseSubcommandArgs sc specs positionals (upsertFlag spec.canonical defaultVal flags) multiFlags []
            | val :: rest' =>
              if spec.canonical == "--json" &&
                  (let vl := val.trimAscii.toString.toLower; vl == "false" || vl == "true") then
                .error s!"option '{tok}' does not accept '{val}' (omit --json to disable, or pass --json=FILE)"
              else
                let remainingPos := countRemainingPos specs rest'
                let wouldStealRequiredPos :=
                  val != "-" && !val.startsWith "-" && positionals.length + remainingPos < sc.minPositionals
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
      | (_, flags, _, true) =>
        if !passthrough.isEmpty then .error "unrecognized arguments after '--version'"
        else .ok { flags, passthrough, showVersion := true }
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

/-- Passing `--help` before `--` returns `.ok` with `showHelp = true`. -/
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

/-- Passing `--version` at top level returns `.ok` with `showVersion = true`. -/
theorem parseCliArgs_version_flag :
    ∃ res, parseCliArgs ["--version"] = .ok res ∧ res.showVersion = true := ⟨_, rfl, rfl⟩

/-- `renderHelp` always starts with `"usage: "`. -/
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

/-- Every registered command in `allContractCommands` has non-empty help text. -/
theorem allContractCommands_nonempty :
    allContractCommands.all (fun sc => !(renderHelp sc.cmdPath).isEmpty) = true :=
  List.all_eq_true.mpr fun sc _ => renderHelp_nonempty sc.cmdPath

/-- Empty argument list shows help (`showHelp = true`). -/
theorem parseCliArgs_empty_shows_help :
    ∃ res, parseCliArgs [] = .ok res ∧ res.showHelp = true := ⟨_, rfl, rfl⟩

end AIRLean.Native.CliArgs
