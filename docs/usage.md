# Usage

Most users need only the first two sections: [Install](#install) and
[Checking a program](#checking-a-program). The rest is reference.

- [Install](#install)
- [2-minute walkthrough](#2-minute-walkthrough)
- [Checking a program](#checking-a-program): `airlean check`, reading the output,
  `airlean record` / `airlean analyze`, `airlean env`, notebooks
- [In CI](#in-ci): configuration file, suppression file, PR mode, `diff`, `osv`, `diagnose`,
  sharding/`merge`, `stream`, output formats, GitHub Action
- [Other commands](#other-commands): `init`, `verify-opt`, `metallib-audit`, `hw-litmus`,
  `verify-det`, `webgpu-gate`, `const-time`, `air-reduce`, `check-batch-invariant`, `lint-report`,
  `verify-receipt`, `metal-info`, `wavecheck`, `setup`, `doctor`, `demo`, `selftest`, `verify`,
  `prove`, `rec`, `analyze --untrusted`, `export`, `report`, `report-fp`, `nan-origin`, `explain`,
  `perf`, `clean`, `completion`
- [How the analysis runs](#how-the-analysis-runs): recordings, time limits, filters, the
  findings document, fingerprints, the result cache, memory, canaries, Apple code
- [Troubleshooting](#troubleshooting), [FAQ](#faq), [Exit codes](#exit-codes),
  [Environment variables](#environment-variables), [Output directory](#output-directory)
- [Developer commands](developer.md): library test suites, known-bug regression, release
  hunting, the API fuzzer, AIRLean's own tests

The analysis has four stages. Stage A replays the recorded launches on the GPU under Metal's
shader validation layer. Stage B runs each launch in Lean's evaluator of the compiled AIR
(`leaneval`; the progress lines and some messages call it "the interpreter"). Stage C, the
symbolic stage (`--symbolic`), attempts to check the threads stage B did not run (may be
incomplete on solver/time budgets or unsupported constructs). Stage D (`--diffexec`)
compares the GPU's output with the evaluator's. The inter-dispatch checks look at the order of
GPU operations across launches.

## Install

Follow the [README quick start](../README.md#quick-start) to install the prebuilt macOS arm64
wheel (which bundles the stripped ~31.3 MB `airlean-bin` multicall binary with shims for all 22
Lean runtime subcommands in `airlean.lean.EXES` / `PROD_SUBCMDS` — including `cli`,
`nativecli`, `wavecheck`, and 6 Core Engine subcommands — plus CaDiCaL so elan is not needed), or
install from a source checkout with `airlean setup --lean`.
Xcode and the Metal toolchain are required (`xcrun metal --version`; on Xcode 26+, run
`xcodebuild -downloadComponent MetalToolchain` if missing).

Install the libraries you want to analyse (`mlx`, `torch`) into the same venv, and use
`-e ".[test]"` instead of `-e .` in a checkout to run AIRLean's own tests. The recorder is
injected with `DYLD_INSERT_LIBRARIES`, which macOS ignores for SIP-protected system binaries
(including `/usr/bin/python3` and any interpreter under `/usr/bin/`, `/bin/`, `/sbin/`,
`/usr/sbin/`, `/usr/libexec/`, `/System/`, or `/Library/Developer/CommandLineTools/`) and for
binaries signed with the hardened runtime; use a Python from
Homebrew, uv or conda. `check` and `record` refuse such an interpreter with a usage error
(exit 2) that says so.

**Lean executables.** Lean decides every verdict, so every analysis needs the Lean
binaries. In a source checkout, `airlean setup --lean` builds them with elan (`483` `.lean` files
total — `442` under `lean/AIRLean/`, `0` `partial def` declarations under `lean/AIRLean/`,
~1.5 GB in `lean/.lake`): the proofs and `airlean-bin` (the default `lake build` target in
`lean/`, a multicall binary dispatching 22 subcommands — all 22 listed in `airlean.lean.EXES`
/ `PROD_SUBCMDS`, including `cli`, `nativecli`, `wavecheck` with 57 compiled persistent JSON-RPC
Wave 1–9 ops, and 6 Core Engine subcommands with 61 ops; callers invoke `airlean-bin <tool>`
directly, and POSIX shell shims are also created in `bin/`). Runtime `*Defs`/`*Core`/`*Keys`
modules keep heavy proofs out of `airlean-bin`'s build closure. Run `airlean setup --lean` once,
and again after `lean/` changes; a run whose Lean binary is missing or stale stops with exit 4
and names that command. `lean/lakefile.toml` defines a second multicall target, `airlean-test`,
which dispatches 13 test drivers including `native-suite` (`37` compiled native Lean test suites
in `lean/CmdTest/NativeSuite.lean` and `lean/CmdTest/NativeSuiteWaves.lean`, built as a separate
`CmdTest` library with `-O0`); the tests that need one build `airlean-test`
(`cd lean && lake build airlean-test` builds it by hand).

**Wheels.** The macOS arm64 wheel (`scripts/build_wheel.py`, built by
`.github/workflows/release.yml` on `v*` tags) carries the stripped `airlean-bin` (~31.3 MB, with
its shims) prebuilt, with the Lean sources it was built from; it needs no elan and runs the
bundled `airlean-bin` only when the executable, `libleanshared.dylib`, and bundled Lean sources
match their SHA-256 stamps (otherwise exit 4). Any other wheel (or a locally built sdist) has no
Lean binaries: every analysis stops with exit 4. An installed wheel runs every user CLI command on
its own and writes to `~/.cache/airlean`. `selftest` in a wheel runs `doctor --probes` and the
bundled buggy/fixed example pairs; the full checkout regression suite (`tests/test_lean.py`,
`lake exe airlean-test native-suite`) runs from a source checkout. In a wheel, `setup --lean` only
checks the bundled Lean binary.

`airlean --version` (and `airlean.__version__`) prints the installed version; every `--report`
and `--json` file names it too. Give it in issue reports.

`python -m airlean ...` is the same command line as `airlean ...`; with `PYTHONPATH` set to a
checkout it runs that checkout's code (a git worktree, for example).

## 2-minute walkthrough

Catch, explain, fix, and re-verify a real GPU out-of-bounds bug end to end (uses
[docs/examples/demo.py mlx-oob](examples/demo.py), or run `airlean demo` / `airlean kernel` for a
standalone `.metal` file without MLX):

1. **Check the buggy script** (passing a `.py` script automatically uses the active non-SIP Python
   interpreter; `--keep` preserves the recording for `explain`):
   ```bash
   airlean check --out out/recordings/walkthrough.jsonl --keep docs/examples/demo.py mlx-oob
   ```
   ```text
   [CONFIRMED] oob-read in custom_kernel_diff_float_float [your kernel (mx.fast.metal_kernel)] (examples/demo.py mlx-oob:9): GPU shader validation: invalid load at device/constant offset 16384 [seq 1, id ...]
   [DEFINITE] oob-read in custom_kernel_diff_float_float [your kernel (mx.fast.metal_kernel)] (examples/demo.py mlx-oob:9, AIR line 12) thread (255, 0, 0) of threadgroup (15, 0, 0): read of 4 bytes at offset 16384 of buffer(0) 'inp', size 16384 ... [seq 1, id ...]
   ```
   Exit code is `1`: the last thread (`i = 4095`) reads `inp[4096]` past the 4096-element buffer.

2. **Inspect the witness thread and advisory patch** (`--seq 1`, or `--fingerprint <ID>`):
   ```bash
   airlean explain out/recordings/walkthrough.jsonl --seq 1 --patch
   ```
   `explain` prints the witness thread's AIR instruction trace leading to the OOB load and
   `--patch` checks an advisory bounds guard in Stage B to confirm it eliminates the finding.

3. **Apply the bounds fix** (guard the tail thread and size the output to 4095 elements, as in
   [docs/examples/demo.py mlx-oob-fixed](examples/demo.py)):
   ```metal
   uint i = thread_position_in_grid.x;
   if (i + 1 >= inp_shape[0]) return;
   out[i] = inp[i + 1] - inp[i];
   ```

4. **Re-run `airlean check` to confirm 0 findings (exit `0`):**
   ```bash
   airlean check docs/examples/demo.py mlx-oob-fixed
   ```
   ```text
   coverage: 2 launches recorded
     every threadgroup analysed with exact inputs: 2
     inter-dispatch: checked
     GPU validation: ran; self-check passed
   no findings in 2 of 2 launches
   ```

For certificate verification, standalone repro bundles, and baseline diffs, see
[Walkthrough: finding to bug report](#walkthrough-finding-to-bug-report).

## Checking a program

To check a kernel you wrote yourself (`mx.fast.metal_kernel`, `torch.mps.compile_shader`), run
the program that launches it under `check`; [usage.md](usage.md) walks through
examples, and shows `airlean kernel`, which checks a kernel without a program — supporting
`--auto` (synthesizes grid, threadgroup, and buffers from `AirInfo` ABI metadata so
`--grid`/`--threadgroup`/`--buf` become optional), `--abi-schema FILE` (checks host struct ABI
layout `.json` or C/C++ header against AIR via Lean `wavecheck abi_layout`), `--tg-sweep` (sweeps
legal threadgroup sizes `{1, 7, 16, 32, 64, 256, 1024}` in Stage B), and `--watch` /
`--watch-interval` (default `0.5` s) / repeatable `--watch-include PATH` (extra files or
directories, capped at 2,000 non-hidden files per directory) to re-run automatically when `.metal`
files, local `#include` headers, or `--spec` change.

### `airlean check`

Record a program and analyse it in one step:

```bash
.venv/bin/airlean check script.py arg1
.venv/bin/airlean check -- .venv/bin/python script.py arg1
.venv/bin/airlean check -c "<python code>"
.venv/bin/airlean check --out run.jsonl --keep --report report.md -- .venv/bin/python script.py
```

When the command starts with a `.py` file (`airlean check script.py arg1`), AIRLean automatically
prepends the active non-SIP Python interpreter (`sys.executable`); pass `-- /path/to/python ...`
to choose a different interpreter or a non-Python executable. A missing or unreadable `.py` file,
a non-`.py` non-executable file named without its interpreter, a command that is not found, or an
interpreter the recorder cannot enter (`/usr/bin/python3` or any interpreter under `/usr/bin/`,
`/bin/`, `/sbin/`, `/usr/sbin/`, `/usr/libexec/`, `/System/`, or
`/Library/Developer/CommandLineTools/`) is a usage error (exit 2).

Exit status: 0 = no finding at the `--fail-on` tiers, 1 = at least one, 2 = usage error,
3 = untrustworthy run, 4 = tool failure ([usage.md#exit-codes](#exit-codes)). Suppressed findings
do not count.

The options used most:

| Option | Meaning |
|---|---|
| `--report R.md` | Write a Markdown report |
| `--json [F]` | Write the findings document ([Findings document](#findings-document)); `--json` or `--json -` writes it to stdout and every other line to stderr |
| `--all` | Also print SUSPECT findings |
| `--quick` | A faster, partial run: `--sem-time-limit 10 --max-per-kernel 2`, unless those are given, and disables the default stage D sample |
| `--kernel GLOB` | Check and report only launches of kernels matching GLOB ([Launch filters](#launch-filters)) |
| `--timeout S` | Stop the program after S seconds and analyse what it recorded until then |
| `--keep` | Keep the recording after the analysis ([Recording lifecycle](#recording-lifecycle)) |
| `-q` | Do not show the program's output |

All options (`analyze` takes the same analysis options):

| Option | Meaning |
|---|---|
| `--keep` | `check` only: keep the recording after the analysis even when no findings are reported (the main recording is kept automatically on findings, interrupts, or uncaught analysis errors; without `--keep`, the secondary `--live-validation` recording (`*-live.jsonl`) is still deleted even when findings are present) |
| `--out F` | `check` only: write the recording to F, a `.jsonl` name (default: a new folder `out/recordings/check/<program>-<time>-<pid>/`, under `~/.cache/airlean/` for a wheel or `$AIRLEAN_OUT`; [Output directory](#output-directory)) |
| `-c`, `--code CODE` | `check` / `record` only: run a Python snippet instead of a command |
| `--resign-copy` | `check` / `record` only: copy and ad-hoc re-sign a hardened-runtime binary or `.app` bundle before recording |
| `-q`, `--quiet` | `check` / `record` only: do not show the program's output |
| `--no-torch-mode` | `check` / `record` only: do not run PyTorch ops under the recorder's dispatch mode, which changes a few PyTorch results ([`airlean record`](#airlean-record--airlean-analyze)); their launches then get no tensor extents and no Python lines |
| `--timeout S` | `check` / `record` only: stop the program after S seconds and (for `check`) analyse what it recorded until then (default: no limit); exit 3 (unless `check` finds a fail-on finding) |
| `--allow-empty` | A run that recorded no launch exits 0 instead of 3 (for a program that may do no GPU work) |
| `--no-gpu` | Skip stage A. Faster, but no validation layer, no nondeterminism check and no input reconstruction |
| `--no-sem` | Skip stage B (the evaluator) |
| `--repeats N` | Identical GPU replays for the nondeterminism check (default 3, 0 = off) |
| `--workers N` | Parallel worker processes (default 8), for stage B and for the access-set runs of the inter-dispatch checks. A stage B pool whose worker died is restarted once for the launches it lost; a second death exits 4 |
| `--sem-time-limit S` | Stage B time limit per launch signature (default 60 s, 10 s with `--quick`), checked between threadgroups and inside a long one ([Time controls](#time-controls)). A launch it cuts is counted as "cut by the time or step limit". It also bounds each access-set run of the inter-dispatch checks (a run it cuts cannot clear a pair: without an observed conflict it stays SUSPECT) |
| `--budget DURATION` | Whole-run wall-clock budget (e.g. `30`, `30s`, `1m30s`, `10m`, `1h`). Orders stage B launches by risk (changed code first, then cached time-limited launches, then the rest). Unreached launches are reported as `not analysed: budget`, remaining optional stages are skipped, and the run exits 3 unless a fail-on finding gives 1 |
| `--threadgroups all\|auto` | `all`: run every threadgroup until the time limit; `auto`: the grid's corners, its shape boundaries and a sample. Default: `all` for your own kernels (owner label `your kernel`), `auto` for the others |
| `--max-per-kernel N` | Run stage B on at most N launch signatures per kernel and code: the first, the last and evenly spaced ones between (default: all, 2 with `--quick`). The others count as `not analysed: filtered` |
| `--quick` | `--sem-time-limit 10 --max-per-kernel 2`, unless those are given, and disables the default stage D sample (like `--no-diffexec`) |
| `--symbolic` | Also run stage C, the symbolic all-threads stage (`leaneval --symb` / `symbcheck`), on launches stage B ran only in part ([analyses.md#symbolic-mode](analyses.md#symbolic-execution-stage-c)) |
| `--diffexec` | Run stage D (`lean/ffi/metal_host.m` vs `leaneval`) on up to `--diffexec-max` launches with exact inputs: compare the GPU result with the evaluator on the same AIR. A difference on exactly known bytes is a compiler or driver miscompile (`gpu-interp-mismatch`). Even without `--diffexec`, `check` and `analyze` run a budget-limited stage D sample (up to 4 launches, 15 s) on risk-ordered kernels unless `--no-diffexec` or `--quick` is given |
| `--no-diffexec` | Disable the default budget-limited stage D sample on risk-ordered launches |
| `--diffexec-max N` | Launches compared by stage D with `--diffexec`, one per kernel and code (default 50) |
| `--diffexec-time-limit S` | Evaluator time limit per launch in stage D (default 60 s) |
| `--precision` | `analyze` only: also run the shadow-precision search on launches with exact inputs, one per kernel and code (at most 50, 60 s each): SUSPECT `precision-loss` findings where an operation loses half the significand bits on the recorded inputs ([analyses.md](analyses.md#precision-analyze---precision)) |
| `--report R.md` | Markdown report |
| `--json [F]` | Write the findings document, also for a run without findings. `--json` (or `--json -`) writes it to stdout; every other line, the program's output included, then goes to stderr |
| `--all` | Also print SUSPECT findings (with `--fail-on` naming `suspect`, they are printed anyway) |
| `--format FMT[:FILE]` | Also write the findings as `sarif`, `junit`, `github`, `suppress`, `markdown`, `html`, or `xcode` to FILE, or to stdout without one (every other line then goes to stderr; one output at most on stdout). Repeatable ([Output formats](#output-formats)) |
| `--suppress FILE` | The suppression file (default: `.airlean-suppress.toml` in the current folder, when it exists) ([Suppression file](#suppression-file)) |
| `--fail-on TIERS` | Exit 1 when a finding has one of these comma-separated tiers (default `confirmed,definite`) |
| `--no-cache` | Analyse every launch again instead of using the [result cache](#result-cache) |
| `--changed-since REF` | Analyse only launches of kernels whose code is not in the baseline REF ([PR mode](#pr-mode)) |
| `--new-since REF` | Findings the baseline REF holds are listed as suppressed and do not count for the exit status ([PR mode](#pr-mode)) |
| `--debug` | Print the traceback of an AIRLean error, not only its one-line message (every command accepts it) |
| `--no-hazard` | Skip the inter-dispatch checks (`hazardcheck` / `hazardextcmd`: `dispatch-race`, `launch-limit` from pipeline limits, `gpu-error`) |
| `--require-coverage FRACTION` | Exit 3 when fewer than FRACTION (0 to 1) of the recorded launches had every threadgroup analysed with exact inputs (N/M compared with FRACTION as written, exactly) |
| `--strict-complete` | Exit 3 whenever any active analysis stage reports `"incomplete"` or `"not_run"` (also supported on `airlean kernel`) |
| `--compare-assumptions BASELINE.json` | Compare trust-assumption footprints against `BASELINE.json` (also supported on `airlean kernel`) |
| `--apple-air` | Also disassemble and analyse Apple code ([Apple code](#apple-code)) |
| `--live-validation` | `check` only: run the program a second time under Metal's shader and API validation, which also checks launches stage A cannot replay (MPS, MPSGraph, Core ML). Slower; its findings are preview ([analyses.md](analyses.md#live-validation)) |
| `--target-profile SLUG` | Check cross-GPU portability via Lean `wavecheck portability_check` (`Verdict/PortabilityCheck.lean`) against a specific Apple Silicon profile slug or `all` (e.g. M1/M2 48 KiB TG cliff, M5/M6 >64 KiB, M1–M5 vs M6 FTZ, `ls_tg`, NAX) |
| `--kernel GLOB` | Check and report only launches of kernels whose name matches GLOB (shell pattern, repeatable) ([Launch filters](#launch-filters)) |
| `--skip-kernel GLOB` | Leave out launches of kernels matching GLOB (repeatable) |
| `--after-mark LABEL`, `--before-mark LABEL` | Only launches after (from the first launch after) or before `mtlrec_mark(LABEL)`, in the process that set the mark |
| `--preview` | Let checkers still in preview report CONFIRMED/DEFINITE; without it their findings stay SUSPECT ([analyses.md](analyses.md#preview-gate)) |
| `--triage` | Re-examine OOB SUSPECT findings of stages B and C with GPU validation replay (benign races are dismissed by default; [analyses.md](analyses.md#suspect-auto-triage---triage)) |
| `--witness DIR` | Write a witness certificate for each DEFINITE finding (and CONFIRMED findings promoted from DEFINITE) into DIR ([`airlean verify`](#airlean-verify)) |
| `--config FILE`, `--no-config` | Load options from an explicit TOML config file, or ignore config files ([Configuration](#configuration)) |
| `--resume [JOURNAL.jsonl]` | `analyze` only: checkpoint completed launches and resume after an interruption |
| `--shard K/N` | `analyze` only: analyse deterministic shard `K` of `N` for merging with `airlean merge` |
| `--untrusted`, `--allow-gpu` | `analyze` only: sandbox untrusted recordings (`--allow-gpu` opts back into stage A) |
| `--perf`, `--diagnostics` | `analyze` only: also run the non-tiered performance or operational diagnostic channel |

The options can also come from a [configuration file](#configuration).

### Reading the output

A run prints its findings, then the coverage block, then a summary line. Findings are grouped
by root cause; the tiers and what to do with each are in [analyses.md](analyses.md).

#### Finding entries

Findings of one root cause are printed as one entry (the rules are in
[analyses.md](analyses.md#grouping)): the first finding, a line that says how many there are
and where the others are, and one line of what to do. For SUSPECT that line first says how to
check that the finding is real.

```
[SUSPECT] barrier-divergence in rader_fft_mem_256_float2_float2 [library mlx 0.32.4] (AIR line 1077) thread (0, 0, 0) of threadgroup (0, 0, 0) and thread (0, 5, 0): 6 thread(s) of threadgroup (0, 0, 0) returned before the threadgroup barrier at line 1077 ... [seq 3, id 1a2b3c4d5e6f7890]
  15 findings with the same witness threads: AIR lines 245, 282, 316, 925, 1077, 1715, 1923, 3213, and 7 more
  what to do: check first that it is real (why it is SUSPECT: docs/analyses.md); then let every thread of the threadgroup reach the same barriers: no early return or per-thread branch around a barrier
  next: airlean explain run.jsonl --fingerprint 1a2b3c4d5e6f7890
```

An entry whose kernel family has a known bug gets a `known bug:` line before the advice
([analyses.md](analyses.md#known-bug-labels)); it is a label, the finding
stays.

A witness thread is named by its position in the threadgroup and the threadgroup's position
in the grid; the other thread of a race or a divergence follows it. Threadgroup variables are
named as in the source (`'shared_in'`), not by their mangled names. The `--report` file groups
the same way; `--json` keeps every finding.

A finding in code compiled at run time from source the recording holds (custom kernels, MLX
JIT kernels) also names its source line, before the AIR line: `(prog.py:5, AIR line 12)` when
an `mx.fast.metal_kernel` or `torch.mps.compile_shader` kernel was made from text that appears
verbatim once in the Python file that made it, else `(line 1333 of the recorded source, AIR
line 12)`. The line comes from a second compile of the same text with `-gline-tables-only`
(`#line` directives blanked), used only when its code is identical; `src` in `--json`.
A finding of GPU validation names the line of the innermost frame of the GPU stack trace the
validation layer printed (`details.gpu_frame`): for recorded source, the line of that source
whose `#line` numbering matches the frame, only when exactly one line does; for a metallib with
debug information, the frame's file and line. The shipped metallibs measured (MLX 0.32.5) print
no stack trace, so their findings name no source line.

In the finding lines, the `--report` file and the `--json` file, paths under the current folder
are relative and paths under the home folder start with `~`, so reports can be pasted into
issues; a reason for "not analysed" (which can hold a compiler's whole stderr) is cut to 6 lines
and 600 characters.

#### Owner label

Each finding names who wrote the code its launch ran, after the kernel name
(`[DEFINITE] oob-read in softmax_float [library mlx 0.32.4] ...`) and as `details.owner` in
`--json`. The label never changes a tier.

| Label | When |
|---|---|
| `library NAME VERSION` | A metallib inside a Python package (`site-packages` or `dist-packages`), or an in-memory metallib loaded by one (via `loader_image` or PyTorch's `python.lib` mark); the version comes from `.dist-info` (falling back to `library PATH` when `.dist-info` is absent). Also `library torch VERSION` for PyTorch's own kernels launched inside an aten op |
| `generated code (MLX JIT)`, `generated code (torch.compile)` | Source MLX or Inductor generated at run time |
| `your kernel` | A standalone `.metal` / `.metallib` kernel checked with `airlean kernel` |
| `your kernel (mx.fast.metal_kernel)` | An MLX custom kernel (`custom_kernel_*`) |
| `metallib PATH` | A metallib loaded from a file outside Python packages and `/System/`: your own, or an application's (for example llama.cpp's `default.metallib`) |
| `Apple framework (...)` | Apple code ([Apple code](#apple-code)) |
| `runtime-compiled source` | Other source compiled at run time (`torch.mps.compile_shader`, a library's own source): the recording does not say whose |
| `library loaded from memory (owner not recorded)` | A metallib passed as data by code no Python package installed (tinygrad, through PyObjC or ctypes) |
| `unknown` | A launch whose library kind or source cannot be attributed to any of the categories above |

#### Python call sites

A finding in a Python program also names the Python line that launched it, as `details.python`
in `--json` and as a line under the finding:

```
  python: net.py:16 (aten.native_group_norm.default in Net.gn)
  python: evaluated at train.py:42 (mx.eval)
```

- PyTorch: the line that called the aten op, the op, and the innermost `nn.Module` running it,
  named as in `named_modules()` under the outermost module's class name.
- MLX evaluates lazily, so the line is where the array was evaluated: `mx.eval`,
  `mx.async_eval`, `mx.synchronize`, `mx.save`, `mx.savez`, `mx.save_safetensors`, `array.item`,
  `array.tolist`, `array.__array__` (NumPy conversion), or `array.__dlpack__`. Launches evaluated
  another way (e.g. `print()`) get no line, and the line where an array was constructed is not
  recorded.
- The line is the innermost one outside PyTorch, MLX and the standard library, so a library
  that calls the framework (transformers, mlx-lm) is named, not the framework itself.
- A launch made while two threads launched at once gets no line. The lines are labels: they
  never change a tier.

#### Coverage block

Every analysis prints what it covered, after the findings:

```
coverage: 10 launches recorded
  every threadgroup analysed with exact inputs: 4
  part of the threadgroups: 1 (conv 4 of 151); --symbolic attempts all-threads checking (may be incomplete on budgets/unsupported constructs)
  cut by the time or step limit: 1 (mm 6 of 8); --sem-time-limit S raises the limit, --symbolic attempts all-threads checking (may be incomplete on budgets/unsupported constructs)
  every threadgroup, generated inputs: 1; raise AIRLEAN_RECORD_MAX_BYTES or drop --no-snapshot for exact inputs
  same kernel, shape and arguments as an analysed launch, its data not checked: 2; MTLREC_DEDUPE_N=0 snapshots every launch
  not analysed: Apple code 1; check --live-validation checks it in a second run, --apple-air evaluates it (findings stay SUSPECT)
  not analysed: unsupported construct 1; see not_analysed in --json for the construct per kernel
  inter-dispatch: checked
  GPU validation: ran; self-check passed
no findings in 4 of 10 launches
```

Each launch is counted once, by the first line that applies (with optional `; <hint>` suffixes
telling which flag widens coverage). Only the first count is N in "no findings in N of M
launches"; AIRLean never calls a run "clean". The counts are computed in Lean (`coveragecheck`,
[lean.md](lean.md#what-lean-decides)),
with proofs that N counts only launches whose every threadgroup ran with exact inputs and that
every launch is on one line. The other lines:

- part of the threadgroups: stage B ran a sample of the grid (k of n per launch);
- cut by the time or step limit: the per-launch time limit stopped the run (k of n whole
  threadgroups), or a thread exceeded its budget of 2,000,000 evaluated instructions (a
  `nonterminating` finding). The time limit covers the setup of the launch's buffers too; a
  launch cut there ran 0 threadgroups;
- generated inputs: every threadgroup ran, but some input bytes were not known (no valid
  snapshot, no chained replay) and were generated;
- same kernel, shape and arguments (one launch signature): launches with the same kernel, code,
  launch shape and scalar arguments are analysed once; the others' buffer contents were not
  checked. Two launches with one identity (pid, epoch, seq; an exec recorded before format
  1.1) are both counted here, since the report cannot say which one ran;
- results served by the result cache (`--no-cache` analyses again): launches whose analysis
  results came from `out/cache/results/` (under `~/.cache/airlean/` for a wheel, or `$AIRLEAN_OUT`;
  [Result cache](#result-cache), [Output directory](#output-directory));
- Apple code, GPU replay only: Apple code (without `--apple-air`) that stage A replayed with
  exact inputs, under validation and with sentinel guards ([Apple code](#apple-code));
- not analysed, by reason (printed one line per reason): `Apple code` (without `--apple-air`; in
  parentheses, why stage A did not replay these launches either), `tensor ops (OOB not checked)`,
  `unsupported construct` (outside the evaluator's subset, or a pipeline it does not model),
  `buffer too large` (stage B refuses a launch whose small buffers and touched 64 KiB pages of
  large ones need more than 1 GiB, `SemOptions.max_buffer_bytes`), `no AIR` (the kernel's code was
  not found or did not compile), `interpreter error` (including launches lost when the worker pool
  died twice), `interrupted` (Ctrl-C or SIGTERM came before stage B ran them), `budget` (`--budget`
  expired before stage B reached them), `code unchanged since the baseline` (skipped by
  `--changed-since`), `interpreter off (--no-sem)`, `filtered` (left out by the launch filters).
  GPU validation does not see out-of-bounds accesses of Metal tensor operations (`matmul2d`,
  `convolution2d`, MPP), so a clean stage A does not count for these launches either, and
  `--triage` never dismisses their SUSPECT findings;
- GPU replay failed: the launches whose stage A replay failed or timed out (`--json`:
  `coverage.replay_failed`);
- inter-dispatch: whether the ordering checker ran (`not checked` without an events file, with
  `--no-hazard`, or when it failed);
- GPU validation: whether stage A ran (`not run` with `--no-gpu` or when `AIRLEAN_NO_GPU` is
  set) and whether its self-check passed: the [per-run canaries](#per-run-canaries) were
  reported. With `--live-validation`, the second run: its launches, kernels and reports, and
  the kernels whose pipelines may come from binary archives (validation coverage unknown);
- recording: one line per part of the recording found missing, naming the process and the
  dispatches affected, and one per cause of missing GPU work ([Program status](#program-status));
- recorder: what the recorder left out on purpose: children excluded by `MTLREC_CHILDREN`;
  launches recorded without snapshots because their signature was already snapshotted
  (`MTLREC_DEDUPE_N`); the dispatch at which the snapshot budget ran out; snapshots found
  changed before commit (read as inexact). These lines do not make the run untrustworthy.

The two partial lines are the launches `--symbolic` attempts to check for all threads (may be
incomplete on solver/time budgets or unsupported constructs); without it their
other threadgroups stay unchecked. Lines with nothing to count are left out. Without launches
the block is `coverage: no launches recorded`. `--json` holds the same block with every partly
analysed launch (`kernel`, `pid`, `seq`, `threadgroups_run`, `threadgroups`), and `--report` a
`coverage` section.

#### Program status

The program's stdout and stderr go to the terminal as it writes them (`-q` hides them); AIRLean
keeps only the last 64 KiB of its stderr. After the run `check` and `record` print which
executable ran it (`program ran in .venv/bin/python (Python 3.12.7)`: `-- python` is the first
`python` on `PATH`), how the program ended (`program exited with status 0`, `program was killed
by signal 11 (SIGSEGV)`, `program was stopped at the time limit (--timeout 30 s)`) and, if it
failed, the last 10 lines of its stderr. The program runs in its own process group. At the
`--timeout` limit the group gets SIGTERM, then SIGKILL 5 s later. The program counts as ended
when its main process ends.

During the analysis stage B shows its progress on stderr (`interpreter: 3 of 11 distinct
launches, 4 s so far`): one line updated in place on a terminal, otherwise a line every 10 s.
The stage statistics are printed only with `--debug`; `--json` always has them (`stats`).

Ctrl-C (SIGINT) or SIGTERM to `airlean` stops the run: the program's process group and every
process below AIRLean get SIGTERM, then SIGKILL 5 s later (at once on a second Ctrl-C). Nothing
is analysed and the run exits 3; the recording made so far is kept and named, so
`airlean analyze REC` can analyse it later. An interrupt while stage B runs is the exception:
the findings of the launches it finished are printed and written, the other launches count as
"not analysed: interrupted", the later stages do not run, and the run exits 3 (or 1 if a
finding is at the fail-on tiers). A time-limited, unattended run should use `--timeout`, which
analyses what was recorded.

`MTLREC_CHILDREN` chooses which child processes of the program get the recorder: `all` (the
default), `python` (only executables whose name starts with `python`) or `none`. A child left
out runs without it; the coverage block names it in a `recorder:` line, and the run stays
trustworthy, since it was left out on purpose.

These make the run untrustworthy (exit 3, unless a finding wins with exit 1):

- the program exited with a nonzero status, was killed by a signal, or hit the time limit; the
  launches it recorded are still analysed;
- nothing was recorded (unless `--allow-empty`);
- launches were recorded but none was analysed: every one is "not analysed" or "Apple code,
  GPU replay only" in the coverage block. With `--no-sem` stage A is the analysis: the run is
  untrustworthy when no GPU replay completed;
- GPU work may be missing from the recording:
  - a process that did GPU work ended without the recorder's exit line (it crashed, was killed
    or is still running). An `exec` and `os._exit` end a process cleanly, and so does SIGTERM
    (multiprocessing's `Pool.terminate`) when the process has no GPU work open, used no
    unrecorded GPU feature and runs without `MTLREC_CENSUS`;
  - a child process ran without the recorder: one started through a SIP-protected shell or
    launcher (`/bin/sh`, so `shell=True` and `os.system`, `/usr/bin/env`, ...; macOS removes
    `DYLD_INSERT_LIBRARIES` for it and for everything it starts), or with an environment that
    lacks the recorder's `DYLD_INSERT_LIBRARIES` or `MTLREC_OUT` (`env={}`). Start such
    children directly, with the inherited environment. Other SIP-protected programs (compilers,
    `git`) are not reported;
  - the recorder was loaded after the program started (dlopen'd, not inserted at launch);
- the recording has gaps (lines the recorder could not write, or lines lost), or
  `--require-coverage` was not met.

The reasons are printed on stderr after everything else, one `airlean: run not trustworthy:
...` line each, and the run ends with `airlean: exit 3, this result cannot be trusted: ...`.

### `airlean record` / `airlean analyze`

Record and analyse separately when the program runs elsewhere or the analysis should be
repeated:

```bash
.venv/bin/airlean record [-q] [-c CODE] [--timeout S] [--allow-empty] [--no-snapshot] [--no-torch-mode] [--resign-copy] run.jsonl script.py
.venv/bin/airlean record run.jsonl -- .venv/bin/python script.py
.venv/bin/airlean analyze run.jsonl --report report.md
```

**Hardened runtime and `.app` bundles (`--resign-copy`).** macOS strips `DYLD_INSERT_LIBRARIES`
from binaries signed with the hardened runtime unless they carry
`com.apple.security.cs.allow-dyld-environment-variables`. Passing `--resign-copy` to
`airlean record` or `airlean check` copies the target binary or enclosing `.app` bundle
(resolving `Contents/Info.plist`'s `CFBundleExecutable` when given `Foo.app` directly) into a
private temporary directory, ad-hoc re-signs the copy (`codesign --force --sign -`, or with
`--deep` for `.app` bundles) without
hardened runtime, records the copy, and deletes the temporary copy when finished. The original
file or app bundle is never modified. SIP-protected platform binaries under `/usr/bin`,
`/bin`, `/sbin`, `/usr/sbin`, `/usr/libexec`, or `/System` are still refused.

`analyse` is the same command as `analyze`. `record` options go before or after `run.jsonl`,
but before the command (`record run.jsonl -c CODE` works). It streams the program's output and
exits as described in [Program status](#program-status): 3 when the program failed, hit
`--timeout`, recorded nothing (unless `--allow-empty`), or the recording has gaps, else 0. `analyze` takes the analysis
options of `check`, plus `--resume [JOURNAL.jsonl]` to persist completed per-launch results
incrementally to a per-run journal and resume after an interruption (matching a fresh run from
scratch whenever the recording, options, and AIRLean build are unchanged). From Python, `airlean.recorder.record()` captures the output
instead (`record.last_stdout`, `record.last_stderr`; `tee=True` streams it), leaves how the
program ended in `record.last_status`, and raises `RecorderError` at `timeout=` unless
`partial=True`.

A recording is JSONL with one dispatch per line plus side files;
[architecture.md](architecture.md) specifies them. What matters when using one:

- A snapshot is exact only when the recorder found it to be what the kernel read
  ([snapshot validity](architecture.md#snapshot-validity)); a finding that depends on an
  inexact one stays SUSPECT.
- The recorder never throws into the program. A line it cannot write (for example on a full
  disk) is named by a `write-failed` note; lines lost without a note are found by the
  per-process counters. Either gives a `recording:` line in the coverage block and exit 3
  ([reader policy](architecture.md#reader-policy)). No ordering verdict is drawn across a
  gap.
- Every metallib file loaded by path is hashed into the library manifest. A file changed since
  recording (for example after `pip install -U`) is refused with exit 4: its kernels would be
  analysed in a version that did not run. A file that is gone is only noted.
- A recording of a newer major format, or one that requires a feature this AIRLean does not
  know, is refused with exit 4.

**Interval recording for long-running servers (`airlean rec rotate`).** When recording a
long-running server such as `llama-server`, sending `SIGUSR1` (or running `airlean rec rotate
PID`) invokes `mtlrec_rotate` safely on a GCD signal queue: the current segment receives its
clean `exit` line and subsequent dispatches go to a fresh recording (`BASE.seg1.jsonl`,
`BASE.seg2.jsonl`, … by default, or the path passed to `--to NEXT.jsonl` with `--recording
BASE.jsonl`). Set `MTLREC_ROTATE_SIGNAL=0` if the server uses `SIGUSR1` itself.

```bash
eval "$(airlean env --out out/recordings/server.jsonl)"
llama-server -m model.gguf --port 8080 &
PID=$!
airlean rec rotate "$PID" --recording out/recordings/server.jsonl --to out/recordings/req1.jsonl
# send one request to the server...
airlean rec rotate "$PID" --recording out/recordings/server.jsonl --to out/recordings/idle.jsonl
airlean analyze out/recordings/req1.jsonl
```

**Portable redacted recordings (`airlean rec pack` / `airlean rec unpack`).** Bundle a
recording and every non-system `.metallib` it references into a single `.tar.gz` archive with
host paths, `argv`, `cwd`, and call-site directory prefixes redacted (and optional
`--redact-weights` stripping buffer snapshots at or above `--weight-min-bytes` — default `65536` —
and marking them inexact; default `--out` is `REC.jsonl.pack.tar.gz`):

```bash
airlean rec pack out/recordings/run.jsonl --out run.pack.tar.gz --redact-weights
# on another machine:
airlean rec unpack run.pack.tar.gz --out /tmp/unpacked
airlean analyze --untrusted /tmp/unpacked/recording.jsonl
```

`env.gpu_family` and OS metadata are preserved in `.meta.jsonl` so findings resting on
chip-specific MEASURED rules are automatically capped at `SUSPECT` when analysed on a different
Apple GPU family.

For PyTorch programs the recorder also records which bytes of each MTLBuffer hold the tensor's
storage (`extent` on each binding; a dispatch mode installed right after `import torch`, see
`airlean/pyhook/_airlean_torch_extents.py`), so reads past a tensor that stay inside
its rounded-up MTLBuffer are reported (`oob-tensor`). It needs no change to the program and
puts only that self-contained `pyhook` folder (no `airlean` import) in front of its
`PYTHONPATH`; `torch.compile` still compiles. The `pyhook` package also bounds custom kernels by
the arrays passed to them: every tensor argument of a `torch.mps.compile_shader` kernel (in
`_airlean_torch_extents.py`), and every array of an `mx.fast.metal_kernel` call (in
`airlean/pyhook/_airlean_mlx_kernels.py`; the inputs only with `ensure_row_contiguous=True`,
the default).

**The dispatch mode changes a few PyTorch results.** While any `TorchDispatchMode` is active,
PyTorch takes its "tensor subclass" paths in composite ops, and some of them give other results.
The recorder's mode undoes one known source, the exclusion of the Conjugate, Negative and
ZeroTensor keys inside the mode, but not the "tensor subclass" paths. A program that fails or prints other numbers only under the recorder
may be seeing this, not a bug of its own. The coverage block says `recorder: N process(es) ran
PyTorch under the recorder's dispatch mode`. `--no-torch-mode` (`check`, `record`;
`MTLREC_TORCH_MODE=0` elsewhere, e.g. `airlean env` or the pytest plugin) records without the
mode: PyTorch runs exactly as without the recorder, and its aten ops get no extents (no
`oob-tensor` findings in PyTorch's own kernels) and no Python lines. `compile_shader` kernels
keep both. `record(..., extents=False)` or `python -m airlean.recorder --no-extents`
turns the whole Python hook off.

### `airlean env`

```bash
( eval "$(airlean env --out run.jsonl)"; .venv/bin/python my_script.py )
.venv/bin/airlean analyze run.jsonl
```

`airlean env` prints the `export` lines that make the programs this shell starts next record
into one recording (default: a new one under `out/recordings/env/`), without the `check` or
`record` wrapper. Use a subshell, as above: every program the shell starts loads the recorder.
[usage.md](usage.md#the-process-must-be-recorded-from-its-start) explains when this is needed.

### Notebooks

The recorder must be loaded when a process starts, so a notebook's own kernel cannot record
itself. Check a cell's code in a fresh process instead: write it to a file and run `check` on
it with the notebook's interpreter.

```python
%%writefile cell.py
import mlx.core as mx
print(mx.softmax(mx.ones((4, 4096)), axis=-1).sum())
```

```python
import sys
!airlean check -q -- {sys.executable} cell.py
```

## In CI

### Configuration

`check`, `analyze`, `kernel`, and `stream` read their options from `.airlean.toml`, `airlean.toml`,
or the `[tool.airlean]` table of `pyproject.toml`, in the current folder or the nearest folder
above it that has one of those files (`.airlean.toml` first, then `airlean.toml`, then
`pyproject.toml`). Pass `--config FILE` to load an explicit file or `--no-config` to ignore
config files. Per-command TOML sub-tables (`[check]`, `[analyze]`, `[kernel]`, `[stream]`) are
also supported. The keys are the long options without the dashes (boolean flags take `true`/`false`
in TOML, while `resume` takes a journal path string);
an option given on the command line wins, and a repeatable option given there replaces the
file's list. Each run prints the configuration in effect on stderr
(`airlean: config pyproject.toml: fail-on=confirmed kernel=softmax*`).

```toml
[tool.airlean]
fail-on = "confirmed,definite"
kernel = ["softmax*", "custom_kernel_*"]    # repeatable options take a list
skip-kernel = ["copy*"]
format = ["sarif:out/airlean.sarif"]
suppress = ".airlean-suppress.toml"
quick = true                                # boolean flags take true or false; resume takes a journal path string
timeout = 600
```

`code`, `out`, `json`, `report`, `help`, `debug`, `config`, and `no-config` cannot be set there.
Shared top-level keys belonging to another command (and `kernel = [...]` or non-matching top-level
keys when running `kernel` or `stream`) are silently skipped; any other unknown key or bad value is
a usage error (exit 2) naming the file. Paths are relative to
the current folder, as on the command line.

### Suppression file

A suppression file holds `[[suppress]]` rules. A finding that a rule matches is still printed
(in its own block after the findings, with the rule's reason) and written to structured outputs,
marked (`details.suppressed` in `--json`, a SARIF suppression, a skipped JUnit case; omitted from
`--format xcode`, `--format suppress`, and `github` inline annotations, while `$GITHUB_STEP_SUMMARY`
counts suppressed entries), and it does not count for the exit status.

```toml
[[suppress]]
kind = "race"                     # with kernel, or give fingerprint instead
kernel = "gemm_.*"                # regular expression for the whole kernel name
library = "mlx"                   # optional, with versions: the owner label must be
versions = ">=0.32, <0.33"        #   `library mlx V` with V in this range
reason = "benign: identical values written (mlx issue 1234)"   # required

[[suppress]]
fingerprint = "3f9c1e0a5b7d2c44"  # from the `fingerprint` of a finding in --json
expires = "2027-06-01"            # optional YYYY-MM-DD; expired rules stop suppressing and warn
reason = "our kernel; the read is padded, see kernels/pad.md"
```

Every rule needs a `reason`, and a `fingerprint` or both `kind` and `kernel`. All the keys a
rule gives must match. A version range makes a regression show again after an upgrade: a
finding of a version outside the range, or whose owner is not that library, is not
suppressed. Ranges are comma-separated clauses with `>=`, `<=`, `>`, `<`, `==` or `!=` and
numeric versions. An optional `expires` date (`YYYY-MM-DD` or TOML date) stops a rule from
suppressing after that date and prints a warning; active rules that match 0 findings also
print a warning so stale suppressions are cleaned up. `airlean report FINDINGS.json --format
suppress` (or `check --format suppress`) prints draft `[[suppress]]` rules for every
unsuppressed finding. A bad file is a usage error (exit 2). The file is read from `--suppress
FILE`, else `.airlean-suppress.toml` in the current folder when it exists.

### PR mode

`--new-since REF` and `--changed-since REF` compare a run with a baseline REF: a findings
document (`--json`, or one `check` saved under `out/results/check/`), or a git commit of the
current folder's repository. For a commit, the newest document `check` saved in this folder,
for the same program, at that commit without uncommitted changes, is the baseline; a REF that
names neither is a usage error (exit 2).

- `--new-since REF`: a finding whose [fingerprint](#fingerprints) the baseline holds at the
  same or a stronger tier is marked suppressed (`also in the baseline ...`): counted on one
  line, kept in every output, not counted for the exit status. A finding that is stronger than
  in the baseline is new.
- `--changed-since REF`: launches of a kernel whose name and code hash (the recorded source and
  compile options, or the library file's bytes) are in the baseline's `kernels` are not
  analysed. Their number and the first kernels are always printed, the findings document lists
  them all (`skipped`), and the coverage block counts them as `not analysed: code unchanged
  since the baseline`. They never count as analysed: a run that skips every launch exits 3.
  A launch whose code cannot be read is always analysed. A bug that a changed program shows in
  an unchanged kernel is missed by design, so keep a full run on the main branch.

```bash
airlean check --json main.json -- python model.py                 # on the main branch
airlean check --changed-since main.json --new-since main.json -- python model.py   # on a PR
```

### `airlean diff`

`airlean diff A.json B.json` compares two saved schema-v1 findings documents (`--json`):

```bash
airlean diff main.json pr.json
airlean diff main.json pr.json --json diff.json --markdown pr-diff.md --fail-on-coverage-drop
```

Pass `--format text|markdown` (default `text`), `--markdown FILE` to write a PR-comment Markdown
summary, `--json -` for JSON on stdout, or `--max-baseline-age DAYS` (default `30`; `0` disables
baseline staleness warnings). Findings are matched by [fingerprint](#fingerprints) (user-suppressed
entries are excluded by default; pass `--include-suppressed` to include them, while
baseline-suppressed `--new-since` entries are always included). The report lists:

- **added findings** present in `B.json` and absent from `A.json`,
- **tier changes** where the same fingerprint moved between tiers (`upgraded` when more severe,
  e.g. `SUSPECT -> DEFINITE`, or `downgraded` when weaker),
- **resolved findings** present in `A.json` and absent from `B.json`, and
- **coverage changes** across launches, `full`, `generated_inputs`, `represented`, `not_analysed`
  reasons, recording gaps, `crashed`, `gpu_validation`, `inter_dispatch`, and `exit_code`.

Exit status: `1` when any added finding or upward tier move lands in `--fail-on` (default
`confirmed,definite`), `3` when `--fail-on-coverage-drop` is set and coverage regressed (lower
`full / (launches - unchanged)` ratio, a new recording gap, or `crashed` became true), `2` on
usage or invalid JSON errors, and `0` otherwise.

### `airlean osv`

`airlean osv` exposes AIRLean's public known-bug table in [OSV](https://ossf.github.io/osv-schema/)
1.6.0 format and checks installed library versions without running any GPU workload:

```bash
airlean osv check                                  # inspect installed mlx/torch/tinygrad/macOS
airlean osv check --version mlx=0.32.4 --json      # check an explicit version
airlean osv export -o airlean-osv.json             # export JSON bundle
airlean osv export --dir -o out/osv-advisories     # one AIRLEAN-*.json file per bug
```

Only public known bugs (Lean's built-in table plus optional public `bugdb/` entries, excluding documented
non-bug behaviors) are exported. Pass `--fail-on-match` to `airlean osv check` to exit `1` when
any checked library version matches an advisory.

### `airlean diagnose`

`airlean diagnose` reports non-tiered operational diagnostics on a recording — GPU command-buffer
timeouts (`gpu-timeout`), unbounded live Metal buffer growth (`resource-growth`), kernel-selection
or launch-geometry nondeterminism between two recordings (`kernel-selection-nondeterminism`),
zero-work dispatches (`zero-work-dispatch`), threadgroup underutilization
(`threadgroup-underutilization`), and command-buffer fragmentation
(`command-buffer-fragmentation`):

```bash
airlean diagnose run.jsonl
airlean diagnose run_a.jsonl --compare run_b.jsonl --json
airlean analyze run.jsonl --diagnostics
```

Diagnostics are never assigned a bug tier (`CONFIRMED`, `DEFINITE`, `SUSPECT`) and never change
`airlean`'s exit status. The JSON shape is specified in
[docs/schema/diagnostics-v1.json](schema/diagnostics-v1.json).

### Sharded analysis and `airlean merge`

Large recordings can be partitioned deterministically across workers or machines with `--shard K/N`
and merged back into a single schema-v1 findings document:

```bash
airlean analyze run.jsonl --shard 1/2 --json shard1.json
airlean analyze run.jsonl --shard 2/2 --json shard2.json
airlean merge shard1.json shard2.json -o merged.json
```

`airlean merge` (`-o` / `--out` / `--output FILE`, default stdout; `--fail-on TIERS`) deduplicates findings, verifies strong
tiers via `verdictcheck`, combines coverage counters and `not_analysed` reasons, preserves
inter-dispatch hazards, and flags missing shards under `notes` (exiting `3` when incomplete).

### `airlean stream`

`airlean stream DIR` incrementally analyses rotated recording segments written into `DIR` (using
`MTLREC_ROTATE_SIGNAL` or `mtlrec_rotate`), waiting for each segment to close (`exit`/`crashed`
meta line, a newer segment, or `--settle` seconds of inactivity when the segment has no `.meta.jsonl`
file, default `0.25` s). Continuous
polling (`--poll-interval`, default `0.1` s) is the default; pass `--once` for a single pass or
`--duration SECONDS` for bounded polling (`--pattern`, default `*.jsonl`; `--max-pending`,
default `8`; `--fail-on TIERS`, comma-separated, default `confirmed,definite`, plus common analysis
and stage/time options such as `--no-gpu`, `--no-sem`, `--quick`, `--sem-time-limit`, `--workers`):

```bash
airlean stream out/stream_dir --once --json stream.json
airlean stream out/stream_dir --duration 60 --settle 2 --poll-interval 0.5 --fail-on definite
```

Any unreadable or rotated-away segment is counted explicitly under `coverage.not_analysed` and
`dropped_reasons` (exiting `3` rather than reporting a false clean). The JSON shape is specified
in [docs/schema/stream-v1.json](schema/stream-v1.json).

### Output formats

`--format` writes other formats made from the findings document; `airlean report
FINDINGS.json --format FMT[:FILE]` makes them later from a saved document (`--json`, or the
one `check` saves under `out/results/check/`; pass `--diagnostics DIAG.json|REC.jsonl` and
`--perf REC.perf.jsonl` to attach non-tiered channels to `markdown`/`html` reports).

| Format | Holds |
|---|---|
| `sarif` | SARIF 2.1.0 for GitHub code scanning and other SARIF viewers: one result per finding, rule id = kind. CONFIRMED and DEFINITE are `error`, SUSPECT `note`. `partialFingerprints["airlean/v2"]` is the fingerprint. A finding whose source line is in a file under the current folder has a file location; the others (library kernels, AIR lines) only the kernel as a logical location. A suppressed finding has an `external` suppression with the reason. `invocations` hold the exit status and the notes of an untrustworthy run |
| `junit` | JUnit XML: a test case `run` (an error when the run is not trustworthy, exit 3 or 4), then one per group of findings: CONFIRMED and DEFINITE fail, SUSPECT and suppressed groups are skipped. `--fail-on` does not change which cases fail |
| `github` | GitHub workflow commands: one `::error` annotation per group of CONFIRMED/DEFINITE findings that is not suppressed, with file and line when the source is under the current folder; at most 10 (GitHub's limit per step), then one warning with the number left; one warning per note of an untrustworthy run. SUSPECT findings are not annotated. When `$GITHUB_STEP_SUMMARY` is set, a Markdown summary (counts, coverage, every group) is appended to it |
| `suppress` | Draft `[[suppress]]` TOML entries for every unsuppressed finding |
| `markdown` | Standalone Markdown report generated from a saved findings JSON, including grouped findings, source and AIR excerpts, remediation advice, and the coverage table |
| `html` | Self-contained single-file HTML5 report (zero external assets, inline CSS only) with summary cards, expandable findings, highlighted source/AIR fault excerpts, and the coverage table |
| `xcode` | Single-line Xcode Issue Navigator diagnostics (`/abs/path/file.metal:line:col: error\|warning: [AIRLean <TIER> <kind>] in <kernel> ...`): CONFIRMED and DEFINITE emit `error`, SUSPECT emits `warning`, suppressed findings are omitted, untrustworthy-run notes emit `<airlean>:1:1: warning: [AIRLean NOTE] ...`, relative paths resolve to absolute paths, and findings without a source file fall back to `<kernel>:1:1:` ([docs/usage.md](usage.md)) |

### GitHub Action

AIRLean provides two composite GitHub Actions:

1. **In-repo composite action ([`action.yml`](../action.yml), [docs/usage.md](usage.md))**: use `qwopqwop200/AIRLean@v1` directly for a drop-in `airlean record` + `airlean analyze` + SARIF 2.1.0 upload + GitHub annotations workflow (`command`, `fail-on`, `upload-sarif`, `python-version`, `extra-args`, `airlean-version`, `sarif-category`, `working-directory`, `no-gpu`). See [docs/usage.md](usage.md) for full inputs, outputs, and examples.
2. **Standalone PR-mode action ([qwopqwop200/airlean-action](https://github.com/qwopqwop200/airlean-action))**: adds `kernel --spec`, `pytest --airlean`, and `osv check` modes, `actions/cache` baseline save/restore with `airlean diff`, and HTML report artifacts (`mode: osv` also runs on non-macOS runners when `airlean: source` is set, since prebuilt wheels bundle macOS arm64 Lean binaries only). See [airlean-action `examples/airlean-pr.yml`](https://github.com/qwopqwop200/airlean-action/blob/main/examples/airlean-pr.yml) for a complete PR-mode workflow.

```yaml
on:
  push:
    branches: [main]
  pull_request:
    branches: [main]

permissions:
  contents: read

jobs:
  airlean:
    runs-on: macos-latest       # free GitHub hosted macOS runner (runs --no-gpu; see below)
    steps:
      - uses: actions/checkout@<commit-sha>  # v7
      - id: airlean
        uses: qwopqwop200/airlean-action@main  # pin a commit SHA (or @v1 once tagged)
        with:
          airlean: source       # omit once a PyPI wheel release is published
          mode: kernel
          kernel-spec: launch.json
          baseline: auto
          upload-sarif: "false"  # set "true" + security-events: write on public repos (GHAS on private)
```

| Input | Default | Meaning |
|---|---|---|
| `mode` | `"check"` | What to run: `check`, `kernel`, `pytest`, or `osv` (`osv` runs offline on non-macOS runners too when `airlean: source` is set) |
| `command` | `""` | The program to check, with its interpreter (parsed via Python `shlex.split`, not `eval`), or pytest arguments in `mode: pytest`. Required for `mode: check` unless `kernel-spec` is given (setting `kernel-spec` auto-selects `mode: kernel` when `mode` is default `check`) |
| `kernel-spec` | `""` | Run `airlean kernel --spec PATH` instead of `airlean check -- COMMAND` |
| `args` | `""` | Further options of `check`, `kernel`, `pytest`, or `osv check` (parsed via `shlex.split`) |
| `airlean` | `"airlean>=1,<2"` | Wheel install from PyPI by default (`"airlean>=1,<2"`, or a pinned pip requirement / wheel URL, which carries the prebuilt Lean executables and CaDiCaL). Pass `source` to install from `$GITHUB_WORKSPACE` when `lean/lakefile.toml` and `airlean/` are present there, or otherwise shallow-clone `qwopqwop200/AIRLean` (at `airlean-ref`), and build Lean via elan (`lean/.lake` is cached by sources hash). |
| `airlean-ref` | `""` | Optional git ref (branch, tag, or commit SHA) of `qwopqwop200/AIRLean` checked out when `airlean: source` clones AIRLean outside an AIRLean workspace |
| `require-gpu` | `"false"` | Set `"true"` to fail with exit `3` when `airlean doctor` cannot access an Apple GPU instead of degrading to `--no-gpu` / `--airlean-no-gpu` |
| `baseline` | `auto` | PR-mode baseline handling: `auto` (save on `push`, restore + `airlean diff` on `pull_request` / `pull_request_target`, replacing exit `1` with `airlean diff`'s exit code for `check`/`kernel`, and optionally passing `--changed-since` in `mode: check` when `changed-since: "true"`), `save`, `compare`, or `off`. Baseline save/cache steps are skipped on `pull_request_target` and `mode: osv` |
| `baseline-key` | `airlean-baseline` | Cache key prefix for saving and restoring the branch baseline JSON |
| `changed-since` | `"false"` | When a baseline is restored for `check`, also pass `--changed-since` to skip unchanged kernels |
| `fail-on-coverage-drop` | `"false"` | Pass `--fail-on-coverage-drop` to `airlean diff` when comparing against a baseline |
| `html-report` | `"true"` | Generate a standalone HTML report (`airlean.html`) |
| `upload-html-artifact` | `"false"` | Upload the generated HTML report as a workflow artifact |
| `html-artifact-name` | `"airlean-report"` | Artifact name used when `upload-html-artifact` is `"true"` |
| `cache-results` | `"false"` | Persist AIRLean's cache (`${runner.temp}/airlean/cache`: compiled AIR and result cache) across runs via `actions/cache` (skipped on `pull_request_target` and `mode: osv`) |
| `upload-sarif` | `"false"` | Set `"true"` to upload the SARIF 2.1.0 file via `github/codeql-action/upload-sarif` (needs `security-events: write`; private repositories need GitHub Advanced Security) |
| `sarif-category` | `airlean` | Category passed to `upload-sarif` |

Outputs: `exit-code`, `sarif`, `json`, `html`, `diff-json` (when a baseline was compared),
`osv-json` (in `mode: osv`), and `baseline-restored` (`true`/`false`). Findings without a file
location in the repository (library kernels) may not show in code scanning; the step summary
shows every group and the baseline diff. The annotations need nothing.

Hosted runners: GitHub's macOS runners are virtual machines with a paravirtual Metal device,
not an Apple GPU. What AIRLean can do there (recording, GPU validation, the per-run canaries)
has not been measured. The action runs `airlean doctor --json` first; when it reports no Apple GPU and `require-gpu` is
`"false"`, `check`/`kernel` run with `--no-gpu` (`pytest` runs with `--airlean-no-gpu`) and the
step summary says so with doctor's output (set `require-gpu: "true"` to exit `3` instead). The
coverage block then says `GPU validation: not run`, so no CONFIRMED finding from the GPU stage
can appear and no clean GPU stage is claimed. Run `airlean check` / `airlean selftest` locally
on an Apple Silicon Mac for full stage A GPU validation and replay (if a downstream repository
ever runs `airlean-action` on its own Mac runner, never attach it to untrusted `pull_request` or
`pull_request_target` events).

## Other commands

### `airlean init`

```bash
airlean init [--ci] [--force] [--dir DIR]
```

Inspects the target project directory (default `.`) for Python (`mlx`, `pytorch`, `pytest`),
Swift / Xcode (`Package.swift`, `.xcodeproj`, `.xcworkspace`), CMake (`CMakeLists.txt`), or
standalone `.metal` shaders and writes a valid `.airlean.toml`. Passing `--ci` also generates
`.github/workflows/airlean.yml` using `qwopqwop200/AIRLean@v1` ([docs/usage.md](usage.md)). Existing
files are never overwritten unless `--force` is given (usage error, exit `2`).

### `airlean verify-opt`

```bash
airlean verify-opt BASELINE.metal CANDIDATE.metal \
  --kernel NAME --grid 64 --threadgroup 64 \
  --buf a=64:int32 --buf b=64:int32 --buf out=64:int32 \
  [--mode strict|fast] [--equiv-tier bit-exact|ideal-real|bounded-error] \
  [--spec-sha256 HEX] [--report-bound] [--extra-shape 63/32] \
  [--trace DIR] [--cpu-ref PATH [--cpu-ref-symbol SYM]] \
  [--dual-ad] [--fp-cert FILE] [--json -]
```

Lean-decided verification oracle for AI kernel auto-optimization loops (executed natively via
`airlean-bin cli` / `wavecheck`):

1. **Tier 0 (Compile, provenance & Lean static lint)**: hashes baseline, candidate, AIR, and effective `.spec` artifacts (failing closed with `spec_digest_mismatch` before Tiers 1–3 when `--spec-sha256` or `AIRLEAN_OPT_SPEC_SHA256` does not match), compiles both kernels, and runs `verdictcheck` `opt_lint` (`PrecisionLint`, `BarrierLint`, `ShiftAlignCheck`, `FeatureCheck`) on the candidate AIR.
2. **Tier 1 (Stage B safety)**: runs Lean `leaneval` across user, edge, and random fills (with non-zero sentinel prefills on writable outputs to catch no-op/skipped-tail shortcuts) plus any `--extra-shape` tail grids to catch OOB accesses, data races, barrier divergence, uninitialized reads, and UB.
3. **Tier 2 (Concrete differential & optional oracles)**: compares baseline vs candidate output bytes in Lean `leaneval` to fail fast on semantic drift before invoking SAT (with optional `--report-bound` diagnostic tightest observed float error bound, explicitly marked `proved: false`). Optional Wave 2–3 extensions decided via `airlean-bin wavecheck`:
   - `--trace DIR`: validates candidate harness traces via `OptTraceGate` (`opt_trace_gate`), rejecting unawaited command buffers, phantom kernels, stale runs, or receipt mismatches.
   - `--cpu-ref PATH [--cpu-ref-symbol SYM]`: runs a sandboxed C/C++/Swift/Rust executable or `.dylib` reference oracle and checks differential agreement via `CpuRefGate` (`cpu_ref_gate`).
   - `--dual-ad`: checks forward-mode symbolic AD adjoint consistency via `DualAd` (`dual_ad`).
4. **Tier 3 (Formal equivalence proof & structured repair hints)**: auto-generates a `.spec` from the AIR buffer metadata (or uses `--spec`) and proves equivalence with Lean `proveCheck --equiv` (`--equiv-tier bounded-error` accepts an explicit `--fp-cert FILE` or auto-extracts an FP error certificate via `wavecheck fp_extract`). Rejected runs automatically attach structured `repair_hints` computed by `Verdict/RepairHint.lean` (`wavecheck repair_hint`).

Lean (`AIRLean.Verdict.OptGate`, `verdictcheck` `opt_gate`) decides the final verdict, `assurance_badge` (`[OK]` / `[SCOPED]` / `[WARN]` / `[TAINTED]` / `[FAIL]`), `tainted`, `disclosed_gaps`, `assumptions`, and exit code: `0` (`accept`), `1` (`reject`), or `3` (`unverified`, only in `--mode fast` when no bug was found and formal proof was skipped or returned `unknown`).

### `airlean metallib-audit`

```bash
airlean metallib-audit FILE.metallib [-k/--kernel REGEX] [--kind KIND] [--no-lints] [--json [FILE]]
```

Runs a whole-archive audit of a compiled `.metallib` across all 9 Metal shader kinds (`vertex`,
`fragment`, `kernel`, `unspecialized`, `visible`, `stitchable`, `intersection`, `mesh`, `object`)
via `airlean-bin wavecheck` (`metallib_audit`): validates `MTLB` container structure and per-function
`HASH` integrity, lifts bitcode (`IR/BitcodeLift.lean`), and (unless `--no-lints` is passed) runs
static AIR lints (`Lint`, `MslUbLint`, `TileMaskLint`, `FrontierLint`). Repeat `--kind` to restrict
shader kinds or pass `-k/--kernel REGEX` to filter function names. Emits `findings-v1` JSON with
`--json`; exits `1` on fail-on findings, `0` otherwise (`2`/`4` on usage/tool errors).

### `airlean hw-litmus`

```bash
airlean hw-litmus [--from-histogram FILE] [--profile SLUG] \
  [--iterations N] [--runs N] [--kinds MP,SB,LB,IRIW,CoRR,WRC,RWC] \
  [--scopes threadgroup,device] [--orders relaxed,acq_rel,seq_cst] \
  [--fences none,tg_barrier,device_barrier] [--no-cache-thrash] [--json [FILE]]
```

Generates MSL weak-memory litmus kernels (`MP`, `SB`, `LB`, `IRIW`, `CoRR`, `WRC`, `RWC`) directly
from Lean (`Model/Litmus.lean` via `wavecheck litmus_kernel`), runs them on Apple Silicon Metal
across `--runs` independent dispatches of `--iterations` trials (default `3` × `4096`) — or
evaluates saved JSON histograms offline with `--from-histogram FILE` — and decides MSL specification
violations vs `HwProfiles` hardware drift via `Verdict/LitmusGate.lean` (`wavecheck litmus_gate`).
Exits `1` if any `CONFIRMED` violation or profile drift is detected, `0` otherwise.

### `airlean verify-det`

```bash
airlean verify-det FILE.ll [--mode strict|bounded] [--json [FILE]]
```

Verifies kernel determinism via `Prove/DeterminismCert.lean` (`wavecheck determinism_cert`) on an
AIR `.ll` file (or `.metal` source / JSON determinism spec): `--mode strict` (default) requires
bit-exact data-race-free execution and rejects float atomics; `--mode bounded` checks bounded-drift
float-atomic specs. Exits `0` (`certified`), `1` (`refuted`), or `3` (unverified/unknown).

### `airlean webgpu-gate`

```bash
airlean webgpu-gate FILE.ll [--json [FILE]]
```

Runs the WebGPU / Vulkan (Naga/Tint) translated-AIR admission gate via `airlean-bin wavecheck`
(`GuardAudit`, `RobustnessCert`, `ExecBudget`, `SpinDeadlock`; `IR/Parse.lean` accepts Naga/Tint
empty `asm sideeffect "", ""()` calls). Checks bounds-guard completeness, robustness certificates,
step budgets, and spin-deadlock freedom on a `.ll`, `.metal`, or JSON admission request. Exits `0`
(`ADMITTED`) or `1` (`REJECTED`).

### `airlean const-time`

```bash
airlean const-time FILE.ll [--secret-buf NAME] [--json [FILE]]
```

Checks constant-time secret non-interference via `Taint/ConstTimeCheck.lean` (`wavecheck const_time`):
scans `.ll`/`.metal` inputs for static secret-taint leads (`SUSPECT`, exit `3`), or verifies JSON
two-run relational witnesses for branch leaks, address leaks, and select regressions (`DEFINITE`,
exit `1`; clean exits `0`). Repeat `--secret-buf` to name secret buffers by name or index.

### `airlean air-reduce`

```bash
airlean air-reduce FILE.ll --target-line N [-o/--out OUT.ll] [--function NAME] [--json [FILE]]
```

Minimizes an AIR `.ll` file around 1-based instruction line `N` via Lean `IR/Reduce.lean`
(`wavecheck air_reduce`: backward slicing, branch simplification, and dead-code elimination while
preserving CFG well-formedness). Writes the reduced IR to stdout or `-o/--out OUT.ll` and optional
JSON stats with `--json`; exits `0` on success.

### `airlean check-batch-invariant`

```bash
airlean check-batch-invariant B1.jsonl BK.jsonl [--batch-size K] [--json [FILE]]
```

Compares two recordings (`B=1` vs `B=K`, default `--batch-size 4`) via `Prove/BatchInv.lean`
(`wavecheck batch_inv`) to detect batch-size-dependent dispatch switches (PSO switch, threadgroup
size change, or non-linear grid scaling). Exits `1` when a switch is detected, `0` otherwise.

### Native CLI utilities (`lint-report`, `verify-receipt`, `metal-info`, `wavecheck`)

```bash
airlean lint-report FINDINGS.json REPORT.md [--json [FILE]]    # alias: report-lint
airlean verify-receipt RECEIPT.json [--json [FILE]]
airlean metal-info [--host-bin PATH] [--json [FILE]]
airlean wavecheck OP [JSON_FILE] [--json [FILE]]
```

- `airlean lint-report` (alias `report-lint`): validates a Markdown report against its `findings-v1` JSON ground truth.
- `airlean verify-receipt`: checks structural and SHA-256 digest integrity of a `verify-opt` receipt JSON file.
- `airlean metal-info`: queries native Apple Silicon Metal GPU properties via `airlean-metal-host` (`lean/ffi/metal_host.m`).
- `airlean wavecheck`: invokes any of the 57 compiled Lean Wave 1–9 checker ops directly (passing request JSON from `JSON_FILE` or stdin).

### `airlean setup`

Builds the recorder dylib, checks the Metal toolchain (`xcrun metal`), the Metal device, that
the interpreter can be recorded, and which libraries are importable. Prints a checklist; exit
status 4 if a check failed, as `doctor`. When the Metal toolchain is missing and Xcode is
installed, it asks whether to run `xcodebuild -downloadComponent MetalToolchain` and runs it
only on a yes typed at the terminal. `check`, `record` and `doctor` build the recorder on first
use, so apart from `--lean` in a checkout, `setup` is needed only for the extras below.

| Option | Meaning |
|---|---|
| `--lean` | `lake build` in `lean/`: the proofs and `airlean-bin` (with shims for all 22 Lean runtime subcommands in `airlean.lean.EXES` / `PROD_SUBCMDS`, including `cli`, `nativecli`, `wavecheck`, and 6 Core Engine subcommands), which decide verdicts, coverage, inter-dispatch/NaN/Metal API/symbolic findings, Wave 1–9 checks, `airlean verify` (`airlean-check`), and `airlean prove` (`proveCheck`). Needs elan and the source repository (no Mathlib). In an installed package it only checks the wheel's Lean binary |
| `--mlx-air VERSION` | Fetch MLX's kernel sources at `VERSION` (`0.32.4`, ...) or `head` (blobless sparse clone in `corpus/mlx` of the checkout, or `$AIRLEAN_CORPUS`: only `mlx/backend/metal/kernels` and `python/tests`) and compile every kernel to textual AIR in `out/cache/air/mlx-<VERSION>/ll` with MLX's own compiler flags. Repeatable. Such an AIR index is used for a kernel only when it was built for the version of the package that installed the recorded library |
| `--python PY` | Also check another interpreter (e.g. a venv with a different library version) |
| `--rebuild` | Rebuild the recorder dylib |
| `--force` | Recompile MLX AIR even if present |
| `--jobs N` | Parallel compiler processes for `--mlx-air` (default 8) |

**Math tables.** When the Metal toolchain and the GPU are present, `setup` also measures the
GPU's math functions (about a second) into `out/cache/mathtab/`, one file of about 9 MB per GPU
and macOS build (checklist line `math tables`). The tables are used only on a GPU with a matching
verified profile in `airlean/profiles/*.json` (today Apple M1, Apple M2, Apple M4 Pro, Apple M5
Pro, and Apple M6) and only
when the measured tables have the hash recorded for it. They cover the half-precision
transcendental functions (`exp`, `log`, `sin`, `tanh`, ... 21 in all) and fp32 `fast::rsqrt`,
`fast::sqrt`, `exp2`, `fast::exp` and `fast::exp10` in code compiled with fp32 denormals off.
With them the evaluator, Lean's taint monitor and the witness replay compute such a call as the
GPU does wherever the compiler cannot rewrite the code around it
([apple-gpu.md](apple-gpu.md#46-math-functions)), so a finding whose address, branch or divisor
depends on its result can be DEFINITE or CONFIRMED instead of SUSPECT. Without them these
functions stay approximate and such findings stay SUSPECT; nothing else changes. Other GPUs
give `skip`. On a listed GPU whose tables differ from the recorded ones, or when the
measurement fails, the line fails and the tables are not used. A run measures missing tables on
first use, so `setup` only does it ahead of time.

### `airlean doctor`

Checks that AIRLean can run on this machine and that its results can be trusted here. Each
check prints `ok`, `warn` or `fail` and, under a warning or a failure one line of what to do.
Exit status 0 when no check failed (warnings allowed), 4 when one did. Pass `--json [FILE]`
for machine-readable output ([schema/doctor-v1.json](schema/doctor-v1.json); default stdout).

| Check | Fails or warns when |
|---|---|
| Metal toolchain | `xcrun` cannot find `metal`, `metal-as`, `metal-opt` or `metallib`, or `metal --version` fails |
| GPU | There is no Metal device, `airlean-metal-host` (`lean/ffi/metal_host.m`) cannot query Metal, or the GPU is not of an Apple family. Prints the GPU and its family (`Apple9` for M4) |
| tested build | Warns when `(GPU family, macOS major.minor, OS build, chip)` is not in the committed profiles under `airlean/profiles/*.json` ([compat.md](compat.md)): the measured GPU behaviour its rules rely on ([apple-gpu.md](apple-gpu.md)) may differ. `airlean check` prints the same warning as one line on stderr |
| recorder build | The recorder dylib cannot be built from `airlean/interpose.m` |
| Lean deciders | Checks the 22 Lean runtime subcommands in `airlean.lean.EXES` / `PROD_SUBCMDS` (`airlean-bin`, including `cli`, `nativecli`, `wavecheck`, and the 6 Core Engine subcommands); fails if `airlean-bin` is not built or is stale. Fix: `airlean setup --lean`; in an installed package, reinstall the macOS arm64 wheel |
| CaDiCaL (SAT solver) | Warns if no `cadical` binary is found (wheel bundle, `elan which cadical`, or `PATH`); needed for `prove`, `--symbolic`, and `overflow` |
| untrusted sandbox | Warns if `/usr/bin/sandbox-exec` is missing or fails (needed for `analyze --untrusted`) |
| `--probes` | The [per-run canaries](#per-run-canaries) run now: GPU validation checks 4 kernels (in-bounds twin, device OOB write/read, threadgroup OOB write), the Stage B evaluator canary checks `canary_oob` (`DEFINITE` `oob-write`) and `canary_inb` (no findings) via `leaneval`, the ordering checker must report a planted race, and in source checkouts on Metal 4.1 a packed FP8 numeric sanity probe runs. A few seconds |

### `airlean demo`

Runs `airlean check` on [docs/examples/demo.py mlx-oob](examples/demo.py), a custom MLX kernel
whose last thread reads one element past the end of its input
([usage.md](usage.md)), then explains the output. With PyTorch and no MLX it
uses [docs/examples/demo.py torch-oob](examples/demo.py); with neither, it falls back to the
bundled Metal example (`docs/examples/demo.py metal-oob`). In installed wheels, it uses the
built-in Metal demo shader without needing the source checkout. The exit status is the
check's: 1, since the example has a bug. A few seconds; the expected output is in the
[README](../README.md#quick-start).

Every program in [docs/examples/](examples/) has a fixed twin (`*_fixed.py`) and an `.expected`
file with the lines its check must print (` ... ` stands for the parts that vary, such as AIR line
numbers).

### `airlean selftest`

Checks AIRLean itself on this machine: runs `doctor --probes` and the bundled buggy/fixed example
pairs (plus checkout regression fixtures when run from a source checkout, [compat.md](compat.md)).

| Option | Meaning |
|---|---|
| (none) | Runs `doctor --probes` and the default self-test buggy/fixed cases |
| `--full` | Runs the extended self-test suite when available in a source checkout |
| `--conformance`, `--no-gpu` | Run the WGSL/MSL conformance checks via `airlean-bin`, optionally without GPU replay |
| `--share` | End with a block to paste into a platform report: the chip and GPU family, macOS, the Metal toolchain, library versions, how many cases pass, and which differ or could not run. No paths and no user names |

Exit status: 0 every case matches expected verdicts, 1 a case's verdicts differ (a finding missed
or new on this machine; the lines under the case say which), 4 a case could not run.

### `airlean verify`

```bash
.venv/bin/airlean analyze run.jsonl --witness certs/
.venv/bin/airlean verify certs/*.json [--recording run.jsonl] [--max-bytes N] [--max-steps N] [--max-moves N] [--max-trace N] [--max-releases N]
```

`--witness DIR` (`analyze`, `check`) writes a witness certificate for each DEFINITE finding (and CONFIRMED findings promoted from DEFINITE);
`verify` re-checks them against the recording, which must still exist (`--recording` names it
when it moved), and prints one verdict per file: verified (exit 0), refuted (exit 1) or cannot
check (exit 3; the worst verdict wins). A file that is not a certificate is a usage error
(exit 2). Lean's `airlean-check` replays the witness from the recording. What is checked:
[analyses.md](analyses.md#witness-certificates---witness-dir-airlean-verify).

### `airlean prove`

```bash
.venv/bin/airlean prove docs/examples/add.metal docs/examples/add.spec
```

Proves that a kernel meets a specification for all inputs and thread schedules (exit 0), or
refutes it with a counterexample (exit 1); exit 3 when neither was reached. It needs no program
and no recording. A proof is a SAT certificate that Lean checks (`proveCheck`, with the CaDiCaL
of the Lean toolchain). The specification language, the options and the limits are in
[analyses.md#prove-mode](analyses.md#prove-mode-airlean-prove).

### `airlean rec` (`info`, `validate`, `rotate`, `pack`, `unpack`)

```bash
.venv/bin/airlean rec info run.jsonl
.venv/bin/airlean rec validate run.jsonl
.venv/bin/airlean rec rotate PID [--recording BASE.jsonl] [--to NEXT.jsonl]
.venv/bin/airlean rec pack run.jsonl [--out run.pack.tar.gz] [--redact-weights] [--weight-min-bytes 65536]
.venv/bin/airlean rec unpack run.pack.tar.gz --out /tmp/unpacked
```

`rec info` describes a recording: format version, size of each file (and of the `libs/`
folder), the process images with their dispatch counts and whether each ended, the most
frequent kernels, how many snapshots are exact and why the others are not, the library
manifest, the recorder's notes, and a one-line validation result. It exits 0.

`rec validate` checks every line of every file against the
[recording format](architecture.md#validation): types, lengths within allocations,
budgets, grid sizes and unique keys, then the gaps `analyze` would report. It prints one
`problem:`, `gap:` or `note:` line each and exits 0 when the recording is valid, 4 when it is
corrupt (a line AIRLean cannot use, a newer format, a changed library) and 3 when it is
incomplete (lost or torn lines, a process without an exit line, unrecorded children). Use it
on a recording from elsewhere before analysing it.

### `airlean analyze --untrusted`

```bash
.venv/bin/airlean analyze --untrusted their.jsonl --report report.md
```

A recording is a program: analysing it compiles its Metal source and replays its kernels. Use
`--untrusted` for a recording you did not make. It runs `rec validate` first and refuses a
corrupt recording (exit 4). It runs the Metal toolchain in a deny-default sandbox (no network,
no reads outside the toolchain and the call's own folders). It reads metallibs only from the
recording's `libs/` folder and refuses sources above 4 MiB and metallibs above 256 MiB. It
also turns stage A off (`GPU validation: not run (--untrusted without --allow-gpu)`), because
the recorded kernels could hang or fault your GPU; `--allow-gpu` turns it back on. Refused code
is listed as not analysed, with the reason. The files it writes are private (folders 0700,
files 0600). [SECURITY.md](../.github/SECURITY.md) has the details.

### Repro bundles

```bash
.venv/bin/airlean export run.jsonl (--seq 12 | --fingerprint ID) [--pid PID] [--out DIR] [--air FILE.ll] [--no-minimise]
.venv/bin/airlean export run.jsonl --seq 12 --seq-b 13 [--relation concurrent-encoder|same-encoder|cross-cb]
```

`export` writes a folder that reproduces one recorded launch—including GPU-pointer launches
(`resources` + `pointer_fixups`) and indirect dispatches (`dispatch_kind: "indirect"`)—or a
2-launch inter-dispatch pair (`--seq A --seq-b B`) sharing common buffers: the one whose line
in the recording has `"seq": N` (`--pid` chooses the process when several have one; for a seq
that no launch has, `export` lists the recorded launches). The folder is `--out DIR` (new or
empty),
by default `out/results/bundles/<kernel>-<seq>` (or `out/results/bundles/<kernelA>-<seqA>-<kernelB>-<seqB>`
for a `--seq` / `--seq-b` pair). It is meant to be shared: it holds only the
input bytes the launch's symptoms need, versions but no paths of this machine, and the kernel's
code (source without its `#line` markers); it runs without AIRLean. Read the source before
sharing it: comments in it are shared too.

| File | What it holds |
|---|---|
| `run.py` | Replays the launch standalone and checks it (below). Exit 1: reproduced; 0: not reproduced; 2: cannot run (no GPU or library does not load) |
| `launch.json` | The kernel, its code file, the function constants, the grid (and the recorded grid), the threadgroup size and memory, the bytes arguments, the buffers and their bindings, the checks, and the symptoms the export saw |
| `kernel.metal` or `kernel.metallib` | The kernel's source (runtime-compiled kernels) or a metallib with its one function, assembled from its AIR |
| `buffers/<name>.bin` | The bytes of each buffer the symptoms need; a buffer without a file starts as zeros |
| `README.md` | What the bundle shows, on which machine, and how to run it |

`run.py` runs three checks, each in a child process:

- **validation**: one run under Metal's shader validation, which reports invalid loads and
  stores;
- **repeat**: three runs with the same inputs; different results show a race or a read of
  memory nobody wrote. Skipped for kernels with atomics, whose results may legitimately vary;
- **neighbour**: four runs with the 4096 bytes after every buffer set to 0x00, 0x47, 0x00,
  0x47. A change of those bytes shows a write past the end of a buffer. A result that follows
  them shows a read past it, but only when the repeat check ran and saw the same result three
  times.

A command buffer that fails with a page fault, an invalid resource, a memoryless or a stack
overflow error counts too. `run.py --recorded` replays the recorded grid when the bundle's is
smaller; `run.py --observe` prints what the checks saw as JSON.

How the bundle is made:

1. The launch's inputs must be exact: its recorded snapshots, or the bytes stage A's chained
   replay gives them. Otherwise `export` exits 4: a bundle would replay other data.
2. Its symptoms are what `run.py` sees on the bundle with every input, plus the evaluator's
   CONFIRMED and DEFINITE findings on the same launch (`launch.json` "interpreter").
3. **Redaction**: each buffer in turn, largest first, is replaced by zeros. It stays left out
   only when the symptoms stay exactly the same: none lost, none new.
4. **Minimisation**: the grid is halved along each axis (a partial last threadgroup stays
   partial) while the symptoms stay exactly the same, for at most 16 runs; `--no-minimise`
   keeps the recorded grid.

So each claim of the bundle was observed again on the bundle as written. A launch whose
findings `run.py` cannot observe gives a bundle that exits 0; its README and `launch.json` still
list the evaluator's findings, which need AIRLean to check. `export` exits 0 when the bundle is
written, and leaves no folder behind when it fails.

`--air FILE.ll` replays and evaluates the kernel from that AIR instead of the code the
recording names: for a recording made with a library that is not installed here, or for a
fixed build of the kernel (the clean twin of a bundle).

`export` exits 4 for unsupported `dispatch_kind` values, empty grids/threadgroups, textures,
sampler states, `attribute_stride` bindings, unknown prefix bytes, unrecorded pointer-fixup
holders, or unrecorded pointer targets.

**Apple code.** Apple's code is never copied into a bundle. For a launch of an Apple library
under `/System/` (an MPS kernel), the bundle names that library and `run.py` loads it from its
path, so it replays the same code only on the macOS build the README names. The README also
gives the MPS and MPSGraph framework versions and what a Feedback Assistant report needs. An
Apple library built in memory (MPSGraph) has no file to load: `export` exits 4.

### `airlean report-fp`

```bash
.venv/bin/airlean report-fp run.jsonl (--fingerprint ID | --seq 12) [--pid PID] [--out DIR] [--air FILE.ll] [--no-minimise] [--archive [FILE]]
```

Builds a redacted false-positive report folder (default `out/results/fp-reports/<kernel>-<seq>`,
with `ISSUE.md`, `environment.txt`, `suppress.toml`, and optional `.tar.gz` or `.zip` archive via
`--archive`) around a recorded finding so you can file an issue without leaking host paths,
usernames, or unrelated buffer weights.

### `airlean nan-origin`

```bash
.venv/bin/airlean nan-origin train.py                                # `.py` auto-wraps with non-SIP Python
.venv/bin/airlean nan-origin [-c CODE] -- .venv/bin/python train.py  # record, then look
.venv/bin/airlean nan-origin run.jsonl --instr                       # an existing recording
```

Where does a NaN or Inf come from? The command names, per process, the first launch whose
inputs were exact and finite and whose output has NaN or Inf. For a small MLX network with an
`mx.log` layer whose input goes negative (`--instr`):

```
NaN/Inf origin: seq 76 v_Logfloat32float32 [library mlx 0.32.4]
  python: evaluated at mlp.py:15 (mx.eval)
  binding 1 (float): 4 NaN, 0 Inf (seen in the input of seq 77), from exact inputs without NaN or Inf
  first NaN made at AIR line 13: %8 = tail call float @air.log.f32(float %7) #2
    operands (-0.0650001) -> nan; thread (0, 0, 0) of threadgroup (0, 0, 0); 4 time(s)
```

- With a program, it is recorded with after-snapshots (`MTLREC_AFTER=1`) into a new folder,
  which is deleted afterwards unless `--keep`. `-q` and `--timeout` work as for `check`; a
  program that fails gives exit 3, a tool failure exit 4, otherwise the exit status is 0
  whatever was found.
- Element types come from each kernel's AIR, never from a guess. Apple code (no AIR without
  `AIRLEAN_APPLE_AIR=1`) and launches whose AIR cannot be had are not judged; their count is printed.
- An output is read from the command buffer's after-snapshot when no later launch in it binds
  the buffer, else from the exact snapshot of the next launch that binds it. Only elements that
  changed count; copy/fill blits from `<rec>.events.jsonl` are tracked across pooled buffers.
- Every binding the kernel may read must be exact and free of NaN/Inf. Otherwise the launch is
  not named: the NaN may have come in through that input. The report then names the first
  launch with a NaN/Inf output and why it was not named, or the first launch that read one.
- `--instr` runs the origin launch once more in the evaluator, on the recorded inputs, and
  names the first instructions that made NaN or Inf from finite operands, with the operands,
  the thread and the source line when known. For arithmetic, conversions, `sqrt` and `fma` it
  also names the cause, which IEEE arithmetic proves: `0/0`, `division by zero`, `remainder by
  zero`, `square root of a negative` or `overflow`.
- The origin rule and the causes are decided by Lean (`nancheck`,
  [lean.md](lean.md#what-lean-decides)).

The result is a lead, not a finding: no tier, nothing in `check`'s exit status.

### `airlean explain`

```bash
.venv/bin/airlean explain run.jsonl (--seq 12 | --fingerprint ID) [--pid PID] [--finding K] [--last 30] [--causal-slice] [--preview] [--patch] [--json [FILE]]
```

Shows how the witness thread of a finding got there. Launch `seq` is analysed again (stage B,
as `analyze` does; `--preview` enables preview checkers during re-analysis, and `--causal-slice`
prints the full trace and appends the backward SSA/data-and-sync causal chain of the faulting
instruction while adding `causal_slice` to `--json`); finding `K` (default 1) among those that name a thread is printed, then its
threadgroups run once more and the witness thread's last instructions before the finding are
listed: AIR line and text, the value each produced, and the source line when known. For a race
the partner's access follows. Only the witness threadgroups run, so a finding that depends on
another threadgroup may not occur again; a note then says so. `--pid` picks the process when
the recording holds several.

`--patch` adds an advisory AIR patch using four strategies: (1) for races between threads of one
threadgroup, barrier widening or insertion (or `simdgroup_barrier` when both threads are in the
same SIMD group); (2) for an out-of-bounds read or write of a buffer argument `buf[i]`, a bounds
guard that skips the access when `i` is not below the buffer's element count in this launch;
(3) for misaligned accesses, relaxing the alignment to `, align 1`; and (4) for uninitialised reads,
zero-initialising local `alloca` or threadgroup memory. The patched kernel runs again with the same
launch, and the patch is shown only if the patched run is complete, no longer reports the finding
and reports nothing new. Otherwise `advisory patch: none` is printed. A patch is advice: it never
changes a finding, tier or exit status, and its OOB guard uses this launch's size; the real fix
compares against the kernel's own bound.

### Performance channel

```bash
.venv/bin/airlean perf run.jsonl [--no-gpu]
.venv/bin/airlean perf diff old.perf.jsonl new.perf.jsonl [--json [FILE]]
.venv/bin/airlean analyze run.jsonl --perf ...
.venv/bin/airlean export run.jsonl --seq 12 --gputrace [--out FILE.gputrace]
```

Performance facts are kept apart from the findings. A perf note has no tier. It is never added
to the findings, the findings document, SARIF, JUnit or a baseline, and it never changes the
exit status. `airlean perf` exits 0 unless it cannot run (2, 4). `analyze --perf` runs the
channel after the analysis; a failure of the channel is only reported on stderr.

The notes go to `<rec>.perf.jsonl`: a header line (`"schema": "airlean-perf"`, version 1, the
machine, and what was not measured), then one note per line with `kind`, `kernel`, `seq`, `pid`,
`quantity` (numbers, units in the key names), `method`, `coverage` and `extra`. `airlean perf`
prints a formatted summary table (`perf.section()` renders the Markdown section for reports), and
`airlean perf diff old.perf.jsonl new.perf.jsonl` compares two `.perf.jsonl` runs for timing,
`maxTotalThreadsPerThreadgroup` (register-pressure) regressions, threadgroup memory growth, and
SIMD lane utilization changes.

**Facts from the evaluator.** Launches run in the evaluator as for the race checker's access
sets: every threadgroup, 20 s per launch, at most 64 launches per recording (the header says
what was left out). Only accesses whose address does not depend on unknown data count.

- `perf-dead-write`: bytes an operation wrote that a later operation of the same command buffer
  overwrote before any operation read them. Claimed only when every operation between them that
  binds the buffer is ordered after the writer and has a complete access set, when no dispatch
  of the command buffer can reach memory other than its bindings, and for a buffer outside heaps
  that one queue alone uses.
- `perf-noop-write`: a launch whose every written byte already held the value it wrote, from
  its recorded inputs (complete access set, no atomics).
- `perf-access`: per kernel and AIR line, loads and stores of each SIMD group: for device
  memory, the distinct 64-byte segments each SIMD access touches against the minimum for its
  bytes; for threadgroup memory, SIMD accesses whose lanes use different words that are all the
  same word mod 32. These are the two effects measured on M4
  ([apple-gpu.md](apple-gpu.md), section 11); they are counts of what this recording did, not
  predicted slowdowns.

**Metal runtime pipeline & SIMD utilization facts** (recorded directly from `MTLComputePipelineState` and dispatch geometry — never heuristic AIR estimates):

- `perf-occupancy`: official pipeline properties (`maxTotalThreadsPerThreadgroup`, `threadExecutionWidth`, `staticThreadgroupMemoryLength`, dynamic and total threadgroup memory bytes, and `tg_max_ratio` = dispatched threads / `maxTotalThreadsPerThreadgroup`).
- `perf-simd-util`: deterministic SIMD lane utilization when a dispatch's threadgroup size (`x*y*z`) is not a multiple of `threadExecutionWidth` (reporting active lanes, total SIMD lanes, wasted lanes, and utilization ratio).

**GPU time per launch** (`perf-time`; not with `--no-gpu`). One launch of each launch signature
is replayed alone, with its recorded inputs and shader validation off: a warm-up run, then 5
timed runs of `GPUEndTime - GPUStartTime`. The note gives the median, the range, the number of
launches with that signature and their estimated total; the table ranks the signatures by that
total. The times come from this machine under its current load: compare them with each other,
not with other machines.

**Xcode GPU trace** (`export --gputrace`). Launch `seq` is replayed with its exact inputs inside
a Metal GPU capture, written to a `.gputrace` document (default
`out/results/gputrace/<kernel>-<seq>.gputrace`). Open it in Xcode to read Apple's counters, the
shader cost per source line and, on M3 and later, the performance heat maps. AIRLean does not
model hardware bank conflicts, register spills, or branch divergence (while `perf-occupancy` and
`perf-simd-util` report Metal's pipeline limits and SIMD lane utilization); Xcode measures the
hardware counters directly.

### `airlean completion`

```bash
airlean completion bash   # or zsh, fish
```

Prints shell completion scripts for `bash`, `zsh`, or `fish` to stdout.

## How the analysis runs

### Recording lifecycle

A recording can take gigabytes, so `check` keeps the findings and not the recording:

- Each run records into a new folder `out/recordings/check/<program>-<time>-<pid>/`
  (`<program>` is the script, the `-m` module or the executable; `code` for `-c`). It also
  holds the `libs/` copy of metallibs loaded from memory (about 125 MB for PyTorch).
  `recorded N launches of K kernels (SIZE)` gives the size, `libs/` included.
- The findings document is always saved to `out/results/check/<program>-<time>-<pid>.json` (or
  `out/results/check/<recording stem>-<time>-<pid>.json` when `--out` is passed), also without
  `--json`.
- After the analysis the recording is deleted only when no findings were reported: its folder,
  or with `--out` its files (a `libs/` folder next to it may be shared and stays). Runs with any
  finding, `--keep`, an interrupt, or an uncaught analysis error keep the recording and print its
  path.
- Identical launches are snapshotted at most twice (`MTLREC_DEDUPE_N=2`; 0 snapshots every
  launch). Later ones are recorded without data. The recorder's signature holds everything the
  analysis's launch signature does, and a launch that reaches memory through GPU pointers is
  never skipped, so a skipped launch counts as "same kernel, shape and arguments as an analysed
  launch" in the coverage block.

### Time controls

Stage B runs the threadgroups of a launch in priority order: first the corners of the
grid (the first and the last threadgroup along each axis, which hold the partial tiles of a
grid that is not a multiple of the threadgroup size), then the shape boundaries (threadgroups
whose thread positions cross 2^15, 2^16, 2^24, 2^31 or 2^32, and power-of-two positions of the
threadgroup grid), then the rest of the grid (`all`) or a seeded sample (`auto`). The time limit
cuts the sequence from the end, so a launch that is too large for it still has its boundary
tiles checked, where index bugs usually show. The limit is also checked inside a threadgroup,
so one slow threadgroup stops near it as well. A finding reported before the stop keeps its
tier; the threadgroup counts as not run. `--symbolic` checks the threadgroups stage B did not
run.

A DEFINITE from a launch with generated input bytes must survive three re-runs with other
fills (multi-fill, [architecture](architecture.md)). The re-runs share what the first run left
of the time limit, at least half of it, so a launch takes at most about 1.5 times the limit. A
re-run the limit stops before it sees the finding again does not confirm it: the finding is
SUSPECT, with `not reached: time limit` in its `multi_fill` detail.

### Launch filters

`--kernel`, `--skip-kernel`, `--after-mark` and `--before-mark` choose the launches that are
validated (stage A's validation replay, stages B to D) and reported; the filters combine (a
launch must pass all of them). They do not change what the other launches mean for the chosen
ones: stage A still replays the earlier dispatches of a chosen launch's command buffer so that
their outputs chain into its inputs, and the inter-dispatch checks still read the whole ordering
trace. An inter-dispatch finding is reported when either of its two operations is a chosen
launch. The other launches count as `not analysed: filtered` in the coverage block. A filter
that chooses no launch makes the run untrustworthy (exit 3); when a `--kernel` glob matches no
recorded kernel, the reason names up to five recorded kernels that contain its text (MLX's
Hadamard kernels, for example, are `n1hadamard_*`, `n2hadamard_*` and `mhadamard_*`). A mark is
set by the recorded program with `mtlrec_mark(label)` (`airlean.client.mark`); an unknown label
is a usage error that lists the recording's marks.

### Findings document

`--json F` writes one JSON object at the end of the run, described by the JSON Schema
[schema/findings-v1.json](schema/findings-v1.json):

| Key | Holds |
|---|---|
| `schema`, `schema_version` | `"airlean-findings"`, `1` |
| `airlean_version`, `cwd` | the AIRLean version and working directory |
| `docs` | the path of `docs/analyses.md` in the AIRLean checkout (the repository URL for an install without `docs/`): what the tiers mean and what to do with a finding |
| `environment` | where the analysis ran (Python, macOS version and build, CPU architecture, GPU model, `xcrun metal --version`, Xcode version, AIRLean commit), the Python packages (`"mlx 0.32.4"`) whose metallibs the recorded launches ran, and `recorded`: where the recorded program ran (one entry per distinct environment of its processes). The Markdown report shows the same at its top |
| `exit_code`, `notes` | the run's exit status and why it failed or is not trustworthy |
| `stats` | counters of the stages (in the text output only with `--debug`) |
| `coverage` | the [coverage block](#coverage-block) |
| `findings` | every finding, most severe first, SUSPECT included; `details.owner` is the owner label; findings of one root cause share a `group` number; each has a `fingerprint` ([Fingerprints](#fingerprints)) and optional `cwe` / `security_severity` |
| `not_analysed` | each kernel that was not analysed and why |
| `kernels`, `skipped` | kernel name and code hash of every selected launch, and kernels skipped by `--changed-since` |

Readers should ignore keys and finding kinds they do not know: new keys keep the schema
version, removed or changed keys raise it. Schema version 1 is frozen
([compat.md](compat.md#stability)).

`check` also saves, for PR mode: `command` (the checked program) and `repo` (the commit of the
git repository of the current folder, and whether tracked files had uncommitted changes).

### Fingerprints

A fingerprint is 16 hex digits made from a finding's kind, its kernel's name and its place:

1. the source file's name and line, when the finding has one (kernels built from recorded
   source, `mx.fast.metal_kernel`, `torch.mps.compile_shader`);
2. else the AIR instruction it is about, without what a compiler version renumbers or renames:
   value and label names, metadata and attribute numbers and the line number are left out; the
   function's name, the instruction's text and how many identical instructions come before it
   in the function stay (`details.air_anchor`);
3. else the AIR line (a finding of a stage that saw no AIR file, e.g. some inter-dispatch
   findings when stage B did not run).

The same code gives the same fingerprint on any machine, and with any Metal compiler as long
as the compiler emits the same instructions for the finding's place. A compiler that emits a
different instruction there, or reorders identical instructions, changes the fingerprint; so
does any change of the kernel's name or of a source line above the finding. A changed
fingerprint shows the finding as new, never hides one. Fingerprints of the third kind hold only
for the same toolchain. The SARIF key is `airlean/v2`.

### Result cache

`check` and `analyze` keep each launch's results of stages A, B and C in `out/cache/results/`
and use them again when a later run records the same launch. The key holds everything those
results depend on: the launch as recorded (kernel, launch shape, function constants, the
offset, length, every input byte of each binding, which bindings share a buffer, and GPU
addresses when the launch uses GPU pointers), the content of its code, AIRLean's own files and Lean sources, the macOS build, the
chip, the Metal compiler, the options that change a result, and the `AIRLEAN_*` variables (except path and housekeeping
variables such as `AIRLEAN_OUT`, `AIRLEAN_CACHE_MAX_GB`, `AIRLEAN_SEAL_LOG`, and
`AIRLEAN_CONTENT_STORE`). A launch with an input byte
unknown at recording time (one stage A chains from an earlier launch) or with code that cannot
be read gets no key and is analysed every time. The run says how many launches the cache served
(`analysed N launches ...; the result cache served K of them`). Not cached: the inter-dispatch
checks, stage D, the canaries, and runs with `--witness`. A result cut by the time limit is
served as it was stored; `--no-cache` analyses again (e.g. on an idle machine). The cache is
trimmed with the other caches (`AIRLEAN_CACHE_MAX_GB`).

How much it saves depends on the program: launches whose inputs depend on an earlier launch in
the same command buffer cannot be keyed at recording time, whereas independent launches hit the
cache across runs.

### Memory

The recording is read as a stream and snapshot bytes are loaded when used, at most 256 MiB at a
time ([architecture.md](architecture.md)). Stage A keeps the inputs it reconstructs
only for the launch that stage B runs per launch signature, so the memory of `check` and
`analyze` grows with the number of launch signatures and the size of their buffers, not with
the number of launches. Each worker (`--workers`) adds its own memory. Peak RSS and wall time
of the analysis on an M4 Pro (result cache off):

| program | launches (signatures) | recording | peak RSS, time |
|---|---|---|---|
| MLX tiny transformer training, 3 steps | 2030 (492) | 16 MB | 233 MB, 51 s |
| the same, 12 steps | 7322 (497) | 63 MB | 390 MB, 51 s |
| llama.cpp stories260K f32, 8 tokens | 872 (165) | 5 MB | 13.2 GB, 243 s |
| the same, 64 tokens | 6976 (192) | 39 MB | 13.3 GB, 608 s |

llama.cpp binds one 38 MB compute buffer at several indices of every launch, so each launch
signature stage B runs holds tens of MB of reconstructed inputs.

### Per-run canaries

A run with the GPU on also checks that its checks still fire (executed natively via
`lean/ffi/metal_host.m` and `airlean-bin`). Three planted faults (device OOB write, device OOB read, and
threadgroup OOB write) are replayed under the Metal validation layer the same way stage A replays
a launch and must be CONFIRMED; their in-bounds twin must give nothing.
This catches a validation layer that silently stopped working (environment variables, an OS
update), which would otherwise make stage A report every launch as clean. A writer and a reader
racing in a concurrent encoder, on a synthetic ordering trace, must be a DEFINITE
`dispatch-race` from the ordering checker; the same pair with a buffer barrier between them must
give nothing. This canary is skipped with `--no-sem` or `--no-hazard`. The coverage block says
`GPU validation: ran; self-check passed` when every canary was reported. A missed canary, a twin
that fires, or a canary that cannot run is a tool failure (exit 4) with a message saying which.
The canaries run in child processes alongside the analysis and take about a second.
`AIRLEAN_CANARY_BREAK=validation` runs the validation canary without the validation layer, to
check that this gives exit 4.

### Apple code

Dispatches whose library lies under `/System/` are Apple code. So are dispatches whose library
or pipeline was created by an image under `/System/` (the `caller_image` field of a recording),
or whose pipeline links, or stitched library uses, functions from there (`linked_libraries`).
By default AIRLean does not disassemble Apple code. Stage A still replays these launches: it
rebuilds the pipeline from the metallib under `/System/` by function name and function
constants, with the recorded buffers and arguments. A launch with exact inputs runs under GPU
validation and, without validation, four more times with sentinel guards after its buffers,
which show a write or a read past a buffer that validation does not report
([analyses.md](analyses.md#sentinel-guards)). Such launches count as "Apple code, GPU replay
only" in the coverage block. The others count as "not analysed: Apple code", with why stage A
did not replay them; `--live-validation` also checks them in a second run of the program. With
`--apple-air` stages B and C also run on them, and the ordering checker uses their access sets.
Their findings stay SUSPECT, whatever showed them. The flag reaches every stage and worker
through the environment variable `AIRLEAN_APPLE_AIR=1`.

### Stage D (`--diffexec`)

Run Stage D over an existing recording via `airlean analyze rec.jsonl --diffexec [--diffexec-max N]
[--diffexec-time-limit S]`.

### Ordering trace (`<out>.events.jsonl`)

The recorder also writes an ordering trace next to the recording, one JSON object per line
(`check` and `record` always write it; `record(..., events=False)` turns it off).
`airlean analyze` and `airlean check` run the inter-dispatch checker (`airlean-bin hazardcheck` /
`hazardextcmd`) on it automatically when it exists (pass `--no-hazard` to skip).

The event kinds and their fields are listed in [architecture.md](architecture.md).

Metal 4 compute work (`MTL4CommandQueue`, `MTL4ComputeCommandEncoder`, `MTL4ArgumentTable`,
pipelines from an `MTL4Compiler`) is recorded: each dispatch gets the buffers its argument table
binds by GPU address, and Metal 4 command buffers, compute encoders, barriers, queue barriers,
fences, queue events, and blits are written to `.events.jsonl` (`mtl4-order`) and checked by the
inter-dispatch checker (`cross-encoder-mtl4`, `concurrent-encoder`, `cross-command-buffer`,
`cross-queue`). Unmeasured or mixed Metal 3/4 cases (such as `vis = 0` barriers, Metal 4 blits
or ICBs, or mixed Metal 3/4 pairs) stay SUSPECT. A binding at an address no recorded buffer has,
an unresolved argument-table texture or unsupported resource ID, or arguments whose GPU-side copy
is missing/unordered make the launch "not analysed". Metal 4 render and machine-learning encoders
are recorded as opaque passes / detected (exit 3). MLX 0.32.5, PyTorch 2.15 and llama.cpp b13115
do not use the Metal 4 command API (`MTL4CommandQueue`), though PyTorch 2.15+ on M4 uses Metal 4
tensor ops inside shaders.

Textures are described (`textures` in the dispatch line), not copied. The evaluator analyses a
launch that binds them: reads of a texture made from a buffer the launch also binds are exact,
reads of any other texture are unknown, so a launch that binds one never counts as analysed with
exact inputs; `sample()` is approximate, and an access out of range is SUSPECT (MSL defines it).
Stage A replays launches whose texture descriptors and samplers are supported and skips
non-replayable ones. Formats, shader types and texture kinds outside
[apple-gpu.md](apple-gpu.md#8-textures) section 8 stop the launch as "not analysed".

### Tips for good recordings

- Evaluate and synchronise inputs right before the operation (`mx.eval(...); mx.synchronize()`,
  `torch.mps.synchronize()`). Their snapshots are then valid, so findings are not downgraded to
  SUSPECT.
- Snapshots are capped at 64 MiB per buffer by default; lower it for large workloads with
  `MTLREC_SNAPSHOT_MAX`. Over the cap, a binding gets a window `[offset, offset + cap)`. Bytes
  inside the window are exact; bytes after it are generated, so a finding that depends on them
  stays SUSPECT and GPU replays of such a dispatch are not CONFIRMED from it. `MTLREC_SNAPSHOT_WINDOW=0` records nothing over the cap.
- Each recording has a snapshot budget of 1 GiB by default (`record(..., max_bytes=)`, or
  `AIRLEAN_RECORD_MAX_BYTES`; 0 means no limit). It counts what the dispatch file and the blob
  store take on disk: snapshots are stored once per distinct 64 KiB chunk in `.blobs` format 2
  with codecs `0` (raw), `1` (zlib), `2` (`shuffle4+zlib`), `3` (`lz4`), `4` (`shuffle2+zlib`
  for FP16/BF16, default level 6), and `5` (`uniform-fill`, 1-byte constant chunks), configured
  via `MTLREC_BLOB_FILE` and `MTLREC_BLOB_CODEC=auto|zlib|shuffle4-zlib|shuffle2-zlib|lz4`. Once
  the recording reaches the budget, later dispatches are still recorded without buffer data: they
  are analysed without it and never replayed. `MTLREC_DEDUPE_N` keeps test suites small too.
- `check` deletes its recording after the analysis; delete other raw recordings after analysis
  too (`airlean clean --recordings`): findings are written to `out/results/`.

## Troubleshooting

Run `airlean doctor --probes` first: it names most setup problems and their fix.

| Symptom | Cause and fix |
|---|---|
| `fail  Metal toolchain: not found: ...` from `doctor`; "not analysed: no AIR" for every kernel; exit 4 "the Metal toolchain is missing" for runtime-compiled kernels | Install Xcode, then `xcodebuild -downloadComponent MetalToolchain` (Xcode 26 and later ship the Metal compiler separately). AIR is extracted from metallibs with `metal-opt`, so without the toolchain no kernel is evaluated |
| `fail  Lean deciders: ...` from `doctor`; exit 4 naming `airlean setup --lean` | The Lean executables are not built or are stale: run `airlean setup --lean` (needs elan). An installed package has them only from the macOS arm64 wheel |
| `airlean: warning: ... is not a build AIRLean was tested on` | Your GPU family or macOS version is not in [compat.md](compat.md)'s tested list. Run `airlean doctor --probes`; if a probe fails, do not trust the results there |
| "recorded 0 launches" and exit 3 "nothing was recorded" | The program did no GPU work, or the recorder was not injected: the system Python (`/usr/bin/python3`) and binaries with the hardened runtime ignore `DYLD_INSERT_LIBRARIES`. Use a Python from Homebrew, uv or conda. A `WARNING` line names GPU features the recorder does not capture (Metal 4 render and machine-learning encoders, or indirect command buffers encoded outside a recorded session) |
| Exit 3 ("run not trustworthy: ...") | The program failed or was stopped, nothing was recorded or analysed, GPU work is known to be missing, the recording has gaps, or `--require-coverage` was not met. The stderr line says which ([Program status](#program-status), [usage.md#exit-codes](#exit-codes)). Findings still give exit 1 |
| Exit 4 ("tool failure: ...") | AIRLean could not do its job: a missing tool; a Lean executable that is not built, stale, crashed, timed out or gave an answer AIRLean cannot read; Lean refuting a DEFINITE stage B found (an AIRLean bug: report it); the worker pool died twice; a missed per-run canary (do not set `MTL_SHADER_VALIDATION*` or `MTL_DEBUG_LAYER*` yourself); a damaged recording (`airlean rec validate` says where); a metallib changed since recording. A crash of AIRLean itself is exit 4 too: `--debug` prints the traceback |
| "not analysed: Apple code" | The kernel belongs to an Apple framework (MPS, MPSGraph). It was replayed under GPU validation only; `check --live-validation` also checks it in a second run, `--apple-air` also evaluates it; its findings are capped at SUSPECT ([Apple code](#apple-code)) |
| "not analysed: tensor ops (OOB not checked)" | A Metal 4 tensor operation (MPP) outside the evaluator's `matmul2d`, `convolution2d`, slice, and element-pointer models ([apple-gpu.md](apple-gpu.md) section 7): MLX uses tensor ops on M5/M6, PyTorch 2.15 and later on M4 too. GPU validation does not see their out-of-bounds accesses. The API fuzzer still covers these operations |
| "not analysed: unsupported construct" or "interpreter error" | Outside the evaluator's subset (texture formats and kinds outside [apple-gpu.md](apple-gpu.md#8-textures) section 8, unresolved Metal 4 argument-table textures/resources, unlinked or mutated function tables, or indirect/ICB dispatches missing an ordered snapshot), or a bug in AIRLean: the `--json` document's `not_analysed` gives the reason per kernel |
| Many "part of the threadgroups" or "cut by the time or step limit" launches | Stage B samples large grids and stops at a time limit per launch. `--symbolic` checks such launches for all threads ([Coverage block](#coverage-block)) |
| A PyTorch program gives other numbers only under the recorder | The recorder's dispatch mode ([`airlean record`](#airlean-record--airlean-analyze)); try `--no-torch-mode` |

## Walkthrough: finding to bug report

End-to-end flow from initial detection to verified certificate, standalone repro, and fix check:

1. **Check and keep artefacts:**
   ```bash
   airlean check --out out/recordings/tutorial.jsonl --keep \
     --witness out/results/tutorial-certs --json out/results/tutorial.json \
     -- .venv/bin/python docs/examples/demo.py mlx-oob
   ```
   Copy the 16-hex `<FP>` from the `[DEFINITE]` finding (`id <FP>`).
2. **Inspect witness thread & advisory patch:**
   ```bash
   airlean explain out/recordings/tutorial.jsonl --fingerprint <FP> --patch
   ```
3. **Independently verify the Lean certificate (`airlean-check`):**
   ```bash
   airlean verify out/results/tutorial-certs/*.json
   ```
4. **Export a standalone repro bundle (no AIRLean needed) or redacted pack:**
   ```bash
   airlean export out/recordings/tutorial.jsonl --fingerprint <FP> --out out/results/tutorial-bundle
   .venv/bin/python out/results/tutorial-bundle/run.py
   airlean rec pack out/recordings/tutorial.jsonl --out out/results/tutorial.pack.tar.gz --redact-weights
   ```
5. **Render HTML report and diff against the fix:**
   ```bash
   airlean report out/results/tutorial.json --format html:out/results/tutorial.html
   airlean check --json out/results/tutorial-fixed.json -- .venv/bin/python docs/examples/demo.py mlx-oob-fixed
   airlean diff out/results/tutorial.json out/results/tutorial-fixed.json
   ```
6. **Before filing upstream** ([analyses.md](analyses.md#confirming-a-new-finding)): reproduce on latest upstream `main` in a fresh process, include the smallest repro + `environment` block from the JSON, and state the root-cause line concisely.

## FAQ

- **Does exit 0 mean zero bugs?** No — it means no unsuppressed finding matched `--fail-on` (default `confirmed,definite`) in the analysed launches. Always inspect the [Coverage block](#coverage-block) and [usage.md#exit-codes](#exit-codes).
- **CONFIRMED vs DEFINITE vs SUSPECT?** `CONFIRMED` is directly observed on the Apple GPU and accepted by Lean; `DEFINITE` is proved by a Lean decider on exact (or taint-proved input-independent) inputs; `SUSPECT` is a lead whose preconditions for `CONFIRMED` or `DEFINITE` were not met ([analyses.md](analyses.md)).
- **Why does AIRLean refuse `/usr/bin/python3` or `/usr/bin/swift`?** macOS SIP strips `DYLD_INSERT_LIBRARIES` from system binaries. Use uv/Homebrew/conda Python, or build native targets first and record the compiled binary ([usage.md](usage.md#native-project-recipes)).
- **How do I record a signed `.app` bundle or hardened-runtime binary?** Pass `--resign-copy` to `airlean record` or `airlean check`: AIRLean ad-hoc re-signs a temporary copy without touching the original binary.
- **Why did GitHub Actions run with `--no-gpu`?** Free hosted macOS runners expose a paravirtual Metal device, not an Apple GPU, so the in-repo [`action.yml`](../action.yml) (`no-gpu: auto`, [docs/usage.md](usage.md)) and [`qwopqwop200/airlean-action`](https://github.com/qwopqwop200/airlean-action) fall back to stage B (`--no-gpu`). Stage A GPU checks run on bare-metal Apple Silicon.
- **How do I share a recording without leaking paths or weights?** Use `airlean rec pack run.jsonl --out run.pack.tar.gz --redact-weights`, and analyse untrusted packs with `airlean analyze --untrusted`.
- **Telemetry / offline?** Analyses run offline with no telemetry ([compat.md](compat.md#offline-operation-and-telemetry)).
- **False positive at CONFIRMED or DEFINITE?** Treat it as an AIRLean bug and run `airlean report-fp REC.jsonl --fingerprint ID`.

## Exit codes

`airlean check` and `airlean analyze` exit with one of these codes. The first row that applies
wins. `airlean record` exits 3 or 0 by the same rules for the program's status, an empty
recording, or recording gaps (and 2 or 4 on usage/tool errors per the table). `airlean diff A.json B.json` exits 1 when an added finding or upward tier move lands
in `--fail-on` (default `confirmed,definite`), 3 when `--fail-on-coverage-drop` is given and
coverage regressed, 2 on usage or invalid JSON errors, and 0 otherwise.

| Code | Meaning |
|---|---|
| 2 | Usage error: unknown command or flag, unknown name, bad argument, a bad configuration or suppression file or `AIRLEAN_CACHE_MAX_GB`, a recording that does not exist, or a program that cannot run under the recorder (a missing/unreadable `.py` script, a non-`.py` non-executable file named without its interpreter, a command not found, or a SIP-protected or hardened-runtime executable such as `/usr/bin/python3`). Nothing was analysed |
| 1 | At least one finding in the `--fail-on` tiers (comma-separated set; default `confirmed,definite`; `--fail-on confirmed,definite,suspect` adds SUSPECT, `--fail-on confirmed` keeps only CONFIRMED). A finding the suppression file matches does not count ([usage.md](#suppression-file)) |
| 4 | AIRLean could not do its job: a needed tool is missing (the Metal toolchain when a recorded kernel source must be compiled); a Lean executable that decides a verdict is not built or is stale (`airlean setup --lean` builds them in a checkout, `airlean doctor` lists them; an installed package has them only from the macOS arm64 wheel, and only when they match the Lean sources it carries), or it crashed, timed out, answered with an error or gave an answer AIRLean cannot read; a CONFIRMED or DEFINITE finding has no matching Lean seal record (`seal.verify_seals`); Lean refutes a DEFINITE stage B found (an AIRLean bug: the witness replay or the taint monitor disagrees with the evaluator); stage B's worker pool died twice (it is retried once), the symbolic stage or the inter-dispatch checker could not run, a per-run canary was missed (the GPU validation layer or the ordering checker did not report a planted bug; [usage.md](#per-run-canaries)), the recording is damaged or of a newer major format, a metallib changed since it was recorded |
| 3 | The recorded run is not trustworthy as a whole: the program exited nonzero, was killed by a signal, or hit `--timeout`; AIRLean was interrupted (Ctrl-C or SIGTERM; in stage B the findings so far are still reported, [usage.md](#program-status)); nothing was recorded (unless `--allow-empty`); none of the recorded launches was analysed (with `--no-sem`: no GPU replay of stage A completed); GPU work is known to be missing (a process that did GPU work crashed or was killed before the recorder's exit line, a child process ran without the recorder, the recorder was loaded after the program started, or the program used GPU features the recorder sees but does not record: Metal 4 render and machine-learning encoders, indirect commands it did not see encoded); a child left out on purpose by `MTLREC_CHILDREN` is named in the coverage block instead ([usage.md](#program-status)); the recorder could not write some lines, or the recording has gaps (lines lost, [architecture.md](architecture.md#reader-policy)); or fewer launches were fully analysed than `--require-coverage` asks for; or `--budget` was exhausted before analysis finished |
| 0 | None of the above |

Code 1 wins over recorded in-run `tool_failures` (worker pool retries, symbolic stage,
inter-dispatch checker, per-run canary, witness-replay disagreement) and code 3 because a GPU bug
can be what crashed the program. Errors that raise `ToolError` and abort the run directly (a
missing, stale, or crashed Lean decider, a failed seal check, a damaged or changed recording, or
an unexpected AIRLean crash) stop the run at once with exit 4, whatever was found. Ctrl-C or
SIGTERM outside stage B (or a second interrupt while reporting stage B) exits 3 immediately. The
tool-failure and untrustworthy-run notes are still printed on stderr, one line each
(`airlean: tool failure: ...`, `airlean: run not trustworthy: ...`), after every other line. A
run that exits 3 ends with `airlean: exit 3, this result cannot be trusted: ...`.

Every error is one line on stderr (`airlean: error: ...` for code 2, `airlean: tool failure: ...`
for code 4). An unexpected crash of AIRLean itself exits 4, never 1. `--debug`, before or after
the command name, also prints the traceback.

Code 0 does not mean the program is free of bugs, and AIRLean never calls a run "clean". The
summary says "no findings in N of M launches": M launches were recorded, and N counts only the
launches whose every threadgroup stage B ran with exact inputs. With SUSPECT findings
it says "no CONFIRMED/DEFINITE findings in N of M launches". The coverage block printed above it
(and in the report and the `--json` file) says what happened to the other launches; see
[usage.md](#coverage-block).

`--require-coverage FRACTION` turns a run with N/M below FRACTION into code 3, for CI. Without
it a sound partial run exits 0: PyTorch programs almost always have launches the evaluator
does not support, and code 3 on every such run would teach users to ignore it.

The codes and their precedence are frozen: a new code or a new order would need a new major
version ([compat.md](compat.md#stability)). New causes of an existing code may be added. The
code is computed in one place, `airlean/errors.py`.

### Other commands

| Command | Codes | Meaning |
|---|---|---|
| `airlean kernel` | `0`, `1`, `2`, `3`, `4` | Same precedence as `check`/`analyze` for single-kernel, `--watch`, or `--batch` runs; `--list-kernels` exits `0`/`2`/`4`; `--msl-matrix` exits `0` when all cells pass, `1` on compile/verify failure, `2`/`4` on usage/tool error |
| `airlean demo` | `0`, `1`, `2`, `3`, `4` | Same precedence as `check` (`1` on the bundled buggy example) |
| `airlean setup` | `0`, `4` | `0` when all setup steps succeed; `4` if a check or build fails |
| `airlean doctor` | `0`, `4` | `0` when all required checks pass (`warn` stays `0`); `4` when any required check fails |
| `airlean verify` | `0`, `1`, `2`, `3`, `4` | `0` when every certificate replays and passes; `1` if refuted; `3` if unchecked; `2`/`4` on usage/tool error |
| `airlean osv check` | `0`, `1`, `2`, `4` | `1` when `--fail-on-match` is set and an installed library matches a known bug; `0` otherwise; `2`/`4` on usage/tool error |
| `airlean stream` | `0`, `1`, `2`, `3`, `4` | Same precedence as `analyze` across the analysed rotated segments |
| `airlean merge` | `0`, `1`, `2`, `3`, `4` | Same precedence as `analyze` across the merged shard documents (`3` when shards are missing or no launches were analysed) |
| `airlean selftest` | `0`, `1`, `2`, `4` | `0` when all self-test cases match; `1` when a verdict differs; `2`/`4` on usage/tool error |
| `airlean prove` | `0`, `1`, `2`, `3`, `4` | `0` on `PROVED`; `1` on `REFUTED`; `3` on `UNKNOWN` / resource limit; `2`/`4` on usage/tool error |
| `airlean verify-opt` | `0`, `1`, `2`, `3`, `4` | `0` on `accept`; `1` on `reject`; `3` on `unverified` (`--mode fast`); `2`/`4` on usage/tool error |
| `airlean metallib-audit` | `0`, `1`, `2`, `4` | `0` clean; `1` on fail-on findings or integrity issues; `2`/`4` on usage/tool error |
| `airlean hw-litmus` | `0`, `1`, `2`, `4` | `0` consistent with MSL and profile; `1` on `CONFIRMED` MSL violation or `HwProfiles` drift; `2`/`4` on usage/tool error |
| `airlean verify-det` | `0`, `1`, `2`, `3`, `4` | `0` `certified`; `1` `refuted`; `3` unverified/unknown; `2`/`4` on usage/tool error |
| `airlean webgpu-gate` | `0`, `1`, `2`, `4` | `0` `ADMITTED`; `1` `REJECTED`; `2`/`4` on usage/tool error |
| `airlean const-time` | `0`, `1`, `2`, `3`, `4` | `0` clean; `1` on `DEFINITE` two-run secret leak; `3` on `SUSPECT` static taint leads; `2`/`4` on usage/tool error |
| `airlean check-batch-invariant` | `0`, `1`, `2`, `4` | `0` batch-invariant; `1` dispatch/PSO/TG/grid switch detected; `2`/`4` on usage/tool error |
| `airlean rec validate` | `0`, `2`, `3`, `4` | `0` valid; `3` incomplete (gaps/missing exit lines); `4` corrupt; `2` usage error |
| `airlean nan-origin` | `0`, `2`, `3`, `4` | `0` whatever was found (a lead, not a finding); `3` if the recorded program failed; `2`/`4` on usage/tool error |
| `airlean init`, `air-reduce`, `lint-report`, `verify-receipt`, `metal-info`, `wavecheck`, `env`, `osv export`, `rec info\|rotate\|pack\|unpack`, `report`, `explain`, `export`, `report-fp`, `perf`, `diagnose`, `clean`, `completion` | `0`, `2`, `4` | `0` on success (`perf`/`diagnose` are non-tiered and never exit 1); `2` usage error; `4` tool error |

Note on code `3` for coverage and Action GPU gates: `airlean diff --fail-on-coverage-drop` exits `3`
(mirroring `--require-coverage`) because dropped exact coverage means the new run cannot be trusted
at the baseline's level; the separate [`qwopqwop200/airlean-action`](https://github.com/qwopqwop200/airlean-action) with `require-gpu: "true"` outputs `exit-code=3` when only
the GPU check fails (a runner without an Apple GPU cannot provide Stage A GPU coverage), while any
non-GPU `airlean doctor` failure exits with `doctor`'s own code `4` (the in-repo [`action.yml`](../action.yml) uses `no-gpu: auto|true|false` instead of `require-gpu`).

## Environment variables

Environment variables read by the `airlean` runtime (`airlean-bin` and the `airlean/` Python
SDK/recorder boundary). The `MTLREC_*` variables are read inside the recorded program, by the
recorder (`airlean/interpose.m`) and its Python hook (`airlean/pyhook/`). The last
column says what `check` and `record` do with a value you set: *used* (AIRLean reads it), *yours*
(passed on to the recorder as it is), *overwritten* (yours has no effect there), *not used* (other
commands only).

| Variable | Meaning | Under `check` / `record` |
|---|---|---|
| `AIRLEAN_OUT` | Root of everything AIRLean writes ([Output directory](#output-directory)) | used |
| `AIRLEAN_CACHE_MAX_GB` | Size cap of the rebuildable caches under `out/cache/` in GiB (default 5, 0 = no cap) | used |
| `AIRLEAN_CACHE_MODE` | Result cache lifecycle mode: `none`, `update` (default), `replay` (read-only), `rebuild` (ignore reads, overwrite), `offline` (read-only, fail on miss), or `cleanup` (track accessed keys for mark-and-sweep GC) | used |
| `MTLREC_GUARD` | Opt-in live host-GPU race guard mode (`1` enables `mprotect`/signal tracking on recorded shared buffers) | yours |
| `AIRLEAN_PRIVATE_BUGS` | A folder of per-bug folders loaded after optional `bugdb/` (defaults to an untracked local private bug root if present; empty for none) | used |
| `AIRLEAN_PYTEST_REEXEC` | Set by the pytest plugin in the pytest it starts again under the recorder (the session folder); not for users ([usage.md](usage.md)) | not used |
| `AIRLEAN_PYTEST_XDIST_DIR` | Shared per-run session directory used by the pytest plugin to coordinate xdist workers (`PYTEST_XDIST_WORKER`); not for users | not used |
| `PYTEST_XDIST_WORKER` | Set by `pytest-xdist` (`gw0`, `gw1`, ...); when set, the AIRLean pytest plugin records per worker and merges summaries at session end | not used |
| `AIRLEAN_REPLAY_MAX_BYTES`, `AIRLEAN_REPLAY_MAX_MOVES`, `AIRLEAN_REPLAY_MAX_RELEASES`, `AIRLEAN_REPLAY_MAX_STEPS`, `AIRLEAN_REPLAY_MAX_TRACE` | Optional safety caps for `airlean-check` witness replay (bytes, phi moves, spin releases, steps, trace events) | used |
| `AIRLEAN_NO_GPU` | Any non-empty value turns stage A off, as `--no-gpu` does; the coverage block says why | used |
| `AIRLEAN_NO_HOST_TABLES` | Any non-empty value disables this host GPU's measured math and fast-division reciprocal tables (`mathtab`/`rcp`); set automatically when analysing a recording captured on a different chip or OS build | used |
| `AIRLEAN_CADICAL` | Optional path to the `cadical` SAT solver executable used by Stage C (`--symbolic`) and `airlean prove` (overrides bundled/toolchain lookup) | used |
| `AIRLEAN_PROVE_NO_CACHE` | When set to any non-empty value, disables the local untrusted LRAT proof cache (`out/cache/prove_lrat/`) for `airlean prove` (equivalent to `--no-cache`) | used |
| `AIRLEAN_OPT_SPEC_SHA256` | Optional SHA-256 hex digest pinning the effective specification of `airlean verify-opt` (overridden by `--spec-sha256`; fails closed with `spec_digest_mismatch` before Tiers 1–3 on mismatch) | not used |
| `ELAN_HOME` | Standard `elan` root directory (default `~/.elan`), consulted by `airlean/lean.py` when locating `cadical` in the pinned Lean toolchain | used |
| `AIRLEAN_MEM_BUDGET_MB` | Memory budget in MiB for concurrent stage B workers (default: dynamic up to 50% of physical RAM, bounded by 75% of live available RAM, floor `min(25% physical, 2 GiB)`, fallback 8 GiB); caps worker concurrency on large-buffer launches | used |
| `NO_COLOR` | Any non-empty value disables terminal ANSI escape sequences (e.g. progress line erasure on stderr) | used |
| `GITHUB_STEP_SUMMARY` | Set by GitHub Actions: `--format github` appends a Markdown summary to this file ([Output formats](#output-formats)) | used |
| `AIRLEAN_RECORD_MAX_BYTES` | Snapshot budget of a recording in bytes (default 1 GiB, 0 = no limit), read when AIRLean starts; passed on as `MTLREC_MAX_BYTES` | used |
| `AIRLEAN_UNTRUSTED`, `AIRLEAN_UNTRUSTED_TMP` | Set by `analyze --untrusted` for Lean's sandboxed recording reader (`lean/AIRLean/Rec/`) and toolchain calls: the recording's `libs/` folder and the run's scratch folder. Do not set them yourself | not used |
| `AIRLEAN_APPLE_AIR` | `1`: analyse Apple code as `--apple-air` does; the command line sets it so that every stage sees it | used |
| `AIRLEAN_CORPUS` | Where `setup --mlx-air` keeps MLX kernel sources (default `corpus/` of the checkout, `<out>/corpus` for an installed package) | not used |
| `AIRLEAN_CANARY_BREAK` | `validation`: start the GPU validation canary without the validation layer; `stageb`: force the Stage B evaluator canary (`airlean doctor --probes`) to fail, to test that a missed canary exits 4 | used |
| `AIRLEAN_SYMB_DUMP` | A folder: the symbolic engine writes every solver query there as a `symbcheck` input file (`.q`) with the search's answer and time in its first line ([analyses.md#symbolic-mode](analyses.md#queries-for-lean)). For AIRLean's own testing | used |
| `AIRLEAN_VERDICT_DUMP` | A file to which every verdict-rule request is appended as one JSON line ([lean.md](lean.md)). For AIRLean's own testing | used |
| `AIRLEAN_SEAL_LOG` | Set internally to a per-run temporary JSONL file where Lean deciders append verdict seal records verified by `verdictcheck` (`verify_seals`) before the report is returned. Do not set it yourself | overwritten |
| `AIRLEAN_SEAL_NONCE` | Optional per-session nonce bound into verdict seal records (`Verdict/Seal.lean`) and checked by `verdictcheck` to prevent stale seal-log replay across runs | used |
| `AIRLEAN_SEAL_REQUIRE_NONCE` | When set to `1`/`true`, requires a non-empty `AIRLEAN_SEAL_NONCE` on every verdict seal session and verification (raises `ToolError` if missing) | used |
| `MTLREC_OUT` | Path of the recording; without it the recorder does nothing | overwritten |
| `MTLREC_SNAPSHOT` | `1`: snapshot the bound buffers' contents | overwritten (`--no-snapshot` gives `0`) |
| `MTLREC_GPU_SNAPSHOT` | `0`: no GPU-side snapshots; `2`: also copy bindings whose CPU snapshot is valid (a cross-check) | yours |
| `MTLREC_GPU_INFLIGHT` | Bytes of GPU-side snapshot staging in flight at once (default an eighth of the GPU's recommended working set, 1 to 4 GiB) | yours |
| `MTLREC_SNAPSHOT_PRIVATE` | `0`: do not snapshot private-storage buffers (copied out through a blit by default) | yours |
| `MTLREC_SNAPSHOT_MAX` | Snapshot cap per buffer in bytes (default 64 MiB; [Tips for good recordings](#tips-for-good-recordings)) | yours |
| `MTLREC_SNAPSHOT_WINDOW` | `0`: record nothing of a buffer over the cap instead of a window | yours |
| `MTLREC_MAX_BYTES` | Snapshot budget of the recording in bytes (0 = none) | overwritten by `AIRLEAN_RECORD_MAX_BYTES` (default 1 GiB); yours only when that is `0` |
| `MTLREC_DEDUPE_N` | Snapshot each launch signature at most N times (0: every launch) | yours; default 2 in `check` |
| `MTLREC_KEEP_KERNELS` | Comma-separated kernel names or globs (`*`, `?`, `[`) whose snapshots are kept past `MTLREC_DEDUPE_N` (under `check` with dedupe active, defaults to `*gather*, *scatter*, *index*, *embed*, *topk*, *sort*, *nonzero*, *sparse*, *take*, *put*`) | yours |
| `MTLREC_BLOB_FILE` | Shared content-addressed blob store path used across processes (`record(..., shared_blobs=PATH)`; the pytest plugin sets it under `pytest-xdist`) | yours |
| `MTLREC_BLOB_CODEC` | Compression codec for `.blobs` format 2 chunks (`0` raw, `1` zlib, `2` `shuffle4+zlib`, `3` `lz4`, `4` `shuffle2+zlib` for FP16/BF16, `5` `uniform-fill` 1-byte constant chunks): `auto` (default), `zlib`, `shuffle-zlib` / `shuffle4-zlib`, `shuffle2-zlib`, or `lz4` | yours |
| `MTLREC_BLOB_LEVEL` | zlib compression level `1..9` for recorder blobs (default `1`, or `6` for `shuffle-zlib` / `shuffle4-zlib` / `shuffle2-zlib`) | yours |
| `MTLREC_ROTATE_SIGNAL` | `0`: disable the default `SIGUSR1` segment-rotation handler (used by `airlean rec rotate` / `airlean stream`) | yours |
| `MTLREC_CHILDREN` | Which child processes get the recorder: `all` (default), `python`, `none`; a child left out is noted (`excluded`) | yours |
| `MTLREC_AFTER` | `1`: also write the bound buffers when each command buffer completes (`<out>.after.jsonl`) | overwritten (`0`) |
| `MTLREC_EVENTS` | `0`: write no ordering trace | overwritten (`1`; only `record(..., events=False)` gives `0`) |
| `MTLREC_TRACE` | `1`: print each hooked Metal call on stderr | yours |
| `MTLREC_GPU_ERROR_STATUS` | `1`: opt-in `MTLCommandBufferErrorOptionEncoderExecutionStatus` and per-dispatch signposts so failed command buffers carry `encoder_info` attributing `gpu-error` findings to their dispatch(es) (evidence only) | yours |
| `MTLREC_CENSUS` | `1`: count the program's calls of Metal methods the recorder does not hook (exit meta line `census`; [architecture.md](architecture.md)) | yours |
| `MTLREC_LIBDIR` | Folder for the metallibs the program loads from memory (default `libs/` next to the recording) | yours |
| `MTLREC_TORCH_EXTENTS` | `1`: the Python hook reports PyTorch's tensor extents and custom kernels' array sizes (`oob-tensor`) | overwritten (`1`) |
| `MTLREC_TORCH_MODE` | `0`: the Python hook does not run PyTorch ops under its dispatch mode ([`airlean record`](#airlean-record--airlean-analyze)): no extents and no Python lines for aten ops | yours (`--no-torch-mode` gives `0`) |
| `MTLREC_CPU_CHECK` | `0`: disable the bounded op-level CPU cross-check inside PyTorch's dispatch mode (default `1` when the mode is active; promotes to `CONFIRMED` only via Lean's `fuzzcheck` + `verdictcheck` fuzz gate) | yours |
| `DYLD_INSERT_LIBRARIES` | The recorder dylib; the recorder checks that it was loaded at launch through it | overwritten |
| `PATH` | The recorder looks up the program a `posix_spawnp` child runs, to name it in its notes | yours |
| `PYTHONPATH` | `record` puts the Python hook (`airlean/pyhook/`) in front of it | extended |
| `PYTEST_CURRENT_TEST` | Set by pytest: a tier-guard violation then raises instead of becoming SUSPECT `internal-invariant`, and a Lean refutation of a stage B finding raises `airlean.lean.Mismatch` instead of being a tool failure (exit 4) | not used |

## Output directory

Everything goes under one root: `out/` in a source checkout (also when AIRLean runs from
another folder), `~/.cache/airlean` for a regular install, or `$AIRLEAN_OUT`.

| Folder | Contents | Size / lifetime |
|---|---|---|
| `out/recordings/` | raw recordings (`check/` kept when there are findings, `--keep`, an interrupt, or an analysis error; `env/`, `api/` and `pytest/` while a piece or a test is analysed) | large (GBs), disposable: re-record at will |
| `out/cache/` | `air/mlx-<version>/ll` (compiled MLX AIR), `record/` (recorder dylib), `gpu/` (assembled metallibs), `compile/`, `jit/`, `metallib_ll/`, `air_index/`, `linked/`, `dylib/`, `kernel_metallib/`, `results/` (result cache), `prove_lrat/` (untrusted LRAT proof cache), `coverage/`, `journals/` (`analyze --resume` journals), `rcp/` and `mathtab/` (the GPU's fast-division and math tables) | rebuildable; capped (below) |
| `out/results/` | findings JSONL, reports, `check/` auto-saved JSONs, `fp-reports/`, `gputrace/`, and repro bundles (`bundles/`) | small; keep |
| `out/venvs/` | extra local interpreters with other library versions (e.g. `out/preflight/` venvs created by `scripts/preflight.sh`) | never touched by `clean` |
| `out/build/` | optional local library builds (e.g. `mlx-main`, `llama.cpp-b13115`) | a few hundred MB each; never touched by `clean` |

```bash
.venv/bin/airlean clean                      # dry run: recordings + cache
.venv/bin/airlean clean --recordings --older-than 7 --yes
.venv/bin/airlean clean --results --yes      # results only when asked for
```

The caches that every run fills (`gpu/`, `compile/`, `jit/`, `metallib_ll/`, `air_index/`,
`linked/`, `dylib/`, `kernel_metallib/`, `results/`, `prove_lrat/`) are kept under 5 GiB (`AIRLEAN_CACHE_MAX_GB`; 0 turns the cap off). At most once a
day an `airlean` command deletes their least recently used files until they fit, and says so on
stderr. A file used within the last hour stays, since another run may be using it. `air/`,
`record/`, `coverage/`, `journals/`, `rcp/` and `mathtab/` are never trimmed; `airlean clean --cache`
empties everything.

`clean` is a dry run unless `--yes` is given, and never deletes `out/results` without
`--results`. Each entry under a folder of `out/recordings/` and `out/results/` (one `check`
run, one suite library) is deleted as a unit, and `--older-than` keeps the entries that have a
file modified more recently. It also covers the folders of the older layout (`out/suite`,
`out/regress`, `out/air`, ...).

The benchmark keeps per-case working files in `$AIRLEAN_BENCH_DIR` (default: a folder in the
system temporary directory), outside the repository.

## Developer commands

Commands for AIRLean's own testing, regression checking and bug hunting (library test suites,
known-bug regression, release hunting, the API fuzzer, `fuzzsan` and the test suite) are
documented in [docs/developer.md](developer.md).

---

## Python API and pytest plugin

AIRLean can check one piece of a running Python program, a function call or a block, instead of
a whole program (`airlean check`), and a pytest plugin checks the GPU work of tests. Both record
the piece's GPU work into a recording of its own and analyse it with the same pipeline as the
command line (`airlean.run_pipeline`), so the tiers, the coverage block and the exit-status
rules of [analyses.md](analyses.md) and [usage.md#exit-codes](usage.md#exit-codes) hold unchanged.

### The public API

The names in this table are the public API; everything else is internal and may change in any
release. The API is frozen: it changes only compatibly within a major version, and a name that
is to go is deprecated first ([compat.md](compat.md#stability)). Pass arguments that have a
default, and dataclass fields that have a default, by keyword. `tests/api-v1.json`
holds the frozen signatures, which `tests/test_lean.py` checks.

| Name | What |
|---|---|
| `check(fn, *args, options=None, keep=False, **kwargs)` | Call `fn(*args, **kwargs)` with its GPU work recorded; return the `Analysis` of that work |
| `capture(options=None, keep=False)` | Context manager: record the block's GPU work; `cap.analysis`, `cap.findings`, and `cap.recording` after it |
| `Capture`, `NotRecordedError` | What `capture` yields; what both raise in a process that is not recorded |
| `run_pipeline(ds, rec=None, opts=None)`, `Options`, `Analysis` | The analysis of recorded dispatches, its options and result (`airlean/analyze.py`) |
| `load_jsonl(path, notes=None)`, `Dispatch`, `BufferBinding`, `Finding` | A recording's dispatches, and the finding type ([architecture.md](architecture.md)) |
| `KINDS`, `CONFIRMED`, `DEFINITE`, `SUSPECT` | Finding kinds and tiers ([analyses.md](analyses.md)) |
| `airlean.analyze.Coverage`, `airlean.errors.RunStatus` | `Analysis.coverage` and `Analysis.status` |
| `airlean.errors.exit_code(findings, status=None, fail_on=FAIL_ON, *, checks=None, strict_complete=False)`, `incomplete_stages`, `FAIL_ON`, `OK`, `FINDINGS`, `USAGE`, `UNTRUSTED`, `TOOL`, `ToolError` | The command line's exit status of a result (`strict_complete=True` with `checks` returns `UNTRUSTED` (3) whenever any active stage is `"incomplete"` or `"not_run"`) and tool-failure exception ([usage.md#exit-codes](usage.md#exit-codes)) |
| `airlean.client`: `running`, `seq`, `mark`, `region`, `paused`, `extent`, `rotate`, `END` | Marks, regions, pauses, range extents, and the `END` (`":end"`) region-suffix constant from inside a recorded program |
| `airlean.recorder.record(cmd, out_path, ...)` | Run a command under the recorder (with keyword-only options) |

`Analysis.findings` is sorted most severe first; `Analysis.bugs()` are the CONFIRMED and DEFINITE
ones; `Analysis.coverage` is the coverage block; `Analysis.status.untrusted` lists why the result
is incomplete (the reasons for exit 3). `airlean.errors.exit_code(a.findings, a.status)` gives
the command line's exit status for it. Lean decides every verdict: `check`, `capture` and
`run_pipeline` raise `airlean.errors.ToolError` (exit 4 on the command line) when `airlean-bin`
(or a required Lean tool) is not built or is stale (`airlean setup --lean`, or the macOS arm64
wheel, which carries it; [usage.md](usage.md#install)).

### The process must be recorded from its start

The recorder is a dylib that hooks Metal. It must be loaded when the process starts: a recorder
loaded later has not seen the Metal objects made before it, so its recording would be wrong in
ways it cannot detect, and Python cannot load it into itself anyway. In a process without it,
`check` and `capture` raise `NotRecordedError`; they do not re-run the piece in a child process,
because a function, its arguments and the program's state do not in general cross a process
boundary. Start the program under the recorder in one of these ways:

* `eval "$(airlean env)"` prints and sets the variables that make the programs this shell
  starts next record into one recording (`--out REC.jsonl` names it); then run the program from
  that shell. Every program the shell starts loads the recorder, so use a subshell:
  `( eval "$(airlean env)"; python my_script.py )`. `airlean analyze REC.jsonl` analyses
  whatever is left in that recording. Programs started through a SIP-protected shell such as
  `/bin/sh` lose the variables (macOS removes `DYLD_*` there).
* `pytest --airlean` starts pytest again under the recorder (below).
* `airlean check -- python my_script.py` records the whole program; `check` and `capture`
  inside it work too.

Linking the recorder into a C, C++ or Swift test binary (`-lmtlrec` with an `@rpath`) is not
available yet: the recorder's late-load check would read a linked recorder as
loaded late. Use `airlean env` for programs started from a shell you control.

### `airlean.check` and `airlean.capture`

```python
import mlx.core as mx
import airlean

kernel = mx.fast.metal_kernel(name="diff", input_names=["inp"], output_names=["out"],
                              source="uint i = thread_position_in_grid.x; out[i] = inp[i + 1] - inp[i];")

def diff(x):
    return kernel(inputs=[x], grid=(4096, 1, 1), threadgroup=(256, 1, 1),
                  output_shapes=[(4096,)], output_dtypes=[mx.float32])

a = airlean.check(diff, mx.arange(4096, dtype=mx.float32))
for f in a.bugs():
    print(f.tier, f.kind, f.kernel, f.message)     # CONFIRMED and DEFINITE oob-read

with airlean.capture() as cap:
    mx.eval(mx.softmax(mx.ones((8, 8)), axis=-1))
assert not cap.findings and cap.analysis.coverage.launches
```

What `check` does, in order:

1. It evaluates the MLX arrays among the arguments and synchronizes MLX and PyTorch (MPS), when
   they are imported, so no GPU work is in flight and the inputs are exact.
2. It moves the recorder to a recording of its own as a new process image (`mtlrec_rotate`,
   below), which writes a `rotated` note and `exit` line in the main recording's meta file.
3. It calls `fn`, evaluates the MLX arrays in its result, and synchronizes again.
4. It moves the recorder to a scratch recording and analyses the piece's recording in this
   process, with this thread's GPU work paused and AIRLean's own child processes started
   without the recorder, so AIRLean does not record its own replays.
5. It moves the recorder back to the main recording, as a new process image, and deletes the
   piece's folder (under [`<out>`](usage.md#output-directory)`/recordings/api/`) unless `keep=True`.

`capture` does the same for a block: evaluate the results you care about inside it, because GPU
work that MLX has not run when the block ends is not part of it. An exception from `fn` or the
block propagates unanalysed. The main recording stays whole: `airlean analyze` on it reports no
gap, and its coverage block names the parts that went to recordings of their own.

`options` is an `airlean.Options`. The default runs stage B in this process
(`Options(workers=1)`): a worker pool starts its processes with `spawn`, which imports the
program's main module again, so a script without an `if __name__ == "__main__":` guard would
run again in every worker. Scripts with the guard, and pytest, can pass `Options(workers=8)`.

Limits: call them from one thread, while no other thread encodes GPU work. The program's other
threads go on being recorded into whichever recording is current. A command buffer the program
keeps open across the start or the end of a piece (other than MLX's and PyTorch's, which the
synchronization commits) would leave its first events in the other file, and the ordering
checker would not know its queue.

### `airlean.client`

`airlean.client` talks to the recorder from inside a recorded program. Every function except
`rotate` does nothing (or returns `False` / `None`) when the process is not recorded, so a
program can call them unconditionally.

| Function | What |
|---|---|
| `running()` | Whether this process is recorded |
| `seq()` | Sequence number of the next dispatch of this process image |
| `mark(label)` | A mark at the current dispatch position; `airlean analyze REC --after-mark LABEL` / `--before-mark LABEL` select launches by marks |
| `region(label)` | Context manager: marks `LABEL` and `LABEL:end` around the block |
| `END` | Exported helper constant (`":end"`) appended to `label` by `region(label)` |
| `paused()` | Context manager: this thread's Metal calls in the block are not recorded, and the recording has no note of them. Use it only around work that is not to be checked |
| `extent(buffer, offset, nbytes)` | Context manager: for launches encoded in the block, a binding of MTLBuffer `buffer` whose offset lies in `[offset, offset + nbytes)` (range validation runs only while recorded: `addr`, `offset`, `nbytes`, and `offset + nbytes` must be in `[0, 2^64)`, else `ValueError`; `buffer` address `0` and ranges where `offset + nbytes` exceeds the buffer's allocation length are silently ignored by the recorder) may address only those bytes (below) |
| `rotate(path)` | Move the recorder to another recording, as `check` does; raises `RuntimeError` when not recorded or when rotation fails |

`buffer` is the MTLBuffer's address as an `int` (PyTorch MPS: `t.untyped_storage().data_ptr()`)
or a PyObjC `MTLBuffer`. Range extents are for programs whose tensors share one MTLBuffer, such
as ggml, where reading past one tensor stays inside the buffer and so is invisible to shader
validation and to the whole-buffer bound. A value read outside the range that reaches an
address, a branch, a divisor or a store into a tensor is reported as `oob-annotated`. The range
is the program's word: a wrong range gives a wrong finding. So the kind is separate, its message
says "per the program's annotation", no rule makes it CONFIRMED, and it is in the preview gate:
SUSPECT unless the analysis runs with `--preview` (`Options(preview=True)`). A tensor extent the
recorder knows (PyTorch) wins over an annotation on the same binding.

### The recorder's exported functions

`airlean.client` calls these C functions of the recorder dylib (`airlean/interpose.m`).
A C or C++ program can call them through `dlsym(RTLD_DEFAULT, "mtlrec_mark")`, which needs no
link dependency and finds nothing when the program is not recorded. There is no header: the signatures below are the C interface, frozen like the Python API.
The recorder's other exported functions (`mtlrec_extent_push`, `mtlrec_extent_pop`, and
`mtlrec_extent_out`, used by `airlean/pyhook/_airlean_torch_extents.py`) are internal and
not part of the frozen C API.

| Function | What |
|---|---|
| `void mtlrec_mark(const char *label)` | A meta `mark` line with the next dispatch's `seq` |
| `long mtlrec_seq(void)` | The next dispatch's `seq`; -1 when not recording |
| `void mtlrec_pause(void)`, `void mtlrec_resume(void)` | Pause and resume recording on the calling thread (they nest) |
| `void mtlrec_extent_range(unsigned long long buf, unsigned long long offset, unsigned long long nbytes)` | Declare a range extent of MTLBuffer `buf` |
| `void mtlrec_extent_range_end(unsigned long long buf, unsigned long long offset)` | End the newest range of `buf` that starts at `offset` |
| `int mtlrec_rotate(const char *path)` | Go on recording into `path` as a new process image; 0, or -1 not recording (not started, ended, or fork child) or `path` is `NULL`/empty, -2 GPU work recorded earlier still running after 5 s (or opaque encoder active / pending-table OOM), -3 cannot open `path` or an active side file (or allocate its path) |

`mtlrec_rotate` ends the current files with a `rotated` note and the image's `exit` line and starts `path` with a
start line (a new epoch, counters from 0, a fresh snapshot budget), the library manifest lines
and, if there was one, the late-load note (when a shared blob store is active, `.blobs` is kept
rather than rotated). Buffers, used again in the new file, write their
`buffer` event again. It waits for every command buffer with recorded work to complete, because
the lines written at completion (GPU snapshots, after snapshots, invalid lines) carry the
dispatch's `seq`, which in the new image would name another dispatch.

### pytest plugin

The package registers a pytest plugin (`pytest11` entry point `airlean`; `-p no:airlean` turns
it off). It does nothing unless asked:

* `pytest --airlean` checks every test;
* without the option, tests marked `@pytest.mark.airlean` are checked.

```python
import pytest

@pytest.mark.airlean
def test_layer_norm():
    ...
```

When pytest was not started under the recorder, the plugin starts it again in the same process
under the recorder, with the same arguments: with `--airlean` before collecting the tests, for
marked tests after collecting them (they are then collected twice). A pytest started under
`airlean env` is used as it is. With pytest-xdist (`-n`), passing `--airlean` restarts the
controller once under the recorder with a shared blob store so every worker inherits
`DYLD_INSERT_LIBRARIES`, whereas under `airlean env` the existing recorder session is reused
without restarting; in both cases each worker records in its own isolated subfolder and the
controller aggregates worker summaries and wall-clock overhead in the terminal report.

For each checked test, the GPU work of its call phase (not its fixtures' setup and teardown) is
recorded into a recording of its own, analysed when the test ends, and the recording is deleted
(`--airlean-keep` keeps them). Available plugin options:

| Option | What |
|---|---|
| `--airlean` | Check every test (otherwise only tests marked `@pytest.mark.airlean` are checked) |
| `--airlean-keep` | Keep per-test recordings after analysis |
| `--airlean-fail-on TIERS` | Comma-separated tiers that fail a test (default `confirmed,definite`) |
| `--airlean-json FILE` | Write aggregated schema-v1 findings JSON with per-test `nodeid` attribution |
| `--airlean-sarif FILE` | Write aggregated SARIF 2.1.0 report across checked tests |
| `--airlean-html FILE` | Write aggregated standalone offline HTML report across checked tests |
| `--airlean-no-gpu` | Disable stage A GPU replay during per-test analysis |
| `--airlean-no-hazard` | Disable inter-dispatch hazard analysis during per-test analysis |
| `--airlean-quick` | Use quick mode (`threadgroups="auto"`, `sem_time_limit=10`, `max_per_kernel=2`, `diffexec_sample=0`) for per-test analysis |
| `--airlean-suppress FILE` | Apply a suppression TOML file (suppressed findings do not fail tests) |

Then:

* a finding at one of the `--airlean-fail-on` tiers (default `confirmed,definite`) fails the
  test (unless suppressed by `--airlean-suppress`), with the findings as the failure message; a test that failed by itself keeps its own
  failure, and the findings are added to its report;
* an analysis AIRLean could not finish (a tool failure, exit 4 on the command line, such as a
  missing or stale Lean binary, a Lean witness-replay refutation, or an internal analysis exception) fails
  the test the same way: its lack of findings says nothing
  ([usage.md#exit-codes](usage.md#exit-codes));
* the "AIRLean" section of the summary lists each checked test with findings or with launches
  not fully analysed, and says why a test's check is incomplete (for example "nothing was
  recorded" for a test without GPU work). These do not fail the test.

When the plugin restarted pytest itself under the recorder, GPU work outside checked tests goes to
an idle recording that is deleted and replaced after each checked test, so it does not grow; the session folder
(under `<out>/recordings/pytest/`) is deleted at the end unless `--airlean-keep` is passed.

#### Overhead

| Run | Wall time (median of 3) | pytest's own time |
|---|---|---|
| `pytest test_small_mlx.py` (10 tests) | 1.25 s | 0.59 s |
| `pytest --airlean test_small_mlx.py` | 16.4 s | 15.0 s, about 1.4 s per test |

Ten small MLX 0.32.4 tests, each evaluating its result: five unary ops, a 64x64 matmul, softmax,
a sum, `mx.fast.layer_norm` and an `mx.fast.metal_kernel` kernel on 64x64 floats; Apple M4 Pro,
macOS 27.2, the machine shared with other work (1-minute load about 6). The wall time includes
starting pytest again under the recorder; the first run, with an empty kernel cache, took 17.9
s. Almost all of the time is the analysis of each test's launches (stages A and B),
so it grows with the number of distinct launches a test makes, not with its data size. In this
file `test_layer_norm` fails under the plugin: its 64-float rows hit a real MLX 0.32.4 bug
(ml-explore/mlx#4772, a DEFINITE oob-write), which `airlean check` reports too.

---

## Running AIRLean in GitHub Actions

This page covers AIRLean's reusable composite GitHub Action for downstream repositories. For
AIRLean's own repository CI workflows (`.github/workflows/ci.yml` routing non-Metal PRs to
`ubuntu-latest` and code PRs to a single `macos-26` VM with a lightweight `Tests (py3.13)` status
gate, plus `.github/workflows/lean.yml` running `Lean proofs` on `ubuntu-latest` with
`lake build --quiet`, `::group::`, `$GITHUB_STEP_SUMMARY`, and in-runner parallelism), see
[developer.md](developer.md#pre-flight-and-ci).

AIRLean ships a composite GitHub Action in the repository root ([`action.yml`](../action.yml)) that
records any Apple Metal workload with `airlean record`, runs `airlean analyze` with SARIF 2.1.0 and
GitHub workflow annotations (`--format github`, plus `$GITHUB_STEP_SUMMARY`), uploads the SARIF
report to GitHub Code Scanning, and enforces your chosen `--fail-on` tier threshold.

### Minimal drop-in workflow

Run `airlean init --ci` to scaffold `.github/workflows/airlean.yml`, or add a step to any macOS job in `.github/workflows/metal-ci.yml`:

```yaml
- uses: qwopqwop200/AIRLean@v1
  with:
    command: pytest tests/metal
    fail-on: definite
    upload-sarif: "true"
```

#### Complete workflow with Code Scanning permissions

When `upload-sarif` is `"true"` (the default), the job needs `security-events: write` so
`github/codeql-action/upload-sarif` can publish SARIF 2.1.0 alerts to the repository's **Security ->
Code scanning** tab (available on public repositories and private repositories with GitHub Advanced
Security):

```yaml
name: Metal GPU Checks

on:
  push:
    branches: [main]
  pull_request:

permissions:
  contents: read
  security-events: write

jobs:
  airlean:
    runs-on: macos-26
    steps:
      - uses: actions/checkout@v7
      - uses: actions/setup-python@v5
        with:
          python-version: "3.12"
      - run: pip install -e ".[test]" mlx
      - id: airlean
        uses: qwopqwop200/AIRLean@v1
        with:
          command: pytest tests/metal
          fail-on: definite
          upload-sarif: "true"
```

#### Examples for MLX, llama.cpp, and Swift/ObjC Metal projects

- **MLX / PyTorch MPS tests**:
  ```yaml
  - uses: qwopqwop200/AIRLean@v1
    with:
      command: .venv/bin/pytest tests/metal
      fail-on: confirmed,definite
      extra-args: --quick
  ```
- **llama.cpp / C++ Metal binaries**:
  ```yaml
  - uses: qwopqwop200/AIRLean@v1
    with:
      command: ./build/bin/test-backend-ops test -b MTL0
      fail-on: definite
      extra-args: --sem-time-limit 30
  ```
- **Swift / Objective-C Metal apps or test binaries** (build first and pass the compiled binary, not
  SIP-protected `/usr/bin/swift`; see [usage.md](usage.md#native-project-recipes)):
  ```yaml
  - run: swift build -c release
  - uses: qwopqwop200/AIRLean@v1
    with:
      command: .build/release/my-metal-tests
      fail-on: definite
  ```

### Inputs

| Input | Default | Description |
|---|---|---|
| `command` | *(required)* | Command to record under `airlean record` (parsed with Python `shlex.split`, never shell `eval`). Must use a non-system Python or compiled binary — macOS SIP strips `DYLD_INSERT_LIBRARIES` from `/usr/bin/python3`. |
| `fail-on` | `definite` | Comma-separated finding tiers passed to `airlean analyze --fail-on` (`confirmed`, `definite`, `suspect`, e.g. `confirmed,definite`), or `none` to upload SARIF and annotations without failing the workflow on findings. |
| `upload-sarif` | `"true"` | Upload the generated SARIF 2.1.0 file via `github/codeql-action/upload-sarif`. Set `"false"` if the repository does not use Code Scanning or lacks `security-events: write`. |
| `python-version` | `"3.12"` | Non-system Python version provisioned via `uv` for AIRLean's isolated virtual environment. |
| `extra-args` | `""` | Extra flags forwarded to `airlean analyze` (parsed with `shlex.split`, e.g. `--quick --symbolic --allow-empty --suppress .airlean-suppress.toml`). If `--allow-empty` is present, it is also forwarded to `airlean record`. |
| `airlean-version` | `""` | Package specifier to install (`""` installs `airlean`; pass a PyPI version such as `1.1.0`, a requirement such as `airlean==1.1.0`, or a local path such as `.`; for a local source checkout you must also provide prebuilt Lean binaries or run `airlean setup --lean`). |
| `sarif-category` | `airlean` | Category passed to `github/codeql-action/upload-sarif` (set distinct categories when running multiple AIRLean jobs in a matrix). |
| `working-directory` | `"."` | Directory in which `airlean record` and `airlean analyze` execute. |
| `no-gpu` | `auto` | Controls Stage A GPU validation replay: `auto` probes `airlean doctor --json` and disables Stage A (`AIRLEAN_NO_GPU=1 --no-gpu`) when no Apple GPU is present; `true` always disables Stage A; `false` keeps Stage A enabled. |

### Outputs

| Output | Description |
|---|---|
| `sarif-file` | Path to the generated SARIF 2.1.0 report (empty if analysis did not produce one). |
| `findings-file` | Path to the generated schema-v1 JSON findings document ([usage.md#output-formats](usage.md#output-formats)). |
| `exit-code` | Effective exit code (`0` clean or `fail-on: none` on findings, `1` findings at `fail-on` tiers, `2` usage error, `3` untrustworthy run, `4` tool error; see [usage.md#exit-codes](usage.md#exit-codes)). |
| `definite-count` | Number of unsuppressed `DEFINITE` findings. |
| `confirmed-count` | Number of unsuppressed `CONFIRMED` findings. |
| `suspect-count` | Number of unsuppressed `SUSPECT` findings. |

### `fail-on` tiers and exit codes

AIRLean separates findings into three tiers ([findings.md#tiers](analyses.md#tiers)):

- **`confirmed`**: directly observed on an Apple Silicon GPU (Stage A validation/replay) and accepted
  by Lean.
- **`definite`**: proved by a Lean 4 decider (Stage B evaluator / Stage C symbolic / inter-dispatch
  checker) on exact or input-independent inputs.
- **`suspect`**: lead whose preconditions for `CONFIRMED` or `DEFINITE` were not met (for example,
  inexact snapshots or preview checkers).

| `fail-on` value | CLI flag passed to `airlean analyze` | Workflow fails on |
|---|---|---|
| `definite` *(default)* | `--fail-on definite` | `DEFINITE` findings (and tool/usage/untrusted errors) |
| `confirmed` | `--fail-on confirmed` | `CONFIRMED` findings (requires an Apple Silicon GPU runner) |
| `confirmed,definite` | `--fail-on confirmed,definite` | `CONFIRMED` or `DEFINITE` findings |
| `confirmed,definite,suspect` | `--fail-on confirmed,definite,suspect` | Any unsuppressed finding tier |
| `none` | *(omitted; workflow exit `1` mapped to `0`; JSON/SARIF still records raw `exit_code: 1`)* | Usage (`2`), untrustworthy run (`3`), or tool (`4`) errors only — SARIF and annotations are still uploaded |

SARIF upload always runs before exit-code enforcement (`if: always()`), so findings still appear in
GitHub Code Scanning and PR annotations even when the workflow fails on `fail-on`.

### Hosted macOS runners vs. self-hosted Apple Silicon runners

- **GitHub-hosted macOS runners (`macos-26`)**: Building the Metal 4 recorder requires Xcode 26+
  (`macos-26`). GitHub-hosted macOS VMs expose a paravirtual Metal device rather than a physical
  Apple GPU. With `no-gpu: auto` (the default), the action checks `airlean doctor --json`, sets
  `AIRLEAN_NO_GPU=1`, and passes `--no-gpu` to `airlean analyze`. This runs **Stage B** (Lean 4 AIR
  evaluator), inter-dispatch ordering checks, and optional **Stage C** (`extra-args: --symbolic`)
  without Stage A GPU validation replay. The coverage block reports `GPU validation: not run`, and
  `DEFINITE` findings are reported as usual.
- **Self-hosted Apple Silicon runners (M1–M6 Macs)**: When a physical Apple GPU is available,
  `no-gpu: auto` (or `no-gpu: false`) runs full **Stage A + Stage B** plus the default budgeted
  **Stage D** sample (and optional **Stage C** / full **Stage D** via `extra-args`), enabling Metal
  shader validation, per-run canaries, and `CONFIRMED` findings. See
  [compat.md](compat.md#chips-and-macos) for tested macOS builds and hardware profiles.
  - **Security note**: Never attach a self-hosted Mac runner to untrusted `pull_request` or
    `pull_request_target` workflows from public forks; restrict self-hosted GPU runners to trusted
    branches or manual dispatch.

### Suppressions and configuration

`airlean analyze` automatically discovers `.airlean.toml` / `airlean.toml` / `[tool.airlean]` in
`pyproject.toml` starting from `working-directory` and walking upward to the filesystem root
([usage.md#in-ci](usage.md#in-ci)). `.airlean-suppress.toml` is auto-discovered only in
`working-directory` (otherwise pass `--suppress PATH` via `extra-args`). Suppressed findings remain visible in
SARIF and JSON outputs
with their suppression reason, but are excluded from `definite-count`, `confirmed-count`,
`suspect-count`, and the `fail-on` exit status.

---

## Check your own Metal kernel

AIRLean checks the kernels you write with MLX's `mx.fast.metal_kernel` and PyTorch's
`torch.mps.compile_shader` the same way as a library's kernels: run the program that launches
them under `airlean check`. Nothing in the program changes. `airlean kernel` checks a kernel
without a program, and `airlean.check()` / `airlean.capture()` ([usage.md](usage.md)) check a single
call or block from Python (below).

The programs below are in [docs/examples/](examples/), each with a fixed twin and an `.expected`
file describing the findings `airlean check` reports.

### MLX: `mx.fast.metal_kernel`

[docs/examples/demo.py mlx-oob](examples/demo.py) computes a forward difference and launches one
thread per input element, so the last thread reads one element past the end of `inp`:

```python
source = """
    uint i = thread_position_in_grid.x;
    out[i] = inp[i + 1] - inp[i];
"""
kernel = mx.fast.metal_kernel(name="diff", input_names=["inp"], output_names=["out"], source=source)
x = mx.arange(4096, dtype=mx.float32)
(y,) = kernel(inputs=[x], grid=(4096, 1, 1), threadgroup=(256, 1, 1),
              output_shapes=[(4096,)], output_dtypes=[mx.float32])
mx.eval(y)
```

```bash
.venv/bin/airlean check -- .venv/bin/python docs/examples/demo.py mlx-oob
```

```
[CONFIRMED] oob-read in custom_kernel_diff_float_float [your kernel (mx.fast.metal_kernel)] (examples/demo.py mlx-oob:9): GPU shader validation: invalid load at device/constant offset 16384
  python: evaluated at docs/examples/demo.py mlx-oob:16 (mx.eval)
  what to do: bound the index by the buffer's length: check the grid against the data size and guard the threads of partial threadgroups
[DEFINITE] oob-read in custom_kernel_diff_float_float [your kernel (mx.fast.metal_kernel)] (examples/demo.py mlx-oob:9, AIR line 12) thread (255, 0, 0) of threadgroup (15, 0, 0): read of 4 bytes at offset 16384 of buffer(0) 'inp', size 16384 (neighbour fill: the GPU read those bytes past the buffer) [DEFINITE: preview checker; CONFIRMED with --preview]
  python: evaluated at docs/examples/demo.py mlx-oob:16 (mx.eval)
  what to do: bound the index by the buffer's length: check the grid against the data size and guard the threads of partial threadgroups
```

The exit status is 1. The fixed twin ([mlx_oob_fixed.py](examples/demo.py)) makes
the output one element shorter and returns early in the threads past its end
(`if (i + 1 >= inp_shape[0]) return;`); `check` then prints `no findings in 2 of 2 launches`
and exits 0. The second launch is MLX's own `arange`.

[docs/examples/demo.py mlx-race](examples/demo.py) reverses blocks of 64 values through
threadgroup memory without a barrier between the writes and the reads:

```
[DEFINITE] race in custom_kernel_reverse64_float_float [your kernel (mx.fast.metal_kernel)] (examples/demo.py mlx-race:13, AIR line 21) thread (32, 0, 0) of threadgroup (0, 0, 0) and thread (31, 0, 0): data race on threadgroup global 'tile': read at line 21 vs write at line 17, same threadgroup, no barrier in between; the value read is used as value stored to buffer(1) 'out' (line 23)
```

The GPU replays may also see it as nondeterministic output (`[CONFIRMED] race ...`), but only
on some runs; the evaluator's DEFINITE does not depend on that. The fixed twin adds `threadgroup_barrier(mem_flags::mem_threadgroup)`.

### PyTorch: `torch.mps.compile_shader`

[docs/examples/demo.py torch-oob](examples/demo.py) has the same bug in a shader compiled by
PyTorch. `compile_shader` launches one thread per element of the first argument by default:

```python
lib = torch.mps.compile_shader("""
kernel void diff(device float* out [[buffer(0)]], device const float* inp [[buffer(1)]],
                 uint i [[thread_position_in_grid]]) {
    out[i] = inp[i + 1] - inp[i];
}
""")
x = torch.arange(4096, dtype=torch.float32).to("mps")
y = torch.empty(4096, dtype=torch.float32, device="mps")
lib.diff(y, x)
```

```bash
.venv/bin/airlean check -- .venv/bin/python docs/examples/demo.py torch-oob
```

```
[CONFIRMED] oob-read in diff [runtime-compiled source]: GPU shader validation: invalid load at device/constant offset 16384
[DEFINITE] oob-read in diff [runtime-compiled source] (examples/demo.py torch-oob:9, AIR line 11) thread (1023, 0, 0) of threadgroup (3, 0, 0): read of 4 bytes at offset 16384 of buffer(1) 'inp', size 16384 (neighbour fill: the GPU read those bytes past the buffer) [DEFINITE: preview checker; CONFIRMED with --preview]
```

The kernel keeps its own name (`diff`). Its owner label is `runtime-compiled source`: the
recording does not tell a `compile_shader` kernel from other source compiled at run time.

### Without a program: `airlean kernel`

`airlean kernel` checks one kernel of a Metal source file. It builds one launch from the grid
and the buffers on the command line and runs it through the same stages as a recorded launch:
on the GPU under validation and three identical replays, and in the evaluator over every
threadgroup. For a standalone `.metal` file `diff.metal` holding the
`diff` kernel of the examples above and its fixed twin:

```bash
.venv/bin/airlean kernel tests/kernels/kernel_cmd.metal --kernel diff --grid 4096 --threadgroup 256 \
    --buf inp=4096:float32:arange --buf out=4096:float32
```

```
[CONFIRMED] oob-read in diff [your kernel]: GPU shader validation: invalid load at device/constant offset 16384
[DEFINITE] oob-read in diff [your kernel] (tests/kernels/kernel_cmd.metal:8, AIR line 11) thread (255, 0, 0) of threadgroup (15, 0, 0): read of 4 bytes at offset 16384 of buffer(0) 'inp', size 16384 (neighbour fill: the GPU read those bytes past the buffer) [DEFINITE: preview checker; CONFIRMED with --preview]
```

- `--grid` counts threads by default (`dispatchThreads`, as MLX and PyTorch launch; pass
  `--dispatch-kind threadgroups` to count threadgroups instead), up to three numbers: `4096`,
  `64,64` or `64x64`. `--threadgroup` is the threads per threadgroup.
- `--buf NAME=SHAPE:DTYPE[:FILL]` binds one buffer argument, by its name in the source or its
  `[[buffer(i)]]` number. DTYPE is `float32`, `float16`, `bfloat16`, `int8` to `int64`,
  `uint8` to `uint64` or `bool` (`bool` takes integer fills `0`/`1`, and `rand` draws `[0, 100)`
  cast to `bool`); FILL is a number for every element (default 0), `arange` or
  `rand` (seeded: `[0, 1)` for floats, `[0, 100)` for integers). `NAME=FILE.npy` binds the bytes
  of a NumPy file. A scalar argument such as `constant uint& n [[buffer(2)]]` is a buffer of one
  element: `--buf n=1:uint32:4096`.
- Every buffer, threadgroup-memory, and texture argument the kernel uses needs a `--buf`,
  `--tgmem INDEX=BYTES`, or `--tex INDEX=WxH[xD][:FORMAT[:TYPE]]` binding (and the kernel must use
  at least one buffer or texture argument); `sampler` arguments need no CLI flag (they are
  auto-bound with a default `MTLSamplerDescriptor`, which marks replay inexact). Bind function
  constants with `--fc INDEX=TYPE:VALUE` (e.g. `--fc 0=bool:false`). The buffer is exactly as long
  as its data, so the first byte past
  the end counts as out of bounds. Note that `buffer_1d` textures are not GPU-replayable (use
  `--no-gpu`).
- Multi-file shader projects and prebuilt libraries are supported: pass repeatable `-I DIR` for
  local `#include` search paths, `-D NAME[=VALUE]` for preprocessor macros, `--compile-commands
  FILE|DIR` (auto-discovered upward for `compile_commands.json` and `build/compile_commands.json`
  by default) or repeatable `--xcconfig FILE` to import build flags, `--std`, `--math-mode`
  (`safe`/`relaxed`/`fast`, default `fast`), `--fp32-math` (`fast`/`precise`), repeatable
  `--compile-flag`, `--msl-matrix` (compile across MSL
  versions in strict math mode by default; add `--matrix-fast-math` to also compile fast-math
  cells, and optionally narrow or check with `--matrix-stds`, `--matrix-verify`, and
  `--matrix-lean-parse`), `--list-kernels` (lists compute kernels for `.metallib`/metallib-backed
  compiles, or all shader entry points for direct `.metal`), a compiled `.metallib` file directly
  instead of `.metal`, `--spec LAUNCH.json` for a reusable JSON launch specification (see
  a JSON launch spec (`airlean kernel --spec launch.json`), or
  `--batch SPECS.jsonl` to run multiple launch specs from a JSONL file (one spec object per line,
  emitting an `airlean-kernel-batch` JSON document, or a schema-v1 findings document with
  `--findings-v1`).
- Pass `--watch` (with optional `--watch-interval`, default `0.5` s, and repeatable
  `--watch-include PATH` for extra files or directories, capped at 2,000 non-hidden files per
  directory) to re-check automatically whenever the `.metal` file, a quoted `#include "..."`
  header discovered via the source directory / `-I` / spec `"include"` / `compile_commands.json`
  / `--xcconfig` include dirs, or the `--spec` file is saved; after the initial run, only findings
  that were added or resolved (`+` / `-`) are printed.

In single-kernel mode, the exit status and the output options (`--json`, `--report`, `--fail-on`,
`--no-gpu`, the time limits) are those of `check` (`--batch` writes JSON to stdout by default,
uses a 30 s default `--sem-time-limit`, gives exit `2` precedence over `1`, reads per-spec compile
flags only, and supports `--json` and `--format` but not `--report`; `--msl-matrix` is
compile-only, exits `0` or `1`, and ignores `--std`, `--math-mode`, `--fp32-math`, `--report`,
`--format`, and `--fail-on`).
The fixed twin (`--kernel diff_fixed ... --buf n=1:uint32:4096`)
prints `no findings in 1 of 1 launches` and exits 0.

### One call from Python (`airlean.check` / `airlean.capture`)

To check a single kernel call or block from inside a Python program or test suite, use
`airlean.check()` or `with airlean.capture()` ([usage.md](usage.md)) while running under the recorder
(`eval "$(airlean env)"` or `pytest --airlean`):

```python
import airlean
import mlx.core as mx

kernel = mx.fast.metal_kernel(name="diff", input_names=["inp"], output_names=["out"], source=source)
x = mx.arange(4096, dtype=mx.float32)

with airlean.capture() as cap:
    (y,) = kernel(inputs=[x], grid=(4096, 1, 1), threadgroup=(256, 1, 1),
                  output_shapes=[(4096,)], output_dtypes=[mx.float32])
    mx.eval(y)

assert not cap.findings, [f.message for f in cap.findings]
```

Or wrap a single callable directly with `airlean.check(fn, *args)`:

```python
import airlean
import torch

lib = torch.mps.compile_shader(source)
analysis = airlean.check(lib.diff, y, x)
assert not analysis.findings, [f.message for f in analysis.findings]
```

For standalone `.metal` / `.metallib` checking without running a host program, use `airlean kernel`
above (or `airlean kernel --spec LAUNCH.json`).

### What is checked

The launches of your kernel are replayed with the data they had (identical launches only once
or twice: [usage.md](usage.md#recording-lifecycle)):

- on the GPU with Metal's shader validation layer, which reports reads and writes outside a
  buffer or outside threadgroup memory (CONFIRMED), and three times with identical inputs,
  which shows races whose results vary (CONFIRMED);
- in the evaluator of the kernel's AIR, every threadgroup unless the coverage block says otherwise:
  out-of-bounds accesses to device buffers, threadgroup memory and thread-local arrays, races
  in threadgroup and device memory, reads of threadgroup memory nobody wrote, threads that
  reach different barriers, integer overflow in addresses and branches, and the other kinds in
  [analyses.md](analyses.md) (DEFINITE when no guessed data takes part).

Limits to know:

- **Reads are bounded by the arrays, everything else by the Metal buffer.** The recorder
  knows the bytes of every array passed to the kernel (each tensor of a
  `torch.mps.compile_shader` call; each array of an `mx.fast.metal_kernel` call, its inputs
  only with `ensure_row_contiguous=True`, the default). A read past such an array that stays
  inside a bigger Metal buffer, such as a slice of a larger array, is an `oob-tensor` finding
  when the value reaches an address, a branch, a divisor or a stored result
  ([analyses.md](analyses.md)). Other accesses count as out of bounds
  when they leave the Metal buffer. In the examples above the array fills its buffer, so the
  first byte past its end is caught either way.
- **Only the launches that ran.** A bug at another size or grid is found only if the program
  makes that launch. Run the sizes you care about, including one that leaves a threadgroup
  partly filled (4095 elements with threadgroups of 256).
- **Source lines when they can be mapped.** `(examples/demo.py mlx-oob:9, AIR line 12)` names the
  line of your kernel source in the Python file that made it, then the line of the compiled
  kernel (AIR). The source line is given when the kernel's text appears once, verbatim, in
  that file ([usage.md](usage.md#finding-entries)); otherwise only the AIR line is. Lines
  inside the message (`read at line 21 vs write at line 17`) are AIR lines. The names in the
  message (`'inp'`, `'tile'`) and the witness threads also point at the access.

### Reading the findings

| Finding | Typical cause in a custom kernel | Fix |
|---|---|---|
| `oob-read`, `oob-write` in a device buffer | The grid covers more threads than elements, often the last threadgroup or an `i + 1` neighbour | Size the grid by the output, and return early in threads past the end |
| `oob-read`, `oob-write` in threadgroup memory or a thread-local array | An array sized for one threadgroup size, launched with another | Size the array by the threadgroup the launch uses, or check the index |
| `race` on a threadgroup variable | A missing `threadgroup_barrier` between writes and reads of other threads' entries | Add the barrier, with `mem_flags::mem_threadgroup` |
| `uninit-read` | Threads read entries of threadgroup memory no thread wrote, for example in a partial threadgroup | Write every entry that is read, then a barrier |
| `barrier-divergence` | An early `return` or a branch before a barrier that only some threads take | Let every thread of the threadgroup reach the same barriers |

Each entry ends with a "what to do" line for its kind. The tiers and what to do with each are
in [analyses.md](analyses.md). In a large program, `--kernel 'custom_kernel_*'` (MLX) or
`--kernel diff` (your kernel's name) checks and reports only your kernel's launches, which is
faster ([usage.md](usage.md#launch-filters)).

When the coverage block says `generated inputs` for your kernel, the recorder could not
capture all of its input data. A GPU validation report is then SUSPECT, since the replay did not
see the real inputs; the evaluator's DEFINITE findings stay DEFINITE, because no guessed data
decides their addresses.

### Framework recipes

See [docs/examples/README.md](examples/README.md) for starter
baselines and `airlean record` + `airlean analyze --new-since` recipes for upstream MLX, PyTorch
MPS, and llama.cpp test suites.

#### MLX (`mx.fast.metal_kernel`, `mx.compile`, upstream tests)

```bash
airlean check -- .venv/bin/python train.py
airlean check --quick --json out/mlx.json --format html:out/mlx.html -- .venv/bin/python infer.py
airlean check --kernel 'custom_kernel_*' -- .venv/bin/python model.py
airlean record -o out/mlx.mtlrec -- .venv/bin/python -m pytest /path/to/mlx/python/tests -k test_fft
airlean analyze out/mlx.mtlrec --no-gpu --new-since out/mlx-baseline.json
```

#### PyTorch MPS (`torch.mps.compile_shader`, Inductor, `test_mps.py`)

AIRLean's Python hook (`airlean/pyhook/`) records tensor extents (`oob-tensor`) and Python
call sites (pass `--no-torch-mode` to disable it if needed):

```bash
airlean check -- .venv/bin/python train_mps.py
airlean check --kernel 'my_kernel*' -- .venv/bin/python model.py
airlean record -o out/torch-mps.mtlrec -- \
  .venv/bin/python -m pytest /path/to/pytorch/test/test_mps.py -k test_add
airlean analyze out/torch-mps.mtlrec --no-gpu \
  --new-since out/torch-mps-baseline.json
```

#### llama.cpp and ggml

Build with `-DGGML_METAL=ON` (add `--resign-copy` for hardened-runtime release binaries; substitute
your local `llama.cpp` build directory below). For a long-running `llama-server`, bracket a single
request with `airlean rec rotate PID`:

```bash
airlean check --quick -- out/build/llama.cpp-b13115/build/bin/test-backend-ops test -b MTL0 -o GROUP_NORM
airlean check --quick -- out/build/llama.cpp-b13115/build/bin/llama-completion -m model.gguf -p "Hello" -n 8
airlean record -o out/llama-tbo.mtlrec -- \
  out/build/llama.cpp-b13115/build/bin/test-backend-ops test -b MTL -o GROUP_NORM,UPSCALE
airlean analyze out/llama-tbo.mtlrec --no-gpu \
  --new-since out/llama-tbo-baseline.json

# Bracket one llama-server HTTP request without stopping the server:
eval "$(airlean env --out out/recordings/server.jsonl)"
out/build/llama.cpp-b13115/build/bin/llama-server -m model.gguf -ngl 99 --port 8080 &
PID=$!
until curl -sf http://127.0.0.1:8080/health >/dev/null; do sleep 0.2; done
airlean rec rotate "$PID" --recording out/recordings/server.jsonl --to out/recordings/req1.jsonl
curl -s http://127.0.0.1:8080/completion -d '{"prompt":"Hello","n_predict":8}' >/dev/null
airlean rec rotate "$PID" --recording out/recordings/server.jsonl --to out/recordings/idle.jsonl
airlean analyze out/recordings/req1.jsonl
```

#### Multi-file `.metal` shaders (`--spec`, `--watch`)

```bash
airlean kernel stencil.metal -I include -D STENCIL_RADIUS=2 \
  --kernel stencil_1d --grid 64 --threadgroup 32 \
  --buf inp=64:float32:arange --buf out=64:float32:0 --buf n=1:uint32:64 --fc 0=bool:false --tgmem 0=128
airlean kernel --spec launch.json --watch
```

### Native project recipes

AIRLean records any non-SIP macOS process that dispatches Metal compute, graphics render
(vertex/fragment/mesh/object), or ray-tracing work. Because `/usr/bin/swift`
and `/usr/bin/xcodebuild` are SIP-protected, build first and record the compiled executable or test
bundle.

#### CMake and `ctest`

```bash
cmake -S /path/to/cmake_metal -B out/build/cmake_metal
cmake --build out/build/cmake_metal
airlean check -- out/build/cmake_metal/metal_test
( eval "$(airlean env --out out/recordings/ctest.jsonl)" && ctest --test-dir out/build/cmake_metal --output-on-failure )
airlean analyze out/recordings/ctest.jsonl
```

#### Swift Package Manager (`swift test` / `swift build`)

```bash
swift build --package-path /path/to/swift_metal
airlean check -- /path/to/swift_metal/.build/debug/MetalCheck
# Test targets (`swift test` builds the .xctest bundle under .build/debug/):
# (`xctest` is ad-hoc signed without hardened runtime; do not pass `--resign-copy`,
# which is only for hardened-runtime user binaries/apps.)
swift build --build-tests --package-path /path/to/pkg
XCTEST="$(xcrun --find xctest)"
airlean check -- "$XCTEST" /path/to/pkg/.build/debug/MyPkgPackageTests.xctest
```

#### Xcode (`xcodebuild build-for-testing`)

See [docs/usage.md](usage.md) for complete Xcode Issue Navigator (`--format xcode`), `xctest`,
Run Script Build Phase, and Scheme Test Post-action recipes:

```bash
xcodebuild build-for-testing -scheme MyMetalApp -destination 'platform=macOS' \
  -derivedDataPath out/build/xcode CODE_SIGN_IDENTITY='-' ENABLE_HARDENED_RUNTIME=NO
# Record an ad-hoc built app directly (add --resign-copy only for hardened-runtime apps):
airlean check --format xcode -- out/build/xcode/Build/Products/Debug/MyMetalApp.app/Contents/MacOS/MyMetalApp
# Or record the compiled .xctest bundle:
airlean check --format xcode -- "$(xcrun --find xctest)" out/build/xcode/Build/Products/Debug/MyMetalAppTests.xctest
```

To run inside Xcode's Test action, copy the `export`ed variables from `airlean env --out /tmp/xcode-metal.jsonl`
into your Scheme's **Test → Arguments → Environment Variables** (with Library Validation disabled or ad-hoc signing;
remember that Xcode Run Script phases strip Homebrew/uv/venv from `PATH`).

#### Rust (`cargo test`)

```bash
BINS=$(cargo test --no-run --message-format=json \
  | python3 -c 'import json,sys; print("\n".join(m["executable"] for l in sys.stdin if l.startswith("{") for m in [json.loads(l)] if m.get("reason")=="compiler-artifact" and m.get("executable")))')
for bin in $BINS; do airlean check -- "$bin" --nocapture; done
```

#### `.metallib` build-phase integration

Pair a compiled `.metallib` with a JSON launch spec (`airlean kernel --spec`) or an Xcode Run Script phase (see [docs/usage.md](usage.md#run-script-build-phase-metallib--metal-check)):

```bash
xcrun -sdk macosx metal -c kernel.metal -o kernel.air
xcrun -sdk macosx metallib kernel.air -o default.metallib
airlean kernel default.metallib --kernel vec_add --grid 64 --threadgroup 32 \
  --buf a=64:float32:arange --buf b=64:float32:0 --no-gpu
```

### Formal proof harnesses (`airlean prove`)

To formally prove a custom kernel meets a functional specification for all inputs and schedules
([analyses.md](analyses.md#prove-mode-airlean-prove)), write a `.spec` file alongside the
`.metal` source and run `airlean prove FILE.metal SPEC`. For example,
[docs/examples/add.spec](examples/add.spec) checks
[docs/examples/add.metal](examples/add.metal):

```text
kernel add_u32
grid 256
threadgroup 64
buffer 0 a u32[256]
buffer 1 b u32[256]
buffer 2 out u32[256]
buffer 3 n u32
ensure for i in 0..256: out[i] == (i < n ? a[i] + b[i] : old(out[i]))
```

```bash
airlean prove docs/examples/add.metal docs/examples/add.spec --conflicts 50000 --json
```

Use `--only PATTERN` to inspect individual obligation/ensure slices while iterating; filtered runs
return `"partial"` (exit 3) and never claim `PROVED`. Use `--conflicts N` to cap CaDiCaL conflicts
per slice and `--max-unroll K` to tune the per-branch symbolic loop unroll bound. See
[docs/examples/README.md](examples/README.md) for runnable examples.

---

## Xcode & SwiftPM Integration

AIRLean's `--format xcode` output emits single-line diagnostics in the format Xcode's Issue Navigator parses:

```text
/abs/path/to/file.metal:line:col: error|warning: [AIRLean <TIER> <kind>] [in <kernel>] [(<context>)][: <message>]
<airlean>:1:1: warning: [AIRLean NOTE] <untrustworthy-run note>
```

(The `: ` separator is omitted if either the prefix or `<message>` is empty.)

- **Severity**: `CONFIRMED` and `DEFINITE` findings emit `error`; `SUSPECT` findings and run notes (`<airlean>:1:1: warning: [AIRLean NOTE] ...`) emit `warning`. Suppressed findings are omitted.
- **Paths & columns**: relative paths are resolved against the document's `cwd` (or the current working directory) to absolute paths so clicking an issue in Xcode jumps directly to the `.metal` line. Missing columns and lines default to `1`. Location resolution parses `src` (`file:line[:col]`, ignoring synthetic `<...>` paths) and otherwise falls back to `<kernel>:1:1:` (with `:` replaced by `_`) or `<airlean>:1:1:` (preserving `src` or `AIR line <line>` in the diagnostic context when present) so no finding is silently dropped.
- **Commands**: `--format xcode` (stdout) and `--format xcode:FILE` work with `airlean check`, `airlean analyze`, `airlean kernel`, and `airlean report` ([Output formats](usage.md#output-formats)).

> **Note on Xcode's stripped environment**: Xcode runs build phases and scheme scripts with a minimal `PATH` that excludes Homebrew, `uv`, and project virtualenvs, and `/usr/bin/python3` cannot be recorded. In Run Script phases and scheme actions, either invoke `.venv/bin/airlean` by absolute path or prepend your toolchain directory to `PATH` (for example `export PATH="/opt/homebrew/bin:$HOME/.local/bin:$PATH"`).

### 1. `xcodebuild` tests (`airlean record` + `airlean analyze --format xcode`)

Because `/usr/bin/xcodebuild` is SIP-protected, build the test products first (with ad-hoc signing and Hardened Runtime disabled for local testing), then record the test host / `xctest` run with `airlean record` and analyse with `--format xcode`:

```bash
# 1) Build the macOS test bundle without Hardened Runtime
xcodebuild build-for-testing \
  -scheme MyMetalApp \
  -destination 'platform=macOS' \
  -derivedDataPath out/build/xcode \
  CODE_SIGN_IDENTITY='-' \
  ENABLE_HARDENED_RUNTIME=NO

# 2) Record the compiled test bundle (or pass --resign-copy for a signed .app)
XCTEST="$(xcrun --find xctest)"
TEST_BUNDLE="out/build/xcode/Build/Products/Debug/MyMetalAppTests.xctest"
airlean record out/recordings/xcode-tests.jsonl -- "$XCTEST" "$TEST_BUNDLE"

# 3) Analyse and emit Xcode Issue Navigator diagnostics
airlean analyze out/recordings/xcode-tests.jsonl --format xcode
```

To drive tests via `xcodebuild test-without-building` instead (for example when a test target requires an app host), run `airlean env --out out/recordings/xcode-tests.jsonl` (using a concrete writable `--out` path rather than an unset `$TEMP_DIR`), copy the raw `KEY`/`VALUE` pairs from its shell `export` lines (dropping `export`, surrounding quotes, and shell expansion suffixes such as `${PYTHONPATH:+:$PYTHONPATH}`) into the scheme's **Test → Arguments → Environment Variables** (see [Native project recipes](usage.md#native-project-recipes)), run `xcodebuild test-without-building ...`, and then run `airlean analyze out/recordings/xcode-tests.jsonl --format xcode`.

You can also convert any previously saved findings JSON into Xcode diagnostics at any time:

```bash
airlean report findings.json --format xcode
```

### 2. Swift Package Manager (`swift test`)

Because `/usr/bin/swift` is SIP-protected, build the SwiftPM test bundle with `swift build --build-tests`, then record `xctest` directly (do not pass `--resign-copy` to `xctest`, which is already ad-hoc signed without Hardened Runtime):

```bash
# 1) Build the package and its XCTest bundle
swift build --build-tests --package-path /path/to/MyMetalPkg

# 2) Record the test execution
XCTEST="$(xcrun --find xctest)"
airlean record out/recordings/swift-tests.jsonl -- \
  "$XCTEST" /path/to/MyMetalPkg/.build/debug/MyMetalPkgPackageTests.xctest

# 3) Analyse and emit Xcode-parseable diagnostics
airlean analyze out/recordings/swift-tests.jsonl --format xcode
```

For a single command that records, analyses, and prints Xcode diagnostics in one step:

```bash
airlean check --format xcode -- \
  "$(xcrun --find xctest)" /path/to/MyMetalPkg/.build/debug/MyMetalPkgPackageTests.xctest
```

### 3. Xcode Run Script Build Phase & Scheme Post-action

#### Run Script Build Phase (`.metallib` / `.metal` check)

Add a **Run Script** build phase after **Compile Metal Sources** (uncheck *Based on dependency analysis* or list your `.metallib` and launch spec as input files). Point directly to your non-system virtualenv's `airlean` binary so Xcode's stripped `PATH` does not pick up `/usr/bin/python3`:

```bash
#!/usr/bin/env bash
set -euo pipefail

# Xcode's build environment strips Homebrew/uv/venv from PATH.
export PATH="/opt/homebrew/bin:/usr/local/bin:${HOME}/.local/bin:${PATH}"
AIRLEAN="${SRCROOT}/.venv/bin/airlean"
METALLIB="${TARGET_BUILD_DIR}/${UNLOCALIZED_RESOURCES_FOLDER_PATH}/default.metallib"
SPEC="${SRCROOT}/shaders/launch.json"

if [ ! -x "$AIRLEAN" ]; then
  echo "${SRCROOT}/shaders/launch.json:1:1: warning: [AIRLean] ${AIRLEAN} not found; skipping Metal check"
  exit 0
fi

# --format xcode prints single-line diagnostics to stdout (parsed by Xcode Issue Navigator);
# progress and status lines go to stderr. With --no-gpu, exit 1 fails the build on DEFINITE bugs
# (CONFIRMED findings require GPU validation without --no-gpu).
"$AIRLEAN" kernel "$METALLIB" --spec "$SPEC" --no-gpu --format xcode
```

#### Scheme Test Post-action

When recording during Xcode's **Test** action, run `airlean env --out /path/to/airlean.jsonl` with a concrete writable path (rather than an unset `$TEMP_DIR`) and copy the raw `KEY`/`VALUE` pairs from its shell `export` lines (dropping `export`, quotes, and shell suffixes such as `${PYTHONPATH:+:$PYTHONPATH}`) into **Scheme → Test → Arguments → Environment Variables** (matching `REC` below), then add a **Scheme → Test → Post-actions** Run Script (with *Provide build settings from* set to your target):

```bash
#!/usr/bin/env bash
set -euo pipefail

export PATH="/opt/homebrew/bin:/usr/local/bin:${HOME}/.local/bin:${PATH}"
AIRLEAN="${SRCROOT}/.venv/bin/airlean"
REC="${TEMP_DIR}/airlean.jsonl"

if [ -f "$REC" ] && [ -x "$AIRLEAN" ]; then
  "$AIRLEAN" analyze "$REC" --format xcode --format "html:${TEMP_DIR}/airlean-report.html"
fi
```

See [docs/analyses.md](analyses.md) for what each finding tier (`CONFIRMED`, `DEFINITE`, `SUSPECT`) means.
