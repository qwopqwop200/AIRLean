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
  `verify-det`, `webgpu-gate`, `const-time`, `air-reduce`, `check-batch-invariant`, `setup`,
  `doctor`, `demo`, `selftest`, `verify`, `prove`, `rec`, `analyze --untrusted`, `export`,
  `report`, `report-fp`, `nan-origin`, `explain`, `perf`, `clean`, `completion`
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
wheel (which bundles the `airlean-bin` multicall binary with shims for the 13 Lean runtime tools in
`airlean.lean.exe.EXES` — including `wavecheck` — plus `metallibparse`, `nativecli`, and CaDiCaL so
elan is not needed), or install from a source checkout with `airlean setup --lean`.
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
binaries. In a source checkout, `airlean setup --lean` builds them with elan (~292k lines across
441 `.lean` files — 408 under `lean/AIRLean/`, `0` `partial def` declarations under `lean/AIRLean/`,
~1.5 GB in `lean/.lake`): the proofs and `airlean-bin` (the default `lake build` target in
`lean/`, a multicall binary dispatching 15 subcommands: the 13 runtime deciders `airlean doctor`
lists — including `wavecheck` with 57 compiled persistent JSON-RPC Wave 1–9 ops — plus
`metallibparse` and `nativecli`; Python invokes `airlean-bin <tool>` directly, and POSIX shell
shims are also created in `bin/`). Runtime `*Defs`/`*Core`/`*Keys` modules keep heavy proofs out
of `airlean-bin`'s build closure. Run `airlean setup --lean` once, and again after `lean/`
changes; a run whose Lean binary is missing or stale stops with exit 4 and names that command.
`lean/lakefile.toml` defines a second multicall target, `airlean-test`, which dispatches 13 test
drivers including `native-suite` (20 compiled native Lean test suites); the tests that need one
build `airlean-test` (`cd lean && lake build airlean-test` builds it by hand).

**Wheels.** The macOS arm64 wheel (`scripts/build_wheel.py`, built by
`.github/workflows/release.yml` on `v*` tags; about 65–70 MB) carries `airlean-bin` (with its
shims) prebuilt, with the Lean sources it was built from; it needs no elan and runs the bundled
`airlean-bin` only when the executable, `libleanshared.dylib`, and bundled Lean sources match
their SHA-256 stamps (otherwise exit 4). Any other wheel (or a locally built sdist) has no Lean
binaries: every analysis stops with exit 4. An installed wheel runs every command except
`airlean dev` (and `selftest --full`) on its own and writes to `~/.cache/airlean`. `selftest` in a
wheel runs `doctor --probes` and the bundled buggy/fixed example pairs; the full regression gate
(`selftest --full` and `python -m airlean.dev.bench`) still reads `scripts/` and `tests/` from a
source checkout. There `setup --lean` only checks the wheel's Lean binary.

`airlean --version` (and `airlean.__version__`) prints the installed version; every `--report`
and `--json` file names it too. Give it in issue reports.

`python -m airlean ...` is the same command line as `airlean ...`; with `PYTHONPATH` set to a
checkout it runs that checkout's code (a git worktree, for example).

## 2-minute walkthrough

Catch, explain, fix, and re-verify a real GPU out-of-bounds bug end to end (uses
[examples/mlx_oob.py](../examples/mlx_oob.py), or run `airlean demo` / `airlean kernel` for a
standalone `.metal` file without MLX):

1. **Check the buggy script** (passing a `.py` script automatically uses the active non-SIP Python
   interpreter; `--keep` preserves the recording for `explain`):
   ```bash
   airlean check --out out/recordings/walkthrough.jsonl --keep examples/mlx_oob.py
   ```
   ```text
   [CONFIRMED] oob-read in custom_kernel_diff_float_float [your kernel (mx.fast.metal_kernel)] (examples/mlx_oob.py:9): GPU shader validation: invalid load at device/constant offset 16384 [seq 1, id ...]
   [DEFINITE] oob-read in custom_kernel_diff_float_float [your kernel (mx.fast.metal_kernel)] (examples/mlx_oob.py:9, AIR line 12) thread (255, 0, 0) of threadgroup (15, 0, 0): read of 4 bytes at offset 16384 of buffer(0) 'inp', size 16384 ... [seq 1, id ...]
   ```
   Exit code is `1`: the last thread (`i = 4095`) reads `inp[4096]` past the 4096-element buffer.

2. **Inspect the witness thread and advisory patch** (`--seq 1`, or `--fingerprint <ID>`):
   ```bash
   airlean explain out/recordings/walkthrough.jsonl --seq 1 --patch
   ```
   `explain` prints the witness thread's AIR instruction trace leading to the OOB load and
   `--patch` checks an advisory bounds guard in Stage B to confirm it eliminates the finding.

3. **Apply the bounds fix** (guard the tail thread and size the output to 4095 elements, as in
   [examples/mlx_oob_fixed.py](../examples/mlx_oob_fixed.py)):
   ```metal
   uint i = thread_position_in_grid.x;
   if (i + 1 >= inp_shape[0]) return;
   out[i] = inp[i + 1] - inp[i];
   ```

4. **Re-run `airlean check` to confirm 0 findings (exit `0`):**
   ```bash
   airlean check examples/mlx_oob_fixed.py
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
the program that launches it under `check`; [custom-kernels.md](custom-kernels.md) walks through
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
| `--symbolic` | Also run stage C, the symbolic all-threads stage (`airlean/symb`, `leaneval --symb`), on launches stage B ran only in part ([analyses.md#symbolic-mode](analyses.md#symbolic-execution-stage-c-airleansymb)) |
| `--diffexec` | Run stage D (`airlean/gpu/diffexec.py`) on up to `--diffexec-max` launches with exact inputs: compare the GPU result with the evaluator on the same AIR. A difference on exactly known bytes is a compiler or driver miscompile (`gpu-interp-mismatch`). Even without `--diffexec`, `check` and `analyze` run a budget-limited stage D sample (up to 4 launches, 15 s) on risk-ordered kernels unless `--no-diffexec` or `--quick` is given |
| `--no-diffexec` | Disable the default budget-limited stage D sample on risk-ordered launches |
| `--diffexec-max N` | Launches compared by stage D with `--diffexec`, one per kernel and code (default 50) |
| `--diffexec-time-limit S` | Evaluator time limit per launch in stage D (default 60 s) |
| `--precision` | `analyze` only: also run the shadow-precision search on launches with exact inputs, one per kernel and code (at most 50, 60 s each): SUSPECT `precision-loss` findings where an operation loses half the significand bits on the recorded inputs ([findings.md](findings.md#precision-analyze---precision-airleanchecksprecisionpy)) |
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
| `--no-hazard` | Skip the inter-dispatch checks (`airlean/hazard/`: `dispatch-race`, `launch-limit` from pipeline limits, `gpu-error`) |
| `--require-coverage FRACTION` | Exit 3 when fewer than FRACTION (0 to 1) of the recorded launches had every threadgroup analysed with exact inputs (N/M compared with FRACTION as written, exactly) |
| `--apple-air` | Also disassemble and analyse Apple code ([Apple code](#apple-code)) |
| `--live-validation` | `check` only: run the program a second time under Metal's shader and API validation, which also checks launches stage A cannot replay (MPS, MPSGraph, Core ML). Slower; its findings are preview ([findings.md](findings.md#live-validation)) |
| `--target-profile SLUG` | Check cross-GPU portability via Lean `wavecheck portability_check` (`Verdict/PortabilityCheck.lean`) against a specific Apple Silicon profile slug or `all` (e.g. M1/M2 48 KiB TG cliff, M5/M6 >64 KiB, M1–M5 vs M6 FTZ, `ls_tg`, NAX) |
| `--kernel GLOB` | Check and report only launches of kernels whose name matches GLOB (shell pattern, repeatable) ([Launch filters](#launch-filters)) |
| `--skip-kernel GLOB` | Leave out launches of kernels matching GLOB (repeatable) |
| `--after-mark LABEL`, `--before-mark LABEL` | Only launches after (from the first launch after) or before `mtlrec_mark(LABEL)`, in the process that set the mark |
| `--preview` | Let checkers still in preview report CONFIRMED/DEFINITE; without it their findings stay SUSPECT ([findings.md](findings.md#preview-gate-findingsgate_preview)) |
| `--triage` | Re-examine OOB SUSPECT findings of stages B and C with GPU validation replay (benign races are dismissed by default; [findings.md](findings.md#suspect-auto-triage---triage)) |
| `--witness DIR` | Write a witness certificate for each DEFINITE finding (and CONFIRMED findings promoted from DEFINITE) into DIR ([`airlean verify`](#airlean-verify)) |
| `--config FILE`, `--no-config` | Load options from an explicit TOML config file, or ignore config files ([Configuration](#configuration)) |
| `--resume [JOURNAL.jsonl]` | `analyze` only: checkpoint completed launches and resume after an interruption |
| `--shard K/N` | `analyze` only: analyse deterministic shard `K` of `N` for merging with `airlean merge` |
| `--untrusted`, `--allow-gpu` | `analyze` only: sandbox untrusted recordings (`--allow-gpu` opts back into stage A) |
| `--perf`, `--diagnostics` | `analyze` only: also run the non-tiered performance or operational diagnostic channel |

The options can also come from a [configuration file](#configuration).

### Reading the output

A run prints its findings, then the coverage block, then a summary line. Findings are grouped
by root cause; the tiers and what to do with each are in [findings.md](findings.md).

#### Finding entries

Findings of one root cause are printed as one entry (the rules are in
[findings.md](findings.md#grouping)): the first finding, a line that says how many there are
and where the others are, and one line of what to do. For SUSPECT that line first says how to
check that the finding is real.

```
[SUSPECT] barrier-divergence in rader_fft_mem_256_float2_float2 [library mlx 0.32.4] (AIR line 1077) thread (0, 0, 0) of threadgroup (0, 0, 0) and thread (0, 5, 0): 6 thread(s) of threadgroup (0, 0, 0) returned before the threadgroup barrier at line 1077 ... [seq 3, id 1a2b3c4d5e6f7890]
  15 findings with the same witness threads: AIR lines 245, 282, 316, 925, 1077, 1715, 1923, 3213, and 7 more
  what to do: check first that it is real (why it is SUSPECT: docs/findings.md); then let every thread of the threadgroup reach the same barriers: no early return or per-thread branch around a barrier
  next: airlean explain run.jsonl --fingerprint 1a2b3c4d5e6f7890
```

An entry whose kernel family has a known bug gets a `known bug:` line before the advice
([findings.md](findings.md#known-bug-labels-findingslabel_known)); it is a label, the finding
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
scratch whenever the recording, options, and AIRLean build are unchanged). From Python, `airlean.record.recorder.record()` captures the output
instead (`record.last_stdout`, `record.last_stderr`; `tee=True` streams it), leaves how the
program ended in `record.last_status`, and raises `RecorderError` at `timeout=` unless
`partial=True`.

A recording is JSONL with one dispatch per line plus side files;
[recording-format.md](recording-format.md) specifies them. What matters when using one:

- A snapshot is exact only when the recorder found it to be what the kernel read
  ([snapshot validity](recording-format.md#snapshot-validity)); a finding that depends on an
  inexact one stays SUSPECT.
- The recorder never throws into the program. A line it cannot write (for example on a full
  disk) is named by a `write-failed` note; lines lost without a note are found by the
  per-process counters. Either gives a `recording:` line in the coverage block and exit 3
  ([reader policy](recording-format.md#reader-policy)). No ordering verdict is drawn across a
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
`airlean/record/pyhook/_airlean_torch_extents.py`), so reads past a tensor that stay inside
its rounded-up MTLBuffer are reported (`oob-tensor`). It needs no change to the program and
puts only that self-contained `pyhook` folder (no `airlean` import) in front of its
`PYTHONPATH`; `torch.compile` still compiles. The `pyhook` package also bounds custom kernels by
the arrays passed to them: every tensor argument of a `torch.mps.compile_shader` kernel (in
`_airlean_torch_extents.py`), and every array of an `mx.fast.metal_kernel` call (in
`airlean/record/pyhook/_airlean_mlx_kernels.py`; the inputs only with `ensure_row_contiguous=True`,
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
keep both. `record(..., extents=False)` or `python -m airlean.record.recorder --no-extents`
turns the whole Python hook off.

### `airlean env`

```bash
( eval "$(airlean env --out run.jsonl)"; .venv/bin/python my_script.py )
.venv/bin/airlean analyze run.jsonl
```

`airlean env` prints the `export` lines that make the programs this shell starts next record
into one recording (default: a new one under `out/recordings/env/`), without the `check` or
`record` wrapper. Use a subshell, as above: every program the shell starts loads the recorder.
[api.md](api.md#the-process-must-be-recorded-from-its-start) explains when this is needed.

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
| `xcode` | Single-line Xcode Issue Navigator diagnostics (`/abs/path/file.metal:line:col: error\|warning: [AIRLean <TIER> <kind>] in <kernel> ...`): CONFIRMED and DEFINITE emit `error`, SUSPECT emits `warning`, suppressed findings are omitted, untrustworthy-run notes emit `<airlean>:1:1: warning: [AIRLean NOTE] ...`, relative paths resolve to absolute paths, and findings without a source file fall back to `<kernel>:1:1:` ([docs/xcode.md](xcode.md)) |

### GitHub Action

AIRLean provides two composite GitHub Actions:

1. **In-repo composite action ([`action.yml`](../action.yml), [docs/ci.md](ci.md))**: use `qwopqwop200/AIRLean@v1` directly for a drop-in `airlean record` + `airlean analyze` + SARIF 2.1.0 upload + GitHub annotations workflow (`command`, `fail-on`, `upload-sarif`, `python-version`, `extra-args`, `airlean-version`, `sarif-category`, `working-directory`, `no-gpu`). See [docs/ci.md](ci.md) for full inputs, outputs, and examples.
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
          kernel-spec: examples/shader_project/launch_fixed.json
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
can appear and no clean GPU stage is claimed. Run `airlean check` / `scripts/gpu_gate.sh` locally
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
`.github/workflows/airlean.yml` using `qwopqwop200/AIRLean@v1` ([docs/ci.md](ci.md)). Existing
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

Lean-decided verification oracle for AI kernel auto-optimization loops (CLI and `airlean.checks.opt.verify_opt`):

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

### `airlean setup`

Builds the recorder dylib, checks the Metal toolchain (`xcrun metal`), the Metal device, that
the interpreter can be recorded, and which libraries are importable. Prints a checklist; exit
status 4 if a check failed, as `doctor`. When the Metal toolchain is missing and Xcode is
installed, it asks whether to run `xcodebuild -downloadComponent MetalToolchain` and runs it
only on a yes typed at the terminal. `check`, `record` and `doctor` build the recorder on first
use, so apart from `--lean` in a checkout, `setup` is needed only for the extras below.

| Option | Meaning |
|---|---|
| `--lean` | `lake build` in `lean/`: the proofs and `airlean-bin` (with shims for the 13 Lean runtime tools `airlean doctor` lists in `airlean.lean.exe.EXES`, including `wavecheck`), which decide verdicts, coverage, inter-dispatch/NaN/Metal API/symbolic findings, Wave 1–9 checks, `airlean verify` (`airlean-check`), and `airlean prove` (`proveCheck`). Needs elan and the source repository (no Mathlib). In an installed package it only checks the wheel's Lean binary |
| `--mlx-air VERSION` | Fetch MLX's kernel sources at `VERSION` (`0.32.4`, ...) or `head` (blobless sparse clone in `corpus/mlx` of the checkout, or `$AIRLEAN_CORPUS`: only `mlx/backend/metal/kernels` and `python/tests`) and compile every kernel to textual AIR in `out/cache/air/mlx-<VERSION>/ll` with MLX's own compiler flags. Repeatable. Needed for `airlean dev regress --fixed-air`, `airlean dev upstream-check` and the `corpus` tests. Such an AIR index is used for a kernel only when it was built for the version of the package that installed the recorded library |
| `--python PY` | Also check another interpreter (e.g. a venv with a different library version) |
| `--rebuild` | Rebuild the recorder dylib |
| `--force` | Recompile MLX AIR even if present |
| `--jobs N` | Parallel compiler processes for `--mlx-air` (default 8) |

**Math tables.** When the Metal toolchain and the GPU are present, `setup` also measures the
GPU's math functions (about a second) into `out/cache/mathtab/`, one file of about 9 MB per GPU
and macOS build (checklist line `math tables`). The tables are used only on a GPU AIRLean's
math models were checked on (`airlean/gpu/mathtab.py` `KNOWN`, today Apple M1, Apple M2, Apple M4 Pro, Apple M5 Pro, and Apple M6) and only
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
| GPU | There is no Metal device, PyObjC's Metal bindings do not load, or the GPU is not of an Apple family. Prints the GPU and its family (`Apple9` for M4) |
| tested build | Warns when `(GPU family, macOS major.minor, OS build, chip)` is not in `airlean.tools.doctor.TESTED` ([compat.md](compat.md)): the measured GPU behaviour its rules rely on ([apple-gpu.md](apple-gpu.md)) may differ. `airlean check` prints the same warning as one line on stderr |
| recorder build | The recorder dylib cannot be built from `airlean/record/interpose.m` |
| Lean deciders | Lists the 13 Lean tools in `airlean.lean.exe.EXES` (`Lean deciders: 13 of 13 built and current (sources sha256:...)`, including `wavecheck`); fails for each one that is not built or is stale. Fix: `airlean setup --lean`; in an installed package, reinstall the macOS arm64 wheel |
| CaDiCaL (SAT solver) | Warns if no `cadical` binary is found (wheel bundle, `elan which cadical`, or `PATH`); needed for `prove`, `--symbolic`, and `overflow` |
| untrusted sandbox | Warns if `/usr/bin/sandbox-exec` is missing or fails (needed for `analyze --untrusted`) |
| `--probes` | The [per-run canaries](#per-run-canaries) run now: GPU validation checks 4 kernels (in-bounds twin, device OOB write/read, threadgroup OOB write), the Stage B evaluator canary checks `canary_oob` (`DEFINITE` `oob-write`) and `canary_inb` (no findings) via `leaneval`, the ordering checker must report a planted race, and in source checkouts on Metal 4.1 a packed FP8 numeric sanity probe runs. A few seconds |

### `airlean demo`

Runs `airlean check` on [examples/mlx_oob.py](../examples/mlx_oob.py), a custom MLX kernel
whose last thread reads one element past the end of its input
([custom-kernels.md](custom-kernels.md)), then explains the output. With PyTorch and no MLX it
uses [examples/torch_oob.py](../examples/torch_oob.py); with neither, it falls back to the
bundled PyObjC Metal example (`airlean/examples/metal_oob.py`). In installed wheels, it uses the
bundled `airlean/examples/` files without needing the source checkout. The exit status is the
check's: 1, since the example has a bug. A few seconds; the expected output is in the
[README](../README.md#quick-start).

Every program in [examples/](../examples/) has a fixed twin (`*_fixed.py`) and an `.expected`
file with the lines its check must print (`tests/targets/test_examples.py`; ` ... ` stands for the
parts that vary, such as AIR line numbers).

### `airlean selftest`

Checks AIRLean itself on this machine: in a source checkout it runs the GPU gate
(`scripts/gpu_gate.py`) in compare mode (each case is a known bug or control whose verdicts must
equal `tests/golden/gpu/`, [compat.md](compat.md)); in an installed wheel without the checkout it
falls back to `doctor --probes` plus the bundled buggy/fixed example pairs.

| Option | Meaning |
|---|---|
| (none) | The cases that need only the README install, MLX 0.32.4 in the repository's `.venv`: the public MLX bug cases, their fixed-kernel twins and the MLX controls, 25 today (more if extra bug folders are loaded via `$AIRLEAN_PRIVATE_BUGS`), in about 10 minutes on an M4 Pro. It refuses to start (exit 4) when that `.venv` has another MLX version |
| `--full` | All default GPU gate cases (55 public cases in `scripts/gpu_gate.py`; `scripts/gpu_gate.sh --include-optional` adds the 4 optional-venv cases; extra bug folders under `$AIRLEAN_PRIVATE_BUGS` add more). Most of the others need PyTorch 2.9.1 in `.venv` or the interpreters under `out/venvs/` ([benchmark.md](benchmark.md#interpreters)). A case whose interpreter is missing counts as could not run |
| `--conformance`, `--no-gpu` | Run the WGSL/MSL conformance suite (`airlean.fuzz.conformance`), optionally without GPU replay |
| `--share` | End with a block to paste into a platform report: the chip and GPU family, macOS, the Metal toolchain, the interpreters' library versions, how many cases pass, and which differ or could not run. No paths and no user names |

Like the gate, it waits before a case while the 1-minute load average is above
`$AIRLEAN_MAX_LOAD` (unset: no waiting). Exit status: 0 every case as committed, 1 a case's
verdicts differ (a finding missed or new on this machine; the lines under the case say which),
4 a case could not run.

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
[findings.md](findings.md#witness-certificates---witness-dir-airlean-verify).

### `airlean prove`

```bash
.venv/bin/airlean prove examples/prove/reduce.metal examples/prove/reduce.spec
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
[recording format](recording-format.md#validation): types, lengths within allocations,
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
| `run.py` | Replays the launch with Python 3 and PyObjC alone and checks it (below). Exit 1: reproduced; 0: not reproduced; 2: cannot run (no GPU, no PyObjC, the library does not load), the repro exit contract (`airlean/dev/repro_contract.py`) |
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

The same module has helpers for a Python session (`airlean.checks.nan`):

- `compare_modules(model, *inputs)`: "MPS differs from CPU", per layer. Each leaf module runs
  again on the CPU with the inputs it got on the device, so only the module that makes the
  difference differs. `format_rows` prints the rows with the first module that differs and its
  aten ops. Call `model.eval()` first: random layers differ by design.
- `slice_minimise(x, fails)`: the smallest window of `x` along each axis for which
  `fails(window)` still holds, for a small repro of a failing input.
- `NanWatch(model, optimizer, keep=False)`: `check(loss)` after `backward()` tests the loss,
  the gradients and the parameters with one host sync and names the tensors that are not
  finite. With `keep=True`, `before(batch)` saves the state each step, and `restore()` puts back
  the state before the failing step and returns its batch. For MLX pass the gradient tree:
  `check(loss, grads)`.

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
| `docs` | the path of `docs/findings.md` in the AIRLean checkout (the repository URL for an install without `docs/`): what the tiers mean and what to do with a finding |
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
chip, the Metal compiler, the Python version and the versions of numpy, PyObjC and llvmlite,
the options that change a result and the `AIRLEAN_*` variables (except path and housekeeping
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
time ([recording-format.md](recording-format.md)). Stage A keeps the inputs it reconstructs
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

A run with the GPU on also checks that its checks still fire (`airlean/gpu/canary.py`, kernels in
`airlean/gpu/canary.metal`). Three planted faults (device OOB write, device OOB read, and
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
([findings.md](findings.md#sentinel-guards)). Such launches count as "Apple code, GPU replay
only" in the coverage block. The others count as "not analysed: Apple code", with why stage A
did not replay them; `--live-validation` also checks them in a second run of the program. With
`--apple-air` stages B and C also run on them, and the ordering checker uses their access sets.
Their findings stay SUSPECT, whatever showed them. The flag reaches every stage and worker
through the environment variable `AIRLEAN_APPLE_AIR=1`.

### Stage D standalone (`diffexec`)

Stage D on its own, over existing recordings: `python -m airlean.gpu.diffexec rec.jsonl [--max N]
[--per-kernel N] [--chain] [--out f.jsonl]`.

### Ordering trace (`<out>.events.jsonl`)

The recorder also writes an ordering trace next to the recording, one JSON object per line
(`check` and `record` always write it; `record(..., events=False)` turns it off).
`airlean analyze`, `check` and `airlean dev suite analyze` run the inter-dispatch checker on it when it
exists; on its own:

```bash
.venv/bin/python -m airlean.hazard run.jsonl [--all] [--no-sem] [--no-gpu] [--json f.jsonl]
```

The event kinds and their fields are listed in [recording-format.md](recording-format.md).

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
  store take on disk (snapshots are stored once per distinct 64 KiB chunk, compressed). Once
  the recording reaches it, later dispatches are still recorded but without buffer data: they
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
     -- .venv/bin/python examples/mlx_oob.py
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
   airlean check --json out/results/tutorial-fixed.json -- .venv/bin/python examples/mlx_oob_fixed.py
   airlean diff out/results/tutorial.json out/results/tutorial-fixed.json
   ```
6. **Before filing upstream** ([findings.md](findings.md#confirming-a-new-finding)): reproduce on latest upstream `main` in a fresh process, include the smallest repro + `environment` block from the JSON, and state the root-cause line concisely.

## FAQ

- **Does exit 0 mean zero bugs?** No — it means no unsuppressed finding matched `--fail-on` (default `confirmed,definite`) in the analysed launches. Always inspect the [Coverage block](#coverage-block) and [usage.md#exit-codes](#exit-codes).
- **CONFIRMED vs DEFINITE vs SUSPECT?** `CONFIRMED` is directly observed on the Apple GPU and accepted by Lean; `DEFINITE` is proved by a Lean decider on exact (or taint-proved input-independent) inputs; `SUSPECT` is a lead whose preconditions for `CONFIRMED` or `DEFINITE` were not met ([findings.md](findings.md)).
- **Why does AIRLean refuse `/usr/bin/python3` or `/usr/bin/swift`?** macOS SIP strips `DYLD_INSERT_LIBRARIES` from system binaries. Use uv/Homebrew/conda Python, or build native targets first and record the compiled binary ([custom-kernels.md](custom-kernels.md#native-project-recipes)).
- **How do I record a signed `.app` bundle or hardened-runtime binary?** Pass `--resign-copy` to `airlean record` or `airlean check`: AIRLean ad-hoc re-signs a temporary copy without touching the original binary.
- **Why did GitHub Actions run with `--no-gpu`?** Free hosted macOS runners expose a paravirtual Metal device, not an Apple GPU, so the in-repo [`action.yml`](../action.yml) (`no-gpu: auto`, [docs/ci.md](ci.md)) and [`qwopqwop200/airlean-action`](https://github.com/qwopqwop200/airlean-action) fall back to stage B (`--no-gpu`). Stage A GPU checks run on bare-metal Apple Silicon.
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
| 3 | The recorded run is not trustworthy as a whole: the program exited nonzero, was killed by a signal, or hit `--timeout`; AIRLean was interrupted (Ctrl-C or SIGTERM; in stage B the findings so far are still reported, [usage.md](#program-status)); nothing was recorded (unless `--allow-empty`); none of the recorded launches was analysed (with `--no-sem`: no GPU replay of stage A completed); GPU work is known to be missing (a process that did GPU work crashed or was killed before the recorder's exit line, a child process ran without the recorder, the recorder was loaded after the program started, or the program used GPU features the recorder sees but does not record: Metal 4 render and machine-learning encoders, indirect commands it did not see encoded); a child left out on purpose by `MTLREC_CHILDREN` is named in the coverage block instead ([usage.md](#program-status)); the recorder could not write some lines, or the recording has gaps (lines lost, [recording-format.md](recording-format.md#reader-policy)); or fewer launches were fully analysed than `--require-coverage` asks for; or `--budget` was exhausted before analysis finished |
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
| `airlean init`, `air-reduce`, `env`, `osv export`, `rec info\|rotate\|pack\|unpack`, `report`, `explain`, `export`, `report-fp`, `perf`, `diagnose`, `clean`, `completion` | `0`, `2`, `4` | `0` on success (`perf`/`diagnose` are non-tiered and never exit 1); `2` usage error; `4` tool error |

Note on code `3` for coverage and Action GPU gates: `airlean diff --fail-on-coverage-drop` exits `3`
(mirroring `--require-coverage`) because dropped exact coverage means the new run cannot be trusted
at the baseline's level; the separate [`qwopqwop200/airlean-action`](https://github.com/qwopqwop200/airlean-action) with `require-gpu: "true"` outputs `exit-code=3` when only
the GPU check fails (a runner without an Apple GPU cannot provide Stage A GPU coverage), while any
non-GPU `airlean doctor` failure exits with `doctor`'s own code `4` (the in-repo [`action.yml`](../action.yml) uses `no-gpu: auto|true|false` instead of `require-gpu`).

## Environment variables

Every environment variable the `airlean` package reads (`tests/cli/test_env_doc.py` checks that
this table names them all; variables read only by scripts, tests, fuzz targets or library
builds are not listed). The `MTLREC_*` variables are read inside the recorded program, by the
recorder (`airlean/record/interpose.m`) and its Python hook. The last column says what `check`
and `record` do with a value you set: *used* (AIRLean reads it), *yours* (passed on to the
recorder as it is), *overwritten* (yours has no effect there), *not used* (other commands only).

| Variable | Meaning | Under `check` / `record` |
|---|---|---|
| `AIRLEAN_OUT` | Root of everything AIRLean writes ([Output directory](#output-directory)) | used |
| `AIRLEAN_CACHE_MAX_GB` | Size cap of the rebuildable caches under `out/cache/` in GiB (default 5, 0 = no cap) | used |
| `AIRLEAN_CACHE_MODE` | Result cache lifecycle mode: `none`, `update` (default), `replay` (read-only), `rebuild` (ignore reads, overwrite), `offline` (read-only, fail on miss), or `cleanup` (track accessed keys for mark-and-sweep GC) | used |
| `AIRLEAN_CONTENT_STORE` | Internal spill directory for `DiskBytes` snapshots shared with spawned worker processes (`analyze_dispatches()` creates a per-run temp dir) | overwritten |
| `MTLREC_GUARD` | Opt-in live host-GPU race guard mode (`1` enables `mprotect`/signal tracking on recorded shared buffers) | yours |
| `AIRLEAN_PRIVATE_BUGS` | A folder of per-bug folders loaded after optional `bugdb/` (defaults to an untracked local private bug root if present; empty for none) | used |
| `AIRLEAN_PYTEST_REEXEC` | Set by the pytest plugin in the pytest it starts again under the recorder (the session folder); not for users ([api.md](api.md)) | not used |
| `AIRLEAN_PYTEST_XDIST_DIR` | Shared per-run session directory used by the pytest plugin to coordinate xdist workers (`PYTEST_XDIST_WORKER`); not for users | not used |
| `PYTEST_XDIST_WORKER` | Set by `pytest-xdist` (`gw0`, `gw1`, ...); when set, the AIRLean pytest plugin records per worker and merges summaries at session end | not used |
| `AIRLEAN_CANDLE_BIN` | Path to a locally built `candle` Metal test/harness binary for `airlean.dev.bench`'s candle cases | not used |
| `AIRLEAN_CANDLE_BRIDGE` | Path to a local `candle` bridge binary used by `airlean.fuzz.candle_backend` | not used |
| `AIRLEAN_REPLAY_MAX_BYTES`, `AIRLEAN_REPLAY_MAX_MOVES`, `AIRLEAN_REPLAY_MAX_RELEASES`, `AIRLEAN_REPLAY_MAX_STEPS`, `AIRLEAN_REPLAY_MAX_TRACE` | Optional safety caps for `airlean-check` witness replay (bytes, phi moves, spin releases, steps, trace events) read in `airlean/engine/verify.py` | used |
| `AIRLEAN_MAX_LINE_BYTES`, `AIRLEAN_MAX_BLOB_RECORD_BYTES` | Hard DoS caps on a single recording JSONL line (default 128 MiB) and a single decompressed `.blobs` record (default 64 MiB) in `airlean/record/reader.py` | used |
| `AIRLEAN_NO_GPU` | Any non-empty value turns stage A off, as `--no-gpu` does; the coverage block says why | used |
| `AIRLEAN_NO_HOST_TABLES` | Any non-empty value disables this host GPU's measured math and fast-division reciprocal tables (`mathtab`/`rcp`); set automatically by `analyze.run_pipeline` when analysing a recording captured on a different chip or OS build | used |
| `AIRLEAN_CADICAL` | Optional path to the `cadical` SAT solver executable used by Stage C (`--symbolic`) and `airlean prove` (overrides bundled/toolchain lookup) | used |
| `AIRLEAN_PROVE_NO_CACHE` | When set to any non-empty value, disables the local untrusted LRAT proof cache (`out/cache/prove_lrat/`) for `airlean prove` (equivalent to `--no-cache`) | used |
| `AIRLEAN_OPT_SPEC_SHA256` | Optional SHA-256 hex digest pinning the effective specification of `airlean verify-opt` (overridden by `--spec-sha256`; fails closed with `spec_digest_mismatch` before Tiers 1–3 on mismatch) | not used |
| `ELAN_HOME` | Standard `elan` root directory (default `~/.elan`), consulted by `airlean/lean/exe.py` when locating `cadical` in the pinned Lean toolchain | used |
| `AIRLEAN_MEM_BUDGET_MB` | Memory budget in MiB for concurrent stage B workers (default: dynamic up to 50% of physical RAM, bounded by 75% of live available RAM, floor `min(25% physical, 2 GiB)`, fallback 8 GiB); caps worker concurrency on large-buffer launches | used |
| `NO_COLOR` | Any non-empty value disables terminal ANSI escape sequences (e.g. progress line erasure on stderr) | used |
| `GITHUB_STEP_SUMMARY` | Set by GitHub Actions: `--format github` appends a Markdown summary to this file ([Output formats](#output-formats)) | used |
| `AIRLEAN_RECORD_MAX_BYTES` | Snapshot budget of a recording in bytes (default 1 GiB, 0 = no limit), read when AIRLean starts; passed on as `MTLREC_MAX_BYTES` | used |
| `AIRLEAN_UNTRUSTED`, `AIRLEAN_UNTRUSTED_TMP` | Set by `analyze --untrusted` for its workers: the recording's `libs/` folder and the run's scratch folder. Do not set them yourself | not used |
| `AIRLEAN_APPLE_AIR` | `1`: analyse Apple code as `--apple-air` does; the command line sets it so that every stage and worker sees it | used |
| `AIRLEAN_CORPUS` | Where `airlean dev suite` and `setup --mlx-air` keep library sources (default `corpus/` of the checkout, `<out>/corpus` for an installed package) | not used |
| `AIRLEAN_GGML_SRC` | llama.cpp checkout with a Metal build in `build/` (default `<out>/build/llama.cpp-b13115`) | not used |
| `AIRLEAN_CANARY_BREAK` | `validation`: start the GPU validation canary's worker without the validation layer; `stageb`: force the Stage B evaluator canary (`airlean doctor --probes`) to fail, to test that a missed canary exits 4 | used |
| `AIRLEAN_LEANDIFF` | A folder: under pytest (`tests/conftest.py`), every launch the reference interpreter of the tests runs is also exported there as a differential test case for the Lean evaluator ([developer.md#leandiff](developer.md#differential-tests-of-the-lean-evaluator)). For AIRLean's own testing | used |
| `AIRLEAN_SYMB_DUMP` | A folder: the symbolic engine writes every solver query there as a `symbcheck` input file (`.q`) with the search's answer and time in its first line ([analyses.md#symbolic-mode](analyses.md#queries-for-lean)). For AIRLean's own testing | used |
| `AIRLEAN_VERDICT_DUMP` | A file to which every verdict-rule request (tier guards, preview gate, known-bug labels, stage A and D tiers, the lint, GPU observations) is appended as one JSON line ([lean.md](lean.md)). For AIRLean's own testing | used |
| `AIRLEAN_SEAL_LOG` | Set internally by `analyze.run_pipeline` to a per-run temporary JSONL file where Lean deciders append verdict seal records verified by `verdictcheck` (`verify_seals`) before the report is returned. Do not set it yourself | overwritten |
| `AIRLEAN_SEAL_NONCE` | Optional per-session nonce bound into verdict seal records (`Verdict/Seal.lean`) and checked by `verdictcheck` to prevent stale seal-log replay across runs | used |
| `AIRLEAN_SEAL_REQUIRE_NONCE` | When set to `1`/`true`, requires a non-empty `AIRLEAN_SEAL_NONCE` on every verdict seal session and verification (raises `ToolError` if missing) | used |
| `AIRLEAN_VENVS` | Folder of the extra interpreters (default `out/venvs` of the checkout; in a git worktree, of the main checkout) | not used |
| `AIRLEAN_HUNT_GB` | Disk budget of `airlean dev hunt` builds under `out/venvs/hunt/` in GiB (default 10) | not used |
| `AIRLEAN_GPU_LOCK` | Lock file of `airlean dev hunt` GPU jobs (default `out/venvs/hunt/gpu.lock`) | not used |
| `AIRLEAN_GPU_LOCK_HELD` | Set (by `scripts/scheduled.py`) when a parent process holds the `airlean dev hunt` GPU lock for this one: `hunt` then does not take it again ([scripts/README.md](../scripts/README.md#scheduled-runs)) | not used |
| `AIRLEAN_MAX_LOAD` | Load limit of the long runs: the benchmark, the GPU gate and `selftest`, `scripts/ledger.py`, `scripts/fp_sweep/run.py`, `scripts/airsmith_run.py`, `python -m airlean.dev.coverage`, the large-stride probes and boundary rows of the fuzzer, the llama.cpp builds of `airlean.dev.bench_hist`. Each waits before a case, run, file or build while the 1-minute load average is above it; unset or 0 (the default): no waiting. Their `--max-load L` sets it, so their child processes wait on the same limit (`airlean/engine/loadwait.py`) | not used |
| `AIRLEAN_IDLE_LOAD` | `airlean dev hunt` repeats a machine-caused GPU error once the 1-minute load is below this (default a quarter of the cores) | not used |
| `AIRLEAN_BENCH_DIR` | Working folder of `python -m airlean.dev.bench` (default `airlean-bench` in the system temporary folder) | not used |
| `AIRLEAN_BENCH_GGML_SRC` | llama.cpp checkout of the benchmark's ggml cases (default that of `AIRLEAN_GGML_SRC`) | not used |
| `AIRLEAN_BENCH_MLXMAIN`, `AIRLEAN_BENCH_MLXIRFFTFIX` | Interpreters of the benchmark's MLX main build and its patched build ([benchmark.md](benchmark.md#interpreters); default `out/venvs/<name>/bin/python`) | not used |
| `AIRLEAN_BUGS_REPO` | Local checkout path of [`qwopqwop200/AIRLean-bugs`](https://github.com/qwopqwop200/AIRLean-bugs) used by `airlean dev versions` when locating standalone `repro.py` scripts | not used |
| `AIRLEAN_REPRO_DRY` | `1`: a standalone `repro.py` exits 2 as soon as it imports `airlean/dev/repro_contract.py`, before any library (the dry run of `tests/targets/test_repro_contract.py`) | not used |
| `AIRLEAN_BENCH_T0` | Start time of a benchmark run, set by the benchmark for its case processes so that the shared ggml audit runs once per run | not used |
| `MTLREC_OUT` | Path of the recording; without it the recorder does nothing | overwritten |
| `MTLREC_SNAPSHOT` | `1`: snapshot the bound buffers' contents | overwritten (`--no-snapshot` gives `0`) |
| `MTLREC_GPU_SNAPSHOT` | `0`: no GPU-side snapshots; `2`: also copy bindings whose CPU snapshot is valid (a cross-check) | yours |
| `MTLREC_GPU_INFLIGHT` | Bytes of GPU-side snapshot staging in flight at once (default an eighth of the GPU's recommended working set, 1 to 4 GiB) | yours |
| `MTLREC_SNAPSHOT_PRIVATE` | `0`: do not snapshot private-storage buffers (copied out through a blit by default) | yours |
| `MTLREC_SNAPSHOT_MAX` | Snapshot cap per buffer in bytes (default 64 MiB; [Tips for good recordings](#tips-for-good-recordings)) | yours (`airlean dev suite record --snapshot-max` sets it) |
| `MTLREC_SNAPSHOT_WINDOW` | `0`: record nothing of a buffer over the cap instead of a window | yours |
| `MTLREC_MAX_BYTES` | Snapshot budget of the recording in bytes (0 = none) | overwritten by `AIRLEAN_RECORD_MAX_BYTES` (default 1 GiB); yours only when that is `0` |
| `MTLREC_DEDUPE_N` | Snapshot each launch signature at most N times (0: every launch) | yours; default 2 in `check` and `airlean dev suite record` |
| `MTLREC_KEEP_KERNELS` | Comma-separated kernel names or globs (`*`, `?`, `[`) whose snapshots are kept past `MTLREC_DEDUPE_N` (under `check` with dedupe active, defaults to `*gather*, *scatter*, *index*, *embed*, *topk*, *sort*, *nonzero*, *sparse*, *take*, *put*`) | yours |
| `MTLREC_BLOB_FILE` | Shared content-addressed blob store path used across processes or suite runs (`record(..., shared_blobs=PATH)`; the pytest plugin sets it under `pytest-xdist`) | yours |
| `MTLREC_BLOB_CODEC` | Compression codec for recorder blobs: `auto` (default: smallest of raw/zlib/shuffle4+zlib), `zlib`, `shuffle-zlib` / `shuffle4-zlib`, or `lz4` | yours |
| `MTLREC_BLOB_LEVEL` | zlib compression level `1..9` for recorder blobs (default `1`, or `6` for `shuffle-zlib` / `shuffle4-zlib`) | yours |
| `MTLREC_ROTATE_SIGNAL` | `0`: disable the default `SIGUSR1` segment-rotation handler (used by `airlean rec rotate` / `airlean stream`) | yours |
| `MTLREC_CHILDREN` | Which child processes get the recorder: `all` (default), `python`, `none`; a child left out is noted (`excluded`) | yours |
| `MTLREC_AFTER` | `1`: also write the bound buffers when each command buffer completes (`<out>.after.jsonl`) | overwritten (`0`) |
| `MTLREC_EVENTS` | `0`: write no ordering trace | overwritten (`1`; only `record(..., events=False)` gives `0`) |
| `MTLREC_TRACE` | `1`: print each hooked Metal call on stderr | yours |
| `MTLREC_GPU_ERROR_STATUS` | `1`: opt-in `MTLCommandBufferErrorOptionEncoderExecutionStatus` and per-dispatch signposts so failed command buffers carry `encoder_info` attributing `gpu-error` findings to their dispatch(es) (evidence only) | yours |
| `MTLREC_CENSUS` | `1`: count the program's calls of Metal methods the recorder does not hook (exit meta line `census`; [recording-format.md](recording-format.md)) | yours |
| `MTLREC_LIBDIR` | Folder for the metallibs the program loads from memory (default `libs/` next to the recording) | yours |
| `MTLREC_TORCH_EXTENTS` | `1`: the Python hook reports PyTorch's tensor extents and custom kernels' array sizes (`oob-tensor`) | overwritten (`1`) |
| `MTLREC_TORCH_MODE` | `0`: the Python hook does not run PyTorch ops under its dispatch mode ([`airlean record`](#airlean-record--airlean-analyze)): no extents and no Python lines for aten ops | yours (`--no-torch-mode` gives `0`) |
| `MTLREC_CPU_CHECK` | `0`: disable the bounded op-level CPU cross-check inside PyTorch's dispatch mode (default `1` when the mode is active; promotes to `CONFIRMED` only via Lean's `fuzzcheck` + `verdictcheck` fuzz gate) | yours |
| `DYLD_INSERT_LIBRARIES` | The recorder dylib; the recorder checks that it was loaded at launch through it | overwritten |
| `PATH` | The recorder looks up the program a `posix_spawnp` child runs, to name it in its notes | yours |
| `PYTHONPATH` | `record` puts the Python hook in front of it; the ordering canary and `repro` put the repository in front | extended |
| `PYTEST_CURRENT_TEST` | Set by pytest: a tier-guard violation then raises instead of becoming SUSPECT `internal-invariant`, and a Lean refutation of a stage B finding raises `airlean.lean.exe.Mismatch` instead of being a tool failure (exit 4); `AIRLEAN_LEANDIFF` names the test a case came from | not used |

## Output directory

Everything goes under one root: `out/` in a source checkout (also when AIRLean runs from
another folder), `~/.cache/airlean` for a regular install, or `$AIRLEAN_OUT`.

| Folder | Contents | Size / lifetime |
|---|---|---|
| `out/recordings/` | raw recordings (`check/` kept when there are findings, `--keep`, an interrupt, or an analysis error; `env/`, `suite/<lib>/`, `regress/<lib>/`, `fuzzsan/`, `upstream/`; `api/` and `pytest/` while a piece or a test is analysed) | large (GBs), disposable: re-record at will |
| `out/cache/` | `air/mlx-<version>/ll` (compiled MLX AIR), `record/` (recorder dylib), `gpu/` (assembled metallibs), `compile/`, `jit/`, `metallib_ll/`, `air_index/`, `linked/`, `dylib/`, `kernel_metallib/`, `results/` (result cache), `prove_lrat/` (untrusted LRAT proof cache), `coverage/`, `journals/` (`analyze --resume` journals), `rcp/` and `mathtab/` (the GPU's fast-division and math tables) | rebuildable; capped (below) |
| `out/results/` | findings JSONL, reports, `check/` auto-saved JSONs, fuzzer summaries and repro scripts, regression results, `hunt/` reports, `fp-reports/`, `gputrace/`, and repro bundles (`bundles/`) | small; keep |
| `out/venvs/` | extra interpreters with other library versions; `hunt/`: `airlean dev hunt` builds. A git worktree uses the main checkout's (`$AIRLEAN_VENVS`) | never touched by `clean`; `hunt/` is capped by `$AIRLEAN_HUNT_GB` |
| `out/build/` | library builds: `mlx-main`, `llama.cpp-b13115` (`$AIRLEAN_GGML_SRC`; build commands in `airlean/targets/ggml.py`) | a few hundred MB each; never touched by `clean` |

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
