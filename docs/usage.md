# Usage

Most users need only [Install](#install) and [Checking a program](#checking-a-program). The rest is reference.

- [Install](#install) and [2-minute walkthrough](#2-minute-walkthrough)
- [Checking a program](#checking-a-program): `check`, output & coverage, `record`/`analyze`, `env`, notebooks
- [Checking standalone kernels](#checking-standalone-kernels): `kernel`, `prove`
- [In CI](#in-ci): config, suppressions, PR mode, `diff`, `osv`, `diagnose`, `merge`, `stream`, [Output formats](#output-formats), [GitHub Action](#github-action)
- [Command reference](#command-reference): `setup`, `doctor`, `demo`, `selftest`, `verify`, `explain`, `export`, `report-fp`, `rec`, `nan-origin`, `perf`, Wave 1-9 and utility commands
- [How the analysis runs](#how-the-analysis-runs): [Recording lifecycle](#recording-lifecycle), [Time controls](#time-controls), [Launch filters](#launch-filters), findings JSON, cache, memory, canaries, Apple code
- [Python API and pytest plugin](#python-api-and-pytest-plugin): `airlean.check`/`capture`/`client`, [C recorder exports](#the-recorders-exported-functions), [pytest plugin](#pytest-plugin)
- [Recipes and IDE integration](#recipes-and-ide-integration): MLX, PyTorch MPS, llama.cpp, [Native project recipes](#native-project-recipes), Xcode
- [Exit codes](#exit-codes), [Environment variables](#environment-variables), [Output directory](#output-directory), [Troubleshooting](#troubleshooting)
- [Developer workflow](developer.md): test suites, audits, releasing

| Stage | What it runs | Flag to control |
|---|---|---|
| Stage A | Replays recorded launches on the Apple GPU under Metal shader validation and repeated-run checks | `--no-gpu`, `--repeats N` |
| Stage B | Evaluates compiled AIR in Lean 4 (`leaneval`, shown in progress as "the interpreter") | `--no-sem`, `--sem-time-limit S` |
| Stage C | Symbolic all-threads check (`leaneval --symb` / `symbcheck`) on partial Stage B launches | `--symbolic` |
| Stage D | Compares GPU output (`lean/ffi/metal_host.m`) against `leaneval` on exact-input launches | `--diffexec`, `--no-diffexec` |
| Inter-dispatch | Checks GPU operation ordering across launches (`hazardcheck` / `hazardextcmd`) | `--no-hazard` |

## Install

Install the prebuilt macOS arm64 wheel ([README quick start](../README.md#quick-start)) or install from a source checkout:

```bash
uv venv --python 3.12 .venv
uv pip install --python .venv/bin/python -e ".[test]"   # or `-e .` without AIRLean's own tests
.venv/bin/airlean setup --lean
```

Requirements:
- Apple Silicon Mac running macOS 15+ with Xcode and the Metal toolchain (`xcrun metal --version`; on Xcode 26+, run `xcodebuild -downloadComponent MetalToolchain` if missing).
- Non-system Python (uv, Homebrew, or conda). macOS SIP strips `DYLD_INSERT_LIBRARIES` from `/usr/bin/python3` and binaries under `/usr/bin/`, `/bin/`, `/sbin/`, `/usr/sbin/`, `/usr/libexec/`, `/System/`, `/Library/Developer/CommandLineTools/`, as well as hardened-runtime binaries. `check` and `record` reject SIP interpreters with exit `2`.
- Install target workloads (`mlx`, `torch`) into the same venv. `python -m airlean ...` is identical to `airlean ...`. Report `airlean --version` (or `airlean.__version__`) in issues.

Lean binaries decide every verdict (`airlean-bin` dispatches all 22 production subcommands in `airlean.lean.PROD_SUBCMDS`, including `cli`, `nativecli`, `wavecheck` with 57 Wave 1-9 ops, and 6 Core Engine subcommands with 61 ops; `airlean-test` dispatches 13 test drivers including `native-suite`).

| Install type | Lean binaries | Output root | Notes |
|---|---|---|---|
| macOS arm64 wheel | Bundled stripped `airlean-bin` (~31.3 MB) + shims + CaDiCaL; verified by SHA-256 stamps (no elan needed) | `~/Library/Caches/airlean` | `setup --lean` verifies the bundled binary |
| Source checkout | Built via `airlean setup --lean` (needs elan; ~1.5 GB in `lean/.lake`) | `out/` | Re-run `airlean setup --lean` after `lean/` changes; stale or missing binaries exit `4` |
| Other wheel / sdist | None | `~/Library/Caches/airlean` | Every analysis exits `4` |

## 2-minute walkthrough

For a zero-dependency native check (no MLX or PyTorch needed), run `airlean demo`: it executes the built-in Lean 4 buggy/fixed pair (`airlean_demo_buggy` proves `DEFINITE oob-write`, `airlean_demo_fixed` reports `0 findings`) and exits `0`.

End-to-end check, explanation, fix, and verification on [docs/examples/demo.py](examples/demo.py):

```bash
# 1. Check the buggy kernel (.py auto-wraps with active non-SIP Python; exit 1)
airlean check --out out/recordings/walkthrough.jsonl --keep docs/examples/demo.py mlx-oob
# [CONFIRMED] oob-read in custom_kernel_diff_float_float ... GPU shader validation: invalid load at offset 16384 [seq 1, id <FP>]
# [DEFINITE]  oob-read in custom_kernel_diff_float_float ... thread (255, 0, 0) of threadgroup (15, 0, 0): read of 4 bytes at offset 16384 ...

# 2. Inspect witness thread trace and test an advisory bounds guard in Stage B
airlean explain out/recordings/walkthrough.jsonl --seq 1 --patch

# 3. After adding `if (i + 1 >= inp_shape[0]) return;` and sizing output to 4095 (demo.py mlx-oob-fixed), re-check (exit 0)
airlean check docs/examples/demo.py mlx-oob-fixed
# coverage: 2 launches recorded / every threadgroup analysed with exact inputs: 2 / no findings in 2 of 2 launches
```

Full finding-to-report pipeline (certificates, standalone repro bundle, redacted pack, HTML report, baseline diff):

```bash
airlean check --out out/recordings/bug.jsonl --keep --witness out/results/bug-certs --json out/results/bug.json docs/examples/demo.py mlx-oob
airlean verify out/results/bug-certs/*.json
airlean export out/recordings/bug.jsonl --fingerprint <FP> --out out/results/bug-bundle && .venv/bin/python out/results/bug-bundle/run.py
airlean rec pack out/recordings/bug.jsonl --out out/results/bug.pack.tar.gz --redact-weights
airlean report out/results/bug.json --format html:out/results/bug.html
airlean check --json out/results/fixed.json docs/examples/demo.py mlx-oob-fixed && airlean diff out/results/bug.json out/results/fixed.json
```

Before filing upstream ([analyses.md](analyses.md#confirming-a-new-finding)), reproduce on upstream `main` in a fresh process and include the minimal repro plus the `environment` block from `--json`.

## Checking a program

### `airlean check`

Record a program and analyse it in one command:

```bash
airlean check script.py arg1
airlean check -- .venv/bin/python script.py arg1
airlean check -c "import mlx.core as mx; mx.eval(mx.softmax(mx.ones((4, 4096)), axis=-1))"
airlean check --out run.jsonl --keep --report report.md -- .venv/bin/python script.py
```

When the command starts with a `.py` file, AIRLean prepends `sys.executable`. Pass `-- /path/to/bin ...` to specify an interpreter or native binary. Missing/unreadable `.py` files, non-executable scripts without an interpreter, unknown commands, and SIP/hardened-runtime executables exit `2`.

Options for `check` and `analyze` (`analyse` is an alias for `analyze`):

| Option | Scope | Meaning |
|---|---|---|
| `--out REC.jsonl`, `--keep` | `check` | Recording path (default `out/recordings/check/<prog>-<time>-<pid>/`); `--keep` preserves recording on 0 findings (kept automatically on findings/errors/interrupts; `--live-validation` secondary file still deleted without `--keep`) |
| `-c`/`--code CODE`, `-q`/`--quiet` | `check`, `record` | Run Python snippet instead of a command; `-q` hides program stdout/stderr |
| `--timeout S` | `check`, `record` | Stop program after `S` seconds (SIGTERM, then SIGKILL 5 s later) and analyse what was recorded; exit `3` unless fail-on findings give `1` |
| `--resign-copy`, `--no-torch-mode` | `check`, `record` | Copy and ad-hoc re-sign a hardened-runtime binary or `.app` bundle; `--no-torch-mode` disables PyTorch `TorchDispatchMode` (aten loses extents/Python lines; `compile_shader` keeps both) |
| `--live-validation` | `check` | Second pass under Metal shader and API validation (checks non-replayable MPS/MPSGraph/Core ML launches; preview) |
| `--allow-empty` | both, `record` | Exit `0` instead of `3` when 0 launches were recorded |
| `--no-gpu`, `--repeats N` | both | Skip Stage A; or set identical GPU replays for nondeterminism (default `3`, `0` = off) |
| `--no-sem`, `--workers N` | both | Skip Stage B; or set parallel worker processes for Stage B and hazard access sets (default `8`; pool restarts once on crash, second crash exits `4`) |
| `--sem-time-limit S`, `--budget DURATION` | both | Per-signature Stage B/hazard limit (default `60` s, `10` s with `--quick`); whole-run wall-clock budget (`30s`, `1m30s`, `10m`, `1h`) with risk-ordered Stage B (`not analysed: budget`, exit `3` unless findings give `1`) |
| `--threadgroups all\|auto`, `--max-per-kernel N`, `--quick` | both | `all` vs sampled `auto` (default `all` for `your kernel`, `auto` else); cap signatures per kernel/code (default all, `2` with `--quick`); `--quick` sets `--sem-time-limit 10 --max-per-kernel 2` and disables default Stage D sample |
| `--symbolic`, `--no-hazard`, `--triage` | both | Run Stage C (`leaneval --symb` / `symbcheck`, [analyses.md](analyses.md#symbolic-execution-stage-c)); skip inter-dispatch checks; GPU-replay OOB `SUSPECT` findings ([analyses.md](analyses.md#suspect-auto-triage---triage)) |
| `--diffexec`, `--no-diffexec`, `--diffexec-max N`, `--diffexec-time-limit S` | both | Stage D (`metal_host.m` vs `leaneval`, `gpu-interp-mismatch`; default runs 4-launch / 15 s sample unless `--no-diffexec` or `--quick`; `--diffexec` checks up to `N` launches, default `50`, `60` s each) |
| `--apple-air`, `--target-profile SLUG` | both | Evaluate `/System/` Apple code (`SUSPECT`); check cross-GPU portability via `wavecheck portability_check` against a profile slug or `all` |
| `--kernel GLOB`, `--skip-kernel GLOB`, `--after-mark LABEL`, `--before-mark LABEL` | both | Repeatable glob filters and `mtlrec_mark(LABEL)` window filters ([Launch filters](#launch-filters)) |
| `--preview`, `--all`, `--fail-on TIERS` | both | Allow preview checkers above `SUSPECT` ([analyses.md](analyses.md#preview-gate)); print `SUSPECT` findings; comma-separated failing tiers (default `confirmed,definite`) |
| `--report FILE.md`, `--json [FILE]`, `--format FMT[:FILE]` | both | Markdown report; schema-v1 JSON (`--json`/`--json -` to stdout, other output to stderr); repeatable formats (`sarif`, `junit`, `github`, `suppress`, `markdown`, `html`, `xcode`; [Output formats](#output-formats)) |
| `--suppress FILE`, `--witness DIR`, `--no-cache` | both | Suppression TOML (default `.airlean-suppress.toml`); write `DEFINITE` witness certificates to `DIR`; bypass [result cache](#result-cache-memory-and-canaries) |
| `--changed-since REF`, `--new-since REF` | both | Baseline comparison for [PR mode](#pr-mode-and-airlean-diff) |
| `--require-coverage FRACTION`, `--strict-complete`, `--compare-assumptions FILE.json` | both | Exit `3` if exact full coverage `N/M < FRACTION`; exit `3` if any active stage is `incomplete`/`not_run` (also `kernel`); compare trust-assumption footprints against `FILE.json` (also `kernel`) |
| `--config FILE`, `--no-config`, `--debug` | all / config cmds | Explicit TOML config or disable auto-discovery (`check`/`analyze`/`kernel`/`stream`); `--debug` prints full traceback on all commands |
| `--precision`, `--perf`, `--diagnostics` | `analyze` | Shadow-precision search (up to 50 launches, 60 s each, `SUSPECT precision-loss`); non-tiered perf or diagnostics channel |
| `--resume [JOURNAL.jsonl]`, `--shard K/N` | `analyze` | Incremental per-launch checkpoint/resume journal; deterministic 1-based shard `K` of `N` for `airlean merge` |
| `--untrusted`, `--allow-gpu` | `analyze` | Validate and sandbox untrusted recordings (`--allow-gpu` opts back into Stage A) |

### Reading the output

Each run prints grouped findings, then the coverage block, then a summary line. Tier semantics are in [analyses.md](analyses.md#tiers).

#### Finding entries

Findings sharing a root cause print as one entry ([analyses.md](analyses.md#grouping)): the lead finding, a count and locations of sibling findings, an optional `known bug:` label, remediation advice, and a follow-up `airlean explain` command (`--report` groups identically; `--json` keeps every finding).

```text
[SUSPECT] barrier-divergence in rader_fft_mem_256_float2_float2 [library mlx 0.32.4] (AIR line 1077) thread (0, 0, 0) of threadgroup (0, 0, 0) and thread (0, 5, 0): 6 thread(s) of threadgroup (0, 0, 0) returned before the threadgroup barrier at line 1077 ... [seq 3, id 1a2b3c4d5e6f7890]
  15 findings with the same witness threads: AIR lines 245, 282, 316, 925, 1077, 1715, 1923, 3213, and 7 more
  what to do: check first that it is real (why it is SUSPECT: docs/analyses.md); then let every thread of the threadgroup reach the same barriers: no early return or per-thread branch around a barrier
  next: airlean explain run.jsonl --fingerprint 1a2b3c4d5e6f7890
```

Location details:
- Witness threads are formatted as `thread (tx, ty, tz) of threadgroup (gx, gy, gz)`. Threadgroup variables use source names (`'tile'`), not mangled symbols.
- Runtime-compiled kernels map AIR lines back to source via a `-gline-tables-only` recompile (used only if code is identical): `(prog.py:5, AIR line 12)` when kernel text appears once verbatim in the Python file, else `(line N of the recorded source, AIR line M)` (`src` in `--json`).
- GPU validation findings map the innermost GPU stack frame (`details.gpu_frame`) when unique; shipped metallibs without debug info omit source lines.
- Paths under cwd are printed relative and paths under `$HOME` start with `~`. `not_analysed` reasons are capped at 6 lines / 600 chars.

#### Owner labels

Printed in brackets after the kernel name and stored in `details.owner` (informational only; never affects tiers):

| Label | Meaning |
|---|---|
| `library NAME VERSION` | Metallib inside `site-packages`/`dist-packages`, or loaded in memory by one (version from `.dist-info`, else `library PATH`), or PyTorch aten kernels |
| `generated code (MLX JIT)`, `generated code (torch.compile)` | Runtime-generated source from MLX or Inductor |
| `your kernel` | Standalone `.metal` / `.metallib` checked with `airlean kernel` |
| `your kernel (mx.fast.metal_kernel)` | MLX custom kernel (`custom_kernel_*`) |
| `metallib PATH` | External metallib file outside Python packages and `/System/` (e.g., llama.cpp `default.metallib`) |
| `Apple framework (...)` | Code under `/System/` ([Apple code, Metal 4, and textures](#apple-code-metal-4-and-textures)) |
| `runtime-compiled source` | Other runtime-compiled source (`torch.mps.compile_shader`, library source) |
| `library loaded from memory (owner not recorded)` | In-memory metallib not owned by a Python package (e.g., tinygrad) |
| `unknown` | Unattributed library kind or source |

#### Python call sites

Findings from Python workloads include `details.python` and a `python:` line (never affects tiers; omitted if two threads launched concurrently):
- PyTorch: innermost user call site outside PyTorch/stdlib, aten op name, and innermost `nn.Module` path (`aten.native_group_norm.default in Net.gn`).
- MLX: lazy evaluation site (`mx.eval`, `mx.async_eval`, `mx.synchronize`, `mx.save*`, `array.item`, `array.tolist`, `array.__array__`, `array.__dlpack__`); construction sites are not recorded.

#### Coverage block

Computed by Lean `coveragecheck` ([lean.md](lean.md#what-lean-decides)) so every recorded launch appears on exactly one line, and `N` in `no findings in N of M launches` counts only exact-input full-grid launches (AIRLean never prints "clean"):

```text
coverage: 10 launches recorded
  every threadgroup analysed with exact inputs: 4
  part of the threadgroups: 1 (conv 4 of 151); --symbolic attempts all-threads checking ...
  cut by the time or step limit: 1 (mm 6 of 8); --sem-time-limit S raises the limit ...
  every threadgroup, generated inputs: 1; raise AIRLEAN_RECORD_MAX_BYTES or drop --no-snapshot for exact inputs
  same kernel, shape and arguments as an analysed launch, its data not checked: 2; MTLREC_DEDUPE_N=0 snapshots every launch
  not analysed: Apple code 1; check --live-validation checks it in a second run, --apple-air evaluates it (findings stay SUSPECT)
  not analysed: unsupported construct 1; see not_analysed in --json for the construct per kernel
  inter-dispatch: checked
  GPU validation: ran; self-check passed
no findings in 4 of 10 launches
```

Line meanings:
- `part of the threadgroups`: Stage B sampled the grid (`k of n`).
- `cut by the time or step limit`: hit `--sem-time-limit` (including buffer setup, `0` TGs) or the 2,000,000-instruction per-thread cap (`nonterminating`).
- `every threadgroup, generated inputs`: all TGs ran, but missing/inexact input bytes were generated.
- `same kernel, shape and arguments`: duplicate launch signature (same kernel, code, shape, scalar args; buffer data not re-checked).
- `results served by the result cache`: loaded from `out/cache/results/` (`--no-cache` forces re-analysis).
- `Apple code, GPU replay only`: `/System/` kernel replayed in Stage A with exact inputs, validation, and sentinel guards.
- `not analysed`: broken out by reason: `Apple code`, `tensor ops (OOB not checked)` (GPU validation does not catch Metal tensor-op OOB and `--triage` never dismisses them), `unsupported construct`, `buffer too large` (> 1 GiB working set, `SemOptions.max_buffer_bytes`), `no AIR`, `interpreter error`, `interrupted`, `budget`, `code unchanged since the baseline`, `interpreter off (--no-sem)`, `filtered`.
- `GPU replay failed`: Stage A replay failed or timed out (`coverage.replay_failed` in `--json`).
- `inter-dispatch`, `GPU validation`, `recording`, `recorder`: checker status, canary self-check, missing/corrupt segments, and intentional recorder exclusions (`MTLREC_CHILDREN`, `MTLREC_DEDUPE_N`, snapshot budget exhaustion, mutated-before-commit snapshots).

#### Program status

The recorded program runs in its own process group; stdout/stderr stream live (`-q` hides them; last 64 KiB of stderr retained, last 10 lines shown on failure). Stage B prints progress on stderr. `SIGINT`/`SIGTERM` stops the process group (SIGTERM, then SIGKILL 5 s later; immediate on second Ctrl-C) and exits `3` while preserving the recording. An interrupt during Stage B still prints completed findings (exiting `1` if any match `--fail-on`, else `3`).

`MTLREC_CHILDREN` controls which child processes inherit the recorder: `all` (default), `python` (executables starting with `python`), or `none`. Excluded children appear in a `recorder:` line without making the run untrustworthy.

Untrustworthy run causes (exit `3`, unless a fail-on finding exits `1`):
- Program exited nonzero, was killed by a signal, or hit `--timeout`.
- Zero launches recorded (unless `--allow-empty`) or zero launches analysed (with `--no-sem`, zero completed Stage A replays).
- Potentially missing GPU work: a GPU process ended without an exit line (note: `exec`, `os._exit`, and clean `SIGTERM` with no open GPU work end cleanly), a child ran via a SIP launcher (`/bin/sh`, `shell=True`, `os.system`, `/usr/bin/env`) or stripped `DYLD_INSERT_LIBRARIES`/`MTLREC_OUT`, the recorder was loaded late via `dlopen`, or unrecorded GPU features were used (Metal 4 render/ML encoders, unrecorded ICBs).
- Recording write failures or gaps, `--require-coverage` not met, or `--budget` exhausted.

### `airlean record` and `airlean analyze`

Record once and analyse repeatedly or on another machine:

```bash
airlean record run.jsonl script.py
airlean record --out run.jsonl --timeout 60 --resign-copy -- .venv/bin/python script.py
airlean analyze run.jsonl --report report.md --resume
```

`record` accepts positional `OUT.jsonl` or `--out OUT.jsonl`, plus `-q`, `-c`, `--timeout`, `--allow-empty`, `--no-snapshot`, `--no-torch-mode`, and `--resign-copy`. `record` exits `0`, `2`, `3` (program failed, timed out, empty without `--allow-empty`, or gaps), or `4`. From Python, `airlean.recorder.record()` captures stdout/stderr (`last_stdout`, `last_stderr`, `last_status`; pass `tee=True` to stream) and raises `RecorderError` on timeout unless `partial=True`.

Hardened runtime and `.app` bundles (`--resign-copy`): copies the binary or enclosing `.app` bundle (resolving `CFBundleExecutable`) into a private temp directory, ad-hoc re-signs the copy (`codesign --force --sign -`, with `--deep` for `.app`) without hardened runtime, records the copy, and deletes it on exit. The original binary is never modified. SIP system binaries are still refused.

Recording integrity rules ([architecture.md](architecture.md#recording-format-v25)):
- Snapshots are exact only when verified unmodified ([snapshot validity](architecture.md#snapshot-validity)); findings depending on inexact snapshots stay `SUSPECT`.
- Write failures (`write-failed` note) and missing sequence lines cause exit `3`; no ordering verdict crosses a gap.
- Path-loaded metallibs are hashed into the manifest; a modified file (e.g., after `pip install -U`) exits `4`, and newer major formats or unknown required features exit `4`.

Interval recording for long-running servers (`airlean rec rotate`): sending `SIGUSR1` (or running `airlean rec rotate PID`) runs `mtlrec_rotate` on a GCD queue, writing an `exit` line to the current segment and switching to `BASE.seg1.jsonl`, `BASE.seg2.jsonl`, ... (or `--to NEXT.jsonl`). Set `MTLREC_ROTATE_SIGNAL=0` if the server handles `SIGUSR1`.

```bash
eval "$(airlean env --out out/recordings/server.jsonl)"
llama-server -m model.gguf --port 8080 &
PID=$!
airlean rec rotate "$PID" --recording out/recordings/server.jsonl --to out/recordings/req1.jsonl
# send request...
airlean rec rotate "$PID" --recording out/recordings/server.jsonl --to out/recordings/idle.jsonl
airlean analyze out/recordings/req1.jsonl
```

Portable redacted archives (`airlean rec pack` / `unpack`): bundles the recording and non-system metallibs into `.tar.gz`, stripping host paths, `argv`, `cwd`, and call-site prefixes (`--redact-weights` strips buffers `>= --weight-min-bytes`, default `65536`, marking them inexact; default `--out` is `REC.jsonl.pack.tar.gz`). `env.gpu_family` and OS metadata are preserved so chip-specific rules cap at `SUSPECT` when analysed on a different GPU family.

```bash
airlean rec pack out/recordings/run.jsonl --out run.pack.tar.gz --redact-weights
airlean rec unpack run.pack.tar.gz --out /tmp/unpacked
airlean analyze --untrusted /tmp/unpacked/recording.jsonl
```

PyTorch dispatch mode (`airlean/pyhook/`): `record` prepends the self-contained `airlean/pyhook/` directory to `PYTHONPATH` (no `airlean` import; `torch.compile` still works) to capture PyTorch tensor extents (`oob-tensor`) and `mx.fast.metal_kernel` / `torch.mps.compile_shader` array bounds. Because an active `TorchDispatchMode` routes some composite PyTorch ops through tensor-subclass paths that can alter numerical results, pass `--no-torch-mode` (or `MTLREC_TORCH_MODE=0`) if a PyTorch program behaves differently under recording (aten ops lose extents and Python lines; `compile_shader` keeps both). `record(..., extents=False)` disables the hook entirely.

### `airlean env` and notebooks

Print shell `export` lines to record programs directly (always use a subshell so the recorder does not attach to unrelated commands):

```bash
( eval "$(airlean env --out run.jsonl)"; .venv/bin/python my_script.py )
airlean analyze run.jsonl
```

Jupyter kernels cannot load the recorder after startup. Write the cell to a file and run `check` in a fresh process:

```python
%%writefile cell.py
import mlx.core as mx
mx.eval(mx.softmax(mx.ones((4, 4096)), axis=-1))
```

```python
import sys
!airlean check -q -- {sys.executable} cell.py
```

## Checking standalone kernels

### `airlean kernel`

Check a single `.metal` source file or compiled `.metallib` without a host program:

```bash
airlean kernel docs/examples/add.metal --kernel add_u32 --grid 256 --threadgroup 64 \
  --buf a=256:uint32:arange --buf b=256:uint32:1 --buf out=256:uint32:0 --buf n=1:uint32:256
airlean kernel shader.metal --auto --tg-sweep --abi-schema host_abi.h
airlean kernel --spec launch.json --watch
```

| Option | Meaning |
|---|---|
| `--kernel NAME` | Kernel entry point name |
| `--grid X[,Y,Z]`, `--threadgroup X[,Y,Z]` | Grid (`4096`, `64,64`, `64x64`) and threadgroup dimensions |
| `--dispatch-kind threads\|threadgroups` | Whether `--grid` counts threads (default) or threadgroups |
| `--buf NAME=SHAPE:DTYPE[:FILL]` | Bind buffer by source name or `[[buffer(i)]]` index (repeatable). DTYPE: `float32`, `float16`, `bfloat16`, `int8..int64`, `uint8..uint64`, `bool`. FILL: constant (default `0`), `arange`, `rand`, or `NAME=FILE.npy`. Scalars use `1:dtype:val` |
| `--fc INDEX=TYPE:VALUE` | Function constant binding, e.g. `0=bool:false` (repeatable) |
| `--tgmem INDEX=BYTES` | Threadgroup memory binding in bytes (repeatable) |
| `--tex INDEX=WxH[xD][:FMT[:TYPE]]` | Texture binding (repeatable; `buffer_1d` requires `--no-gpu`; samplers auto-bind inexact) |
| `--auto` | Synthesize grid, threadgroup, and buffers from `AirInfo` ABI metadata |
| `--abi-schema FILE` | Check host struct ABI layout (`.json` or C/C++ header) via `wavecheck abi_layout` |
| `--tg-sweep` | Sweep legal threadgroup sizes `{1, 7, 16, 32, 64, 256, 1024}` in Stage B |
| `--spec LAUNCH.json` | Reusable JSON launch spec ([schema/kernel-spec-v1.json](schema/kernel-spec-v1.json)) |
| `--batch SPECS.jsonl`, `--findings-v1` | Check a JSONL stream of launch specs (default 30 s time limit, JSON on stdout; `--findings-v1` emits standard schema-v1 JSON) |
| `--list-kernels` | List compute kernels (`.metallib`) or shader entry points (`.metal`) and argument slots |
| `-I DIR`, `-D NAME[=VAL]` | Include search dir and preprocessor macro (repeatable) |
| `--std VER`, `--math-mode safe\|relaxed\|fast`, `--fp32-math fast\|precise`, `--compile-flag FLAG` | Metal compiler options (default math mode `fast`) |
| `--compile-commands FILE\|DIR`, `--xcconfig FILE` | Import compile flags from `compile_commands.json` (auto-discovered upward) or Xcode `.xcconfig` |
| `--msl-matrix` | Compile-only matrix across MSL standards (`--matrix-stds`, `--matrix-fast-math`, `--matrix-verify`, `--matrix-lean-parse`; exits `0` or `1`) |
| `--watch`, `--watch-interval SEC`, `--watch-include PATH` | Re-run on save of `.metal`, quoted `#include` headers, `--spec`, or extra paths (default `0.5` s; dir cap 2,000 non-hidden files); prints `+`/`-` diff after first run |

Single-kernel mode also accepts the standard analysis, time, coverage, and output flags (`--no-gpu`, `--no-sem`, `--repeats`, `--workers`, `--sem-time-limit`, `--budget`, `--quick`, `--preview`, `--json`, `--report`, `--format`, `--fail-on`, `--suppress`, `--witness`, `--strict-complete`, `--compare-assumptions`).

Common findings in custom kernels:

| Kind | Typical cause | Fix |
|---|---|---|
| `oob-read`, `oob-write` (device) | Grid exceeds element count (partial tail TG or `i + 1` neighbour) | Size grid to output and guard tail threads |
| `oob-read`, `oob-write` (TG/local) | Threadgroup array sized for a smaller TG than launched | Size array to TG or clamp index |
| `oob-tensor` | Read past an array inside a larger pooled MTLBuffer | Bound by logical tensor shape, not allocation |
| `race` | Missing barrier between threadgroup writes and reads | Add `threadgroup_barrier(mem_flags::mem_threadgroup)` |
| `uninit-read` | Reading threadgroup slots unwritten in partial TGs | Initialize every slot read before the barrier |
| `barrier-divergence` | Early `return` or per-thread branch skipping a barrier | Make all threads in the TG reach the same barriers |

### `airlean prove`

Formally prove a kernel meets a specification for all inputs and thread schedules (exit `0` `PROVED`, `1` `REFUTED`, `3` `UNKNOWN` / resource limit) using Lean `proveCheck` + CaDiCaL ([analyses.md](analyses.md#prove-mode-airlean-prove)):

```bash
airlean prove docs/examples/add.metal docs/examples/add.spec --conflicts 50000 --json
```

[docs/examples/add.spec](examples/add.spec) for [docs/examples/add.metal](examples/add.metal):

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

Key options: `-D/--define`, `--fc`, `--jobs N` (parallel sliced workers), `--slice` / `--no-slice`, `--no-cache` (disable LRAT cache), `--cert DIR` / `--check-cert DIR`, `--gpu` (replay counterexample on GPU), `--timeout S` (default `60`), `--conflicts N`, `--only PATTERN` (inspect slices; returns `"partial"`, exit `3`), `--max-unroll K`, `--equiv FILE2.metal`, `--equiv-tier bit-exact|ideal-real`, `--kernel2 NAME`, `--uncompared NAME`, `--samples N` (default `16`), `--seed N`, `--json [FILE]`.

## In CI

### Configuration

`check`, `analyze`, `kernel`, and `stream` auto-discover `.airlean.toml`, `airlean.toml`, or `[tool.airlean]` in `pyproject.toml` walking upward from cwd (override with `--config FILE` or `--no-config`). Per-command sub-tables (`[check]`, `[analyze]`, `[kernel]`, `[stream]`) are supported. CLI flags override config values; repeatable CLI flags replace config lists. Active settings print to stderr.

```toml
[tool.airlean]
fail-on = "confirmed,definite"
kernel = ["softmax*", "custom_kernel_*"]
skip-kernel = ["copy*"]
format = ["sarif:out/airlean.sarif"]
suppress = ".airlean-suppress.toml"
quick = true
timeout = 600
```

Keys are long option names without `--` (booleans take `true`/`false`; `resume` takes a journal path string). Disallowed in config: `code`, `out`, `json`, `report`, `help`, `debug`, `config`, `no-config`. Unknown keys or bad values exit `2`.

### Suppression file

Read from `--suppress FILE` or `.airlean-suppress.toml` in cwd. Suppressed findings remain visible in text (separate block), JSON (`details.suppressed`), SARIF (`external` suppression), and JUnit (skipped), are omitted from `xcode`, `suppress`, and `github` inline annotations, and never trigger exit `1`.

```toml
[[suppress]]
kind = "race"
kernel = "gemm_.*"                # full-match regex
library = "mlx"                   # optional, paired with versions
versions = ">=0.32, <0.33"        # comma-separated >=, <=, >, <, ==, !=
reason = "benign: identical values written (mlx issue 1234)"

[[suppress]]
fingerprint = "3f9c1e0a5b7d2c44"  # 16-hex fingerprint from --json
expires = "2027-06-01"            # optional YYYY-MM-DD; expired rules warn and stop matching
reason = "padded read; see kernels/pad.md"
```

Every rule requires `reason` plus either `fingerprint` or both `kind` and `kernel`. Active rules matching 0 findings emit a staleness warning. Generate draft rules with `airlean report FINDINGS.json --format suppress`.

### PR mode and `airlean diff`

Compare against a baseline `REF` (a `--json` path, an auto-saved `out/results/check/*.json`, or a clean git commit with a saved run in cwd for the same program):

```bash
airlean check --json main.json -- python model.py
airlean check --changed-since main.json --new-since main.json -- python model.py
```

- `--new-since REF`: suppresses findings present in `REF` at the same or stronger tier (stronger tier moves remain new).
- `--changed-since REF`: skips kernels whose name and code hash match `REF` (`not analysed: code unchanged since the baseline`). Keep full runs on `main` because unchanged kernels can still fail on new inputs.

Compare two saved findings JSONs directly with `airlean diff`:

```bash
airlean diff main.json pr.json --json diff.json --markdown pr-diff.md --fail-on-coverage-drop
```

Flags: `--fail-on TIERS` (default `confirmed,definite`), `--fail-on-coverage-drop` (exit `3` on lower `full / (launches - unchanged)` ratio, new gaps, or `crashed`), `--include-suppressed`, `--format text|markdown`, `--markdown FILE`, `--max-baseline-age DAYS` (default `30`, `0` = off), `--json [FILE]`. Reports added findings, tier upgrades/downgrades, resolved findings, and coverage deltas (schema: [schema/diff-v1.json](schema/diff-v1.json)).

### `airlean osv`, `diagnose`, `merge`, and `stream`

| Command | Synopsis | Purpose |
|---|---|---|
| `osv check` | `airlean osv check [--version LIB=VER ...] [--json [FILE]] [--fail-on-match]` | Offline version check against public OSV 1.6.0 known-bug table (`mlx`, `torch`, `tinygrad`, macOS); `--fail-on-match` exits `1` on match |
| `osv export` | `airlean osv export [-o/--out PATH] [--dir]` | Export public known bugs in OSV 1.6.0 JSON (`--dir` writes one `AIRLEAN-*.json` per bug; schema: [schema/osv-v1.json](schema/osv-v1.json)) |
| `diagnose` | `airlean diagnose REC.jsonl [--compare REC2.jsonl] [--json [FILE]]` | Non-tiered operational diagnostics: `gpu-timeout`, `resource-growth`, `kernel-selection-nondeterminism`, `zero-work-dispatch`, `threadgroup-underutilization`, `command-buffer-fragmentation` ([schema/diagnostics-v1.json](schema/diagnostics-v1.json)) |
| `merge` | `airlean merge SHARD1.json SHARD2.json [-o/--out FILE] [--fail-on TIERS]` | Merge `--shard K/N --json` reports, re-verify strong tiers via `verdictcheck`, combine coverage/hazards; exits `3` on missing shards |
| `stream` | `airlean stream DIR [--once \| --duration S] [--pattern GLOB] [--settle S] [--poll-interval S] [--max-pending N] [--json [FILE]] [--fail-on TIERS]` | Incrementally analyse rotated recording segments in `DIR` (also accepts Stage A/B/time flags; schema: [schema/stream-v1.json](schema/stream-v1.json)) |

### Output formats

Pass repeatable `--format FMT[:FILE]` to `check`, `analyze`, `kernel`, or `report`:

```bash
airlean report findings.json --format html:report.html --format sarif:out.sarif \
  --diagnostics diag.json --perf run.perf.jsonl
```

Omitting `:FILE` writes to stdout and routes all other lines to stderr (at most one stdout format per run).

| Format | Contents |
|---|---|
| `sarif` | SARIF 2.1.0 for Code Scanning: `CONFIRMED`/`DEFINITE` = `error`, `SUSPECT` = `note`, `partialFingerprints["airlean/v2"]`, relative file locations when under cwd else logical kernel locations, `external` suppressions, `invocations` exit code & notes |
| `junit` | JUnit XML: a `run` case (errors on exit `3`/`4`) plus one case per finding group (`CONFIRMED`/`DEFINITE` fail regardless of `--fail-on`; `SUSPECT` and suppressed skip) |
| `github` | Up to 10 `::error` workflow annotations for unsuppressed `CONFIRMED`/`DEFINITE` groups + warnings for overflow and untrustworthy notes; appends Markdown summary to `$GITHUB_STEP_SUMMARY` |
| `suppress` | Draft `[[suppress]]` TOML rules for every unsuppressed finding |
| `markdown` | Standalone Markdown report with grouped findings, source/AIR excerpts, advice, and coverage table |
| `html` | Self-contained offline HTML5 report (inline CSS, zero external assets) with summary cards, expandable findings, and coverage table |
| `xcode` | Single-line Xcode Issue Navigator diagnostics (`/abs/path/file.metal:line:col: error\|warning: [AIRLean <TIER> <kind>] ...`); `CONFIRMED`/`DEFINITE` = `error`, `SUSPECT` and notes = `warning`, suppressed omitted |

### GitHub Action

The repository root ships a composite GitHub Action ([`action.yml`](../action.yml)) that runs `airlean record`, `airlean analyze` with SARIF 2.1.0 and `--format github`, uploads SARIF to Code Scanning, and enforces `fail-on`. Scaffold a workflow with `airlean init --ci` or add:

```yaml
name: Metal GPU Checks
on: { push: { branches: [main] }, pull_request: {} }
permissions: { contents: read, security-events: write }
jobs:
  airlean:
    runs-on: macos-26
    steps:
      - uses: actions/checkout@v7
      - id: airlean
        uses: qwopqwop200/AIRLean@v1
        with: { command: pytest tests/metal, fail-on: definite, upload-sarif: "true" }
```

| Input | Default | Meaning |
|---|---|---|
| `command` | *(required)* | Command to record (`shlex.split`, never shell `eval`). Must use a non-SIP Python or compiled binary |
| `fail-on` | `"definite"` | Comma-separated tiers (`confirmed`, `definite`, `suspect`) or `none` (maps exit `1` to `0` while still failing on `2`/`3`/`4`) |
| `upload-sarif` | `"true"` | Upload SARIF 2.1.0 via `github/codeql-action/upload-sarif` (needs `security-events: write`; private repos need GHAS) |
| `python-version` | `"3.12"` | Non-system Python provisioned via `uv` for AIRLean |
| `extra-args` | `""` | Extra `airlean analyze` flags (`shlex.split`; `--allow-empty` also forwards to `record`) |
| `airlean-version` | `""` | Package specifier (empty = latest `airlean`, e.g. `1.2.1`, `airlean==1.2.1`, or `.`) |
| `sarif-category` | `"airlean"` | SARIF upload category (set distinct values in matrix jobs) |
| `working-directory` | `"."` | Directory where `record` and `analyze` run |
| `no-gpu` | `"auto"` | `auto` checks `airlean doctor --json` and sets `--no-gpu` when no Apple GPU is present; `true` or `false` forces it |

Outputs: `sarif-file`, `findings-file`, `exit-code`, `definite-count`, `confirmed-count`, `suspect-count` (counts exclude suppressed findings). SARIF upload runs with `if: always()` before exit-code enforcement.

Hosted vs self-hosted runners:
- GitHub-hosted `macos-26` VMs expose a paravirtual Metal device, not an Apple GPU. With `no-gpu: auto`, the action passes `--no-gpu` and runs Stage B, inter-dispatch checks, and optional Stage C (`extra-args: --symbolic`), reporting `DEFINITE` findings and `GPU validation: not run`.
- Self-hosted Apple Silicon Macs run full Stage A + B + default Stage D sample, enabling `CONFIRMED` findings. Never attach self-hosted Mac runners to untrusted `pull_request` / `pull_request_target` events from public forks.
- Config files (`.airlean.toml` / `pyproject.toml`) are discovered upward from `working-directory`; `.airlean-suppress.toml` is auto-discovered in `working-directory` (else pass `--suppress` in `extra-args`).

Workload examples:
- MLX / PyTorch MPS: `command: .venv/bin/pytest tests/metal`, `extra-args: --quick`
- llama.cpp / C++: `command: ./build/bin/test-backend-ops test -b MTL0`, `extra-args: --sem-time-limit 30`
- SwiftPM: run `swift build -c release` first, then `command: .build/release/my-metal-tests`

## Command reference

### `airlean setup`

Builds the recorder dylib, checks `xcrun metal`, GPU, interpreter interposability, and installed libraries, and measures GPU math tables. Exits `4` on failure.

| Option | Meaning |
|---|---|
| `--lean` | Run `lake build` in `lean/` (proofs + `airlean-bin` with all 22 runtime subcommands; needs elan in checkouts; in wheels verifies bundled SHA-256 stamps) |
| `--mlx-air VERSION` | Sparse-clone MLX kernels at `VERSION` or `head` into `corpus/mlx` (or `$AIRLEAN_CORPUS`) and compile textual AIR into `out/cache/air/mlx-<VERSION>/ll` (repeatable; matched strictly by installed package version) |
| `--python PY` | Verify another Python interpreter can be recorded (repeatable) |
| `--rebuild` | Force-rebuild the recorder dylib |
| `--force` | Recompile MLX AIR even if cached |
| `--jobs N` | Parallel compiler jobs for `--mlx-air` (default `8`) |

Math tables: when a Metal toolchain and GPU are present, `setup` (or first analysis run) measures ~9 MB GPU transcendental tables into `out/cache/mathtab/`. They activate only when the host matches a verified profile in `lean/profiles/*.json` and the SHA-256 matches, allowing `DEFINITE`/`CONFIRMED` findings through fp16 transcendentals and fp32 fast math (`fast::rsqrt`, `fast::sqrt`, `exp2`, `fast::exp`, `fast::exp10` with FTZ; [apple-gpu.md](apple-gpu.md#46-math-functions)). Without matching tables, those functions stay approximate (`SUSPECT`).

### `airlean doctor`, `demo`, and `selftest`

- `airlean doctor [--probes] [--json [FILE]]`: verifies Metal toolchain (`metal`, `metal-as`, `metal-opt`, `metallib`), Apple GPU via `airlean-metal-host`, tested hardware profile (`lean/profiles/*.json`), recorder dylib build, all 22 `airlean-bin` subcommands, CaDiCaL, and `/usr/bin/sandbox-exec`. `--probes` runs GPU validation canaries, Stage B `leaneval` canaries, ordering canary, and Metal 4.1 FP8 sanity probe. Exits `0` (warnings allowed) or `4` on any `fail` ([schema/doctor-v1.json](schema/doctor-v1.json)).
- `airlean demo`: runs the built-in 100% Lean 4 native buggy/fixed pair (`airlean_demo_buggy` -> `DEFINITE oob-write`, `airlean_demo_fixed` -> `0 findings`), exiting `0`. Takes no demo-selection flags. For MLX/PyTorch examples, run `airlean check docs/examples/demo.py <case>`.
- `airlean selftest [--full] [--conformance] [--no-gpu] [--share]`: runs `doctor --probes` plus bundled buggy/fixed checks (`--full` runs extended checkout gate cases; `--conformance` runs MSL/WGSL conformance; `--share` prints a path-free platform report). Exits `0` match, `1` verdict mismatch, `4` tool error.

### `airlean verify`, `explain`, `export`, and `report-fp`

- `airlean verify CERT.json [...] [--recording REC.jsonl] [--max-bytes N] [--max-steps N] [--max-moves N] [--max-trace N] [--max-releases N]`: replays `--witness DIR` certificates in Lean `airlean-check` against the recording ([analyses.md](analyses.md#witness-certificates---witness-dir-airlean-verify)). Exits `0` verified, `1` refuted, `3` unchecked, `2` non-certificate.
- `airlean explain REC.jsonl (--seq N | --fingerprint ID) [--pid PID] [--finding K] [--last 30] [--causal-slice] [--preview] [--patch] [--json [FILE]]`: replays the witness threadgroup(s) in Stage B and prints the last `N` AIR instructions with values and source lines (`--causal-slice` highlights the backward SSA/sync chain; `--patch` tests 4 advisory AIR fixes: barrier insertion/widening, OOB bounds guard, `align 1` relaxation, and uninit zero-init, shown only if complete and clean; [schema/explain-v1.json](schema/explain-v1.json)).
- `airlean export REC.jsonl (--seq N | --fingerprint ID) [--seq-b M [--relation concurrent-encoder|same-encoder|cross-cb]] [--pid PID] [--out DIR] [--air FILE.ll] [--no-minimise] [--gputrace]`: builds a standalone, redacted repro bundle (default `out/results/bundles/<kernel>-<seq>`) requiring exact inputs (exits `4` on inexact inputs, textures, samplers, `attribute_stride`, or unrecorded pointers). Contains `run.py` (validation, 3x repeat, 4x neighbour guard checks; `--recorded`, `--observe`), `launch.json`, `kernel.metal` or `kernel.metallib`, minimal `buffers/*.bin` (redacted largest-first while preserving exact symptoms), and `README.md`. Halves grid up to 16 runs unless `--no-minimise`. Never copies `/System/` Apple code (references system path by macOS build; exits `4` for in-memory MPSGraph). `--gputrace` captures an Xcode `.gputrace` (`out/results/gputrace/<kernel>-<seq>.gputrace`).
- `airlean report-fp REC.jsonl (--fingerprint ID | --seq N) [--pid PID] [--out DIR] [--air FILE.ll] [--no-minimise] [--archive [FILE]]`: creates a redacted false-positive report (`ISSUE.md`, `environment.txt`, `suppress.toml`, optional `.tar.gz`/`.zip`) in `out/results/fp-reports/<kernel>-<seq>`.

### `airlean rec`

| Action | Usage | Purpose |
|---|---|---|
| `rec info` | `airlean rec info REC.jsonl` | Summarize format version, file/`libs/` sizes, processes, top kernels, exact snapshot counts, manifest, notes, and validation summary |
| `rec validate` | `airlean rec validate REC.jsonl` | Validate every line against the recording schema ([architecture.md](architecture.md#validation)); exits `0` valid, `3` incomplete/gaps, `4` corrupt |
| `rec kernels` | `airlean rec kernels REC.jsonl [--top-n N]` | List recorded kernel launch counts |
| `rec redact` | `airlean rec redact REC.jsonl [--redact-payloads]` | Redact local paths, usernames, hostnames, and secrets (optionally stripping large snapshots) |
| `rec rotate` | `airlean rec rotate PID [--recording BASE.jsonl] [--to NEXT.jsonl]` | Rotate a live server's recording via `SIGUSR1` |
| `rec pack` | `airlean rec pack REC.jsonl [--out PACK.tar.gz] [--redact-weights] [--weight-min-bytes 65536]` | Pack a portable redacted `.tar.gz` with non-system metallibs |
| `rec unpack` | `airlean rec unpack PACK.tar.gz --out DIR` | Safely extract a packed recording archive |

### `airlean nan-origin` and `airlean perf`

`airlean nan-origin` locates, per process, the first launch with exact finite inputs whose output contains NaN or Inf (decided by Lean `nancheck`; non-tiered lead, exits `0`, or `3` if program failed):

```bash
airlean nan-origin train.py
airlean nan-origin [-c CODE] [--keep] [-q] [--timeout S] -- .venv/bin/python train.py
airlean nan-origin run.jsonl --instr
```

When given a program, it records with `MTLREC_AFTER=1` and tracks changed elements and copy/fill blits across pooled buffers. `--instr` evaluates the origin launch to name the first AIR instructions producing NaN/Inf from finite operands and their IEEE cause (`0/0`, division/remainder by zero, sqrt of negative, overflow).

`airlean perf` reports non-tiered performance facts to `<rec>.perf.jsonl` (never affects findings, SARIF, JUnit, or exit status):

```bash
airlean perf run.jsonl [--no-gpu] [--json [FILE]]
airlean perf diff old.perf.jsonl new.perf.jsonl [--json [FILE]]
airlean analyze run.jsonl --perf
```

| Note kind | Source and meaning |
|---|---|
| `perf-dead-write` | Stage B access sets (up to 64 launches, 20 s each): bytes written then overwritten in the same command buffer before any read |
| `perf-noop-write` | Launch whose every written byte already equaled the recorded input value (no atomics) |
| `perf-access` | Per-SIMD device 64-byte segment count vs minimum and threadgroup mod-32 word conflicts ([apple-gpu.md](apple-gpu.md#11-memory-access-cost-performance-channel)) |
| `perf-occupancy` | Metal `MTLComputePipelineState` limits (`maxTotalThreadsPerThreadgroup`, `threadExecutionWidth`, static/dynamic TG memory, `tg_max_ratio`) |
| `perf-simd-util` | Active vs wasted SIMD lanes when `tg.x * tg.y * tg.z` is not a multiple of `threadExecutionWidth` |
| `perf-time` | 1 warm-up + 5 timed GPU replays (`GPUEndTime - GPUStartTime`, skipped with `--no-gpu`), ranked by estimated total time |

### Formal, verification, and utility commands

| Command | Usage | Purpose & exit codes |
|---|---|---|
| `init` | `airlean init [--ci] [--force] [--dir DIR]` | Detect Python/Swift/Xcode/CMake/`.metal` project and write `.airlean.toml` (`--ci` also writes `.github/workflows/airlean.yml`). Exits `0`/`2` |
| `verify-opt` | `airlean verify-opt BASE.metal CAND.metal --kernel NAME --grid G --threadgroup TG --buf ... [options]` | 4-tier Lean-decided oracle (`OptGate`) for kernel optimization loops: Tier 0 SHA-256 provenance (`--spec-sha256` / `AIRLEAN_OPT_SPEC_SHA256`) & `opt_lint`; Tier 1 Stage B safety + sentinel prefills + `--extra-shape`; Tier 2 concrete diff (`--atol`, `--rtol`, `--report-bound`, `--trace DIR`, `--cpu-ref PATH [--cpu-ref-symbol SYM]`, `--dual-ad`); Tier 3 `proveCheck --equiv` (`--equiv-tier bit-exact\|ideal-real\|bounded-error`, `--fp-cert FILE`, `--skip-prove`) + `repair_hint`. Options also include `--kernel2`, `--uncompared`, `--spec`, `--mode strict\|fast`, `-D`/`--define2`/`--fc`/`--tgmem`/`-I`, `--no-fast-math`, `--timeout`, `--samples`, `--seed`, `--max-unroll`, `--reject-suspect`, `--reject-precision-risk`, `--allow-noop`, `--json`. Exits `0` accept, `1` reject, `3` unverified (`--mode fast`) |
| `metallib-audit` | `airlean metallib-audit FILE.metallib [-k/--kernel REGEX] [--kind KIND ...] [--no-lints] [--json [FILE]]` | Whole-archive `.metallib` audit across all 9 shader kinds (`MTLB`/`HASH` integrity + `BitcodeLift` + static AIR lints via `wavecheck metallib_audit`). Exits `0`/`1` |
| `hw-litmus` | `airlean hw-litmus [--from-histogram FILE] [--profile SLUG] [--iterations N] [--runs N] [--kinds LIST] [--scopes LIST] [--orders LIST] [--fences LIST] [--no-cache-thrash] [--json [FILE]]` | Generate and run MSL weak-memory litmus tests (`MP,SB,LB,IRIW,CoRR,WRC,RWC`; default 3 x 4096) or evaluate offline histograms against `HwProfiles` (`litmus_gate`). Exits `0`/`1` |
| `verify-det` | `airlean verify-det FILE.ll [--mode strict\|bounded] [--json [FILE]]` | Verify bit-exact DRF (`strict`) or bounded-drift float-atomic (`bounded`) determinism via `wavecheck determinism_cert`. Exits `0` certified, `1` refuted, `3` unknown |
| `webgpu-gate` | `airlean webgpu-gate FILE.ll [--json [FILE]]` | Naga/Tint WebGPU translated-AIR admission gate (`GuardAudit`, `RobustnessCert`, `ExecBudget`, `SpinDeadlock`). Exits `0` admitted, `1` rejected |
| `const-time` | `airlean const-time FILE.ll [--secret-buf NAME ...] [--json [FILE]]` | Constant-time secret non-interference (`wavecheck const_time`): static leads exit `3` (`SUSPECT`), verified two-run JSON witnesses exit `1` (`DEFINITE`), clean exits `0` |
| `air-reduce` | `airlean air-reduce FILE.ll --target-line N [-o/--out OUT.ll] [--function NAME] [--json [FILE]]` | Minimize AIR `.ll` around 1-based line `N` via `IR/Reduce.lean` while preserving CFG well-formedness. Exits `0` |
| `check-batch-invariant` | `airlean check-batch-invariant B1.jsonl BK.jsonl [--batch-size K] [--json [FILE]]` | Detect batch-size-dependent PSO, threadgroup, or non-linear grid switches (`wavecheck batch_inv`, default `K=4`). Exits `0`/`1` |
| `lint-report` | `airlean lint-report FINDINGS.json REPORT.md [--json [FILE]]` (alias `report-lint`) | Validate a Markdown report against `findings-v1` JSON ground truth |
| `verify-receipt` | `airlean verify-receipt RECEIPT.json [--json [FILE]]` | Verify structural and SHA-256 digest integrity of a `verify-opt` receipt |
| `metal-info` | `airlean metal-info [--host-bin PATH] [--json [FILE]]` | Query native Metal GPU device properties via `airlean-metal-host` |
| `wavecheck` | `airlean wavecheck OP [JSON_FILE] [--json [FILE]]` | Invoke any of the 57 compiled Lean Wave 1-9 checker ops directly (JSON from file or stdin) |
| `clean` | `airlean clean [--recordings] [--cache] [--results] [--older-than DAYS] [--yes]` | Dry-run by default; `--yes` deletes selected `out/` entries (`--results` required for `out/results/`) |
| `completion` | `airlean completion {bash,zsh,fish}` | Print shell completion script to stdout |

## How the analysis runs

### Recording lifecycle

- `airlean check` writes raw recordings to `out/recordings/check/<prog>-<time>-<pid>/` (including `libs/` copies of in-memory metallibs, ~125 MB for PyTorch) and always saves findings JSON to `out/results/check/<prog>-<time>-<pid>.json`.
- Recordings are deleted automatically when no findings are reported; runs with any finding, `--keep`, an interrupt, or an uncaught error keep the recording and print its path. With `--out`, a shared sibling `libs/` folder stays.
- Identical launch signatures are snapshotted at most twice by default (`MTLREC_DEDUPE_N=2`; `0` snapshots every launch); GPU-pointer launches are never deduplicated.

Recording tips:
- Synchronize before recording (`mx.eval(...); mx.synchronize()`, `torch.mps.synchronize()`) so snapshots are valid and findings stay above `SUSPECT`.
- Per-buffer snapshots cap at 64 MiB (`MTLREC_SNAPSHOT_MAX`); larger buffers capture a window `[offset, offset + cap)` (`MTLREC_SNAPSHOT_WINDOW=0` disables windowing).
- Total recording snapshot budget defaults to 1 GiB (`AIRLEAN_RECORD_MAX_BYTES`; `0` = unlimited). Snapshots deduplicate per 64 KiB chunk in `.blobs` format 2 (`MTLREC_BLOB_CODEC=auto|zlib|shuffle4-zlib|shuffle2-zlib|lz4`, plus uniform-fill constant chunks). Dispatches past the budget are recorded without data.

### Time controls

Stage B executes threadgroups in priority order: grid corners (catching partial tail tiles), then shape boundaries (thread positions crossing `2^15`, `2^16`, `2^24`, `2^31`, `2^32`, and power-of-two TG indices), then the remaining grid (`all`) or a seeded sample (`auto`). `--sem-time-limit` checks both between and inside threadgroups; findings found before timeout keep their tier, while the interrupted TG counts as not run.

A `DEFINITE` finding on generated inputs must survive 3 re-runs with different fills (multi-fill, [architecture.md](architecture.md)); re-runs share the remaining budget (at least half the limit, max ~1.5x total). A timed-out re-run downgrades the finding to `SUSPECT` (`not reached: time limit`).

### Launch filters

`--kernel`, `--skip-kernel`, `--after-mark`, and `--before-mark` intersect to choose which launches Stage A validation, Stages B-D, and reporting include. Earlier dispatches in a chosen launch's command buffer still replay in Stage A to chain inputs, and inter-dispatch checks still inspect the full ordering trace (reporting any pair touching a chosen launch). Unselected launches count as `not analysed: filtered`. Matching zero launches exits `3` (listing up to 5 substring matches for `--kernel`); unknown mark labels exit `2` and list recorded marks.

### Findings document and fingerprints

`--json` writes [schema/findings-v1.json](schema/findings-v1.json) (frozen v1; readers should ignore unknown keys/kinds):

| Key | Holds |
|---|---|
| `schema`, `schema_version`, `airlean_version`, `cwd`, `docs` | `"airlean-findings"`, `1`, version, cwd, path/URL to `docs/analyses.md` |
| `environment` | Host Python/macOS/arch/GPU/`metal`/Xcode/commit, recorded library versions, and `recorded` process environments |
| `exit_code`, `notes`, `stats`, `coverage` | Exit status, error/trust notes, stage counters, and coverage block |
| `findings`, `not_analysed`, `kernels`, `skipped` | Sorted findings (with `group`, `fingerprint`, `details.owner`, optional `cwe`/`security_severity`), unanalysed reasons, kernel hashes, `--changed-since` skips |

`check` also saves `command` and `repo` (git commit and dirty flag) for PR mode.

A fingerprint is 16 hex digits built from `(kind, kernel, location)`:
1. Source filename + line when available (runtime-compiled kernels, `mx.fast.metal_kernel`, `torch.mps.compile_shader`).
2. Normalized AIR instruction (function name, instruction text without renumbered SSA/label/metadata IDs, occurrence index: `details.air_anchor`).
3. Raw AIR line when no AIR file was seen (toolchain-dependent).

SARIF stores fingerprints under `partialFingerprints["airlean/v2"]`.

### Result cache, memory, and canaries

`check` and `analyze` cache Stage A/B/C per-launch results in `out/cache/results/` keyed by launch parameters, exact input bytes, code content, AIRLean/Lean sources, macOS build, chip, Metal compiler, result-affecting options, and `AIRLEAN_*` vars (excluding housekeeping vars `AIRLEAN_OUT`, `AIRLEAN_CACHE_MAX_GB`, `AIRLEAN_CACHE_MODE`, `AIRLEAN_SEAL_LOG`, `AIRLEAN_CONTENT_STORE`). Launches with unknown/chained inputs, inter-dispatch checks, Stage D, canaries, and `--witness` runs are not cached. Control cache behavior with `--no-cache` or `AIRLEAN_CACHE_MODE`.

Recordings stream with at most 256 MiB of snapshots loaded at once; RSS scales with distinct launch signatures and buffer sizes (times on Apple M4 Pro, cache off):

| Workload | Launches (signatures) | Recording | Peak RSS, time |
|---|---|---|---|
| MLX tiny transformer, 3 steps | 2030 (492) | 16 MB | 233 MB, 51 s |
| MLX tiny transformer, 12 steps | 7322 (497) | 63 MB | 390 MB, 51 s |
| llama.cpp stories260K f32, 8 tokens | 872 (165) | 5 MB | 13.2 GB, 243 s |
| llama.cpp stories260K f32, 64 tokens | 6976 (192) | 39 MB | 13.3 GB, 608 s |

Per-run canaries run in child processes (~1 s) alongside GPU runs via `lean/ffi/metal_host.m` and `airlean-bin`: 3 planted faults (device OOB write/read, threadgroup OOB write) must be `CONFIRMED` and an in-bounds twin must be clean; a synthetic concurrent-encoder race must be `DEFINITE dispatch-race` while its barrier twin is clean (skipped with `--no-sem`/`--no-hazard`). Any missed canary or firing twin exits `4` (`AIRLEAN_CANARY_BREAK=validation` or `stageb` tests this).

### Apple code, Metal 4, and textures

- Apple code: libraries under `/System/` or pipelines created/linked by `/System/` images (`caller_image`, `linked_libraries`) are not disassembled by default. Stage A still replays exact-input launches under validation and 4x sentinel guards ([analyses.md](analyses.md#sentinel-guards)), counting as `Apple code, GPU replay only`. Pass `--live-validation` (`check`) for a second validation pass, or `--apple-air` (`AIRLEAN_APPLE_AIR=1`) to evaluate them (findings stay `SUSPECT`).
- Untrusted recordings (`analyze --untrusted`): runs `rec validate` first (corrupt exits `4`), sandboxes Metal compilation via `sandbox-exec` (no network, deny-default reads), restricts metallibs to `libs/` (max 4 MiB source, 256 MiB metallib), writes 0700/0600 files, and disables Stage A unless `--allow-gpu` is passed ([SECURITY.md](../.github/SECURITY.md)).
- Ordering trace & Metal 4: `<out>.events.jsonl` records command buffers, encoders, fences, events, blits, and Metal 4 compute work (`MTL4CommandQueue`, `MTL4ComputeCommandEncoder`, `MTL4ArgumentTable`, `MTL4Compiler`), checked automatically unless `--no-hazard`. Unmeasured/mixed Metal 3+4 cases stay `SUSPECT`; Metal 4 render and ML encoders are recorded as opaque passes (exit `3`).
- Textures: described rather than copied. Buffer-backed textures bound in the same launch are exact; other texture reads are unknown (never counted as exact-input coverage); `sample()` is approximate; out-of-range accesses are `SUSPECT`. Unsupported formats ([apple-gpu.md](apple-gpu.md#8-textures)) count as `not analysed`.

## Python API and pytest plugin

### Public API

The symbols below are the frozen v1 public API (verified by `tests/api-v1.json` and `tests/test_airlean.py`; pass defaulted parameters by keyword):

| Symbol | Purpose |
|---|---|
| `airlean.check(fn, *args, options=None, keep=False, **kwargs)` | Record `fn(*args, **kwargs)` and return `Analysis` |
| `airlean.capture(options=None, keep=False)` | Context manager yielding `Capture` (`analysis`, `findings`, `recording`) |
| `airlean.NotRecordedError` | Raised by `check`/`capture` when the process was not started under the recorder |
| `airlean.run_pipeline(ds, rec=None, opts=None)`, `Options`, `Analysis` | Pipeline entrypoint (`Analysis.bugs()`, `by_tier()`, `findings`, `coverage`, `status`) |
| `airlean.load_jsonl(path, notes=None)`, `Dispatch`, `BufferBinding`, `Finding` | Recording loader and data models |
| `airlean.KINDS`, `CONFIRMED`, `DEFINITE`, `SUSPECT` | Finding kinds and tier constants |
| `airlean.analyze.Coverage`, `airlean.errors.RunStatus` | Coverage and run-status dataclasses |
| `airlean.errors.exit_code(findings, status=None, fail_on=FAIL_ON, *, checks=None, strict_complete=False)`, `incomplete_stages`, `FAIL_ON`, `OK`, `FINDINGS`, `USAGE`, `UNTRUSTED`, `TOOL`, `ToolError` | CLI exit code calculation and tool-failure exception (`ToolError` on missing/stale `airlean-bin`) |
| `airlean.client`: `running`, `seq`, `mark`, `region`, `paused`, `extent`, `rotate`, `END` | In-process recorder controls |
| `airlean.recorder.record(cmd, out_path, ...)` | Subprocess recorder launcher (keyword-only options) |

### The process must be recorded from its start

The recorder dylib must load at process launch via `DYLD_INSERT_LIBRARIES` so it observes every Metal object from creation. In an unrecorded process, `airlean.check` and `airlean.capture` raise `NotRecordedError`. Start the process under the recorder via:
- `( eval "$(airlean env --out run.jsonl)"; .venv/bin/python script.py )` (avoid `/bin/sh`, which strips `DYLD_*`),
- `pytest --airlean` (auto-reexecs pytest under the recorder), or
- `airlean check -- .venv/bin/python script.py`.

Linking `-lmtlrec` directly into C/C++/Swift binaries is not supported (the late-load detector flags it); use `airlean env` or `airlean check`.

### `airlean.check`, `airlean.capture`, and `airlean.client`

```python
import mlx.core as mx
import airlean

kernel = mx.fast.metal_kernel(
    name="diff", input_names=["inp"], output_names=["out"],
    source="uint i = thread_position_in_grid.x; out[i] = inp[i + 1] - inp[i];",
)

def diff(x):
    return kernel(inputs=[x], grid=(4096, 1, 1), threadgroup=(256, 1, 1),
                  output_shapes=[(4096,)], output_dtypes=[mx.float32])

a = airlean.check(diff, mx.arange(4096, dtype=mx.float32))
assert a.bugs()  # CONFIRMED + DEFINITE oob-read

with airlean.capture() as cap:
    mx.eval(mx.softmax(mx.ones((8, 8)), axis=-1))
assert not cap.findings and cap.analysis.coverage.launches
```

Lifecycle: `check`/`capture` synchronizes MLX/PyTorch, rotates the recorder (`mtlrec_rotate`) to a per-call file under `<out>/recordings/api/`, runs the call/block and synchronizes, rotates to scratch while analysing with recording paused, then rotates back and deletes the per-call folder unless `keep=True`. Default `Options(workers=1)` avoids `spawn` re-importing unguarded `__main__` scripts (pass `Options(workers=8)` when guarded). Call from one thread with no concurrent GPU encoding or open command buffers spanning the boundary.

`airlean.client` functions (no-ops returning `False`/`None` when unrecorded, except `rotate` which raises `RuntimeError`):

| Function | Behavior |
|---|---|
| `running()`, `seq()` | Whether recorded; next dispatch `seq` (`None` if unrecorded) |
| `mark(label)`, `region(label)`, `END` | Write meta `mark` line; `region` marks `label` and `label + ":end"` |
| `paused()` | Context manager pausing recording on the calling thread (no note written) |
| `extent(buffer, offset, nbytes)` | Annotate sub-buffer range (`int` address such as `t.untyped_storage().data_ptr()` or PyObjC `MTLBuffer`; uint64 validated while recorded). Violations report `oob-annotated` (preview gate: `SUSPECT` unless `--preview`; PyTorch extents take precedence) |
| `rotate(path)` | Switch recording to `path` as a new process image |

### The recorder's exported functions

C/C++/Swift programs can look up these frozen symbols in `airlean/interpose.m` via `dlsym(RTLD_DEFAULT, ...)` with zero link dependency (no header; internal `mtlrec_extent_push`/`pop`/`out` are not part of the frozen ABI):

| Signature | Meaning |
|---|---|
| `void mtlrec_mark(const char *label)` | Emit meta `mark` line at next dispatch `seq` |
| `long mtlrec_seq(void)` | Next dispatch `seq`, or `-1` when not recording |
| `void mtlrec_pause(void)`, `void mtlrec_resume(void)` | Nestable pause/resume on calling thread |
| `void mtlrec_extent_range(unsigned long long buf, unsigned long long offset, unsigned long long nbytes)` | Push annotated range extent for `MTLBuffer` address `buf` |
| `void mtlrec_extent_range_end(unsigned long long buf, unsigned long long offset)` | Pop newest range of `buf` starting at `offset` |
| `int mtlrec_rotate(const char *path)` | Write `rotated`+`exit` lines, wait up to 5 s for in-flight CBs, start `path` as new epoch (reusing shared `.blobs`). Returns `0` ok, `-1` not recording/empty path, `-2` GPU work still running after 5 s / opaque encoder / OOM, `-3` open/alloc failure |

### pytest plugin

Registered via the `airlean` `pytest11` entry point (`-p no:airlean` disables it). Idle by default unless `--airlean` is passed (checks all tests) or a test is marked `@pytest.mark.airlean`. If pytest was not launched under the recorder, the plugin re-execs pytest under the recorder automatically (with `pytest-xdist` `-n`, the controller restarts once with a shared blob store and aggregates worker summaries).

Each checked test records only its call phase (excluding fixture setup/teardown) and analyses on completion. Findings matching `--airlean-fail-on` (and unsuppressed) or tool failures fail the test; incomplete coverage prints in the `AIRLean` terminal summary without failing.

| Option | Default | Meaning |
|---|---|---|
| `--airlean` | off | Check every test (else only `@pytest.mark.airlean`) |
| `--airlean-keep` | off | Keep per-test recordings under `<out>/recordings/pytest/` |
| `--airlean-fail-on TIERS` | `confirmed,definite` | Failing tiers |
| `--airlean-json FILE` | none | Aggregated schema-v1 findings JSON with per-test `nodeid` |
| `--airlean-sarif FILE` | none | Aggregated SARIF 2.1.0 report |
| `--airlean-html FILE` | none | Aggregated offline HTML report |
| `--airlean-no-gpu` | off | Disable Stage A GPU replay |
| `--airlean-no-hazard` | off | Disable inter-dispatch checks |
| `--airlean-quick` | off | Quick mode (`threadgroups="auto"`, `sem_time_limit=10`, `max_per_kernel=2`, `diffexec_sample=0`) |
| `--airlean-suppress FILE` | none | Apply suppression TOML |

Overhead reference: 10 small MLX tests take ~1.25 s plain vs ~16.4 s under `pytest --airlean` (~1.4 s/test on M4 Pro), scaling with distinct launch signatures rather than tensor size.

## Recipes and IDE integration

### Framework recipes

```bash
# MLX (mx.fast.metal_kernel, mx.compile, upstream tests)
airlean check -- .venv/bin/python train.py
airlean check --kernel 'custom_kernel_*' -- .venv/bin/python model.py
airlean record --out out/recordings/mlx.jsonl -- .venv/bin/python -m pytest /path/to/mlx/python/tests -k test_fft
airlean analyze out/recordings/mlx.jsonl --no-gpu --new-since out/mlx-baseline.json

# PyTorch MPS (torch.mps.compile_shader, Inductor, test_mps.py; add --no-torch-mode if needed)
airlean check -- .venv/bin/python train_mps.py
airlean record --out out/recordings/torch-mps.jsonl -- .venv/bin/python -m pytest /path/to/pytorch/test/test_mps.py -k test_add
airlean analyze out/recordings/torch-mps.jsonl --no-gpu --new-since out/torch-mps-baseline.json

# llama.cpp / ggml (build with -DGGML_METAL=ON; add --resign-copy for hardened-runtime binaries)
airlean check --quick -- /path/to/llama.cpp/build/bin/test-backend-ops test -b MTL0 -o GROUP_NORM
airlean check --quick -- /path/to/llama.cpp/build/bin/llama-completion -m model.gguf -p "Hello" -n 8
```

### Native project recipes

Because `/usr/bin/swift` and `/usr/bin/xcodebuild` are SIP-protected, build native targets first and record the compiled binary or `.xctest` bundle (`xctest` is ad-hoc signed without hardened runtime; do not pass `--resign-copy`).

```bash
# CMake and ctest
cmake -S /path/to/proj -B out/build/proj && cmake --build out/build/proj
airlean check -- out/build/proj/metal_test
( eval "$(airlean env --out out/recordings/ctest.jsonl)" && ctest --test-dir out/build/proj --output-on-failure )
airlean analyze out/recordings/ctest.jsonl

# Swift Package Manager (swift build / swift test)
swift build --package-path /path/to/pkg && airlean check -- /path/to/pkg/.build/debug/MetalApp
swift build --build-tests --package-path /path/to/pkg
airlean check --format xcode -- "$(xcrun --find xctest)" /path/to/pkg/.build/debug/MyPkgPackageTests.xctest

# Rust (cargo test)
BINS=$(cargo test --no-run --message-format=json \
  | python3 -c 'import json,sys; print("\n".join(m["executable"] for l in sys.stdin if l.startswith("{") for m in [json.loads(l)] if m.get("reason")=="compiler-artifact" and m.get("executable")))')
for bin in $BINS; do airlean check -- "$bin" --nocapture; done

# Xcode (xcodebuild build-for-testing + --format xcode)
xcodebuild build-for-testing -scheme MyMetalApp -destination 'platform=macOS' \
  -derivedDataPath out/build/xcode CODE_SIGN_IDENTITY='-' ENABLE_HARDENED_RUNTIME=NO
airlean record out/recordings/xcode-tests.jsonl -- \
  "$(xcrun --find xctest)" out/build/xcode/Build/Products/Debug/MyMetalAppTests.xctest
airlean analyze out/recordings/xcode-tests.jsonl --format xcode

# Prebuilt .metallib check
xcrun -sdk macosx metal -c kernel.metal -o kernel.air && xcrun -sdk macosx metallib kernel.air -o default.metallib
airlean kernel default.metallib --kernel vec_add --grid 64 --threadgroup 32 --buf a=64:float32:arange --buf b=64:float32:0 --no-gpu
```

`--format xcode` emits single-line diagnostics parsed by Xcode's Issue Navigator (`/abs/path/file.metal:line:col: error|warning: [AIRLean <TIER> <kind>] [in <kernel>] [(<context>)][: <message>]`, falling back to `<kernel>:1:1:` or `<airlean>:1:1:`). Relative paths resolve against `cwd`; missing lines/cols default to `1`.

#### Run Script Build Phase (`.metallib` / `.metal` check)

Xcode runs build phases with a minimal `PATH` excluding Homebrew, `uv`, and virtualenvs. Add a **Run Script** phase after **Compile Metal Sources** calling your venv's `airlean` by absolute path:

```bash
#!/usr/bin/env bash
set -euo pipefail
export PATH="/opt/homebrew/bin:/usr/local/bin:${HOME}/.local/bin:${PATH}"
AIRLEAN="${SRCROOT}/.venv/bin/airlean"
METALLIB="${TARGET_BUILD_DIR}/${UNLOCALIZED_RESOURCES_FOLDER_PATH}/default.metallib"
SPEC="${SRCROOT}/shaders/launch.json"
[ -x "$AIRLEAN" ] || { echo "${SPEC}:1:1: warning: [AIRLean] ${AIRLEAN} not found; skipping"; exit 0; }
"$AIRLEAN" kernel "$METALLIB" --spec "$SPEC" --no-gpu --format xcode
```

Scheme Test Post-action: run `airlean env --out /path/to/airlean.jsonl`, copy raw `KEY`/`VALUE` pairs (without `export`, quotes, or shell expansion suffixes) into **Scheme -> Test -> Arguments -> Environment Variables**, then add a **Scheme -> Test -> Post-actions** script:

```bash
#!/usr/bin/env bash
set -euo pipefail
export PATH="/opt/homebrew/bin:/usr/local/bin:${HOME}/.local/bin:${PATH}"
AIRLEAN="${SRCROOT}/.venv/bin/airlean"
REC="/path/to/airlean.jsonl"
[ -f "$REC" ] && [ -x "$AIRLEAN" ] && "$AIRLEAN" analyze "$REC" --format xcode --format "html:${TEMP_DIR}/airlean-report.html"
```

## Exit codes

Frozen precedence order for `check` and `analyze` (computed in `airlean/errors.py`; first applicable row wins):

| Code | Meaning |
|---|---|
| `2` | Usage error: unknown command/flag, bad arg/config/suppression/`AIRLEAN_CACHE_MAX_GB`, missing recording, or unrecordable executable (SIP or hardened runtime). Nothing analysed |
| `1` | At least one unsuppressed finding matches `--fail-on` (default `confirmed,definite`). Wins over recorded in-run `tool_failures` and code `3` |
| `4` | Tool failure: missing Metal toolchain, missing/stale/crashed Lean binary, missing verdict seal, Lean refutation of a Stage B `DEFINITE` (AIRLean bug), Stage B worker pool died twice, symbolic/hazard failure, missed per-run canary, corrupt/unsupported recording, changed metallib, or unexpected crash (`ToolError` aborts immediately) |
| `3` | Untrustworthy run: program exited nonzero / signaled / hit `--timeout`, Ctrl-C/SIGTERM, 0 launches recorded (without `--allow-empty`) or 0 analysed, missing GPU work (unclosed process, SIP child, late load, unrecorded Metal 4/ICB), recording gaps, `--require-coverage` or `--strict-complete` failed, or `--budget` exhausted |
| `0` | None of the above (means no fail-on findings in analysed launches; always check the coverage block) |

Other commands:

| Command | Codes | Notes |
|---|---|---|
| `record` | `0`, `2`, `3`, `4` | `3` on program failure, `--timeout`, empty without `--allow-empty`, or gaps |
| `diff` | `0`, `1`, `2`, `3` | `1` on added finding or upgrade in `--fail-on`; `3` on `--fail-on-coverage-drop` |
| `kernel`, `stream`, `merge` | `0`, `1`, `2`, `3`, `4` | Same precedence as `analyze` (`kernel --msl-matrix` exits `0`/`1`/`2`/`4`) |
| `verify`, `prove`, `verify-opt`, `verify-det`, `const-time` | `0`, `1`, `2`, `3`, `4` | `0` verified/proved/accept/certified/clean, `1` refuted/reject/leak, `3` unknown/unverified/suspect |
| `metallib-audit`, `hw-litmus`, `webgpu-gate`, `check-batch-invariant`, `selftest`, `osv check` | `0`, `1`, `2`, `4` | `1` on finding, rejection, mismatch, or `--fail-on-match` |
| `setup`, `doctor` | `0`, `4` | Warnings stay `0`; any failed check exits `4` |
| `rec validate`, `nan-origin` | `0`, `2`, `3`, `4` | `3` on incomplete recording (`rec validate`) or failed program (`nan-origin`) |
| `demo`, `init`, `air-reduce`, `lint-report`, `verify-receipt`, `metal-info`, `wavecheck`, `env`, `osv export`, `rec info\|kernels\|redact\|rotate\|pack\|unpack`, `report`, `explain`, `export`, `report-fp`, `perf`, `diagnose`, `clean`, `completion` | `0`, `2`, `4` | `0` on success (`perf`/`diagnose` never exit `1`) |

## Environment variables

Column **Under `check`/`record`**: *used* (AIRLean reads it), *yours* (forwarded to recorder), *overwritten* (CLI sets it), *not used* (other commands only).

| Variable | Meaning | Under `check`/`record` |
|---|---|---|
| `AIRLEAN_OUT` | Root output directory ([Output directory](#output-directory)) | used |
| `AIRLEAN_CACHE_MAX_GB` | Cap for rebuildable caches under `out/cache/` in GiB (default `5`, `0` = off) | used |
| `AIRLEAN_CACHE_MODE` | Result cache mode: `none`, `update` (default), `replay`, `rebuild`, `offline`, `cleanup` | used |
| `AIRLEAN_RECORD_MAX_BYTES` | Recording snapshot budget in bytes (default `1 GiB`, `0` = unlimited); forwarded as `MTLREC_MAX_BYTES` | used |
| `AIRLEAN_NO_GPU` | Non-empty disables Stage A (same as `--no-gpu`) | used |
| `AIRLEAN_NO_HOST_TABLES` | Non-empty disables host GPU math/reciprocal tables (`mathtab`/`rcp`; auto-set cross-chip) | used |
| `AIRLEAN_APPLE_AIR` | `1` enables Apple `/System/` AIR evaluation (`--apple-air`) | used |
| `AIRLEAN_MEM_BUDGET_MB` | Stage B worker memory budget in MiB (default: dynamic up to 50% physical / 75% available RAM) | used |
| `AIRLEAN_CADICAL` | Path override for `cadical` SAT solver | used |
| `AIRLEAN_PROVE_NO_CACHE` | Non-empty disables `airlean prove` LRAT cache (`out/cache/prove_lrat/`) | used |
| `AIRLEAN_OPT_SPEC_SHA256` | Pin expected spec SHA-256 hex digest for `verify-opt` (overridden by `--spec-sha256`) | not used |
| `AIRLEAN_REPLAY_MAX_BYTES`, `AIRLEAN_REPLAY_MAX_MOVES`, `AIRLEAN_REPLAY_MAX_RELEASES`, `AIRLEAN_REPLAY_MAX_STEPS`, `AIRLEAN_REPLAY_MAX_TRACE` | Safety caps for `airlean-check` witness replay | used |
| `AIRLEAN_PRIVATE_BUGS` | Private per-bug folder loaded after optional `bugdb/` (empty disables) | used |
| `AIRLEAN_CORPUS` | Directory for `setup --mlx-air` sources (default `corpus/` or `<out>/corpus`) | not used |
| `AIRLEAN_BENCH_DIR` | Scratch working directory for benchmarks (default: system temp dir) | not used |
| `AIRLEAN_SEAL_LOG`, `AIRLEAN_SEAL_NONCE`, `AIRLEAN_SEAL_REQUIRE_NONCE` | Verdict seal log (internal, overwritten), optional replay nonce, and strict nonce requirement (`1`/`true`) | overwritten / used |
| `AIRLEAN_CANARY_BREAK` | `validation` or `stageb`: deliberately break canary to test exit `4` | used |
| `AIRLEAN_SYMB_DUMP`, `AIRLEAN_VERDICT_DUMP` | Dump Stage C `.q` queries or verdict JSONL requests (testing only) | used |
| `AIRLEAN_UNTRUSTED`, `AIRLEAN_UNTRUSTED_TMP` | Internal sandbox paths set by `analyze --untrusted` | not used |
| `AIRLEAN_PYTEST_REEXEC`, `AIRLEAN_PYTEST_XDIST_DIR`, `PYTEST_XDIST_WORKER` | Internal pytest plugin re-exec and xdist coordination | not used |
| `ELAN_HOME` | `elan` root (default `~/.elan`) for locating toolchain `cadical` | used |
| `NO_COLOR`, `GITHUB_STEP_SUMMARY` | Disable stderr ANSI escapes; Markdown target for `--format github` | used |
| `PYTEST_CURRENT_TEST` | Raises on tier-guard violation or Lean refutation (`airlean.lean.Mismatch`) in tests | not used |
| `MTLREC_OUT` | Recording output path (no-op if unset) | overwritten |
| `MTLREC_SNAPSHOT` | `1` snapshot bound buffers (`--no-snapshot` sets `0`) | overwritten |
| `MTLREC_GPU_SNAPSHOT` | `0` disable GPU-side snapshots; `2` also cross-check CPU snapshots | yours |
| `MTLREC_GPU_INFLIGHT` | GPU staging byte cap (default 1/8 recommended working set, 1..4 GiB) | yours |
| `MTLREC_SNAPSHOT_PRIVATE` | `0` skip blit-copying private-storage buffers | yours |
| `MTLREC_SNAPSHOT_MAX`, `MTLREC_SNAPSHOT_WINDOW` | Per-buffer cap (default 64 MiB); `0` disables windowing past cap | yours |
| `MTLREC_MAX_BYTES` | Snapshot budget (bytes; `0` = none) | overwritten by `AIRLEAN_RECORD_MAX_BYTES` |
| `MTLREC_DEDUPE_N`, `MTLREC_KEEP_KERNELS` | Snapshots per signature (`2` in `check`, `0` = all); comma-separated globs always snapshotted (default `*gather*,*scatter*,*index*,*embed*,*topk*,*sort*,*nonzero*,*sparse*,*take*,*put*`) | yours |
| `MTLREC_BLOB_FILE`, `MTLREC_BLOB_CODEC`, `MTLREC_BLOB_LEVEL` | Shared `.blobs` path; codec `auto\|zlib\|shuffle4-zlib\|shuffle2-zlib\|lz4`; zlib level `1..9` | yours |
| `MTLREC_ROTATE_SIGNAL` | `0` disables `SIGUSR1` segment rotation | yours |
| `MTLREC_CHILDREN` | Child injection policy: `all` (default), `python`, or `none` | yours |
| `MTLREC_AFTER`, `MTLREC_EVENTS` | Write post-CB `.after.jsonl` (`0` under `check`/`record`); write `.events.jsonl` (`1`) | overwritten |
| `MTLREC_GUARD` | `1` enables opt-in `mprotect` host-GPU race guard tracking | yours |
| `MTLREC_GPU_ERROR_STATUS` | `1` enables `MTLCommandBufferErrorOptionEncoderExecutionStatus` signposts for `gpu-error` attribution | yours |
| `MTLREC_TRACE`, `MTLREC_CENSUS` | `1` logs hooked Metal calls to stderr; `1` counts unhooked Metal calls in exit meta | yours |
| `MTLREC_LIBDIR` | Directory for in-memory metallibs (default `libs/` next to recording) | yours |
| `MTLREC_TORCH_EXTENTS`, `MTLREC_TORCH_MODE`, `MTLREC_CPU_CHECK` | Tensor extents (`1`); dispatch mode (`0` via `--no-torch-mode`); op-level CPU cross-check (`0` disables, default `1`) | overwritten / yours |
| `DYLD_INSERT_LIBRARIES`, `PYTHONPATH`, `PATH` | Recorder dylib injection; prepended with `airlean/pyhook/`; `posix_spawnp` lookup | overwritten / extended / yours |

## Output directory

Root is `out/` in a source checkout, `~/Library/Caches/airlean` in a wheel install, or `$AIRLEAN_OUT`.

| Folder | Contents | Lifetime |
|---|---|---|
| `out/recordings/` | Raw recordings (`check/`, `env/`, `api/`, `pytest/`) | Large (GBs), disposable |
| `out/cache/` | `air/mlx-<ver>/ll`, `record/`, `gpu/`, `compile/`, `jit/`, `metallib_ll/`, `air_index/`, `linked/`, `dylib/`, `kernel_metallib/`, `results/`, `prove_lrat/`, `coverage/`, `journals/`, `rcp/`, `mathtab/` | Rebuildable; LRU-capped |
| `out/results/` | Auto-saved `check/` JSONs, reports, `fp-reports/`, `gputrace/`, `bundles/` | Small; preserved by default |
| `out/venvs/`, `out/build/` | Local venvs and optional library builds | Never touched by `clean` |

Per-run caches (`gpu/`, `compile/`, `jit/`, `metallib_ll/`, `air_index/`, `linked/`, `dylib/`, `kernel_metallib/`, `results/`, `prove_lrat/`) are LRU-trimmed at most once a day to stay under `AIRLEAN_CACHE_MAX_GB` (default `5` GiB; files used within 1 hour are spared). `air/`, `record/`, `coverage/`, `journals/`, `rcp/`, and `mathtab/` are trimmed only by `airlean clean --cache --yes`.

```bash
airlean clean                                    # dry run: recordings + cache
airlean clean --recordings --older-than 7 --yes
airlean clean --results --yes                    # results deleted only with --results
```

## Troubleshooting

Run `airlean doctor --probes` first; it diagnoses most host issues directly.

| Symptom | Cause and fix |
|---|---|
| `fail Metal toolchain` or every kernel `not analysed: no AIR` | Install Xcode and run `xcodebuild -downloadComponent MetalToolchain` |
| `fail Lean deciders` or exit `4` naming `airlean setup --lean` | Build Lean binaries with `airlean setup --lean` (needs elan), or reinstall the macOS arm64 wheel |
| `warning: ... is not a build AIRLean was tested on` | Chip or macOS build is not in `lean/profiles/*.json` ([compat.md](compat.md)); run `airlean doctor --probes` |
| `recorded 0 launches` / exit `3` (`nothing was recorded`) | Program did no GPU work, or SIP/hardened runtime stripped `DYLD_INSERT_LIBRARIES` (use uv/Homebrew/conda Python, or pass `--resign-copy` for signed binaries/apps) |
| Exit `3` (`run not trustworthy`) | Program failed/timed out, nothing recorded/analysed, missing GPU work, recording gaps, `--require-coverage` failed, or `--budget` hit; stderr names exact cause |
| Exit `4` (`tool failure`) | Missing tool, stale/crashed Lean binary, Lean refutation (file a bug), worker pool died twice, missed canary (unset `MTL_SHADER_VALIDATION*`/`MTL_DEBUG_LAYER*`), corrupt recording (`airlean rec validate`), or changed metallib. Use `--debug` for traceback |
| `not analysed: Apple code` | `/System/` kernel (MPS/MPSGraph); Stage A replayed it with validation + sentinel guards. Use `check --live-validation` or `--apple-air` (capped at `SUSPECT`) |
| `not analysed: tensor ops (OOB not checked)` | Metal 4 tensor op outside evaluator models ([apple-gpu.md](apple-gpu.md#7-metal-4-tensor-ops-matmul2d-convolution2d-cooperative_tensor)); GPU validation does not see tensor-op OOB |
| `not analysed: unsupported construct` | Outside evaluator subset (see `not_analysed` in `--json` for per-kernel reason) |
| Many `part of the threadgroups` or `cut by the time or step limit` | Raise `--sem-time-limit S`, or pass `--symbolic` for Stage C all-threads checking |
| PyTorch gives different numbers only under recording | `TorchDispatchMode` alters some composite ops; pass `--no-torch-mode` (or `MTLREC_TORCH_MODE=0`) |
| GitHub Actions ran with `--no-gpu` | Hosted macOS VMs have a paravirtual Metal device, not an Apple GPU; `no-gpu: auto` falls back to Stage B+C |
| False positive at `CONFIRMED` or `DEFINITE` | Treat as an AIRLean bug; run `airlean report-fp REC.jsonl --fingerprint ID` and open an issue |

Quick FAQ:
- Does exit `0` mean zero bugs? No; it means no unsuppressed findings matched `--fail-on` in analysed launches. Always inspect the coverage block and [Exit codes](#exit-codes).
- What is the difference between `CONFIRMED`, `DEFINITE`, and `SUSPECT`? `CONFIRMED` is observed on the Apple GPU and accepted by Lean; `DEFINITE` is proved by a Lean decider on exact or input-independent inputs; `SUSPECT` is a lead whose stronger preconditions were not met ([analyses.md](analyses.md#tiers)).
- Does AIRLean send telemetry? No; all analyses run offline ([compat.md](compat.md#offline-operation-and-telemetry)).
