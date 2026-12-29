# Usage

CLI, configuration, Python API, and CI reference for AIRLean v2.2.0. For stage internals and verdicts, see [architecture.md](architecture.md) and [analyses.md](analyses.md). For contributor workflows, see [developer.md](developer.md).

| Stage | What it runs in `airlean analyze` / `airlean check` | Primary flags |
|---|---|---|
| Stage A | Automatic. Replays recorded compute and offscreen render launches on Apple GPU via persistent `airlean-metal-host --serve` under Metal shader validation and batched repeat checks | `--no-gpu`, `--repeats N` |
| Stage B | Automatic. Evaluates compiled compute, render/mesh, tile (`imageblock`), VFT (`[[visible]]`), and IFT (`[[intersection]]`) AIR in Lean 4 (`leaneval`) across a work-stealing pool with `EvalCache`, auto-sparse 64 KiB paging (`> 512 KiB`), `.represented` dedupe (off under `--strict-complete` / `--require-coverage`), independent `airlean-check` witness replay, and static AIR lints (`float-cas-compare`, fragment quad-uniformity, mesh checks) | `--no-sem`, `--workers N`, `--max-steps N`, `--max-per-kernel N` |
| Stage C | Opt-in. Symbolic all-threads checking (`leaneval --symb` / `symbcheck`) across all threadgroups of each launch (runs even when Stage B checked the full grid or was skipped with `--no-sem`) | `--symbolic` |
| Stage D | Opt-in. Differential execution comparing GPU output (`metal_host.m`) against `leaneval` | `--diffexec`, `--no-diffexec`, `--diffexec-max N` |
| `.events.jsonl` checks | Automatic. Launch-limit, GPU-error, render-pass, Metal 4 RT `accel_op`/`q_barrier` & ray-tracing, and multi-op `dispatch-race` & heap-alias checks (`TraceExtract.lean`, `RenderPassCheck.lean`, `RaytraceCheck.lean`, `HeapAlias.lean`, sealed as `hazardcheck`) | `--no-hazard` |

Standalone `airlean-bin` decider subcommands (invocable directly) are `hazardcheck`, `apicheck`, `overflowcheck`, `nancheck` (`airlean nan-origin`), `monitorcheck`, and `coveragecheck`.

## Requirements and installation

- Apple Silicon Mac on macOS 15+ with Xcode and the Metal toolchain (`xcrun metal --version`, and on Xcode 26+, run `xcodebuild -downloadComponent MetalToolchain`).
- Non-system Python 3.11+ (`uv`, Homebrew, or conda). macOS SIP strips `DYLD_INSERT_LIBRARIES` from `/usr/bin/python3`, `/bin/`, `/usr/bin/`, `/System/`, `/Library/Developer/CommandLineTools/`, and hardened-runtime binaries (`check`/`record` exit `4` when the recorder dylib fails to load, or `2` if `-c`/`--code` finds no non-SIP Python).
- Native Metal binaries (Swift, C++, Rust) and standalone `.metal`/`.metallib` files need no extra Python packages. Install optional frameworks (e.g. `mlx`, `torch`) in the same venv only when checking Python workloads. `python -m airlean` is equivalent to `airlean`.

| Install method | Lean binaries | Default output root | Notes |
|---|---|---|---|
| macOS arm64 wheel (`uv`/`pip`) | Bundled stripped `airlean-bin` + shims + CaDiCaL (SHA-256 stamped, no `elan`), plus `airlean-metal-host` (arm64 Mach-O) | `~/Library/Caches/airlean` (Python API/recorder), `out/` (CLI unless `AIRLEAN_OUT` is set) | Bundled `airlean-bin.airlean` hash is verified automatically on each `airlean` run (`setup --lean` builds the recorder and checks toolchain/host presence) |
| Homebrew tap | Prebuilt `macosx_15_0_arm64` release wheel installed into a Homebrew `python@3.12` venv (no `elan`) | `~/Library/Caches/airlean` (Python API/recorder), `out/` (CLI unless `AIRLEAN_OUT` is set) | `Formula/airlean.rb` tracks the latest published GitHub Release |
| Source checkout | Built locally via `airlean setup --lean` (requires `elan`) | `out/` | Re-run `airlean setup --lean` after `lean/` edits. Stale/missing binaries exit `4` |
| Other wheel / sdist | None | `~/Library/Caches/airlean` | Every analysis command exits `4` |

Install via Homebrew or `uv`/`pip` (prebuilt `macosx_15_0_arm64` release wheel, no `elan` needed):

```bash
# Homebrew tap (installs the release wheel into a Homebrew python@3.12 virtualenv)
brew tap qwopqwop200/airlean https://github.com/qwopqwop200/AIRLean
brew install airlean

# Or PyPI wheel via uv
uv venv --python 3.12 .venv && source .venv/bin/activate && uv pip install airlean
```

Or install from a source checkout and verify the host:

```bash
uv venv --python 3.12 .venv
uv pip install --python .venv/bin/python -e ".[test]"   # or `-e .` without AIRLean tests
.venv/bin/airlean setup --lean
.venv/bin/airlean doctor --probes
```

## Walkthrough

Run the built-in Lean 4 demo (no Python target required):

```bash
airlean demo
```

Check a program, inspect the witness trace, verify the fix, and build reports using [examples/README.md](examples/README.md):

```bash
# 1. Record and analyze a buggy MLX kernel (pass a non-SIP Python explicitly. Exit 1)
airlean check --out out/recordings/walkthrough.jsonl --keep -- .venv/bin/python docs/examples/demo.py mlx-oob

# 2. Explain the finding for the buggy dispatch (seq 0 is arange, seq 1 is diff)
airlean explain out/recordings/walkthrough.jsonl --seq 1

# 3. Re-check the fixed kernel (exit 0)
airlean check -- .venv/bin/python docs/examples/demo.py mlx-oob-fixed

# 4. Record once, analyze repeatedly, export repro bundle, HTML report, and diff
airlean record out/recordings/bug.jsonl -- .venv/bin/python docs/examples/demo.py mlx-oob
airlean analyze out/recordings/bug.jsonl --json out/results/bug.json
airlean export out/recordings/bug.jsonl --seq 1 --out out/results/bug-bundle
airlean report out/results/bug.json --format html:out/results/bug.html
airlean check --json out/results/fixed.json -- .venv/bin/python docs/examples/demo.py mlx-oob-fixed
airlean diff out/results/bug.json out/results/fixed.json

# 5. Check a standalone Metal kernel or differential-fuzz framework ops
airlean kernel shader.metal --kernel my_kernel --grid 64 --threadgroup 64
airlean fuzz --target torch --ops expm1,remainder --trials 4
```

Reading output and coverage:

- Default text output prints each finding as `[{TIER}] {kind} in {kernel} ({loc}): {message}` (tier `CONFIRMED`, `DEFINITE`, or `SUSPECT`). Root-cause grouping (`groups`), witness `thread` coordinates, and 16-hex fingerprints appear in `--json` and report formats (`--format markdown|html|sarif|suppress`), with remediation advice in SARIF rules. See [analyses.md](analyses.md) for tier semantics.
- `check` and `analyze` print a Lean-computed coverage summary (`Coverage: {full}/{launches} full`, plus optional `sampled` and `apple-replayed` counts). Unanalyzed launch reasons (`Apple code`, `tensor ops (OOB not checked)`, `unsupported construct`, `buffer too large`, `no AIR`, `budget`, `filtered`, etc.) appear in `--json`, `--format sarif`, and `--format html`.
- `airlean check` deletes temporary recordings on completion unless `--keep` or `--out` is passed. Always synchronize (`mx.synchronize()`, `torch.mps.synchronize()`) before exit so snapshots stay valid.

## CLI reference

All 36 entries in `AIRLean.Native.CliArgs.commandTable` (`airlean`, 28 top-level commands, and 7 nested `rec` actions, with aliases `analyse` -> `analyze` and `report-lint` -> `lint-report`) are parsed natively in compiled Lean 4 (`airlean-bin cli`). Run `airlean --help` or `airlean <cmd> --help` for exact usage.

### Recording and analysis commands

| Command | Synopsis | Purpose |
|---|---|---|
| `check` | `airlean check [opts] [-- COMMAND ...]` | Record a program and analyze it |
| `record` | `airlean record [opts] OUT.jsonl [-- COMMAND ...]` | Record compute launches to `OUT.jsonl` (`--out` alternative to positional) |
| `analyze` | `airlean analyze [opts] REC.jsonl` | Analyze a saved recording (alias `analyse`) |
| `env` | `airlean env [--out REC.jsonl]` | Print shell `export` lines for recording inside a subshell via `( eval "$(airlean env --out r.jsonl)"; cmd )` |
| `nan-origin` | `airlean nan-origin LAUNCHES.json` | Find the first launch that made `NaN` or `Inf` from finite inputs (from prepared launches JSON) |
| `perf` | `airlean perf REC.jsonl [ARG ...] [--json [FILE]]` | Performance facts of a recording, or `perf diff OLD NEW` |
| `diagnose` | `airlean diagnose REC.jsonl [--compare REC2.jsonl] [--json]` | Non-tiered operational diagnostics on a recording |
| `merge` | `airlean merge SHARD.json [...] [-o FILE] [--fail-on TIERS]` | Merge JSON reports from `airlean analyze --shard I/N --json` |
| `stream` | `airlean stream DIR [--max-pending N] [--json] [--fail-on TIERS]` | Analyze rotated recording segments in `DIR` |

### Key recording and analysis flags

Defaults match live `lean/Cmd/NativeCli.lean` and `lean/AIRLean/Native/Pipeline.lean`.

| Flags | Scope | Meaning |
|---|---|---|
| `--out REC.jsonl`, `--keep` | `check`, `record` (`--keep` is `check` only) | Recording path. `--keep` retains the recording after analysis |
| `-c`/`--code CODE`, `-q`/`--quiet`, `--timeout S` | `check`, `record` | Run Python snippet. Silence child output. Stop program after `S` seconds |
| `--no-snapshot` | `check`, `record` | Do not record buffer contents |
| `--allow-empty` | `check`, `analyze`, `record` | Exit `0` instead of `3` when 0 launches were recorded |
| `--no-gpu`, `--repeats N` | `check`, `analyze`, `kernel`, `stream` | Skip Stage A. Identical GPU replays for nondeterminism (default `3`) |
| `--no-sem`, `--workers N` | `check`, `analyze`, `stream` (`--no-sem` also `kernel`) | Skip Stage B. Parallel Stage B worker count (runtime default `8`) |
| `--max-per-kernel N`, `--max-steps N`, `--seed N`, `--quick` | `check`, `analyze`, `stream` (`--max-per-kernel` not `kernel`) | Cap launch signatures per kernel. Per-thread Stage B step budget (default `100,000`). Deterministic PRNG seed (default `1`). `--quick` reduces `maxTgs` from `16` to `4` |
| `--cadical PATH`, `--host-bin PATH` | `check`, `analyze`, `kernel`, `stream` | Explicit CaDiCaL binary path for Stage C. Explicit `airlean-metal-host` path |
| `--symbolic`, `--no-hazard` | `check`, `analyze`, `stream` (`--symbolic` also `kernel`) | Enable Stage C all-threads symbolic check. Skip `.events.jsonl` launch-limit & GPU-error checks |
| `--diffexec`, `--no-diffexec`, `--diffexec-max N` | `check`, `analyze` (`--diffexec`/`--no-diffexec` also `kernel`) | Stage D differential execution. Off by default, enabled with `--diffexec`, with optional cap `--diffexec-max N` |
| `--apple-air`, `--target-profile SLUG` | `check`, `analyze` (`--apple-air` also `stream`. `--target-profile` also `kernel`) | Also disassemble and analyze `/System/` Apple code (`SUSPECT`). Target Apple Silicon hardware profile slug |
| `--kernel GLOB`, `--skip-kernel GLOB` | `check`, `analyze` | Repeatable kernel name glob filters |
| `--preview`, `--all`, `--fail-on TIERS` | `check`, `analyze` (`--preview`/`--fail-on` also `kernel`) | Let preview checkers report above `SUSPECT`. Print `SUSPECT` findings. Failing comma-separated tiers (default `confirmed,definite`) |
| `--report FILE.md`, `--json [FILE]`, `--format FMT[:FILE]` | `check`, `analyze` (`--json` also `kernel` & query cmds) | Markdown report. Schema-v1 JSON (`-` or omitted writes stdout). Repeatable output formats |
| `--suppress FILE` | `check`, `analyze` | Suppression TOML file (`.airlean-suppress.toml`) |
| `--require-coverage FRACTION`, `--strict-complete` | `check`, `analyze` (`--strict-complete` also `kernel`) | Exit `3` when fewer than `FRACTION` launches have full coverage. Exit `3` whenever any active stage is `incomplete` or `not_run` |
| `--shard I/N` | `analyze` | Analyze deterministic 1-based shard `I` of `N` (e.g. `1/4`) |
| `--untrusted`, `--allow-gpu` | `analyze` | Validate recording and disable GPU execution unless `--allow-gpu` is also set ([SECURITY.md](../.github/SECURITY.md)) |

### Output formats

Pass repeatable `--format FMT[:FILE]` to `check`, `analyze`, or `report`.

| Format | Contents |
|---|---|
| `sarif` | SARIF 2.1.0 for GitHub Code Scanning (`CONFIRMED`/`DEFINITE` = `error`, `SUSPECT` = `note`) |
| `junit` | JUnit XML (`CONFIRMED`/`DEFINITE` fail. `SUSPECT`/suppressed skip) |
| `github` | GitHub workflow `::error` annotations (up to 10) and `::warning` notices |
| `suppress` | Draft `[[suppress]]` TOML rules for unsuppressed findings |
| `markdown` | Standalone Markdown report with findings and coverage |
| `html` | Offline single-file HTML5 report (inline CSS, zero external assets) |
| `xcode` | Single-line Xcode Issue Navigator diagnostics |

### Standalone kernels, fuzzing, and witness verification

| Command | Synopsis and flags | Purpose |
|---|---|---|
| `kernel` | `airlean kernel [FILE.metal\|FILE.metallib] [opts]` | Check one `.metal` or `.metallib` launch. Synthetic zero-filled buffers are marked `generated` (tainted) so data-dependent OOB, div-by-zero, and barrier divergence cap at `SUSPECT`, while explicit buffer sizes, stack `alloca` OOB, and unconditional `threadgroup` races stay `DEFINITE`. Supports `--auto`, `--abi-schema FILE`, `--tg-sweep`, `--list-kernels`, `--kernel NAME`, `--grid X[,Y,Z]`, `--threadgroup X[,Y,Z]`, `--dispatch-kind {threads,threadgroups}`, `--fc IDX=TYPE:VAL`, `--tgmem IDX=BYTES`, `--msl-matrix`, `--matrix-stds STD,...`, `-I`/`--include DIR`, `-D`/`--define NAME[=VAL]`, `--std VER`, `--math-mode {safe,relaxed,fast}`, `--fp32-math {fast,precise}`, `--compile-flag FLAG`, `--no-gpu`, `--no-sem`, `--repeats N`, `--symbolic`, `--diffexec`, `--no-diffexec`, `--max-steps N`, `--seed N`, `--cadical PATH`, `--host-bin PATH`, `--quick`, `--preview`, `--target-profile SLUG`, `--fail-on TIERS`, `--json [FILE]`, `--strict-complete` |
| `fuzz` | `airlean fuzz [FILE.metal\|FILE.metallib] [opts]` | Differential fuzzer for arbitrary `.metal`/`.metallib` kernels or built-in CPU-vs-GPU op sets (Lean `fuzzcheck`). Built-in PyTorch MPS ops (`10`) are `expm1`, `logaddexp`, `remainder`, `scatter_reduce`, `grad_hardtanh`, `grad_relu6`, `lshift`, `rshift`, `sqrt`, and `rsqrt`. Built-in MLX ops (`5`) are `expm1`, `logaddexp`, `irfft_cdc`, `sqrt`, and `rsqrt`. Supports `--target {torch,mlx}`, `--ops OP,...`, `--trials N` (default `8` kernels, `4` frameworks), `--seed N` (default `1`), `--kernel NAME`, `--grid X[,Y,Z]` (default `16,1,1`), `--threadgroup X[,Y,Z]` (default `16,1,1`), `--repeats N` (default `2`), `--no-gpu`, `--no-diffexec`, `--python PY`, `--host-bin PATH`, `--target-profile SLUG`, `--preview`, `--all`, `--json [FILE]` |
| `verify` | `airlean verify CERT.json [...] [--recording REC.jsonl] [--max-bytes N] [--max-steps N] [--max-moves N] [--max-trace N] [--max-releases N] [--json [FILE]]` | Re-check witness certificates independently in Lean `airlean-check` |
| `metallib-audit` | `airlean metallib-audit FILE.metallib [-k NAME] [--kind KIND ...] [--no-lints] [--json [FILE]]` | Whole-archive `.metallib` integrity (`MTLB`/`HASH`) and static AIR lint audit |

### Recording, reporting, and utility commands

| Command | Synopsis | Purpose |
|---|---|---|
| `rec` | `airlean rec ACTION [args...]` | Recording management group (7 actions below) |
| `rec info` | `airlean rec info REC.jsonl` | Summarise a recording's metadata, dispatches, and kernels |
| `rec validate` | `airlean rec validate REC.jsonl` | Validate every file and line of a recording |
| `rec kernels` | `airlean rec kernels REC.jsonl [--top-n N]` | List recorded kernel launch counts |
| `rec redact` | `airlean rec redact REC.jsonl [--redact-payloads]` | Redact local paths, usernames, hostnames, secrets, and optionally large buffers |
| `rec rotate` | `airlean rec rotate PID [--recording BASE.jsonl] [--to NEXT.jsonl]` | Rotate a running recorded server's output file via `SIGUSR1` |
| `rec pack` | `airlean rec pack REC.jsonl [--out PACK.tar.gz] [--redact-weights] [--weight-min-bytes BYTES]` | Pack a recording into a portable, redacted `.tar.gz` archive |
| `rec unpack` | `airlean rec unpack PACK.tar.gz [--out DIR]` | Safely extract a packed recording archive |
| `report` | `airlean report FINDINGS.json --format FMT[:FILE]` | Convert a findings JSON document to other formats |
| `diff` | `airlean diff A.json B.json [--fail-on TIERS] [--fail-on-coverage-drop] [--include-suppressed] [--format {text,markdown}] [--markdown FILE] [--json [FILE]]` | Compare two saved findings documents |
| `explain` | `airlean explain REC.jsonl [--seq N] [--preview] [--json [FILE]]` | Show the instructions a finding's witness thread ran |
| `export` | `airlean export REC.jsonl [--seq N] [--out DIR]` | Write a standalone, redacted repro bundle of one recorded launch |
| `report-fp` | `airlean report-fp REC.jsonl [--seq N] [--out DIR] [--archive [FILE]]` | Write an attachable false-positive report folder (or archive) |
| `lint-report` | `airlean lint-report FINDINGS.json REPORT.md [--json]` | Lint a Markdown report against `findings-v1` ground truth, printing JSON to stdout (alias `report-lint`) |
| `setup` | `airlean setup [--lean] [--python PY ...] [--force]` | Build the recorder, check Python interpreters, and build/verify Lean binaries |
| `doctor` | `airlean doctor [--probes] [--json [FILE]]` | Check Metal toolchain, GPU, Lean executables, and recorder |
| `demo` | `airlean demo` | Run the built-in Lean 4 buggy/fixed kernel pair |
| `selftest` | `airlean selftest [--no-gpu]` | Run the built-in demo gate and optional `metal-info` GPU probe |
| `init` | `airlean init [--ci] [--force] [--dir DIR]` | Detect project type and generate `.airlean.toml` (and workflow with `--ci`) |
| `metal-info` | `airlean metal-info [--host-bin PATH] [--json [FILE]]` | Query native Metal GPU device properties via `airlean-metal-host` |
| `clean` | `airlean clean [--recordings] [--cache] [--results] [--yes]` | List (dry-run) or delete disposable data under `out/` |
| `completion` | `airlean completion {bash,zsh,fish}` | Print shell completion script for `bash`, `zsh`, or `fish` |

## Suppression file and storage

Pass `--suppress FILE` to `check` or `analyze`:

```toml
[[suppress]]
kind = "race"
kernel = "gemm_*"
reason = "benign: identical values written (issue 1234)"

[[suppress]]
fingerprint = "3f9c1e0a5b7d2c44"
reason = "padded read. See kernels/pad.md"
```

Output root is `out/` (source checkout and CLI defaults when `AIRLEAN_OUT` is unset), `~/Library/Caches/airlean` (wheel Python API and recorder cache), or `$AIRLEAN_OUT`. It stores `recordings/`, `cache/`, and `results/`. Clear disposable data with `airlean clean --yes`.

### Environment variables

| Variable | Meaning |
|---|---|
| `AIRLEAN_OUT` | Override output root (`out/` in checkout and CLI defaults, `~/Library/Caches/airlean` for wheel Python API/recorder cache) |
| `AIRLEAN_NO_GPU` | Non-empty disables Stage A (`--no-gpu`). Values other than `0` also disable Metal device discovery in `libmtlrec.dylib` |
| `AIRLEAN_METAL_HOST`, `AIRLEAN_RECORDER_DYLIB`, `AIRLEAN_PYTHON` | Override `airlean-metal-host` binary, `libmtlrec.dylib` path, or non-SIP Python interpreter for `-c`/`--code` |
| `AIRLEAN_CADICAL`, `LEAN_SYSROOT`, `ELAN_HOME` | Override `cadical` path, Lean sysroot (for `cadical` lookup), or `elan` root |
| `AIRLEAN_UNTRUSTED`, `AIRLEAN_RCP` | Enable untrusted recording confinement/sandbox (`--untrusted`). Explicit hardware reciprocal table path |
| `AIRLEAN_SEAL_LOG`, `AIRLEAN_SEAL_NONCE` | Verdict seal log (internal) and optional replay nonce |
| `MTLREC_OUT`, `MTLREC_SNAPSHOT`, `MTLREC_AFTER`, `MTLREC_EVENTS` | Recording path. Snapshot enable (`--no-snapshot` sets `0`). Post-CB `.after.jsonl`. `.events.jsonl` (`0` off, default on) |
| `MTLREC_GPU_SNAPSHOT`, `MTLREC_GPU_INFLIGHT`, `MTLREC_SNAPSHOT_PRIVATE` | `0` disables GPU snapshots (`1` default, `2` cross-check). Staging byte cap (up to 16 GiB). `0` skips private-buffer blits |
| `MTLREC_SNAPSHOT_MAX`, `MTLREC_SNAPSHOT_WINDOW`, `MTLREC_MAX_BYTES` | Per-buffer snapshot cap (default `64 MiB`). `0` disables windowing. Total recording byte budget |
| `MTLREC_DEDUPE_N`, `MTLREC_KEEP_KERNELS` | Snapshots per signature. Comma-separated names/globs exempt from dedupe |
| `MTLREC_BLOB_FILE`, `MTLREC_BLOB_CODEC`, `MTLREC_BLOB_LEVEL` | Shared `.blobs` path. Codec `auto\|zlib\|shuffle4-zlib\|shuffle-zlib\|shuffle2-zlib\|lz4`. Zlib level `1..9` (default `1`, `6` for `shuffle*-zlib`) |
| `MTLREC_CHILDREN`, `MTLREC_ROTATE_SIGNAL` | Child injection policy (`all`, `python`, `none`). `0` disables `SIGUSR1` rotation |
| `MTLREC_GUARD`, `MTLREC_GPU_ERROR_STATUS`, `MTLREC_TRACE`, `MTLREC_CENSUS` | Opt-in `mprotect` guard (`1`). Encoder error signposts (`1`). Hooked-call trace (`1`). Unhooked-call census (`1`) |
| `MTLREC_LIBDIR`, `MTLREC_TORCH_EXTENTS`, `MTLREC_TORCH_MODE` | In-memory metallib dir. PyTorch/MLX extent hooks (`1`). Dispatch mode toggle (`0` off) |

## Exit codes

Precedence for `check` and `analyze` (computed in `airlean/errors.py` / `Pipeline.lean`, first matching row wins).

| Code | Meaning |
|---|---|
| `2` | Usage error. Unknown command/flag, missing positional argument, invalid arg/suppression, or `-c`/`--code` when no non-SIP Python is found |
| `1` | At least one unsuppressed finding matches `--fail-on` (default `confirmed,definite`) |
| `4` | Tool failure. Missing Metal toolchain, missing/stale/crashed Lean binary, missing/unreadable/corrupt/unsupported recording, recorded child nonzero exit/signal/timeout or SIP/hardened-runtime dylib-load failure in `check`, changed metallib, or unexpected `ToolError` (unsealed or refuted strong findings demote to `SUSPECT` instead of exiting `4`) |
| `3` | Untrustworthy run. 0 launches recorded (without `--allow-empty`) or 0 analyzed, `--require-coverage` or `--strict-complete` failed (recording gaps mark `inter_dispatch` `incomplete` and exit `3` under `--strict-complete`), `--untrusted` confinement refusal, or `airlean` interrupted by `SIGINT`/`SIGTERM` |
| `0` | None of the above (no fail-on findings in analyzed launches). Inspect the coverage block |

Other commands.

| Commands | Codes | Notes |
|---|---|---|
| `record` | `0`, `2`, `3`, `4` | `0` clean, `2` usage, `3` empty without `--allow-empty`, `4` recording/child failure or SIP target |
| `diff` | `0`, `1`, `2`, `3`, `4` | `1` on added finding or upward tier move in `--fail-on`. `3` on `--fail-on-coverage-drop`. `4` on output write failure |
| `stream` | `0`, `1`, `3`, `4` | `0` clean, `1` findings, `3` dropped segments (`--max-pending`) or untrusted, `4` tool error (`2` on missing dir) |
| `kernel`, `merge`, `fuzz` | `0`, `1`, `2`, `3`, `4` | `1` on fail-on findings |
| `verify` | `0`, `1`, `2`, `3`, `4` | `0` verified, `1` refuted, `3` cannot check |
| `metallib-audit`, `selftest` | `0`, `1`, `2`, `4` | `1` on finding or failed self-test |
| `demo`, `lint-report`, `metal-info`, `rec rotate` | `0`, `1`, `2`, `4` | `1` on demo failure, report lint error, host-info failure, or failed `SIGUSR1` delivery |
| `setup` | `0`, `2`, `4` | `0` ok, `2` usage, `4` missing/failed toolchain, binary, or Python check |
| `doctor` | `0`, `1`, `2`, `4` | `0` ok, `1` failed required check, `2` usage, `4` `--json=FILE` write error |
| `diagnose` | `0`, `1`, `2`, `4` | `0` valid recording, `1` invalid recording, `2`/`4` usage/IO error |
| `perf` | `0`, `2`, `4` | `0` ok, `2` missing `.perf.jsonl` or usage error, `4` `--json=FILE` write error |
| `rec validate`, `nan-origin` | `0`, `2`, `3`, `4` | `rec validate` returns `3` on incomplete recording. `nan-origin` returns `0` ok, `2` usage/missing or raw recording JSONL |
| All other commands | `0`, `2`, `4` | Utility, export, and report conversion commands |

## Python API and pytest

The recorder dylib must load at process launch via `DYLD_INSERT_LIBRARIES` (`airlean env`, `airlean check`, or `pytest --airlean`). Otherwise `airlean.check` and `airlean.capture` raise `NotRecordedError`. Linking `-lmtlrec` directly is unsupported.

Frozen `2.x` Python API (`tests/api-v1.json`, pass defaulted arguments by keyword).

| Symbol | Purpose |
|---|---|
| `airlean.check(fn, *args, options=None, keep=False, **kwargs)` | Record `fn(*args, **kwargs)` and return `Analysis` |
| `airlean.capture(options=None, keep=False)` | Context manager yielding `Capture` (`analysis`, `findings`, `recording`) |
| `airlean.Analysis`, `Options`, `run_pipeline(ds, rec=None, opts=None)` | Pipeline entrypoint and result (`Analysis.bugs()`, `by_tier()`, `findings`, `coverage`, `status`) |
| `airlean.load_jsonl(path, notes=None)`, `Dispatch`, `BufferBinding`, `Finding` | Recording loader and data models |
| `airlean.KINDS`, `CONFIRMED`, `DEFINITE`, `SUSPECT`, `NotRecordedError` | Kinds, tier constants, and unrecorded-process error |
| `airlean.analyze.Coverage`, `airlean.errors.RunStatus`, `exit_code`, `ToolError` | Coverage/status dataclasses, exit-code computation, and tool-failure exception |
| `airlean.client`: `running`, `seq`, `mark`, `region`, `paused`, `extent`, `rotate`, `END` | In-process recorder controls (no-ops when unrecorded, except `rotate` raises `RuntimeError`) |
| `airlean.recorder.record(cmd, out_path, ...)` | Subprocess recorder launcher (keyword-only options) |

```python
import mlx.core as mx
import airlean

with airlean.capture() as cap:
    mx.eval(mx.softmax(mx.ones((8, 8)), axis=-1))
assert not cap.analysis.bugs() and cap.analysis.coverage.launches > 0
```

`check`/`capture` default to `Options(workers=1)` when `options=None` (whereas `Options()` itself defaults to `workers=4`). Analysis runs inside the compiled Lean `airlean-bin` subprocess rather than Python `spawn`, so `Options(workers=4)` does not require a guarded `__main__` block.

### The recorder's exported functions

C, C++, and Swift targets can look up these frozen symbols in `airlean/interpose/` via `dlsym(RTLD_DEFAULT, ...)` with no link dependency.

| Signature | Meaning |
|---|---|
| `void mtlrec_mark(const char *label)` | Emit meta `mark` line at next dispatch `seq` |
| `long mtlrec_seq(void)` | Next dispatch `seq`, or `-1` when not recording |
| `void mtlrec_pause(void)`, `void mtlrec_resume(void)` | Nestable pause/resume on calling thread |
| `void mtlrec_extent_range(unsigned long long buf, unsigned long long offset, unsigned long long nbytes)` | Push annotated range extent (`oob-annotated`) for `MTLBuffer` address `buf` |
| `void mtlrec_extent_range_end(unsigned long long buf, unsigned long long offset)` | Pop newest range of `buf` starting at `offset` |
| `int mtlrec_rotate(const char *path)` | Flush in-flight CBs (up to 5 s) and switch recording to `path` (`0` ok, `-1` not recording, `-2` busy / 5 s timeout, `-3` open/alloc error) |

### pytest plugin

Registered via the `airlean` `pytest11` entry point (`-p no:airlean` disables it). Idle unless `--airlean` is passed or a test carries `@pytest.mark.airlean`.

| Option | Default | Meaning |
|---|---|---|
| `--airlean` | off | Check every test (otherwise only `@pytest.mark.airlean`) |
| `--airlean-fail-on TIERS` | `confirmed,definite` | Failing finding tiers |
| `--airlean-keep` | off | Retain per-test recordings under `<out>/recordings/pytest/` |
| `--airlean-json FILE`, `--airlean-sarif FILE`, `--airlean-html FILE` | none | Write aggregated schema-v1 JSON, SARIF 2.1.0, or offline HTML report |
| `--airlean-no-gpu`, `--airlean-no-hazard`, `--airlean-quick` | off | Disable Stage A. Disable inter-dispatch checks. Quick sampled mode |
| `--airlean-suppress FILE` | none | Apply suppression TOML file |

## CI, Xcode, and SwiftPM

### GitHub Action

The repository root ships a composite GitHub Action ([`action.yml`](../action.yml)) that runs `record`, `analyze` with SARIF 2.1.0 and `--format github`, uploads SARIF to Code Scanning, and enforces `fail-on`. Scaffold a workflow with `airlean init --ci`:

```yaml
name: Metal GPU Checks
on: { push: { branches: [main] }, pull_request: {} }
permissions: { contents: read, security-events: write }
jobs:
  airlean:
    runs-on: macos-15
    steps:
      - uses: actions/checkout@v7
      - uses: qwopqwop200/AIRLean@v2
        with: { command: .venv/bin/pytest tests/metal, fail-on: definite, upload-sarif: "true" }
```

| Input | Default | Meaning |
|---|---|---|
| `command` | *(required)* | Command to record (`shlex.split`, never shell `eval`, must be non-SIP) |
| `fail-on` | `"definite"` | Comma-separated tiers or `none` (maps exit `1` to `0`, still fails on `2`/`3`/`4`) |
| `upload-sarif` | `"true"` | Upload SARIF 2.1.0 via `github/codeql-action/upload-sarif` (`security-events: write`) |
| `python-version` | `"3.12"` | Non-system Python provisioned via `uv` for AIRLean |
| `extra-args` | `""` | Extra `analyze` flags (`--allow-empty` also forwards to `record`) |
| `airlean-version` | `""` | Package specifier (empty = latest `airlean`, or e.g. `2.2.0`, `.`) |
| `sarif-category` | `"airlean"` | SARIF upload category (use distinct values in matrix jobs) |
| `working-directory` | `"."` | Directory where `record` and `analyze` run |
| `no-gpu` | `"auto"` | `auto` checks `doctor --json` and passes `--no-gpu` when no Apple GPU exists. `true`/`false` forces it |

Outputs are `sarif-file`, `findings-file`, `exit-code`, `definite-count`, `confirmed-count`, and `suspect-count` (excluding suppressed findings). AIRLean CI uses GitHub-hosted `ubuntu-latest` and `macos-26` runners only. Hosted macOS VMs expose a paravirtual Metal device, where `airlean record` disables recording (`no_metal_device: true`, capturing 0 dispatches unless run on physical Apple Silicon). On existing recordings or Apple Silicon, `--no-gpu` / `no-gpu: auto` runs Stage B (`DEFINITE`), `.events.jsonl` launch-limit (`DEFINITE`) and GPU-error (`CONFIRMED`/`SUSPECT`) checks, and optional Stage C (`extra-args: --symbolic`).

### Frameworks, Xcode, and SwiftPM

`/usr/bin/swift` and `/usr/bin/xcodebuild` are SIP-protected. Build native targets first and record the compiled binary or `.xctest` bundle.

```bash
# MLX / PyTorch MPS / llama.cpp
airlean check --kernel 'custom_kernel_*' -- .venv/bin/python model.py
airlean check --quick -- ./build/bin/test-backend-ops test -b MTL0 -o GROUP_NORM

# SwiftPM (executable or XCTest bundle with Xcode diagnostics)
swift build --package-path /path/to/pkg && airlean check -- /path/to/pkg/.build/debug/MetalApp
swift build --build-tests --package-path /path/to/pkg
airlean check --format xcode -- "$(xcrun --find xctest)" /path/to/pkg/.build/debug/MyPkgPackageTests.xctest

# Xcode build-for-testing + --format xcode
xcodebuild build-for-testing -scheme MyMetalApp -destination 'platform=macOS' \
  -derivedDataPath out/build/xcode CODE_SIGN_IDENTITY='-' ENABLE_HARDENED_RUNTIME=NO
airlean check --format xcode -- "$(xcrun --find xctest)" out/build/xcode/Build/Products/Debug/MyMetalAppTests.xctest
```

## Troubleshooting

Run `airlean doctor --probes` first. All analyses run offline with zero telemetry ([compat.md#offline-operation-and-telemetry](compat.md#offline-operation-and-telemetry)).

| Symptom | Cause | Fix |
|---|---|---|
| `checks.metal_compiler.ok: false` in `doctor --probes`, or `Tool failures: compile failed for ...` (exit `4`) / `no AIR` in JSON coverage | Xcode Metal toolchain missing | Install Xcode and run `xcodebuild -downloadComponent MetalToolchain` |
| `checks.lean_binary.ok: false` in `doctor`, or exit `4` naming `airlean setup --lean` | Lean binaries missing or stale | Run `airlean setup --lean` (checkout) or reinstall the macOS arm64 wheel |
| Measured finding capped to `SUSPECT` (`capped to SUSPECT by hardware profile gate` / `details.untested_hardware`) | Host chip or macOS build is not in `lean/profiles/*.json` ([compat.md](compat.md)) | Expected fail-closed behavior on unprofiled hardware (pass `--target-profile SLUG` only when matching a verified profile) |
| `no launches analysed` / `no compute dispatches recorded` (exit `3`), or `recorder dylib did not load` (exit `4`) | No GPU work was recorded, or SIP/hardened runtime stripped `DYLD_INSERT_LIBRARIES` | Synchronize GPU work before exit, use `uv`/Homebrew/conda Python, or build with ad-hoc signing and no hardened runtime |
| Exit `3` (`Status: untrusted`) | 0 launches analyzed, `--require-coverage` or `--strict-complete` failed (including gaps under `--strict-complete`), or `--untrusted` refusal | Inspect the `Untrusted:` section on stdout (or `untrusted` in `--json`) and fix the reported condition |
| Exit `4` (`tool failure`) | Missing tool, stale Lean binary, child failure/timeout/SIP target in `check`, corrupt recording, or changed metallib | Unset `MTL_SHADER_VALIDATION*`/`MTL_DEBUG_LAYER*`, run `rec validate`, or check `doctor --probes` |
| `not analysed: Apple code` | `/System/` framework shader (MPS/MPSGraph) | Stage A still replays exact inputs. Use `--apple-air` for `SUSPECT` Stage B leads |
| `not analysed: tensor ops (OOB not checked)` | Metal 4 tensor op outside evaluator models ([apple-gpu.md](apple-gpu.md)) | Verify bounds manually or in unit tests |
| GitHub Actions ran with `--no-gpu` | Hosted macOS VM has paravirtual Metal, not Apple GPU | Expected under `no-gpu: auto` (`airlean record` skips paravirtual devices with `no_metal_device: true`, while Stage B+C run on existing recordings or physical Apple Silicon) |
| False positive at `CONFIRMED` or `DEFINITE` | AIRLean bug ([lean.md](lean.md)) | Run `airlean report-fp REC.jsonl --seq N` and file an issue ([analyses.md#false-positive-reports](analyses.md#false-positive-reports)) |
