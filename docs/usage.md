# Usage

CLI, configuration, Python API, and CI reference for AIRLean. For stage internals and verdicts, see [architecture.md](architecture.md) and [analyses.md](analyses.md); for contributor workflows, see [developer.md](developer.md).

| Stage | What it runs | Primary flags |
|---|---|---|
| Stage A | Replays recorded launches on Apple GPU under Metal shader validation and repeat checks | `--no-gpu`, `--repeats N` |
| Stage B | Evaluates compiled AIR in Lean 4 (`leaneval`) | `--no-sem`, `--sem-time-limit S` |
| Stage C | Symbolic all-threads checking (`leaneval --symb` / `symbcheck`) on partial Stage B launches | `--symbolic` |
| Stage D | Differential execution comparing GPU output (`metal_host.m`) against `leaneval` | `--diffexec`, `--no-diffexec` |
| Inter-dispatch | Checks cross-launch ordering and synchronization (`hazardcheck` / `hazardextcmd`) | `--no-hazard` |

## Requirements and installation

Requirements:
- Apple Silicon Mac on macOS 15+ with Xcode and the Metal toolchain (`xcrun metal --version`; on Xcode 26+, run `xcodebuild -downloadComponent MetalToolchain`).
- Non-system Python 3.11+ (`uv`, Homebrew, or conda). macOS SIP strips `DYLD_INSERT_LIBRARIES` from `/usr/bin/python3`, `/bin/`, `/usr/bin/`, `/System/`, `/Library/Developer/CommandLineTools/`, and hardened-runtime binaries (`check`/`record` exit `2`).
- Native Metal binaries (Swift, C++, Rust) and standalone `.metal`/`.metallib` files need no extra Python packages; install optional Python target frameworks (e.g. `mlx`, `torch`) in the same venv only when checking Python scripts. `python -m airlean` is equivalent to `airlean`.

| Install method | Lean binaries | Default output root | Notes |
|---|---|---|---|
| macOS arm64 wheel | Bundled stripped `airlean-bin` (~31 MB) + shims + CaDiCaL (SHA-256 stamped; no `elan`) | `~/Library/Caches/airlean` | `airlean setup --lean` verifies bundled hashes |
| Source checkout | Built locally via `airlean setup --lean` (requires `elan`; ~1.7 GB in `lean/.lake`) | `out/` | Re-run `airlean setup --lean` after `lean/` edits; stale/missing binaries exit `4` |
| Other wheel / sdist | None | `~/Library/Caches/airlean` | Every analysis command exits `4` |

Install from a source checkout and verify the host:

```bash
uv venv --python 3.12 .venv
uv pip install --python .venv/bin/python -e ".[test]"   # or `-e .` without AIRLean tests
.venv/bin/airlean setup --lean
.venv/bin/airlean doctor --probes
```

## Walkthrough

Run the built-in zero-dependency Lean 4 demo (proves `DEFINITE oob-write` on `airlean_demo_buggy`, reports `0` findings on `airlean_demo_fixed`, exits `0`):

```bash
airlean demo
```

Check a program, inspect the witness trace, verify the fix, and build reports on [examples/README.md](examples/README.md):

```bash
# 1. Record and analyse a buggy MLX kernel (.py auto-wraps with active non-SIP Python; exit 1)
airlean check --out out/recordings/walkthrough.jsonl --keep docs/examples/demo.py mlx-oob

# 2. Replay the witness threadgroup and test advisory AIR fixes in Stage B
airlean explain out/recordings/walkthrough.jsonl --seq 1 --patch

# 3. Re-check the fixed kernel (exit 0)
airlean check docs/examples/demo.py mlx-oob-fixed

# 4. Record once, analyse repeatedly with certificates, bundle, HTML report, and diff
airlean record out/recordings/bug.jsonl -- .venv/bin/python docs/examples/demo.py mlx-oob
airlean analyze out/recordings/bug.jsonl --witness out/results/bug-certs --json out/results/bug.json
airlean verify out/results/bug-certs/*.json
airlean export out/recordings/bug.jsonl --fingerprint <FP> --out out/results/bug-bundle
airlean report out/results/bug.json --format html:out/results/bug.html
airlean check --json out/results/fixed.json docs/examples/demo.py mlx-oob-fixed
airlean diff out/results/bug.json out/results/fixed.json

# 5. Formally prove a standalone kernel against a specification
airlean prove docs/examples/add.metal docs/examples/add.spec --conflicts 50000 --json
```

Reading output and coverage:
- Findings group by root cause and print tier (`[CONFIRMED]`, `[DEFINITE]`, `[SUSPECT]`), kind, kernel, owner label (`library NAME VER`, `your kernel`, `Apple framework`, `generated code`, etc.), witness `thread (tx, ty, tz) of threadgroup (gx, gy, gz)`, source/AIR line, Python call site when recorded, advice, and a 16-hex fingerprint (`id <FP>`). See [analyses.md](analyses.md) for tier semantics.
- Every run prints a Lean-computed coverage block (`no findings in N of M launches` counts only exact-input full-grid launches; AIRLean never prints "clean"). Unanalysed launches list their reason (`Apple code`, `tensor ops (OOB not checked)`, `unsupported construct`, `buffer too large`, `no AIR`, `budget`, `filtered`, etc.).
- Per-run canaries validate GPU validation and Stage B ordering in child processes (~1 s); a missed canary exits `4`. Stage A/B/C per-launch results cache under `<out>/cache/results/` unless `--no-cache` is set.
- `airlean check` deletes raw recordings when 0 findings are reported unless `--keep` is passed; recordings stay on findings, errors, or interrupts. Always synchronize (`mx.synchronize()`, `torch.mps.synchronize()`) before exit so snapshots stay valid.

## CLI reference

All 47 commands are parsed by Lean (`airlean --help` and `airlean <cmd> --help` print exact syntax). Pass `--` before a target command when specifying an explicit interpreter or native binary.

### Recording and analysis commands

| Command | Synopsis | Purpose |
|---|---|---|
| `check` | `airlean check [opts] [-- CMD ...]` | Record a program and run Stages A-D and inter-dispatch checks |
| `record` | `airlean record [opts] OUT.jsonl [-- CMD ...]` | Record compute launches to `OUT.jsonl` (`--out` alternative to positional) |
| `analyze` | `airlean analyze [opts] REC.jsonl` | Analyse a saved recording (alias `analyse`) |
| `env` | `airlean env [--out REC.jsonl]` | Print shell `export` lines for recording inside a subshell: `( eval "$(airlean env --out r.jsonl)"; cmd )` |
| `nan-origin` | `airlean nan-origin [opts] (REC.jsonl \| -- CMD ...)` | Find first launch producing NaN/Inf from finite inputs (`--instr` names offending AIR instructions) |
| `perf` | `airlean perf REC.jsonl [--no-gpu] [--json]` | Emit non-tiered performance facts (`perf-dead-write`, `perf-noop-write`, `perf-access`, `perf-occupancy`, `perf-simd-util`, `perf-time`) or `perf diff OLD NEW` |
| `diagnose` | `airlean diagnose REC.jsonl [--compare REC2] [--json]` | Non-tiered operational diagnostics (`gpu-timeout`, `resource-growth`, `kernel-selection-nondeterminism`, `zero-work-dispatch`, `threadgroup-underutilization`, `command-buffer-fragmentation`) |
| `merge` | `airlean merge SHARD1.json SHARD2.json [-o FILE] [--fail-on T]` | Merge `--shard K/N --json` reports, re-verify strong tiers via `verdictcheck`, and combine coverage |
| `stream` | `airlean stream DIR [--once \| --duration S] [--pattern G] [--settle S] [--poll-interval S] [--max-pending N]` | Incrementally analyse rotated recording segments in `DIR` (also accepts Stage A/B and budget flags) |

### Key recording and analysis flags

| Flag(s) | Scope | Meaning |
|---|---|---|
| `--out REC.jsonl`, `--keep` | `check`, `record` | Recording path; `--keep` retains recording on 0 findings |
| `-c`/`--code CODE`, `-q`/`--quiet`, `--timeout S` | `check`, `record` | Run Python snippet; silence child output; stop program after `S` s (SIGTERM then SIGKILL 5 s later) |
| `--resign-copy`, `--no-torch-mode`, `--no-snapshot` | `check`, `record` | Copy and ad-hoc re-sign hardened-runtime binary/`.app` in temp dir; disable PyTorch `TorchDispatchMode`; omit buffer snapshots (`record`) |
| `--live-validation` | `check` | Second pass under Metal shader and API validation (checks non-replayable MPS/MPSGraph/Core ML; preview) |
| `--allow-empty` | `check`, `analyze`, `record` | Exit `0` instead of `3` when 0 launches were recorded |
| `--no-gpu`, `--repeats N` | `check`, `analyze`, `kernel` | Skip Stage A; identical GPU replays for nondeterminism (default `3`, `0` = off) |
| `--no-sem`, `--workers N` | `check`, `analyze`, `kernel` | Skip Stage B; parallel Stage B worker count (default `8`) |
| `--sem-time-limit S`, `--budget DUR`, `--quick` | `check`, `analyze`, `kernel` | Per-signature Stage B limit (default `60` s); whole-run wall-clock budget (`30s`, `10m`, `1h`); `--quick` sets `10` s, `--max-per-kernel 2`, disables default Stage D sample |
| `--threadgroups all\|auto`, `--max-per-kernel N` | `check`, `analyze`, `kernel` | Full vs sampled TG coverage (default `all` for user kernels, `auto` else); cap signatures per kernel |
| `--symbolic`, `--no-hazard`, `--triage` | `check`, `analyze` | Run Stage C all-threads symbolic check; skip inter-dispatch checks; GPU-replay OOB `SUSPECT` findings |
| `--diffexec`, `--no-diffexec`, `--diffexec-max N`, `--diffexec-time-limit S` | `check`, `analyze` | Stage D GPU vs `leaneval` check (default runs 4-launch / 15 s sample; `--diffexec` checks up to `N`, default `50`, `60` s each) |
| `--apple-air`, `--target-profile SLUG` | `check`, `analyze` | Evaluate `/System/` Apple code (`SUSPECT`); check cross-GPU portability via `wavecheck portability_check` against a profile slug or `all` |
| `--kernel GLOB`, `--skip-kernel GLOB`, `--after-mark L`, `--before-mark L` | `check`, `analyze` | Repeatable kernel name globs and `mtlrec_mark(L)` launch window filters |
| `--preview`, `--all`, `--fail-on TIERS` | `check`, `analyze`, `kernel` | Allow preview checkers above `SUSPECT`; print `SUSPECT` findings; failing tiers (default `confirmed,definite`) |
| `--report FILE.md`, `--json [FILE]`, `--format FMT[:FILE]` | `check`, `analyze`, `kernel` | Markdown report; schema-v1 JSON (`-` or omitted writes stdout); repeatable output formats |
| `--suppress FILE`, `--witness DIR`, `--no-cache` | `check`, `analyze`, `kernel` | Suppression TOML (default `.airlean-suppress.toml`); write `DEFINITE` witness certificates; bypass result cache |
| `--changed-since REF`, `--new-since REF` | `check`, `analyze` | PR mode: skip unchanged kernels vs baseline `REF`; suppress findings already in `REF` at same/stronger tier |
| `--require-coverage F`, `--strict-complete`, `--compare-assumptions FILE` | `check`, `analyze`, `kernel` | Exit `3` if exact coverage `< F`; exit `3` if any active stage is `incomplete`/`not_run`; compare trust-assumption footprints |
| `--config FILE`, `--no-config`, `--debug` | config cmds / all | Explicit config path or disable auto-discovery; `--debug` prints full diagnostics on errors |
| `--precision`, `--perf`, `--diagnostics` | `analyze` | Shadow-precision search (`SUSPECT precision-loss`); attach non-tiered perf or diagnostics channel |
| `--resume [JOURNAL]`, `--shard K/N` | `analyze` | Per-launch checkpoint journal; deterministic 1-based shard `K` of `N` for `merge` |
| `--untrusted`, `--allow-gpu` | `analyze` | Validate recording, sandbox Metal toolchain via `sandbox-exec`, restrict metallibs to `libs/`, disable GPU unless `--allow-gpu` ([SECURITY.md](../.github/SECURITY.md)) |

### Output formats

Pass repeatable `--format FMT[:FILE]` to `check`, `analyze`, `kernel`, or `report` (omitting `:FILE` writes to stdout and routes other output to stderr):

| Format | Contents |
|---|---|
| `sarif` | SARIF 2.1.0 for GitHub Code Scanning (`CONFIRMED`/`DEFINITE` = `error`, `SUSPECT` = `note`, `partialFingerprints["airlean/v2"]`) |
| `junit` | JUnit XML with a `run` case plus one case per finding group (`CONFIRMED`/`DEFINITE` fail; `SUSPECT`/suppressed skip) |
| `github` | Up to 10 `::error` workflow annotations for unsuppressed `CONFIRMED`/`DEFINITE` groups + `$GITHUB_STEP_SUMMARY` Markdown |
| `suppress` | Draft `[[suppress]]` TOML rules for every unsuppressed finding |
| `markdown` | Standalone Markdown report with grouped findings, source/AIR excerpts, advice, and coverage table |
| `html` | Offline single-file HTML5 report (inline CSS, zero external assets) |
| `xcode` | Single-line Xcode Issue Navigator diagnostics (`/abs/path/file.metal:line:col: error\|warning: [AIRLean <TIER> <kind>] ...`) |

### Standalone kernels and formal verification

| Command | Synopsis and key flags | Purpose |
|---|---|---|
| `kernel` | `airlean kernel [FILE.metal\|.metallib] --kernel NAME --grid X[,Y,Z] --threadgroup X[,Y,Z] --buf NAME=SHAPE:DTYPE[:FILL]` | Check one `.metal` or `.metallib` launch. Also supports `--dispatch-kind threads\|threadgroups`, `--fc IDX=TYPE:VAL`, `--tgmem IDX=B`, `--tex IDX=WxH[:FMT[:TYPE]]`, `--auto`, `--abi-schema FILE`, `--tg-sweep`, `--spec LAUNCH.json`, `--batch SPECS.jsonl [--findings-v1]`, `--list-kernels`, `-I`, `-D`, `--std`, `--math-mode safe\|relaxed\|fast`, `--fp32-math`, `--compile-flag`, `--compile-commands`, `--xcconfig`, `--msl-matrix` (`--matrix-stds`, `--matrix-fast-math`, `--matrix-verify`, `--matrix-lean-parse`), `--watch` (`--watch-interval`, `--watch-include`), and standard stage/report flags |
| `prove` | `airlean prove FILE.metal SPEC [opts]` | Formally prove a kernel meets `SPEC` for all inputs and thread schedules via Lean `proveCheck` + CaDiCaL. Key flags: `-D`, `--fc`, `--jobs N`, `--slice`/`--no-slice`, `--no-cache`, `--cert DIR`, `--check-cert DIR`, `--gpu`, `--timeout S`, `--conflicts N`, `--only PAT`, `--max-unroll K`, `--equiv FILE2.metal`, `--equiv-tier bit-exact\|ideal-real`, `--kernel2 NAME`, `--uncompared NAME`, `--samples N`, `--seed N`, `--json` |
| `verify-opt` | `airlean verify-opt BASE.metal CAND.metal --kernel NAME --grid G --threadgroup TG --buf ... [opts]` | 4-tier Lean oracle (`OptGate`) for optimization loops: Tier 0 SHA-256 provenance (`--spec-sha256`) + `opt_lint`; Tier 1 Stage B + `--extra-shape`; Tier 2 concrete diff (`--atol`, `--rtol`, `--report-bound`, `--trace DIR`, `--cpu-ref PATH [--cpu-ref-symbol SYM]`, `--dual-ad`); Tier 3 `proveCheck --equiv` (`--equiv-tier bit-exact\|ideal-real\|bounded-error`, `--fp-cert`, `--skip-prove`). Also: `--kernel2`, `--uncompared`, `--spec`, `--mode strict\|fast`, `-D`, `--define2`, `--fc`, `--tgmem`, `-I`, `--no-fast-math`, `--timeout`, `--samples`, `--seed`, `--max-unroll`, `--reject-suspect`, `--reject-precision-risk`, `--allow-noop`, `--json` |
| `verify` | `airlean verify CERT.json [...] [--recording REC] [--max-bytes/steps/moves/trace/releases N]` | Replay `--witness DIR` certificates in Lean `airlean-check` |
| `verify-det` | `airlean verify-det FILE.ll [--mode strict\|bounded] [--json]` | Certify bit-exact DRF (`strict`) or bounded-drift float-atomic (`bounded`) determinism |
| `webgpu-gate` | `airlean webgpu-gate FILE.ll [--json]` | Naga/Tint WebGPU translated-AIR robustness and termination gate |
| `const-time` | `airlean const-time FILE.ll [--secret-buf NAME ...] [--json]` | Constant-time secret non-interference check (`SUSPECT` static leads, `DEFINITE` two-run witnesses) |
| `hw-litmus` | `airlean hw-litmus [--from-histogram FILE] [--profile SLUG] [--iterations N] [--runs N] [--kinds/scopes/orders/fences LIST] [--no-cache-thrash] [--json]` | Run Apple Silicon weak-memory litmus suite (`MP,SB,LB,IRIW,CoRR,WRC,RWC`) or evaluate offline histograms against `HwProfiles` ([apple-gpu.md](apple-gpu.md)) |
| `metallib-audit` | `airlean metallib-audit FILE.metallib [-k REGEX] [--kind KIND ...] [--no-lints] [--json]` | Whole-archive `.metallib` integrity (`MTLB`/`HASH`) and static AIR lint audit across all 9 shader kinds |
| `air-reduce` | `airlean air-reduce FILE.ll --target-line N [-o OUT.ll] [--function NAME] [--json]` | Minimize AIR `.ll` around 1-based line `N` while preserving CFG well-formedness |
| `check-batch-invariant` | `airlean check-batch-invariant B1.jsonl BK.jsonl [--batch-size K] [--json]` | Detect batch-size-dependent PSO, threadgroup, or non-linear grid changes (default `K=4`) |
| `verify-receipt` | `airlean verify-receipt RECEIPT.json [--json]` | Verify structural and SHA-256 digest integrity of a `verify-opt` receipt |
| `wavecheck` | `airlean wavecheck OP [JSON_FILE] [--json]` | Run any of the 57 compiled Lean Wave 1-9 checker ops directly (JSON via file or stdin) |

### Recording, reporting, and utility commands

| Command | Synopsis | Purpose |
|---|---|---|
| `rec` | `airlean rec ACTION [args...]` | Recording management group (7 subcommands below) |
| `rec info` | `airlean rec info REC.jsonl` | Summarize format version, sizes, processes, top kernels, snapshots, manifest, and notes |
| `rec validate` | `airlean rec validate REC.jsonl` | Validate every file and line against recording schema |
| `rec kernels` | `airlean rec kernels REC.jsonl [--top-n N]` | List recorded kernel launch counts |
| `rec redact` | `airlean rec redact REC.jsonl [--redact-payloads]` | Strip host paths, usernames, hostnames, secrets, and optionally large buffers |
| `rec rotate` | `airlean rec rotate PID [--recording BASE] [--to NEXT]` | Rotate a running recorded server's file via `SIGUSR1` |
| `rec pack` | `airlean rec pack REC.jsonl [--out PACK.tar.gz] [--redact-weights] [--weight-min-bytes 65536]` | Bundle redacted recording and non-system metallibs into portable `.tar.gz` |
| `rec unpack` | `airlean rec unpack PACK.tar.gz --out DIR` | Safely extract a packed recording archive |
| `osv` | `airlean osv ACTION [args...]` | Public known-bug feed group in OSV 1.6.0 schema ([bugs.md](bugs.md)) |
| `osv check` | `airlean osv check [--version LIB=VER ...] [--json] [--fail-on-match]` | Offline version check against known bugs (`--fail-on-match` exits `1`) |
| `osv export` | `airlean osv export [-o PATH] [--dir]` | Export public known bugs as OSV 1.6.0 JSON (`--dir` writes one file per bug) |
| `report` | `airlean report FINDINGS.json --format FMT[:FILE] [--diagnostics D] [--perf P]` | Render findings JSON into `sarif`, `junit`, `github`, `suppress`, `markdown`, `html`, or `xcode` |
| `diff` | `airlean diff A.json B.json [--fail-on T] [--fail-on-coverage-drop] [--include-suppressed] [--format text\|markdown] [--markdown FILE] [--max-baseline-age D] [--json]` | Compare two findings JSON files for new/resolved findings, tier moves, and coverage deltas |
| `explain` | `airlean explain REC.jsonl (--seq N \| --fingerprint ID) [--pid P] [--finding K] [--last 30] [--causal-slice] [--patch] [--preview] [--json]` | Replay witness threadgroup(s) and print executed AIR trace, causal slice, and advisory AIR patches |
| `export` | `airlean export REC.jsonl (--seq N \| --fingerprint ID) [--seq-b M [--relation R]] [--pid P] [--out DIR] [--air F] [--no-minimise] [--gputrace]` | Write standalone redacted repro bundle (`run.py`, buffers, kernel) or Xcode `.gputrace` |
| `report-fp` | `airlean report-fp REC.jsonl (--fingerprint ID \| --seq N) [--pid P] [--out DIR] [--air F] [--no-minimise] [--archive [FILE]]` | Build redacted false-positive report bundle ([analyses.md#false-positive-reports](analyses.md#false-positive-reports)) |
| `lint-report` | `airlean lint-report FINDINGS.json REPORT.md [--json]` | Validate Markdown report against `findings-v1` JSON ground truth (alias `report-lint`) |
| `setup` | `airlean setup [--lean] [--mlx-air VER ...] [--python PY ...] [--rebuild] [--force] [--jobs N]` | Build recorder dylib, verify toolchain/Python, measure GPU math tables, build/verify Lean binaries |
| `doctor` | `airlean doctor [--probes] [--json]` | Verify Metal toolchain, Apple GPU, hardware profile ([compat.md](compat.md)), recorder, Lean subcommands, CaDiCaL, and sandbox |
| `demo` | `airlean demo` | Run built-in Lean 4 buggy/fixed kernel pair |
| `selftest` | `airlean selftest [--full] [--conformance] [--no-gpu] [--share]` | Run `doctor --probes` plus bundled buggy/fixed gate or MSL/WGSL conformance suite |
| `init` | `airlean init [--ci] [--force] [--dir DIR]` | Detect project type and write `.airlean.toml` (and `.github/workflows/airlean.yml` with `--ci`) |
| `metal-info` | `airlean metal-info [--host-bin PATH] [--json]` | Query native Metal GPU properties via `airlean-metal-host` |
| `clean` | `airlean clean [--recordings] [--cache] [--results] [--older-than DAYS] [--yes]` | Dry-run by default; `--yes` removes selected disposable data under output root |
| `completion` | `airlean completion {bash,zsh,fish}` | Print shell completion script to stdout |

## Configuration

`check`, `analyze`, `kernel`, and `stream` auto-discover `.airlean.toml`, `airlean.toml`, or `[tool.airlean]` in `pyproject.toml` walking upward from cwd (override with `--config FILE` or `--no-config`). Per-command sub-tables (`[check]`, `[analyze]`, `[kernel]`, `[stream]`) are supported. CLI flags override config values, and repeatable CLI flags replace config lists.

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

Keys are long option names without `--` (booleans take `true`/`false`; `resume` takes a journal path). Disallowed keys: `code`, `out`, `json`, `report`, `help`, `debug`, `config`, `no-config`. Unknown keys or invalid values exit `2`.

### Suppression file

Loaded from `--suppress FILE` or `.airlean-suppress.toml` in cwd. Suppressed findings remain visible in text, JSON (`details.suppressed`), SARIF (`external`), and JUnit (skipped), are omitted from `xcode`/`suppress`/`github`, and never trigger exit `1`. Generate draft rules with `airlean report FINDINGS.json --format suppress`.

```toml
[[suppress]]
kind = "race"
kernel = "gemm_.*"                # full-match regex
library = "mlx"                   # optional, paired with versions
versions = ">=0.32, <0.33"        # >=, <=, >, <, ==, !=
reason = "benign: identical values written (issue 1234)"

[[suppress]]
fingerprint = "3f9c1e0a5b7d2c44"  # 16-hex fingerprint from --json
expires = "2027-06-01"            # optional YYYY-MM-DD
reason = "padded read; see kernels/pad.md"
```

Every rule requires `reason` plus either `fingerprint` or both `kind` and `kernel`. Expired rules warn and stop matching; unused active rules emit a staleness warning.

### Output directory and cache

The output root is `out/` in a source checkout, `~/Library/Caches/airlean` in a wheel install, or `$AIRLEAN_OUT`. It holds `recordings/` (disposable), `cache/` (rebuildable; per-run caches LRU-trimmed to `AIRLEAN_CACHE_MAX_GB`, default `5` GiB), and `results/` (reports, auto-saved `check/` JSONs, bundles; deleted only by `airlean clean --results --yes`).

### Environment variables

Column **Mode** under `check`/`record`: *used* (read by AIRLean), *yours* (forwarded to recorder), *set* (overwritten by CLI), *other* (other commands/tests).

| Variable | Meaning | Mode |
|---|---|---|
| `AIRLEAN_OUT` | Override output root (`out/` in checkout, `~/Library/Caches/airlean` in wheel) | used |
| `AIRLEAN_CACHE_MAX_GB` | LRU cap for rebuildable caches under `cache/` in GiB (default `5`, `0` = off) | used |
| `AIRLEAN_CACHE_MODE` | Result cache mode: `none`, `update` (default), `replay`, `rebuild`, `offline`, `cleanup` | used |
| `AIRLEAN_RECORD_MAX_BYTES` | Recording snapshot budget in bytes (default `1 GiB`, `0` = unlimited; forwarded as `MTLREC_MAX_BYTES`) | used |
| `AIRLEAN_NO_GPU`, `AIRLEAN_APPLE_AIR` | Non-empty disables Stage A (`--no-gpu`); `1` enables `/System/` AIR evaluation (`--apple-air`) | used |
| `AIRLEAN_NO_HOST_TABLES` | Non-empty disables host GPU math/reciprocal tables (`mathtab`/`rcp`; auto-set cross-chip) | used |
| `AIRLEAN_MEM_BUDGET_MB` | Stage B worker memory budget in MiB (default: dynamic up to 50% physical / 75% available RAM) | used |
| `AIRLEAN_CADICAL`, `ELAN_HOME` | Override `cadical` path; `elan` root (default `~/.elan`) for locating toolchain binaries | used |
| `AIRLEAN_PROVE_NO_CACHE`, `AIRLEAN_OPT_SPEC_SHA256` | Disable `prove` LRAT cache; pin expected spec SHA-256 for `verify-opt` | used / other |
| `AIRLEAN_REPLAY_MAX_BYTES\|MOVES\|RELEASES\|STEPS\|TRACE` | Safety caps for `airlean-check` witness replay (`verify`) | used |
| `AIRLEAN_PRIVATE_BUGS`, `AIRLEAN_CORPUS`, `AIRLEAN_BENCH_DIR` | Private bug folder; `setup --mlx-air` corpus dir; benchmark scratch dir | used / other |
| `AIRLEAN_SEAL_LOG`, `AIRLEAN_SEAL_NONCE`, `AIRLEAN_SEAL_REQUIRE_NONCE` | Verdict seal log (internal), optional replay nonce, and strict nonce enforcement (`1`/`true`) | set / used |
| `AIRLEAN_CANARY_BREAK`, `AIRLEAN_SYMB_DUMP`, `AIRLEAN_VERDICT_DUMP` | Test hooks (`validation`\|`stageb` canary fault; dump Stage C `.q` or verdict JSONL) | used |
| `NO_COLOR`, `GITHUB_STEP_SUMMARY` | Disable stderr ANSI escapes; Markdown summary target for `--format github` | used |
| `MTLREC_OUT`, `MTLREC_SNAPSHOT`, `MTLREC_AFTER`, `MTLREC_EVENTS` | Recording path; snapshot enable (`--no-snapshot` sets `0`); post-CB `.after.jsonl`; `.events.jsonl` | set |
| `MTLREC_GPU_SNAPSHOT`, `MTLREC_GPU_INFLIGHT`, `MTLREC_SNAPSHOT_PRIVATE` | `0` disables GPU snapshots (`2` cross-checks CPU); staging byte cap; `0` skips private-buffer blits | yours |
| `MTLREC_SNAPSHOT_MAX`, `MTLREC_SNAPSHOT_WINDOW` | Per-buffer snapshot cap (default 64 MiB); `0` disables windowing past cap | yours |
| `MTLREC_DEDUPE_N`, `MTLREC_KEEP_KERNELS` | Snapshots per signature (`2` in `check`, `0` = all); comma-separated globs always snapshotted | yours |
| `MTLREC_BLOB_FILE`, `MTLREC_BLOB_CODEC`, `MTLREC_BLOB_LEVEL` | Shared `.blobs` path; codec `auto\|zlib\|shuffle4-zlib\|shuffle2-zlib\|lz4`; zlib level `1..9` | yours |
| `MTLREC_CHILDREN`, `MTLREC_ROTATE_SIGNAL` | Child injection policy (`all`, `python`, `none`); `0` disables `SIGUSR1` rotation | yours |
| `MTLREC_GUARD`, `MTLREC_GPU_ERROR_STATUS`, `MTLREC_TRACE`, `MTLREC_CENSUS` | Opt-in `mprotect` guard; encoder error signposts; hooked-call trace; unhooked-call census | yours |
| `MTLREC_LIBDIR`, `MTLREC_TORCH_EXTENTS`, `MTLREC_TORCH_MODE`, `MTLREC_CPU_CHECK` | In-memory metallib dir; PyTorch tensor extents; dispatch mode (`--no-torch-mode` sets `0`); op CPU cross-check | set / yours |

## Exit codes

Precedence for `check` and `analyze` (computed in `airlean/errors.py`; first matching row wins):

| Code | Meaning |
|---|---|
| `2` | Usage error: unknown command/flag, invalid arg/config/suppression, missing recording, or unrecordable SIP/hardened-runtime executable |
| `1` | At least one unsuppressed finding matches `--fail-on` (default `confirmed,definite`); takes precedence over `3` and in-run `tool_failures` |
| `4` | Tool failure: missing Metal toolchain, missing/stale/crashed Lean binary, missing verdict seal, Lean refutation of a `DEFINITE` finding, worker pool died twice, missed canary, corrupt/unsupported recording, changed metallib, or unexpected `ToolError` |
| `3` | Untrustworthy run: program exited nonzero/signaled/timed out, Ctrl-C/SIGTERM, 0 launches recorded (without `--allow-empty`) or 0 analysed, missing GPU work (unclosed process, SIP child, late load, unrecorded Metal 4/ICB), recording gaps, `--require-coverage`/`--strict-complete` failed, or `--budget` exhausted |
| `0` | None of the above (no fail-on findings in analysed launches; inspect the coverage block) |

Other commands:

| Command(s) | Codes | Notes |
|---|---|---|
| `record` | `0`, `2`, `3`, `4` | `3` on program failure, `--timeout`, empty without `--allow-empty`, or recording gaps |
| `diff` | `0`, `1`, `2`, `3` | `1` on added finding or upward tier move in `--fail-on`; `3` on `--fail-on-coverage-drop` |
| `kernel`, `stream`, `merge` | `0`, `1`, `2`, `3`, `4` | Same precedence as `analyze` (`kernel --msl-matrix` exits `0`/`1`/`2`/`4`) |
| `verify`, `prove`, `verify-opt`, `verify-det`, `const-time` | `0`, `1`, `2`, `3`, `4` | `0` verified/proved/accept/certified/clean, `1` refuted/reject/leak, `3` unknown/unverified/suspect |
| `metallib-audit`, `hw-litmus`, `webgpu-gate`, `check-batch-invariant`, `selftest`, `osv check` | `0`, `1`, `2`, `4` | `1` on finding, rejection, mismatch, or `--fail-on-match` |
| `setup`, `doctor` | `0`, `4` | Warnings stay `0`; any failed check exits `4` |
| `rec validate`, `nan-origin` | `0`, `2`, `3`, `4` | `3` on incomplete recording (`rec validate`) or failed program (`nan-origin`) |
| All other commands (`demo`, `init`, `report`, `explain`, `export`, `report-fp`, `perf`, `diagnose`, `rec info\|kernels\|redact\|rotate\|pack\|unpack`, `osv export`, `air-reduce`, `lint-report`, `verify-receipt`, `metal-info`, `wavecheck`, `env`, `clean`, `completion`) | `0`, `2`, `4` | `0` on success (`perf` and `diagnose` never exit `1`) |

## Python API and pytest

The recorder dylib must load at process launch via `DYLD_INSERT_LIBRARIES` (`airlean env`, `airlean check`, or `pytest --airlean`); otherwise `airlean.check` and `airlean.capture` raise `NotRecordedError`. Linking `-lmtlrec` directly is unsupported. For Jupyter notebooks, write the cell to a `.py` file and invoke `!airlean check -q -- {sys.executable} cell.py`.

Frozen v1 Python API (`tests/api-v1.json`; pass defaulted arguments by keyword):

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

`check`/`capture` defaults to `Options(workers=1)` to avoid `spawn` re-importing unguarded `__main__` scripts; pass `Options(workers=8)` inside guarded entry points.

### The recorder's exported functions

C, C++, and Swift targets can look up these frozen symbols in `airlean/interpose.m` via `dlsym(RTLD_DEFAULT, ...)` with no link dependency:

| Signature | Meaning |
|---|---|
| `void mtlrec_mark(const char *label)` | Emit meta `mark` line at next dispatch `seq` |
| `long mtlrec_seq(void)` | Next dispatch `seq`, or `-1` when not recording |
| `void mtlrec_pause(void)`, `void mtlrec_resume(void)` | Nestable pause/resume on calling thread |
| `void mtlrec_extent_range(uint64_t buf, uint64_t offset, uint64_t nbytes)` | Push annotated range extent (`oob-annotated`) for `MTLBuffer` address `buf` |
| `void mtlrec_extent_range_end(uint64_t buf, uint64_t offset)` | Pop newest range of `buf` starting at `offset` |
| `int mtlrec_rotate(const char *path)` | Flush in-flight CBs (up to 5 s) and switch recording to `path` (`0` ok, `-1` not recording, `-2` busy/OOM, `-3` open error) |

### pytest plugin

Registered via the `airlean` `pytest11` entry point (`-p no:airlean` disables it). Idle unless `--airlean` is passed or a test carries `@pytest.mark.airlean`. If pytest was not started under the recorder, the plugin re-execs pytest automatically (with `pytest-xdist` `-n`, the controller restarts once with a shared blob store). Only each test's call phase is recorded.

| Option | Default | Meaning |
|---|---|---|
| `--airlean` | off | Check every test (otherwise only `@pytest.mark.airlean`) |
| `--airlean-fail-on TIERS` | `confirmed,definite` | Failing finding tiers |
| `--airlean-keep` | off | Retain per-test recordings under `<out>/recordings/pytest/` |
| `--airlean-json FILE`, `--airlean-sarif FILE`, `--airlean-html FILE` | none | Write aggregated schema-v1 JSON (with `nodeid`), SARIF 2.1.0, or offline HTML report |
| `--airlean-no-gpu`, `--airlean-no-hazard`, `--airlean-quick` | off | Disable Stage A; disable inter-dispatch checks; quick sampled mode |
| `--airlean-suppress FILE` | none | Apply suppression TOML file |

## CI, Xcode, and SwiftPM

### GitHub Action

The repository root provides a composite GitHub Action ([`action.yml`](../action.yml)) that runs `record`, `analyze` with SARIF 2.1.0 and `--format github`, uploads SARIF to Code Scanning, and enforces `fail-on`. Scaffold a workflow with `airlean init --ci`:

```yaml
name: Metal GPU Checks
on: { push: { branches: [main] }, pull_request: {} }
permissions: { contents: read, security-events: write }
jobs:
  airlean:
    runs-on: macos-26
    steps:
      - uses: actions/checkout@v7
      - uses: qwopqwop200/AIRLean@v1
        with: { command: .venv/bin/pytest tests/metal, fail-on: definite, upload-sarif: "true" }
```

| Input | Default | Meaning |
|---|---|---|
| `command` | *(required)* | Command to record (`shlex.split`, never shell `eval`; must be non-SIP) |
| `fail-on` | `"definite"` | Comma-separated tiers or `none` (maps exit `1` to `0`, still fails on `2`/`3`/`4`) |
| `upload-sarif` | `"true"` | Upload SARIF 2.1.0 via `github/codeql-action/upload-sarif` (`security-events: write`) |
| `python-version` | `"3.12"` | Non-system Python provisioned via `uv` for AIRLean |
| `extra-args` | `""` | Extra `analyze` flags (`--allow-empty` also forwards to `record`) |
| `airlean-version` | `""` | Package specifier (empty = latest `airlean`, or e.g. `1.4.0`, `.`) |
| `sarif-category` | `"airlean"` | SARIF upload category (use distinct values in matrix jobs) |
| `working-directory` | `"."` | Directory where `record` and `analyze` run |
| `no-gpu` | `"auto"` | `auto` checks `doctor --json` and passes `--no-gpu` when no Apple GPU exists; `true`/`false` forces it |

Outputs: `sarif-file`, `findings-file`, `exit-code`, `definite-count`, `confirmed-count`, `suspect-count` (excluding suppressed findings). Hosted `macos-26` VMs expose a paravirtual Metal device, so `no-gpu: auto` runs Stage B + inter-dispatch + optional Stage C (`extra-args: --symbolic`), reporting `DEFINITE`. Self-hosted Apple Silicon runners also run Stage A + Stage D (`CONFIRMED`); never attach self-hosted Macs to untrusted public-fork PR events.

### Frameworks, Xcode, and SwiftPM

`/usr/bin/swift` and `/usr/bin/xcodebuild` are SIP-protected; build native targets first and record the compiled binary or `.xctest` bundle (`xctest` is ad-hoc signed without hardened runtime; omit `--resign-copy`):

```bash
# MLX / PyTorch MPS / llama.cpp
airlean check --kernel 'custom_kernel_*' -- .venv/bin/python model.py
airlean check --no-torch-mode -- .venv/bin/python train_mps.py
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

For an Xcode **Run Script** build phase after **Compile Metal Sources** (Xcode strips Homebrew/`uv` from `PATH`):

```bash
#!/usr/bin/env bash
set -euo pipefail
export PATH="/opt/homebrew/bin:/usr/local/bin:${HOME}/.local/bin:${PATH}"
AIRLEAN="${SRCROOT}/.venv/bin/airlean"
METALLIB="${TARGET_BUILD_DIR}/${UNLOCALIZED_RESOURCES_FOLDER_PATH}/default.metallib"
[ -x "$AIRLEAN" ] && "$AIRLEAN" kernel "$METALLIB" --spec "${SRCROOT}/shaders/launch.json" --no-gpu --format xcode
```

## Troubleshooting

Run `airlean doctor --probes` first; it diagnoses most host and toolchain issues. All analyses run offline with zero telemetry ([compat.md#offline-operation-and-telemetry](compat.md#offline-operation-and-telemetry)).

| Symptom | Cause | Fix |
|---|---|---|
| `fail Metal toolchain` or every kernel `not analysed: no AIR` | Xcode Metal toolchain missing | Install Xcode and run `xcodebuild -downloadComponent MetalToolchain` |
| `fail Lean deciders` or exit `4` naming `setup --lean` | Lean binaries missing or stale | Run `airlean setup --lean` (checkout) or reinstall the macOS arm64 wheel |
| Warning that chip or macOS build is untested | Host not in `lean/profiles/*.json` ([compat.md](compat.md)) | Run `airlean doctor --probes`; chip-specific findings cap at `SUSPECT` |
| `recorded 0 launches` / exit `3` | No GPU work, or SIP/hardened runtime stripped `DYLD_INSERT_LIBRARIES` | Use `uv`/Homebrew/conda Python, or pass `--resign-copy` for signed binaries/`.app` bundles |
| Exit `3` (`run not trustworthy`) | Child failed/timed out, gaps, SIP child, `--budget`, or `--require-coverage` failed | Read the stderr `run not trustworthy:` note and fix the reported condition |
| Exit `4` (`tool failure`) | Missing tool, stale Lean binary, missed canary, corrupt recording, or changed metallib | Unset `MTL_SHADER_VALIDATION*`/`MTL_DEBUG_LAYER*`, run `rec validate`, or re-run with `--debug` |
| `not analysed: Apple code` | `/System/` framework shader (MPS/MPSGraph) | Stage A still replays exact inputs; use `check --live-validation` or `--apple-air` (`SUSPECT`) |
| `not analysed: tensor ops (OOB not checked)` | Metal 4 tensor op outside evaluator models ([apple-gpu.md](apple-gpu.md)) | GPU validation cannot catch tensor-op OOB; verify bounds manually or in unit tests |
| Many `part of the threadgroups` or `cut by the time or step limit` | Launch exceeded `--sem-time-limit` or sampled grid | Raise `--sem-time-limit S`, set `--threadgroups all`, or pass `--symbolic` for Stage C |
| PyTorch results differ only under recording | `TorchDispatchMode` routes composite ops through subclass path | Pass `--no-torch-mode` (or `MTLREC_TORCH_MODE=0`) |
| GitHub Actions ran with `--no-gpu` | Hosted `macos-26` VM has paravirtual Metal, not Apple GPU | Expected under `no-gpu: auto` (Stage B+C still report `DEFINITE`); use self-hosted Apple Silicon for Stage A |
| False positive at `CONFIRMED` or `DEFINITE` | AIRLean bug ([lean.md](lean.md)) | Run `airlean report-fp REC.jsonl --fingerprint ID` and file an issue ([analyses.md#false-positive-reports](analyses.md#false-positive-reports)) |
