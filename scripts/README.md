# Scripts

Developer, CI, verification, and release scripts for AIRLean. Run scripts from the repository root
with the project's virtual environment (e.g., `.venv/bin/python scripts/...`). All Python scripts
keep their CLI under `if __name__ == "__main__":` (checked by
[tests/cli/test_scripts.py](../tests/cli/test_scripts.py)).

## CI & release gates

| Script | Purpose |
|---|---|
| [preflight.sh](preflight.sh) | Pre-merge gate (also run in CI; supports `--only`, `--py`, and `--paths`): ruff, `uv lock --check`, `lean_forbidden.py`, `lean/AxiomAudit.lean`, `prepublish_audit.py`, `arch_lint.py`, `sync_hw_profiles.py --check`, fast pytest suite in per-version venvs under `out/preflight/`, toolchain and skip-baseline checks (`check_skips.py`), and `sanitize_recorder.sh` |
| [arch_lint.py](arch_lint.py) | Architecture & packaging boundary linter: Lean `partial def` ratchet, shipped-vs-dev wheel import boundary, and `ToolError`/`Mismatch` re-raise pairing |
| [sync_hw_profiles.py](sync_hw_profiles.py) | Regenerates or `--check`s `lean/AIRLean/Verdict/HwProfiles.lean` and the hardware table in `docs/compat.md` from `airlean/hw/profiles/*.json` |
| [hw_profile.py](hw_profile.py) | Generates a draft declarative Apple Silicon hardware profile JSON from local probes or results (supports `--detect`, `--fast`, and `--from-results`; `--write` writes under `airlean/hw/profiles/` and auto-syncs `HwProfiles.lean` and `docs/compat.md`) |
| [check_skips.py](check_skips.py) | Verifies recorded pytest skips (`AIRLEAN_SKIP_LOG`) against the allowed nodeid/`*`-glob lists in `tests/skip_baseline.json` (used by `preflight.sh` and `scheduled.py`) |
| [prepublish_audit.py](prepublish_audit.py) | Audits a directory, git-tracked tree, or `--git-ref` (recursively scanning archives and `.gz` files) for forbidden top-level paths (`FORBIDDEN_TOP_DIRS`), machine-local paths, private repo names, secrets, personal emails, and unreported leads (`--fail-on-leads`) |
| [lean_forbidden.py](lean_forbidden.py) | Scans `lean/` (including `lean/lakefile.toml`) and fails on forbidden constructs (`sorry`, `sorryAx`, `mkSorry`, `byAsSorry`, `admit`, `admitGoal`, `native_decide`, `ofReduce*` (`ofReduceBool`, `ofReduceNat`), `trustCompiler`, `skipKernelTC`, new `axiom`/`axiomDecl`, `addDecl`, `addAndCompile`, `addDeclWithoutChecking`, `bv_decide`, `csimp`, `implemented_by`, `extern`, `unsafe`, or `debug.*` options) |
| [sanitize_recorder.sh](sanitize_recorder.sh), [tsan_stress.m](tsan_stress.m) | Builds `airlean/record/interpose.m` with ASan/UBSan and runs ThreadSanitizer (`tsan_stress.m`) and `clang --analyze` |
| [build_wheel.py](build_wheel.py) | Builds the `macosx_15_0_arm64` wheel bundling the `airlean-bin` multicall Lean binary (12 runtime decider shims), `libleanshared.dylib`, Lean sources, MIT-licensed `cadical`, and third-party licenses (supports `--verify-reproducible`, `--allow-dirty`, and `--readme-ref`; used by [.github/workflows/release.yml](../.github/workflows/release.yml)) |
| [generate_sbom.py](generate_sbom.py) | Generates a deterministic CycloneDX 1.5 SBOM and `SHA256SUMS.txt` from `pyproject.toml`, `uv.lock`, `lean/lean-toolchain`, and built release artifacts (hashing `libmtlrec.dylib` and wheel-bundled Lean binaries/`libleanshared.dylib`; supports repeatable `--artifacts-dir` and `--checksums`; used by [.github/workflows/release.yml](../.github/workflows/release.yml)) |
| [update_homebrew_formula.py](update_homebrew_formula.py) | Renders or `--check`s `packaging/homebrew/airlean.rb` from `--wheel-path` or `--wheel-sha256` (used by [.github/workflows/release.yml](../.github/workflows/release.yml)) |

## Verification, snapshots & benchmarks

| Script | Purpose |
|---|---|
| [golden_update.py](golden_update.py) | Refreshes GPU-free golden verdict snapshots in `tests/golden/` (and report text snapshots with `--reports`); note intentional verdict changes in the PR and release notes |
| [gpu_gate.sh](gpu_gate.sh), [gpu_gate.py](gpu_gate.py) | Compares or updates (`--update`) GPU gate golden snapshots for bench bug cases and controls in `tests/golden/gpu/` (and optional `bugdb/` when present) |
| [ledger.py](ledger.py) | Runs and compares/updates (`--update`) the real-recording inference verdict ledger (`tests/golden/ledger.json`) across MLX, PyTorch MPS, and llama.cpp |
| [fp_sweep/](fp_sweep/run.py) | False-positive sweep running `airlean check --json` across small real MLX (`mlx_lm.py`, `mlx_ops.py`, `mlx_train.py`), PyTorch MPS (`torch_compile.py`, `torch_ops.py`, `torch_train.py`), and llama.cpp workloads |
| [parse_crosscheck.py](parse_crosscheck.py) | Cross-checks the Lean AIR parser (`airparse --json`, default) or reference parser (`--parser ref`) against `llvmlite` on `.ll` modules |
| [lean_interp_crosscheck.py](lean_interp_crosscheck.py) | Cross-checks 10 compiled `airlean-bin` decider subcommands (excluding `monitorcheck` and `leaneval`) against `lake env lean --run` across golden cases (run in [.github/workflows/lean.yml](../.github/workflows/lean.yml) and [.github/workflows/release.yml](../.github/workflows/release.yml)) |
| [lean_soak.py](lean_soak.py) | Adversarial input soak feeding mutated recordings, AIR `.ll` files, certificates, and JSON requests to all 12 runtime Lean deciders (`airlean-bin`) |
| [lean_mutants.py](lean_mutants.py) | Mutant testing harness across all 12 runtime Lean deciders/checkers (`Verdict/`, `Sem/`, `Coverage/`, `HazardRules`, `ApiRules`, `Fuzz/`, `Overflow/`, `Nan/`, `Rec/`, `AirCheck`, `Symb/`, `SymbCheck`, `ProveCheck`; CI runs an 8-mutant `--proof-only` subset on push/PR and the full 60-mutant campaign weekly) |
| [prove_mutants.py](prove_mutants.py) | Mutant testing harness for `airlean prove` soundness gates (`lean/AIRLean/Prove/Goal.lean` and `lean/Cmd/ProveCheck.lean`) |
| [model_targets.py](model_targets.py) | Runs `airlean check` on model-level targets (`airlean/targets/models.py`) and prints JSON-lines results |
| [upstream_suite.py](upstream_suite.py) | One-command runner to record, analyse, and baseline-diff upstream MLX, PyTorch `test_mps.py`, and llama.cpp `test-backend-ops` suites |
| [make_regression_fixtures.py](make_regression_fixtures.py) | Rebuilds the committed minimal dispatch/AIR fixtures in `tests/fixtures/regress/` |

## Maintainer & fuzzing utilities

| Script | Purpose |
|---|---|
| [scheduled.py](scheduled.py) | Orchestrates unattended local verification, regression, and fuzzing jobs (see [Scheduled runs](#scheduled-runs)) |
| [launchd/airlean.scheduled.plist](launchd/airlean.scheduled.plist) | macOS `launchd` plist template for running `scheduled.py` daily |
| [airsmith_run.py](airsmith_run.py) | Long-running random-kernel (`airsmith`) fuzzing, planted-defect benchmark sweeps ([docs/benchmark.md](../docs/benchmark.md)), and compiler differential runs |
| [fuzz_versions.py](fuzz_versions.py) | Re-runs confirmed fuzz repro scripts across multiple library virtual environments via `airlean dev versions` |
| [venvs/](venvs/venv.txt) | Pinned requirement files (`venv.txt`, `mlx0325.txt`, `mlxmain.txt`, `mlxmain_irfftfix.txt`, `mlxlm0325.txt`, `torch215.txt`, `torchnightly.txt`, `hf215.txt`, `tinygrad.txt`) for recreating reference test environments (see [docs/benchmark.md](../docs/benchmark.md#reproducing-the-results)) |

## Scheduled runs

`scripts/scheduled.py` runs AIRLean's long-running checks unattended on a local Apple silicon Mac
via macOS `launchd` (`scripts/launchd/airlean.scheduled.plist`, opt-in; nothing leaves the machine):

| Job | Due | Chunks |
|---|---|---|
| `apple` | once per macOS build and Metal compiler | `airlean doctor --probes`; `eval/research/run_probes.py --compare --fast`; 30 min airsmith; GPU gate diffexec cases; 30 min boundary fuzz on newest PyTorch hunt build |
| `nightly` | once a day | `-m "not gpu"` suite; `airparse` vs `llvmlite`; Lean soak & mutants; `leandiff`; 10 min airsmith; GPU gate (one case per chunk) |
| `gpu-suite` | once per ISO week | each GPU test file under `sys.monitoring` self-coverage (enforcing `tests/skip_baseline.json["gpu"]`) |
| `canary` | once per ISO week | `airlean dev hunt run` for newest MLX release and PyTorch nightly, plus `airlean check` on `examples/{mlx,torch}_oob*.py` |

Rules: waits for 1-minute load `<= --max-load`, acquires `$AIRLEAN_GPU_LOCK`, respects `--hours`
(default 7), `--require-ac`, and `--min-free-gb` (default 30), isolates per-chunk `TMPDIR`, and
writes local reports under `out/results/scheduled/reports/`.

```bash
.venv/bin/python scripts/scheduled.py --dry-run
.venv/bin/python scripts/scheduled.py --only canary
.venv/bin/python scripts/scheduled.py --only nightly --force --hours 1

# Optional launchd install (01:30 under caffeinate -i, AC power only):
mkdir -p out/results/scheduled
sed -e "s|@REPO@|$PWD|g" -e "s|@HOME@|$HOME|g" scripts/launchd/airlean.scheduled.plist \
    > ~/Library/LaunchAgents/local.airlean.scheduled.plist
launchctl bootstrap gui/$(id -u) ~/Library/LaunchAgents/local.airlean.scheduled.plist
```
