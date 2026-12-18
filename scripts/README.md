# Scripts

Developer, CI, verification, and release scripts for AIRLean. Run scripts from the repository root
with the project's virtual environment (e.g., `.venv/bin/python scripts/...`). All Python scripts
keep their CLI under `if __name__ == "__main__":` (checked by
[tests/test_scripts.py](../tests/test_scripts.py)).

## CI & release gates

| Script | Purpose |
|---|---|
| [preflight.sh](preflight.sh) | Pre-merge gate (also run in CI): ruff, `prepublish_audit.py`, fast pytest suite on Python 3.11 & 3.13 under `out/preflight/`, toolchain and skip-baseline checks (`check_skips.py`), and `sanitize_recorder.sh` |
| [check_skips.py](check_skips.py) | Verifies recorded pytest skips (`AIRLEAN_SKIP_LOG`) against the allowed nodeid/glob lists in `tests/skip_baseline.json` (used by `preflight.sh` and `scheduled.py`) |
| [prepublish_audit.py](prepublish_audit.py) | Audits a directory or git-tracked tree for `upstream/` paths, machine-local paths, private repo names, secrets, personal emails, and unreported leads (`--fail-on-leads`) |
| [lean_forbidden.py](lean_forbidden.py) | Scans `lean/` and fails on forbidden constructs (`sorry`, `admit`, `native_decide`, `ofReduceBool`, `ofReduceNat`, `trustCompiler`, `skipKernelTC`, new `axiom`, `bv_decide`, `implemented_by`, `extern`, `unsafe`, or debug options) |
| [sanitize_recorder.sh](sanitize_recorder.sh), [tsan_stress.m](tsan_stress.m) | Builds `airlean/record/interpose.m` with ASan/UBSan and ThreadSanitizer (`tsan_stress.m`) and runs `clang --analyze` |
| [build_wheel.py](build_wheel.py) | Builds the `macosx_14_0_arm64` wheel bundling the 12 compiled Lean executables and MIT-licensed `cadical` (with `--verify-reproducible`, used by [.github/workflows/release.yml](../.github/workflows/release.yml)) |
| [generate_sbom.py](generate_sbom.py) | Generates a deterministic CycloneDX 1.5 SBOM and `SHA256SUMS.txt` from `pyproject.toml`, `uv.lock`, `lean/lean-toolchain`, and built release artifacts |

## Verification, snapshots & benchmarks

| Script | Purpose |
|---|---|
| [golden_update.py](golden_update.py) | Refreshes GPU-free golden verdict snapshots in `tests/golden/` (and report text snapshots with `--reports`); requires an entry under "Changes to findings" in [CHANGELOG.md](../CHANGELOG.md) |
| [gpu_gate.sh](gpu_gate.sh), [gpu_gate.py](gpu_gate.py) | Compares or updates (`--update`) GPU gate golden snapshots for bench bug cases and controls in `tests/golden/gpu/` and `bugdb/` |
| [ledger.py](ledger.py) | Runs and compares/updates (`--update`) the real-recording inference verdict ledger (`tests/golden/ledger.json`) across MLX, PyTorch MPS, and llama.cpp |
| [fp_sweep/](fp_sweep/run.py) | False-positive sweep running `airlean check --json` across small real MLX (`mlx_lm.py`, `mlx_ops.py`, `mlx_train.py`), PyTorch MPS (`torch_compile.py`, `torch_ops.py`, `torch_train.py`), and llama.cpp workloads |
| [flake_check.sh](flake_check.sh) | Runs solver-backed tests repeatedly under synthetic CPU load to confirm deterministic resource-bounded results |
| [parse_crosscheck.py](parse_crosscheck.py) | Cross-checks the Lean AIR parser (`airparse --json`, default) or reference parser (`--parser ref`) against `llvmlite` on `.ll` modules |
| [lean_interp_crosscheck.py](lean_interp_crosscheck.py) | Cross-checks compiled Lean decider binaries against `lake env lean --run` across golden cases (run in [.github/workflows/lean.yml](../.github/workflows/lean.yml)) |
| [lean_soak.py](lean_soak.py) | Adversarial input soak feeding mutated recordings, AIR `.ll` files, certificates, and JSON requests to all 12 compiled Lean executables |
| [lean_mutants.py](lean_mutants.py) | Mutant testing harness across all 12 Lean deciders/checkers (`Verdict/`, `Sem/`, `Coverage/`, `HazardRules`, `ApiRules`, `Fuzz/`, `Overflow/`, `Nan/`, `Rec/`, `AirCheck`, `Symb/`, `ProveCheck`; CI runs `--proof-only`) |
| [model_targets.py](model_targets.py) | Runs `airlean check` on model-level targets (`airlean/targets/models.py`) and prints a summary table |
| [upstream_suite.py](upstream_suite.py) | One-command runner to record, analyse, and baseline-diff upstream MLX, PyTorch `test_mps.py`, and llama.cpp `test-backend-ops` suites |
| [make_regression_fixtures.py](make_regression_fixtures.py) | Rebuilds the committed minimal dispatch/AIR fixtures in `tests/fixtures/regress/` |

## Maintainer & fuzzing utilities

| Script | Purpose |
|---|---|
| [scheduled.py](scheduled.py) | Orchestrates unattended scheduled verification, regression, and fuzzing jobs (see [docs/scheduled.md](../docs/scheduled.md)) |
| [launchd/airlean.scheduled.plist](launchd/airlean.scheduled.plist) | macOS `launchd` plist template for running `scheduled.py` daily |
| [airsmith_run.py](airsmith_run.py) | Long-running random-kernel (`airsmith`) fuzzing, planted-defect benchmark sweeps ([docs/benchmark.md](../docs/benchmark.md)), and compiler differential runs |
| [fuzz_large.py](fuzz_large.py) | Large-tensor (2^27 rows / 2^31 elements) subprocess fuzzing tests comparing GPU vs. CPU |
| [fuzz_recheck.py](fuzz_recheck.py) | Re-triages earlier fuzz findings from their seeds against current false-positive controls |
| [fuzz_versions.py](fuzz_versions.py) | Re-runs confirmed fuzz repro scripts across multiple library virtual environments via `airlean versions` |
| [venvs/](venvs/venv.txt) | Pinned requirement files (`venv.txt`, `mlx0325.txt`, `mlxmain.txt`, `mlxmain_irfftfix.txt`, `mlxlm0325.txt`, `torch215.txt`, `torchnightly.txt`, `hf215.txt`, `tinygrad.txt`) for recreating reference test environments (see [docs/reproduce.md](../docs/reproduce.md)) |
