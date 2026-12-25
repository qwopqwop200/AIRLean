# Scripts

Developer, CI, verification, and release scripts for AIRLean. Run scripts from the repository root
with the project's virtual environment (e.g., `.venv/bin/python scripts/...`). All Python scripts
keep their CLI under `if __name__ == "__main__":`.

## CI & release gates

| Script | Purpose |
|---|---|
| [preflight.sh](preflight.sh) | Pre-merge gate (also run in CI; supports `--only`, `--py`, and `--paths`): ruff, `uv lock --check`, `lean_forbidden.py`, `lean/AxiomAudit.lean`, `lean/StatementsAudit.lean`, `prepublish_audit.py`, `arch_lint.py`, `sync_hw_profiles.py --check`, fast pytest suite in per-version venvs under `out/preflight/`, toolchain and skip-baseline checks (`check_skips.py`), and `sanitize_recorder.sh` |
| [arch_lint.py](arch_lint.py) | Lean architecture linter: enforces zero `partial def` declarations under `lean/AIRLean/`, closed inductive classifiers with no wildcard `_` arms, and fail-closed `Verdict/Seal.lean` dispatch |
| [build_native_host.sh](build_native_host.sh) | Compiles the standalone Objective-C Metal host bridge (`lean/ffi/metal_host.m`) into `out/bin/airlean-metal-host` (kept strictly outside Lean 4's TCB) |
| [sync_hw_profiles.py](sync_hw_profiles.py) | Regenerates or `--check`s `lean/AIRLean/Verdict/HwProfiles.lean` and the hardware table in `docs/compat.md` from `airlean/hw/profiles/*.json` |
| [check_skips.py](check_skips.py) | Verifies recorded pytest skips (`AIRLEAN_SKIP_LOG`) against the allowed nodeid/`*`-glob lists in `tests/skip_baseline.json` (used by `preflight.sh`) |
| [prepublish_audit.py](prepublish_audit.py) | Audits a directory, git-tracked tree, or `--git-ref` (recursively scanning archives and `.gz` files) for forbidden top-level paths (`FORBIDDEN_TOP_DIRS`), machine-local paths, private repo names, secrets, personal emails, and unreported leads (`--fail-on-leads`) |
| [lean_forbidden.py](lean_forbidden.py) | Scans `lean/` (including `lean/lakefile.toml`) and fails on forbidden constructs (`sorry`, `sorryAx`, `mkSorry`, `byAsSorry`, `admit`, `admitGoal`, `native_decide`, `ofReduce*` (`ofReduceBool`, `ofReduceNat`), `trustCompiler`, `skipKernelTC`, new `axiom`/`axiomDecl`, `addDecl`, `addAndCompile`, `addDeclWithoutChecking`, `bv_decide`, `csimp`, `implemented_by`, `extern`, `unsafe`, or `debug.*` options) |
| [sanitize_recorder.sh](sanitize_recorder.sh), [tsan_stress.m](tsan_stress.m) | Builds `airlean/record/interpose.m` with ASan/UBSan and runs ThreadSanitizer (`tsan_stress.m`) and `clang --analyze` |
| [build_wheel.py](build_wheel.py) | Builds the `macosx_15_0_arm64` wheel bundling the stripped `airlean-bin` multicall Lean binary (`22` subcommands in `airlean.lean.exe.PROD_SUBCMDS`, linked with `-Wl,-dead_strip -Wl,-x` and `strip -x`), `libleanshared.dylib`, Lean sources, MIT-licensed `cadical`, and third-party licenses (supports `--verify-reproducible`, `--allow-dirty`, and `--readme-ref`; used by [.github/workflows/release.yml](../.github/workflows/release.yml)) |
| [generate_sbom.py](generate_sbom.py) | Generates a deterministic CycloneDX 1.5 SBOM and `SHA256SUMS.txt` from `pyproject.toml`, `uv.lock`, `lean/lean-toolchain`, and built release artifacts (hashing `libmtlrec.dylib` and wheel-bundled Lean binaries/`libleanshared.dylib`; supports repeatable `--artifacts-dir` and `--checksums`; used by [.github/workflows/release.yml](../.github/workflows/release.yml)) |

## Lean verification & cross-checks

| Script | Purpose |
|---|---|
| [lean_interp_crosscheck.py](lean_interp_crosscheck.py) | Cross-checks 10 compiled `airlean-bin` decider subcommands (`verdictcheck`, `coveragecheck`, `fuzzcheck`, `apicheck`, `nancheck`, `hazardcheck`, `overflowcheck`, `symbcheck`, `airlean-check`, `proveCheck`) against `lake env lean --run` across golden cases (run in [.github/workflows/lean.yml](../.github/workflows/lean.yml) and [.github/workflows/release.yml](../.github/workflows/release.yml)) |
| [lean_mutants.py](lean_mutants.py) | Mutant testing harness across Lean deciders and checkers (`Verdict/`, `Sem/`, `Coverage/`, `Hazard/`, `Api/`, `Fuzz/`, `Overflow/`, `Nan/`, `Rec/`, `Symb/`, and `Cmd/`); CI runs an 8-mutant `--proof-only` subset on push/PR and the full mutant campaign weekly in [.github/workflows/lean.yml](../.github/workflows/lean.yml) |
