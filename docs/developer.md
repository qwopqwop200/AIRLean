# Developer workflow, testing, and releasing

AIRLean's core engine, CLI, evaluator, inter-dispatch analyzer, Wave 1–9 checks, report
formatters, and verdict deciders live in compiled Lean 4 (`lean/`). Python (`airlean/`) is
restricted to the thin CLI/SDK launcher, `pytest --airlean` plugin, declarative hardware profiles
(`airlean/profiles/`), and `interpose.m` recorder launcher. For end-user commands (`check`,
`record`, `analyze`, `kernel`, `prove`, CI integration, and environment variables), see
[usage.md](usage.md).

- [Lean binaries and subcommands](#lean-binaries-and-subcommands)
- [Scripts](#scripts)
- [Pre-flight and CI](#pre-flight-and-ci)
- [Tests](#tests)
- [Releasing](#releasing)
- [Differential tests of the Lean evaluator](#differential-tests-of-the-lean-evaluator)

## Lean binaries and subcommands

`lean/lakefile.toml` builds three Lean libraries (`AIRLean`, `Cmd`, and `CmdTest` compiled with
`moreLeancArgs = ["-O0"]` for fast C compilation of the native test suites) and two multicall
executables:

- **`airlean-bin`** (`lean/AirleanBin.lean`, `defaultTargets`): dispatches **`22` compiled
  subcommands** matching `airlean.lean.PROD_SUBCMDS` / `EXES`:
  `cli`, `nativecli`, `verdictcheck`, `coveragecheck`, `hazardcheck`, `nancheck`, `apicheck`,
  `symbcheck`, `fuzzcheck`, `overflowcheck`, `airlean-check`, `monitorcheck`, `leaneval`,
  `proveCheck`, `metallibparse`, `wavecheck`, `reportcmd`, `enginecmd`, `reccmd`, `hazardextcmd`,
  `explainperfcmd`, `utilcmd`.
- **`airlean-test`** (`lean/AirleanTest.lean`): dispatches **`13` test and generator subcommands**:
  `accesscheck`, `evaltest`, `memcheck`, `recread`, `intcheck`, `boundsgen`, `airparse`,
  `grouptest`, `floatcheck`, `shadowcheck`, `symbenum`, `drtest`, and `native-suite` (`37`
  compiled native Lean test suites in `lean/CmdTest/NativeSuite.lean` and
  `lean/CmdTest/NativeSuiteWaves.lean`, running in ~0.2 s CPU).

```bash
cd lean && lake build                                # AIRLean proofs + airlean-bin
cd lean && lake build airlean-test                   # airlean-test (including native-suite)
cd lean && lake exe airlean-test native-suite        # 37/37 compiled native Lean suites
cd lean && lake env lean AxiomAudit.lean             # 2,082 listed theorems, 105,405 constants
cd lean && lake env lean StatementsAudit.lean        # 77 headline theorems, 57 cited, 43,371 core, 1,786 Cmd
python3 scripts/lean_forbidden.py lean               # zero sorry/admit/native_decide/extern/unsafe/...
```

Set `AIRLEAN_DUMP_STATEMENT_CONTRACTS=1` when running `StatementsAudit.lean` to emit
machine-readable `STATEMENT_CONTRACT_JSON`/`STATEMENT_POLICY_JSON` lines.

`airlean/lean.py` locates `airlean-bin` / `airlean-test`, generates POSIX shims under
`lean/.lake/build/bin/`, and checks freshness via `.airlean` SHA-256 bundle stamps (`bundle_stamp`,
hashing Lean sources, the executable, and `libleanshared.dylib`). The standalone Objective-C Metal
host bridge (`lean/ffi/metal_host.m`) lives strictly outside Lean's TCB and is compiled with
`clang -fobjc-arc -O2 -Wall -Wextra -Werror -framework Foundation -framework Metal lean/ffi/metal_host.m -o out/bin/airlean-metal-host`.

## Scripts

The `9` scripts under `scripts/` (plus `scripts/tsan_stress.m`):

| Script | Purpose |
|---|---|
| `scripts/preflight.sh` | Local and CI pre-merge gate (`--only checks,tests,recorder`, `--py`, `--paths`) |
| `scripts/audit.py` | Repository prepublish audit (tracked trees, archives/`.gz`, `--git-ref`, `--fail-on-leads`) + Lean architecture lint (`MAX_PARTIAL_DEFS = 0`, closed inductive classifiers, fail-closed `Verdict/Seal.lean`; `--arch-only` / `--no-wildcard`) |
| `scripts/build_wheel.py` | Builds the reproducible `macosx_15_0_arm64` wheel bundling stripped `airlean-bin` (`-Wl,-dead_strip -Wl,-x` + `strip -x`), `libleanshared.dylib`, Lean sources, and `cadical` |
| `scripts/generate_sbom.py` | Generates deterministic CycloneDX 1.5 SBOM and `SHA256SUMS.txt` |
| `scripts/lean_forbidden.py` | Scans all `483` `.lean` files and `lean/lakefile.toml` for forbidden constructs |
| `scripts/lean_interp_crosscheck.py` | Cross-checks 10 compiled `airlean-bin` deciders against `lake env lean --run` |
| `scripts/lean_mutants.py` | Mutant testing harness across Lean deciders/checkers (`--proof-only` subset in CI, full campaign weekly) |
| `scripts/sanitize_recorder.sh` | Builds `airlean/interpose.m` with ASan/UBSan, TSan (`scripts/tsan_stress.m`), and `clang --analyze` |
| `scripts/sync_hw_profiles.py` | Syncs or `--check`s `lean/AIRLean/Verdict/HwProfiles.lean` and `docs/compat.md` from `airlean/profiles/*.json` |

## Pre-flight and CI

`scripts/preflight.sh` bundles all pre-merge checks:

- `checks`: runs `ruff check`, `scripts/lean_forbidden.py lean`,
  `lean/AxiomAudit.lean` and `lean/StatementsAudit.lean` (when `AIRLEAN_SKIP_AXIOM_AUDIT != 1`),
  `scripts/audit.py`, and `scripts/sync_hw_profiles.py --check` in parallel.
- `tests`: runs the fast pytest suite (`-m "not gpu and not corpus and not slow"`) in per-version
  venvs under `out/preflight/` (default Python 3.11 and 3.13) with `AIRLEAN_REQUIRE_TOOLCHAIN=1`,
  `--durations=25` (warning on tests over 30 s), and zero-skip enforcement.
- `recorder`: runs `scripts/sanitize_recorder.sh`.

Repository CI workflows under `.github/workflows/`:

- **`.github/workflows/ci.yml`**:
  - `Route CI runner` (`route`) on `ubuntu-latest` inspects changed files: non-Metal PRs
    (docs/SBOM/hygiene) route straight to `ubuntu-latest`; all code, Lean, recorder, schema, or CI
    changes route `Checks, recorder & fuzzer (no GPU)` to a single `macos-26` VM (running preflight
    checks with `AIRLEAN_SKIP_AXIOM_AUDIT=1`, the Python 3.13 fast test suite, fuzzer FP guards
    when relevant, and conditional `Recorder sanitizers` when `recorder_changed == 'true'`).
  - `Tests (py3.13)` is a lightweight `ubuntu-latest` status gate (`needs: checks`) preserving the
    required branch-protection check name without consuming a second macOS VM.
- **`.github/workflows/lean.yml`** (`Lean proofs` on `ubuntu-latest`, triggered when `lean/**`,
  `airlean/lean.py`, `scripts/lean_*.py`, or `lean.yml` change): runs `lean_forbidden.py`,
  `lake build --quiet AIRLean airlean-bin airlean-test`, and an in-runner parallel stage running
  `AxiomAudit.lean`, `StatementsAudit.lean`, `leanchecker AIRLean`, `leanchecker Cmd`,
  `airlean-test native-suite`, and `scripts/lean_interp_crosscheck.py` (with `::group::` log
  sections and a `$GITHUB_STEP_SUMMARY` timing table), followed by the 8-mutant `--proof-only`
  subset of `scripts/lean_mutants.py`. On `main` pushes it also runs `warm-macos-lean-cache` to
  warm the `macos-26` Lean binary cache; on schedule (`cron: "0 4 * * 0"`) or `workflow_dispatch`
  it runs `mutants-weekly`.
- **`.github/workflows/retry-macos-queue.yml`**: retries `macos-26` runs cancelled by 0-step
  queue-acquisition timeouts (up to 3 retries).
- **`.github/workflows/release.yml`**: builds, verifies, attests, and publishes release wheels and
  SBOMs.

## Tests

```bash
.venv/bin/python -m pytest -m "not gpu and not corpus and not slow"   # fast E2E + contract + native-suite
.venv/bin/python -m pytest -m gpu                                      # needs an Apple Silicon GPU
cd lean && lake exe airlean-test native-suite                          # 37 compiled native Lean suites
```

All unit and algorithmic verification lives in the `37` compiled native Lean suites in
`lean/CmdTest/NativeSuite.lean` and `lean/CmdTest/NativeSuiteWaves.lean` (`airlean-test native-suite`).
The Python pytest suite consists of `3` root modules under `tests/` (`31` fast tests, `0` skipped):

- `tests/conftest.py`: `pytest_sessionstart` builds and stamps both `airlean-bin` (`22` subcommands)
  and `airlean-test` (`13` subcommands) before the first test when missing or stale (or reuses
  prebuilt binaries when `AIRLEAN_PREBUILT_LEAN=1`); `pytest_collection_modifyitems` auto-skips
  `gpu` (`AIRLEAN_NO_GPU`) and `toolchain` (unless `AIRLEAN_REQUIRE_TOOLCHAIN=1`).
- `tests/test_lean.py`: runs `airlean-test native-suite` (`37/37 passed`),
  `scripts/lean_forbidden.py`, `scripts/audit.py`, `scripts/sync_hw_profiles.py --check`,
  binary stamp freshness, frozen `tests/api-v1.json` contracts, `tests/fixtures/regress/` integrity,
  markdown link resolution, zero-dependency verification, and `@pytest.mark.slow`
  `test_axiom_and_statements_audit` (`AxiomAudit.lean` + `StatementsAudit.lean`).
- `tests/test_cli_and_host.py`: end-to-end CLI commands, exit codes, output formats, and standalone
  Objective-C Metal host bridge (`lean/ffi/metal_host.m`).
- `tests/test_sdk.py`: `airlean.check()` / `airlean.capture()`, `pytest --airlean`,
  and `interpose.m` recorder integration.

Markers: `gpu` (Metal device), `corpus` (uncommitted external data), `slow` (> ~30 s), `toolchain`
(`xcrun metal`), `lean` (runs `lake` directly), and `airlean`
(dynamically registered by `airlean/pytest_plugin.py`).

## Releasing

Checklist before pushing a `vX.Y.Z` tag:

1. **Version and release notes:** update `pyproject.toml` (`project.version`) and `lean/lakefile.toml`
   (`version`).
2. **Local hardware gates (Apple Silicon Mac):**
   ```bash
   python3 scripts/lean_forbidden.py lean
   (cd lean && lake build AIRLean airlean-bin airlean-test && lake env lean AxiomAudit.lean && lake env lean StatementsAudit.lean)
   cd lean && lake exe airlean-test native-suite && cd ..
   python3 scripts/lean_interp_crosscheck.py
   scripts/preflight.sh
   .venv/bin/python -m pytest -m gpu
   python3 scripts/audit.py --fail-on-leads
   ```
   Confirm zero failures and zero unexpected verdict moves (`scripts/preflight.sh` already runs
   `ruff`, `lean_forbidden.py`, `AxiomAudit.lean`, `StatementsAudit.lean`,
   `scripts/audit.py`, `scripts/sync_hw_profiles.py --check`, the Python 3.11 & 3.13 fast suites,
   and `sanitize_recorder.sh`; the standalone `audit.py --fail-on-leads` run adds `--fail-on-leads`).
3. **Wheel build & TestPyPI dry run:** `scripts/build_wheel.py` links `airlean-bin` against
   `libleanshared.dylib` with `-Wl,-dead_strip -Wl,-x` and runs `strip -x`, bundles Lean sources
   and `cadical`, and stamps `.airlean` SHA-256 digests (`--verify-reproducible` checks
   determinism). Configure PyPI and TestPyPI Trusted Publishing (OIDC) for
   `qwopqwop200/AIRLean` / `.github/workflows/release.yml`, trigger `release.yml` via
   `workflow_dispatch`, install the wheel in a fresh venv outside the checkout, and verify
   `airlean doctor --probes` and `airlean selftest`.
4. **Tag and publish:**
   ```bash
   git tag -a vX.Y.Z -m "AIRLean vX.Y.Z"
   git push origin vX.Y.Z
   ```
   For stable `v1.Y.Z` releases, update the floating `@v1` tag for the in-repo composite action
   (`action.yml`, [docs/usage.md](usage.md#github-action)).
   `release.yml` builds and verifies the reproducible `py3-none-macosx_15_0_arm64` wheel, checks it
   with `twine check --strict` and `audit.py dist`, runs preflight + `leanchecker` +
   `lean_interp_crosscheck.py`, generates a CycloneDX 1.5 SBOM + `SHA256SUMS.txt`
   (`scripts/generate_sbom.py`), and publishes to PyPI and GitHub Releases with build provenance
   and SBOM attestation (`shasum -a 256 -c SHA256SUMS.txt` and
   `gh attestation verify airlean-*.whl --repo qwopqwop200/AIRLean`).

---

## Differential tests of the Lean evaluator

AIRLean checks agreement between its Lean evaluator, compiled native binaries, and frozen
reference datasets through three mechanisms:

1. **Compiled vs. interpreter cross-check (`scripts/lean_interp_crosscheck.py`):** runs golden
   request payloads through both the compiled native `airlean-bin` binary and the Lean interpreter
   (`lake env lean --run AirleanBin.lean <subcmd>`) across 10 deciders (`verdictcheck`,
   `coveragecheck`, `fuzzcheck`, `apicheck`, `nancheck`, `hazardcheck`, `overflowcheck`,
   `symbcheck`, `airlean-check`, `proveCheck`) and verifies identical output.
2. **Compiled native test suites (`airlean-test native-suite`):** `37` suites in
   `lean/CmdTest/NativeSuite.lean` and `lean/CmdTest/NativeSuiteWaves.lean`, plus standalone
   `airlean-test` subcommands (`evaltest`, `memcheck`, `intcheck`, `floatcheck`, `grouptest`,
   `shadowcheck`, `accesscheck`, `recread`, `airparse`, `symbenum`, `drtest`).
3. **Committed evaluator differential dataset (`tests/data/leandiff.tar.gz`):** `93` self-contained
   launch cases (each directory containing `case.json`, `kernel.ll`, `aK.bin`, `outK.bin`, and
   `trace.json`) that can be fed line-by-line to `airlean-bin leaneval` (`lean/Cmd/LeanEval.lean`,
   optionally passing `--rcp FILE` for measured GPU reciprocal tables and `--math FILE` for
   measured transcendental tables).

`leaneval` reads case directory paths from standard input (one per line) and emits one JSON line
per case (`case`, `status` = `ok` | `unsupported` | `error`, `threadgroups`, `steps`,
`steps_per_threadgroup`, `memory`, `findings`, `inexact`, and optional `fault`), running
`Sem.Eval`, `Sem.GroupEval`, `Sem.EvalDriver`, `Sem.Concrete`, and `Sem.Finder`
([lean.md](lean.md)).
