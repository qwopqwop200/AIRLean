# Developer workflow, testing, and releasing

AIRLean's CLI, recording reader, AIR evaluator, inter-dispatch analyzer, Wave 1-9 checkers,
report formatters, and verdict deciders live in compiled Lean 4 (`lean/`). Python (`airlean/`,
11 `.py` files, ~3.4k lines, zero third-party runtime dependencies) is restricted to the CLI/SDK
launcher, `pytest --airlean` plugin, `interpose.m` recorder launcher, and `pyhook/` tensor-extent
hooks. For end-user commands and environment variables, see [usage.md](usage.md).

- [Lean binaries and subcommands](#lean-binaries-and-subcommands)
- [Scripts](#scripts)
- [Pre-flight and CI](#pre-flight-and-ci)
- [Tests](#tests)
- [Releasing](#releasing)

## Lean binaries and subcommands

`lean/lakefile.toml` builds three libraries (`AIRLean`, `Cmd`, and `CmdTest` with
`moreLeancArgs = ["-O0"]` for fast C compilation of native tests) and two multicall binaries:

- **`airlean-bin`** (`lean/AirleanBin.lean`, `defaultTargets`, `321` reachable `.lean` files /
  `96,562` lines): dispatches **22 subcommands** matching `airlean.lean.PROD_SUBCMDS` / `EXES`:
  `cli`, `nativecli`, `verdictcheck`, `coveragecheck`, `hazardcheck`, `nancheck`, `apicheck`,
  `symbcheck`, `fuzzcheck`, `overflowcheck`, `airlean-check`, `monitorcheck`, `leaneval`,
  `proveCheck`, `metallibparse`, `wavecheck`, `reportcmd`, `enginecmd`, `reccmd`, `hazardextcmd`,
  `explainperfcmd`, `utilcmd`.
- **`airlean-test`** (`lean/AirleanTest.lean`, outside `defaultTargets`): dispatches **13
  test/generator subcommands**: `accesscheck`, `evaltest`, `memcheck`, `recread`, `intcheck`,
  `boundsgen`, `airparse`, `grouptest`, `floatcheck`, `shadowcheck`, `symbenum`, `drtest`, and
  `native-suite` (`37` compiled native Lean test suites in `lean/CmdTest/NativeSuite.lean` and
  `lean/CmdTest/NativeSuiteWaves.lean`, ~0.2 s CPU).

```bash
cd lean && lake build                              # AIRLean proofs + airlean-bin
cd lean && lake build airlean-test                 # airlean-test (including native-suite)
cd lean && lake exe airlean-test native-suite      # 37 compiled native Lean suites
cd lean && lake env lean AxiomAudit.lean           # 2,113 listed theorems, 106,409 constants
cd lean && lake env lean StatementsAudit.lean      # 77 headlines, 57 cited, 43,138 core, 1,752 Cmd
python3 scripts/audit.py --forbidden lean          # scans all 546 .lean files + lakefile.toml
```

Set `AIRLEAN_DUMP_STATEMENT_CONTRACTS=1` with `StatementsAudit.lean` to print machine-readable
`STATEMENT_CONTRACT_JSON` and `STATEMENT_POLICY_JSON` lines.

`airlean/lean.py` locates `airlean-bin` and `airlean-test`, creates POSIX shims under
`lean/.lake/build/bin/`, and checks freshness with `.airlean` SHA-256 bundle stamps (hashing Lean
sources, the executable, and `libleanshared.dylib`). The standalone Objective-C Metal host
(`lean/ffi/metal_host.m`) lives outside Lean's TCB and builds with:

```bash
clang -fobjc-arc -O2 -Wall -Wextra -Werror \
  -framework Foundation -framework Metal \
  lean/ffi/metal_host.m -o out/bin/airlean-metal-host
```

## Scripts

The 5 scripts under `scripts/` (plus `scripts/tsan_stress.m`):

| Script | Purpose |
|---|---|
| `scripts/preflight.sh` | Local and CI pre-merge gate (`--only checks,tests,recorder`, `--py`, `--paths`); `recorder` runs ASan/UBSan, TSan (`scripts/tsan_stress.m`), and `clang --analyze` on `airlean/interpose.m` |
| `scripts/audit.py` | Prepublish hygiene audit (`--git-ref`, `--fail-on-leads`, `dist`), Lean architecture lint (`MAX_PARTIAL_DEFS = 0`, `0` `register_simp_attr` under `lean/AIRLean/`, closed inductive classifiers, fail-closed `Verdict/Seal.lean`), and `--forbidden lean` scan across all `546` `.lean` files |
| `scripts/lean_verify.py` | `crosscheck` runs `28` golden cases across 10 compiled `airlean-bin` deciders against `lake env lean --run`; `mutants` runs the `67`-mutant campaign across Lean deciders (`--proof-only` 8-mutant subset in CI) |
| `scripts/release.py` | `wheel` builds the reproducible `macosx_15_0_arm64` wheel bundling stripped `airlean-bin` (`-Wl,-dead_strip -Wl,-x` + `strip -x`), `libleanshared.dylib`, Lean sources, and `cadical`; `sbom` emits CycloneDX 1.5 SBOM and `SHA256SUMS.txt` |
| `scripts/sync_hw_profiles.py` | Regenerates or `--check`s `lean/AIRLean/Verdict/HwProfiles.lean` and [compat.md](compat.md#tested-hardware-profiles) from `lean/profiles/*.json` |

## Pre-flight and CI

`scripts/preflight.sh` runs three stages:

- `checks`: `ruff check`, `scripts/audit.py --forbidden lean`, `lean/AxiomAudit.lean` and
  `lean/StatementsAudit.lean` (unless `AIRLEAN_SKIP_AXIOM_AUDIT=1`), `scripts/audit.py`, and
  `scripts/sync_hw_profiles.py --check`.
- `tests`: fast pytest suite (`-m "not gpu and not corpus and not slow"`) in per-version venvs
  under `out/preflight/` (default Python 3.11 and 3.13) with `AIRLEAN_REQUIRE_TOOLCHAIN=1`,
  `--durations=25`, and zero-skip enforcement.
- `recorder`: ASan/UBSan build of `airlean/interpose.m`, TSan stress test (`scripts/tsan_stress.m`),
  and `clang --analyze`.

CI workflows under `.github/workflows/`:

- **`.github/workflows/ci.yml`**:
  - `Route CI runner` (`route`) on `ubuntu-latest` classifies changed files. Non-Metal PRs
    (docs/release/hygiene) route `Checks, recorder & fuzzer (no GPU)` to `ubuntu-latest`; code,
    Lean, recorder, schema, or CI changes route it to one `macos-26` VM (preflight checks with
    `AIRLEAN_SKIP_AXIOM_AUDIT=1`, `airlean-test native-suite`, `metal_host.m`, conditional
    `Recorder sanitizers`, and Python 3.13 fast tests).
  - `Lean proofs` (`ubuntu-latest`) runs in parallel when `lean/**`, `airlean/lean.py`,
    `scripts/audit.py`, `scripts/lean_verify.py`, or `ci.yml` change: `audit.py --forbidden lean`,
    `lake build --quiet AIRLean airlean-bin airlean-test`, parallel `AxiomAudit.lean`,
    `StatementsAudit.lean`, `leanchecker AIRLean`, `leanchecker Cmd`, `airlean-test native-suite`,
    and `scripts/lean_verify.py crosscheck`, followed by `scripts/lean_verify.py mutants --proof-only`.
- **`.github/workflows/retry-macos-queue.yml`**: retries `macos-26` jobs cancelled by 0-step
  queue timeouts (up to 3 times).
- **`.github/workflows/release.yml`**: builds and verifies the reproducible wheel on `macos-26`
  (`scripts/release.py wheel` + `sbom`), then publishes to PyPI and GitHub Releases with build
  provenance and CycloneDX SBOM attestations.

## Tests

```bash
.venv/bin/python -m pytest -m "not gpu and not corpus and not slow"  # 32 fast tests, 0 skipped
.venv/bin/python -m pytest -m gpu                                     # Apple Silicon GPU tests
cd lean && lake exe airlean-test native-suite                         # 37 compiled Lean suites
```

Unit and algorithmic verification runs in the 37 compiled suites of `airlean-test native-suite`
(`lean/CmdTest/NativeSuite.lean` and `lean/CmdTest/NativeSuiteWaves.lean`). The Python layer under
`tests/` stays minimal (`32` fast tests, `1` slow audit test, `0` skipped):

- `tests/conftest.py`: builds and stamps `airlean-bin` and `airlean-test` once per session (or
  reuses prebuilt binaries under `AIRLEAN_PREBUILT_LEAN=1`); auto-skips `gpu` (`AIRLEAN_NO_GPU`)
  and `toolchain` (unless `AIRLEAN_REQUIRE_TOOLCHAIN=1`).
- `tests/test_airlean.py`: runs `airlean-test native-suite`, `audit.py --forbidden`, `audit.py`,
  `sync_hw_profiles.py --check`, binary freshness stamps, frozen `tests/api-v1.json` contracts
  (Python API, C recorder exports, CLI flags, pytest options), `tests/fixtures/regress/` integrity,
  markdown link checks, zero-dependency checks, CLI/exit-code/format E2E tests, `metal_host.m`,
  `airlean.check()`/`capture()`, `pytest --airlean`, `interpose.m` recording, and
  `@pytest.mark.slow` `test_axiom_and_statements_audit`.

Pytest markers: `gpu` (Metal device), `corpus` (external data), `slow` (> ~30 s), `toolchain`
(`xcrun metal`), `lean` (runs `lake`), and `airlean` (registered by `airlean/pytest_plugin.py`).

Differential evaluator verification runs through `scripts/lean_verify.py crosscheck` (`28` golden
cases across 10 `airlean-bin` deciders vs `lake env lean --run AirleanBin.lean <subcmd>`),
`airlean-test` standalone runners (`evaltest`, `memcheck`, `intcheck`, `floatcheck`, `grouptest`,
`shadowcheck`, `accesscheck`, `recread`, `airparse`, `symbenum`, `drtest`), and `airlean-bin
leaneval` (reading case directory paths on stdin and emitting per-case JSON verdicts on stdout).

## Releasing

Before pushing a `vX.Y.Z` tag:

1. Bump `project.version` in `pyproject.toml` and `version` in `lean/lakefile.toml`.
2. Run local Apple Silicon hardware gates and check for unexpected verdict moves:
   ```bash
   python3 scripts/audit.py --forbidden lean
   (cd lean && lake build AIRLean airlean-bin airlean-test && lake env lean AxiomAudit.lean && lake env lean StatementsAudit.lean)
   (cd lean && lake exe airlean-test native-suite)
   python3 scripts/lean_verify.py crosscheck
   scripts/preflight.sh
   .venv/bin/python -m pytest -m gpu
   python3 scripts/audit.py --fail-on-leads
   ```
3. Verify reproducible wheel packaging (`scripts/release.py wheel --verify-reproducible`), run a
   TestPyPI dry run via `release.yml` `workflow_dispatch`, install in a clean venv outside the
   checkout, and check `airlean doctor --probes` and `airlean selftest`.
4. Tag and push (`git tag -a vX.Y.Z -m "AIRLean vX.Y.Z" && git push origin vX.Y.Z`), and for
   stable `v1.Y.Z` releases move the floating `@v1` tag for `action.yml`
   ([usage.md](usage.md#github-action)). `release.yml` validates the wheel (`twine check --strict`,
   `audit.py dist`, preflight, `leanchecker`, `scripts/lean_verify.py crosscheck`), emits
   CycloneDX 1.5 SBOM + `SHA256SUMS.txt`, and publishes with attestations.
