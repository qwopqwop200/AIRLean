# Developer workflow, testing, and releasing

AIRLean's pipeline lives in compiled Lean 4 (`lean/`). Python (`airlean/`, `11` `.py` files,
`3,601` lines, stdlib-only) is restricted to the CLI/SDK launcher, `pytest --airlean`,
`airlean/interpose/` launcher, and `pyhook/`. See [usage.md](usage.md) for CLI usage,
[architecture.md](architecture.md) for pipeline internals, and
[.github/CONTRIBUTING.md](../.github/CONTRIBUTING.md) / [AGENTS.md](../AGENTS.md) for contributor
invariants.

## Lean binaries and subcommands

`lean/lakefile.toml` (`version = "2.2.0"`) builds three libraries (`AIRLean`, `Cmd`, and `CmdTest`
with `-O0` for fast C compilation) and two multicall binaries.

- `airlean-bin` (`lean/AirleanBin.lean`, `defaultTargets`, `244` reachable files / `90,523` lines)
  dispatches `20` subcommands (`airlean.lean.PROD_SUBCMDS`): `cli`, `nativecli`, `verdictcheck`,
  `coveragecheck`, `hazardcheck`, `nancheck`, `apicheck`, `symbcheck`, `fuzzcheck`,
  `overflowcheck`, `airlean-check`, `monitorcheck`, `leaneval`, `metallibparse`, `reportcmd`,
  `enginecmd`, `reccmd`, `hazardextcmd`, `explainperfcmd`, `utilcmd`.
- `airlean-test` (`lean/AirleanTest.lean`, outside `defaultTargets`) dispatches `13`
  test/generator subcommands (`accesscheck`, `evaltest`, `memcheck`, `recread`, `intcheck`,
  `boundsgen`, `airparse`, `grouptest`, `floatcheck`, `shadowcheck`, `symbenum`, `drtest`, and
  `native-suite` running `16` suites in `lean/CmdTest/NativeSuite*.lean`).

```bash
cd lean && lake build                              # AIRLean proofs + airlean-bin
cd lean && lake build airlean-test                 # airlean-test (including native-suite)
cd lean && lake exe airlean-test native-suite      # 16 compiled native Lean suites
cd lean && lake env lean AxiomAudit.lean           # 1,427 theorems, 75,089 constants
cd lean && lake env lean StatementsAudit.lean      # 60 headlines, 56 cited, 27,786 core, 17,108 user, 1,166 Cmd
python3 scripts/audit.py --forbidden lean          # scans all 399 .lean files + lakefile.toml
```

Set `AIRLEAN_DUMP_STATEMENT_CONTRACTS=1` with `StatementsAudit.lean` to emit
`STATEMENT_CONTRACT_JSON` and `STATEMENT_POLICY_JSON`. `airlean/lean.py` manages POSIX shims under
`lean/.lake/build/bin/` and validates `.airlean` SHA-256 stamps (Lean sources, binary,
`libleanshared.dylib`). Build the standalone Metal host (`lean/ffi/metal_host.m`, `5,746` lines,
outside Lean's TCB) with:

```bash
clang -fobjc-arc -O2 -Wall -Wextra -Werror \
  -framework Foundation -framework Metal \
  lean/ffi/metal_host.m -o out/bin/airlean-metal-host
```

## Scripts

Five scripts under `scripts/` (plus `scripts/tsan_stress.m`).

| Script | Purpose |
|---|---|
| `scripts/preflight.sh` | Pre-merge gate (`--only checks,tests,recorder`, `--py`, `--paths`). `recorder` runs ASan/UBSan, TSan (`scripts/tsan_stress.m`), and `clang --analyze` on `airlean/interpose/*.m`, plus ASan/UBSan, release build, and `clang --analyze` on `lean/ffi/metal_host.m` |
| `scripts/audit.py` | Hygiene audit (`--git-ref`, `--fail-on-leads`, `dist`), Lean lint (`MAX_PARTIAL_DEFS = 0` in `lean/AIRLean/`, `6` `partial def`s in `lean/Cmd/`, closed classifiers, fail-closed `Verdict/Seal.lean`, ratchets), `--statements-toml`, and `--forbidden lean` in all `399` `.lean` files |
| `scripts/lean_verify.py` | `crosscheck` (`27` JSON-RPC golden cases in `9` deciders plus `symbcheck`, `airlean-check`, and `verify_seals` vs `lake env lean --run`) and `mutants` (`67` decider mutants, with an `11`-mutant `--proof-only` CI subset) |
| `scripts/release.py` | `wheel` builds reproducible `macosx_15_0_arm64` wheel (stripped `airlean-bin`, `libleanshared.dylib`, Lean sources, `cadical`, `airlean-metal-host`). `homebrew` renders `Formula/airlean.rb` from a built wheel (`python3 scripts/release.py homebrew --wheel dist/airlean-<ver>-py3-none-macosx_15_0_arm64.whl -o Formula/airlean.rb`). `sbom` emits CycloneDX 1.5 SBOM + `SHA256SUMS.txt` |
| `scripts/sync_hw_profiles.py` | Regenerates or `--check`s `lean/AIRLean/Verdict/HwProfiles.lean` and [compat.md](compat.md#tested-hardware-profiles) from `lean/profiles/*.json` |

## Pre-flight and CI

`scripts/preflight.sh` runs three stages. `checks` runs `ruff check`, `AxiomAudit.lean` and
`audit.py --statements-toml` (`StatementsAudit.lean`) unless `AIRLEAN_SKIP_AXIOM_AUDIT=1`,
`audit.py` (including the Lean arch lint and `--forbidden` scan), and `sync_hw_profiles.py --check`. `tests` runs fast pytest in Python 3.11 and 3.13 venvs under
`out/preflight/` with `AIRLEAN_REQUIRE_TOOLCHAIN=1`, `--durations=25`, and zero-skip enforcement.
`recorder` runs ASan/UBSan, TSan via `tsan_stress.m`, and `clang --analyze`.

CI workflows live under `.github/workflows/` (GitHub-hosted `ubuntu-latest` and `macos-26` only,
never `self-hosted`).

- `ci.yml` runs `route` (`ubuntu-latest`) to classify changed paths. Docs/release-only PRs run
  `Checks, recorder & fuzzer (no GPU)` on `ubuntu-latest`, while code/Lean/recorder/schema/CI PRs route to
  one `macos-26` VM (`AIRLEAN_SKIP_AXIOM_AUDIT=1`, `native-suite`, `metal_host.m`, conditional
  `Recorder sanitizers`, Python 3.13 fast tests). `Lean proofs` (`ubuntu-latest`) runs in parallel
  on Lean/audit/verifier changes. It runs `audit.py --forbidden lean`, `lake build`,
  `AxiomAudit.lean`, `StatementsAudit.lean`, `leanchecker AIRLean`, `leanchecker Cmd`,
  `native-suite`, `lean_verify.py crosscheck`, and the `11`-mutant `lean_verify.py mutants --proof-only`
  subset.
- `retry-macos-queue.yml` retries `macos-26` jobs cancelled by 0-step queue timeouts up to 3 times.
- `external-kernel-verify.yml` is a weekly `ubuntu-latest` job running `leanchecker --fresh`, Rust
  `nanoda_lib` external kernel check (when `lean4export` builds on the pinned toolchain), and full
  `lean_verify.py mutants --proof-only`.
- `release.yml` builds and verifies the reproducible wheel (`release.py wheel` + `homebrew` + `sbom`) on
  `macos-26`, publishes the wheel to PyPI via trusted publishing with PEP 740 publish attestations
  (`attestations: true`), and in `github-release` generates build provenance
  (`actions/attest-build-provenance`) and CycloneDX SBOM (`actions/attest`) attestations before
  attaching `airlean.rb`, the wheel, SBOM, and checksums to the GitHub Release.

## Tests

```bash
.venv/bin/python -m pytest -m "not gpu and not corpus and not slow"  # fast pytest suite
.venv/bin/python -m pytest -m gpu                                     # Apple Silicon GPU tests
cd lean && lake exe airlean-test native-suite                         # 16 compiled Lean suites
```

Algorithmic tests live in `airlean-test native-suite` (`16` suites). Python tests focus on the
boundary (`tests/test_airlean.py`, `MIN_TEST_FUNCTIONS` ratcheted in `scripts/audit.py`).
`tests/conftest.py` builds/stamps `airlean-bin` and `airlean-test` once per session (or reuses
`AIRLEAN_PREBUILT_LEAN=1`). `tests/test_airlean.py` runs `native-suite`, audits, profile sync,
`tests/api-v1.json` contracts, fixture integrity, markdown link checks, zero-dep checks, CLI/format
E2E, `metal_host.m`, `airlean.check()` `NotRecordedError` guard, `airlean.check()`/`capture()` and
`pytest_plugin` option contracts (`tests/api-v1.json`) plus `pytest_terminal_summary` unit behavior,
and `airlean/interpose/` recording. The markers are `gpu`, `corpus`, `slow`, `toolchain`, `lean`,
and `airlean`.

## Releasing

To cut a `v2.Y.Z` release:

1. Bump `project.version` in `pyproject.toml`, `version` in `lean/lakefile.toml`, the version
   strings in `lean/Cmd/NativeCli.lean`, `lean/Cmd/NativeChecks.lean`, `lean/Cmd/UtilCmd.lean`,
   `lean/AIRLean/Native/Pipeline.lean`, and `lean/AIRLean/Report/ExplainCore.lean`, and the version
   assertions in `tests/test_airlean.py` (`test_v22_doctor_and_setup_libmtlrec_consistency`).
2. Run local Apple Silicon gates (required before tagging because GitHub-hosted `macos-26` CI runs with `AIRLEAN_NO_GPU=1` on paravirtual Metal).

   ```bash
   python3 scripts/audit.py --forbidden lean && python3 scripts/audit.py --fail-on-leads
   (cd lean && lake build AIRLean airlean-bin airlean-test && lake env lean AxiomAudit.lean && lake env lean StatementsAudit.lean && lake exe airlean-test native-suite)
   python3 scripts/lean_verify.py crosscheck && scripts/preflight.sh
   .venv/bin/python -m pytest -m "not corpus and not slow" && .venv/bin/airlean selftest
   ```

3. Run `scripts/release.py wheel --verify-reproducible`, trigger a `release.yml` TestPyPI dry run,
   install the wheel in a clean venv, and run `airlean doctor --probes` and `airlean selftest`.
4. Tag and push (`git tag -a v2.Y.Z -m "AIRLean v2.Y.Z" && git push origin v2.Y.Z`). For stable
   `v2.Y.Z` releases, move the floating `@v2` tag for `action.yml` ([usage.md](usage.md)).
   `release.yml` runs `twine check --strict`, `audit.py dist`, preflight, `leanchecker`, and
   `crosscheck`, then publishes the wheel, `airlean.rb`, CycloneDX 1.5 SBOM, and `SHA256SUMS.txt`.
5. Post-release: after `release.yml` publishes the GitHub Release, update `Formula/airlean.rb` from
   the published `airlean.rb` release asset (or run
   `python3 scripts/release.py homebrew --version 2.Y.Z --sha256 <published-sha256> -o Formula/airlean.rb`)
   and merge it in a follow-up PR to `main`.
