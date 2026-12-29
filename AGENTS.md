# AGENTS.md

Agent instructions for AIRLean. For human contributors, see [.github/CONTRIBUTING.md](.github/CONTRIBUTING.md).

## Core invariants

| Invariant | Rule |
|---|---|
| Zero false positives | Every `CONFIRMED` or `DEFINITE` finding must be a real bug within the trust base, recorded launch, and active hardware profile. Treat any false positive as a bug and judge every change against this rule first. |
| No deceptive implementations | Never fake a passing check, forge a seal, bypass an independent decider, stub a command, silently ignore a CLI flag, swallow an error, write a tautological theorem, or weaken a test/guard to get green CI. If a check cannot run honestly, fail closed (`not_run` / `incomplete` / `unsupported` / non-zero exit) and report the blocker. |
| Lean-native core | CLI parsing, recording reading, AIR compilation/disassembly, Stage B/C evaluation, Stage A/D Metal host coordination, inter-dispatch hazards, differential fuzzing, reporting, caching, and verdicts live in compiled Lean 4 (`airlean-bin` with `20` subcommands, `airlean-test` with `13` subcommands, and `lean/ffi/metal_host.m` outside Lean's TCB, with zero `lake env lean --stdin` in production). Python (`airlean/`, `11` `.py` files, `3,601` lines, stdlib-only, zero PyObjC/numpy deps) is restricted to the frozen CLI/SDK launcher, `airlean/interpose/` launcher, and `pyhook/`. Never add a Python fallback for a Lean decision. Unconfirmed findings stay `SUSPECT`. Missing or stale Lean binaries exit `4`. Read [docs/architecture.md](docs/architecture.md) before changing the pipeline. |

## Setup & verification

Requires Apple Silicon, macOS 15+, Xcode's Metal toolchain, non-SIP Python 3.11+ (`/usr/bin/python3` cannot be recorded), and `elan`.

```bash
uv venv --python 3.12 .venv
uv pip install --python .venv/bin/python -e ".[test]"
.venv/bin/airlean setup --lean
```

```bash
.venv/bin/python -m pytest -m "not gpu and not corpus and not slow"              # fast pytest suite
.venv/bin/python -m pytest tests/test_airlean.py                                # after editing any .md
cd lean && lake build airlean-test && lake exe airlean-test native-suite        # 16 native Lean suites
cd lean && lake build && lake env lean AxiomAudit.lean && cd .. && python3 scripts/audit.py --statements-toml  # after lean/ edits
python3 scripts/audit.py --forbidden lean                                       # after lean/ edits
python3 scripts/audit.py && scripts/preflight.sh                                # before pushing
```

`tests/conftest.py` builds needed Lean binaries automatically. Run `.venv/bin/python -m pytest -m gpu` and `airlean selftest` when touching recording, replay, `metal_host.m`, or verdicts. Set `AIRLEAN_DUMP_STATEMENT_CONTRACTS=1` with `StatementsAudit.lean` for `STATEMENT_CONTRACT_JSON`.

## Repository map

| Path | Contents |
|---|---|
| `lean/AIRLean/`, `lean/Cmd/`, `lean/CmdTest/`, `lean/ffi/` | Lean 4 engine with `399` `.lean` files (`152,607` lines total). Breakdown is `359` files / `139,787` lines in `lean/AIRLean/`, `33` files / `8,114` lines in `lean/Cmd/`, `2` files / `1,741` lines in `lean/CmdTest/`, and `244` files / `90,523` lines reachable from `AirleanBin`. `AxiomAudit.lean` checks `1,427` theorems (incl. helpers) and `75,089` constants. `StatementsAudit.lean` checks `60` headline soundness contracts (locked to `docs/audit/statements.toml`), `56` `Trust.citedTheorems`, `27,786` core theorems (`TrustedClosure`), `17,108` user theorems (non-vacuity/non-tautology), and `1,166` `Cmd` constants. Builds `airlean-bin` (`20` subcommands), `airlean-test` (`13` subcommands, `16` suites in `NativeSuite*.lean`), and `lean/ffi/metal_host.m` (`5,746` lines). `8` hardware profiles in `lean/profiles/*.json` sync to `lean/AIRLean/Verdict/HwProfiles.lean` and `docs/compat.md` via `scripts/sync_hw_profiles.py`. |
| `airlean/` | Flat Python boundary (`11` `.py` files, `3,601` lines, stdlib-only), `interpose/` (`9` `.m` units + `internal.h`, `18,971` lines), and `pyhook/`. |
| `action.yml` | Composite GitHub Action ([docs/usage.md](docs/usage.md), excluded from wheels). |
| `tests/` | `conftest.py`, `test_airlean.py` (fast tests, GPU tests, slow audit test, Hypothesis property tests & negative audit-guard tests, with `MIN_TEST_FUNCTIONS` ratcheted in `scripts/audit.py`), `api-v1.json`, `fixtures/regress/`. |
| `scripts/` | `5` scripts (`preflight.sh`, `audit.py`, `release.py`, `lean_verify.py` with `67` mutants, `sync_hw_profiles.py`) + `tsan_stress.m`. |
| `docs/` | `8` guides (`usage.md`, `architecture.md`, `analyses.md`, `lean.md`, `apple-gpu.md`, `compat.md`, `developer.md`, `bugs.md`), `examples/`, `schema/`, `assets/`, `audit/`. |

## Boundaries

### Git & CI

- Never commit or push directly to `main`. Branch and open a PR (`main` is protected, no bypass).
- Never use `self-hosted` GitHub Actions runners. Use GitHub-hosted `ubuntu-latest` and `macos-26` only.
- PRs must pass `Checks, recorder & fuzzer (no GPU)` and stay current with `main`. `.github/workflows/ci.yml` (`route`) routes docs/release-only PRs (`*.md`, `docs/` excluding `docs/schema/`, `scripts/release.py`, `release.yml`, `retry-macos-queue.yml`) to `ubuntu-latest` and code/Lean/test/schema/CI PRs to `macos-26` (`AIRLEAN_SKIP_AXIOM_AUDIT=1`). It runs `Recorder sanitizers` on `airlean/interpose/`/`metal_host.m` edits and `Lean proofs` on Lean/`statements.toml` edits (including the 11-mutant CI subset). `.github/workflows/retry-macos-queue.yml` retries 0-step macOS queue timeouts up to 3 times. `.github/workflows/external-kernel-verify.yml` runs weekly `leanchecker --fresh`, Rust `nanoda_lib`, and full mutants.

### No deceptive implementations or verification bypasses

Enforced automatically by `lean/StatementsAudit.lean` and `scripts/audit.py` (do not weaken guards, expand allowlists without justification, or lower ratchets to pass CI):

| Rule | Requirement |
|---|---|
| Zero fake passes or fake clean | Never assign `.passed` directly outside the proved fail-closed deciders (`decideReplayStageStatus`, `decideEvalStageStatus`, `decideInterDispatchStatus`). Never report `stage_a: passed` from a device `--info` probe, `inter_dispatch: passed` when `.events.jsonl` is missing or pair ordering did not run, `"ok": true` on non-zero exits, or `clean` for unimplemented fuzz ops (always emit `not_run` / `incomplete` / `unsupported`). |
| Zero self-stamping or decider bypasses | Every `CONFIRMED`/`DEFINITE` finding must pass through its genuine independent decider (`AIRLean.Check.Replay` for `airlean-check`, `Verdict.Guards` + `enforceSeals` for pipeline/fuzz/demo). Never mint `decider :=` seals in orchestrators (`gateAndSealFindings`) or call raw `parseEvalFindings` outside `Pipeline.lean`. |
| Zero silent no-ops, stubs, or swallowed errors | Never leave `"not yet implemented"` CLI stubs, never add an unwired CLI flag to `CliArgs.lean`, and never hide IO/analysis/replay failures behind `catch _ => pure ""` / `pure ()` to exit `0`. |
| Zero tautological proofs or weakened tests | Never add `congrArg` / `subst; rfl` congruence tautologies, `: True`, reflexive `x = x`, or vacuous hypotheses (blocked repo-wide by `StatementsAudit.lean` and locked against `docs/audit/statements.toml`). Never weaken tests with `assert True`, `except ...: pass`, `@pytest.mark.skip`/`xfail`, or loose `returncode in (...)`, and never delete theorems, headline contracts, tests, or mutants below the ratchets in `scripts/audit.py`. |

### False positives & tests

- Fix false positives in the evaluator or Lean verdict rules, never by filtering kernel names, and add a buggy/fixed pair in `lean/CmdTest/NativeSuite*.lean` and/or `tests/test_airlean.py`.
- Update fixtures or `tests/api-v1.json` only when intended, note it in PR/release notes, and add a `docs/bugs.md` Section C row when removing a false positive.

### Lean proof rules

- Forbidden under `lean/` (`scripts/audit.py --forbidden lean` must output `clean`): `sorry`, `sorryAx`, `mkSorry`, `byAsSorry`, `admit`, `admitGoal`, `native_decide`, `ofReduce*`, `trustCompiler`, `skipKernelTC`, new `axiom`/`axiomDecl`, `addDecl`, `addAndCompile`, `addDeclWithoutChecking`, `bv_decide`, `csimp`, `implemented_by`, `extern`, `unsafe`, `debug.*`.
- Keep `partial def` under `lean/AIRLean/` at `0` (`MAX_PARTIAL_DEFS = 0`, and `6` `partial def`s remain in `lean/Cmd/`). Theorems may use only `propext`, `Classical.choice`, and `Quot.sound`. Add headline theorems to `lean/AxiomAudit.lean` and [docs/lean.md](docs/lean.md), run `lean/StatementsAudit.lean` (`Prop` contracts, `Trust.citedTheorems`, `TrustedClosure`, 6 codegen-hook extensions), and decouple heavy proofs from `airlean-bin` via `*Defs`/`*Core`/`*Keys`.

### Unpublished bugs & repo hygiene

- Never name or describe an unpublished third-party bug in committed files, commits, tests, issues, or PRs. Keep drafts in `AIRLEAN_PRIVATE_BUGS` ([.github/CONTRIBUTING.md](.github/CONTRIBUTING.md#publishing-a-bug)). Add to `docs/bugs.md` only once public upstream and verified per [docs/analyses.md](docs/analyses.md#confirming-a-new-finding).
- Never commit `out/`, `corpus/`, or machine-local paths (`scripts/audit.py` fails on them). Keep committed text in English, core Python stdlib-only (ruff line length `120`), and verify `airlean/interpose/` or `lean/ffi/metal_host.m` changes with `scripts/preflight.sh --only recorder`.
