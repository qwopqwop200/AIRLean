# AGENTS.md

Agent instructions for AIRLean. Human contributors: [.github/CONTRIBUTING.md](.github/CONTRIBUTING.md).

## Core invariants

| Invariant | Rule |
|---|---|
| Zero false positives | Every `CONFIRMED` or `DEFINITE` finding must be a real bug within the trust base and hardware profiles. Treat any false positive as a bug and judge every change against this rule first. |
| Lean-native core | CLI parsing, recording reading, AIR compilation/disassembly, Stage B/C evaluation, Stage A/D Metal host coordination, inter-dispatch hazards, Wave 1-9 checks, reporting, caching, and verdicts live in compiled Lean 4 (`airlean-bin` with `22` subcommands, `airlean-test` with `13` subcommands, and `lean/ffi/metal_host.m` outside Lean's TCB; zero `lake env lean --stdin` in production). Python (`airlean/`, `11` `.py` files, `3,391` lines, stdlib-only, zero PyObjC/numpy deps) is restricted to the frozen CLI/SDK launcher, `interpose.m` launcher, and `pyhook/`. Never add a Python fallback for a Lean decision: unconfirmed findings stay `SUSPECT`; missing or stale Lean binaries exit `4`. Read [docs/architecture.md](docs/architecture.md) before changing the pipeline. |

## Setup & verification

Requires Apple Silicon, macOS 15+, Xcode's Metal toolchain, non-SIP Python 3.11+ (`/usr/bin/python3` cannot be recorded), and `elan`.

```bash
uv venv --python 3.12 .venv
uv pip install --python .venv/bin/python -e ".[test]"
.venv/bin/airlean setup --lean
```

```bash
.venv/bin/python -m pytest -m "not gpu and not corpus and not slow"              # 32 fast tests (~8s)
.venv/bin/python -m pytest tests/test_airlean.py                                # after editing any .md
cd lean && lake build airlean-test && lake exe airlean-test native-suite        # 37 native Lean suites (~0.24s)
cd lean && lake build && lake env lean AxiomAudit.lean && lake env lean StatementsAudit.lean  # after lean/ edits
python3 scripts/audit.py --forbidden lean                                       # after lean/ edits
python3 scripts/audit.py && scripts/preflight.sh                                # before pushing
```

`tests/conftest.py` builds needed Lean binaries automatically. Run `.venv/bin/python -m pytest -m gpu` and `airlean selftest` when touching recording, replay, `metal_host.m`, or verdicts. Set `AIRLEAN_DUMP_STATEMENT_CONTRACTS=1` with `StatementsAudit.lean` for `STATEMENT_CONTRACT_JSON`.

## Repository map

| Path | Contents |
|---|---|
| `lean/AIRLean/`, `lean/Cmd/`, `lean/CmdTest/`, `lean/ffi/` | Lean 4 engine: `546` `.lean` files (`187,142` lines; `504` / `172,940` under `lean/AIRLean/`; `321` / `96,562` in `AirleanBin`). `AxiomAudit.lean`: `2,113` theorems, `106,409` constants. `StatementsAudit.lean`: `77` headline theorems, `57` `Trust.citedTheorems`, `43,138` core theorems, `1,752` `Cmd` constants. Builds `airlean-bin` (`22` subcommands), `airlean-test` (`13` subcommands, `37` suites in `NativeSuite*.lean`), and `lean/ffi/metal_host.m`. |
| `airlean/` | Flat Python boundary (`11` `.py` files, `3,391` lines, stdlib-only), `interpose.m`, and `pyhook/`. Synced with `8` profiles in `lean/profiles/*.json` via `scripts/sync_hw_profiles.py`. |
| `action.yml` | Composite GitHub Action ([docs/usage.md](docs/usage.md); excluded from wheels). |
| `tests/` | `conftest.py`, `test_airlean.py` (`32` fast tests, `1` slow audit test, `0` skipped), `api-v1.json`, `fixtures/regress/`. |
| `scripts/` | `5` scripts (`preflight.sh`, `audit.py`, `release.py`, `lean_verify.py`, `sync_hw_profiles.py`) + `tsan_stress.m`. |
| `docs/` | `8` guides (`usage.md`, `architecture.md`, `analyses.md`, `lean.md`, `apple-gpu.md`, `compat.md`, `developer.md`, `bugs.md`), `examples/`, `schema/`, `assets/`, `audit/`. |

## Boundaries

### Git & CI
- Never commit or push directly to `main`; branch and open a PR (`main` is protected, no bypass).
- PRs must pass `Checks, recorder & fuzzer (no GPU)` and stay current with `main`. `.github/workflows/ci.yml` routes non-Metal PRs to `ubuntu-latest` (`route`) and Metal PRs to `macos-26` (`AIRLEAN_SKIP_AXIOM_AUDIT=1`; `Recorder sanitizers` on `interpose.m` edits; `Lean proofs` on Lean edits); `.github/workflows/retry-macos-queue.yml` retries 0-step macOS queue timeouts up to 3 times.

### False positives & tests
- Fix false positives in the evaluator or Lean verdict rules, never by filtering kernel names, and add a buggy/fixed pair in `lean/CmdTest/NativeSuite*.lean` and/or `tests/test_airlean.py`.
- Update fixtures or `tests/api-v1.json` only when intended, note it in PR/release notes, and add a `docs/bugs.md` Section C row when removing a false positive.

### Lean proof rules
- Forbidden under `lean/` (`scripts/audit.py --forbidden lean` must output `clean`): `sorry`, `sorryAx`, `mkSorry`, `byAsSorry`, `admit`, `admitGoal`, `native_decide`, `ofReduce*`, `trustCompiler`, `skipKernelTC`, new `axiom`/`axiomDecl`, `addDecl`, `addAndCompile`, `addDeclWithoutChecking`, `bv_decide`, `csimp`, `implemented_by`, `extern`, `unsafe`, `debug.*`.
- Keep `partial def` under `lean/AIRLean/` at `0` (`MAX_PARTIAL_DEFS = 0`). Theorems may use only `propext`, `Classical.choice`, and `Quot.sound`. Add headline theorems to `lean/AxiomAudit.lean` and [docs/lean.md](docs/lean.md), run `lean/StatementsAudit.lean` (`Prop` contracts, `Trust.citedTheorems`, `TrustedClosure`, 6 codegen-hook extensions), and decouple heavy proofs from `airlean-bin` via `*Defs`/`*Core`/`*Keys`.

### Unpublished bugs & repo hygiene
- Never name or describe an unpublished third-party bug in committed files, commits, tests, issues, or PRs; keep drafts in `AIRLEAN_PRIVATE_BUGS` ([.github/CONTRIBUTING.md](.github/CONTRIBUTING.md#publishing-a-bug)). Add to `docs/bugs.md` only once public upstream and verified per [docs/analyses.md](docs/analyses.md#confirming-a-new-finding).
- Never commit `out/`, `corpus/`, or machine-local paths (`scripts/audit.py` fails on them). Keep committed text in English, core Python stdlib-only (ruff line length `120`), and verify `airlean/interpose.m` changes with `scripts/preflight.sh --only recorder`.
