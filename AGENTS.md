# AGENTS.md

Guidance for AI coding agents working in this repository. Human contributors: see
[.github/CONTRIBUTING.md](.github/CONTRIBUTING.md), which this file follows and does not replace.

## What AIRLean is

AIRLean finds bugs across Apple Metal GPU workloads — both ML frameworks (MLX, PyTorch MPS,
llama.cpp/ggml, tinygrad, candle) and general Apple Metal shaders and pipelines (standalone
`.metal`/`.metallib`, graphics/mesh/quad-uniformity, raytracing BLAS/TLAS/IFT/LBVH, video/IOSurface
NV12/P010, DSP/FFT, parallel sort/scan/histogram, WebGPU/Naga/Tint translated AIR, crypto
constant-time, Metal 4 `MTL4MachineLearningCommandEncoder`/`MTL4CommandAllocator`, bindless
`MTLArgumentEncoder [[id(N)]]`/`MTLResidencySet`, and hardware weak-memory litmus tests) — by
recording real launches from unmodified programs and replaying them on the GPU and in an
evaluator of the compiled AIR. **Its first rule is no false positives by design**: a CONFIRMED or
DEFINITE finding is intended to be a real bug (resting on the trust base and hardware profiles);
treat any false positive as a bug. Judge every change against that rule before anything else.

**Lean-native core, minimal Python SDK boundary.** All CLI parsing, recording reading, AIR compilation/disassembly orchestration, Stage B/C evaluation, Stage A/D Metal host coordination, inter-dispatch hazard analysis, Wave 1–9 checks, report generation, caching, and verdicts live natively in compiled Lean 4 (`lean/AIRLean/`, `lean/Cmd/`, and `lean/CmdTest/`, served by the multicall native binary `airlean-bin` with 22 subcommands, `airlean-test` with 13 subcommands, and standalone ObjC Metal host `lean/ffi/metal_host.m` strictly outside Lean's TCB; zero `lake env lean --stdin` in production, zero PyObjC/numpy runtime dependencies). Python (`airlean/`, ~3.3k lines across 24 `.py` files) is restricted strictly to the frozen `pip`/CLI launcher, `airlean.check()`/`capture()` SDK, `pytest --airlean` plugin, `interpose.m` recorder launcher, and `airlean/record/pyhook/` (PyTorch MPS / MLX sub-allocation extent hooks). Never add a Python fallback for a Lean decision: a finding no Lean checker confirms is SUSPECT, and a missing or stale Lean binary exits 4. Read [docs/architecture.md](docs/architecture.md) before changing the pipeline.

## Setup

Requires an Apple silicon Mac running macOS 15+ with Xcode and the Metal toolchain (hardware-measured
rules are validated via declarative profiles in `airlean/hw/profiles/` — see
[docs/compat.md](docs/compat.md#tested-hardware-profiles)), a non-system Python (uv,
Homebrew or conda; `/usr/bin/python3` cannot be recorded) and elan.

```bash
uv venv --python 3.12 .venv
uv pip install --python .venv/bin/python -e ".[test]"
.venv/bin/airlean setup --lean
```

## Commands

```bash
.venv/bin/python -m pytest -m "not gpu and not corpus and not slow"  # fast E2E + contract + native-suite (28 tests, ~20s)
.venv/bin/python -m pytest tests/test_docs_and_hygiene.py            # after editing any .md
scripts/preflight.sh                                                 # local superset of CI checks (checks, AxiomAudit, StatementsAudit, py3.11+py3.13 E2E tests, recorder)
cd lean && lake build && lake env lean AxiomAudit.lean && lake env lean StatementsAudit.lean  # after any change under lean/ (set AIRLEAN_DUMP_STATEMENT_CONTRACTS=1 for STATEMENT_CONTRACT_JSON)
cd lean && lake build airlean-test && lake exe airlean-test native-suite                      # 37 compiled native Lean test suites (~0.2s CPU)
python3 scripts/lean_forbidden.py lean                                                        # after any change under lean/
.venv/bin/python scripts/prepublish_audit.py                         # before pushing
```

The test session builds the Lean binaries it needs (`tests/conftest.py`). Run the GPU tests
(`.venv/bin/python -m pytest -m gpu`) and `airlean selftest` when a change touches recording,
replay, the Metal host, or verdicts.

## Repository map

| Path | What it is |
|---|---|
| `lean/AIRLean/`, `lean/Cmd/`, `lean/CmdTest/`, `lean/ffi/` | Complete Lean 4 native engine (`483` `.lean` files total, `442` under `lean/AIRLean/`; `2,082` listed theorems and `105,405` library constants in `AxiomAudit.lean`; `77` headline theorems, `57` `Trust.citedTheorems`, `43,371` core theorems, and `1,786` `Cmd` constants in `StatementsAudit.lean`): IR (`Bitcode`, `BitcodeLift`, `Metallib`, `Reduce`, `WTO`, `CpuIrNorm`), semantics (`Sem/`), witness replay (`Check/`), verdicts (`Verdict/`), Waves 1–9 (`WaveCheck`, 57 ops), 6 Core Engines (`ReportCmd`/`EngineCmd`/`RecCmd`/`HazardExtCmd`/`ExplainPerfCmd`/`UtilCmd`, 61 ops), full native CLI & pipeline (`AIRLean/Native/{CliArgs,RecReader,MetalHost,MetalToolchain,Pipeline}`, `Cmd/{NativeCli,NativeChecks}`), multicall binaries (`airlean-bin`: 22 subcommands, `airlean-test`: 13 subcommands), 37 compiled native Lean test suites in `lean/CmdTest/NativeSuite.lean` and `lean/CmdTest/NativeSuiteWaves.lean` (`CmdTest` lib compiled with `-O0` -> `airlean-test native-suite`), and standalone ObjC Metal host `lean/ffi/metal_host.m` (strictly outside Lean's TCB) |
| `airlean/` (thin Python boundary, ~3.3k lines, 24 `.py` files) | Frozen public entrypoints (`__init__.py`, `__main__.py`, `api.py`, `client.py`, `errors.py`, `analyze.py`, `dispatch.py`, `paths.py`, `pytest_plugin.py`, `cli/__init__.py`, `lean/exe.py`, `py.typed`), declarative hardware profiles (`hw/profiles/*.json`, 8 profiles), bundled demos (`examples/`), and the recorder (`record/interpose.m`, `record/recorder.py`, `record/pyhook/` for PyTorch MPS / MLX tensor extents); zero PyObjC/numpy runtime deps |
| `action.yml` | composite GitHub Action (`docs/ci.md`; excluded from Python wheels) |
| `tests/` | Focused E2E & contract pytest suite (`587` lines across 8 root test files: `conftest.py`, `test_native_suite.py`, `test_contracts.py`, `test_native_cli_e2e.py`, `test_regression_bugs.py`, `test_recorder_and_api.py`, `test_metal_host.py`, `test_docs_and_hygiene.py`; 28 fast tests, 0 skipped) plus `contracts/`, `data/`, `fixtures/`, `golden/`, `kernels/` |
| `scripts/`, `examples/` | 12 CI/release/verification scripts (`preflight.sh`, `build_native_host.sh`, `build_wheel.py`, `check_skips.py`, `generate_sbom.py`, `lean_forbidden.py`, `lean_mutants.py`, `lean_interp_crosscheck.py`, `arch_lint.py`, `prepublish_audit.py`, `sync_hw_profiles.py`, `sanitize_recorder.sh`) & runnable examples |
| `docs/` | user and contributor docs ([docs/README.md](docs/README.md)) |
| `BUGS.md` | public upstream bug list (standalone repros live in `qwopqwop200/AIRLean-bugs`) |

## Rules

**Git workflow**
- Never commit or push directly to `main`. Always work on a dedicated branch and open a pull
  request.
- Every pull request must pass all required CI checks (`Checks, recorder & fuzzer (no GPU)` and
  the `Tests (py3.13)` `ubuntu-latest` status gate) and be up to date with `main` before merging.
  In `.github/workflows/ci.yml`, `Route CI runner` (`route`) routes non-Metal PRs to
  `ubuntu-latest` (skipping macOS, fuzzer, and recorder steps); all other PRs run on a single
  `macos-26` VM with `AIRLEAN_SKIP_AXIOM_AUDIT=1` (fast suite, fuzzer FP guards when relevant, and
  conditional `Recorder sanitizers` when `recorder_changed == 'true'`). PRs touching Lean files
  (`lean/**`, `airlean/lean/exe.py`, `scripts/lean_forbidden.py`, `scripts/lean_interp_crosscheck.py`, `scripts/lean_mutants.py`, `.github/workflows/lean.yml`) also run
  `Lean proofs` in `.github/workflows/lean.yml` (which also schedules weekly `mutants-weekly`);
  `.github/workflows/lean-cache.yml` warms the `main` macOS Lean binary cache, and
  `.github/workflows/retry-macos-queue.yml` (`Retry macOS Queue Timeout`) retries 0-step macOS
  queue-acquisition timeouts up to 3 times. `main` is protected by a repository ruleset with no
  bypass.

**False positives**
- Fix a false-positive pattern in the evaluator or the Lean verdict rules, never by filtering a
  kernel name. Add a regression test in `lean/CmdTest/NativeSuite*.lean` (`lake exe airlean-test
  native-suite`, also run by `tests/test_native_suite.py`) and/or `tests/test_regression_bugs.py`
  (exercising the compiled `airlean-bin` evaluator and CLI).
- A new bug class or evaluator feature needs a buggy/fixed pair of kernels: one that must
  produce the finding, one that must not (`tests/test_regression_bugs.py` and
  `lean/CmdTest/NativeSuite*.lean`).
- A change that moves a verdict or frozen contract fails `tests/test_regression_bugs.py`,
  `tests/test_contracts.py`, or `tests/test_native_suite.py`. Refresh a fixture/golden expectation
  only when the move is intended and note the change in the PR / release notes (and a `BUGS.md`
  section C row if it removes a false positive).

**Lean**
- No `sorry`, `sorryAx`, `mkSorry`, `byAsSorry`, `admit`, `admitGoal`, `native_decide`,
  `ofReduce*` (`ofReduceBool`, `ofReduceNat`), `trustCompiler`, `skipKernelTC`, new `axiom` /
  `axiomDecl`, `addDecl`, `addAndCompile`, `addDeclWithoutChecking`, `bv_decide`, `csimp`,
  `implemented_by`, `extern`, `unsafe`, or `debug.*` options (see `FORBIDDEN` in
  `scripts/lean_forbidden.py`); `scripts/lean_forbidden.py lean` must exit 0 (`clean`). Also keep
  `partial def` declarations under `lean/AIRLean/` at zero (`MAX_PARTIAL_DEFS = 0` in
  `scripts/arch_lint.py`).
- Theorems may use only `propext`, `Classical.choice` and `Quot.sound`. Add new headline
  theorems to `lean/AxiomAudit.lean` (`2,082` listed theorems and `105,405` library constants
  audited) and document them in [docs/lean.md](docs/lean.md); run `lean/StatementsAudit.lean`
  (`77` headline theorems, `57` `Trust.citedTheorems`, `43,371` core theorems, `1,786` `Cmd`
  constants; set `AIRLEAN_DUMP_STATEMENT_CONTRACTS=1` to emit `STATEMENT_CONTRACT_JSON`) to audit
  headline `Prop` contracts, `Trust.citedTheorems`, `TrustedClosure`, and the 6 Lean 4
  codegen-hook `PersistentEnvExtension`s. Keep heavy proof modules decoupled from `airlean-bin`
  via `*Defs` / `*Core` / `*Keys` modules so runtime builds stay lean.

**Bugs in other projects**
- Do not name or describe a library bug that is not yet public upstream in any committed file,
  commit message, test, issue or pull request. Its material belongs in the private bug root
  (`AIRLEAN_PRIVATE_BUGS`), never in `bugdb/` (when present) or `AIRLean-bugs`; see
  [.github/CONTRIBUTING.md](.github/CONTRIBUTING.md#publishing-a-bug).
- A bug enters `BUGS.md` only after the checks in [docs/findings.md](docs/findings.md)
  ("Confirming a new finding").

**Repository hygiene**
- Never commit anything under `out/` (recordings, caches, venvs) or `corpus/`, and never commit
  machine-local paths; `scripts/prepublish_audit.py` fails on them.
- Committed text is in English.
- Python 3.11+ standard library only in the core package (zero PyObjC/numpy runtime deps); ruff line length 120 (`uv lock --check` must
  pass after dependency edits).
- Changes to `airlean/record/interpose.m` must pass `scripts/sanitize_recorder.sh`.
