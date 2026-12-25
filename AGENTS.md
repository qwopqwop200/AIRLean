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

**Python searches, Lean decides.** Python (`airlean/`) records programs, finds candidates, runs
the GPU and reports. Every rule that decides a tier, a finding or a "not analysed" reason lives
in Lean (`lean/AIRLean/`) and runs as a compiled subcommand of the multicall binaries in
`lean/lakefile.toml` (`airlean-bin` / `airlean-test`, located and checked by `airlean/lean/exe.py`,
including `airlean-bin wavecheck` for 57 persistent JSON-RPC Wave 1–9 ops and `nativecli` for
Python-free report linting, receipt verification, diffing, Metal info, and `.metallib` audits;
zero `lake env lean --stdin` in production). Never add a Python fallback for a Lean decision: a
finding no Lean checker confirms is SUSPECT, and a missing or stale Lean binary exits 4. Read
[docs/architecture.md](docs/architecture.md) before changing the pipeline.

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
.venv/bin/python -m pytest -m "not gpu and not corpus and not slow"  # fast suite (run before every commit)
.venv/bin/python -m pytest -m gpu                                    # needs a Metal device
.venv/bin/python -m pytest tests/cli/test_doc_links.py               # after editing any .md
scripts/preflight.sh                                                 # local superset of CI checks (checks, AxiomAudit, py3.11+py3.13 tests, recorder; ci.yml routes non-Metal PRs to ubuntu-latest or runs checks+py3.13+conditional recorder/fuzzer with AIRLEAN_SKIP_AXIOM_AUDIT=1 on 1 macos-26 VM + ubuntu-latest Tests gate; lean.yml runs Lean proofs + weekly mutants-weekly; lean-cache.yml warms macOS Lean cache; retry-macos-queue.yml retries queue timeouts)
cd lean && lake build && lake env lean AxiomAudit.lean && lake env lean StatementsAudit.lean  # after any change under lean/
cd lean && lake build airlean-test && lake exe airlean-test native-suite                      # 20 compiled native Lean test suites (~0.2s CPU)
python3 scripts/lean_forbidden.py lean                                                        # after any change under lean/
.venv/bin/python scripts/prepublish_audit.py                         # before pushing
```

The test session builds the Lean binaries it needs (`tests/conftest.py`). Run the GPU tests
and `scripts/gpu_gate.sh` when a change touches recording, replay, the GPU runner or verdicts.

## Repository map

| Path | What it is |
|---|---|
| `airlean/` (root modules) | frozen public entrypoints (`__init__.py`, `__main__.py`, `api.py`, `client.py`, `errors.py`, `analyze.py`, `pytest_plugin.py`, `py.typed`), bundled demos (`examples/`), and shared core (`dispatch.py`, `paths.py`) |
| `airlean/record/` | the recorder (`interpose.m`, `DYLD_INSERT_LIBRARIES`), reader (`reader.py`), validation, packing, streaming, re-recording |
| `airlean/engine/` | pipeline orchestration (`pipeline.py`), tier guards (`findings.py`), witness verification (`verify.py`), caching, sharding, sandboxing, config, `bugdb.py` |
| `airlean/gpu/` | stage A (`check.py`, `runner.py`), stage D (`diffexec.py`), canaries (`canary.py`, `canary.metal`), live validation, noninterference, opcheck |
| `airlean/hw/` | declarative Apple Silicon hardware profiles (`profiles/*.json`), registry (`registry.py`, synced into `lean/AIRLean/Verdict/HwProfiles.lean` and `docs/compat.md` via `scripts/sync_hw_profiles.py`), and MSL weak-memory litmus runner (`litmus.py`) |
| `airlean/lean/` | Lean 4 binary runner (`exe.py`) and JSON-RPC decider bridges (`stageb.py`, `verdict.py`, `wavecheck.py` for 57 Wave 1–9 ops, `covcheck.py`, `monitor.py`, `nan.py`, `seal.py`, `fuzzwire.py`, ...) |
| `airlean/air/`, `airlean/hazard/`, `airlean/symb/` | Metal/AIR compiler & linker wrapper, inter-dispatch hazards, stage C symbolic search |
| `airlean/checks/`, `airlean/report/`, `airlean/cli/`, `airlean/tools/` | specialized analyses (`kernel`, `metallib_audit`, `abi`, `tg_sweep`, `opt`, `opt_trace`, `cpu_ref`, `dual_ad`, `verify_det`, `webgpu_gate`, `const_time`, `air_reduce`, `nan`, `overflow`, `prove`, ...), reporting/export/explain, CLI, shipped user tools (`clean`, `doctor`, `report_fp`, `selftest`, `setup`) |
| `airlean/dev/`, `airlean/fuzz/`, `airlean/hunt/`, `airlean/targets/` | dev-only benchmarks, repros, fuzzing, hunting, and target drivers (**excluded from wheels** — shipped modules may not import these packages except inside functions in the `scripts/arch_lint.py` allowlist: `airlean/cli/dev.py`, `airlean/tools/selftest.py`) |
| `lean/AIRLean/`, `lean/Cmd/`, `lean/ffi/` | Lean 4 IR (`Bitcode`, `BitcodeLift`, `Metallib`, `Reduce`, `WTO`), semantics (`Sem/`, including `Monitor*.lean`, `MeshState`, `QuadUniform`, `TexelRace`, `QuantFormat`), witness replay (`Check/`), verdict rules (`Verdict/`), access/API/bounds/coverage/fuzz/hazard/model/nan/overflow/prove/rec/symbolic/taint modules (`430` files under `lean/AIRLean/`, `469` total), runtime `*Defs`/`*Core`/`*Keys` build-speed split, multicall subcommands (`airlean-bin` incl. `WaveCheck` & `NativeCli`; `airlean-test` incl. `NativeSuite`), and standalone ObjC host `lean/ffi/metal_host.m` (strictly outside Lean's TCB) |
| `action.yml` | composite GitHub Action (`docs/ci.md`; excluded from Python wheels) |
| `tests/` | unit, golden and GPU tests across 9 domain subdirs (`cli`, `core`, `fuzz`, `hazard`, `lean`, `recorder`, `sem`, `symb`, `targets`), plus `contracts/`, `data/`, `fixtures/`, `golden/`, `kernels/`; `tests/*_ref*` and `tests/*_reference.py` are test references only |
| `scripts/`, `eval/`, `examples/` | CI/release/verification scripts, historical benchmarks & GPU probes, and runnable examples |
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
  kernel name. Add a test to `tests/sem/test_regression_fp.py` (which runs on the production Lean
  finder `airlean.lean.stageb`).
- A new bug class or evaluator feature needs a buggy/fixed pair of kernels: one that must
  produce the finding, one that must not (`tests/sem/test_sem_kernels.py`, `tests/sem/test_sem_ir.py`,
  running on `airlean.lean.stageb`).
- A change that moves a verdict fails `tests/core/test_golden.py`. Refresh a snapshot only when the
  move is intended (`python scripts/golden_update.py CASE`; GPU gate: `scripts/gpu_gate.sh CASE
  --update`) and note the change in the PR / release notes (and a `BUGS.md` section C row if it
  removes a false positive).

**Lean**
- No `sorry`, `sorryAx`, `mkSorry`, `byAsSorry`, `admit`, `admitGoal`, `native_decide`,
  `ofReduce*` (`ofReduceBool`, `ofReduceNat`), `trustCompiler`, `skipKernelTC`, new `axiom` /
  `axiomDecl`, `addDecl`, `addAndCompile`, `addDeclWithoutChecking`, `bv_decide`, `csimp`,
  `implemented_by`, `extern`, `unsafe`, or `debug.*` options (see `FORBIDDEN` in
  `scripts/lean_forbidden.py`); `scripts/lean_forbidden.py lean` must exit 0 (`clean`). Also keep
  `partial def` declarations under `lean/AIRLean/` at zero (`MAX_PARTIAL_DEFS = 0` in
  `scripts/arch_lint.py`).
- Theorems may use only `propext`, `Classical.choice` and `Quot.sound`. Add new headline
  theorems to `lean/AxiomAudit.lean` (`2,038` listed theorems and `103,159` library constants
  audited) and document them in [docs/lean.md](docs/lean.md); run `lean/StatementsAudit.lean` to
  audit headline `Prop` contracts, `Trust.citedTheorems`, `TrustedClosure`, and the 6 Lean 4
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
- Python 3.11+, standard library, `numpy>=2`, `pyobjc-core>=11` (macOS), and
  `pyobjc-framework-Metal>=11` (macOS) in the core; ruff line length 120 (`uv lock --check` must
  pass after dependency edits). Scripts keep their work under `if __name__ == "__main__":` because
  the analyser uses spawn-based process pools.
- Changes to `airlean/record/interpose.m` must pass `scripts/sanitize_recorder.sh`.
