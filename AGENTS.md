# AGENTS.md

Guidance for AI coding agents working in this repository. Human contributors: see
[.github/CONTRIBUTING.md](.github/CONTRIBUTING.md), which this file follows and does not replace.

## What AIRLean is

AIRLean finds bugs in Apple Metal GPU compute kernels (MLX, PyTorch MPS, llama.cpp/ggml) by
recording real launches from unmodified programs and replaying them on the GPU and in an
evaluator of the compiled AIR. **Its first rule is no false positives**: a CONFIRMED or DEFINITE
finding must be a real bug. Judge every change against that rule before anything else.

**Python searches, Lean decides.** Python (`airlean/`) records programs, finds candidates, runs
the GPU and reports. Every rule that decides a tier, a finding or a "not analysed" reason lives
in Lean (`lean/AIRLean/`) and runs as a subcommand of the multicall binaries in
`lean/lakefile.toml` (`airlean-bin` / `airlean-test`, located and checked by `airlean/lean/exe.py`).
Never add a Python fallback for a Lean decision: a finding no Lean checker confirms is SUSPECT,
and a missing or stale Lean binary exits 4. Read [docs/architecture.md](docs/architecture.md)
before changing the pipeline.

## Setup

Requires an Apple silicon Mac with Xcode and the Metal toolchain, a non-system Python (uv,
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
scripts/preflight.sh                                                 # what CI runs; must pass before merging
cd lean && lake build && lake env lean AxiomAudit.lean               # after any change under lean/
python3 scripts/lean_forbidden.py lean                               # after any change under lean/
.venv/bin/python scripts/prepublish_audit.py                         # before pushing
```

The test session builds the Lean binaries it needs (`tests/conftest.py`). Run the GPU tests
and `scripts/gpu_gate.sh` when a change touches recording, replay, the GPU runner or verdicts.

## Repository map

| Path | What it is |
|---|---|
| `airlean/` (root modules) | frozen public entrypoints (`__init__.py`, `api.py`, `client.py`, `errors.py`, `analyze.py`, `pytest_plugin.py`) and shared core (`dispatch.py`, `paths.py`) |
| `airlean/record/` | the recorder (`interpose.m`, `DYLD_INSERT_LIBRARIES`), reader (`reader.py`), validation, packing, streaming, re-recording |
| `airlean/engine/` | pipeline orchestration (`pipeline.py`), tier guards (`findings.py`), witness verification (`verify.py`), caching, sharding, sandboxing, config, `bugdb.py` |
| `airlean/gpu/` | stage A (`check.py`, `runner.py`), stage D (`diffexec.py`), canaries (`canary.py`, `canary.metal`), live validation, noninterference, opcheck |
| `airlean/hw/` | declarative Apple Silicon hardware profiles (`profiles/*.json`) and registry (`registry.py`), synced into `lean/AIRLean/Verdict/HwProfiles.lean` and `docs/compat.md` via `scripts/sync_hw_profiles.py` |
| `airlean/lean/` | Lean 4 binary runner (`exe.py`) and JSON-RPC decider bridges (`stageb.py`, `verdict.py`, `covcheck.py`, `monitor.py`, `nan.py`, `seal.py`, `fuzzwire.py`, ...) |
| `airlean/air/`, `airlean/hazard/`, `airlean/symb/` | Metal/AIR compiler & linker wrapper, inter-dispatch hazards, stage C symbolic search |
| `airlean/checks/`, `airlean/report/`, `airlean/cli/`, `airlean/tools/` | specialized analyses (`kernel`, `nan`, `overflow`, `prove`, ...), reporting/export/explain, CLI, shipped user tools (`clean`, `doctor`, `report_fp`, `selftest`, `setup`) |
| `airlean/dev/`, `airlean/fuzz/`, `airlean/hunt/`, `airlean/targets/` | dev-only benchmarks, repros, fuzzing, hunting, and target drivers (**excluded from wheels** — never import from shipped modules without a checkout guard) |
| `lean/AIRLean/`, `lean/Cmd/` | semantics (`Sem/`), witness replay (`Check/`), verdict rules (`Verdict/`), proofs, and multicall subcommand entrypoints |
| `tests/` | unit, golden and GPU tests across 9 domain subdirs (`cli`, `core`, `fuzz`, `hazard`, `lean`, `recorder`, `sem`, `symb`, `targets`), plus `contracts/`, `data/`, `fixtures/`, `golden/`, `kernels/`; `tests/*_ref*` and `tests/*_reference.py` are test references only |
| `scripts/`, `eval/`, `examples/` | CI/release/verification scripts, historical benchmarks & GPU probes, and runnable examples |
| `docs/`, `llms.txt`, `skills/` | user and contributor docs ([docs/README.md](docs/README.md)), LLM summary (`llms.txt`), and agent skill (`skills/airlean/SKILL.md`) |
| `BUGS.md` | public upstream bug list (standalone repros live in `qwopqwop200/AIRLean-bugs`) |

## Rules

**Git workflow**
- Never commit or push directly to `main`. Always work on a dedicated branch and open a pull
  request.
- Every pull request must pass all required CI checks (`Checks, recorder & fuzzer (no GPU)` and
  `Tests (py3.13)`) and be up to date with `main` before merging. `main` is protected by a
  repository ruleset with no bypass.

**False positives**
- Fix a false-positive pattern in the evaluator or the Lean verdict rules, never by filtering a
  kernel name. Add a test to `tests/sem/test_regression_fp.py` (which runs on the production Lean
  finder `airlean.lean.stageb`).
- A new bug class or evaluator feature needs a buggy/fixed pair of kernels: one that must
  produce the finding, one that must not (`tests/sem/test_sem_kernels.py`, `tests/sem/test_sem_ir.py`,
  running on `airlean.lean.stageb`).
- A change that moves a verdict fails `tests/core/test_golden.py`. Refresh a snapshot only when the
  move is intended (`python scripts/golden_update.py CASE`; GPU gate: `scripts/gpu_gate.sh CASE
  --update`) and note the change in the release notes (GitHub Releases).

**Lean**
- No `sorry`, `admit`, `native_decide`, `ofReduceBool`, `ofReduceNat`, `trustCompiler`,
  `skipKernelTC`, new `axiom`, `bv_decide`, `implemented_by`, `extern`, `unsafe`, or `debug.*`
  options; `scripts/lean_forbidden.py lean` must exit 0 (`clean`).
- Theorems may use only `propext`, `Classical.choice` and `Quot.sound`. Add new headline
  theorems to `lean/AxiomAudit.lean` (which also audits every constant in the compiled `AIRLean`
  library) and document them in [docs/lean.md](docs/lean.md).

**Bugs in other projects**
- Do not name or describe a library bug that is not yet public upstream in any committed file,
  commit message, test, issue or pull request. Its material belongs in the private bug root
  (`AIRLEAN_PRIVATE_BUGS`), never in `bugdb/` or `AIRLean-bugs`; see
  [.github/CONTRIBUTING.md](.github/CONTRIBUTING.md#publishing-a-bug).
- A bug enters `BUGS.md` only after the checks in [docs/findings.md](docs/findings.md)
  ("Confirming a new finding").

**Repository hygiene**
- Never commit anything under `out/` (recordings, caches, venvs) or `corpus/`, and never commit
  machine-local paths; `scripts/prepublish_audit.py` fails on them.
- Committed text is in English.
- Python 3.11+, standard library, numpy, and `pyobjc-framework-Metal` in the core; ruff line
  length 120 (`uv lock --check` must pass after dependency edits). Scripts keep their work under
  `if __name__ == "__main__":` because the analyser uses spawn-based process pools.
- Changes to `airlean/record/interpose.m` must pass `scripts/sanitize_recorder.sh`.
