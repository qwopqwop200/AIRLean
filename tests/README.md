# Tests

```bash
.venv/bin/python -m pytest -m "not gpu and not corpus and not slow"   # the fast suite
.venv/bin/python -m pytest -m gpu                                      # needs a Metal device
```

In CI and pre-merge checks, `scripts/preflight.sh` adds `AIRLEAN_REQUIRE_TOOLCHAIN=1` and xdist
(`-n auto --dist loadscope`), and deselects `test_axiom_audit` (checked directly via
`lake env lean AxiomAudit.lean`) while keeping `test_axiom_audit_theorems_and_modules_are_in_docs`.

The session fixture `_lean_built` (`tests/conftest.py`) builds `airlean-bin` before the first test
when `lake` is present (decider tests fail with `ToolError` without `lake` or prebuilt binaries),
and `lean_bin()` builds `airlean-test` targets on demand; no test is skipped because Lean is
missing. More on running them and on writing new ones: [docs/developer.md](../docs/developer.md#tests)
and [CONTRIBUTING.md](../.github/CONTRIBUTING.md).

## Markers

Registered in `pyproject.toml` (except `airlean`, which is dynamically registered by
`airlean/pytest_plugin.py`); `gpu`, `corpus`, and `toolchain` tests are skipped automatically
when their requirement is missing (`conftest.py`; setting `AIRLEAN_REQUIRE_TOOLCHAIN=1`, as in
`scripts/preflight.sh`, turns a missing toolchain into a failure instead of a skip).

| Marker | Meaning |
|---|---|
| (none) | unit tests: GPU-free, seconds each; together with `golden`, `lean`, and `toolchain` they make the fast suite |
| `gpu` | needs a Metal device: replays on the real GPU, the recorder, MLX or PyTorch on the GPU |
| `corpus` | needs local data that is not committed: the paths the marker names, by default the MLX AIR corpus (`airlean setup --mlx-air head`) |
| `slow` | takes more than about 30 seconds |
| `toolchain` | needs the Metal compiler (`xcrun metal`), no GPU |
| `lean` | builds Lean targets of its own or runs `lake` itself |
| `golden` | the verdict snapshots of `tests/golden/` (GPU-free, part of the fast suite) |
| `airlean` | opt-in marker for tests checked by AIRLean's pytest plugin (dynamically registered by `airlean/pytest_plugin.py`, not in `pyproject.toml`) |

## Layout

- **Test suites by domain** (`cli/`, `core/`, `fuzz/`, `hazard/`, `lean/`, `recorder/`, `sem/`,
  `symb/`, `targets/`): the tests, grouped by subsystem so `tests/` stays scannable (`conftest.py`
  puts `tests/` and these directories on `sys.path`).
- **References** (`*_ref.py`, `*_reference.py`, and the packages `sem_ref/`, `air_ref/`,
  `symb_ref/`): the Python engines and rules AIRLean used before Lean took them over. The tool
  imports none of them; they are kept only so that differential tests can pin Lean's answers
  to an independent implementation. `sem_ref/` is the former AIR interpreter and sanitizer
  (stage B), `air_ref/` the former AIR parser, `symb_ref/` the former symbolic engine (stage C);
  each other reference file names in its docstring the rule it holds and the test that reads it.
- **Helpers**: `airsmith.py` (random UB-free kernels and planted defects), `leandiff.py` (the
  committed differential cases of the Lean evaluator, `data/leandiff.tar.gz`; [docs/developer.md](../docs/developer.md#differential-tests-of-the-lean-evaluator)),
  `golden_cases.py` (how a golden case is computed and compared), `forged.py` (hand-made findings
  for report and exit-code tests), `hazard_programs.py` (recorded Metal programs of the
  inter-dispatch tests), `leancheck.py`, `air_dump.py`, `rule_ids.py`.
- `data/`: committed differential and coverage datasets — `leandiff.tar.gz` (differential test
  cases of the Lean evaluator) and `coverage/` (`coverage-exercised.txt.gz`,
  `stageb-support.json`).
- `kernels/`: Metal sources of the GPU and toolchain tests.
- `fixtures/`: committed inputs. `regress/` holds the single-kernel AIR of known upstream bugs,
  buggy and fixed, with a recorded launch (`manifest.json`; rebuilt by
  `scripts/make_regression_fixtures.py`); `formats/` one recording per recording-format version;
  `golden-v0.1/` recordings an early recorder made (format 1.2); `hazard/` recordings of the
  inter-dispatch cases; `lean_fuzz/` (`known.txt`, `known_public_large.txt.gz`) request lines of fuzz-found bugs; `lean_answers/`,
  `lean_*_expected.json.gz`, `nan_expected.json`, `llvm14_answers.json.gz`,
  `sem_sync_metal41.ll.gz`, `fence_atomic_race_judge_metal41.ll.gz`, `air/`, `inputs/`, `symb_*`,
  and `validation_messages.json` hold frozen reference answers and precompiled inputs.
- **Golden snapshots**: `golden/*.json` (except `golden/ledger.json`) are the expected verdicts of
  the GPU-free cases (`core/test_golden.py`; refresh with `scripts/golden_update.py`), `golden/ledger.json`
  is the real-recording inference ledger (`scripts/ledger.py`), `golden/report/` expected report
  texts, and `golden/gpu/` the expected verdicts of the GPU gate (`scripts/gpu_gate.py`). Document intentional snapshot changes in the PR and release notes.
- `contracts/`: frozen copies of the stable contracts (`cli/test_contracts.py`,
  [docs/compat.md](../docs/compat.md#stability)).
- `skip_baseline.json`: allowlist of expected skipped test nodeids/`*`-globs enforced by
  `scripts/check_skips.py`; currently defines `"default"` (used by `scripts/preflight.sh`, which
  also supports per-Python-minor keys falling back to `"default"`) and `"gpu"` (used by
  `scripts/scheduled.py gpu-suite`).

## Bug-folder tests

A bug kept in a bug folder (`airlean/engine/bugdb.py`: `bugdb/<ID>/` of the checkout, then the private
root `AIRLEAN_PRIVATE_BUGS`) may carry its own tests in `<ID>/tests/`. A run over the default
test paths (plain `pytest`, with or without `-m`) collects them too (`conftest.py`
`pytest_configure`); a run that names files collects only those. `pytest_configure` defaults
`AIRLEAN_PRIVATE_BUGS` to empty unless explicitly set in the environment, so local runs ignore
any untracked local private bug root and run on public folders alone (tests comparing against private data skip).
