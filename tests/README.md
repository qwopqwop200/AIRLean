# Tests

```bash
.venv/bin/python -m pytest -m "not gpu and not corpus and not slow"   # fast E2E + contract + native-suite
.venv/bin/python -m pytest -m gpu                                      # needs a Metal device
cd lean && lake exe airlean-test native-suite                          # 37 compiled native Lean suites directly
```

In CI and pre-merge checks, `scripts/preflight.sh` runs `AxiomAudit.lean` and
`StatementsAudit.lean` directly under `checks`, then runs the fast pytest suite with
`AIRLEAN_REQUIRE_TOOLCHAIN=1` and xdist (`-n auto --dist loadscope`).

`pytest_sessionstart` in `tests/conftest.py` builds both `airlean-bin` (22 subcommands) and
`airlean-test` (13 subcommands) before the first test when either binary is missing or stale (and
reuses prebuilt CI binaries when `AIRLEAN_PREBUILT_LEAN=1`); no test is skipped because Lean is
missing. More on running and writing tests: [docs/developer.md](../docs/developer.md#tests) and
[CONTRIBUTING.md](../.github/CONTRIBUTING.md).

## Markers

Registered in `pyproject.toml` (except `airlean`, which is dynamically registered by
`airlean/pytest_plugin.py`). `pytest_collection_modifyitems` in `tests/conftest.py` automatically
skips `gpu` tests when `AIRLEAN_NO_GPU` is set and `toolchain` tests when `xcrun metal` is
unavailable (unless `AIRLEAN_REQUIRE_TOOLCHAIN=1`, which turns a missing toolchain into a failure).

| Marker | Meaning |
|---|---|
| (none) | E2E, contract, hygiene, and compiled native-suite tests: GPU-free, part of the fast suite |
| `gpu` | needs a Metal device: replays on the real GPU, the recorder, MLX or PyTorch on the GPU |
| `corpus` | needs local data that is not committed (for example, an external AIR corpus) |
| `slow` | takes more than about 30 seconds (e.g., `test_axiom_and_statements_audit` in `test_native_suite.py`) |
| `toolchain` | needs the Metal compiler (`xcrun metal`), no GPU |
| `lean` | builds Lean targets of its own or runs `lake` itself |
| `golden` | golden verdict snapshot tests (GPU-free, part of the fast suite) |
| `airlean` | opt-in marker for tests checked by AIRLean's pytest plugin (dynamically registered by `airlean/pytest_plugin.py`, not in `pyproject.toml`) |

## Layout

All unit and algorithmic verification lives in compiled Lean 4 (`37` native test suites in
`lean/CmdTest/NativeSuite.lean` and `lean/CmdTest/NativeSuiteWaves.lean`, executed via
`airlean-test native-suite`). The Python pytest suite consists of 8 root files:

| File | What it tests |
|---|---|
| `conftest.py` | Session bootstrap (`pytest_sessionstart` builds/stamps `airlean-bin` and `airlean-test`), `gpu`/`toolchain` auto-skipping, and `AIRLEAN_SKIP_LOG` export |
| `test_native_suite.py` | Runs `airlean-test native-suite` (`37/37 passed`), `scripts/lean_forbidden.py`, binary freshness/stamps, and `@pytest.mark.slow` `test_axiom_and_statements_audit` (`AxiomAudit.lean` + `StatementsAudit.lean`) |
| `test_contracts.py` | Validates frozen JSON schemas and contract copies in `tests/contracts/` against `docs/schema/` ([docs/compat.md](../docs/compat.md#stability)) |
| `test_native_cli_e2e.py` | End-to-end CLI commands (`airlean kernel`, `prove`, `analyze`, `diff`, `explain`, `doctor`, `version`, exit codes, formats) through `airlean-bin` |
| `test_regression_bugs.py` | Regression checks against committed AIR/recording fixtures in `tests/fixtures/` and golden snapshots in `tests/golden/` |
| `test_recorder_and_api.py` | Python SDK (`airlean.check`, `airlean.capture`), `pytest --airlean` plugin, and `interpose.m` recorder integration |
| `test_metal_host.py` | Standalone Objective-C Metal host bridge (`lean/ffi/metal_host.m`, built by `scripts/build_native_host.sh`) |
| `test_docs_and_hygiene.py` | Markdown relative link resolution and repository hygiene invariants |

Committed data and fixtures under `tests/`:

- `contracts/`: frozen copies of the stable JSON contracts (`test_contracts.py`).
- `data/`: committed differential and coverage datasets (`leandiff.tar.gz`, `coverage/`, `ml_kernel_corpus/`).
- `fixtures/`: committed inputs — `regress/` (buggy/fixed upstream single-kernel AIR and recorded launches), `formats/` (recordings across format versions), `golden-v0.1/` (early format 1.2 recordings), `hazard/` (inter-dispatch recordings), `lean_fuzz/`, `lean_answers/`, `air/`, `inputs/`, and frozen reference answers (`*.json`, `*.json.gz`, `*.ll.gz`, `symb_*`).
- `golden/`: golden verdict snapshots (`*.json`), `ledger.json`, `report/` text snapshots, and `gpu/` snapshots. Document intentional snapshot changes in the PR and release notes.
- `kernels/`: Metal sources used by toolchain and GPU tests.
- `skip_baseline.json`: allowlist of expected skipped test nodeids/`*`-globs enforced by `scripts/check_skips.py` and `scripts/preflight.sh` (currently empty lists `[]` for `"default"` and `"gpu"`).
