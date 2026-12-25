# Test Suite

All unit and property tests for AIRLean's evaluator, checkers, and Waves 1–9 live in compiled Lean 4 (`lake exe airlean-test native-suite`, 37 suites in `lean/CmdTest/NativeSuite*.lean`). The Python `pytest` suite covers only end-to-end integration, contracts, and repository hygiene:

```bash
.venv/bin/python -m pytest -m "not gpu and not corpus and not slow"  # 31 fast tests (~4.5s)
```

| File | Coverage |
| --- | --- |
| `conftest.py` | Session bootstrap (`lake build` + stamp unless `AIRLEAN_PREBUILT_LEAN=1`), `gpu`/`toolchain` auto-skip, `AIRLEAN_SKIP_LOG` |
| `test_lean.py` | `airlean-test native-suite` (37 suites), `lean_forbidden.py`, `api-v1.json` contract, `fixtures/regress/` manifest integrity, markdown links, `arch_lint`, `prepublish_audit`, `sync_hw_profiles`, zero-dep check |
| `test_cli_and_host.py` | Native Lean CLI E2E (`demo`, `kernel`, `analyze`, `diff`, `doctor`, `osv`, `hw-litmus`, `init`, `wavecheck`) and ObjC `airlean-metal-host` |
| `test_sdk.py` | `airlean/interpose.m` recorder build & capture, `airlean.analyze`/`api`/`errors`/`lean`, and `pytest --airlean` plugin |
| `api-v1.json`, `skip_baseline.json`, `fixtures/regress/` | Frozen public contract, skip baseline, and upstream regression fixtures |
