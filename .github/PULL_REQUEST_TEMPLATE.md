## Summary

<!-- Describe what changed and why. Link any related issue. -->

## Verification

- [ ] Fast test suite passes: `.venv/bin/python -m pytest -m "not gpu and not corpus and not slow"`
- [ ] Pre-flight checks pass: `scripts/preflight.sh`
- [ ] If `lean/` changed: `cd lean && lake build && lake env lean AxiomAudit.lean && lake env lean StatementsAudit.lean`, `cd lean && lake build airlean-test && lake exe airlean-test native-suite`, `python3 scripts/lean_forbidden.py lean`, and `python3 scripts/arch_lint.py` (`MAX_PARTIAL_DEFS = 0`) pass (and any new theorem listed in `docs/lean.md` is added to `lean/AxiomAudit.lean`)
- [ ] If recording, replay, the Metal host, or verdicts changed: GPU tests (`.venv/bin/python -m pytest -m gpu`) and `airlean selftest` pass (and `scripts/sanitize_recorder.sh` passes if `airlean/record/interpose.m` changed)
- [ ] If any `.md` file or hardware profile (`airlean/hw/profiles/`) changed: `python3 scripts/sync_hw_profiles.py --check` and `.venv/bin/python -m pytest tests/test_docs_and_hygiene.py` pass
- [ ] If any verdict, contract, or golden expectation changed: updated in `tests/test_contracts.py` / `tests/test_regression_bugs.py` / `lean/CmdTest/NativeSuite*.lean` and documented in the PR / GitHub Release notes

## Policy & Hygiene

- [ ] **No false-positive workarounds by kernel name:** false-positive fixes live in the evaluator or Lean verdict rules, with a regression test (`tests/test_regression_bugs.py`, `tests/test_native_suite.py`, or `lean/CmdTest/NativeSuite*.lean`) including a buggy/fixed kernel pair when adding a bug class or evaluator feature
- [ ] **No unreleased upstream bugs:** no unreported third-party library bugs are named or described in committed files, tests, or commit messages
- [ ] **Clean tree:** no files under `out/` or `corpus/`, no machine-local paths, and `.venv/bin/python scripts/prepublish_audit.py` passes
