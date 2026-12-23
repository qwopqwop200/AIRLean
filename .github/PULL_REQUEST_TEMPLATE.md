## Summary

<!-- Describe what changed and why. Link any related issue. -->

## Verification

- [ ] Fast test suite passes: `.venv/bin/python -m pytest -m "not gpu and not corpus and not slow"`
- [ ] Pre-flight checks pass: `scripts/preflight.sh`
- [ ] If `lean/` changed: `cd lean && lake build && lake env lean AxiomAudit.lean`, `python3 scripts/lean_forbidden.py lean`, and `python3 scripts/arch_lint.py` (`MAX_PARTIAL_DEFS = 0`) pass (and any new theorem listed in `docs/lean.md` is added to `lean/AxiomAudit.lean`)
- [ ] If recording, replay, GPU runner, or verdicts changed: GPU tests (`.venv/bin/python -m pytest -m gpu`) and `scripts/gpu_gate.sh` pass (and `scripts/sanitize_recorder.sh` passes if `airlean/record/interpose.m` changed)
- [ ] If any `.md` file changed: `.venv/bin/python -m pytest tests/cli/test_doc_links.py` passes
- [ ] If adding/updating a hardware profile under `airlean/hw/profiles/`: `python3 scripts/sync_hw_profiles.py --check` and `.venv/bin/python -m pytest tests/cli/test_hw_profiles.py` pass
- [ ] If any verdict or golden snapshot changed: refreshed via `scripts/golden_update.py` (or `scripts/gpu_gate.sh CASE --update`) and documented in the PR / GitHub Release notes

## Policy & Hygiene

- [ ] **No false-positive workarounds by kernel name:** false-positive fixes live in the evaluator or Lean verdict rules, with a regression test (`tests/sem/test_regression_fp.py`) or a buggy/fixed kernel pair (`tests/sem/test_sem_kernels.py`, `tests/sem/test_sem_ir.py`)
- [ ] **No unreleased upstream bugs:** no unreported third-party library bugs are named or described in committed files, tests, or commit messages
- [ ] **Clean tree:** no files under `out/` or `corpus/`, no machine-local paths, and `.venv/bin/python scripts/prepublish_audit.py` passes
