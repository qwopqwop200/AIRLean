# Contributing to AIRLean

AIRLean's core rule is zero false positives by design: every `CONFIRMED` or `DEFINITE` finding must represent a real bug (within the documented trust base and hardware profiles). Treat any false positive as an AIRLean bug.

## Development & pull requests

- Work on a dedicated branch and open a pull request against `main` (required CI check: `Checks, recorder & fuzzer (no GPU)`).
- Full setup, Lean build/audit commands, test suites, and CI workflow details live in [docs/developer.md](../docs/developer.md).
- Run `scripts/preflight.sh` before opening a PR (plus `.venv/bin/python -m pytest -m gpu` and `airlean selftest` when touching recording, replay, `lean/ffi/metal_host.m`, or verdicts).
- Fix false positives in the evaluator or Lean verdict rules, never by filtering kernel names, and include a buggy/fixed regression pair.
- Keep `lean/` free of forbidden constructs (`python3 scripts/audit.py --forbidden lean`), `0` `partial def` declarations under `lean/AIRLean/` (`python3 scripts/audit.py`), and the standard three axioms only (`lean/AxiomAudit.lean`, `lean/StatementsAudit.lean`).

## Publishing a bug

Do not name or describe an unreported third-party library bug in any public commit, issue, PR, test, or [docs/bugs.md](../docs/bugs.md). Report it privately or upstream first via the channels in [SECURITY.md](SECURITY.md) while keeping drafts under `AIRLEAN_PRIVATE_BUGS`. Only after it is public upstream and passes [docs/analyses.md](../docs/analyses.md#confirming-a-new-finding) may it enter `docs/bugs.md` and `tests/fixtures/regress/`.

## Reporting issues

Use the issue templates for bug reports and false-positive reports (include `airlean --version`). Security issues and unreported upstream library bugs belong in [SECURITY.md](SECURITY.md), not public issues.
