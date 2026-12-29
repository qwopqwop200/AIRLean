# Contributing to AIRLean

Every `CONFIRMED` or `DEFINITE` finding must represent a real bug within the documented trust base and hardware profiles. Treat any false positive as an AIRLean bug.

## Pull requests

- Branch from `main` and open a PR. The required check is `Checks, recorder & fuzzer (no GPU)`.
- Environment setup lives in [docs/usage.md](../docs/usage.md#requirements-and-installation). Lean builds, test suites, and CI details live in [docs/developer.md](../docs/developer.md).
- Run `scripts/preflight.sh` before opening a PR, plus `.venv/bin/python -m pytest -m gpu` and `airlean selftest` when changing recording, replay, `lean/ffi/metal_host.m`, or verdicts.
- Fix false positives in the evaluator or Lean verdict rules, never by filtering kernel names, and add a buggy/fixed regression pair.
- Keep `lean/` clean under `python3 scripts/audit.py --forbidden lean`, `0` `partial def` under `lean/AIRLean/`, and the three standard axioms only (`AxiomAudit.lean`, `StatementsAudit.lean`).

## Publishing a bug

Do not name or describe an unreported third-party bug in any public commit, issue, PR, test, or [docs/bugs.md](../docs/bugs.md). Report it through the upstream channel in [SECURITY.md](SECURITY.md) while keeping drafts in `AIRLEAN_PRIVATE_BUGS`. Add it to `docs/bugs.md` and `tests/fixtures/regress/` only after it is public upstream and passes [docs/analyses.md](../docs/analyses.md#confirming-a-new-finding).

## Reporting issues

Use the GitHub issue templates for bugs and false positives and include `airlean --version`. Report security issues and unreported upstream library bugs via [SECURITY.md](SECURITY.md).
