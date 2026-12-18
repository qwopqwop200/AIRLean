# Releasing AIRLean

Checklist before pushing a `vX.Y.Z` tag.

## 1. Version and changelog

Update the version in all three places (checked by `tests/test_packaging.py::test_version_synced_across_metadata`):

- [pyproject.toml](pyproject.toml) (`project.version`)
- [CITATION.cff](CITATION.cff) (`version`)
- [CHANGELOG.md](CHANGELOG.md) (top `## <version>` heading, including `### Changes to findings`)

Then run `uv lock` to keep `uv.lock` (read by `scripts/generate_sbom.py`) synced with `pyproject.toml`.

## 2. Local hardware gates (Apple silicon Mac)

Run on a real Apple silicon Mac before tagging:

```bash
python3 scripts/lean_forbidden.py lean
(cd lean && lake build && lake env lean AxiomAudit.lean)
scripts/preflight.sh
.venv/bin/python -m pytest -m gpu
scripts/gpu_gate.sh
.venv/bin/python scripts/ledger.py
.venv/bin/python scripts/prepublish_audit.py
```

Confirm zero failures and zero unexpected verdict moves (`CHANGELOG.md` lists any intended move).

## 3. Dry run on TestPyPI

Trigger `.github/workflows/release.yml` manually (`workflow_dispatch`). Both `build` and
`preflight` must pass before `testpypi` publishes. Install the resulting wheel in a fresh venv
outside the checkout and verify `airlean doctor`.

## 4. Tag and publish

```bash
git tag -a vX.Y.Z -m "AIRLean vX.Y.Z"
git push origin vX.Y.Z
```

`.github/workflows/release.yml` runs `build` (with pinned `SOURCE_DATE_EPOCH`,
`scripts/build_wheel.py --verify-reproducible dist`, clean-venv checks of all 12 bundled Lean
executables and bundled `cadical`, plus CycloneDX 1.5 SBOM and `SHA256SUMS.txt` via
`scripts/generate_sbom.py`) and `preflight` (including `lean_forbidden.py`, `AxiomAudit.lean`, and
`scripts/preflight.sh`). Only after both succeed do `pypi` (with PEP 740 attestations) and
`github-release` (attaching `dist/*`, SBOM, `SHA256SUMS.txt`, and GitHub build provenance / SBOM
attestations) publish the release.

For stable `v1.Y.Z` releases (not prereleases), also move the floating `@v1` GitHub Action major
tag referenced by `docs/usage.md` and `examples/github-action/airlean-pr.yml`:

```bash
git tag -fa v1 -m "AIRLean v1 (v1.Y.Z)" v1.Y.Z
git push --force origin v1
```
