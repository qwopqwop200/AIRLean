"""Contract tests ensuring CI/CD workflows use only free GitHub-hosted runners."""
from __future__ import annotations

import re

import pytest

from airlean.paths import REPO

ALLOWED_FREE_RUNNERS = {"ubuntu-latest", "macos-latest", "macos-15", "macos-26"}


def test_all_workflows_use_only_free_hosted_runners():
    yaml = pytest.importorskip("yaml")
    wf_dir = REPO / ".github" / "workflows"
    files = sorted(list(wf_dir.glob("*.yml")) + list(wf_dir.glob("*.yaml")))
    assert files, "expected at least one workflow under .github/workflows"

    for wf_path in files:
        raw = wf_path.read_text(encoding="utf-8")
        assert "self-hosted" not in raw, f"{wf_path.name} must not require a self-hosted runner"
        assert "macos-14" not in raw, f"{wf_path.name} must not use retired macos-14 runner"
        assert not re.search(r"\bsecrets\.", raw), f"{wf_path.name} must not require paid/external secrets"

        wf = yaml.safe_load(raw)
        jobs = wf.get("jobs", {})
        assert jobs, f"{wf_path.name} has no jobs"
        for job_id, job in jobs.items():
            runs_on = job.get("runs-on")
            assert isinstance(runs_on, str), f"{wf_path.name}:{job_id} must target a single free hosted runner"
            assert runs_on in ALLOWED_FREE_RUNNERS, (
                f"{wf_path.name}:{job_id} uses {runs_on!r}; allowed free runners: {sorted(ALLOWED_FREE_RUNNERS)}"
            )
            assert "-large" not in runs_on and "-xlarge" not in runs_on
