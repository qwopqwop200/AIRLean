"""Security and contract tests for the self-hosted Apple GPU gate workflow."""
from __future__ import annotations

from pathlib import Path

import pytest

REPO = Path(__file__).resolve().parents[1]


def test_selfhosted_gpu_gate_workflow_security_contract():
    yaml = pytest.importorskip("yaml")
    wf_path = REPO / ".github" / "workflows" / "gpu-gate-selfhosted.yml"
    doc = yaml.safe_load(wf_path.read_text(encoding="utf-8"))

    # YAML 1.1 parsers may parse bare `on:` as boolean True
    triggers = doc.get("on") if "on" in doc else doc.get(True)
    assert isinstance(triggers, dict)
    assert "pull_request" not in triggers, "self-hosted runner MUST NOT trigger on pull_request"
    assert "pull_request_target" not in triggers, "self-hosted runner MUST NOT trigger on pull_request_target"
    assert "workflow_dispatch" in triggers

    assert doc.get("permissions") == {"contents": "read"}

    job = doc["jobs"]["gpu-gate"]
    assert set(job["runs-on"]) >= {"self-hosted", "macOS", "ARM64", "apple-gpu"}
    assert "ENABLE_SELFHOSTED_GPU_GATE" in str(job.get("if", ""))

    checkout = next(s for s in job["steps"] if str(s.get("uses", "")).startswith("actions/checkout@"))
    assert checkout["with"]["persist-credentials"] is False

    runs = "\n".join(str(s.get("run", "")) for s in job["steps"])
    assert "airlean doctor --probes" in runs
    assert "pytest -m gpu" in runs
    assert "scripts/gpu_gate.sh" in runs
    assert "scripts/gpu_gate.sh $GATE_CASES" not in runs, "GATE_CASES must be validated and quoted"
    assert 'scripts/gpu_gate.sh "${cases[@]}"' in runs
    assert "^[A-Za-z0-9_.-]+$" in runs

