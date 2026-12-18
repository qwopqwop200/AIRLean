"""Tests for GitHub Action v1 (`action.yml`) and PR-mode example workflow."""
from __future__ import annotations

import json
import os
import subprocess
import sys
from pathlib import Path

import pytest

REPO = Path(__file__).resolve().parents[1]


def test_action_yml_v1_contract():
    yaml = pytest.importorskip("yaml")
    doc = yaml.safe_load((REPO / "action.yml").read_text(encoding="utf-8"))
    inputs = doc["inputs"]
    assert inputs["airlean"]["default"] == "airlean>=1,<2"
    assert inputs["baseline"]["default"] == "auto"
    assert inputs["upload-sarif"]["default"] == "false"
    assert "kernel-spec" in inputs

    outputs = doc["outputs"]
    for key in ("exit-code", "sarif", "json", "diff-json", "baseline-restored"):
        assert key in outputs

    steps = doc["runs"]["steps"]
    uses = [s.get("uses", "") for s in steps if "uses" in s]
    assert any(u.startswith("actions/cache/restore@") for u in uses)
    assert any(u.startswith("actions/cache/save@") for u in uses)
    assert any(u.startswith("github/codeql-action/upload-sarif@") for u in uses)

    # Example workflow exists and references @v1
    wf = yaml.safe_load((REPO / "examples" / "github-action" / "airlean-pr.yml").read_text(encoding="utf-8"))
    job_steps = wf["jobs"]["airlean"]["steps"]
    action_step = next(s for s in job_steps if str(s.get("uses", "")).startswith("qwopqwop200/AIRLean@"))
    assert action_step["uses"] == "qwopqwop200/AIRLean@v1"
    assert action_step["with"]["baseline"] == "auto"
    assert action_step["with"]["upload-sarif"] == "false"


@pytest.mark.toolchain
def test_action_pr_mode_flow_end_to_end(tmp_path: Path):
    """Simulate push (save baseline) -> PR (restore baseline + diff + SARIF) using the action's check step."""
    yaml = pytest.importorskip("yaml")
    doc = yaml.safe_load((REPO / "action.yml").read_text(encoding="utf-8"))
    check_step = next(s for s in doc["runs"]["steps"] if s.get("id") == "check")
    script = check_step["run"]

    runner_temp = tmp_path / "temp"
    runner_temp.mkdir()
    summary = tmp_path / "summary.md"
    gh_out = tmp_path / "gh_output.txt"
    ex = REPO / "examples" / "shader_project"

    bin_dir = str(Path(sys.executable).parent)
    base_env = {
        **os.environ,
        "PATH": f"{bin_dir}:{os.environ.get('PATH', '')}",
        "RUNNER_TEMP": str(runner_temp),
        "AIRLEAN_OUT": str(runner_temp / "airlean"),
        "GITHUB_STEP_SUMMARY": str(summary),
        "GITHUB_OUTPUT": str(gh_out),
        "COMMAND": "",
        "ARGS": "--no-gpu",
        "CHANGED_SINCE": "false",
    }

    # 1) Push on main: clean shader saved as baseline
    push_env = {
        **base_env,
        "KERNEL_SPEC": str(ex / "launch_fixed.json"),
        "COMPARE_BASELINE": "false",
        "SAVE_BASELINE": "true",
    }
    r1 = subprocess.run(["bash", "-euo", "pipefail", "-c", script], env=push_env, capture_output=True, text=True)
    assert r1.returncode == 0, r1.stderr
    baseline_file = runner_temp / "airlean" / "baseline" / "baseline.json"
    assert baseline_file.is_file()

    # 2) PR introducing a bug: compares against baseline, writes diff JSON + SARIF, reports exit-code=1
    gh_out.write_text("", encoding="utf-8")
    pr_env = {
        **base_env,
        "KERNEL_SPEC": str(ex / "launch_bug.json"),
        "COMPARE_BASELINE": "true",
        "SAVE_BASELINE": "false",
    }
    r2 = subprocess.run(["bash", "-euo", "pipefail", "-c", script], env=pr_env, capture_output=True, text=True)
    assert r2.returncode == 0, r2.stderr
    outs = dict(line.split("=", 1) for line in gh_out.read_text(encoding="utf-8").splitlines() if "=" in line)
    assert outs["exit-code"] == "1"
    assert Path(outs["sarif"]).is_file()
    assert Path(outs["diff-json"]).is_file()
    diff_doc = json.loads(Path(outs["diff-json"]).read_text(encoding="utf-8"))
    assert diff_doc["summary"]["added"] >= 1
    assert "### AIRLean baseline diff" in summary.read_text(encoding="utf-8")


@pytest.mark.toolchain
def test_b5_action_has_no_eval_and_blocks_shell_injection(tmp_path: Path):
    """B5: action.yml never uses bash eval and does not execute $(...) in ARGS/COMMAND."""
    yaml = pytest.importorskip("yaml")
    raw = (REPO / "action.yml").read_text(encoding="utf-8")
    assert "eval " not in raw, "action.yml must not use bash eval"
    doc = yaml.safe_load(raw)
    check_step = next(s for s in doc["runs"]["steps"] if s.get("id") == "check")
    script = check_step["run"]
    marker = tmp_path / "pwned"
    runner_temp = tmp_path / "temp"
    runner_temp.mkdir()
    bin_dir = str(Path(sys.executable).parent)
    env = {
        **os.environ,
        "PATH": f"{bin_dir}:{os.environ.get('PATH', '')}",
        "RUNNER_TEMP": str(runner_temp),
        "AIRLEAN_OUT": str(runner_temp / "airlean"),
        "GITHUB_STEP_SUMMARY": str(tmp_path / "summary.md"),
        "GITHUB_OUTPUT": str(tmp_path / "gh_output.txt"),
        "COMMAND": "",
        "KERNEL_SPEC": str(REPO / "examples" / "shader_project" / "launch_fixed.json"),
        "ARGS": f"--no-gpu $(touch {marker})",
        "COMPARE_BASELINE": "false",
        "SAVE_BASELINE": "false",
        "CHANGED_SINCE": "false",
    }
    subprocess.run(["bash", "-euo", "pipefail", "-c", script], env=env, capture_output=True, text=True)
    assert not marker.exists(), "command substitution in ARGS must not execute"


def test_action_doctor_non_gpu_failure_exits_nonzero(tmp_path: Path):
    """P0: when `airlean doctor` fails a non-GPU check (exit 4), the action check step MUST exit 4,
    never silently succeed with exit 0."""
    yaml = pytest.importorskip("yaml")
    doc = yaml.safe_load((REPO / "action.yml").read_text(encoding="utf-8"))
    check_step = next(s for s in doc["runs"]["steps"] if s.get("id") == "check")
    script = check_step["run"]

    fake_bin = tmp_path / "bin"
    fake_bin.mkdir()
    fake_airlean = fake_bin / "airlean"
    fake_airlean.write_text(
        "#!/usr/bin/env python3\n"
        "import json, sys\n"
        "if len(sys.argv) >= 4 and sys.argv[1] == 'doctor' and sys.argv[2] == '--json':\n"
        "    open(sys.argv[3], 'w').write(json.dumps({\n"
        "        'checks': [{'status': 'fail', 'what': 'Lean decider verdictcheck', 'detail': 'stale', 'fix': ''}]\n"
        "    }))\n"
        "    sys.exit(4)\n"
        "sys.exit(0)\n",
        encoding="utf-8",
    )
    fake_airlean.chmod(0o755)

    runner_temp = tmp_path / "temp"
    runner_temp.mkdir()
    env = {
        **os.environ,
        "PATH": f"{fake_bin}:{os.environ.get('PATH', '')}",
        "RUNNER_TEMP": str(runner_temp),
        "AIRLEAN_OUT": str(runner_temp / "airlean"),
        "GITHUB_STEP_SUMMARY": str(tmp_path / "summary.md"),
        "GITHUB_OUTPUT": str(tmp_path / "gh_output.txt"),
        "COMMAND": "python3 -c pass",
        "KERNEL_SPEC": "",
        "ARGS": "",
        "REQUIRE_GPU": "false",
        "COMPARE_BASELINE": "false",
        "SAVE_BASELINE": "false",
        "CHANGED_SINCE": "false",
        "HTML_REPORT": "false",
        "FAIL_ON_COVERAGE_DROP": "false",
    }
    r = subprocess.run(["bash", "-euo", "pipefail", "-c", script], env=env, capture_output=True, text=True)
    assert r.returncode == 4, (r.returncode, r.stdout, r.stderr)


