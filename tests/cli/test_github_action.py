"""Contract and end-to-end tests for the repository-root GitHub Action (`action.yml`). GPU-free."""
from __future__ import annotations

import json
import os
import re
import stat
import subprocess
import sys
import tomllib
from pathlib import Path

import pytest
import yaml

from airlean.cli.parser import build_parser
from airlean.paths import REPO

ACTION_YML = REPO / "action.yml"
PINNED_USES_RE = re.compile(r"[\w.-]+/[\w./-]+@[0-9a-f]{40}")
USES_LINE_RE = re.compile(r"^\s*(?:-\s+)?uses:\s*(\S+)(.*)$", re.M)


def _load_action() -> dict:
    return yaml.safe_load(ACTION_YML.read_text(encoding="utf-8"))


def _step_by_id(doc: dict, step_id: str) -> dict:
    for step in doc["runs"]["steps"]:
        if step.get("id") == step_id:
            return step
    raise KeyError(f"step id={step_id!r} not found in action.yml")


def _parse_github_output(path: Path) -> dict[str, str]:
    out: dict[str, str] = {}
    if not path.is_file():
        return out
    for line in path.read_text(encoding="utf-8").splitlines():
        if "=" in line:
            k, v = line.split("=", 1)
            out[k] = v
    return out


def _make_stub_airlean(tmp_path: Path) -> tuple[Path, Path]:
    """Create an executable stub `airlean` script in `tmp_path` that logs invocations and mimics
    `record`, `doctor --json`, and `analyze`."""
    log_path = tmp_path / "stub_invocations.jsonl"
    stub = tmp_path / "airlean"
    stub.write_text(
        f"""#!{sys.executable}
import json
import os
import sys
from pathlib import Path

log_file = Path({str(log_path)!r})
argv = sys.argv[1:]
with log_file.open("a", encoding="utf-8") as fh:
    fh.write(json.dumps({{"argv": argv, "AIRLEAN_NO_GPU": os.environ.get("AIRLEAN_NO_GPU", "")}}) + "\\n")

if not argv:
    sys.exit(2)

cmd = argv[0]
if cmd == "doctor":
    gpu_status = os.environ.get("STUB_GPU_STATUS", "fail")
    doc = {{
        "schema": "airlean-doctor",
        "schema_version": 1,
        "checks": [{{"status": gpu_status, "what": "GPU", "detail": "stub", "fix": ""}}],
    }}
    print(json.dumps(doc))
    sys.exit(0 if gpu_status == "ok" else 4)

if cmd == "record":
    rec_path = None
    for tok in argv[1:]:
        if tok == "--":
            break
        if not tok.startswith("-"):
            rec_path = Path(tok)
            break
    if rec_path is not None and os.environ.get("STUB_SKIP_REC_FILE") != "1":
        rec_path.parent.mkdir(parents=True, exist_ok=True)
        rec_path.write_text('{{"seq": 0, "kernel": "stub_k"}}\\n', encoding="utf-8")
    sys.exit(int(os.environ.get("STUB_RECORD_RC", "0")))

if cmd == "analyze":
    json_out = None
    sarif_out = None
    emit_github = False
    fail_on_arg = None
    i = 2
    while i < len(argv):
        tok = argv[i]
        if tok == "--json" and i + 1 < len(argv):
            json_out = Path(argv[i + 1])
            i += 2
        elif tok == "--format" and i + 1 < len(argv):
            fmt = argv[i + 1]
            if fmt.startswith("sarif:"):
                sarif_out = Path(fmt.split(":", 1)[1])
            elif fmt == "github":
                emit_github = True
            i += 2
        elif tok == "--fail-on" and i + 1 < len(argv):
            fail_on_arg = argv[i + 1]
            i += 2
        else:
            i += 1

    findings = json.loads(os.environ.get("STUB_FINDINGS_JSON", "[]"))
    fail_tiers = set((fail_on_arg or "confirmed,definite").split(","))
    hit = any(
        f.get("tier") in fail_tiers and not (f.get("details") or {{}}).get("suppressed")
        for f in findings
    )
    rc = int(os.environ.get("STUB_ANALYZE_RC", "1" if hit else "0"))

    if json_out is not None:
        json_out.parent.mkdir(parents=True, exist_ok=True)
        json_out.write_text(json.dumps({{
            "schema": "airlean-findings",
            "schema_version": 1,
            "exit_code": rc,
            "findings": findings,
        }}), encoding="utf-8")

    if sarif_out is not None:
        sarif_out.parent.mkdir(parents=True, exist_ok=True)
        sarif_out.write_text(json.dumps({{
            "version": "2.1.0",
            "runs": [{{"tool": {{"driver": {{"name": "AIRLean"}}}}, "results": []}}],
        }}), encoding="utf-8")

    if emit_github:
        for f in findings:
            if f.get("tier") in ("confirmed", "definite") and not (f.get("details") or {{}}).get("suppressed"):
                print(f"::error title=[{{f['tier'].upper()}}] {{f['kind']}} in {{f['kernel']}}::{{f['message']}}")
        summary_path = os.environ.get("GITHUB_STEP_SUMMARY")
        if summary_path:
            with open(summary_path, "a", encoding="utf-8") as sf:
                sf.write(f"### AIRLean stub: exit {{rc}}\\n")

    sys.exit(rc)

sys.exit(2)
""",
        encoding="utf-8",
    )
    stub.chmod(stub.stat().st_mode | stat.S_IXUSR | stat.S_IXGRP | stat.S_IXOTH)
    return stub, log_path


def _run_action_pipeline(
    tmp_path: Path,
    stub: Path,
    *,
    command: str = "pytest tests/metal",
    fail_on: str = "definite",
    extra_args: str = "",
    no_gpu: str = "auto",
    working_directory: str | None = None,
    extra_env: dict[str, str] | None = None,
) -> dict:
    """Execute the actual `record`, `analyze`, and `enforce` step scripts from `action.yml`."""
    doc = _load_action()
    work_dir = tmp_path / "action-work"
    work_dir.mkdir(parents=True, exist_ok=True)
    cwd = working_directory or str(tmp_path)
    summary_file = tmp_path / "step_summary.md"

    base_env = {
        "PATH": os.environ.get("PATH", "/usr/bin:/bin"),
        "AIRLEAN_BIN": str(stub),
        "PYTHON_BIN": sys.executable,
        "AIRLEAN_WORK_DIR": str(work_dir),
        "GITHUB_STEP_SUMMARY": str(summary_file),
        **(extra_env or {}),
    }

    # Step: record
    rec_out_file = tmp_path / "gh_output_record.txt"
    rec_env = {
        **base_env,
        "GITHUB_OUTPUT": str(rec_out_file),
        "INPUT_COMMAND": command,
        "INPUT_EXTRA_ARGS": extra_args,
        "INPUT_WORKING_DIRECTORY": cwd,
    }
    rec_proc = subprocess.run(
        ["bash", "-c", _step_by_id(doc, "record")["run"]],
        env=rec_env,
        capture_output=True,
        text=True,
        check=False,
        timeout=60,
    )
    assert rec_proc.returncode == 0, rec_proc.stdout + rec_proc.stderr
    rec_outputs = _parse_github_output(rec_out_file)

    # Step: analyze
    an_out_file = tmp_path / "gh_output_analyze.txt"
    an_env = {
        **base_env,
        "GITHUB_OUTPUT": str(an_out_file),
        "RECORDING_PATH": rec_outputs.get("recording-path", ""),
        "RECORD_EXIT_CODE": rec_outputs.get("record-exit-code", "0"),
        "INPUT_FAIL_ON": fail_on,
        "INPUT_EXTRA_ARGS": extra_args,
        "INPUT_NO_GPU": no_gpu,
        "INPUT_WORKING_DIRECTORY": cwd,
    }
    an_proc = subprocess.run(
        ["bash", "-c", _step_by_id(doc, "analyze")["run"]],
        env=an_env,
        capture_output=True,
        text=True,
        check=False,
        timeout=60,
    )
    assert an_proc.returncode == 0, an_proc.stdout + an_proc.stderr
    an_outputs = _parse_github_output(an_out_file)

    # Step: enforce
    enf_env = {
        **base_env,
        "AIRLEAN_EXIT_CODE": an_outputs.get("exit-code", ""),
        "INPUT_FAIL_ON": fail_on,
    }
    enf_proc = subprocess.run(
        ["bash", "-c", _step_by_id(doc, "enforce")["run"]],
        env=enf_env,
        capture_output=True,
        text=True,
        check=False,
        timeout=60,
    )

    return {
        "record_proc": rec_proc,
        "record_outputs": rec_outputs,
        "analyze_proc": an_proc,
        "analyze_outputs": an_outputs,
        "enforce_proc": enf_proc,
        "summary_file": summary_file,
    }


def _read_invocations(log_path: Path) -> list[dict]:
    if not log_path.is_file():
        return []
    return [json.loads(line) for line in log_path.read_text(encoding="utf-8").splitlines() if line.strip()]


# --------------------------------------------------------------------------- schema & security tests


def test_action_yml_schema_inputs_outputs_and_security():
    """`action.yml` has valid composite action metadata, required inputs/outputs,
    pinned `uses:` SHAs, conditional SARIF upload, and zero `${{` inside `run:` blocks."""
    raw = ACTION_YML.read_text(encoding="utf-8")
    doc = yaml.safe_load(raw)

    assert isinstance(doc.get("name"), str) and doc["name"].strip()
    assert isinstance(doc.get("description"), str) and doc["description"].strip()
    assert doc.get("branding", {}).get("icon")
    assert doc.get("branding", {}).get("color")
    assert doc["runs"]["using"] == "composite"
    steps = doc["runs"]["steps"]
    assert isinstance(steps, list) and len(steps) >= 5

    inputs = doc["inputs"]
    for req in ("command", "fail-on", "upload-sarif", "python-version", "extra-args"):
        assert req in inputs, f"missing required input {req!r}"
        assert inputs[req].get("description")
    assert inputs["command"]["required"] is True
    assert inputs["fail-on"]["default"] == "definite"
    assert inputs["upload-sarif"]["default"] == "true"
    assert inputs["python-version"]["default"] == "3.12"
    assert inputs["extra-args"]["default"] == ""

    outputs = doc["outputs"]
    for out_name in ("sarif-file", "findings-file", "exit-code", "definite-count", "confirmed-count", "suspect-count"):
        assert out_name in outputs, f"missing output {out_name!r}"
        assert outputs[out_name].get("value", "").startswith("${{ steps.")

    # Security: never interpolate `${{ ... }}` directly inside any `run:` block
    for step in steps:
        run_block = step.get("run")
        if run_block is not None:
            assert "${{" not in run_block, (
                f"step {step.get('name')!r} interpolates GitHub expression directly inside `run:`"
            )
            assert step.get("shell") == "bash"

    # Supply chain: every `uses:` is pinned to a 40-hex commit SHA with `# vX.Y.Z` comment
    uses = USES_LINE_RE.findall(raw)
    assert len(uses) >= 2
    for ref, rest in uses:
        assert PINNED_USES_RE.fullmatch(ref), f"unpinned action ref: {ref}"
        assert re.match(r"\s+#\s*v\d", rest), f"missing version comment on {ref}: {rest!r}"

    # Conditional SARIF upload runs with `always()` before exit enforcement
    sarif_idx = next(
        i for i, s in enumerate(steps)
        if str(s.get("uses", "")).startswith("github/codeql-action/upload-sarif@")
    )
    enforce_idx = next(i for i, s in enumerate(steps) if s.get("id") == "enforce")
    assert sarif_idx < enforce_idx, "SARIF upload must run before exit-code enforcement"
    sarif_cond = steps[sarif_idx].get("if", "")
    assert "always()" in sarif_cond
    assert "inputs.upload-sarif == 'true'" in sarif_cond
    assert "steps.analyze.outputs.sarif-exists == 'true'" in sarif_cond


def test_action_cli_flags_match_real_airlean_parsers():
    """Every `airlean` subcommand and flag invoked by `action.yml` is accepted by `build_parser()`."""
    parser = build_parser()

    rec_ns = parser.parse_args(["record", "--allow-empty", "out.jsonl", "--", "pytest", "tests/metal"])
    assert rec_ns.sub == "record"
    assert rec_ns.allow_empty is True
    assert rec_ns.out == "out.jsonl"
    rec_cmd = rec_ns.cmd[1:] if rec_ns.cmd[:1] == ["--"] else rec_ns.cmd
    assert rec_cmd == ["pytest", "tests/metal"]

    doc_ns = parser.parse_args(["doctor", "--json"])
    assert doc_ns.sub == "doctor"
    assert doc_ns.json == "-"

    an_ns = parser.parse_args([
        "analyze",
        "out.jsonl",
        "--json", "findings.json",
        "--format", "sarif:airlean.sarif",
        "--format", "github",
        "--fail-on", "definite",
        "--no-gpu",
    ])
    assert an_ns.sub == "analyze"
    assert an_ns.json == "findings.json"
    assert an_ns.format == [("sarif", "airlean.sarif"), ("github", None)]
    assert an_ns.fail_on == frozenset({"definite"})
    assert an_ns.no_gpu is True

    # Also verify `airlean report` accepts the same format flags documented in docs/ci.md / usage.md
    rep_ns = parser.parse_args(["report", "findings.json", "--format", "sarif:a.sarif", "--format", "github"])
    assert rep_ns.sub == "report"
    assert rep_ns.format == [("sarif", "a.sarif"), ("github", None)]

    # Confirm CLI rejects `none` (which is why action.yml handles `fail-on: none` without passing `--fail-on none`)
    with pytest.raises(SystemExit) as exc:
        parser.parse_args(["analyze", "out.jsonl", "--fail-on", "none"])
    assert exc.value.code == 2


# --------------------------------------------------------------------------- end-to-end step execution tests


def test_action_e2e_clean_run(tmp_path: Path):
    """Clean run exits 0, writes SARIF and JSON, emits zero counts, and auto-enables --no-gpu when no Apple GPU."""
    stub, log_path = _make_stub_airlean(tmp_path)
    res = _run_action_pipeline(tmp_path, stub, command="pytest tests/metal", fail_on="definite")

    assert res["enforce_proc"].returncode == 0
    out = res["analyze_outputs"]
    assert out["exit-code"] == "0"
    assert out["sarif-exists"] == "true"
    assert Path(out["sarif-file"]).is_file()
    assert Path(out["findings-file"]).is_file()
    assert out["definite-count"] == "0"
    assert out["confirmed-count"] == "0"
    assert out["suspect-count"] == "0"

    invocations = _read_invocations(log_path)
    assert invocations[0]["argv"][:2] == ["record", res["record_outputs"]["recording-path"]]
    assert invocations[0]["argv"][-3:] == ["--", "pytest", "tests/metal"]
    assert invocations[1]["argv"] == ["doctor", "--json"]
    analyze_inv = invocations[2]
    assert analyze_inv["argv"][:2] == ["analyze", res["record_outputs"]["recording-path"]]
    assert "--no-gpu" in analyze_inv["argv"]
    assert analyze_inv["AIRLEAN_NO_GPU"] == "1"
    assert "--fail-on" in analyze_inv["argv"]
    idx = analyze_inv["argv"].index("--fail-on")
    assert analyze_inv["argv"][idx + 1] == "definite"
    assert "--format" in analyze_inv["argv"]
    assert "github" in analyze_inv["argv"]


def test_action_e2e_finding_fail_on_definite_still_writes_sarif(tmp_path: Path):
    """With a DEFINITE finding and `fail-on=definite`, SARIF & GitHub annotations are emitted and
    `enforce` exits 1 while suppressed findings are excluded from counts."""
    stub, _ = _make_stub_airlean(tmp_path)
    findings = [
        {"kind": "oob-read", "tier": "definite", "kernel": "bad_k", "message": "read past end"},
        {"kind": "race", "tier": "definite", "kernel": "sup_k", "message": "known", "details": {"suppressed": "rule"}},
        {"kind": "race", "tier": "suspect", "kernel": "sus_k", "message": "inexact snapshot"},
    ]
    res = _run_action_pipeline(
        tmp_path,
        stub,
        fail_on="definite",
        extra_env={"STUB_FINDINGS_JSON": json.dumps(findings)},
    )

    assert res["enforce_proc"].returncode == 1
    out = res["analyze_outputs"]
    assert out["exit-code"] == "1"
    assert out["sarif-exists"] == "true"
    assert Path(out["sarif-file"]).is_file()
    assert out["definite-count"] == "1"
    assert out["confirmed-count"] == "0"
    assert out["suspect-count"] == "1"
    assert "::error title=[DEFINITE] oob-read in bad_k::read past end" in res["analyze_proc"].stdout
    assert "AIRLean stub: exit 1" in res["summary_file"].read_text(encoding="utf-8")


def test_action_e2e_fail_on_none_emits_sarif_and_exits_zero(tmp_path: Path):
    """`fail-on=none` omits `--fail-on` from `airlean analyze`, writes SARIF, reports finding counts,
    and exits 0 even when findings are present."""
    stub, log_path = _make_stub_airlean(tmp_path)
    findings = [{"kind": "oob-write", "tier": "definite", "kernel": "bad_w", "message": "oob"}]
    res = _run_action_pipeline(
        tmp_path,
        stub,
        fail_on="none",
        extra_env={"STUB_FINDINGS_JSON": json.dumps(findings)},
    )

    assert res["enforce_proc"].returncode == 0
    out = res["analyze_outputs"]
    assert out["exit-code"] == "0"
    assert out["sarif-exists"] == "true"
    assert out["definite-count"] == "1"

    analyze_inv = next(inv for inv in _read_invocations(log_path) if inv["argv"][0] == "analyze")
    assert "--fail-on" not in analyze_inv["argv"]


def test_action_e2e_extra_args_gpu_auto_and_shell_injection_safety(tmp_path: Path):
    """`extra-args` are forwarded via `shlex.split`, `no-gpu=auto` keeps GPU enabled when `doctor`
    reports GPU ok, and shell metacharacters in inputs are never executed."""
    stub, log_path = _make_stub_airlean(tmp_path)
    pwned = tmp_path / "pwned"
    res = _run_action_pipeline(
        tmp_path,
        stub,
        command=f'./run_test "; touch {pwned}"',
        extra_args=f'--quick --allow-empty --kernel "softmax*" --skip-kernel "$(touch {pwned})"',
        no_gpu="auto",
        extra_env={"STUB_GPU_STATUS": "ok"},
    )

    assert res["enforce_proc"].returncode == 0
    assert not pwned.exists(), "shell metacharacter in inputs must never execute"

    invocations = _read_invocations(log_path)
    rec_argv = invocations[0]["argv"]
    assert "--allow-empty" in rec_argv
    assert rec_argv[-2:] == ["./run_test", f"; touch {pwned}"]

    analyze_inv = next(inv for inv in invocations if inv["argv"][0] == "analyze")
    assert "--no-gpu" not in analyze_inv["argv"]
    assert analyze_inv["AIRLEAN_NO_GPU"] == ""
    assert "--quick" in analyze_inv["argv"]
    assert "--allow-empty" in analyze_inv["argv"]
    k_idx = analyze_inv["argv"].index("--kernel")
    assert analyze_inv["argv"][k_idx + 1] == "softmax*"
    sk_idx = analyze_inv["argv"].index("--skip-kernel")
    assert analyze_inv["argv"][sk_idx + 1] == f"$(touch {pwned})"


def test_action_e2e_record_exit_precedence_and_invalid_fail_on(tmp_path: Path):
    """Record failure (exit 3) still runs analyze: finding exit 1 wins over 3, clean analyze
    preserves 3, and invalid `fail-on` fails with exit 2."""
    stub, _ = _make_stub_airlean(tmp_path)

    # 1. Record exited 3 (program crashed), analyze finds DEFINITE -> exit 1 wins
    findings = [{"kind": "oob-write", "tier": "definite", "kernel": "crash_k", "message": "fault"}]
    res_bug = _run_action_pipeline(
        tmp_path / "case1",
        stub,
        fail_on="definite",
        extra_env={"STUB_RECORD_RC": "3", "STUB_FINDINGS_JSON": json.dumps(findings)},
    )
    assert res_bug["enforce_proc"].returncode == 1

    # 2. Record exited 3 (program crashed), analyze finds nothing -> exit 3 preserved
    res_untrusted = _run_action_pipeline(
        tmp_path / "case2",
        stub,
        fail_on="definite",
        extra_env={"STUB_RECORD_RC": "3"},
    )
    assert res_untrusted["enforce_proc"].returncode == 3

    # 3. Invalid fail-on -> exit 2
    res_bad = _run_action_pipeline(tmp_path / "case3", stub, fail_on="bogus")
    assert res_bad["enforce_proc"].returncode == 2
    assert res_bad["analyze_outputs"]["sarif-exists"] == "false"


# --------------------------------------------------------------------------- packaging & audit tests


def test_action_yml_excluded_from_wheel_and_passes_prepublish_audit():
    """`action.yml` stays outside the Python wheel packaging rules and passes `prepublish_audit.py`."""
    pyproject = tomllib.loads((REPO / "pyproject.toml").read_text(encoding="utf-8"))
    pkg_find = pyproject["tool"]["setuptools"]["packages"]["find"]
    assert pkg_find["include"] == ["airlean*"]
    pkg_data = pyproject["tool"]["setuptools"]["package-data"]
    assert all(k.startswith("airlean") for k in pkg_data)
    assert all("action.yml" not in v for vals in pkg_data.values() for v in vals)

    # Verify prepublish_audit scans action.yml and docs/ci.md cleanly
    import importlib.util

    spec = importlib.util.spec_from_file_location("prepublish_audit_act", REPO / "scripts" / "prepublish_audit.py")
    audit = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(audit)
    for rel in ("action.yml", "docs/ci.md", "tests/cli/test_github_action.py"):
        text = (REPO / rel).read_text(encoding="utf-8")
        assert audit.scan_text(rel, text) == [], f"prepublish_audit failed on {rel}"
