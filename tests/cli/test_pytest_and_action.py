"""K7: `pytest_plugin.py` structured exports (`--airlean-json`, `--airlean-sarif`,
`--airlean-html`), analysis options, per-test nodeid attribution (serial & `-n 2` xdist),
and `action.yml` hardened modes (`require-gpu`, `osv`, `pytest`, HTML artifact, coverage drop)."""
from __future__ import annotations

import json
import os
import subprocess
import sys
from pathlib import Path

import pytest

from airlean import pytest_plugin as pp
from airlean.analyze import Analysis, Coverage
from airlean.dispatch import DEFINITE, Finding

REPO = Path(__file__).resolve().parents[2]


def test_pytest_plugin_exports_serial_and_xdist_nodeid_attribution(tmp_path: Path):
    """`_build_session_doc` + `_write_exports` produce valid schema-v1 JSON, SARIF 2.1.0,
    and standalone HTML with per-test `test_nodeid` attribution in both serial and xdist modes."""
    f1 = Finding("oob-read", DEFINITE, "k_alpha", "read past end", line=10, src="a.metal:5")
    f2 = Finding("race", DEFINITE, "k_beta", "missing barrier", line=22, details={"other_line": 28})
    a1 = Analysis(findings=[f1], coverage=Coverage(launches=2, full=2))
    a2 = Analysis(findings=[f2], coverage=Coverage(launches=1, full=1))

    # 1. Serial mode exports
    j_ser = tmp_path / "serial.json"
    s_ser = tmp_path / "serial.sarif"
    h_ser = tmp_path / "serial.html"
    st = pp._State(
        folder=tmp_path,
        main=str(tmp_path / "idle.jsonl"),
        owned=False,
        fail_on=frozenset({"confirmed", "definite"}),
        keep=False,
        json_out=str(j_ser),
        sarif_out=str(s_ser),
        html_out=str(h_ser),
        no_gpu=True,
        no_hazard=True,
    )
    st.results = [("tests/test_a.py::test_one", a1, ""), ("tests/test_b.py::test_two", a2, "")]
    st.timings = [("tests/test_a.py::test_one", 0.1, 0.2), ("tests/test_b.py::test_two", 0.3, 0.4)]
    written = pp._write_exports(st, [])
    assert len(written) == 3

    doc = json.loads(j_ser.read_text())
    assert doc["schema"] == "airlean-findings" and doc["exit_code"] == 1
    assert doc["coverage"]["launches"] == 3 and doc["coverage"]["full"] == 3
    assert doc["stats"]["test_count"] == 2
    assert [f["details"]["test_nodeid"] for f in doc["findings"]] == [
        "tests/test_a.py::test_one",
        "tests/test_b.py::test_two",
    ]
    sarif_doc = json.loads(s_ser.read_text())
    assert sarif_doc["version"] == "2.1.0" and len(sarif_doc["runs"][0]["results"]) == 2
    html_text = h_ser.read_text()
    assert "<!DOCTYPE html>" in html_text and "k_alpha" in html_text and "k_beta" in html_text

    # 2. xdist worker aggregation -> controller exports
    sess = tmp_path / "xdist_sess"
    sess.mkdir()
    w0 = pp._State(folder=sess / "gw0", main="", owned=True, fail_on=frozenset({"definite"}),
                   keep=False, worker_id="gw0", session_dir=sess)
    w1 = pp._State(folder=sess / "gw1", main="", owned=True, fail_on=frozenset({"definite"}),
                   keep=False, worker_id="gw1", session_dir=sess)
    pp._record_worker_summary(w0, "tests/test_a.py::test_one", a1, "", 0.1, 0.2)
    pp._record_worker_summary(w1, "tests/test_b.py::test_two", a2, "", 0.3, 0.4)

    rows = pp._load_worker_summaries(sess)
    assert len(rows) == 2
    j_xd = tmp_path / "xdist.json"
    s_xd = tmp_path / "xdist.sarif"
    h_xd = tmp_path / "xdist.html"
    ctrl = pp._State(folder=None, main="", owned=False, fail_on=frozenset({"definite"}),
                     keep=False, session_dir=sess, json_out=str(j_xd), sarif_out=str(s_xd), html_out=str(h_xd))
    pp._write_exports(ctrl, rows)
    xd_doc = json.loads(j_xd.read_text())
    import jsonschema
    from airlean.paths import REPO
    schema = json.loads((REPO / "docs" / "schema" / "findings-v1.json").read_text())
    jsonschema.validate(xd_doc, schema)
    assert xd_doc["stats"]["test_count"] == 2
    assert len(xd_doc["pytest_tests"]) == 2
    assert {f["details"]["test_nodeid"] for f in xd_doc["findings"]} == {
        "tests/test_a.py::test_one",
        "tests/test_b.py::test_two",
    }
    assert json.loads(s_xd.read_text())["version"] == "2.1.0"
    assert "k_beta" in h_xd.read_text()


def test_pytest_plugin_cli_xdist_e2e_exports(tmp_path: Path):
    """Real `pytest -n 2 --airlean --airlean-sarif ... --airlean-json ... --airlean-html ...`
    runs cleanly across 2 xdist workers and writes all three structured report files."""
    pytest.importorskip("xdist")
    test_file = tmp_path / "test_mini.py"
    test_file.write_text(
        "def test_first():\n    assert 1 + 1 == 2\n\n"
        "def test_second():\n    assert 2 + 2 == 4\n"
    )
    j_out = tmp_path / "out.json"
    s_out = tmp_path / "out.sarif"
    h_out = tmp_path / "out.html"
    env = {k: v for k, v in os.environ.items()
           if k not in ("PYTEST_XDIST_WORKER", "PYTEST_XDIST_WORKER_COUNT", "PYTEST_XDIST_TESTRUNUID")}
    proc = subprocess.run(
        [
            sys.executable, "-m", "pytest", "-n", "2",
            "--airlean", "--airlean-no-gpu", "--airlean-no-hazard",
            "--airlean-json", str(j_out),
            "--airlean-sarif", str(s_out),
            "--airlean-html", str(h_out),
            str(test_file),
        ],
        capture_output=True,
        text=True,
        env=env,
        check=False,
    )
    assert proc.returncode == 0, proc.stdout + proc.stderr
    doc = json.loads(j_out.read_text())
    assert doc["schema"] == "airlean-findings"
    assert doc["stats"]["test_count"] == 2
    sarif_doc = json.loads(s_out.read_text())
    assert sarif_doc["version"] == "2.1.0"
    assert "<!DOCTYPE html>" in h_out.read_text()


def test_action_yml_k7_modes_require_gpu_osv_and_html(tmp_path: Path):
    """Verify K7 inputs/outputs (`mode`, `require-gpu`, `html-report`, `fail-on-coverage-drop`,
    `cache-results`, `upload-html-artifact`) and execute `osv` + `require-gpu` failure paths."""
    yaml = pytest.importorskip("yaml")
    doc = yaml.safe_load((REPO / "action.yml").read_text(encoding="utf-8"))
    for inp in ("mode", "require-gpu", "fail-on-coverage-drop", "html-report",
                "upload-html-artifact", "cache-results"):
        assert inp in doc["inputs"], f"missing input {inp}"
    for out_k in ("html", "osv-json"):
        assert out_k in doc["outputs"], f"missing output {out_k}"

    check_step = next(s for s in doc["runs"]["steps"] if s.get("id") == "check")
    script = check_step["run"]
    bin_dir = str(Path(sys.executable).parent)

    # 1. `mode: osv` runs without GPU and writes osv-json output
    runner_temp = tmp_path / "t_osv"
    runner_temp.mkdir()
    gh_out = tmp_path / "gh_osv.txt"
    env_osv = {
        **os.environ,
        "PATH": f"{bin_dir}:{os.environ.get('PATH', '')}",
        "RUNNER_TEMP": str(runner_temp),
        "AIRLEAN_OUT": str(runner_temp / "airlean"),
        "GITHUB_STEP_SUMMARY": str(tmp_path / "sum_osv.md"),
        "GITHUB_OUTPUT": str(gh_out),
        "MODE": "osv",
        "COMMAND": "",
        "KERNEL_SPEC": "",
        "ARGS": "--version fake_clean_lib=1.0.0",
        "REQUIRE_GPU": "false",
        "COMPARE_BASELINE": "false",
        "SAVE_BASELINE": "false",
        "CHANGED_SINCE": "false",
        "FAIL_ON_COVERAGE_DROP": "false",
        "HTML_REPORT": "true",
    }
    r_osv = subprocess.run(["bash", "-euo", "pipefail", "-c", script], env=env_osv, capture_output=True, text=True)
    assert r_osv.returncode == 0, r_osv.stderr
    outs = dict(line.split("=", 1) for line in gh_out.read_text().splitlines() if "=" in line)
    assert outs["exit-code"] == "0"
    assert Path(outs["osv-json"]).is_file()

    # 2. `require-gpu: true` with failing `airlean doctor` shim -> exit-code=3
    fake_bin = tmp_path / "fake_bin"
    fake_bin.mkdir()
    fake_airlean = fake_bin / "airlean"
    fake_airlean.write_text(
        '#!/bin/sh\n'
        'if [ "$1" = "doctor" ]; then\n'
        '  if [ "$2" = "--json" ] && [ -n "$3" ]; then\n'
        '    printf \'{"checks":[{"what":"GPU","status":"fail"}]}\' > "$3"\n'
        '  fi\n'
        '  echo \'no metal\'\n'
        '  exit 1\n'
        'fi\n'
        'exit 0\n'
    )
    fake_airlean.chmod(0o755)
    runner_temp2 = tmp_path / "t_gpu"
    runner_temp2.mkdir()
    gh_out2 = tmp_path / "gh_gpu.txt"
    env_gpu = {
        **env_osv,
        "PATH": f"{fake_bin}:{bin_dir}:{os.environ.get('PATH', '')}",
        "RUNNER_TEMP": str(runner_temp2),
        "AIRLEAN_OUT": str(runner_temp2 / "airlean"),
        "GITHUB_OUTPUT": str(gh_out2),
        "MODE": "kernel",
        "KERNEL_SPEC": str(REPO / "examples" / "shader_project" / "launch_fixed.json"),
        "ARGS": "",
        "REQUIRE_GPU": "true",
    }
    r_gpu = subprocess.run(["bash", "-euo", "pipefail", "-c", script], env=env_gpu, capture_output=True, text=True)
    assert r_gpu.returncode == 0, r_gpu.stderr
    outs2 = dict(line.split("=", 1) for line in gh_out2.read_text().splitlines() if "=" in line)
    assert outs2["exit-code"] == "3"
