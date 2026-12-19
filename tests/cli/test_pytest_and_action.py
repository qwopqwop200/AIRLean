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
