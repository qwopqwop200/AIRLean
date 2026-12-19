"""`airlean report-fp`: redacted repro bundle + path-free environment summary + ISSUE.md."""
from __future__ import annotations

import getpass
import json
import os
from pathlib import Path

from airlean import analyze, cli
from airlean.dispatch import DEFINITE, Dispatch, Finding
from airlean.errors import OK, USAGE
from airlean.report import export
from airlean.report.output import finding_fingerprint
from airlean.tools import doctor


def _fake_export(rec, seq, out, **kw):
    out = Path(out)
    out.mkdir(parents=True, exist_ok=True)
    (out / "buffers").mkdir(exist_ok=True)
    (out / "buffers" / "b0.bin").write_bytes(b"\x01" * 16)
    (out / "launch.json").write_text(json.dumps({
        "kernel": "my_kernel",
        "expect": [["validation", "oob-read", "device"]],
        "buffers": [{"name": "b0", "file": "buffers/b0.bin"}, {"name": "b1", "file": None}],
        "environment": {"library": "mlx 0.32.5"},
    }))


def test_report_fp_writes_bundle_env_and_issue(tmp_path, monkeypatch, capsys):
    rec = tmp_path / "r.jsonl"
    d = Dispatch(kernel="my_kernel", seq=3, pid=7)
    rec.write_text(d.to_json() + "\n")
    f = Finding("oob-read", DEFINITE, "my_kernel", "m", line=12, witness=(7, 0, 3))
    fp = finding_fingerprint(f)
    monkeypatch.setattr(analyze, "run_pipeline", lambda ds, p, opts: analyze.Analysis(findings=[f]))
    monkeypatch.setattr(export, "export", _fake_export)
    monkeypatch.setattr(doctor, "device", lambda: ("Apple M4 Pro", "Apple9"))
    monkeypatch.setattr(doctor, "toolchain", lambda: doctor.Check(doctor.OK, "Metal toolchain", "Apple metal 1"))

    dest = tmp_path / "fp_out"
    assert cli.main(["report-fp", str(rec), "--fingerprint", fp[:8], "--out", str(dest)]) == OK
    out = capsys.readouterr().out
    assert "false-positive report bundle:" in out
    assert (dest / "bundle" / "launch.json").is_file()
    env_text = (dest / "environment.txt").read_text()
    issue_text = (dest / "ISSUE.md").read_text()
    assert "chip:" in env_text and "GPU family Apple9" in env_text
    assert "# False positive in `my_kernel`" in issue_text
    assert "`validation` `oob-read` (device)" in issue_text
    assert "Buffers kept (minimal bytes needed for the symptoms): b0" in issue_text
    assert "Buffers zeroed/redacted: b1" in issue_text
    for private in (os.path.expanduser("~"), os.getcwd(), getpass.getuser()):
        assert private not in env_text
        assert private not in issue_text


def test_report_fp_usage_errors(tmp_path):
    rec = tmp_path / "r.jsonl"
    rec.write_text(Dispatch(kernel="k", seq=0).to_json() + "\n")
    assert cli.main(["report-fp", str(rec)]) == USAGE
    assert cli.main(["report-fp", str(rec), "--seq", "0", "--fingerprint", "abcd1234"]) == USAGE
    full = tmp_path / "nonempty"
    full.mkdir()
    (full / "x").write_text("hi")
    assert cli.main(["report-fp", str(rec), "--seq", "0", "--out", str(full)]) == USAGE
