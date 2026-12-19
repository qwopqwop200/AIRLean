"""`airlean diff` PR Markdown workflow (coverage regression, stale baseline warning)
and `airlean report-fp` single-archive bundling + suppression snippet."""
from __future__ import annotations

import json
import os
import tarfile
import time
import zipfile

from test_diff import _doc, _finding
from test_report_fp import _fake_export

from airlean import analyze, cli
from airlean.dispatch import DEFINITE, Dispatch, Finding
from airlean.errors import FINDINGS, OK
from airlean.report import export
from airlean.report.diff import diff_documents, format_diff, format_diff_markdown
from airlean.report.output import finding_fingerprint
from airlean.tools import doctor


def test_diff_markdown_pr_comment_coverage_regression_and_stale_baseline(tmp_path, capsys):
    old = _doc(
        [_finding("aaaa1111aaaa1111", tier="definite", kind="oob-write", kernel="k_fixed")],
        launches=10,
        full=10,
    )
    old["airlean_version"] = "0.0.9"
    old["environment"]["gpu"] = "Apple M3 Pro"
    new = _doc(
        [_finding("bbbb2222bbbb2222", tier="confirmed", kind="race", kernel="k_new")],
        launches=10,
        full=6,
        recording=["unrecorded-child"],
    )
    old_p = tmp_path / "base.json"
    new_p = tmp_path / "curr.json"
    old_p.write_text(json.dumps(old))
    new_p.write_text(json.dumps(new))
    # Set baseline mtime 45 days in the past -> triggers stale baseline warning
    old_time = time.time() - 45 * 86400
    os.utime(old_p, (old_time, old_time))

    res = diff_documents(old, new, old_path=old_p, max_age_days=30)
    assert len(res["warnings"]) >= 3
    assert any("0.0.9" in w for w in res["warnings"])
    assert any("Apple M3 Pro" in w for w in res["warnings"])
    assert any("45 days old" in w for w in res["warnings"])

    txt = format_diff(res, "base.json", "curr.json")
    assert "baseline warnings:" in txt

    md = format_diff_markdown(res, "base.json", "curr.json")
    assert "<!-- airlean-diff -->" in md
    assert "> [!WARNING]" in md
    assert "> [!CAUTION]" in md
    assert "REGRESSED" in md
    assert "### Added findings" in md and "k_new" in md
    assert "<summary>Resolved findings (1)</summary>" in md and "k_fixed" in md

    # CLI `--format markdown` and `--markdown FILE`
    md_file = tmp_path / "pr_comment.md"
    rc = cli.main([
        "diff", str(old_p), str(new_p),
        "--format", "markdown",
        "--markdown", str(md_file),
        "--max-baseline-age", "30",
    ])
    assert rc == FINDINGS
    out = capsys.readouterr().out
    assert "<!-- airlean-diff -->" in out
    assert md_file.read_text() == out


def test_report_fp_single_archive_tar_gz_and_zip_with_suppress(tmp_path, monkeypatch, capsys):
    rec = tmp_path / "r.jsonl"
    d = Dispatch(kernel="my_kernel", seq=3, pid=7)
    rec.write_text(d.to_json() + "\n")
    f = Finding("oob-read", DEFINITE, "my_kernel", "m", line=12, witness=(7, 0, 3))
    fp = finding_fingerprint(f)
    monkeypatch.setattr(analyze, "run_pipeline", lambda ds, p, opts: analyze.Analysis(findings=[f]))
    monkeypatch.setattr(export, "export", _fake_export)
    monkeypatch.setattr(doctor, "device", lambda: ("Apple M4 Pro", "Apple9"))
    monkeypatch.setattr(doctor, "toolchain", lambda: doctor.Check(doctor.OK, "Metal toolchain", "Apple metal 1"))

    # 1. Default --archive -> <out>.tar.gz
    dest1 = tmp_path / "fp_tar"
    assert cli.main(["report-fp", str(rec), "--fingerprint", fp[:8], "--out", str(dest1), "--archive"]) == OK
    capsys.readouterr()
    tar_path = tmp_path / "fp_tar.tar.gz"
    assert tar_path.is_file()
    assert (dest1 / "suppress.toml").is_file()
    assert f'fingerprint = "{fp[:8]}"' in (dest1 / "suppress.toml").read_text()
    assert "Temporary suppression snippet" in (dest1 / "ISSUE.md").read_text()
    with tarfile.open(tar_path, "r:gz") as tf:
        names = sorted(tf.getnames())
    assert "fp_tar/ISSUE.md" in names
    assert "fp_tar/environment.txt" in names
    assert "fp_tar/suppress.toml" in names
    assert "fp_tar/bundle/launch.json" in names
    assert "fp_tar/bundle/buffers/b0.bin" in names

    # 2. Explicit --archive PATH.zip -> .zip archive
    dest2 = tmp_path / "fp_zip"
    zip_path = tmp_path / "attach_me.zip"
    assert cli.main([
        "report-fp", str(rec), "--seq", "3", "--out", str(dest2), "--archive", str(zip_path)
    ]) == OK
    assert zip_path.is_file()
    with zipfile.ZipFile(zip_path, "r") as zf:
        znames = sorted(zf.namelist())
    assert "fp_zip/ISSUE.md" in znames
    assert "fp_zip/suppress.toml" in znames
    assert "fp_zip/bundle/launch.json" in znames
