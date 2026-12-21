"""Regression tests for MTLREC_DEDUPE_N handling in `cmd_check` and refined CLI/report prose."""
from __future__ import annotations

from pathlib import Path

import pytest

from airlean import cli
from airlean.analyze import Analysis, Coverage
from airlean.cli.formatting import coverage_lines
from airlean.cli.parser import build_parser
from airlean.record.recorder import ProgramStatus, recorder_env
from airlean.report.html import html_report, markdown_report


def _run_cmd_check_capture_dedupe(monkeypatch: pytest.MonkeyPatch, tmp_path: Path, env_val: str | None):
    """Run `cli.cmd_check` with `_record` and `_analyze_and_print` stubbed, returning (dedupe_n, keep_kernels, env)."""
    if env_val is None:
        monkeypatch.delenv("MTLREC_DEDUPE_N", raising=False)
    else:
        monkeypatch.setenv("MTLREC_DEDUPE_N", env_val)
    monkeypatch.delenv("MTLREC_KEEP_KERNELS", raising=False)

    captured: dict = {}

    def fake_record(_cmd, out, a, snapshot=True):
        captured["dedupe_n"] = getattr(a, "dedupe_n", "MISSING")
        captured["keep_kernels"] = getattr(a, "keep_kernels", None)
        base = {"MTLREC_DEDUPE_N": env_val} if env_val is not None else {}
        captured["child_env"] = recorder_env(
            out,
            base,
            dylib=tmp_path / "fake.dylib",
            dedupe_n=getattr(a, "dedupe_n", None),
        )
        return [], ProgramStatus(returncode=0)

    monkeypatch.setattr(cli, "_record", fake_record)
    monkeypatch.setattr(cli, "_analyze_and_print", lambda *args, **kwargs: Analysis())
    monkeypatch.setattr(cli, "ran_in", lambda _out: [])
    monkeypatch.setattr(cli, "coverage_warning", lambda _out, _n: None)
    monkeypatch.setattr(cli.doctor, "untested_warning", lambda: None)

    args = build_parser().parse_args(["check", "--out", str(tmp_path / "rec.jsonl"), "-c", "pass"])
    cli.cmd_check(args)
    return captured


@pytest.mark.parametrize(
    ("env_val", "expected_dedupe", "expected_child_env", "expect_keep_kernels"),
    [
        (None, cli.DEDUPE_N, str(cli.DEDUPE_N), True),
        ("", cli.DEDUPE_N, str(cli.DEDUPE_N), True),
        ("   ", cli.DEDUPE_N, str(cli.DEDUPE_N), True),
        ("0", None, "0", False),
        ("-1", None, "-1", False),
        ("5", 5, "5", True),
    ],
)
def test_cmd_check_mtlrec_dedupe_n_env(
    monkeypatch: pytest.MonkeyPatch,
    tmp_path: Path,
    env_val: str | None,
    expected_dedupe: int | None,
    expected_child_env: str,
    expect_keep_kernels: bool,
):
    got = _run_cmd_check_capture_dedupe(monkeypatch, tmp_path, env_val)
    assert got["dedupe_n"] == expected_dedupe
    assert got["child_env"].get("MTLREC_DEDUPE_N") == expected_child_env
    assert bool(got["keep_kernels"]) is expect_keep_kernels


def test_cli_help_and_report_prose_accuracy():
    parser = build_parser()
    sub = next(a for a in parser._actions if isinstance(a, cli.argparse._SubParsersAction)).choices

    prove_desc = sub["prove"].description or ""
    assert "within its model bounds" in prove_desc
    assert "for all inputs and schedules" not in prove_desc

    doctor_desc = sub["doctor"].description or ""
    assert "Lean executables" in doctor_desc

    rec_desc = sub["rec"].description or ""
    assert "pack, or unpack" in rec_desc

    check_help = " ".join(sub["check"].format_help().split())
    assert "disables the default stage D sample" in check_help
    assert "never applies to SIP system binaries" in check_help
    assert "CONFIRMED" in check_help and "promoted from DEFINITE" in check_help
    assert "AIRLEAN_CADICAL" in check_help

    verify_help = " ".join(sub["verify"].format_help().split())
    assert "default 2^28" in verify_help
    assert "default 2^20" in verify_help
    assert "default 1024" in verify_help

    cov = Coverage(launches=2, full=1, sampled=[("k", 1, 0, 1, 8)], time_limited=[("k2", 1, 1, 1, 8)])
    cov_text = "\n".join(coverage_lines(cov))
    assert "--symbolic attempts all-threads checking" in cov_text
    assert "--symbolic checks all threads" not in cov_text

    doc = {
        "schema": "airlean-findings",
        "schema_version": 1,
        "airlean_version": "0.1.0",
        "environment": {},
        "cwd": ".",
        "exit_code": 0,
        "notes": [],
        "stats": {},
        "coverage": {"launches": 4, "full": 2, "sampled": [["k", 1, 0, 1, 8]]},
        "findings": [],
        "not_analysed": [],
    }
    md = markdown_report(doc)
    assert "every threadgroup analysed with exact inputs in 2 of 4 launches" in md
    assert "--symbolic attempts all-threads checking" in md

    html = html_report(doc)
    assert "Full Coverage" in html
    assert "Exact Coverage" not in html
    assert "every threadgroup was analysed with exact inputs" in html
