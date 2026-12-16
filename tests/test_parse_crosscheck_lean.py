"""Direct cross-check of `airparse --json` (Lean AIR parser) against llvmlite (D10 / #67)."""
from __future__ import annotations

import importlib.util
import sys
from pathlib import Path

import pytest

from airlean.paths import REPO

_spec = importlib.util.spec_from_file_location("parse_crosscheck", REPO / "scripts" / "parse_crosscheck.py")
PC = importlib.util.module_from_spec(_spec)
sys.modules["parse_crosscheck"] = PC


def _load():
    llvm = pytest.importorskip("llvmlite.binding")
    if not hasattr(PC, "compare_lean_module"):
        _spec.loader.exec_module(PC)
    return llvm, PC


def test_airparse_json_matches_llvmlite_on_fixtures(capsys):
    _, pc = _load()
    rc = pc.main(["--parser", "lean", "--n", "50", str(REPO / "tests" / "data" / "leandiff")])
    out = capsys.readouterr().out
    assert rc == 0, out
    assert "mismatch: 0" in out
    assert "modules checked (lean):" in out


def test_airparse_json_mismatch_fails_with_exit_1(tmp_path: Path, monkeypatch, capsys):
    _, pc = _load()
    ll = tmp_path / "k.ll"
    ll.write_text(
        "define i32 @k(i32 %x) {\n"
        "entry:\n"
        "  %y = add i32 %x, 42\n"
        "  ret i32 %y\n"
        "}\n"
    )
    # Clean parse passes.
    assert pc.main(["--parser", "lean", str(tmp_path)]) == 0
    capsys.readouterr()

    # Corrupt constant value in Lean JSON output -> must fail with exit 1.
    real_parse = pc.parse_with_airparse

    def tampered(files, exe=None):
        res = real_parse(files, exe=exe)
        for doc in res.values():
            doc["functions"][0]["blocks"][0]["instrs"][0]["args"][1]["val"] = "99"
        return res

    monkeypatch.setattr(pc, "parse_with_airparse", tampered)
    rc = pc.main(["--parser", "lean", str(tmp_path)])
    out = capsys.readouterr().out
    assert rc == 1
    assert "MISMATCH" in out


def test_nightly_job_runs_airparse_vs_llvmlite():
    spec = importlib.util.spec_from_file_location("scheduled_d10", REPO / "scripts" / "scheduled.py")
    S = importlib.util.module_from_spec(spec)
    sys.modules["scheduled_d10"] = S
    spec.loader.exec_module(S)
    import datetime
    nightly = next(j for j in S.jobs(4.0, datetime.date(2026, 12, 16), "26B123/x") if j.name == "nightly")
    names = [c.name for c in nightly.chunks]
    assert "airparse vs llvmlite" in names
