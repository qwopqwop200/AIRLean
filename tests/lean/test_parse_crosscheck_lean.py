"""Direct cross-check of `airparse --json` (Lean AIR parser) against LLVM 14 (D10 / #67, E10 / #80)."""
from __future__ import annotations

import importlib.util
import json
import sys
from pathlib import Path

from airlean.paths import REPO

FROZEN_LLVM14 = REPO / "tests" / "fixtures" / "llvm14_answers.json.gz"

_spec = importlib.util.spec_from_file_location("parse_crosscheck", REPO / "scripts" / "parse_crosscheck.py")
PC = importlib.util.module_from_spec(_spec)
sys.modules["parse_crosscheck"] = PC


def _load():
    if not hasattr(PC, "compare_lean_module"):
        _spec.loader.exec_module(PC)
    try:
        import llvmlite.binding as llvm
        has_llvm14 = llvm.llvm_version_info[0] == 14
    except ImportError:
        has_llvm14 = False
    return has_llvm14, PC


def test_airparse_json_matches_llvmlite_on_fixtures(capsys):
    has_llvm14, pc = _load()
    # Always verify against frozen LLVM 14 reference answers (runs on Python 3.13 without llvmlite).
    rc = pc.main(["--parser", "lean", "--frozen", str(FROZEN_LLVM14),
                  "--n", "50", str(REPO / "tests" / "data" / "leandiff")])
    out = capsys.readouterr().out
    assert rc == 0, out
    assert "mismatch: 0" in out
    assert "modules checked (lean):" in out
    if has_llvm14:
        rc_live = pc.main(["--parser", "lean", "--n", "50", str(REPO / "tests" / "data" / "leandiff")])
        out_live = capsys.readouterr().out
        assert rc_live == 0, out_live
        assert "mismatch: 0" in out_live


def test_airparse_json_mismatch_fails_with_exit_1(tmp_path: Path, monkeypatch, capsys):
    has_llvm14, pc = _load()
    ll = tmp_path / "k.ll"
    ll.write_text(
        "define i32 @k(i32 %x) {\n"
        "entry:\n"
        "  %y = add i32 %x, 42\n"
        "  ret i32 %y\n"
        "}\n"
    )
    frozen_file = tmp_path / "frozen.json"
    frozen_file.write_text(json.dumps({
        "k.ll": {"k": {"n_blocks": 1, "ops": ["add", "ret"], "same_ops": [[None, ["i", 42]]]}},
    }))
    extra = [] if has_llvm14 else ["--frozen", str(frozen_file)]

    # Clean parse passes.
    assert pc.main(["--parser", "lean", *extra, str(tmp_path)]) == 0
    capsys.readouterr()

    # Corrupt constant value in Lean JSON output -> must fail with exit 1.
    real_parse = pc.parse_with_airparse

    def tampered(files, exe=None):
        res = real_parse(files, exe=exe)
        for doc in res.values():
            doc["functions"][0]["blocks"][0]["instrs"][0]["args"][1]["val"] = "99"
        return res

    monkeypatch.setattr(pc, "parse_with_airparse", tampered)
    rc = pc.main(["--parser", "lean", *extra, str(tmp_path)])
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


def test_skip_baseline_311_and_313_are_identical():
    """Python 3.11 and 3.13 share one default skip baseline once LLVM 14 reference answers are frozen."""
    import importlib.util
    spec = importlib.util.spec_from_file_location("check_skips", REPO / "scripts" / "check_skips.py")
    cs = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(cs)
    base = REPO / "tests" / "skip_baseline.json"
    assert set(cs.load_allowed(base, "3.11")) == set(cs.load_allowed(base, "3.13"))
