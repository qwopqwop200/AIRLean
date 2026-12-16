"""scripts/*.py must be importable without side effects.

analyze.py runs the interpreter stage in a spawn-context process pool, which re-imports the
__main__ script in every worker; a script that does its work at module level (instead of under
`if __name__ == "__main__":`) would re-run itself in each worker.
"""
from __future__ import annotations

import runpy
import sys
from pathlib import Path

import pytest

SCRIPTS = sorted((Path(__file__).resolve().parents[1] / "scripts").glob("*.py"))


@pytest.mark.parametrize("path", SCRIPTS, ids=[p.name for p in SCRIPTS])
def test_script_import_has_no_side_effects(path, monkeypatch, capsys):
    # an argv that would make any module-level CLI call fail loudly
    monkeypatch.setattr(sys, "argv", [str(path), "--definitely-not-an-option"])
    try:
        runpy.run_path(str(path), run_name="__mp_main__")
    except ModuleNotFoundError as e:   # optional dependency of a developer script (llvmlite, ...)
        if e.name and e.name.split(".")[0] in ("llvmlite", "mlx", "torch"):
            pytest.skip(f"{path.name} needs {e.name}")
        raise
    except SystemExit as e:  # pragma: no cover - this is the failure we test for
        pytest.fail(f"{path.name} ran its CLI at import time (exit {e.code})")
    out = capsys.readouterr()
    assert out.out == "", f"{path.name} printed at import time: {out.out[:200]}"


def test_cli_parser_builds():
    from airlean.cli import build_parser
    p = build_parser()
    for argv in (["clean"], ["suite", "analyze", "x.jsonl"], ["regress", "--lib", "mlx"],
                 ["fuzz", "--lib", "mlx"], ["fuzzsan", "--lib", "torch"], ["setup", "--mlx-air", "head"],
                 ["upstream-check", "s.py"], ["repro", "candidates", "--mlx", "py"]):
        p.parse_args(argv)


def test_sanitize_recorder_shows_why_the_analyzer_failed(tmp_path):
    """`clang --analyze` that cannot run (exit status, no warning) must fail the check with its
    output, not exit silently."""
    import subprocess
    fake = tmp_path / "bin" / "clang"
    fake.parent.mkdir()
    fake.write_text('#!/bin/sh\ncase "$*" in *--analyze*) echo "fatal error: no SDK" >&2; exit 1 ;; esac\n')
    fake.chmod(0o755)
    script = SCRIPTS[0].parent / "sanitize_recorder.sh"
    r = subprocess.run(["/bin/bash", str(script), str(tmp_path / "out.dylib")], capture_output=True, text=True,
                       env={"PATH": f"{fake.parent}:/usr/bin:/bin"}, timeout=60)
    assert r.returncode != 0 and "fatal error: no SDK" in r.stderr


def test_parse_crosscheck_stops_on_a_folder_without_ll_files(tmp_path, monkeypatch):
    pytest.importorskip("llvmlite")
    mod = runpy.run_path(str(SCRIPTS[0].parent / "parse_crosscheck.py"), run_name="__mp_main__")
    monkeypatch.setattr(sys, "argv", ["parse_crosscheck.py", str(tmp_path)])
    with pytest.raises(SystemExit) as e:
        mod["main"]()
    assert "no .ll file" in str(e.value.code)


def test_parse_crosscheck_fails_when_nothing_was_compared(tmp_path, monkeypatch, capsys):
    """Every file skipped (too large) or rejected by llvmlite is not a pass."""
    pytest.importorskip("llvmlite")
    (tmp_path / "k.ll").write_text("define void @k() {\n  ret void\n}\n")
    mod = runpy.run_path(str(SCRIPTS[0].parent / "parse_crosscheck.py"), run_name="__mp_main__")
    monkeypatch.setattr(sys, "argv", ["parse_crosscheck.py", str(tmp_path), "--max-mb", "0"])
    assert mod["main"]() == 1
    assert "no kernel was compared" in capsys.readouterr().out


def test_ledger_throughput_metrics_and_diff():
    mod = runpy.run_path(str(SCRIPTS[0].parent / "ledger.py"), run_name="__mp_main__")
    t = mod["throughput_metrics"](10000, 20, 2.5, 1.0, 2.5, 512.0)
    assert t == {"steps_per_s": 4000.0, "launches_per_s": 8.0, "record_overhead_x": 2.5, "peak_rss_mb": 512.0}
    a = {"r": {"launches": 10, "throughput": t, "counts": {}, "findings": []}}
    b = {"r": {"launches": 10, "throughput": {**t, "steps_per_s": 5000.0}, "counts": {}, "findings": []}}
    assert mod["diff"](a, b) == []


def test_cross_oracle_disagreements():
    import types
    from airlean.analyze import cross_oracle_disagreements
    from airlean.dispatch import CONFIRMED, DEFINITE, Dispatch, Finding

    d1, d2, d3, d4 = (Dispatch(kernel=f"k{i}", seq=i) for i in (1, 2, 3, 4))
    rep = lambda d, fs, exact=True, unsup=None: types.SimpleNamespace(  # noqa: E731
        dispatch=d, findings=fs, inputs_exact=exact, unsupported=unsup, error=None, tgs=(4, 4))
    chk = lambda d, st, fs, exact=True: types.SimpleNamespace(  # noqa: E731
        dispatch=d, status=st, findings=fs, inputs_exact=exact)

    oob_b = Finding("oob-write", DEFINITE, "k1", "m", line=5)
    oob_a = Finding("oob-read", CONFIRMED, "k2", "m")
    both_b = Finding("oob-read", DEFINITE, "k3", "m", line=9)
    both_a = Finding("oob-read", CONFIRMED, "k3", "m")

    gres = {
        d1.key(): chk(d1, "ok", []),
        d2.key(): chk(d2, "validation", [oob_a]),
        d3.key(): chk(d3, "validation", [both_a]),
        d4.key(): chk(d4, "ok", [], exact=False),
    }
    reps = [
        rep(d1, [oob_b]),
        rep(d2, []),
        rep(d3, [both_b]),
        rep(d4, [oob_b], exact=False),
    ]
    got = cross_oracle_disagreements(gres, reps)
    assert [(x["direction"], x["kernel"], x["seq"]) for x in got] == [
        ("stage_b_oob_stage_a_clean", "k1", 1),
        ("stage_a_confirmed_stage_b_clean", "k2", 2),
    ]
