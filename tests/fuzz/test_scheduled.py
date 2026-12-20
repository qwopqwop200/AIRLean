"""scripts/scheduled.py: which chunks are due, dry run, a run with fake commands,
self-coverage, the launchd template. GPU-free: nothing here starts a GPU job."""
from __future__ import annotations

import datetime
import importlib.util
import json
import plistlib
import subprocess
import sys
from pathlib import Path

import pytest

from airlean import cli
from airlean.paths import REPO

spec = importlib.util.spec_from_file_location("scheduled", REPO / "scripts" / "scheduled.py")
S = sys.modules["scheduled"] = importlib.util.module_from_spec(spec)      # dataclasses look it up
spec.loader.exec_module(S)

HOSTENV = {"macos_build": "27C5", "metal_compiler": "32023.922", "airlean_commit": "abc"}
PY = sys.executable


@pytest.fixture
def notes(monkeypatch):
    """The notifications a run would show."""
    out = []
    monkeypatch.setattr(S, "notify", out.append)
    return out


@pytest.fixture
def sched(tmp_path, monkeypatch, notes):
    """A private results folder and GPU lock, a fixed host, no notifications."""
    monkeypatch.setattr(S, "home", lambda: tmp_path / "sched")
    monkeypatch.setattr(cli, "host_environment", lambda: HOSTENV)
    from airlean.cli import formatting as cli_fmt
    monkeypatch.setattr(cli_fmt, "host_environment", lambda: HOSTENV)
    monkeypatch.setenv("AIRLEAN_GPU_LOCK", str(tmp_path / "gpu.lock"))
    return tmp_path


def _py(code: str) -> list:
    return [PY, "-c", code]


def test_cycles_and_pending():
    now = datetime.datetime(2026, 12, 31, 2, 0)
    assert S.cycle("toolchain", now, "27C5/x") == "27C5/x"
    assert S.cycle("daily", now, "") == "2026-12-31"
    assert S.cycle("weekly", now, "") == "2026-W53"
    assert S.cycle("weekly", datetime.datetime(2027, 1, 3), "") == "2026-W53"     # same ISO week
    job = S.Job("j", "daily", "", [S.Chunk("a", []), S.Chunk("b", [])])
    assert [c.name for c in S.pending(job, {}, "d1")] == ["a", "b"]
    state = {"j": {"cycle": "d1", "ran": ["a"]}}
    assert [c.name for c in S.pending(job, state, "d1")] == ["b"]                  # resumed
    assert [c.name for c in S.pending(job, state, "d2")] == ["a", "b"]             # a new cycle
    assert S.pending(job, {"j": {"cycle": "d1", "ran": ["a", "b"]}}, "d1") == []


def test_dry_run_of_the_real_jobs_writes_nothing(sched, monkeypatch, capsys):
    assert S.main(["--dry-run", "--max-load", "9"]) == 0
    out = capsys.readouterr().out
    assert not (sched / "sched").exists()
    for job in ("apple", "nightly", "gpu-suite", "canary"):
        assert f"\n{job} (" in out
    assert "gpu doctor --probes: " in out
    assert "gpu hardware facts drift: " in out and "--compare --fast" in out
    assert "gpu gate C-" in out and "--max-load 9" in out
    assert "cpu suite without GPU tests: " in out and "cpu self-coverage: " in out
    assert "cpu leandiff collect + compare: " in out
    jobs = S.jobs(9.0, datetime.date(2026, 12, 13), "27C5/x")
    for j in jobs:
        assert len({c.name for c in j.chunks}) == len(j.chunks), j.name           # the state keys on names
    canary = {c.name: c for c in jobs[-1].chunks}
    assert canary["check mlx_oob"].ok == (1,) and canary["check mlx_oob_fixed"].ok == (0,)
    boundary = next(c for c in jobs[0].chunks if c.name == "boundary torch")
    argv = S.resolve(boundary)                       # a str when no PyTorch build is fetched
    assert boundary.gpu and isinstance(argv, (str, list))


def test_run_resumes_reports_and_cleans_up(sched, notes, monkeypatch, capsys):
    seen = sched / "seen"
    jobs = [S.Job("nightly", "daily", "test", [
        S.Chunk("ok", _py(f"import os; open({str(seen)!r}, 'w').write(os.environ['TMPDIR']); print('fine')"),
                show=1),
        S.Chunk("gpu", _py("import os; from airlean.hunt import gpu_lock\n"
                           "with gpu_lock(): print('held', os.environ.get('AIRLEAN_GPU_LOCK_HELD'))"),
                gpu=True, timeout=60, show=1),
        S.Chunk("fails", _py("print('boom'); raise SystemExit(3)")),
        S.Chunk("hangs", _py("import time; time.sleep(30)"), timeout=1),
        S.Chunk("cannot", lambda: "no build fetched"),
        S.Chunk("missing", ["/nonexistent/airlean"]),
    ])]
    monkeypatch.setattr(S, "jobs", lambda *a: jobs)
    assert S.main(["--max-load", "1000", "--min-free-gb", "0"]) == 1
    (report,) = (sched / "sched" / "reports").glob("*.md")
    text = report.read_text()
    assert "| ok | ok |" in text and "fine" in text
    assert "held 1" in text                  # the chunk's own `airlean hunt` lock does not wait for ours
    assert "| fails | failed (exit 3) |" in text and "boom" in text
    assert "| hangs | timed out |" in text and "| cannot | not run |" in text
    assert "| missing | not run |" in text
    assert "Failed: nightly: fails, nightly: hangs, nightly: cannot, nightly: missing." in text
    assert not Path(seen.read_text()).exists()                                # its TMPDIR is gone
    assert len(notes) == 1 and "4 chunk(s) failed" in notes[0]
    state = json.loads((sched / "sched" / "state.json").read_text())
    assert state["nightly"]["ran"] == ["cannot", "fails", "gpu", "hangs", "missing", "ok"]
    capsys.readouterr()
    assert S.main(["--dry-run"]) == 0                                          # ran in this cycle
    assert capsys.readouterr().out.splitlines()[-1].endswith("): done")



def test_report_survives_a_recording_deleted_during_the_disk_count(sched, monkeypatch, capsys):
    """Other processes delete recordings while the run counts out/recordings: a file that is
    gone by the time it is measured must not lose the report."""
    import os

    from airlean import paths
    rec = sched / "recordings"
    rec.mkdir()
    (rec / "a.jsonl").write_bytes(b"x" * 100)
    monkeypatch.setattr(paths, "RECORDINGS", rec)
    walk = os.walk
    monkeypatch.setattr(os, "walk", lambda p, *a, **k: [(d, ds, [*fs, "gone.jsonl"]) for d, ds, fs in walk(p, *a, **k)])
    monkeypatch.setattr(S, "jobs", lambda *a: [S.Job("canary", "weekly", "test", [S.Chunk("a", _py("pass"))])])
    assert S.main(["--max-load", "1000", "--min-free-gb", "0"]) == 0
    assert len(list((sched / "sched" / "reports").glob("*.md"))) == 1
    capsys.readouterr()

def test_chunks_outside_the_window_stay_due(sched, monkeypatch, capsys):
    jobs = [S.Job("canary", "weekly", "test", [S.Chunk("a", _py("pass")), S.Chunk("b", _py("pass"))])]
    monkeypatch.setattr(S, "jobs", lambda *a: jobs)
    assert S.main(["--hours", "0", "--max-load", "1000"]) == 0
    (report,) = (sched / "sched" / "reports").glob("*.md")
    assert "| a | skipped: past the time window |" in report.read_text()
    capsys.readouterr()
    S.main(["--dry-run"])
    assert "2 of 2 chunks to run" in capsys.readouterr().out
    assert S.blocked(1000, 1e9, deadline=float("inf")).startswith("less than")   # disk floor


@pytest.mark.skipif(sys.version_info < (3, 12), reason="self-coverage uses sys.monitoring (Python 3.12)")
def test_selfcov_counts_lines_run_in_the_pytest_process(tmp_path):
    t = tmp_path / "test_x.py"
    t.write_text("def test_x():\n    from airlean.hunt.builds import version_key\n"
                 "    assert version_key('1.2') < version_key('1.10')\n")
    out = tmp_path / "cov" / "x.json"
    r = subprocess.run([PY, str(REPO / "scripts" / "scheduled.py"), "selfcov", str(out), "--", "-q",
                        "-p", "no:cacheprovider", str(t)], cwd=tmp_path, capture_output=True, text=True,
                       env={"PYTHONPATH": str(REPO), "PATH": "/usr/bin:/bin"}, timeout=120)
    assert r.returncode == 0, r.stdout + r.stderr
    hits = json.loads(out.read_text())
    src = (REPO / "airlean" / "hunt" / "builds.py").read_text().splitlines()
    body = next(i for i, x in enumerate(src, 1) if x.startswith("def version_key")) + 1
    assert body in hits["airlean/hunt/builds.py"]
    lines = S.selfcov_report(out.parent, worst=3)
    assert lines[0].startswith("self-coverage of airlean/") and len(lines) == 5
    assert body in S.executable_lines(REPO / "airlean" / "hunt" / "builds.py")


def test_launchd_template_is_a_plist_that_runs_the_script():
    raw = (REPO / "scripts" / "launchd" / "airlean.scheduled.plist").read_text()
    p = plistlib.loads(raw.replace("@REPO@", "/r").replace("@HOME@", "/h").encode())
    assert p["ProgramArguments"] == [
        "/usr/bin/caffeinate", "-i", "/r/.venv/bin/python", "/r/scripts/scheduled.py", "--require-ac",
    ]
    assert p["WorkingDirectory"] == "/r" and set(p["StartCalendarInterval"]) == {"Hour", "Minute"}
    assert p["StandardOutPath"] == "/r/out/results/scheduled/launchd.log"
    assert "/h/.elan/bin" in p["EnvironmentVariables"]["PATH"]
    assert "/h/.local/bin" in p["EnvironmentVariables"]["PATH"]


def test_check_skips_fails_on_single_unexpected_skip(tmp_path, capsys):
    if str(REPO / "scripts") not in sys.path:
        sys.path.insert(0, str(REPO / "scripts"))
    import check_skips
    base = tmp_path / "base.json"
    base.write_text(json.dumps({"3.11": ["tests/test_a.py::test_ok", "tests/test_b.py::test_p[*]"]}))
    log = tmp_path / "skips.json"
    log.write_text(json.dumps({"tests/test_a.py::test_ok": "no torch", "tests/test_b.py::test_p[1]": "no llvm"}))
    assert check_skips.main([str(base), "3.11", str(log)]) == 0
    log.write_text(json.dumps({"tests/test_a.py::test_ok": "no torch", "tests/test_c.py::test_surprise": "oops"}))
    assert check_skips.main([str(base), "3.11", str(log)]) == 1
    assert "tests/test_c.py::test_surprise" in capsys.readouterr().err
    assert check_skips.main([str(base), "3.11", str(tmp_path / "missing.json")]) == 1
    assert "missing skip log" in capsys.readouterr().err


@pytest.mark.skipif(sys.version_info < (3, 12), reason="self-coverage uses sys.monitoring (Python 3.12)")
def test_selfcov_fails_on_unexpected_skip(tmp_path):
    t = tmp_path / "test_skip.py"
    t.write_text("import pytest\ndef test_unexpected():\n    pytest.skip('surprise')\n")
    out = tmp_path / "cov" / "s.json"
    r = subprocess.run([PY, str(REPO / "scripts" / "scheduled.py"), "selfcov", str(out), "--", "-q",
                        "-p", "no:cacheprovider", str(t)], cwd=tmp_path, capture_output=True, text=True,
                       env={"PYTHONPATH": str(REPO), "PATH": "/usr/bin:/bin"}, timeout=120)
    assert r.returncode == 1
    assert "unexpected skipped test" in r.stderr and "test_unexpected" in r.stderr


def test_gpu_gate_flip_rate_report(tmp_path, monkeypatch, capsys):
    if str(REPO / "scripts") not in sys.path:
        sys.path.insert(0, str(REPO / "scripts"))
    import gpu_gate

    from airlean.dev import bench
    from airlean.lean import exe as leanexe

    snap_a = {"case": "C-a", "launches": [{"launch": "case", "status": "ok", "time_limited": False, "findings": []}]}
    snap_b = {"case": "C-a", "launches": [{"launch": "case", "status": "ok", "time_limited": False,
                                           "findings": [{"kind": "race", "tier": "definite", "kernel": "k", "line": 1}]}]}
    seq = iter([snap_a, snap_b, snap_a])
    import types
    fake_case = types.SimpleNamespace(id="C-a", path="san", venv="mlx", control=True)
    monkeypatch.setattr(gpu_gate, "gate_cases", lambda **_kw: [fake_case])
    monkeypatch.setattr(gpu_gate, "snapshot_dir", lambda name: tmp_path)
    (tmp_path / "C-a.json").write_text(json.dumps(snap_a))
    monkeypatch.setattr(bench, "precheck", lambda *a, **kw: None)
    monkeypatch.setattr(bench, "manifest", lambda: {})
    monkeypatch.setattr(leanexe, "lake", lambda: None)
    monkeypatch.setattr(gpu_gate, "run_child", lambda cid, t: next(seq))
    rep = tmp_path / "flips.json"
    rc = gpu_gate.main(["C-a", "--repeats", "3", "--flip-report", str(rep)])
    out = capsys.readouterr().out
    assert rc == 1
    assert "| C-a | 3 | 2 | 1 | 0 | 2 | 100.0% |" in out
    data = json.loads(rep.read_text())
    assert data["repeats"] == 3 and data["cases"][0]["flips"] == 2 and data["cases"][0]["flip_rate"] == 1.0
