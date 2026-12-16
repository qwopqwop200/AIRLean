"""How the recorded program ended, and what the exit status makes of it:
the program's output is streamed, a crash, a signal, a nonzero exit, the time limit, nothing
recorded and nothing analysed each make the run untrustworthy (exit 3) unless findings win.
GPU-free: plain Python children without the recorder, and the CLI with recording and analysis
stubbed; tests/test_record.py runs the real recorder."""
import io
import json
import os
import subprocess
import sys
import time
from collections import Counter

import pytest

from airlean import analyze, cli
from airlean.dispatch import DEFINITE, Dispatch
from airlean.errors import FINDINGS, OK, UNTRUSTED, USAGE
from airlean.record import recorder
from airlean.record.recorder import TAIL_BYTES, ProgramStatus, run_program
from forged import allow_forged, fault


def _py(code, **kw):
    return run_program([sys.executable, "-c", code], **kw)


# ---------------------------------------------------------------- run_program

def test_output_is_streamed_and_a_crash_is_reported(capfd):
    st = _py("print('to stdout'); raise ValueError('boom')")
    assert (st.returncode, st.timed_out, st.ok()) == (1, False, False)
    assert st.describe() == "exited with status 1"
    assert "ValueError: boom" in st.stderr_tail
    out, err = capfd.readouterr()
    assert "to stdout" in out and "ValueError: boom" in err


def test_nonzero_exit():
    st = _py("import sys; sys.exit(3)")
    assert st.describe() == "exited with status 3" and not st.ok()


def test_signal():
    st = _py("import os, signal; os.kill(os.getpid(), signal.SIGKILL)")
    assert st.returncode == -9 and st.describe() == "was killed by signal 9 (SIGKILL)"


def test_stderr_tail_is_bounded():
    err = io.BytesIO()
    st = _py("import sys; sys.stderr.write('x' * 200000 + 'END')", err=err)
    assert st.ok()
    assert len(err.getvalue()) == 200003          # the sink gets everything
    assert len(st.stderr_tail) == TAIL_BYTES and st.stderr_tail.endswith("xEND")


def test_a_failing_sink_does_not_block_the_program():
    class Closed:
        def write(self, b):
            raise OSError("closed")
    st = _py("import sys; sys.stderr.write('y' * 1000000 + 'END')", err=Closed(), timeout=60)
    assert st.ok() and st.stderr_tail.endswith("yEND")


def test_timeout_stops_the_process_group(monkeypatch, tmp_path):
    # the program and its child ignore SIGTERM (inherited across exec): SIGKILL ends both
    monkeypatch.setattr(recorder, "GRACE_SECONDS", 0.5)
    pid = tmp_path / "pid"
    code = ("import signal, subprocess, time; signal.signal(signal.SIGTERM, signal.SIG_IGN); "
            f"c = subprocess.Popen(['sleep', '60']); open({str(pid)!r}, 'w').write(str(c.pid)); "
            "print('started', flush=True); time.sleep(60)")
    t0 = time.monotonic()
    st = _py(code, timeout=2, out=io.BytesIO())
    assert time.monotonic() - t0 < 30                 # not the program's 60 s
    assert st.timed_out and st.returncode == -9 and not st.ok()
    assert st.describe() == "was stopped at the time limit"
    child = int(pid.read_text())
    end = time.monotonic() + 30
    while _alive(child) and time.monotonic() < end:     # reaped by launchd once killed
        time.sleep(0.05)
    assert not _alive(child), "the program's child survived the time limit"


def test_output_is_not_held_back_to_the_end(tmp_path):
    """The program waits until its first line has reached the sink: output held back until the
    program ends would stop it at the time limit."""
    seen = tmp_path / "seen"

    class Sink:
        def write(self, b):
            seen.touch()

        def flush(self):
            pass
    code = (f"import os, sys, time; sys.stderr.write('first\\n'); sys.stderr.flush()\n"
            f"while not os.path.exists({str(seen)!r}): time.sleep(0.01)")
    st = _py(code, err=Sink(), timeout=30)
    assert st.ok() and st.stderr_tail == "first\n"


def test_devnull_hides_the_output_and_keeps_the_stderr_tail(capfd):
    st = _py("import sys; print('out'); sys.stderr.write('err')", out=subprocess.DEVNULL,
             err=subprocess.DEVNULL)
    assert st.ok() and st.stderr_tail == "err"
    assert capfd.readouterr() == ("", "")


# ---------------------------------------------------------------- cli

@pytest.mark.parametrize("argv,tee", [
    (["record", "OUT", "-c", "pass"], True),
    (["record", "-q", "OUT", "-c", "pass"], (subprocess.DEVNULL,) * 2),
    (["record", "OUT", "-q", "-c", "pass"], (subprocess.DEVNULL,) * 2),
    (["check", "--out", "OUT", "--no-hazard", "--quiet", "-c", "pass"], (subprocess.DEVNULL,) * 2),
    (["check", "--out", "OUT", "--no-hazard", "--json", "-", "-c", "pass"], (2, None)),  # stdout to stderr
])
def test_quiet_hides_the_program_output(monkeypatch, tmp_path, argv, tee):
    seen = {}

    def record(cmd, out, **kw):
        seen.update(kw)
        return [Dispatch(kernel="k")]
    record.last_status = ProgramStatus(0)
    monkeypatch.setattr(recorder, "record", record)
    monkeypatch.setattr(analyze, "analyze_dispatches", lambda ds, **kw: analyze.Analysis(coverage=_cov(1, 1)))
    assert cli.main([str(tmp_path / "r.jsonl") if x == "OUT" else x for x in argv]) == OK
    assert seen["tee"] == tee


def test_progress_is_shown_during_the_analysis(monkeypatch, tmp_path, capsys):
    during = []

    def analyse(ds, progress, **kw):
        for i in range(3):
            progress(i, 3)
            during.append(capsys.readouterr().err)
        return analyze.Analysis(coverage=_cov())
    monkeypatch.setattr(cli, "_record", lambda c, out, a, snapshot=True: ([Dispatch(kernel="k")] * 3,
                                                                         ProgramStatus(0)))
    monkeypatch.setattr(analyze, "analyze_dispatches", analyse)
    monkeypatch.setattr(cli, "PROGRESS_EVERY", 0)
    assert cli.main(["check", "--out", str(tmp_path / "r.jsonl"), "--no-hazard", "-c", "pass"]) == OK
    assert "interpreter: 1 of 3 distinct launches, 0 s so far" in during[0]     # no ETA: it was 10x off
    assert "interpreter: 2 of 3 distinct launches" in during[1]
    assert "interpreter: 3 distinct launches in" in during[2]


def _cov(launches=3, full=3, **na):
    return analyze.Coverage(launches=launches, full=full, not_analysed=Counter(na))


def _check(monkeypatch, tmp_path, st, *args, cov=None, findings=(), n=3, cmd="check", stats=()):
    ds = [Dispatch(kernel="k", seq=i) for i in range(n)]
    monkeypatch.setattr(cli, "_record", lambda c, out, a, snapshot=True: (ds, st))
    res = analyze.Analysis(findings=list(findings), coverage=cov or _cov(), stats=Counter(dict(stats)))
    monkeypatch.setattr(analyze, "analyze_dispatches", lambda ds, **kw: res)
    allow_forged(monkeypatch)
    if cmd == "check":
        return cli.main(["check", "--out", str(tmp_path / "r.jsonl"), "--no-hazard", *args,
                         "-c", "pass"])
    return cli.main(["record", *args, "-c", "pass", str(tmp_path / "r.jsonl")])


def test_check_of_a_clean_exit(monkeypatch, tmp_path, capsys):
    assert _check(monkeypatch, tmp_path, ProgramStatus(0)) == OK
    out = capsys.readouterr().out
    assert "program exited with status 0" in out and "end of its stderr" not in out


@pytest.mark.parametrize("st,why", [
    (ProgramStatus(1, stderr_tail="a\nValueError: boom\n"), "the program exited with status 1"),
    (ProgramStatus(-11, stderr_tail="a\n"), "the program was killed by signal 11 (SIGSEGV)"),
])
def test_check_of_a_failed_program(monkeypatch, tmp_path, capsys, st, why):
    assert _check(monkeypatch, tmp_path, st) == UNTRUSTED
    out, err = capsys.readouterr()
    assert "end of its stderr:\n  a\n" in out
    assert f"airlean: run not trustworthy: {why}" in err


def test_findings_win_over_a_crash(monkeypatch, tmp_path, capsys):
    f = fault("oob-write", DEFINITE, "k", "m")
    assert _check(monkeypatch, tmp_path, ProgramStatus(-11), findings=[f]) == FINDINGS
    assert "run not trustworthy: the program was killed by signal 11" in capsys.readouterr().err


def test_check_past_the_timeout_analyses_what_was_recorded(monkeypatch, tmp_path, capsys):
    st = ProgramStatus(-15, timed_out=True)
    assert _check(monkeypatch, tmp_path, st, "--timeout", "2.5") == UNTRUSTED
    out, err = capsys.readouterr()
    assert "program was stopped at the time limit (--timeout 2.5 s)" in out
    assert "analysing the 3 dispatches recorded before the time limit" in out
    assert "no findings in 3 of 3 launches" in out
    assert "run not trustworthy: the program was stopped at the time limit (--timeout 2.5 s)" in err


def test_timeout_must_be_positive():
    with pytest.raises(SystemExit) as e:
        cli.main(["check", "--timeout", "0", "-c", "pass"])
    assert e.value.code == USAGE


def test_nothing_recorded(monkeypatch, tmp_path, capsys):
    empty = _cov(launches=0, full=0)
    assert _check(monkeypatch, tmp_path, ProgramStatus(0), cov=empty, n=0) == UNTRUSTED
    assert "run not trustworthy: nothing was recorded" in capsys.readouterr().err
    assert _check(monkeypatch, tmp_path, ProgramStatus(0), "--allow-empty", cov=empty, n=0) == OK


def test_nothing_analysed(monkeypatch, tmp_path, capsys):
    monkeypatch.delenv("AIRLEAN_NO_GPU", raising=False)
    cov = _cov(full=0, **{"no AIR": 2, "Apple code": 1})
    assert _check(monkeypatch, tmp_path, ProgramStatus(0), cov=cov) == UNTRUSTED
    assert "none of the 3 recorded launches was analysed" in capsys.readouterr().err
    # Apple code that only stage A replayed is not analysed either
    cov = _cov(full=0, **{"Apple code": 1})
    cov.apple_replayed = 2
    assert _check(monkeypatch, tmp_path, ProgramStatus(0), cov=cov) == UNTRUSTED
    assert "most are Apple code, analysed only with --apple-air (the GPU replay checked 2)" \
        in capsys.readouterr().err
    # one launch analysed on a sample of its threadgroups is not "nothing analysed"
    cov = _cov(full=0, **{"no AIR": 2})
    cov.sampled = [("k", 0, 0, 1, 8)]
    assert _check(monkeypatch, tmp_path, ProgramStatus(0), cov=cov) == OK
    # --no-sem: every launch is "interpreter off" on purpose; stage A is the analysis, so a run
    # where no GPU replay completed is untrustworthy
    cov = _cov(full=0, **{"interpreter off (--no-sem)": 3})
    ok = {"gpu:ok": 1, "gpu:error": 2}
    assert _check(monkeypatch, tmp_path, ProgramStatus(0), "--no-sem", cov=cov, stats=ok) == OK
    capsys.readouterr()
    failed = {"gpu:error": 2, "gpu:timeout": 1}
    assert _check(monkeypatch, tmp_path, ProgramStatus(0), "--no-sem", cov=cov, stats=failed) == UNTRUSTED
    assert ("none of the 3 recorded launches was analysed; the interpreter is off (--no-sem) and "
            "no GPU replay completed") in capsys.readouterr().err
    assert _check(monkeypatch, tmp_path, ProgramStatus(0), "--no-sem", "--no-gpu", cov=cov) == OK


@pytest.mark.parametrize("st,n,args,code", [
    (ProgramStatus(0), 2, (), OK),
    (ProgramStatus(-9), 2, (), UNTRUSTED),
    (ProgramStatus(-15, timed_out=True), 2, ("--timeout", "1"), UNTRUSTED),
    (ProgramStatus(0), 0, (), UNTRUSTED),
    (ProgramStatus(0), 0, ("--allow-empty",), OK),
])
def test_record_exit_status(monkeypatch, tmp_path, st, n, args, code):
    assert _check(monkeypatch, tmp_path, st, *args, n=n, cmd="record") == code


@pytest.mark.parametrize("args,cmd,timeout", [
    (["-c", "pass", "OUT"], "pass", None),
    (["OUT", "-c", "pass"], "pass", None),                 # -c after OUT
    (["OUT", "--timeout", "5", "--code=pass"], "pass", 5.0),
    (["--timeout", "5", "OUT", "--", "python", "-c", "x"], ["python", "-c", "x"], 5.0),
    (["OUT", "--timeout", "5", "--", "python", "-c", "x"], ["python", "-c", "x"], 5.0),
    (["OUT", "python", "-c", "x"], ["python", "-c", "x"], None),   # the program's -c stays its own
])
def test_record_options_before_or_after_out(monkeypatch, tmp_path, args, cmd, timeout):
    seen = []
    monkeypatch.setattr(cli, "_record", lambda c, out, a, snapshot=True: seen.append((c, out, a.timeout))
                        or ([Dispatch(kernel="k")], ProgramStatus(0)))
    out = str(tmp_path / "r.jsonl")
    assert cli.main(["record", *[out if x == "OUT" else x for x in args]]) == OK
    assert seen == [(cmd, out, timeout)]


# ---------------------------------------------------------------- interrupts

INTERRUPTED = '''
import multiprocessing as mp, subprocess, sys, time
from airlean import analyze, cli
from airlean.dispatch import Dispatch
from airlean.record import recorder
from airlean.record.recorder import ProgramStatus, run_program
PIDS, PHASE, OUT = sys.argv[1:4]
recorder.GRACE_SECONDS = 60     # a wasted grace period stands out from a slow, loaded machine
SLEEP = [sys.executable, "-c", "import time; time.sleep(60)"]
PROG = (f"import os, subprocess, time; c = subprocess.Popen({SLEEP!r}); "
        f"open({PIDS!r}, 'w').write(f'{{os.getpid()}} {{c.pid}}'); time.sleep(60)")


def record(cmd, out, a, snapshot=True):     # the program, with a child of its own
    return [Dispatch(kernel="k")], run_program([sys.executable, "-c", PROG])


def analyse(ds, **kw):                     # an interpreter worker and a GPU runner
    w = mp.get_context("spawn").Process(target=time.sleep, args=(60,))
    w.start()
    g = subprocess.Popen(SLEEP)
    open(PIDS, "w").write(f"{w.pid} {g.pid}")
    time.sleep(60)


if __name__ == "__main__":
    cli._record = record if PHASE == "record" else lambda *a, **k: ([Dispatch(kernel="k")], ProgramStatus(0))
    analyze.analyze_dispatches = analyse
    sys.exit(cli.main(["check", "--no-gpu", "--out", OUT, "-c", "pass"]))
'''


def _alive(pid: int) -> bool:
    try:
        os.kill(pid, 0)
    except ProcessLookupError:
        return False
    return True


@pytest.mark.parametrize("phase", ["record", "analyse"])
@pytest.mark.parametrize("sig", ["SIGINT", "SIGTERM"])
def test_an_interrupt_stops_everything_and_keeps_the_recording(tmp_path, phase, sig):
    """Ctrl-C or SIGTERM to `check` while the program runs or while it is analysed: the
    program, its child, the interpreter worker and the GPU runner all end, the run exits 3 at
    once with a note that keeps the recording."""
    import signal
    from airlean.paths import REPO
    (tmp_path / "s.py").write_text(INTERRUPTED)
    pids, rec = tmp_path / "pids", tmp_path / "r.jsonl"
    p = subprocess.Popen([sys.executable, str(tmp_path / "s.py"), str(pids), phase, str(rec)],
                         env={**os.environ, "PYTHONPATH": str(REPO)}, stderr=subprocess.PIPE, text=True)
    end = time.monotonic() + 60
    while len(pids.read_text().split() if pids.exists() else ()) < 2:
        assert time.monotonic() < end and p.poll() is None
        time.sleep(0.05)
    victims = [int(x) for x in pids.read_text().split()]
    t0 = time.monotonic()
    os.kill(p.pid, getattr(signal, sig))
    err = p.communicate(timeout=120)[1]
    took = time.monotonic() - t0
    assert p.returncode == UNTRUSTED, err
    # at once: no grace period (60 s here) spent on multiprocessing's resource tracker, which
    # ignores SIGTERM and ends by itself
    assert took < 30
    assert f"airlean: {sig}: stopping" in err
    assert f"interrupted; nothing was analysed; the recording is kept: {rec}" in err
    while any(map(_alive, victims)) and time.monotonic() < t0 + 30:   # reaped by launchd
        time.sleep(0.05)
    assert not any(map(_alive, victims))


STUB_SEM = """
import time
from airlean.dispatch import DEFINITE, Finding
from airlean.pipeline import DispatchReport


def sem_one(args):      # analysis._sem_one: 'fast' finds a bug at once, 'slow' takes a minute
    d = args[0]
    if d.kernel == "slow":
        time.sleep(60)
    return DispatchReport(dispatch=d, ll=None, how="interpreter", tgs=(1, 1), findings=[
        Finding("oob-write", DEFINITE, d.kernel, "write past the end", line=7, thread=((0, 0, 0), (1, 0, 0)),
                details=dict(rule="out-of-bounds", lean="verified: replay (test)"))])
"""

INTERRUPTED_SEM = '''
import sys
from airlean import analyze, cli
from airlean.dispatch import Dispatch
from airlean.record.recorder import ProgramStatus
import stubsem
MARK, OUT, JSON, WORKERS = sys.argv[1:5]


class Progress:                 # the first launch's report reached the parent
    def __init__(self, *a, **k):
        pass

    def __call__(self, i, n, r=None):
        open(MARK, "w").write(f"{i} {n}")


def record(c, out, *a, **k):
    ds = [Dispatch(kernel="fast"), Dispatch(kernel="slow")]
    open(out, "w").writelines(d.to_json() + "\\n" for d in ds)
    return ds, ProgramStatus(0)


if __name__ == "__main__":
    cli._record = record
    cli.Progress = Progress
    analyze._sem_one = stubsem.sem_one
    analyze.lean_replay = lambda fs, certs, stats, failures=None: None     # Lean "verified" the stub's finding
    analyze.verify_seals = lambda fs, log: None
    sys.exit(cli.main(["check", "--no-gpu", "--no-hazard", "--no-cache", "--workers", WORKERS,
                       "--out", OUT, "--json", JSON, "-c", "pass"]))
'''


@pytest.mark.parametrize("workers", ["1", "2"])
def test_an_interrupt_in_the_interpreter_reports_the_findings_so_far(tmp_path, workers):
    """Ctrl-C while the interpreter runs: the run stops, the findings of the launches analysed
    so far are printed and written, marked partial, and the recording is kept (D1: a finding
    gives exit 1, else 3). They used to be lost: the run exited 3 at once."""
    import signal
    from airlean.paths import REPO
    (tmp_path / "s.py").write_text(INTERRUPTED_SEM)
    (tmp_path / "stubsem.py").write_text(STUB_SEM)
    mark, rec, js = tmp_path / "mark", tmp_path / "r.jsonl", tmp_path / "f.json"
    p = subprocess.Popen([sys.executable, str(tmp_path / "s.py"), str(mark), str(rec), str(js), workers],
                         env={**os.environ, "PYTHONPATH": str(REPO), "AIRLEAN_OUT": str(tmp_path / "out")},
                         stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
    end = time.monotonic() + 60
    while not mark.exists():
        assert time.monotonic() < end and p.poll() is None, p.communicate()
        time.sleep(0.05)
    t0 = time.monotonic()
    p.send_signal(signal.SIGINT)
    out, err = p.communicate(timeout=120)
    assert time.monotonic() - t0 < 30
    assert p.returncode == FINDINGS, err
    assert "airlean: SIGINT: stopping" in err
    assert "write past the end" in out
    note = "run not trustworthy: interrupted (SIGINT) in the interpreter: 1 of 2 launch signatures analysed"
    assert note in err
    doc = json.loads(js.read_text())
    assert [f["kernel"] for f in doc["findings"]] == ["fast"]
    assert any(n.startswith(note) for n in doc["notes"])
    assert doc["coverage"]["not_analysed"] == {"interrupted": 1}
    assert f"recording kept: {rec}" in out


# ---------------------------------------------------------------- check lifecycle

def _check_writing_files(monkeypatch, *argv):
    """`check` with a stub recorder that writes a recording (side files, libs/) and a stub
    analysis; returns (exit code, the recording's path)."""
    from pathlib import Path

    def record(cmd, out, a, snapshot=True):
        out = Path(out)
        for p in (out, Path(f"{out}.events.jsonl"), Path(f"{out}.after.jsonl")):
            p.write_text("")
        (out.parent / "libs").mkdir(exist_ok=True)
        (out.parent / "libs" / "x.metallib").write_bytes(b"x" * 10)
        seen.append(out)
        return [Dispatch(kernel="k")], ProgramStatus(0)
    seen = []
    monkeypatch.setattr(cli, "_record", record)
    monkeypatch.setattr(analyze, "analyze_dispatches", lambda ds, **kw: analyze.Analysis(coverage=_cov(1, 1)))
    return cli.main(["check", "--no-hazard", *argv, "--", sys.executable, "my_model.py"]), seen[0]


def test_check_saves_the_findings_and_deletes_the_recording(monkeypatch, capsys):
    from airlean import paths
    code, rec = _check_writing_files(monkeypatch)
    out = capsys.readouterr().out
    assert code == OK and rec.name.startswith("my_model-") and f"-{os.getpid()}." in rec.name
    assert rec.parent.parent == paths.recordings("check") and not rec.parent.exists()
    assert "launches of 1 kernels (10 B) -> " in out and "recording deleted (--keep keeps it)" in out
    saved = paths.results("check", rec.stem + ".json")
    assert f"findings: {saved}" in out
    import json
    assert json.loads(saved.read_text())["coverage"]["launches"] == 1


def test_check_keeps_recording_when_findings_are_reported(monkeypatch, capsys):
    from airlean.dispatch import DEFINITE, Dispatch
    from airlean.record.recorder import ProgramStatus
    from forged import allow_forged, fault

    seen = []

    def record(cmd, out, a, snapshot=True):
        from pathlib import Path
        out = Path(out)
        out.write_text("")
        (out.parent / "libs").mkdir(exist_ok=True)
        seen.append(out)
        return [Dispatch(kernel="k", seq=0, pid=1)], ProgramStatus(0)

    monkeypatch.setattr(cli, "_record", record)
    f = fault("oob-read", DEFINITE, "k", "read past end", line=10,
              thread=((0, 0, 0), (0, 0, 0)), witness=(1, 0, 0))
    monkeypatch.setattr(analyze, "analyze_dispatches", lambda ds, **kw: analyze.Analysis(
        findings=[f], coverage=_cov(1, 1)))
    allow_forged(monkeypatch)
    code = cli.main(["check", "--no-hazard", "--", sys.executable, "my_model.py"])
    out = capsys.readouterr().out
    assert code == FINDINGS
    assert seen[0].exists()
    assert f"recording kept: {seen[0]} (findings reported;" in out
    assert "  next: " in out and "--fingerprint" in out


def test_check_keep_and_out(monkeypatch, tmp_path, capsys):
    code, rec = _check_writing_files(monkeypatch, "--keep")
    assert code == OK and rec.exists() and (rec.parent / "libs").exists()
    assert f"recording kept: {rec}" in capsys.readouterr().out
    # --out chooses the place; without --keep the recording's files go, a shared libs/ stays
    code, rec = _check_writing_files(monkeypatch, "--out", str(tmp_path / "run.jsonl"))
    assert code == OK and rec == tmp_path / "run.jsonl"
    assert sorted(p.name for p in tmp_path.iterdir()) == ["libs"]
    assert cli.main(["check", "--out", str(tmp_path / "x.json"), "-c", "pass"]) == USAGE


def test_check_keep_path_is_deprecated(monkeypatch, tmp_path, capsys):
    code, rec = _check_writing_files(monkeypatch, "--keep", str(tmp_path / "old.jsonl"))
    assert code == OK and rec == tmp_path / "old.jsonl" and rec.exists()
    err = capsys.readouterr().err
    assert f"`--keep {rec}` is deprecated: use `--out {rec} --keep`" in err


def test_check_recording_names_are_unique():
    a, b = cli.new_check_recording("pass"), cli.new_check_recording("pass")
    assert a != b and a.parent.is_dir() and b.parent.is_dir() and a.name.startswith("code-")


@pytest.mark.parametrize("cmd, name", [
    ("print(1)", "code"), (["python", "train.py", "--x"], "train"), (["python", "-m", "pkg.run"], "pkg.run"),
    (["/opt/bin/llama-cli", "-m", "m.gguf"], "llama-cli"), (["./a b"], "a_b")])
def test_program_name(cmd, name):
    assert cli.program_name(cmd) == name
