"""Regression tests for BUG078-BUG083 in airlean/lean/*."""
from __future__ import annotations

import json
import os
import sys
import threading
import time
from pathlib import Path
from unittest import mock

import pytest

from airlean.dispatch import BufferBinding, Dispatch, LazyBytes
from airlean.engine.runopts import SemOptions
from airlean.errors import ToolError
from airlean.lean import exe as leanexe
from airlean.lean import monitor as monitorlean
from airlean.lean import nan as nanlean
from airlean.lean import stageb as leanstageb


class _FakeLazyBytes(LazyBytes):
    """LazyBytes reporting an arbitrary length without allocating memory."""

    def __init__(self, n: int):
        self._n = n

    def __len__(self) -> int:
        return self._n

    def get(self) -> bytes:
        raise AssertionError("no_case must not materialize LazyBytes")


def _minimal_ll(tmp_path: Path, body: str = "  ret void") -> Path:
    ll = tmp_path / "k.ll"
    ll.write_text(
        'target datalayout = "e-p:64:64:64"\n'
        "define void @k(i32 addrspace(1)* %a) {\n"
        f"{body}\n"
        "}\n"
    )
    return ll


def _minimal_dispatch() -> Dispatch:
    return Dispatch(
        kernel="k",
        dispatch_kind="threads",
        grid=(1, 1, 1),
        threads_per_threadgroup=(1, 1, 1),
        buffers=[BufferBinding(index=0, length=4, data=b"\x00" * 4, data_valid=True)],
    )


def _write_script(tmp_path: Path, name: str, code: str) -> Path:
    py = tmp_path / f"{name}.py"
    py.write_text(code)
    exe = tmp_path / name
    exe.write_text(f"#!/bin/sh\nexec {sys.executable} -u {py}\n")
    exe.chmod(0o755)
    return exe


# --------------------------------------------------------------------------- BUG078


def test_bug078_nan_observe_error_status_raises_tool_error(tmp_path, monkeypatch):
    """status=='error' from leaneval raises ToolError (exit 4); status=='unsupported' raises NotRun."""
    ll = _minimal_ll(tmp_path)
    d = _minimal_dispatch()
    monkeypatch.setattr(leanexe, "require", lambda *_a, **_kw: Path("/fake/leaneval"))
    monkeypatch.setattr(leanstageb, "_math_file", lambda _ll: ...)
    monkeypatch.setattr(monitorlean, "rcp_file", lambda: None)

    monkeypatch.setattr(
        leanexe, "run", lambda *_a, **_kw: [json.dumps({"status": "error", "reason": "reader boom"})]
    )
    with pytest.raises(ToolError, match="reader boom"):
        nanlean.observe(ll, d, "births")

    monkeypatch.setattr(
        leanexe, "run", lambda *_a, **_kw: [json.dumps({"status": "unsupported", "reason": "sparse buffer"})]
    )
    with pytest.raises(nanlean.NotRun, match="sparse buffer"):
        nanlean.observe(ll, d, "births")


def test_bug078_nan_observe_distinguishes_timeout_from_crash_with_no_answer_text(tmp_path, monkeypatch):
    """Only LeanTimeout becomes NotRun; a non-timeout LeanError containing 'no answer' raises ToolError."""
    ll = _minimal_ll(tmp_path)
    d = _minimal_dispatch()
    monkeypatch.setattr(leanexe, "require", lambda *_a, **_kw: Path("/fake/leaneval"))
    monkeypatch.setattr(leanstageb, "_math_file", lambda _ll: ...)
    monkeypatch.setattr(monitorlean, "rcp_file", lambda: None)

    def raise_crash(*_a, **_kw):
        raise leanexe.LeanError("leaneval: exit 4: internal helper gave no answer")

    monkeypatch.setattr(leanexe, "run", raise_crash)
    with pytest.raises(ToolError, match="no answer"):
        nanlean.observe(ll, d, "births")

    def raise_timeout(*_a, **_kw):
        raise leanexe.LeanTimeout("leaneval: no answer in 5 s")

    monkeypatch.setattr(leanexe, "run", raise_timeout)
    with pytest.raises(nanlean.NotRun, match="no answer in 5 s"):
        nanlean.observe(ll, d, "births")


def test_bug078_leanexe_run_raises_lean_timeout_on_timeout(tmp_path):
    """leanexe.run() raises LeanTimeout (subclass of LeanError) when the process times out."""
    exe = _write_script(
        tmp_path,
        "hang",
        "import sys, time\nfor _ in sys.stdin:\n    time.sleep(30)\n",
    )
    try:
        with pytest.raises(leanexe.LeanTimeout, match="no answer in 0 s"):
            leanexe.run(exe, ["hi"], timeout=0.2)
    finally:
        leanexe.stop_all()


# --------------------------------------------------------------------------- BUG079


def test_bug079_stageb_close_is_fork_safe_and_atexit_locks():
    """_Lean.close/close_for_seal/_atexit_close never kill parent's process from a forked child."""
    lean = leanstageb._Lean()
    fake_proc = mock.MagicMock()
    fake_proc.stdin = mock.MagicMock()
    fake_proc.stdout = mock.MagicMock()
    fake_err = mock.MagicMock()

    lean.p = fake_proc
    lean._err = fake_err
    lean._pid = os.getpid() - 1  # simulate forked child inheriting parent's _Lean
    lean._seal_log = "/tmp/seal.log"

    lean.close_for_seal("/tmp/seal.log")
    assert lean.p is None
    assert lean._err is None
    assert lean._pid == os.getpid()
    fake_proc.kill.assert_not_called()
    fake_proc.wait.assert_not_called()
    fake_proc.stdin.close.assert_not_called()
    fake_proc.stdout.close.assert_not_called()
    fake_err.close.assert_not_called()

    # Same-PID close DOES kill/close resources
    lean.p = fake_proc
    lean._err = fake_err
    lean._pid = os.getpid()
    lean.close()
    assert lean.p is None and lean._err is None
    fake_proc.kill.assert_called_once()
    fake_err.close.assert_called_once()

    # _atexit_close acquires lean.lock before closing
    entered = threading.Event()
    finished = threading.Event()
    lean.lock.acquire()

    def run_atexit():
        entered.set()
        lean._atexit_close()
        finished.set()

    t = threading.Thread(target=run_atexit)
    t.start()
    assert entered.wait(timeout=2)
    time.sleep(0.05)
    assert not finished.is_set(), "_atexit_close must block while lean.lock is held"
    lean.lock.release()
    assert finished.wait(timeout=2)
    t.join(timeout=2)


# --------------------------------------------------------------------------- BUG080


def test_bug080_concurrent_run_after_stop_recovers_cleanly(tmp_path):
    """Thread B waiting on p.lock while Thread A hits LeanError+_stop never gets ValueError on closed file."""
    exe = _write_script(
        tmp_path,
        "flaky",
        (
            "import sys, time\n"
            "for line in sys.stdin:\n"
            "    s = line.strip()\n"
            "    if s == 'slow_die':\n"
            "        time.sleep(0.15)\n"
            "        sys.exit(3)\n"
            "    print('ok ' + s, flush=True)\n"
        ),
    )
    try:
        # Warm up the shared _Proc
        assert leanexe.run(exe, ["warm"]) == ["ok warm"]

        errors_a: list[Exception] = []
        results_b: list[object] = []
        errors_b: list[Exception] = []

        def worker_a():
            try:
                leanexe.run(exe, ["slow_die"], timeout=5)
            except Exception as exc:
                errors_a.append(exc)

        def worker_b():
            time.sleep(0.05)  # grab same _Proc while worker_a holds p.lock
            try:
                results_b.append(leanexe.run(exe, ["after"], timeout=5))
            except Exception as exc:
                errors_b.append(exc)

        ta = threading.Thread(target=worker_a)
        tb = threading.Thread(target=worker_b)
        ta.start()
        tb.start()
        ta.join(timeout=10)
        tb.join(timeout=10)

        assert len(errors_a) == 1 and isinstance(errors_a[0], leanexe.LeanError)
        assert not errors_b, f"unexpected error in concurrent thread: {errors_b}"
        assert results_b == [["ok after"]]
    finally:
        leanexe.stop_all()


def test_bug080_close_seal_while_ask_in_flight_wakes_immediately(tmp_path, monkeypatch):
    """close_seal() kills an active _Proc before lock-closing so blocked select() wakes without ValueError."""
    exe = _write_script(
        tmp_path,
        "blocker",
        (
            "import sys, time\n"
            "for line in sys.stdin:\n"
            "    if line.strip() == 'hang':\n"
            "        time.sleep(30)\n"
            "    print('ok', flush=True)\n"
        ),
    )
    seal_path = str(tmp_path / "seal.jsonl")
    monkeypatch.setenv("AIRLEAN_SEAL_LOG", seal_path)
    try:
        assert leanexe.run(exe, ["ping"]) == ["ok"]
        errors: list[Exception] = []
        started = threading.Event()

        def worker():
            started.set()
            try:
                leanexe.run(exe, ["hang"], timeout=30)
            except Exception as exc:
                errors.append(exc)

        t = threading.Thread(target=worker)
        t.start()
        assert started.wait(timeout=2)
        time.sleep(0.1)

        t0 = time.monotonic()
        leanexe.close_seal(seal_path)
        elapsed = time.monotonic() - t0
        t.join(timeout=5)

        assert not t.is_alive()
        assert elapsed < 3.0, f"close_seal blocked for {elapsed:.2f}s"
        assert len(errors) == 1 and isinstance(errors[0], leanexe.LeanError), errors
    finally:
        leanexe.stop_all()


# --------------------------------------------------------------------------- BUG081


def test_bug081_replacing_exited_proc_closes_fds_and_respects_pid(tmp_path):
    """Replacing an exited same-PID _Proc closes its stdin/stdout/err fds; foreign PID is not touched."""
    exe = _write_script(
        tmp_path,
        "oneshot",
        (
            "import sys\n"
            "line = sys.stdin.readline()\n"
            "if line:\n"
            "    print('ok ' + line.strip(), flush=True)\n"
            "sys.exit(0)\n"
        ),
    )
    try:
        assert leanexe.run(exe, ["first"]) == ["ok first"]
        # Find the cached _Proc and wait for it to finish exiting
        key = next(k for k in leanexe._procs if k[0] == (str(exe),))
        old_p = leanexe._procs[key]
        old_p.p.wait(timeout=5)
        assert old_p.p.poll() == 0
        assert not old_p.closed and not old_p.err.closed

        assert leanexe.run(exe, ["second"]) == ["ok second"]
        assert old_p.closed is True
        assert old_p.p.stdin.closed
        assert old_p.p.stdout.closed
        assert old_p.err.closed

        # Simulate forked child: foreign-PID entry must NOT be closed or killed
        foreign_p = leanexe._procs[key]
        foreign_p.p.wait(timeout=5)
        foreign_p.pid = os.getpid() - 1
        assert leanexe.run(exe, ["third"]) == ["ok third"]
        assert foreign_p.closed is False
        assert not foreign_p.err.closed
        # Clean up our fake foreign_p handles explicitly in the test
        foreign_p.close()
    finally:
        leanexe.stop_all()


def test_bug081_immediate_crash_does_not_loop_infinitely(tmp_path):
    """A freshly spawned binary that exits immediately on startup raises LeanError without looping."""
    exe = _write_script(tmp_path, "crash_now", "import sys\nsys.exit(7)\n")
    try:
        with pytest.raises(leanexe.LeanError, match="exit 7"):
            leanexe.run(exe, ["ping"], timeout=5)
    finally:
        leanexe.stop_all()


# --------------------------------------------------------------------------- BUG082


def test_bug082_lean_run_uses_atomic_table_flags_from_ask(tmp_path, monkeypatch):
    """_lean_run records details['math_tables'] from the atomic ask_with_tables result, not a later _lean read."""
    ll = _minimal_ll(
        tmp_path,
        body="  %y = call float @air.fast_sin.f32(float 1.0)\n  ret void",
    )
    d = _minimal_dispatch()

    fake_ans = {
        "status": "ok",
        "setup": {
            "allocs": [{"name": "buffer(0) 'a'", "size": 4, "space": 1, "kind": "buffer",
                        "ext_in": None, "ext_src": None, "abase": 0, "store": "b0"}],
            "tg": [],
            "bindings": [[0, 0, 0, True]],
            "non_resident": [],
            "notes": [],
            "views": False,
            "paged": False,
            "air": {"functions": [], "instrs": [], "textures": []},
        },
        "threadgroups": [[0, 0, 0]],
        "steps": 10,
        "findings": [{
            "kind": "oob-read",
            "tier": "definite",
            "line": 2,
            "thread": [[0, 0, 0], [0, 0, 0]],
            "other_thread": None,
            "fact": {"rule": "out-of-bounds", "alloc": "buffer(0) 'a'", "size": 4, "offset": 8, "bytes": 4},
            "extra": {"gep_line": None, "count": 1},
        }],
        "generated": False,
        "read_tainted": False,
    }

    monkeypatch.setattr(leanstageb, "_math_file", lambda _ll: Path("/fake/math.bin"))

    # Case 1: ask_with_tables reports has_math=True, while _lean.math is mutated to None immediately after
    def fake_ask_true(case, timeout, math=...):
        leanstageb._lean.math = None
        leanstageb._lean.rcp = None
        return fake_ans, True, False

    monkeypatch.setattr(leanstageb._lean, "ask_with_tables", fake_ask_true)
    res = leanstageb.run_dispatch(ll, d, tg_sample="all", options=SemOptions(fills=()))
    assert len(res.findings) == 1
    assert res.findings[0].details.get("math_tables") is True

    # Case 2: ask_with_tables reports has_math=False, while _lean.math is set to a path immediately after
    def fake_ask_false(case, timeout, math=...):
        leanstageb._lean.math = Path("/other/thread/math.bin")
        leanstageb._lean.rcp = Path("/other/thread/rcp.raw")
        return fake_ans, False, False

    monkeypatch.setattr(leanstageb._lean, "ask_with_tables", fake_ask_false)
    res2 = leanstageb.run_dispatch(ll, d, tg_sample="all", options=SemOptions(fills=()))
    assert len(res2.findings) == 1
    assert "math_tables" not in (res2.findings[0].details or {})
    leanstageb._lean.math = None
    leanstageb._lean.rcp = None


def test_bug082_lean_ask_returns_dict_and_spy_compatibility(tmp_path, monkeypatch):
    """_Lean.ask() keeps returning dict and monkeypatching _lean.ask still works via ask_with_tables()."""
    lean = leanstageb._Lean()
    monkeypatch.setattr(lean, "_ask_impl", lambda case, timeout, math=...: ({"status": "ok"}, True, False))
    ans = lean.ask(tmp_path, 10.0)
    assert ans == {"status": "ok"} and isinstance(ans, dict)

    seen = []
    orig = lean.ask

    def spy(case, timeout, *a):
        r = orig(case, timeout, *a)
        seen.append(r)
        return r

    monkeypatch.setattr(lean, "ask", spy)
    r, has_math, has_rcp = lean.ask_with_tables(tmp_path, 10.0)
    assert r == {"status": "ok"} and has_math is True and has_rcp is False
    assert seen == [{"status": "ok"}]


# --------------------------------------------------------------------------- BUG083


def test_bug083_monitor_no_case_counts_resource_snapshots_and_targets(tmp_path):
    """no_case counts d.resources snapshot bytes (data/data_before) and referenced target sizes,
    without over-counting unreferenced resources that have no snapshots."""
    ll = _minimal_ll(tmp_path)
    over = monitorlean.MAX_BYTES + 4096

    # 1. Unreferenced resource with huge alloc_length and NO snapshots -> allowed (not over-counted)
    d_uncalled = _minimal_dispatch()
    d_uncalled.resources = [
        BufferBinding(index=-1, length=over, alloc_length=over, buffer_id="r_unref", data=None, data_before=None)
    ]
    assert monitorlean.no_case(ll, d_uncalled) is None

    # 2. Unreferenced resource WITH a huge `data` snapshot -> rejected (write_launch + readLaunch loads it)
    d_snap_data = _minimal_dispatch()
    d_snap_data.resources = [
        BufferBinding(index=-1, length=over, buffer_id="r_snap", data=_FakeLazyBytes(over), data_valid=True)
    ]
    why = monitorlean.no_case(ll, d_snap_data)
    assert why is not None and why.startswith("inputs of "), why

    # 3. Unreferenced resource WITH a huge `data_before` snapshot -> rejected
    d_snap_before = _minimal_dispatch()
    d_snap_before.resources = [
        BufferBinding(
            index=-1, length=16, offset=over, buffer_id="r_before",
            data=None, data_before=_FakeLazyBytes(over), data_valid=True,
        )
    ]
    why_b = monitorlean.no_case(ll, d_snap_before)
    assert why_b is not None and why_b.startswith("inputs of "), why_b

    # 4. Referenced pointer target resource with huge alloc_length (even with data=None) -> rejected
    d_target = _minimal_dispatch()
    d_target.resources = [
        BufferBinding(index=-1, length=over, alloc_length=over, buffer_id="r_ptr", data=None)
    ]
    d_target.pointer_fixups = [{"in": "buffer", "index": 0, "offset": 0, "target": "r_ptr", "target_offset": 0}]
    why_t = monitorlean.no_case(ll, d_target)
    assert why_t is not None and why_t.startswith("inputs of "), why_t

    # 5. Texture-backed resource with huge alloc_length (even with data=None) -> rejected
    d_tex = _minimal_dispatch()
    d_tex.resources = [
        BufferBinding(
            index=-1, length=over, alloc_length=over, buffer_id="r_tex",
            data=None, extra={"resident": "texture"},
        )
    ]
    d_tex.extra = {"textures": [{"index": 0, "buffer": "r_tex"}]}
    why_tex = monitorlean.no_case(ll, d_tex)
    assert why_tex is not None and why_tex.startswith("inputs of "), why_tex
