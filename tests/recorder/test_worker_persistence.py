"""Regression tests for persistent monitorcheck via leanexe.run(), upfront --math
for leaneval, and 256-entry LRU cache behavior."""
from __future__ import annotations

import json
import os
from pathlib import Path
from unittest import mock

import pytest

from airlean.errors import ToolError
from airlean.lean import exe as leanexe
from airlean.lean import monitor as monitorlean
from airlean.lean import stageb as leanstageb


def test_monitorlean_run_uses_persistent_leanexe(monkeypatch, tmp_path):
    """monitorlean.run routes requests through leanexe.run instead of spawning per call."""
    calls = []

    def fake_run(exe, requests, args=(), timeout=3600):
        calls.append((exe, list(requests), tuple(args), timeout))
        return [json.dumps({"case": r, "status": "ok", "findings": []}) for r in requests]

    fake_exe = tmp_path / "monitorcheck"
    monkeypatch.setattr(leanexe, "require", lambda name, what: fake_exe)
    monkeypatch.setattr(leanexe, "run", fake_run)
    monkeypatch.setattr(monitorlean, "rcp_file", lambda: None)
    from airlean.gpu import mathtab
    monkeypatch.setattr(mathtab, "table_file", lambda measure_missing=True: None)

    assert monitorlean.run([]) == []
    assert calls == []

    c1, c2 = tmp_path / "c1", tmp_path / "c2"
    out = monitorlean.run([c1, c2], timeout=120)
    assert [x["status"] for x in out] == ["ok", "ok"]
    assert len(calls) == 1
    assert calls[0][0] == fake_exe
    assert calls[0][1] == [str(c1), str(c2)]
    assert calls[0][3] == 120


def test_monitorlean_run_wraps_lean_error_as_tool_error(monkeypatch, tmp_path):
    monkeypatch.setattr(leanexe, "require", lambda name, what: tmp_path / "monitorcheck")
    monkeypatch.setattr(leanexe, "run", mock.Mock(side_effect=leanexe.LeanError("boom")))
    monkeypatch.setattr(monitorlean, "rcp_file", lambda: None)
    from airlean.gpu import mathtab
    monkeypatch.setattr(mathtab, "table_file", lambda measure_missing=True: None)

    with pytest.raises(ToolError, match="monitorcheck failed"):
        monitorlean.run([tmp_path / "c1"])


def test_math_file_returns_cached_table_upfront(monkeypatch, tmp_path):
    """When mathtab is already cached on disk, _math_file returns it upfront even for
    non-tabled AIR so persistent leaneval workers do not restart or fork."""
    ll = tmp_path / "plain.ll"
    ll.write_text("define void @k() { ret void }\n")
    fake_tab = tmp_path / "math.bin"
    fake_tab.write_bytes(b"\0")
    from airlean.gpu import mathtab

    # Cached table exists -> returned upfront without scanning AIR or measuring
    monkeypatch.setattr(mathtab, "table_file", lambda measure_missing=True: fake_tab)
    assert leanstageb._math_file(ll) == fake_tab

    # Unmeasured table + non-tabled kernel -> still returns ... (no GPU measurement)
    measured = []

    def fake_table_file(measure_missing=True):
        if measure_missing:
            measured.append(True)
        return None

    monkeypatch.setattr(mathtab, "table_file", fake_table_file)
    leanstageb._tabled.cache_clear()
    assert leanstageb._math_file(ll) is ...
    assert measured == []


def test_lean_worker_passes_cached_math_upfront_no_restart(monkeypatch, tmp_path):
    """A _Lean worker started on a non-tabled launch (math=...) passes cached --math upfront
    and does not restart when a tabled launch arrives with that same table path."""
    fake_tab = tmp_path / "math.bin"
    fake_tab.write_bytes(b"\0")
    from airlean.gpu import mathtab
    monkeypatch.setattr(mathtab, "table_file", lambda measure_missing=True: fake_tab)
    monkeypatch.setattr(monitorlean, "rcp_file", lambda: None)
    monkeypatch.setattr(leanexe, "require", lambda name, what: tmp_path / "leaneval")

    spawns = []

    class FakeProc:
        def __init__(self, argv, **kw):
            spawns.append(argv)
            r_fd, w_fd = os.pipe()
            self._w_fd = w_fd
            self.stdout = os.fdopen(r_fd, "rb", buffering=0)
            self.stdin = mock.MagicMock()

            def _write(_data):
                os.write(self._w_fd, (json.dumps({"status": "ok"}) + "\n").encode())

            self.stdin.write.side_effect = _write

        def poll(self):
            return None

        def kill(self):
            if self._w_fd is not None:
                os.close(self._w_fd)
                self._w_fd = None

        def wait(self, timeout=None):
            pass

    monkeypatch.setattr(leanstageb.subprocess, "Popen", FakeProc)

    worker = leanstageb._Lean()
    try:
        r1 = worker.ask(Path(tmp_path / "c1"), 10, math=...)
        r2 = worker.ask(Path(tmp_path / "c2"), 10, math=fake_tab)
        assert r1["status"] == "ok" and r2["status"] == "ok"
        assert len(spawns) == 1
        assert "--math" in spawns[0] and str(fake_tab) in spawns[0]
    finally:
        worker.close()
