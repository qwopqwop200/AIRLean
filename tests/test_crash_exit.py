"""Tests for crash / interrupt exit recording and partial-recording trust (#48 / G1)."""
from __future__ import annotations

import json
import sys
from pathlib import Path

import pytest

from airlean import analyze, errors
from airlean.dispatch import BufferBinding, Dispatch
from airlean.record import recorder
from airlean.recording import completed_command_buffers, gaps, iter_meta, meta_images


def test_crashed_phase_trusts_only_completed_cbs_and_marks_untrusted(tmp_path: Path):
    rec = tmp_path / "crash.jsonl"
    d_done = Dispatch(
        kernel="k_done", pid=7, epoch=100, seq=0, command_buffer=1,
        buffers=[BufferBinding(index=0, buffer_id="0x1", offset=0, length=16, data=bytes(16), data_valid=True)],
    )
    d_inflight = Dispatch(
        kernel="k_inflight", pid=7, epoch=100, seq=1, command_buffer=2,
        buffers=[BufferBinding(index=0, buffer_id="0x2", offset=0, length=16, data=bytes(16), data_valid=True)],
    )
    rec.write_text(d_done.to_json() + "\n" + d_inflight.to_json() + "\n")
    Path(str(rec) + ".meta.jsonl").write_text("\n".join(json.dumps(x) for x in [
        {"phase": "start", "pid": 7, "epoch": 100, "format": "airlean-recording", "format_version": "2.5"},
        {"phase": "crashed", "pid": 7, "epoch": 100, "signal": "SIGABRT",
         "dispatches": 2, "command_buffers": 2, "active_cbs": 1},
    ]) + "\n")
    Path(str(rec) + ".events.jsonl").write_text("\n".join(json.dumps(x) for x in [
        {"ev": "cb", "n": 0, "pid": 7, "epoch": 100, "cb": 1, "q": 1},
        {"ev": "dispatch", "n": 1, "pid": 7, "epoch": 100, "seq": 0, "cb": 1, "enc": 1},
        {"ev": "complete", "n": 2, "pid": 7, "epoch": 100, "cb": 1},
        {"ev": "cb", "n": 3, "pid": 7, "epoch": 100, "cb": 2, "q": 1},
        {"ev": "dispatch", "n": 4, "pid": 7, "epoch": 100, "seq": 1, "cb": 2, "enc": 2},
    ]) + "\n")

    imgs = meta_images(rec)
    assert imgs[(7, 100)]["crashed"] is True
    assert imgs[(7, 100)]["crash_signal"] == "SIGABRT"
    assert completed_command_buffers(rec) == {(7, 100, 1)}

    gs = gaps(rec, [d_done, d_inflight], imgs)
    assert any("crashed (SIGABRT)" in g for g in gs)

    ds = [d_done, d_inflight]
    res = analyze.run_pipeline(ds, rec=str(rec), opts=analyze.Options(gpu=False, sem=False))
    assert res.coverage.crashed is True
    assert res.coverage.to_dict().get("crashed") is True
    assert any("crashed (SIGABRT)" in g for g in res.coverage.recording)
    # Completed CB 1 kept exact snapshots; uncompleted CB 2 was demoted to untrusted/inexact
    assert d_done.buffers[0].data_valid is True
    assert d_inflight.buffers[0].data_valid is False
    assert d_inflight.extra.get("uncompleted_crash") is True
    # Never claims clean (exit 3 UNTRUSTED when no finding)
    assert errors.exit_code(res.findings, res.status) == errors.UNTRUSTED


@pytest.mark.gpu
@pytest.mark.parametrize("sig_name,sig_num", [("SIGABRT", 6), ("SIGSEGV", 11)])
def test_live_crashed_program_records_crashed_and_analyzes_completed_work(tmp_path: Path, sig_name: str, sig_num: int):
    rec = tmp_path / f"live_{sig_name.lower()}.jsonl"
    code = f"""
import os, mlx.core as mx
x = mx.ones((16,), dtype=mx.float32) + 2.0
mx.eval(x)
mx.synchronize()
os.kill(os.getpid(), {sig_num})
"""
    ds = recorder.record([sys.executable, "-c", code], str(rec), check=False, partial=True)
    assert len(ds) >= 1, "expected completed launch before crash to be recorded"
    crashed_lines = [m for m in iter_meta(rec) if m.get("phase") == "crashed"]
    assert crashed_lines, f"expected phase='crashed' line in meta.jsonl for {sig_name}"
    assert crashed_lines[0]["signal"] == sig_name

    res = analyze.run_pipeline(ds, rec=str(rec), opts=analyze.Options(gpu=False, sem=True))
    assert res.coverage.launches >= 1
    assert res.coverage.crashed is True
    assert any(f"crashed ({sig_name})" in g for g in res.coverage.recording)
    assert errors.exit_code(res.findings, res.status) == errors.UNTRUSTED
