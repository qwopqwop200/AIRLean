"""Tests for the thin Python boundary: recorder (`interpose.m`), public API, dispatch, and pytest plugin."""
from __future__ import annotations

import json
import sys
from pathlib import Path

import pytest

import airlean
from airlean import BufferBinding, Dispatch, Finding, NotRecordedError, Options, client, errors, load_jsonl
from airlean.record import recorder


def test_dispatch_and_load_jsonl_roundtrip(tmp_path: Path) -> None:
    d = Dispatch(
        kernel="add_k",
        grid=(64, 1, 1),
        threads_per_threadgroup=(32, 1, 1),
        buffers=[BufferBinding(index=0, length=256, data=b"\x00" * 256, data_valid=True)],
        seq=1,
    )
    rec = tmp_path / "r.jsonl"
    rec.write_text(d.to_json() + "\n", encoding="utf-8")
    loaded = load_jsonl(str(rec))
    assert len(loaded) == 1 and loaded[0].kernel == "add_k" and loaded[0].grid == (64, 1, 1)


def test_exit_codes_and_api_guard() -> None:
    assert errors.exit_code([]) == errors.OK
    f_def = Finding(kind="oob-write", tier=airlean.DEFINITE, kernel="k", message="oob")
    assert errors.exit_code([f_def]) == errors.FINDINGS
    st_tool = errors.RunStatus(tool_failures=["boom"])
    assert errors.exit_code([], st_tool) == errors.TOOL
    assert errors.exit_code([f_def], st_tool) == errors.FINDINGS
    st_untr = errors.RunStatus(untrusted=["empty"])
    assert errors.exit_code([], st_untr) == errors.UNTRUSTED
    assert not client.running()
    with pytest.raises(NotRecordedError):
        airlean.check(lambda: None)


def test_run_pipeline_via_native_lean(tmp_path: Path) -> None:
    rec = tmp_path / "rec.jsonl"
    rec.write_text(json.dumps({"phase": "start", "pid": 1, "epoch": 0}) + "\n", encoding="utf-8")
    res = airlean.run_pipeline([], str(rec), Options(gpu=False, hazard=False))
    assert isinstance(res, airlean.Analysis)
    assert res.bugs() == []


def test_recorder_dylib_builds_and_records_subprocess(tmp_path: Path) -> None:
    dylib = recorder.ensure_built()
    assert dylib.is_file()
    out = tmp_path / "smoke.jsonl"
    ds = recorder.record([sys.executable, "-c", "print('ok')"], out, timeout=30)
    assert isinstance(ds, list)
    assert (tmp_path / "smoke.jsonl.meta.jsonl").is_file()
