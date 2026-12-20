"""Tests for resumable analysis (`airlean/engine/journal.py` and `airlean analyze --resume`)."""
from __future__ import annotations

import json
from pathlib import Path

import pytest

from airlean import analyze, cli
from airlean.dispatch import BufferBinding, Dispatch
from airlean.engine.journal import RunJournal
from airlean.errors import Interrupted


def _make_multi_kernel_recording(tmp_path: Path) -> Path:
    src = (
        "#include <metal_stdlib>\n"
        "using namespace metal;\n"
        "kernel void ok_a(device const float *a [[buffer(0)]], device float *b [[buffer(1)]],\n"
        "                 uint i [[thread_position_in_grid]]) { b[i] = a[i] + 1.0f; }\n"
        "kernel void ok_b(device const float *a [[buffer(0)]], device float *b [[buffer(1)]],\n"
        "                 uint i [[thread_position_in_grid]]) { b[i] = a[i] * 2.0f; }\n"
        "kernel void bug_c(device const float *a [[buffer(0)]], device float *b [[buffer(1)]],\n"
        "                  uint i [[thread_position_in_grid]]) { b[i] = a[i + 1]; }\n"
        "kernel void ok_d(device const float *a [[buffer(0)]], device float *b [[buffer(1)]],\n"
        "                 uint i [[thread_position_in_grid]]) { b[i] = a[i] - 3.0f; }\n"
    )
    rec = tmp_path / "multi.jsonl"
    lines = []
    for seq, name in enumerate(("ok_a", "ok_b", "bug_c", "ok_d")):
        d = Dispatch(
            seq=seq,
            kernel=name,
            source=src,
            library_kind="source",
            dispatch_kind="threads",
            grid=(4, 1, 1),
            threads_per_threadgroup=(4, 1, 1),
            buffers=[
                BufferBinding(index=0, length=16, offset=0, buffer_id=f"0x{seq}0", alloc_length=16,
                              data=b"\x00" * 16, data_valid=True),
                BufferBinding(index=1, length=16, offset=0, buffer_id=f"0x{seq}1", alloc_length=16,
                              data=b"\x00" * 16, data_valid=True),
            ],
        )
        lines.append(d.to_json())
    rec.write_text("\n".join(lines) + "\n", encoding="utf-8")
    return rec


def test_journal_invalidates_on_context_or_recording_change(tmp_path: Path):
    jp = tmp_path / "j.jsonl"
    j1 = RunJournal(jp, "ctx-1", {"path": "/a", "size": 10, "mtime_ns": 1})
    j1.record("b", (1, 0, 0), {"ok": True})
    # Append a corrupted partial trailing line (simulating mid-write SIGKILL)
    with jp.open("a", encoding="utf-8") as fh:
        fh.write('{"stage": "b", "key": [1, 0, 1], "entry": {')

    # Same context + stamp recovers the valid entry and ignores the truncated tail
    j2 = RunJournal(jp, "ctx-1", {"path": "/a", "size": 10, "mtime_ns": 1})
    assert j2.get("b", (1, 0, 0)) == {"ok": True}
    assert j2.resumed_count == 1

    # Different context invalidates the journal cleanly
    j3 = RunJournal(jp, "ctx-2", {"path": "/a", "size": 10, "mtime_ns": 1})
    assert j3.get("b", (1, 0, 0)) is None
    assert j3.resumed_count == 0


@pytest.mark.toolchain
def test_interrupted_and_resumed_analysis_matches_clean_run(tmp_path: Path, monkeypatch):
    rec = _make_multi_kernel_recording(tmp_path)
    clean_json = tmp_path / "clean.json"
    resumed_json = tmp_path / "resumed.json"
    journal_path = tmp_path / "run.journal.jsonl"

    # 1) Clean run from scratch (--no-cache --no-gpu --workers 1)
    rc_clean = cli.main(["analyze", str(rec), "--no-gpu", "--no-cache", "--workers", "1", "--json", str(clean_json)])
    assert rc_clean == 1
    doc_clean = json.loads(clean_json.read_text(encoding="utf-8"))

    # 2) Interrupted run with --resume: interrupt right after 2 launches complete
    orig_sem_one = analyze._sem_one
    calls_first = []

    def interrupting_sem_one(arg):
        if len(calls_first) == 2:
            raise Interrupted("SIGINT")
        r = orig_sem_one(arg)
        calls_first.append(arg[0].kernel)
        return r

    monkeypatch.setattr(analyze, "_sem_one", interrupting_sem_one)
    interrupted_json = tmp_path / "interrupted.json"
    rc_int = cli.main([
        "analyze", str(rec), "--no-gpu", "--no-cache", "--workers", "1",
        "--resume", str(journal_path), "--json", str(interrupted_json),
    ])
    assert rc_int in (1, 3)
    assert len(calls_first) == 2
    assert journal_path.is_file()

    # 3) Resume from the journal: completed clean launches are NOT re-executed
    calls_second = []

    def counting_sem_one(arg):
        calls_second.append(arg[0].kernel)
        return orig_sem_one(arg)

    monkeypatch.setattr(analyze, "_sem_one", counting_sem_one)
    rc_resumed = cli.main([
        "analyze", str(rec), "--no-gpu", "--no-cache", "--workers", "1",
        "--resume", str(journal_path), "--json", str(resumed_json),
    ])
    assert rc_resumed == rc_clean
    # At least the 2 clean launches from the interrupted run were skipped on resume!
    assert len(calls_second) <= 2, f"expected <=2 launches re-executed on resume, got {calls_second}"

    doc_resumed = json.loads(resumed_json.read_text(encoding="utf-8"))
    assert doc_resumed["exit_code"] == doc_clean["exit_code"]
    assert doc_resumed["coverage"]["launches"] == doc_clean["coverage"]["launches"]
    assert doc_resumed["coverage"]["full"] == doc_clean["coverage"]["full"]
    assert doc_resumed["coverage"]["not_analysed"] == doc_clean["coverage"]["not_analysed"]

    def _sig(doc):
        return [(f["fingerprint"], f["tier"], f["kind"], f["kernel"], f["line"]) for f in doc["findings"]]

    assert _sig(doc_resumed) == _sig(doc_clean)
