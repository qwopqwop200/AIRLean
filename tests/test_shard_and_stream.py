"""Tests for H5 (sharded analysis and merge) and H8 (streaming analysis with dropped-segment accounting)."""

from __future__ import annotations

import json
import subprocess
import sys
from pathlib import Path

import pytest

from airlean.analyze import Analysis, Coverage, Options
from airlean.dispatch import BufferBinding, DEFINITE, Dispatch, Finding
from airlean.record.recorder import record
from airlean.shard import merge_json_files, merge_json_reports, parse_shard, partition_dispatches
from airlean.stream import DROPPED_CATEGORY, StreamAnalyzer, analyze_stream


_MULTI_KERNEL_PROG = r"""
import struct, Metal

dev = Metal.MTLCreateSystemDefaultDevice()
q = dev.newCommandQueue()
src = '''
#include <metal_stdlib>
using namespace metal;
kernel void k_clean(device uint *a [[buffer(0)]], uint tid [[thread_position_in_grid]]) {
    a[tid] = tid + 1;
}
kernel void k_buggy(device uint *a [[buffer(0)]], uint tid [[thread_position_in_grid]]) {
    a[tid + 8] = tid;
}
kernel void k_other(device uint *a [[buffer(0)]], uint tid [[thread_position_in_grid]]) {
    a[tid] = tid * 2;
}
'''
lib, err = dev.newLibraryWithSource_options_error_(src, None, None)
assert lib is not None, err
for name in ("k_clean", "k_buggy", "k_other"):
    fn = lib.newFunctionWithName_(name)
    pso, err = dev.newComputePipelineStateWithFunction_error_(fn, None)
    assert pso is not None, err
    buf = dev.newBufferWithLength_options_(16, Metal.MTLResourceStorageModeShared)
    cb = q.commandBuffer()
    enc = cb.computeCommandEncoder()
    enc.setComputePipelineState_(pso)
    enc.setBuffer_offset_atIndex_(buf, 0, 0)
    enc.dispatchThreads_threadsPerThreadgroup_(Metal.MTLSizeMake(4, 1, 1), Metal.MTLSizeMake(4, 1, 1))
    enc.endEncoding()
    cb.commit()
    cb.waitUntilCompleted()
"""


def test_parse_shard_and_partition_disjoint() -> None:
    assert parse_shard("1/4") == (1, 4)
    assert parse_shard("4/4") == (4, 4)
    for bad in ("0/4", "5/4", "1/0", "abc", "1/2/3"):
        with pytest.raises(ValueError):
            parse_shard(bad)

    ds = [
        Dispatch(
            kernel=f"k{i // 2}",
            dispatch_kind="threads",
            grid=(32, 1, 1),
            threads_per_threadgroup=(32, 1, 1),
            buffers=[BufferBinding(index=0, length=128)],
            seq=i,
        )
        for i in range(12)
    ]
    parts = [partition_dispatches(ds, i, 3) for i in (1, 2, 3)]
    assert sum(len(p) for p in parts) == len(ds)
    # Identical launch signatures always land in the same shard
    for k in range(6):
        kname = f"k{k}"
        shards_with_k = [idx for idx, p in enumerate(parts) if any(d.kernel == kname for d in p)]
        assert len(shards_with_k) == 1


def test_merge_reports_flags_missing_shard() -> None:
    rep1 = {
        "format": "airlean-report",
        "findings": [],
        "coverage": {"launches": 2, "full": 2, "not_analysed": {}},
        "shard": {"index": 1, "total": 2},
    }
    merged = merge_json_reports([rep1])
    assert merged["coverage"]["not_analysed"].get("missing shard") == 1
    assert any("missing shard" in m for m in merged["status"]["untrusted"])


@pytest.mark.gpu
def test_h5_sharded_cli_matches_unsharded(tmp_path: Path) -> None:
    """H5: sharded `airlean analyze --shard I/N` + `airlean merge` matches unsharded run."""
    prog = tmp_path / "multi.py"
    prog.write_text(_MULTI_KERNEL_PROG)
    rec = tmp_path / "rec.jsonl"
    ds = record([sys.executable, str(prog)], rec)
    assert len(ds) == 3

    full_json = tmp_path / "full.json"
    r_full = subprocess.run(
        [sys.executable, "-m", "airlean", "analyze", str(rec), "--no-gpu", "--json", str(full_json)],
        capture_output=True, text=True,
    )
    assert r_full.returncode == 1, r_full.stderr
    full_doc = json.loads(full_json.read_text())

    shard_jsons = []
    for i in (1, 2):
        sj = tmp_path / f"s{i}.json"
        r = subprocess.run(
            [sys.executable, "-m", "airlean", "analyze", str(rec), "--no-gpu", "--shard", f"{i}/2", "--json", str(sj)],
            capture_output=True, text=True,
        )
        assert r.returncode in (0, 1), r.stderr
        shard_jsons.append(sj)

    merged_json = tmp_path / "merged.json"
    r_merge = subprocess.run(
        [sys.executable, "-m", "airlean", "merge", *[str(p) for p in shard_jsons], "-o", str(merged_json)],
        capture_output=True, text=True,
    )
    assert r_merge.returncode == 1, r_merge.stderr
    merged = json.loads(merged_json.read_text())

    assert merged["coverage"]["launches"] == full_doc["coverage"]["launches"]
    assert merged["coverage"]["full"] == full_doc["coverage"]["full"]
    assert [(f["kind"], f["tier"], f["kernel"]) for f in merged["findings"]] == [
        (f["kind"], f["tier"], f["kernel"]) for f in full_doc["findings"]
    ]
    assert "status" not in merged


def _write_fake_segment(seg: Path, n_dispatches: int, closed: bool = True) -> None:
    lines = []
    for i in range(n_dispatches):
        d = Dispatch(
            kernel=f"k_{seg.stem}_{i}",
            dispatch_kind="threads",
            grid=(4, 1, 1),
            threads_per_threadgroup=(4, 1, 1),
            buffers=[BufferBinding(index=0, length=16)],
            seq=i,
        )
        lines.append(d.to_json())
    seg.write_text("\n".join(lines) + "\n")
    if closed:
        meta = Path(str(seg) + ".meta.jsonl")
        meta.write_text(json.dumps({"phase": "exit", "pid": 1, "epoch": 0, "dispatches": n_dispatches}) + "\n")


def test_h8_streaming_analyses_segments_and_counts_dropped_as_not_analysed(tmp_path: Path) -> None:
    """H8: streaming analyses rotated segments incrementally and counts dropped/corrupt segments as not analysed."""
    seg0 = tmp_path / "seg-00.jsonl"
    seg1 = tmp_path / "seg-01.jsonl"
    seg2 = tmp_path / "seg-02.jsonl"
    _write_fake_segment(seg0, 2, closed=True)
    _write_fake_segment(seg1, 3, closed=True)
    _write_fake_segment(seg2, 1, closed=True)

    def _stub_runner(ds, path, _opts):
        fnds = []
        if path.name == "seg-02.jsonl":
            fnds.append(Finding(kind="oob-write", tier=DEFINITE, kernel=ds[0].kernel, message="oob", line=1))
        return Analysis(findings=fnds, coverage=Coverage(launches=len(ds), full=len(ds)))

    # With max_pending=1 and 3 ready segments, seg-00 (2 launches) and seg-01 (3 launches) are dropped
    summary = analyze_stream(tmp_path, max_pending=1, once=True, runner=_stub_runner)
    assert summary.segments_analysed == 1
    assert summary.segments_dropped == 2
    assert summary.coverage.not_analysed[DROPPED_CATEGORY] == 5
    assert summary.coverage.full == 1
    assert summary.coverage.launches == 6
    assert len(summary.findings) == 1
    assert summary.findings[0].kind == "oob-write"


def test_h8_streaming_corrupt_segment_counted_not_analysed(tmp_path: Path) -> None:
    """H8: an unreadable/corrupt segment is counted under coverage.not_analysed, never silently clean."""
    bad = tmp_path / "seg-corrupt.jsonl"
    bad.write_text("{not valid json\n")
    Path(str(bad) + ".meta.jsonl").write_text(json.dumps({"phase": "exit", "pid": 1, "epoch": 0}) + "\n")

    sa = StreamAnalyzer(tmp_path, max_pending=4)
    batch = sa.poll_once(force_all=True)
    assert len(batch) == 1
    assert batch[0].analysed is False
    assert sa.summary.segments_dropped == 1
    assert sa.summary.coverage.not_analysed[DROPPED_CATEGORY] >= 1
