"""Tests for sharded analysis/merge and streaming analysis with dropped-segment accounting."""

from __future__ import annotations

import json
import subprocess
import sys
from pathlib import Path

import pytest

from airlean.analyze import Analysis, Coverage
from airlean.dispatch import DEFINITE, BufferBinding, Dispatch, Finding
from airlean.engine.shard import merge_json_reports, parse_shard, partition_dispatches
from airlean.record.reader import RecordingWarning
from airlean.record.recorder import record
from airlean.record.stream import DROPPED_CATEGORY, StreamAnalyzer, analyze_stream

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
        timeout=120,
    )
    assert r_full.returncode == 1, r_full.stderr
    full_doc = json.loads(full_json.read_text())

    shard_jsons = []
    for i in (1, 2):
        sj = tmp_path / f"s{i}.json"
        r = subprocess.run(
            [sys.executable, "-m", "airlean", "analyze", str(rec), "--no-gpu", "--shard", f"{i}/2", "--json", str(sj)],
            capture_output=True, text=True,
            timeout=120,
        )
        assert r.returncode in (0, 1), r.stderr
        shard_jsons.append(sj)

    merged_json = tmp_path / "merged.json"
    r_merge = subprocess.run(
        [sys.executable, "-m", "airlean", "merge", *[str(p) for p in shard_jsons], "-o", str(merged_json)],
        capture_output=True, text=True,
        timeout=120,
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
    with pytest.warns(RecordingWarning, match="torn last line dropped"):
        batch = sa.poll_once(force_all=True)
    assert len(batch) == 1
    assert batch[0].analysed is False
    assert sa.summary.segments_dropped == 1
    assert sa.summary.coverage.not_analysed[DROPPED_CATEGORY] >= 1


def test_a6_merge_schema_v1_filtered_notes_and_lean_guard(tmp_path: Path) -> None:
    """A6: merged reports validate against findings-v1.json, normalize Lean's 'filtered' key,
    preserve notes/exit_code/lean_no_checker, work with `airlean report` & `airlean diff`, and
    demote forged DEFINITE findings via Lean verdictcheck."""
    import jsonschema

    from airlean import cli
    from airlean.paths import REPO

    schema = json.loads((REPO / "docs" / "schema" / "findings-v1.json").read_text())

    # 1. Two complete shards using Lean's "filtered" category (2 total launches, 1 per shard)
    s1 = {
        "schema": "airlean-findings", "schema_version": 1, "airlean_version": "0.1.0",
        "exit_code": 0, "notes": [], "stats": {"sem:analyzed": 1}, "not_analysed": [],
        "coverage": {
            "launches": 2, "full": 1, "sampled": [], "time_limited": [], "generated_inputs": 0,
            "represented": 0, "from_cache": 0, "apple_replayed": 0,
            "not_analysed": {"filtered": 1}, "apple_not_replayed": {}, "replay_failed": {},
            "lean_cannot_check": {}, "lean_no_checker": {"custom": 1},
            "inter_dispatch": "checked", "gpu_validation": "not run (--no-gpu)",
            "recording": [], "recorder": [], "recorder_counts": {},
        },
        "findings": [],
        "shard": {"index": 1, "total": 2, "selected": 1, "total_launches": 2},
    }
    s2 = {
        **s1,
        "coverage": {**s1["coverage"], "lean_no_checker": {}},
        "shard": {"index": 2, "total": 2, "selected": 1, "total_launches": 2},
    }
    merged = merge_json_reports([s1, s2])
    jsonschema.validate(merged, schema)
    assert merged["exit_code"] == 0
    assert merged["coverage"]["launches"] == 2
    assert merged["coverage"]["full"] == 2
    assert "filtered" not in merged["coverage"]["not_analysed"]
    assert merged["coverage"]["lean_no_checker"] == {"custom": 1}

    # Compatible with `airlean report` and `airlean diff`
    mp = tmp_path / "merged.json"
    mp.write_text(json.dumps(merged))
    r_rep = subprocess.run([sys.executable, "-m", "airlean", "report", str(mp), "--format", "markdown"],
                           capture_output=True, text=True, timeout=120)
    assert r_rep.returncode == 0, r_rep.stderr
    r_diff = subprocess.run([sys.executable, "-m", "airlean", "diff", str(mp), str(mp)],
                            capture_output=True, text=True, timeout=120)
    assert r_diff.returncode == 0, r_diff.stderr

    # 2. Tool failure (exit 4) and notes propagate through merge; FINDINGS (1) takes precedence over TOOL (4)
    s_err = {**s2, "exit_code": 4, "notes": ["verdictcheck crashed"]}
    m_err = merge_json_reports([s1, s_err])
    jsonschema.validate(m_err, schema)
    assert m_err["exit_code"] == 4
    assert "verdictcheck crashed" in m_err["notes"]

    # 2b. Zero analysed launches across complete shards must exit 3 (UNTRUSTED), never 0
    s_empty_1 = {
        **s1,
        "exit_code": 3,
        "notes": ["none of the 2 launches were analysed"],
        "coverage": {**s1["coverage"], "full": 0, "not_analysed": {"filtered": 1, "no AIR": 1}},
    }
    s_empty_2 = {
        **s_empty_1,
        "shard": {"index": 2, "total": 2, "selected": 1, "total_launches": 2},
    }
    m_empty = merge_json_reports([s_empty_1, s_empty_2])
    assert m_empty["exit_code"] == 3, m_empty

    # 2c. Shards with mismatched total_launches must exit 3 (UNTRUSTED)
    s_mis = {**s2, "shard": {"index": 2, "total": 2, "selected": 1, "total_launches": 99}}
    m_mis = merge_json_reports([s1, s_mis])
    assert m_mis["exit_code"] == 3 and any("total_launches" in n for n in m_mis["notes"]), m_mis

    # 3. Forged DEFINITE finding with in-bounds OOB is demoted to SUSPECT by Lean verdictcheck
    forged = {
        "kind": "oob-read", "tier": DEFINITE, "kernel": "k", "message": "forged", "line": 1,
        "details": {"source": "sem", "alloc": "buffer(0)", "offset": 4, "bytes": 4, "size": 16},
    }
    m_forged = merge_json_reports([{**s1, "findings": [forged]}, s2])
    jsonschema.validate(m_forged, schema)
    assert m_forged["findings"][0]["tier"] == "suspect"
    assert m_forged["exit_code"] == 0

    # Verify CLI `airlean stream` accepts --poll-interval, --no-gpu, and multi-tier --fail-on
    p = cli.build_parser()
    ns = p.parse_args(["stream", str(tmp_path), "--once", "--no-gpu", "--poll-interval", "0.05",
                       "--fail-on", "confirmed,definite"])
    assert ns.poll_interval == 0.05 and ns.no_gpu is True
    assert ns.fail_on == frozenset({"confirmed", "definite"})

    # Merge: suppressed findings do not trigger exit 1, --fail-on is honoured, duplicate shards flagged
    s_sup = {
        **s1,
        "findings": [{
            "kind": "oob-read", "tier": "confirmed", "kernel": "k", "message": "suppressed",
            "line": 1, "suppressed": True, "details": {"source": "gpu-validation"},
        }],
    }
    m_sup = merge_json_reports([s_sup, s2])
    assert m_sup["exit_code"] == 0, m_sup
    m_dup = merge_json_reports([s1, s1])
    assert m_dup["exit_code"] == 3 and any("duplicate shard" in n for n in m_dup["notes"]), m_dup
    s_sus = {
        **s1,
        "findings": [{
            "kind": "oob-read", "tier": "suspect", "kernel": "k", "message": "sus",
            "line": 1, "details": {"source": "sem"},
        }],
    }
    assert merge_json_reports([s_sus, s2], fail_on=frozenset({"confirmed", "definite"}))["exit_code"] == 0
    assert merge_json_reports([s_sus, s2], fail_on=frozenset({"suspect"}))["exit_code"] == 1


def test_a6_stream_propagates_status_tolerates_partial_meta_and_schema_v1(tmp_path: Path) -> None:
    """A6: stream tolerates half-written meta JSON, propagates Analysis.status tool failures (exit 4)
    and untrusted notes (exit 3), and emits findings-v1.json-compliant output."""
    import jsonschema

    from airlean.errors import RunStatus
    from airlean.paths import REPO
    from airlean.record.stream import _segment_closed

    schema = json.loads((REPO / "docs" / "schema" / "findings-v1.json").read_text())

    # Half-written meta line must not crash _segment_closed
    partial_dir = tmp_path / "partial_meta"
    partial_dir.mkdir()
    pseg = partial_dir / "seg-00.jsonl"
    _write_fake_segment(pseg, 1, closed=False)
    Path(str(pseg) + ".meta.jsonl").write_text('{"phase": "start"\n{"phase": "exit", "pid": 1}\n')
    assert _segment_closed(pseg, [pseg], 10.0, 0.0) is True

    # Segment with tool_failures in Analysis.status must exit 4 and preserve notes
    run_dir = tmp_path / "fail_run"
    run_dir.mkdir()
    seg = run_dir / "seg-00.jsonl"
    _write_fake_segment(seg, 1, closed=True)

    def _fail_runner(ds, _path, _opts):
        return Analysis(
            coverage=Coverage(launches=len(ds), full=0),
            status=RunStatus(tool_failures=["stage-b executable failed"]),
        )

    summary = analyze_stream(run_dir, once=True, runner=_fail_runner)
    assert summary.exit_code() == 4
    doc = summary.to_dict()
    jsonschema.validate(doc, schema)
    assert doc["exit_code"] == 4
    assert any("stage-b executable failed" in n for n in doc["notes"])


def test_merge_guards_before_dedup_so_invalid_confirmed_cannot_shadow_definite():
    """Guarding merged findings BEFORE deduplication ensures a forged/invalid CONFIRMED in one
    shard (demoted to SUSPECT) never drops a valid DEFINITE for the same key from another shard."""
    from collections import Counter

    from airlean.dispatch import DEFINITE
    from airlean.engine.shard import _merge_findings_dicts

    invalid_confirmed = {
        "kind": "oob-read", "tier": "confirmed", "kernel": "k", "line": 7,
        "thread": [[0, 0, 0], [0, 0, 0]], "message": "oob read",
        "details": {"source": "sem", "rule": "out-of-bounds", "offset": 4, "bytes": 4, "size": 4,
                    "alloc": "buffer(0)"},
    }
    valid_definite = {
        "kind": "oob-read", "tier": "definite", "kernel": "k", "line": 7,
        "thread": [[0, 0, 0], [0, 0, 0]], "message": "oob read",
        "details": {"source": "sem", "rule": "out-of-bounds", "offset": 4, "bytes": 4, "size": 4,
                    "alloc": "buffer(0)", "lean": "verified"},
    }
    no_chk: Counter[str] = Counter()
    merged = _merge_findings_dicts([invalid_confirmed, valid_definite], no_chk)
    assert len(merged) == 1
    assert merged[0]["tier"] == DEFINITE, merged
    assert no_chk, "expected invalid CONFIRMED to record a merge-guard demotion"
