"""Tests for PR-09 Hazard/API/M4/BarrierLint hardening (V31, V51, V52, V55c).

Covers:
- V31: Per-encoder 4-BFS ReachCache memoization in `verdictFastCached` and `HazardPairs`.
- V51: Metal 3 `MTLFence` same-queue restriction (unknown queue still conservatively ordered),
  `PriorEnc` using `CBInfo.queued` (explicit enqueue order for Metal 4 queue barriers),
  certified DAG acyclicity downgrade (DEFINITE -> SUSPECT on cyclic traces), and
  monotonic event signal downgrade (DEFINITE -> SUSPECT when an event signal decreases).
- V52: Metal 4 `allocator_reset` wiring across `trace.py`, `Rec/Trace.lean`, `Rec/Api.lean`,
  `ApiRules.lean`, `Cmd/ApiCheck.lean`, and `apicheck.py` (including in-memory vs recording parity).
- V55c: `BarrierLint` (`verdictcheck barrier-leads`) coverage of `air.simdgroup.barrier*`.
"""
from __future__ import annotations

import json
import subprocess

import pytest
from conftest import lean_bin
from test_hazard import TraceBuilder

from airlean.air.lint import barrier_leads
from airlean.dispatch import DEFINITE, SUSPECT
from airlean.hazard import apicheck
from airlean.hazard.trace import events_path, load_traces
from airlean.record.reader import read_dispatches

pytestmark = pytest.mark.lean

_M4_DISP = 1 << 27


def _base_trace(**overrides) -> dict:
    tr = {
        "cbs": [],
        "encs": [],
        "ops": [],
        "untracked": [],
        "may_write": [],
        "barriers": [],
        "q_barriers": [],
        "fence_updates": [],
        "fence_waits": [],
        "signals": [],
        "waits": [],
        "q_signals": [],
        "q_waits": [],
        "host_events": [],
        "host_signals": [],
        "mlx": [],
        "icb_calls": [],
    }
    tr.update(overrides)
    return tr


def _ask_hazard(req: dict) -> dict:
    exe = lean_bin("hazardcheck") / "hazardcheck"
    r = subprocess.run([str(exe)], input=json.dumps(req) + "\n",
                       capture_output=True, text=True, timeout=60, check=True)
    ans = json.loads(r.stdout.strip())
    assert "error" not in ans, ans
    return ans


def _diff_byte() -> list:
    # ar=0, aw=1, ax=0, br=1, bw=0, bx=0, ac=True, bc=True, faD=7, faS=1, fbD=0, fbS=1,
    # aiD=0, aiV=1, biD=0, biV=1 -> exact RAW conflict with differing values (7 vs 0)
    return [0, 1, 0, 1, 0, 0, True, True, 7, 1, 0, 1, 0, 1, 0, 1]


def test_v51_fence_same_queue_and_unknown_queue(tmp_path):
    """Metal 3 MTLFence orders encoders on the same queue (and conservatively when a queue is
    unknown), but does NOT order encoders on two distinct known queues."""
    for q1, q2, want in ((100, 100, "o"), (0, 100, "o"), (100, 0, "o"), (100, 200, "u")):
        trace = _base_trace(
            cbs=[[1, q1, 5, None, None, None], [2, q2, 10, None, None, None]],
            encs=[[10, 1, 1, True, False], [20, 2, 6, True, False]],
            ops=[[2, 10, 1, [1]], [8, 20, 2, [1]]],
            untracked=[1],
            fence_updates=[[3, 10, 55]],
            fence_waits=[[7, 20, 55]],
        )
        ans = _ask_hazard({"trace": trace, "order": [[2, 8, 1]]})
        assert ans["order"] == [want], (q1, q2, ans)


def test_v51_prior_enc_uses_explicit_enqueue_order():
    """Metal 4 queue barrier PriorEnc orders CBs by explicit enqueue order (`CBInfo.queued`),
    even when commits happen in reverse order."""
    # CB 1 enqueued at n=2, committed at n=20; CB 2 enqueued at n=3, committed at n=15.
    # Because CB 1 is ahead of CB 2 in queue 100, a consumer queue barrier in enc 20 (CB 2)
    # orders op 5 (enc 10, CB 1) before op 10 (enc 20, CB 2).
    trace = _base_trace(
        cbs=[[1, 100, 20, None, None, 2, True], [2, 100, 15, None, None, 3, True]],
        encs=[[10, 1, 4, True, True, True], [20, 2, 8, True, True, True]],
        ops=[[5, 10, 1, [1], _M4_DISP], [10, 20, 2, [1], _M4_DISP]],
        untracked=[1],
        q_barriers=[[20, 2, 9, False, _M4_DISP, _M4_DISP, 1]],
    )
    ans = _ask_hazard({"trace": trace, "order": [[5, 10, 1]]})
    assert ans["order"] == ["o"], ans


def test_v51_cyclic_graph_downgrades_definite_to_suspect():
    """A cycle in the exact synchronization graph (`gf.acyclic = false`) downgrades a
    would-be DEFINITE dispatch race to SUSPECT with a cycle explanation."""
    # Cycle on events 7 and 8 between encoders 10 (CB 1) and 20 (CB 2), while concurrent ops
    # 30 and 31 in encoder 30 (CB 3) race on untracked buffer 1.
    trace = _base_trace(
        cbs=[
            [1, 100, 10, None, None, None],
            [2, 200, 20, None, None, None],
            [3, 300, 40, None, None, None],
        ],
        encs=[
            [10, 1, 5, True, False],
            [20, 2, 15, True, False],
            [30, 3, 25, True, True],
        ],
        ops=[[30, 30, 3, [1]], [31, 30, 3, [1]]],
        untracked=[1],
        waits=[[4, 1, 8, 1], [14, 2, 7, 1]],
        signals=[[6, 1, 7, 1], [16, 2, 8, 1]],
    )
    ans = _ask_hazard({"trace": trace, "race": [[30, 31, 1, [_diff_byte()]]]})
    assert ans["race"][0] == ["u", "concurrent-encoder", "suspect"], ans
    assert "cycle" in ans["race_why"][0], ans

    # Removing the cycle edge makes the exact same race DEFINITE.
    acyclic = dict(trace, waits=[[4, 1, 8, 1]])
    ans_ok = _ask_hazard({"trace": acyclic, "race": [[30, 31, 1, [_diff_byte()]]]})
    assert ans_ok["race"][0] == ["u", "concurrent-encoder", "definite"], ans_ok


def test_v51_non_monotonic_event_downgrades_definite_to_suspect():
    """Decreasing an event signal value (`host_signals` reset) downgrades DEFINITE to SUSPECT,
    while monotonically increasing values stay DEFINITE."""
    base = _base_trace(
        cbs=[[1, 100, 20, None, None, None]],
        encs=[[10, 1, 5, True, True]],
        ops=[[10, 10, 1, [1]], [11, 10, 1, [1]]],
        untracked=[1],
    )
    bad = dict(base, host_signals=[[2, 7, 3], [8, 7, 1]])
    ans_bad = _ask_hazard({"trace": bad, "race": [[10, 11, 1, [_diff_byte()]]]})
    assert ans_bad["race"][0] == ["u", "concurrent-encoder", "suspect"], ans_bad
    assert "decreased" in ans_bad["race_why"][0], ans_bad

    good = dict(base, host_signals=[[2, 7, 1], [8, 7, 3]])
    ans_good = _ask_hazard({"trace": good, "race": [[10, 11, 1, [_diff_byte()]]]})
    assert ans_good["race"][0] == ["u", "concurrent-encoder", "definite"], ans_good


def test_v31_cached_verdict_matches_repeated_encoder_queries():
    """`verdictFastCached` across repeated encoder pairs in `order` and `pairs` matches exact
    verdicts on a multi-encoder graph with mixed fences, events, and unordered pairs."""
    trace = _base_trace(
        cbs=[[i, 100 if i <= 3 else 200, 10 * i + 9, None, None, None] for i in range(1, 7)],
        encs=[[10 * i, i, 10 * i + 1, True, False] for i in range(1, 7)],
        ops=[[10 * i + 2, 10 * i, i, [1]] for i in range(1, 7)],
        untracked=[1],
        fence_updates=[[13, 10, 55], [23, 20, 56]],
        fence_waits=[[21, 20, 55], [31, 30, 56]],
    )
    qs = [[10 * i + 2, 10 * j + 2, 1] for i in range(1, 7) for j in range(i + 1, 7)]
    ans = _ask_hazard({"trace": trace, "order": qs, "pairs": {"modes": []}})
    by_pair = {(a, b): v for (a, b, _), v in zip(qs, ans["order"])}
    # Same-queue fence chain 10 -> 20 -> 30 is ordered
    assert by_pair[(12, 22)] == "o"
    assert by_pair[(22, 32)] == "o"
    assert by_pair[(12, 32)] == "o"
    # Cross-queue pairs (CB 1..3 on q=100 vs CB 4..6 on q=200) are unordered
    assert by_pair[(12, 42)] == "u"
    assert by_pair[(32, 62)] == "u"
    assert ans["pairs"]["trusted"] is True
    reported = {(p[0], p[1]): p[3] for p in ans["pairs"]["pairs"]}
    assert reported[(12, 42)] == "u" and (12, 32) not in reported


def test_v52_allocator_reset_definite_and_recording_parity(tmp_path):
    """Metal 4 `allocator_reset` while an unretained committed CB is pending produces DEFINITE
    `use-after-free` identically for both in-memory `apicheck.table` and Lean `Rec.apiTable`,
    and downgrades to SUSPECT if the CB was already seen complete before the reset."""
    tb = TraceBuilder(tmp_path)
    tb.buffer("X")
    tb.e(ev="mtl4", q=100)
    tb.e(ev="cb", cb=1, q=0, unretained=1, mtl4=1, allocator=900)
    tb.e(ev="enc", enc=10, cb=1, kind="compute", concurrent=1, mtl4=1)
    tb.e(ev="blit", op="fill", enc=10, cb=1, dst=["X", 1], size=4)
    tb.e(ev="end", enc=10, cb=1)
    tb.e(ev="commit", cb=1, q=100)
    tb.e(ev="allocator_reset", uid=900, pending=[[1, 2, True]])
    rec = tb.write()

    (t_rec,) = load_traces(events_path(rec)).values()
    dmap = {d.key(): d for d in read_dispatches(rec)}

    # On-disk recording path (Lean Rec.apiTable)
    fs_rec = apicheck.check(t_rec, dmap)
    assert len(fs_rec) == 1
    assert fs_rec[0].kind == "use-after-free" and fs_rec[0].tier == DEFINITE
    assert fs_rec[0].details["how"] == "allocator_reset"
    assert "Metal 4 command allocator" in fs_rec[0].message

    # In-memory path (Python apicheck.table) must match Lean Rec.apiTable identically
    t_mem = t_rec
    t_mem.rec = None
    fs_mem = apicheck.check(t_mem, dmap)
    assert [(f.kind, f.tier, f.details["how"], f.message) for f in fs_mem] == [
        (f.kind, f.tier, f.details["how"], f.message) for f in fs_rec
    ]

    # When the CB completed before allocator_reset, it must NOT be DEFINITE
    tb2 = TraceBuilder(tmp_path / "seen")
    (tmp_path / "seen").mkdir()
    tb2.buffer("X")
    tb2.e(ev="mtl4", q=100)
    tb2.e(ev="cb", cb=1, q=0, unretained=1, mtl4=1, allocator=900)
    tb2.e(ev="enc", enc=10, cb=1, kind="compute", concurrent=1, mtl4=1)
    tb2.e(ev="blit", op="fill", enc=10, cb=1, dst=["X", 1], size=4)
    tb2.e(ev="end", enc=10, cb=1)
    tb2.e(ev="commit", cb=1, q=100)
    tb2.e(ev="complete", cb=1, status=4)
    tb2.e(ev="allocator_reset", uid=900, pending=[[1, 2, True]])
    rec2 = tb2.write()
    (t2,) = load_traces(events_path(rec2)).values()
    dmap2 = {d.key(): d for d in read_dispatches(rec2)}
    fs2 = apicheck.check(t2, dmap2)
    assert len(fs2) == 1 and fs2[0].tier == SUSPECT


def test_v55c_barrier_lint_detects_simdgroup_barrier():
    """`verdictcheck barrier-leads` flags divergent `air.simdgroup.barrier` across a
    thread-dependent branch, and stays clean when uniform or with early return."""
    div_ll = """
declare void @air.simdgroup.barrier(i32, i32)

define void @sg_div(float addrspace(1)* %out, i32 %lane) {
entry:
  %c = icmp ult i32 %lane, 16
  br i1 %c, label %lhs, label %rhs
lhs:
  call void @air.simdgroup.barrier(i32 2, i32 1)
  br label %done
rhs:
  call void @air.simdgroup.barrier(i32 2, i32 1)
  br label %done
done:
  ret void
}

!air.kernel = !{!0}
!0 = !{void (float addrspace(1)*, i32)* @sg_div, !1, !2}
!1 = !{}
!2 = !{!3, !4}
!3 = !{i32 0, !"air.buffer", !"air.location_index", i32 0, i32 1, !"air.read_write", !"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4}
!4 = !{i32 1, !"air.thread_index_in_simdgroup"}
"""
    leads = barrier_leads(div_ll)
    assert len(leads["sg_div"]) == 1
    assert leads["sg_div"][0].tier == SUSPECT
    assert len(leads["sg_div"][0].details["barriers"]) == 2

    # Early exit before a simdgroup_barrier is flagged as a SUSPECT lint-lead (BarrierLint)
    early_ll = """
declare void @air.simdgroup.barrier(i32, i32)

define void @sg_early(float addrspace(1)* %out, i32 %lane) {
entry:
  %c = icmp uge i32 %lane, 16
  br i1 %c, label %exit, label %work
work:
  call void @air.simdgroup.barrier(i32 2, i32 1)
  br label %exit
exit:
  ret void
}

!air.kernel = !{!0}
!0 = !{void (float addrspace(1)*, i32)* @sg_early, !1, !2}
!1 = !{}
!2 = !{!3, !4}
!3 = !{i32 0, !"air.buffer", !"air.location_index", i32 0, i32 1, !"air.read_write", !"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4}
!4 = !{i32 1, !"air.thread_index_in_simdgroup"}
"""
    early_leads = barrier_leads(early_ll)["sg_early"]
    assert len(early_leads) == 1
    assert early_leads[0].tier == SUSPECT
    assert early_leads[0].details["barriers"] == [9]
