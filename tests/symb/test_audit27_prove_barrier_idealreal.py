"""Wave 4.5A / Audit-27 tests for `airlean prove`:
- P0-6: Barrier `mem_flags` enforcement in `Prove/Exec.lean` & `Prove/Run.lean`
  (`mem_none` / wrong-space barrier catches race; matching `mem_threadgroup` / `mem_device` proves).
- P0-8c: `alias VIEW = BASE + BYTE_OFFSET` backing in `Prove/Launch.lean`
  (overlapping aliases catch intra-TG and cross-TG races; disjoint offset aliases prove).
- T1-1: O(N log N) `SweepDisjoint.allDisjointSweep` cross-TG fast-path in `Prove/Launch.lean`.
- T1-6: Opt-in `--equiv-tier ideal-real` via `PrecisionGate` + `RealBridge` in `Cmd/ProveCheck.lean`,
  `airlean/checks/prove.py`, and `airlean/cli/parser.py`.
"""
from __future__ import annotations

from pathlib import Path

import pytest

from airlean.checks import prove
from airlean.cli.parser import build_parser
from airlean.errors import UsageError

pytestmark = [pytest.mark.lean]


def _tg_barrier_ll(mem_flags: int) -> str:
    """Threadgroup-memory exchange kernel: thread t writes tg[t] = a[t], waits at
    air.wg.barrier(mem_flags, 1), then reads tg[(t + 1) & 3] into out[t]."""
    return f"""
declare void @air.wg.barrier(i32, i32)

define void @tg_exchange(i32 addrspace(1)* %a, i32 addrspace(1)* %out, i32 addrspace(3)* %tg, i32 %lid) {{
entry:
  %idx = zext i32 %lid to i64
  %ap = getelementptr inbounds i32, i32 addrspace(1)* %a, i64 %idx
  %v = load i32, i32 addrspace(1)* %ap, align 4
  %tgp = getelementptr inbounds i32, i32 addrspace(3)* %tg, i64 %idx
  store i32 %v, i32 addrspace(3)* %tgp, align 4
  call void @air.wg.barrier(i32 {mem_flags}, i32 1)
  %nxt1 = add i32 %lid, 1
  %nxt = and i32 %nxt1, 3
  %nxt64 = zext i32 %nxt to i64
  %tgr = getelementptr inbounds i32, i32 addrspace(3)* %tg, i64 %nxt64
  %rv = load i32, i32 addrspace(3)* %tgr, align 4
  %op = getelementptr inbounds i32, i32 addrspace(1)* %out, i64 %idx
  store i32 %rv, i32 addrspace(1)* %op, align 4
  ret void
}}

!air.kernel = !{{!0}}
!0 = !{{void (i32 addrspace(1)*, i32 addrspace(1)*, i32 addrspace(3)*, i32)* @tg_exchange, !1, !2}}
!1 = !{{}}
!2 = !{{!3, !4, !5, !6}}
!3 = !{{i32 0, !"air.buffer", !"air.location_index", i32 0, i32 1, !"air.read", !"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4}}
!4 = !{{i32 1, !"air.buffer", !"air.location_index", i32 1, i32 1, !"air.write", !"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4}}
!5 = !{{i32 2, !"air.threadgroup", !"air.location_index", i32 0, i32 1, !"air.read_write", !"air.address_space", i32 3, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4}}
!6 = !{{i32 3, !"air.thread_index_in_threadgroup"}}
"""


def _dev_barrier_ll(mem_flags: int) -> str:
    """Device-memory exchange kernel: thread t writes scratch[t] = a[t], waits at
    air.wg.barrier(mem_flags, 1), then reads scratch[(t + 1) & 3] into out[t]."""
    return f"""
declare void @air.wg.barrier(i32, i32)

define void @dev_exchange(i32 addrspace(1)* %a, i32 addrspace(1)* %scratch, i32 addrspace(1)* %out, i32 %lid) {{
entry:
  %idx = zext i32 %lid to i64
  %ap = getelementptr inbounds i32, i32 addrspace(1)* %a, i64 %idx
  %v = load i32, i32 addrspace(1)* %ap, align 4
  %sp = getelementptr inbounds i32, i32 addrspace(1)* %scratch, i64 %idx
  store i32 %v, i32 addrspace(1)* %sp, align 4
  call void @air.wg.barrier(i32 {mem_flags}, i32 1)
  %nxt1 = add i32 %lid, 1
  %nxt = and i32 %nxt1, 3
  %nxt64 = zext i32 %nxt to i64
  %sr = getelementptr inbounds i32, i32 addrspace(1)* %scratch, i64 %nxt64
  %rv = load i32, i32 addrspace(1)* %sr, align 4
  %op = getelementptr inbounds i32, i32 addrspace(1)* %out, i64 %idx
  store i32 %rv, i32 addrspace(1)* %op, align 4
  ret void
}}

!air.kernel = !{{!0}}
!0 = !{{void (i32 addrspace(1)*, i32 addrspace(1)*, i32 addrspace(1)*, i32)* @dev_exchange, !1, !2}}
!1 = !{{}}
!2 = !{{!3, !4, !5, !6}}
!3 = !{{i32 0, !"air.buffer", !"air.location_index", i32 0, i32 1, !"air.read", !"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4}}
!4 = !{{i32 1, !"air.buffer", !"air.location_index", i32 1, i32 1, !"air.read_write", !"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4}}
!5 = !{{i32 2, !"air.buffer", !"air.location_index", i32 2, i32 1, !"air.write", !"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4}}
!6 = !{{i32 3, !"air.thread_index_in_threadgroup"}}
"""


ALIAS_INTRA_TG_LL = """
define void @alias_rw(i32 addrspace(1)* %base, i32 addrspace(1)* %view, i32 %gid) {
entry:
  %idx = zext i32 %gid to i64
  %nxt1 = add i32 %gid, 1
  %nxt = and i32 %nxt1, 3
  %nxt64 = zext i32 %nxt to i64
  %vp = getelementptr inbounds i32, i32 addrspace(1)* %view, i64 %nxt64
  %val = load i32, i32 addrspace(1)* %vp, align 4
  %val1 = add i32 %val, 1
  %bp = getelementptr inbounds i32, i32 addrspace(1)* %base, i64 %idx
  store i32 %val1, i32 addrspace(1)* %bp, align 4
  ret void
}

!air.kernel = !{!0}
!0 = !{void (i32 addrspace(1)*, i32 addrspace(1)*, i32)* @alias_rw, !1, !2}
!1 = !{}
!2 = !{!3, !4, !5}
!3 = !{i32 0, !"air.buffer", !"air.location_index", i32 0, i32 1, !"air.read_write", !"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4}
!4 = !{i32 1, !"air.buffer", !"air.location_index", i32 1, i32 1, !"air.read", !"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4}
!5 = !{i32 2, !"air.thread_position_in_grid"}
"""


ALIAS_CROSS_TG_LL = """
declare void @air.wg.barrier(i32, i32)

define void @alias_cross_tg(i32 addrspace(1)* %base, i32 addrspace(1)* %view, i32 addrspace(3)* %tg, i32 %tgid, i32 %lid) {
entry:
  %l64 = zext i32 %lid to i64
  %tgp = getelementptr inbounds i32, i32 addrspace(3)* %tg, i64 %l64
  store i32 %lid, i32 addrspace(3)* %tgp, align 4
  call void @air.wg.barrier(i32 2, i32 1)
  %is0 = icmp eq i32 %tgid, 0
  br i1 %is0, label %write_base, label %write_view

write_base:
  %bp = getelementptr inbounds i32, i32 addrspace(1)* %base, i64 %l64
  store i32 10, i32 addrspace(1)* %bp, align 4
  ret void

write_view:
  %vp = getelementptr inbounds i32, i32 addrspace(1)* %view, i64 %l64
  store i32 20, i32 addrspace(1)* %vp, align 4
  ret void
}

!air.kernel = !{!0}
!0 = !{void (i32 addrspace(1)*, i32 addrspace(1)*, i32 addrspace(3)*, i32, i32)* @alias_cross_tg, !1, !2}
!1 = !{}
!2 = !{!3, !4, !5, !6, !7}
!3 = !{i32 0, !"air.buffer", !"air.location_index", i32 0, i32 1, !"air.read_write", !"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4}
!4 = !{i32 1, !"air.buffer", !"air.location_index", i32 1, i32 1, !"air.read_write", !"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4}
!5 = !{i32 2, !"air.threadgroup", !"air.location_index", i32 0, i32 1, !"air.read_write", !"air.address_space", i32 3, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4}
!6 = !{i32 3, !"air.threadgroup_position_in_grid"}
!7 = !{i32 4, !"air.thread_index_in_threadgroup"}
"""


SWEEP_MULTI_TG_LL = """
declare void @air.wg.barrier(i32, i32)

define void @multi_tg_copy(i32 addrspace(1)* %a, i32 addrspace(1)* %out, i32 addrspace(3)* %tg, i32 %gid, i32 %lid) {
entry:
  %g64 = zext i32 %gid to i64
  %l64 = zext i32 %lid to i64
  %ap = getelementptr inbounds i32, i32 addrspace(1)* %a, i64 %g64
  %v = load i32, i32 addrspace(1)* %ap, align 4
  %tgp = getelementptr inbounds i32, i32 addrspace(3)* %tg, i64 %l64
  store i32 %v, i32 addrspace(3)* %tgp, align 4
  call void @air.wg.barrier(i32 2, i32 1)
  %rv = load i32, i32 addrspace(3)* %tgp, align 4
  %op = getelementptr inbounds i32, i32 addrspace(1)* %out, i64 %g64
  store i32 %rv, i32 addrspace(1)* %op, align 4
  ret void
}

!air.kernel = !{!0}
!0 = !{void (i32 addrspace(1)*, i32 addrspace(1)*, i32 addrspace(3)*, i32, i32)* @multi_tg_copy, !1, !2}
!1 = !{}
!2 = !{!3, !4, !5, !6, !7}
!3 = !{i32 0, !"air.buffer", !"air.location_index", i32 0, i32 1, !"air.read", !"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4}
!4 = !{i32 1, !"air.buffer", !"air.location_index", i32 1, i32 1, !"air.write", !"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4}
!5 = !{i32 2, !"air.threadgroup", !"air.location_index", i32 0, i32 1, !"air.read_write", !"air.address_space", i32 3, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4}
!6 = !{i32 3, !"air.thread_position_in_grid"}
!7 = !{i32 4, !"air.thread_index_in_threadgroup"}
"""


FLOAT_ASSOC_LEFT_LL = """
define void @sum3_left(float addrspace(1)* %a, float addrspace(1)* %b, float addrspace(1)* %c, float addrspace(1)* %out, i32 %gid) {
entry:
  %idx = zext i32 %gid to i64
  %ap = getelementptr inbounds float, float addrspace(1)* %a, i64 %idx
  %bp = getelementptr inbounds float, float addrspace(1)* %b, i64 %idx
  %cp = getelementptr inbounds float, float addrspace(1)* %c, i64 %idx
  %va = load float, float addrspace(1)* %ap, align 4
  %vb = load float, float addrspace(1)* %bp, align 4
  %vc = load float, float addrspace(1)* %cp, align 4
  %ab = fadd float %va, %vb
  %res = fadd float %ab, %vc
  %op = getelementptr inbounds float, float addrspace(1)* %out, i64 %idx
  store float %res, float addrspace(1)* %op, align 4
  ret void
}

!air.kernel = !{!0}
!0 = !{void (float addrspace(1)*, float addrspace(1)*, float addrspace(1)*, float addrspace(1)*, i32)* @sum3_left, !1, !2}
!1 = !{}
!2 = !{!3, !4, !5, !6, !7}
!3 = !{i32 0, !"air.buffer", !"air.location_index", i32 0, i32 1, !"air.read", !"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4}
!4 = !{i32 1, !"air.buffer", !"air.location_index", i32 1, i32 1, !"air.read", !"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4}
!5 = !{i32 2, !"air.buffer", !"air.location_index", i32 2, i32 1, !"air.read", !"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4}
!6 = !{i32 3, !"air.buffer", !"air.location_index", i32 3, i32 1, !"air.write", !"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4}
!7 = !{i32 4, !"air.thread_position_in_grid"}
"""


FLOAT_ASSOC_RIGHT_LL = """
define void @sum3_right(float addrspace(1)* %a, float addrspace(1)* %b, float addrspace(1)* %c, float addrspace(1)* %out, i32 %gid) {
entry:
  %idx = zext i32 %gid to i64
  %ap = getelementptr inbounds float, float addrspace(1)* %a, i64 %idx
  %bp = getelementptr inbounds float, float addrspace(1)* %b, i64 %idx
  %cp = getelementptr inbounds float, float addrspace(1)* %c, i64 %idx
  %va = load float, float addrspace(1)* %ap, align 4
  %vb = load float, float addrspace(1)* %bp, align 4
  %vc = load float, float addrspace(1)* %cp, align 4
  %bc = fadd float %vb, %vc
  %res = fadd float %va, %bc
  %op = getelementptr inbounds float, float addrspace(1)* %out, i64 %idx
  store float %res, float addrspace(1)* %op, align 4
  ret void
}

!air.kernel = !{!0}
!0 = !{void (float addrspace(1)*, float addrspace(1)*, float addrspace(1)*, float addrspace(1)*, i32)* @sum3_right, !1, !2}
!1 = !{}
!2 = !{!3, !4, !5, !6, !7}
!3 = !{i32 0, !"air.buffer", !"air.location_index", i32 0, i32 1, !"air.read", !"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4}
!4 = !{i32 1, !"air.buffer", !"air.location_index", i32 1, i32 1, !"air.read", !"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4}
!5 = !{i32 2, !"air.buffer", !"air.location_index", i32 2, i32 1, !"air.read", !"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4}
!6 = !{i32 3, !"air.buffer", !"air.location_index", i32 3, i32 1, !"air.write", !"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4}
!7 = !{i32 4, !"air.thread_position_in_grid"}
"""


FLOAT_BUGGY_2C_LL = """
define void @sum3_buggy(float addrspace(1)* %a, float addrspace(1)* %b, float addrspace(1)* %c, float addrspace(1)* %out, i32 %gid) {
entry:
  %idx = zext i32 %gid to i64
  %ap = getelementptr inbounds float, float addrspace(1)* %a, i64 %idx
  %bp = getelementptr inbounds float, float addrspace(1)* %b, i64 %idx
  %cp = getelementptr inbounds float, float addrspace(1)* %c, i64 %idx
  %va = load float, float addrspace(1)* %ap, align 4
  %vb = load float, float addrspace(1)* %bp, align 4
  %vc = load float, float addrspace(1)* %cp, align 4
  %ab = fadd float %va, %vb
  %c2 = fmul float %vc, 2.000000e+00
  %res = fadd float %ab, %c2
  %op = getelementptr inbounds float, float addrspace(1)* %out, i64 %idx
  store float %res, float addrspace(1)* %op, align 4
  ret void
}

!air.kernel = !{!0}
!0 = !{void (float addrspace(1)*, float addrspace(1)*, float addrspace(1)*, float addrspace(1)*, i32)* @sum3_buggy, !1, !2}
!1 = !{}
!2 = !{!3, !4, !5, !6, !7}
!3 = !{i32 0, !"air.buffer", !"air.location_index", i32 0, i32 1, !"air.read", !"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4}
!4 = !{i32 1, !"air.buffer", !"air.location_index", i32 1, i32 1, !"air.read", !"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4}
!5 = !{i32 2, !"air.buffer", !"air.location_index", i32 2, i32 1, !"air.read", !"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4}
!6 = !{i32 3, !"air.buffer", !"air.location_index", i32 3, i32 1, !"air.write", !"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4}
!7 = !{i32 4, !"air.thread_position_in_grid"}
"""


FLOAT_NARROW_LOOP_LL = """
define void @narrow_loop(float addrspace(1)* %a, float addrspace(1)* %b, float addrspace(1)* %c, float addrspace(1)* %out, i32 %gid) {
entry:
  %idx = zext i32 %gid to i64
  %ap = getelementptr inbounds float, float addrspace(1)* %a, i64 %idx
  %va = load float, float addrspace(1)* %ap, align 4
  br label %loop

loop:
  %i = phi i32 [ 0, %entry ], [ %inext, %loop ]
  %acc = phi float [ 0.000000e+00, %entry ], [ %acc_ext, %loop ]
  %sum = fadd float %acc, %va
  %narrow = fptrunc float %sum to half
  %acc_ext = fpext half %narrow to float
  %inext = add i32 %i, 1
  %cond = icmp ult i32 %inext, 2
  br i1 %cond, label %loop, label %exit

exit:
  %op = getelementptr inbounds float, float addrspace(1)* %out, i64 %idx
  store float %acc_ext, float addrspace(1)* %op, align 4
  ret void
}

!air.kernel = !{!0}
!0 = !{void (float addrspace(1)*, float addrspace(1)*, float addrspace(1)*, float addrspace(1)*, i32)* @narrow_loop, !1, !2}
!1 = !{}
!2 = !{!3, !4, !5, !6, !7}
!3 = !{i32 0, !"air.buffer", !"air.location_index", i32 0, i32 1, !"air.read", !"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4}
!4 = !{i32 1, !"air.buffer", !"air.location_index", i32 1, i32 1, !"air.read", !"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4}
!5 = !{i32 2, !"air.buffer", !"air.location_index", i32 2, i32 1, !"air.read", !"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4}
!6 = !{i32 3, !"air.buffer", !"air.location_index", i32 3, i32 1, !"air.write", !"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4}
!7 = !{i32 4, !"air.thread_position_in_grid"}
"""


@pytest.fixture(scope="module", autouse=True)
def built():
    prove.require()


def _write(tmp_path: Path, name: str, text: str) -> Path:
    p = tmp_path / name
    p.write_text(text)
    return p


# ---------------------------------------------------------------------------
# 1. P0-6: Prove barrier mem_flags enforcement
# ---------------------------------------------------------------------------

def test_p0_6_barrier_mem_none_caught_vs_mem_threadgroup_proved(tmp_path: Path):
    """threadgroup_barrier(mem_flags::mem_none) and wrong-space mem_device on threadgroup memory
    MUST NOT return 'proved' (caught as race); mem_flags::mem_threadgroup IS proved."""
    ll_none = _write(tmp_path, "tg_none.ll", _tg_barrier_ll(0))
    ll_dev = _write(tmp_path, "tg_dev.ll", _tg_barrier_ll(1))
    ll_tg = _write(tmp_path, "tg_ok.ll", _tg_barrier_ll(2))

    spec = (
        prove.SpecBuilder("tg_exchange")
        .grid(4)
        .threadgroup(4)
        .buf("a", 0, "u32", 4)
        .buf("out", 1, "u32", 4)
        .tgmem(0, 16)
        .ensure("for i in 0..4: out[i] == a[(i + 1) & 3]")
    )

    r_none = spec.prove(ll_none, samples=4, use_cache=False)
    assert r_none["status"] != "proved", f"mem_none barrier must not prove: {r_none}"
    assert "race" in r_none.get("reason", "").lower() or "race" in r_none.get("symbolic", "").lower()

    r_dev = spec.prove(ll_dev, samples=4, use_cache=False)
    assert r_dev["status"] != "proved", f"mem_device barrier on tgmem must not prove: {r_dev}"
    assert "race" in r_dev.get("reason", "").lower() or "race" in r_dev.get("symbolic", "").lower()

    r_tg = spec.prove(ll_tg, samples=4, use_cache=False)
    assert r_tg["status"] == "proved", f"mem_threadgroup barrier should prove: {r_tg}"


def test_p0_6_barrier_wrong_space_mem_threadgroup_on_device_caught(tmp_path: Path):
    """mem_threadgroup barrier on device-memory exchange MUST NOT prove; mem_device IS proved."""
    ll_tg_only = _write(tmp_path, "dev_tg_only.ll", _dev_barrier_ll(2))
    ll_dev_ok = _write(tmp_path, "dev_ok.ll", _dev_barrier_ll(1))

    spec = (
        prove.SpecBuilder("dev_exchange")
        .grid(4)
        .threadgroup(4)
        .buf("a", 0, "u32", 4)
        .buf("scratch", 1, "u32", 4)
        .buf("out", 2, "u32", 4)
        .ensure("for i in 0..4: out[i] == a[(i + 1) & 3]")
    )

    r_bad = spec.prove(ll_tg_only, samples=4, use_cache=False)
    assert r_bad["status"] != "proved", f"mem_threadgroup on device memory must not prove: {r_bad}"
    assert "race" in r_bad.get("reason", "").lower() or "race" in r_bad.get("symbolic", "").lower()

    r_ok = spec.prove(ll_dev_ok, samples=4, use_cache=False)
    assert r_ok["status"] == "proved", f"mem_device on device memory should prove: {r_ok}"


# ---------------------------------------------------------------------------
# 2. P0-8c: Prove/Launch alias backing
# ---------------------------------------------------------------------------

def test_p0_8c_alias_intra_tg_race_vs_disjoint_offset_proved(tmp_path: Path):
    """Overlapping `alias view = base + 0` catches intra-TG cross-binding race;
    disjoint `alias view = base + 16` stays proved."""
    ll = _write(tmp_path, "alias_rw.ll", ALIAS_INTRA_TG_LL)

    spec_overlap = (
        prove.SpecBuilder("alias_rw")
        .grid(4)
        .threadgroup(4)
        .buf("base", 0, "u32", 8)
        .buf("view", 1, "u32", 4)
        .alias("view", "base", 0)
        .ensure("for i in 0..4: base[i] == old(base[(i + 1) & 3]) + 1")
    )
    r_overlap = spec_overlap.prove(ll, samples=4, use_cache=False)
    assert r_overlap["status"] != "proved", f"overlapping alias must catch race: {r_overlap}"
    assert "race" in r_overlap.get("reason", "").lower() or "race" in r_overlap.get("symbolic", "").lower()

    spec_disjoint = (
        prove.SpecBuilder("alias_rw")
        .grid(4)
        .threadgroup(4)
        .buf("base", 0, "u32", 8)
        .buf("view", 1, "u32", 4)
        .alias("view", "base", 16)
        .ensure("for i in 0..4: base[i] == old(base[4 + ((i + 1) & 3)]) + 1")
    )
    r_disjoint = spec_disjoint.prove(ll, samples=4, use_cache=False)
    assert r_disjoint["status"] == "proved", f"disjoint offset alias should prove: {r_disjoint}"
    assert "A-PROVE-DISJOINT-BUFS" not in r_disjoint.get("assumptions", [])


def test_p0_8c_alias_cross_tg_race_vs_disjoint_proved(tmp_path: Path):
    """Cross-TG race across aliased `[[buffer(0)]]` and `[[buffer(1)]]` is caught at offset 0
    and proved at disjoint offset 16."""
    ll = _write(tmp_path, "alias_cross_tg.ll", ALIAS_CROSS_TG_LL)

    spec_overlap = (
        prove.SpecBuilder("alias_cross_tg")
        .grid(8)
        .threadgroup(4)
        .buf("base", 0, "u32", 8)
        .buf("view", 1, "u32", 4)
        .tgmem(0, 16)
        .alias("view", "base", 0)
        .ensure("for i in 0..4: base[i] == 20")
    )
    r_overlap = spec_overlap.prove(ll, samples=4, use_cache=False)
    assert r_overlap["status"] != "proved", f"cross-TG overlapping alias must catch race: {r_overlap}"
    assert "race" in r_overlap.get("reason", "").lower() or "race" in r_overlap.get("symbolic", "").lower()

    spec_disjoint = (
        prove.SpecBuilder("alias_cross_tg")
        .grid(8)
        .threadgroup(4)
        .buf("base", 0, "u32", 8)
        .buf("view", 1, "u32", 4)
        .tgmem(0, 16)
        .alias("view", "base", 16)
        .ensure("for i in 0..4: base[i] == 10")
        .ensure("for i in 4..8: base[i] == 20")
    )
    r_disjoint = spec_disjoint.prove(ll, samples=4, use_cache=False)
    assert r_disjoint["status"] == "proved", f"cross-TG disjoint alias should prove: {r_disjoint}"


# ---------------------------------------------------------------------------
# 3. T1-1: SweepDisjoint fast-path across multi-threadgroup launch
# ---------------------------------------------------------------------------

def test_t1_1_sweep_disjoint_multi_tg_proved(tmp_path: Path):
    """Multi-threadgroup disjoint device accesses prove cleanly via SweepDisjoint fast-path."""
    ll = _write(tmp_path, "multi_tg_copy.ll", SWEEP_MULTI_TG_LL)
    spec = (
        prove.SpecBuilder("multi_tg_copy")
        .grid(16)
        .threadgroup(4)
        .buf("a", 0, "u32", 16)
        .buf("out", 1, "u32", 16)
        .tgmem(0, 16)
        .ensure("for i in 0..16: out[i] == a[i]")
    )
    r = spec.prove(ll, samples=4, use_cache=False)
    assert r["status"] == "proved", f"disjoint multi-TG copy should prove: {r}"


# ---------------------------------------------------------------------------
# 4. T1-6: Opt-in --equiv-tier ideal-real via RealBridge + PrecisionGate
# ---------------------------------------------------------------------------

def test_t1_6_equiv_tier_ideal_real_reassoc_proved_and_bit_exact_unchanged(tmp_path: Path):
    """`(a + b) + c == a + (b + c)`:
    - default `bit-exact` does NOT prove it (float non-associativity),
    - opt-in `ideal-real` proves it, emits `equiv_tier == 'ideal-real'` and `'A-IDEAL-REAL'`."""
    ll1 = _write(tmp_path, "sum3_left.ll", FLOAT_ASSOC_LEFT_LL)
    ll2 = _write(tmp_path, "sum3_right.ll", FLOAT_ASSOC_RIGHT_LL)
    spec = (
        prove.SpecBuilder("sum3_left")
        .grid(4)
        .threadgroup(4)
        .buf("a", 0, "f32", 4)
        .buf("b", 1, "f32", 4)
        .buf("c", 2, "f32", 4)
        .buf("out", 3, "f32", 4)
    )

    r_bit = spec.prove_equiv(ll1, ll2, kernel2="sum3_right", samples=8, use_cache=False)
    assert r_bit["status"] != "proved", f"bit-exact must not prove reassociated floats: {r_bit}"

    r_real = spec.prove_equiv(
        ll1, ll2, kernel2="sum3_right", equiv_tier="ideal-real", samples=8, use_cache=False
    )
    assert r_real["status"] == "proved", f"ideal-real should prove reassociated floats: {r_real}"
    assert r_real["equiv_tier"] == "ideal-real"
    assert "A-IDEAL-REAL" in r_real.get("assumptions", [])
    assert r_real.get("mode") == "ideal-real"
    assert r_real.get("ideal_real_elements") == 4


def test_t1_6_equiv_tier_ideal_real_refutes_buggy_2c(tmp_path: Path):
    """`(a + b) + c` vs `(a + b) + 2*c` is refuted by Schwartz-Zippel under `--equiv-tier ideal-real`."""
    ll1 = _write(tmp_path, "sum3_left.ll", FLOAT_ASSOC_LEFT_LL)
    ll_bug = _write(tmp_path, "sum3_buggy.ll", FLOAT_BUGGY_2C_LL)
    spec = (
        prove.SpecBuilder("sum3_left")
        .grid(4)
        .threadgroup(4)
        .buf("a", 0, "f32", 4)
        .buf("b", 1, "f32", 4)
        .buf("c", 2, "f32", 4)
        .buf("out", 3, "f32", 4)
    )

    r = spec.prove_equiv(
        ll1, ll_bug, kernel2="sum3_buggy", equiv_tier="ideal-real", samples=4, use_cache=False
    )
    assert r["status"] == "refuted", f"buggy 2*c must be refuted in ideal-real: {r}"
    assert r["equiv_tier"] == "ideal-real"
    assert "A-IDEAL-REAL" in r.get("assumptions", [])
    cex = r.get("counterexample", {})
    assert cex.get("kind") == "ideal-real-mismatch"
    assert cex.get("origin") == "schwartz-zippel"
    rendered = prove.render(ll1, "spec", r)
    assert "ideal-real algebraic mismatch" in rendered


def test_t1_6_equiv_tier_ideal_real_precision_gate_fails_closed(tmp_path: Path):
    """A kernel with a loop-carried `fptrunc float -> half` fails PrecisionGate closed (`unknown`)."""
    ll1 = _write(tmp_path, "sum3_left.ll", FLOAT_ASSOC_LEFT_LL)
    ll_narrow = _write(tmp_path, "narrow_loop.ll", FLOAT_NARROW_LOOP_LL)
    spec = (
        prove.SpecBuilder("sum3_left")
        .grid(4)
        .threadgroup(4)
        .buf("a", 0, "f32", 4)
        .buf("b", 1, "f32", 4)
        .buf("c", 2, "f32", 4)
        .buf("out", 3, "f32", 4)
    )

    r = spec.prove_equiv(
        ll1, ll_narrow, kernel2="narrow_loop", equiv_tier="ideal-real", samples=4, use_cache=False
    )
    assert r["status"] == "unknown", f"PrecisionGate must fail closed: {r}"
    assert r["equiv_tier"] == "ideal-real"
    assert "precision gate failed" in r.get("reason", "").lower()
    findings = r.get("precision_findings", [])
    assert findings, f"expected precision_findings diagnostic details: {r}"
    assert any(f.get("pattern") == "narrow-loop-accum" for f in findings)


def test_t1_6_cli_parser_and_validation(tmp_path: Path):
    """CLI parser accepts `--equiv-tier bit-exact|ideal-real`, defaults to `bit-exact`,
    and Python wrapper rejects `--equiv-tier ideal-real` without `--equiv`."""
    p = build_parser()
    a_default = p.parse_args(["prove", "k1.ll", "k.spec", "--equiv", "k2.ll"])
    assert a_default.equiv_tier == "bit-exact"

    a_real = p.parse_args(["prove", "k1.ll", "k.spec", "--equiv", "k2.ll", "--equiv-tier", "ideal-real"])
    assert a_real.equiv_tier == "ideal-real"

    ll = _write(tmp_path, "sum3_left.ll", FLOAT_ASSOC_LEFT_LL)
    sp = _write(tmp_path, "k.spec", "kernel sum3_left\ngrid 4\nthreadgroup 4\nbuffer 0 a f32[4]\n")
    with pytest.raises(UsageError, match="--equiv-tier requires --equiv"):
        prove.prove(ll, sp, equiv_tier="ideal-real")
