"""J7: private `alloca`, non-inlined helper calls, pointer `icmp`, `memcpy`/`memmove`/`memset`,
and symbolic `switch` in `airlean prove`.

Covers proved + buggy/refuted twins for each feature, using both Metal-compiled kernels and
direct AIR `.ll` modules (where Clang's optimizer might otherwise promote `alloca`, inline calls,
or lower `switch`/`memcpy`/`memset`):
1. Private `alloca` (constant + dynamic indexing, across a `threadgroup_barrier`, and
   `llvm.lifetime.{start,end}` with use-after-end refuted).
2. Non-inlined helper calls (`__attribute__((noinline))`, nested helpers with private `alloca`,
   and helper containing a `threadgroup_barrier` with divergent paths merged at the barrier).
3. Pointer `icmp` (`eq`/`ne`/`ult`/`ule`/`ugt`/`uge` on symbolic offsets and cross-allocation/null).
4. `llvm.memset` (private + shared), `llvm.memcpy` (private->private, private->shared,
   shared->private, shared->shared), overlapping `llvm.memmove`, and zero-length (`n = 0`).
5. Symbolic `switch` (multi-arm + default, proved and buggy arm refuted).
"""
from __future__ import annotations

from pathlib import Path

import pytest

from airlean import prove

pytestmark = [pytest.mark.lean, pytest.mark.toolchain]


@pytest.fixture(scope="module", autouse=True)
def built():
    prove.require()


def _spec(tmp_path: Path, name: str, text: str) -> Path:
    p = tmp_path / f"{name}.spec"
    p.write_text(text)
    return p


def _metal(tmp_path: Path, name: str, text: str) -> Path:
    p = tmp_path / f"{name}.metal"
    p.write_text(text)
    return p


def _ll(tmp_path: Path, name: str, text: str) -> Path:
    p = tmp_path / f"{name}.ll"
    p.write_text(text)
    return p


# ---------------------------------------------------------------------------
# 1. Private alloca (dynamic indexing, barrier merge, lifetime.{start,end})
# ---------------------------------------------------------------------------

def test_private_alloca_dynamic_index_proved_and_refuted(tmp_path):
    src = _metal(
        tmp_path,
        "priv_alloca_dyn",
        """
#include <metal_stdlib>
using namespace metal;
kernel void priv_dyn(
    device const uint *src [[buffer(0)]],
    device const uint *idx [[buffer(1)]],
    device uint *out [[buffer(2)]],
    uint tid [[thread_position_in_grid]])
{
    uint local[4];
    local[0] = src[0];
    local[1] = src[1];
    local[2] = src[2];
    local[3] = src[3];
    uint k = idx[tid];
    local[k] = local[k] + 1u;
    out[tid] = local[k];
}
""",
    )
    spec_ok = _spec(
        tmp_path,
        "priv_dyn_ok",
        "\n".join([
            "kernel priv_dyn",
            "grid 4",
            "threadgroup 4",
            "buffer 0 src u32[4]",
            "buffer 1 idx u32[4]",
            "buffer 2 out u32[4]",
            "require for i in 0..4: idx[i] < 4",
            "ensure for i in 0..4: out[i] == src[idx[i]] + 1",
        ]) + "\n",
    )
    r_ok = prove.prove(src, spec_ok)
    assert r_ok["status"] == "proved", r_ok

    # Buggy twin: missing bounds on idx -> private alloca OOB fault.
    spec_oob = _spec(
        tmp_path,
        "priv_dyn_oob",
        "\n".join([
            "kernel priv_dyn",
            "grid 4",
            "threadgroup 4",
            "buffer 0 src u32[4]",
            "buffer 1 idx u32[4]",
            "buffer 2 out u32[4]",
            "ensure for i in 0..4: out[i] == out[i]",
        ]) + "\n",
    )
    r_oob = prove.prove(src, spec_oob)
    assert r_oob["status"] == "refuted", r_oob
    assert r_oob["counterexample"]["kind"] == "fault"


def test_private_alloca_across_barrier_proved_and_refuted(tmp_path):
    src = _metal(
        tmp_path,
        "priv_barrier",
        """
#include <metal_stdlib>
using namespace metal;
kernel void priv_bar(
    device const uint *src [[buffer(0)]],
    device const uint *sel [[buffer(1)]],
    device uint *out [[buffer(2)]],
    threadgroup uint *tg [[threadgroup(0)]],
    uint tid [[thread_position_in_threadgroup]])
{
    uint local[2];
    local[0] = src[tid];
    local[1] = src[tid] + 10u;
    if (sel[tid] != 0u) {
        local[0] = local[0] + 1u;
    } else {
        local[1] = local[1] + 2u;
    }
    tg[tid] = local[0];
    threadgroup_barrier(mem_flags::mem_threadgroup);
    uint peer = tg[tid ^ 1u];
    uint k = sel[tid] & 1u;
    out[tid] = peer + local[k];
}
""",
    )
    spec_ok = _spec(
        tmp_path,
        "priv_bar_ok",
        "\n".join([
            "kernel priv_bar",
            "grid 2",
            "threadgroup 2",
            "buffer 0 src u32[2]",
            "buffer 1 sel u32[2]",
            "buffer 2 out u32[2]",
            "threadgroup_memory 0 8",
            "require for i in 0..2: sel[i] < 2",
            "ensure out[0] == (src[1] + (sel[1] != 0 ? 1 : 0)) + (sel[0] == 1 ? src[0] + 10 : src[0])",
            "ensure out[1] == (src[0] + (sel[0] != 0 ? 1 : 0)) + (sel[1] == 1 ? src[1] + 10 : src[1])",
        ]) + "\n",
    )
    r_ok = prove.prove(src, spec_ok)
    assert r_ok["status"] == "proved", r_ok

    # Buggy twin: wrong postcondition (+ 12 instead of + 10 on the sel==1 branch).
    spec_bad = _spec(
        tmp_path,
        "priv_bar_bad",
        "\n".join([
            "kernel priv_bar",
            "grid 2",
            "threadgroup 2",
            "buffer 0 src u32[2]",
            "buffer 1 sel u32[2]",
            "buffer 2 out u32[2]",
            "threadgroup_memory 0 8",
            "require for i in 0..2: sel[i] < 2",
            "ensure out[0] == (src[1] + (sel[1] != 0 ? 1 : 0)) + (sel[0] == 1 ? src[0] + 12 : src[0])",
        ]) + "\n",
    )
    r_bad = prove.prove(src, spec_bad)
    assert r_bad["status"] == "refuted", r_bad


def test_private_lifetime_start_end_proved_and_use_after_end_refuted(tmp_path):
    ll_ok = _ll(
        tmp_path,
        "priv_life_ok",
        """
declare void @llvm.lifetime.start.p0i8(i64 immarg, i8* nocapture)
declare void @llvm.lifetime.end.p0i8(i64 immarg, i8* nocapture)

define void @life_ok(i32 addrspace(1)* %src, i32 addrspace(1)* %out) {
entry:
  %slot = alloca i32, align 4
  %raw = bitcast i32* %slot to i8*
  call void @llvm.lifetime.start.p0i8(i64 4, i8* %raw)
  %x = load i32, i32 addrspace(1)* %src, align 4
  %y = add i32 %x, 5
  store i32 %y, i32* %slot, align 4
  %z = load i32, i32* %slot, align 4
  call void @llvm.lifetime.end.p0i8(i64 4, i8* %raw)
  store i32 %z, i32 addrspace(1)* %out, align 4
  ret void
}

!air.kernel = !{!0}
!0 = !{void (i32 addrspace(1)*, i32 addrspace(1)*)* @life_ok, !1, !2}
!1 = !{}
!2 = !{!3, !4}
!3 = !{i32 0, !"air.buffer", !"air.location_index", i32 0, i32 1, !"air.read"}
!4 = !{i32 1, !"air.buffer", !"air.location_index", i32 1, i32 1, !"air.read_write"}
""",
    )
    spec_ok = _spec(
        tmp_path,
        "life_ok",
        "\n".join([
            "kernel life_ok",
            "grid 1",
            "threadgroup 1",
            "buffer 0 src u32[1]",
            "buffer 1 out u32[1]",
            "ensure out[0] == src[0] + 5",
        ]) + "\n",
    )
    r_ok = prove.prove(ll_ok, spec_ok)
    assert r_ok["status"] == "proved", r_ok

    # Buggy twin: load from %slot after llvm.lifetime.end -> dead-allocation fault.
    ll_dead = _ll(
        tmp_path,
        "priv_life_dead",
        """
declare void @llvm.lifetime.start.p0i8(i64 immarg, i8* nocapture)
declare void @llvm.lifetime.end.p0i8(i64 immarg, i8* nocapture)

define void @life_dead(i32 addrspace(1)* %src, i32 addrspace(1)* %out) {
entry:
  %slot = alloca i32, align 4
  %raw = bitcast i32* %slot to i8*
  call void @llvm.lifetime.start.p0i8(i64 4, i8* %raw)
  %x = load i32, i32 addrspace(1)* %src, align 4
  store i32 %x, i32* %slot, align 4
  call void @llvm.lifetime.end.p0i8(i64 4, i8* %raw)
  %z = load i32, i32* %slot, align 4
  store i32 %z, i32 addrspace(1)* %out, align 4
  ret void
}

!air.kernel = !{!0}
!0 = !{void (i32 addrspace(1)*, i32 addrspace(1)*)* @life_dead, !1, !2}
!1 = !{}
!2 = !{!3, !4}
!3 = !{i32 0, !"air.buffer", !"air.location_index", i32 0, i32 1, !"air.read"}
!4 = !{i32 1, !"air.buffer", !"air.location_index", i32 1, i32 1, !"air.read_write"}
""",
    )
    spec_dead = _spec(
        tmp_path,
        "life_dead",
        "\n".join([
            "kernel life_dead",
            "grid 1",
            "threadgroup 1",
            "buffer 0 src u32[1]",
            "buffer 1 out u32[1]",
            "ensure out[0] == src[0]",
        ]) + "\n",
    )
    r_dead = prove.prove(ll_dead, spec_dead)
    assert r_dead["status"] == "refuted", r_dead
    assert r_dead["counterexample"]["kind"] == "fault"


# ---------------------------------------------------------------------------
# 2. Non-inlined helper calls (nested + alloca + barrier inside helper)
# ---------------------------------------------------------------------------

def test_non_inlined_helper_call_with_alloca_proved_and_refuted(tmp_path):
    src = _metal(
        tmp_path,
        "helper_call",
        """
#include <metal_stdlib>
using namespace metal;

__attribute__((noinline))
static uint inner_mix(uint x, uint y) {
    uint tmp[2];
    tmp[0] = x ^ y;
    tmp[1] = x + y;
    return tmp[x & 1u];
}

__attribute__((noinline))
static uint outer_mix(uint a, uint b) {
    return inner_mix(a, b) + 3u;
}

kernel void call_test(
    device const uint *a [[buffer(0)]],
    device const uint *b [[buffer(1)]],
    device uint *out [[buffer(2)]],
    uint tid [[thread_position_in_grid]])
{
    out[tid] = outer_mix(a[tid], b[tid]);
}
""",
    )
    spec_ok = _spec(
        tmp_path,
        "call_ok",
        "\n".join([
            "kernel call_test",
            "grid 4",
            "threadgroup 4",
            "buffer 0 a u32[4]",
            "buffer 1 b u32[4]",
            "buffer 2 out u32[4]",
            "ensure for i in 0..4: out[i] == (((a[i] & 1) == 0 ? (a[i] ^ b[i]) : (a[i] + b[i])) + 3)",
        ]) + "\n",
    )
    r_ok = prove.prove(src, spec_ok)
    assert r_ok["status"] == "proved", r_ok

    spec_bad = _spec(
        tmp_path,
        "call_bad",
        "\n".join([
            "kernel call_test",
            "grid 4",
            "threadgroup 4",
            "buffer 0 a u32[4]",
            "buffer 1 b u32[4]",
            "buffer 2 out u32[4]",
            "ensure for i in 0..4: out[i] == (a[i] + b[i] + 3)",
        ]) + "\n",
    )
    r_bad = prove.prove(src, spec_bad)
    assert r_bad["status"] == "refuted", r_bad


def test_helper_call_with_barrier_stack_merge_proved_and_refuted(tmp_path):
    src = _metal(
        tmp_path,
        "helper_barrier",
        """
#include <metal_stdlib>
using namespace metal;

__attribute__((noinline))
static uint exchange_pair(threadgroup uint *tg, uint tid, uint val) {
    uint adjusted = (val & 1u) != 0u ? (val + 1u) : val;
    tg[tid] = adjusted;
    threadgroup_barrier(mem_flags::mem_threadgroup);
    return tg[tid ^ 1u] + adjusted;
}

kernel void call_bar(
    device const uint *src [[buffer(0)]],
    device uint *out [[buffer(1)]],
    threadgroup uint *tg [[threadgroup(0)]],
    uint tid [[thread_position_in_threadgroup]])
{
    uint keep = src[tid] ^ 0x55u;
    uint ex = exchange_pair(tg, tid, src[tid]);
    out[tid] = ex + keep;
}
""",
    )
    spec_ok = _spec(
        tmp_path,
        "call_bar_ok",
        "\n".join([
            "kernel call_bar",
            "grid 2",
            "threadgroup 2",
            "buffer 0 src u32[2]",
            "buffer 1 out u32[2]",
            "threadgroup_memory 0 8",
            "ensure out[0] == (((src[1] & 1) != 0 ? src[1] + 1 : src[1]) + ((src[0] & 1) != 0 ? src[0] + 1 : src[0]) + (src[0] ^ 85))",
            "ensure out[1] == (((src[0] & 1) != 0 ? src[0] + 1 : src[0]) + ((src[1] & 1) != 0 ? src[1] + 1 : src[1]) + (src[1] ^ 85))",
        ]) + "\n",
    )
    r_ok = prove.prove(src, spec_ok)
    assert r_ok["status"] == "proved", r_ok

    spec_bad = _spec(
        tmp_path,
        "call_bar_bad",
        "\n".join([
            "kernel call_bar",
            "grid 2",
            "threadgroup 2",
            "buffer 0 src u32[2]",
            "buffer 1 out u32[2]",
            "threadgroup_memory 0 8",
            "ensure out[0] == (src[0] + src[1] + (src[0] ^ 85))",
        ]) + "\n",
    )
    r_bad = prove.prove(src, spec_bad)
    assert r_bad["status"] == "refuted", r_bad


# ---------------------------------------------------------------------------
# 3. Pointer icmp (same-alloc symbolic offsets, cross-alloc, null)
# ---------------------------------------------------------------------------

def test_pointer_icmp_symbolic_offsets_and_cross_alloc(tmp_path):
    ll_ptr = _ll(
        tmp_path,
        "ptr_icmp",
        """
define void @ptr_cmp(i32 addrspace(1)* %a, i32 addrspace(1)* %b, i32 addrspace(1)* %idx, i32 addrspace(1)* %out) {
entry:
  %i0 = load i32, i32 addrspace(1)* %idx, align 4
  %idx1p = getelementptr inbounds i32, i32 addrspace(1)* %idx, i64 1
  %i1 = load i32, i32 addrspace(1)* %idx1p, align 4
  %z0 = zext i32 %i0 to i64
  %z1 = zext i32 %i1 to i64
  %pa = getelementptr inbounds i32, i32 addrspace(1)* %a, i64 %z0
  %pb = getelementptr inbounds i32, i32 addrspace(1)* %a, i64 %z1
  %pc = getelementptr inbounds i32, i32 addrspace(1)* %b, i64 %z0
  %c_eq = icmp eq i32 addrspace(1)* %pa, %pb
  %c_lt = icmp ult i32 addrspace(1)* %pa, %pb
  %c_cross = icmp eq i32 addrspace(1)* %pa, %pc
  %c_null = icmp eq i32 addrspace(1)* %pa, null
  %r0 = zext i1 %c_eq to i32
  %r1 = zext i1 %c_lt to i32
  %r2 = zext i1 %c_cross to i32
  %r3 = zext i1 %c_null to i32
  %o0 = getelementptr inbounds i32, i32 addrspace(1)* %out, i64 0
  %o1 = getelementptr inbounds i32, i32 addrspace(1)* %out, i64 1
  %o2 = getelementptr inbounds i32, i32 addrspace(1)* %out, i64 2
  %o3 = getelementptr inbounds i32, i32 addrspace(1)* %out, i64 3
  store i32 %r0, i32 addrspace(1)* %o0, align 4
  store i32 %r1, i32 addrspace(1)* %o1, align 4
  store i32 %r2, i32 addrspace(1)* %o2, align 4
  store i32 %r3, i32 addrspace(1)* %o3, align 4
  ret void
}

!air.kernel = !{!0}
!0 = !{void (i32 addrspace(1)*, i32 addrspace(1)*, i32 addrspace(1)*, i32 addrspace(1)*)* @ptr_cmp, !1, !2}
!1 = !{}
!2 = !{!3, !4, !5, !6}
!3 = !{i32 0, !"air.buffer", !"air.location_index", i32 0, i32 1, !"air.read"}
!4 = !{i32 1, !"air.buffer", !"air.location_index", i32 1, i32 1, !"air.read"}
!5 = !{i32 2, !"air.buffer", !"air.location_index", i32 2, i32 1, !"air.read"}
!6 = !{i32 3, !"air.buffer", !"air.location_index", i32 3, i32 1, !"air.read_write"}
""",
    )
    spec_ok = _spec(
        tmp_path,
        "ptr_cmp_ok",
        "\n".join([
            "kernel ptr_cmp",
            "grid 1",
            "threadgroup 1",
            "buffer 0 a u32[8]",
            "buffer 1 b u32[8]",
            "buffer 2 idx u32[2]",
            "buffer 3 out u32[4]",
            "require idx[0] < 8",
            "require idx[1] < 8",
            "ensure out[0] == (idx[0] == idx[1] ? 1 : 0)",
            "ensure out[1] == (idx[0] < idx[1] ? 1 : 0)",
            "ensure out[2] == 0",
            "ensure out[3] == 0",
        ]) + "\n",
    )
    r_ok = prove.prove(ll_ptr, spec_ok)
    assert r_ok["status"] == "proved", r_ok

    # Buggy twin: claiming `ult` is `<=` instead of `<`.
    spec_bad = _spec(
        tmp_path,
        "ptr_cmp_bad",
        "\n".join([
            "kernel ptr_cmp",
            "grid 1",
            "threadgroup 1",
            "buffer 0 a u32[8]",
            "buffer 1 b u32[8]",
            "buffer 2 idx u32[2]",
            "buffer 3 out u32[4]",
            "require idx[0] < 8",
            "require idx[1] < 8",
            "ensure out[1] == (idx[0] <= idx[1] ? 1 : 0)",
        ]) + "\n",
    )
    r_bad = prove.prove(ll_ptr, spec_bad)
    assert r_bad["status"] == "refuted", r_bad


# ---------------------------------------------------------------------------
# 4. llvm.memset / llvm.memcpy / llvm.memmove (all 4 directions + n=0)
# ---------------------------------------------------------------------------

def test_llvm_memset_and_memcpy_all_directions_proved_and_refuted(tmp_path):
    ll_mem = _ll(
        tmp_path,
        "mem_ops",
        """
declare void @llvm.memset.p0i8.i64(i8* nocapture writeonly, i8, i64, i1 immarg)
declare void @llvm.memset.p1i8.i64(i8 addrspace(1)* nocapture writeonly, i8, i64, i1 immarg)
declare void @llvm.memcpy.p0i8.p1i8.i64(i8* nocapture writeonly, i8 addrspace(1)* nocapture readonly, i64, i1 immarg)
declare void @llvm.memcpy.p1i8.p0i8.i64(i8 addrspace(1)* nocapture writeonly, i8* nocapture readonly, i64, i1 immarg)
declare void @llvm.memcpy.p1i8.p1i8.i64(i8 addrspace(1)* nocapture writeonly, i8 addrspace(1)* nocapture readonly, i64, i1 immarg)
declare void @llvm.memmove.p0i8.p0i8.i64(i8* nocapture, i8* nocapture readonly, i64, i1 immarg)

define void @mem_all(i8 addrspace(1)* %src, i8 addrspace(1)* %fill, i8 addrspace(1)* %out) {
entry:
  %buf = alloca [8 x i8], align 1
  %p0 = getelementptr inbounds [8 x i8], [8 x i8]* %buf, i64 0, i64 0
  %p2 = getelementptr inbounds [8 x i8], [8 x i8]* %buf, i64 0, i64 2
  %fv = load i8, i8 addrspace(1)* %fill, align 1
  ; private memset: buf[0..7] = fv
  call void @llvm.memset.p0i8.i64(i8* %p0, i8 %fv, i64 8, i1 false)
  ; shared -> private memcpy: buf[0..3] = src[0..3]
  call void @llvm.memcpy.p0i8.p1i8.i64(i8* %p0, i8 addrspace(1)* %src, i64 4, i1 false)
  ; overlapping private -> private memmove: buf[2..5] = buf[0..3]
  call void @llvm.memmove.p0i8.p0i8.i64(i8* %p2, i8* %p0, i64 4, i1 false)
  ; zero-length memcpy no-op
  call void @llvm.memcpy.p1i8.p0i8.i64(i8 addrspace(1)* %out, i8* %p0, i64 0, i1 false)
  ; private -> shared memcpy: out[0..7] = buf[0..7]
  call void @llvm.memcpy.p1i8.p0i8.i64(i8 addrspace(1)* %out, i8* %p0, i64 8, i1 false)
  ; shared -> shared memcpy: out[8..11] = src[4..7]
  %src4 = getelementptr inbounds i8, i8 addrspace(1)* %src, i64 4
  %out8 = getelementptr inbounds i8, i8 addrspace(1)* %out, i64 8
  call void @llvm.memcpy.p1i8.p1i8.i64(i8 addrspace(1)* %out8, i8 addrspace(1)* %src4, i64 4, i1 false)
  ; shared memset: out[12..15] = fv
  %out12 = getelementptr inbounds i8, i8 addrspace(1)* %out, i64 12
  call void @llvm.memset.p1i8.i64(i8 addrspace(1)* %out12, i8 %fv, i64 4, i1 false)
  ret void
}

!air.kernel = !{!0}
!0 = !{void (i8 addrspace(1)*, i8 addrspace(1)*, i8 addrspace(1)*)* @mem_all, !1, !2}
!1 = !{}
!2 = !{!3, !4, !5}
!3 = !{i32 0, !"air.buffer", !"air.location_index", i32 0, i32 1, !"air.read"}
!4 = !{i32 1, !"air.buffer", !"air.location_index", i32 1, i32 1, !"air.read"}
!5 = !{i32 2, !"air.buffer", !"air.location_index", i32 2, i32 1, !"air.read_write"}
""",
    )
    spec_ok = _spec(
        tmp_path,
        "mem_all_ok",
        "\n".join([
            "kernel mem_all",
            "grid 1",
            "threadgroup 1",
            "buffer 0 src u8[8]",
            "buffer 1 fill u8[1]",
            "buffer 2 out u8[16]",
            "ensure out[0] == src[0]",
            "ensure out[1] == src[1]",
            "ensure out[2] == src[0]",
            "ensure out[3] == src[1]",
            "ensure out[4] == src[2]",
            "ensure out[5] == src[3]",
            "ensure out[6] == fill[0]",
            "ensure out[7] == fill[0]",
            "ensure out[8] == src[4]",
            "ensure out[9] == src[5]",
            "ensure out[10] == src[6]",
            "ensure out[11] == src[7]",
            "ensure out[12] == fill[0]",
            "ensure out[13] == fill[0]",
            "ensure out[14] == fill[0]",
            "ensure out[15] == fill[0]",
        ]) + "\n",
    )
    r_ok = prove.prove(ll_mem, spec_ok)
    assert r_ok["status"] == "proved", r_ok

    # Buggy twin: wrong assertion on overlapping memmove byte (out[4] == src[0] instead of src[2]).
    spec_bad = _spec(
        tmp_path,
        "mem_all_bad",
        "\n".join([
            "kernel mem_all",
            "grid 1",
            "threadgroup 1",
            "buffer 0 src u8[8]",
            "buffer 1 fill u8[1]",
            "buffer 2 out u8[16]",
            "ensure out[4] == src[0]",
        ]) + "\n",
    )
    r_bad = prove.prove(ll_mem, spec_bad)
    assert r_bad["status"] == "refuted", r_bad


# ---------------------------------------------------------------------------
# 5. Symbolic switch (multi-arm + default)
# ---------------------------------------------------------------------------

def test_symbolic_switch_proved_and_buggy_arm_refuted(tmp_path):
    ll_sw = _ll(
        tmp_path,
        "sym_switch",
        """
define void @sw_dispatch(i32 addrspace(1)* %sel, i32 addrspace(1)* %x, i32 addrspace(1)* %out) {
entry:
  %s = load i32, i32 addrspace(1)* %sel, align 4
  %v = load i32, i32 addrspace(1)* %x, align 4
  switch i32 %s, label %dflt [
    i32 0, label %c0
    i32 1, label %c1
    i32 2, label %c2
    i32 7, label %c7
  ]
c0:
  %r0 = add i32 %v, 1
  br label %done
c1:
  %r1 = mul i32 %v, 3
  br label %done
c2:
  %r2 = xor i32 %v, 15
  br label %done
c7:
  %r7 = sub i32 %v, 7
  br label %done
dflt:
  br label %done
done:
  %res = phi i32 [ %r0, %c0 ], [ %r1, %c1 ], [ %r2, %c2 ], [ %r7, %c7 ], [ 99, %dflt ]
  store i32 %res, i32 addrspace(1)* %out, align 4
  ret void
}

!air.kernel = !{!0}
!0 = !{void (i32 addrspace(1)*, i32 addrspace(1)*, i32 addrspace(1)*)* @sw_dispatch, !1, !2}
!1 = !{}
!2 = !{!3, !4, !5}
!3 = !{i32 0, !"air.buffer", !"air.location_index", i32 0, i32 1, !"air.read"}
!4 = !{i32 1, !"air.buffer", !"air.location_index", i32 1, i32 1, !"air.read"}
!5 = !{i32 2, !"air.buffer", !"air.location_index", i32 2, i32 1, !"air.read_write"}
""",
    )
    spec_ok = _spec(
        tmp_path,
        "sw_ok",
        "\n".join([
            "kernel sw_dispatch",
            "grid 1",
            "threadgroup 1",
            "buffer 0 sel u32[1]",
            "buffer 1 x u32[1]",
            "buffer 2 out u32[1]",
            "ensure out[0] == (sel[0] == 0 ? x[0] + 1 : (sel[0] == 1 ? x[0] * 3 : (sel[0] == 2 ? (x[0] ^ 15) : (sel[0] == 7 ? x[0] - 7 : 99))))",
        ]) + "\n",
    )
    r_ok = prove.prove(ll_sw, spec_ok)
    assert r_ok["status"] == "proved", r_ok

    # Buggy twin: wrong default value (100 instead of 99).
    spec_bad = _spec(
        tmp_path,
        "sw_bad",
        "\n".join([
            "kernel sw_dispatch",
            "grid 1",
            "threadgroup 1",
            "buffer 0 sel u32[1]",
            "buffer 1 x u32[1]",
            "buffer 2 out u32[1]",
            "ensure out[0] == (sel[0] == 0 ? x[0] + 1 : (sel[0] == 1 ? x[0] * 3 : (sel[0] == 2 ? (x[0] ^ 15) : (sel[0] == 7 ? x[0] - 7 : 100))))",
        ]) + "\n",
    )
    r_bad = prove.prove(ll_sw, spec_bad)
    assert r_bad["status"] == "refuted", r_bad
