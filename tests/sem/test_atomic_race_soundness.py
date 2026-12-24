"""Buggy/fixed tests for atomic-vs-atomic race soundness (mixed-size / partial-overlap
atomics and narrow-scope atomics) on `airlean.lean.stageb`.

Two overlapping atomic accesses are exempt from racing only when they access the exact same
byte range (`off` and `size`) AND both scopes mutually cover the pair (`scope >= 1` within a
threadgroup, `scope >= 2` across threadgroups).
"""
from __future__ import annotations

from pathlib import Path

import numpy as np
import pytest
from air_ref import air_file
from air_ref.parse import parse_module

from airlean.air.compile import compile_metal
from airlean.dispatch import DEFINITE, BufferBinding, Dispatch
from airlean.lean import stageb as leanstageb

DL = (
    'target datalayout = "e-p:64:64:64-i1:8:8-i8:8:8-i16:16:16-i32:32:32-i64:64:64-f32:32:32-'
    "f64:64:64-v16:16:16-v24:32:32-v32:32:32-v48:64:64-v64:64:64-v96:128:128-v128:128:128-"
    'v192:256:256-v256:256:256-v512:512:512-v1024:1024:1024-n8:16:32"\n'
    'target triple = "air64_v29-apple-macosx27.2.0"\n'
)

HDR = "define void @k(i32 addrspace(1)* %buf, i32 %gid) {\n"
MD = """
!air.kernel = !{!0}
!0 = !{void (i32 addrspace(1)*, i32)* @k, !1, !2}
!1 = !{}
!2 = !{!3, !4}
!3 = !{i32 0, !"air.buffer", !"air.location_index", i32 0, i32 1, !"air.read_write", !"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4, !"air.arg_type_name", !"uint", !"air.arg_name", !"buf"}
!4 = !{i32 1, !"air.thread_position_in_grid", !"air.arg_type_name", !"uint", !"air.arg_name", !"gid"}
"""

ATOMIC_DECLS = (
    "declare i32 @air.atomic.global.add.u.i32(i32 addrspace(1)*, i32, i32, i32, i32, i1)\n"
    "declare void @air.atomic.global.max.u.i64(i64 addrspace(1)*, i64, i32, i32, i32, i1)\n"
)


def _run_ir(body: str, *, grid: tuple[int, int, int], tptg: tuple[int, int, int],
            kind: str = "threadgroups", nbytes: int = 16, extra: str = ATOMIC_DECLS):
    m = parse_module(DL + HDR + body + "\n}\n" + extra + MD, "atomic_race.ll")
    d = Dispatch(
        kernel="k",
        dispatch_kind=kind,
        grid=grid,
        threads_per_threadgroup=tptg,
        buffers=[BufferBinding(0, nbytes, data=bytes(nbytes), data_valid=True)],
    )
    r = leanstageb.run_dispatch(air_file(m), d)
    assert r.unsupported is None, r.unsupported
    return r


def _definite(r) -> list[str]:
    return sorted({f.kind for f in r.findings if f.tier == DEFINITE})


def _assert_definite_race(r):
    assert _definite(r) == ["race"], [(f.kind, f.tier, f.line, f.message) for f in r.findings]


def _assert_clean(r):
    assert r.findings == [], [(f.kind, f.tier, f.line, f.message) for f in r.findings]


# --------------------------------------------------------------------------- Pair 1: mixed-size / partial overlap

def test_mixed_size_atomic_intra_tg_ir_pair():
    """Pair 1 (intra-TG IR): thread 0 does a 32-bit atomic on buf[0] while thread 32 (distinct
    SIMD group) does a 64-bit atomic covering buf[0..1] -> DEFINITE race; matching 32-bit
    atomics on buf[0] -> clean."""
    buggy = """entry:
  %is0 = icmp eq i32 %gid, 0
  br i1 %is0, label %t0, label %chk1
t0:
  %r0 = call i32 @air.atomic.global.add.u.i32(i32 addrspace(1)* %buf, i32 1, i32 0, i32 2, i32 0, i1 false)
  ret void
chk1:
  %is32 = icmp eq i32 %gid, 32
  br i1 %is32, label %t32, label %done
t32:
  %p64 = bitcast i32 addrspace(1)* %buf to i64 addrspace(1)*
  call void @air.atomic.global.max.u.i64(i64 addrspace(1)* %p64, i64 1, i32 0, i32 2, i32 0, i1 false)
  ret void
done:
  ret void"""

    fixed = """entry:
  %is0 = icmp eq i32 %gid, 0
  br i1 %is0, label %t0, label %chk1
t0:
  %r0 = call i32 @air.atomic.global.add.u.i32(i32 addrspace(1)* %buf, i32 1, i32 0, i32 2, i32 0, i1 false)
  ret void
chk1:
  %is32 = icmp eq i32 %gid, 32
  br i1 %is32, label %t32, label %done
t32:
  %r32 = call i32 @air.atomic.global.add.u.i32(i32 addrspace(1)* %buf, i32 1, i32 0, i32 2, i32 0, i1 false)
  ret void
done:
  ret void"""

    _assert_definite_race(_run_ir(buggy, grid=(64, 1, 1), tptg=(64, 1, 1), kind="threads"))
    _assert_clean(_run_ir(fixed, grid=(64, 1, 1), tptg=(64, 1, 1), kind="threads"))


def test_mixed_size_atomic_cross_tg_ir_pair():
    """Pair 1 (cross-TG IR): TG 0 does a 32-bit atomic on buf[0] while TG 1 does a 64-bit atomic
    on buf[0..1] -> DEFINITE race; matching 32-bit atomics -> clean."""
    buggy = """entry:
  %is0 = icmp eq i32 %gid, 0
  br i1 %is0, label %t0, label %t1
t0:
  %r0 = call i32 @air.atomic.global.add.u.i32(i32 addrspace(1)* %buf, i32 1, i32 0, i32 2, i32 0, i1 false)
  ret void
t1:
  %p64 = bitcast i32 addrspace(1)* %buf to i64 addrspace(1)*
  call void @air.atomic.global.max.u.i64(i64 addrspace(1)* %p64, i64 1, i32 0, i32 2, i32 0, i1 false)
  ret void"""

    fixed = """entry:
  %r = call i32 @air.atomic.global.add.u.i32(i32 addrspace(1)* %buf, i32 1, i32 0, i32 2, i32 0, i1 false)
  ret void"""

    _assert_definite_race(_run_ir(buggy, grid=(2, 1, 1), tptg=(1, 1, 1), kind="threadgroups"))
    _assert_clean(_run_ir(fixed, grid=(2, 1, 1), tptg=(1, 1, 1), kind="threadgroups"))


def test_partial_overlap_unaligned_atomic_ir():
    """Partial overlap (offset 0 size 4 vs offset 2 size 4): atomics that overlap only on bytes
    [2, 4) are not exempt and must produce a DEFINITE race."""
    buggy = """entry:
  %is0 = icmp eq i32 %gid, 0
  br i1 %is0, label %t0, label %t1
t0:
  %r0 = call i32 @air.atomic.global.add.u.i32(i32 addrspace(1)* %buf, i32 1, i32 0, i32 2, i32 0, i1 false)
  ret void
t1:
  %b = bitcast i32 addrspace(1)* %buf to i8 addrspace(1)*
  %b2 = getelementptr inbounds i8, i8 addrspace(1)* %b, i32 2
  %p2 = bitcast i8 addrspace(1)* %b2 to i32 addrspace(1)*
  %r1 = call i32 @air.atomic.global.add.u.i32(i32 addrspace(1)* %p2, i32 1, i32 0, i32 2, i32 0, i1 false)
  ret void"""

    r = _run_ir(buggy, grid=(2, 1, 1), tptg=(1, 1, 1), kind="threadgroups")
    assert "race" in _definite(r), [(f.kind, f.tier, f.line, f.message) for f in r.findings]


# --------------------------------------------------------------------------- Pair 2: narrow-scope atomics

def test_narrow_scope_cross_tg_atomic_ir_pair():
    """Pair 2 (cross-TG IR): TG 0 and TG 1 do relaxed atomics with thread_scope_threadgroup
    (scope = 1) on a device buffer -> DEFINITE race; thread_scope_device (scope = 2) -> clean."""
    buggy = """entry:
  %r = call i32 @air.atomic.global.add.u.i32(i32 addrspace(1)* %buf, i32 1, i32 0, i32 1, i32 0, i1 false)
  ret void"""

    fixed = """entry:
  %r = call i32 @air.atomic.global.add.u.i32(i32 addrspace(1)* %buf, i32 1, i32 0, i32 2, i32 0, i1 false)
  ret void"""

    _assert_definite_race(_run_ir(buggy, grid=(2, 1, 1), tptg=(1, 1, 1), kind="threadgroups"))
    _assert_clean(_run_ir(fixed, grid=(2, 1, 1), tptg=(1, 1, 1), kind="threadgroups"))


def test_asymmetric_scope_cross_tg_atomic_ir():
    """Asymmetric scopes across TGs: TG 0 uses thread_scope_device (2) while TG 1 uses
    thread_scope_threadgroup (1) -> mutual scope inclusion fails -> DEFINITE race."""
    buggy = """entry:
  %is0 = icmp eq i32 %gid, 0
  br i1 %is0, label %t0, label %t1
t0:
  %r0 = call i32 @air.atomic.global.add.u.i32(i32 addrspace(1)* %buf, i32 1, i32 0, i32 2, i32 0, i1 false)
  ret void
t1:
  %r1 = call i32 @air.atomic.global.add.u.i32(i32 addrspace(1)* %buf, i32 1, i32 0, i32 1, i32 0, i1 false)
  ret void"""

    _assert_definite_race(_run_ir(buggy, grid=(2, 1, 1), tptg=(1, 1, 1), kind="threadgroups"))


def test_thread_scope_intra_tg_atomic_ir_pair():
    """Intra-TG scope pair: thread_scope_thread (scope = 0) across distinct SIMD groups in one
    threadgroup -> DEFINITE race; thread_scope_threadgroup (scope = 1) -> clean (Zero-FP)."""
    buggy = """entry:
  %is0 = icmp eq i32 %gid, 0
  %is32 = icmp eq i32 %gid, 32
  %go = or i1 %is0, %is32
  br i1 %go, label %do_it, label %done
do_it:
  %r = call i32 @air.atomic.global.add.u.i32(i32 addrspace(1)* %buf, i32 1, i32 0, i32 0, i32 0, i1 false)
  ret void
done:
  ret void"""

    fixed = """entry:
  %is0 = icmp eq i32 %gid, 0
  %is32 = icmp eq i32 %gid, 32
  %go = or i1 %is0, %is32
  br i1 %go, label %do_it, label %done
do_it:
  %r = call i32 @air.atomic.global.add.u.i32(i32 addrspace(1)* %buf, i32 1, i32 0, i32 1, i32 0, i1 false)
  ret void
done:
  ret void"""

    _assert_definite_race(_run_ir(buggy, grid=(64, 1, 1), tptg=(64, 1, 1), kind="threads"))
    _assert_clean(_run_ir(fixed, grid=(64, 1, 1), tptg=(64, 1, 1), kind="threads"))


def test_llvm_atomicrmw_cross_tg_zero_fp():
    """LLVM `atomicrmw` without explicit narrow scope defaults conservatively to device scope (2),
    preserving Zero-FP for matching cross-TG atomics."""
    clean = """entry:
  %r = atomicrmw add i32 addrspace(1)* %buf, i32 1 monotonic
  ret void"""

    _assert_clean(_run_ir(clean, grid=(2, 1, 1), tptg=(1, 1, 1), kind="threadgroups", extra=""))


# --------------------------------------------------------------------------- Compiled Metal pairs

MIXED_SIZE_METAL = """#include <metal_stdlib>
using namespace metal;

kernel void mixed_size_atomic_bug(device uint* buf [[buffer(0)]],
                                  uint tg [[threadgroup_position_in_grid]],
                                  uint lid [[thread_position_in_threadgroup]]) {
    if (lid != 0) return;
    if (tg == 0) {
        atomic_fetch_add_explicit((device atomic_uint*)buf, 1u, memory_order_relaxed);
    } else {
        atomic_max_explicit((device atomic_ulong*)buf, 1ul, memory_order_relaxed);
    }
}

kernel void mixed_size_atomic_ok(device uint* buf [[buffer(0)]],
                                 uint tg [[threadgroup_position_in_grid]],
                                 uint lid [[thread_position_in_threadgroup]]) {
    if (lid != 0) return;
    atomic_fetch_add_explicit((device atomic_uint*)buf, 1u, memory_order_relaxed);
}
"""

PARTIAL_OVERLAP_ATOMIC_METAL = """#include <metal_stdlib>
using namespace metal;

kernel void partial_overlap_atomic_bug(device uchar* buf [[buffer(0)]],
                                       uint tg [[threadgroup_position_in_grid]],
                                       uint lid [[thread_position_in_threadgroup]]) {
    if (lid != 0) return;
    if (tg == 0) {
        atomic_max_explicit((device atomic_ulong*)buf, 1ul, memory_order_relaxed);
    } else {
        atomic_fetch_add_explicit((device atomic_uint*)(buf + 4), 1u, memory_order_relaxed);
    }
}

kernel void partial_overlap_atomic_ok(device uchar* buf [[buffer(0)]],
                                      uint tg [[threadgroup_position_in_grid]],
                                      uint lid [[thread_position_in_threadgroup]]) {
    if (lid != 0) return;
    if (tg == 0) {
        atomic_max_explicit((device atomic_ulong*)buf, 1ul, memory_order_relaxed);
    } else {
        atomic_fetch_add_explicit((device atomic_uint*)(buf + 8), 1u, memory_order_relaxed);
    }
}
"""


@pytest.mark.toolchain
def test_mixed_size_atomic_metal_pair(tmp_path: Path):
    """Pair 1 (compiled Metal): 32-bit atomic on buf[0] vs 64-bit atomic on buf[0..1] ->
    DEFINITE race; matching 32-bit atomics -> clean."""
    src = tmp_path / "mixed_size.metal"
    src.write_text(MIXED_SIZE_METAL)
    ll = str(compile_metal(src))

    for k in ("mixed_size_atomic_bug", "mixed_size_atomic_ok"):
        d = Dispatch(
            kernel=k,
            dispatch_kind="threadgroups",
            grid=(2, 1, 1),
            threads_per_threadgroup=(1, 1, 1),
            buffers=[BufferBinding(0, 16, data=np.zeros(4, np.uint32).tobytes(), data_valid=True)],
        )
        r = leanstageb.run_dispatch(ll, d)
        assert r.unsupported is None, r.unsupported
        if k.endswith("_bug"):
            _assert_definite_race(r)
        else:
            _assert_clean(r)


@pytest.mark.toolchain
def test_partial_overlap_atomic_metal_pair(tmp_path: Path):
    """Pair 2 (compiled Metal): cross-TG aligned 64-bit atomic at [0, 8) vs 32-bit atomic at
    [4, 8) (partial overlap) -> DEFINITE race; disjoint [0, 8) vs [8, 12) -> clean."""
    src = tmp_path / "partial_overlap_atomic.metal"
    src.write_text(PARTIAL_OVERLAP_ATOMIC_METAL)
    ll = str(compile_metal(src))

    for k in ("partial_overlap_atomic_bug", "partial_overlap_atomic_ok"):
        d = Dispatch(
            kernel=k,
            dispatch_kind="threadgroups",
            grid=(2, 1, 1),
            threads_per_threadgroup=(1, 1, 1),
            buffers=[BufferBinding(0, 16, data=np.zeros(4, np.uint32).tobytes(), data_valid=True)],
        )
        r = leanstageb.run_dispatch(ll, d)
        assert r.unsupported is None, r.unsupported
        if k.endswith("_bug"):
            _assert_definite_race(r)
        else:
            _assert_clean(r)
