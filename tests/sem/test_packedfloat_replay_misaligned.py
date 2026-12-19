"""Airlean-check witness replay confirmation of misaligned atomics (LLVM atomicrmw and
Metal air.atomic.*) and misaligned thread-private alloca accesses."""
from __future__ import annotations

import json
from pathlib import Path

import pytest
from air_ref import air_file
from air_ref.parse import load_kernel

from airlean.air.compile import compile_metal
from airlean.dispatch import DEFINITE, BufferBinding, Dispatch
from airlean.engine import verify
from airlean.lean import stageb as leanstageb

pytestmark = [pytest.mark.lean]


def _buf(index: int, data: bytes, bid: str = "") -> BufferBinding:
    return BufferBinding(
        index=index,
        buffer_id=bid or f"0x{index + 1:x}",
        length=len(data),
        alloc_length=len(data),
        data=data,
        data_valid=True,
    )


def _run_and_verify(tmp_path: Path, ll: Path, kernel: str, bufs: list[BufferBinding], *, expect_mis: bool) -> None:
    d = Dispatch(
        kernel=kernel,
        library_kind="ll",
        library_path=str(ll),
        dispatch_kind="threads",
        grid=(1, 1, 1),
        threads_per_threadgroup=(1, 1, 1),
        pid=1,
        seq=0,
        buffers=bufs,
    )
    m = load_kernel(str(ll), kernel)
    res = leanstageb.run_dispatch(air_file(m), d, tg_sample="all")
    assert not res.unsupported, res.unsupported
    mis = [f for f in res.findings if f.kind == "misaligned"]
    if not expect_mis:
        assert mis == [], res.findings
        return
    assert len(mis) >= 1 and all(f.tier == DEFINITE for f in mis), res.findings

    rec = tmp_path / f"{kernel}.jsonl"
    rec.write_text(d.to_json() + "\n")
    dlines = verify.dispatch_lines(str(rec), {(d.pid, d.epoch, d.seq)})
    for idx, f in enumerate(mis):
        cert = verify.certificate(f, d, d, str(ll), str(rec), line=dlines[(d.pid, d.epoch, d.seq)])
        assert cert is not None
        cp = tmp_path / f"{kernel}_cert_{idx}.json"
        cp.write_text(json.dumps(cert))
        status, detail = verify.lean_check(cp, str(rec))
        assert status == verify.VERIFIED, (status, detail)


def test_c8_misaligned_llvm_atomicrmw_verified(tmp_path: Path) -> None:
    """Misaligned LLVM atomicrmw i32 at offset +2 is DEFINITE and confirmed VERIFIED by airlean-check;
    aligned offset +4 is clean."""
    ir = """
define void @mis_rmw_bug(i8 addrspace(1)* %buf) {
entry:
  %p = getelementptr i8, i8 addrspace(1)* %buf, i64 2
  %pi = bitcast i8 addrspace(1)* %p to i32 addrspace(1)*
  %old = atomicrmw add i32 addrspace(1)* %pi, i32 1 monotonic
  ret void
}

define void @mis_rmw_fix(i8 addrspace(1)* %buf) {
entry:
  %p = getelementptr i8, i8 addrspace(1)* %buf, i64 4
  %pi = bitcast i8 addrspace(1)* %p to i32 addrspace(1)*
  %old = atomicrmw add i32 addrspace(1)* %pi, i32 1 monotonic
  ret void
}

!air.kernel = !{!0, !4}
!0 = !{void (i8 addrspace(1)*)* @mis_rmw_bug, !1, !2}
!1 = !{}
!2 = !{!3}
!3 = !{i32 0, !"air.buffer", !"air.location_index", i32 0, i32 1, !"air.read_write", !"air.address_space", i32 1, !"air.arg_type_name", !"uchar*", !"air.arg_name", !"buf"}
!4 = !{void (i8 addrspace(1)*)* @mis_rmw_fix, !1, !2}
"""
    ll = tmp_path / "mis_rmw.ll"
    ll.write_text(ir)
    bufs = [_buf(0, bytes(16))]
    _run_and_verify(tmp_path, ll, "mis_rmw_bug", bufs, expect_mis=True)
    _run_and_verify(tmp_path, ll, "mis_rmw_fix", bufs, expect_mis=False)


@pytest.mark.toolchain
def test_c8_misaligned_metal_air_atomic_verified(tmp_path: Path) -> None:
    """Misaligned Metal atomic_fetch_add_explicit (air.atomic.global.add.u.i32) is DEFINITE and
    confirmed VERIFIED by airlean-check; aligned offset is clean."""
    src = """
#include <metal_stdlib>
using namespace metal;

kernel void mis_air_atomic_bug(device uchar *buf [[buffer(0)]]) {
    device atomic_uint *p = reinterpret_cast<device atomic_uint *>(buf + 2);
    atomic_fetch_add_explicit(p, 1u, memory_order_relaxed);
}

kernel void mis_air_atomic_fix(device uchar *buf [[buffer(0)]]) {
    device atomic_uint *p = reinterpret_cast<device atomic_uint *>(buf + 4);
    atomic_fetch_add_explicit(p, 1u, memory_order_relaxed);
}
"""
    mp = tmp_path / "mis_air_atomic.metal"
    mp.write_text(src)
    ll = compile_metal(mp)
    bufs = [_buf(0, bytes(16))]
    _run_and_verify(tmp_path, ll, "mis_air_atomic_bug", bufs, expect_mis=True)
    _run_and_verify(tmp_path, ll, "mis_air_atomic_fix", bufs, expect_mis=False)


def test_c8_misaligned_private_alloca_verified(tmp_path: Path) -> None:
    """Misaligned load/store on a thread-private alloca (addrspace(0)) at offset +1 with align 4
    is DEFINITE and confirmed VERIFIED by airlean-check; aligned offset +4 is clean."""
    ir = """
define void @mis_alloca_bug(i32 addrspace(1)* %out) {
entry:
  %buf = alloca [8 x i8], align 4
  %b0 = bitcast [8 x i8]* %buf to i8*
  %p1 = getelementptr i8, i8* %b0, i64 1
  %pi = bitcast i8* %p1 to i32*
  store i32 7, i32* %pi, align 4
  %v = load i32, i32* %pi, align 4
  store i32 %v, i32 addrspace(1)* %out, align 4
  ret void
}

define void @mis_alloca_fix(i32 addrspace(1)* %out) {
entry:
  %buf = alloca [8 x i8], align 4
  %b0 = bitcast [8 x i8]* %buf to i8*
  %p4 = getelementptr i8, i8* %b0, i64 4
  %pi = bitcast i8* %p4 to i32*
  store i32 7, i32* %pi, align 4
  %v = load i32, i32* %pi, align 4
  store i32 %v, i32 addrspace(1)* %out, align 4
  ret void
}

!air.kernel = !{!0, !4}
!0 = !{void (i32 addrspace(1)*)* @mis_alloca_bug, !1, !2}
!1 = !{}
!2 = !{!3}
!3 = !{i32 0, !"air.buffer", !"air.location_index", i32 0, i32 1, !"air.read_write", !"air.address_space", i32 1, !"air.arg_type_name", !"int*", !"air.arg_name", !"out"}
!4 = !{void (i32 addrspace(1)*)* @mis_alloca_fix, !1, !2}
"""
    ll = tmp_path / "mis_alloca.ll"
    ll.write_text(ir)
    bufs = [_buf(0, bytes(16))]
    _run_and_verify(tmp_path, ll, "mis_alloca_bug", bufs, expect_mis=True)
    _run_and_verify(tmp_path, ll, "mis_alloca_fix", bufs, expect_mis=False)
