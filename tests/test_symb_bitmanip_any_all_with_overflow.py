"""Tests for #98 (J1): Stage C symbolic support for bit-manipulation intrinsics
(popcount, clz, ctz, reverse_bits, bswap, extract_bits, insert_bits), air.any / air.all,
and llvm.{uadd,usub,sadd,ssub,umul,smul}.with.overflow."""
from __future__ import annotations

from pathlib import Path

import numpy as np
import pytest

from airlean.air.compile import compile_metal
from airlean.dispatch import DEFINITE, BufferBinding, Dispatch
from airlean.symb import check_all_threads

pytestmark = [pytest.mark.lean]

METAL_SRC = """
#include <metal_stdlib>
using namespace metal;

// popcount: tid=31 has popcount(31)==5; buffer has 5 elements -> out[5] is OOB
kernel void popcount_bug(device uint* out [[buffer(0)]],
                         uint tid [[thread_position_in_grid]]) {
  uint c = popcount(tid);
  if (tid < 64u) out[c] = tid;
}

kernel void popcount_ok(device uint* out [[buffer(0)]],
                        uint tid [[thread_position_in_grid]]) {
  uint c = popcount(tid);
  if (tid < 31u) out[c] = tid;
}

// clz: for tid in [32, 63], clz(tid) == 26 -> out[26] is OOB for size 26
kernel void clz_bug(device uint* out [[buffer(0)]],
                    uint tid [[thread_position_in_grid]]) {
  uint z = clz(tid | 32u);
  if (tid < 64u) out[z] = tid;
}

kernel void clz_ok(device uint* out [[buffer(0)]],
                   uint tid [[thread_position_in_grid]]) {
  uint z = clz(tid | 32u);
  if (tid < 64u && z < 26u) out[z] = tid;
}

// ctz: for tid == 16, ctz(16) == 4 -> out[4] is OOB for size 4
kernel void ctz_bug(device uint* out [[buffer(0)]],
                    uint tid [[thread_position_in_grid]]) {
  uint z = ctz(tid + 1u);
  if (tid < 32u) out[z] = tid;
}

kernel void ctz_ok(device uint* out [[buffer(0)]],
                   uint tid [[thread_position_in_grid]]) {
  uint z = ctz((tid % 8u) + 1u);
  if (tid < 32u) out[z] = tid;
}

// extract_bits: extract 4 bits at offset 2 -> values 0..15; buffer has 15 elements -> OOB at 15
kernel void extract_bits_bug(device uint* out [[buffer(0)]],
                             uint tid [[thread_position_in_grid]]) {
  uint e = extract_bits(tid, 2u, 4u);
  if (tid < 64u) out[e] = tid;
}

kernel void extract_bits_ok(device uint* out [[buffer(0)]],
                            uint tid [[thread_position_in_grid]]) {
  uint e = extract_bits(tid, 2u, 4u);
  if (tid < 60u) out[e] = tid;
}

// insert_bits: insert 2 bits of tid at offset 2 into 0 -> values 0,4,8,12; buffer has 12 elems -> OOB at 12
kernel void insert_bits_bug(device uint* out [[buffer(0)]],
                            uint tid [[thread_position_in_grid]]) {
  uint v = insert_bits(0u, tid, 2u, 2u);
  if (tid < 16u) out[v] = tid;
}

kernel void insert_bits_ok(device uint* out [[buffer(0)]],
                           uint tid [[thread_position_in_grid]]) {
  uint v = insert_bits(0u, tid & 1u, 2u, 2u);
  if (tid < 16u) out[v] = tid;
}

// reverse_bits: reverse_bits(tid) >> 28 gives 0..15; buffer has 15 elems -> OOB when low 4 bits are 15
kernel void reverse_bits_bug(device uint* out [[buffer(0)]],
                             uint tid [[thread_position_in_grid]]) {
  uint r = reverse_bits(tid) >> 28u;
  if (tid < 16u) out[r] = tid;
}

kernel void reverse_bits_ok(device uint* out [[buffer(0)]],
                            uint tid [[thread_position_in_grid]]) {
  uint r = reverse_bits(tid & 7u) >> 28u;
  if (tid < 16u) out[r] = tid;
}

// air.any / air.all on bool2 vector
kernel void any_bug(device uint* out [[buffer(0)]],
                    uint tid [[thread_position_in_grid]]) {
  bool2 b = bool2(tid == 17u, tid == 33u);
  if (any(b)) out[10] = tid;
}

kernel void any_ok(device uint* out [[buffer(0)]],
                   uint tid [[thread_position_in_grid]]) {
  bool2 b = bool2(tid > 100u, tid > 200u);
  if (any(b)) out[10] = tid;
}

kernel void all_bug(device uint* out [[buffer(0)]],
                    uint tid [[thread_position_in_grid]]) {
  bool2 b = bool2(tid >= 20u, tid <= 20u);
  if (all(b)) out[10] = tid;
}

kernel void all_ok(device uint* out [[buffer(0)]],
                   uint tid [[thread_position_in_grid]]) {
  bool2 b = bool2(tid > 30u, tid < 10u);
  if (all(b)) out[10] = tid;
}
"""


def _disp(kernel: str, grid: int, tpt: int, n_elems: int) -> Dispatch:
    buf = np.zeros(n_elems, dtype=np.uint32).tobytes()
    return Dispatch(
        kernel=kernel,
        dispatch_kind="threadgroups",
        grid=(grid, 1, 1),
        threads_per_threadgroup=(tpt, 1, 1),
        buffers=[BufferBinding(0, len(buf), data=buf, data_valid=True)],
        bytes_args=[],
    )


@pytest.mark.toolchain
@pytest.mark.parametrize("bug_k,ok_k,n_elems", [
    ("popcount_bug", "popcount_ok", 5),
    ("clz_bug", "clz_ok", 26),
    ("ctz_bug", "ctz_ok", 4),
    ("extract_bits_bug", "extract_bits_ok", 15),
    ("insert_bits_bug", "insert_bits_ok", 12),
    ("reverse_bits_bug", "reverse_bits_ok", 15),
    ("any_bug", "any_ok", 10),
    ("all_bug", "all_ok", 10),
])
def test_stage_c_metal_bitmanip_and_any_all(tmp_path: Path, bug_k: str, ok_k: str, n_elems: int):
    src = tmp_path / "j1_cases.metal"
    src.write_text(METAL_SRC)
    ll = str(compile_metal(src))

    r_bug = check_all_threads(ll, _disp(bug_k, 4, 16, n_elems), use_cache=False)
    assert r_bug.verdict == "violation-confirmed", (bug_k, r_bug.verdict, r_bug.stats, r_bug.findings)
    assert any(f.tier == DEFINITE and f.kind == "oob-write" for f in r_bug.findings)

    r_ok = check_all_threads(ll, _disp(ok_k, 4, 16, n_elems), use_cache=False)
    assert r_ok.verdict == "safe-for-this-launch", (ok_k, r_ok.verdict, r_ok.stats, r_ok.findings)
    assert r_ok.findings == []


LLVM_INTR_LL = """
target datalayout = "e-p:64:64:64-i1:8:8-i8:8:8-i16:16:16-i32:32:32-i64:64:64-f32:32:32"
target triple = "air64-apple-macosx15.0.0"

declare i32 @llvm.bswap.i32(i32)
declare { i32, i1 } @llvm.uadd.with.overflow.i32(i32, i32)
declare { i32, i1 } @llvm.umul.with.overflow.i32(i32, i32)
declare { i32, i1 } @llvm.sadd.with.overflow.i32(i32, i32)
declare i32 @llvm.ctlz.i32(i32, i1)

define void @bswap_bug(i32 addrspace(1)* %out, i32 %tid) {
entry:
  %sw = call i32 @llvm.bswap.i32(i32 %tid)
  %hit = icmp eq i32 %sw, 285212672
  br i1 %hit, label %bad, label %done
bad:
  %p = getelementptr inbounds i32, i32 addrspace(1)* %out, i64 8
  store i32 %tid, i32 addrspace(1)* %p, align 4
  br label %done
done:
  ret void
}

define void @bswap_ok(i32 addrspace(1)* %out, i32 %tid) {
entry:
  %sw = call i32 @llvm.bswap.i32(i32 %tid)
  %hit = icmp eq i32 %sw, 285212673
  br i1 %hit, label %bad, label %done
bad:
  %p = getelementptr inbounds i32, i32 addrspace(1)* %out, i64 8
  store i32 %tid, i32 addrspace(1)* %p, align 4
  br label %done
done:
  ret void
}

define void @uadd_ovf_bug(i32 addrspace(1)* %out, i32 %tid) {
entry:
  %r = call { i32, i1 } @llvm.uadd.with.overflow.i32(i32 %tid, i32 -16)
  %ov = extractvalue { i32, i1 } %r, 1
  br i1 %ov, label %bad, label %done
bad:
  %p = getelementptr inbounds i32, i32 addrspace(1)* %out, i64 8
  store i32 %tid, i32 addrspace(1)* %p, align 4
  br label %done
done:
  ret void
}

define void @uadd_ovf_ok(i32 addrspace(1)* %out, i32 %tid) {
entry:
  %r = call { i32, i1 } @llvm.uadd.with.overflow.i32(i32 %tid, i32 100)
  %ov = extractvalue { i32, i1 } %r, 1
  br i1 %ov, label %bad, label %done
bad:
  %p = getelementptr inbounds i32, i32 addrspace(1)* %out, i64 8
  store i32 %tid, i32 addrspace(1)* %p, align 4
  br label %done
done:
  ret void
}

define void @umul_ovf_bug(i32 addrspace(1)* %out, i32 %tid) {
entry:
  %r = call { i32, i1 } @llvm.umul.with.overflow.i32(i32 %tid, i32 268435456)
  %ov = extractvalue { i32, i1 } %r, 1
  br i1 %ov, label %bad, label %done
bad:
  %p = getelementptr inbounds i32, i32 addrspace(1)* %out, i64 8
  store i32 %tid, i32 addrspace(1)* %p, align 4
  br label %done
done:
  ret void
}

define void @umul_ovf_ok(i32 addrspace(1)* %out, i32 %tid) {
entry:
  %r = call { i32, i1 } @llvm.umul.with.overflow.i32(i32 %tid, i32 4)
  %ov = extractvalue { i32, i1 } %r, 1
  br i1 %ov, label %bad, label %done
bad:
  %p = getelementptr inbounds i32, i32 addrspace(1)* %out, i64 8
  store i32 %tid, i32 addrspace(1)* %p, align 4
  br label %done
done:
  ret void
}

!air.kernel = !{!0, !1, !2, !3, !4, !5}
!0 = !{void (i32 addrspace(1)*, i32)* @bswap_bug, !10, !11}
!1 = !{void (i32 addrspace(1)*, i32)* @bswap_ok, !10, !11}
!2 = !{void (i32 addrspace(1)*, i32)* @uadd_ovf_bug, !10, !11}
!3 = !{void (i32 addrspace(1)*, i32)* @uadd_ovf_ok, !10, !11}
!4 = !{void (i32 addrspace(1)*, i32)* @umul_ovf_bug, !10, !11}
!5 = !{void (i32 addrspace(1)*, i32)* @umul_ovf_ok, !10, !11}
!10 = !{}
!11 = !{!12, !13}
!12 = !{i32 0, !"air.buffer", !"air.location_index", i32 0, i32 1, !"air.read_write", !"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4, !"air.arg_type_name", !"uint", !"air.arg_name", !"out"}
!13 = !{i32 1, !"air.thread_position_in_grid", !"air.arg_type_name", !"uint", !"air.arg_name", !"tid"}
"""


@pytest.mark.parametrize("bug_k,ok_k", [
    ("bswap_bug", "bswap_ok"),
    ("uadd_ovf_bug", "uadd_ovf_ok"),
    ("umul_ovf_bug", "umul_ovf_ok"),
])
def test_stage_c_llvm_bswap_and_with_overflow(tmp_path: Path, bug_k: str, ok_k: str):
    ll = tmp_path / "j1_llvm.ll"
    ll.write_text(LLVM_INTR_LL)

    # 4 threadgroups x 16 threads = 64 threads (tid in 0..63):
    # bswap(17) == 17 << 24 == 285212672
    # uadd(tid, -16 = 0xFFFFFFF0) overflows for tid >= 16
    # umul(tid, 2^28) overflows for tid >= 16
    r_bug = check_all_threads(str(ll), _disp(bug_k, 4, 16, 8), use_cache=False)
    assert r_bug.verdict == "violation-confirmed", (bug_k, r_bug.verdict, r_bug.stats, r_bug.findings)
    assert any(f.tier == DEFINITE and f.kind == "oob-write" for f in r_bug.findings)

    r_ok = check_all_threads(str(ll), _disp(ok_k, 4, 16, 8), use_cache=False)
    assert r_ok.verdict == "safe-for-this-launch", (ok_k, r_ok.verdict, r_ok.stats, r_ok.findings)
    assert r_ok.findings == []
