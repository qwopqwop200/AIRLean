"""F8: i128 integers, <N x i1> bitcast/memory encoding, and aggregate freeze across sem_ref,
Lean Stage B, airlean-check, and coveragecheck."""
from __future__ import annotations

import struct
from pathlib import Path

import pytest

from air_ref import air_file
from air_ref.parse import load_kernel
from airlean import coverage, leanstageb
from airlean.dispatch import DEFINITE, BufferBinding, Dispatch
from airlean.pipeline import analyze_dispatch
from sem_ref import run_dispatch as sem_run
from test_leanstageb import _view

pytestmark = pytest.mark.lean


@pytest.fixture(scope="module", autouse=True)
def built() -> None:
    leanstageb.ready()


def _buf(index: int, data: bytes, bid: str = "") -> BufferBinding:
    return BufferBinding(index=index, buffer_id=bid or f"b{index}", length=len(data), data=data, data_valid=True)


def _both(ll: Path, kernel: str, buffers: list[BufferBinding], grid=(1, 1, 1)):
    d = Dispatch(
        kernel=kernel,
        library_kind="ir",
        source=str(ll),
        dispatch_kind="threads",
        grid=grid,
        threads_per_threadgroup=grid,
        buffers=buffers,
        origin="test:f8",
    )
    m = load_kernel(str(ll), kernel)
    return d, sem_run(m, d, tg_sample="all"), leanstageb.run_dispatch(air_file(m), d, tg_sample="all")


def _coverage_blocked(ll: Path, kernel: str) -> list[str]:
    rep = coverage.lean_support([(ll, [kernel])])[0]
    assert isinstance(rep, dict), rep
    return rep[kernel]


def test_f8_i128_arithmetic_load_store_bitcast_and_intrinsics(tmp_path: Path) -> None:
    """i128 constants, arithmetic, shifts, casts, 16-byte load/store, bitcast <2 x i64>,
    float conversions, and LLVM i128 intrinsics catch DEFINITE OOB and stay clean when fixed."""
    ir = """
declare { i128, i1 } @llvm.uadd.with.overflow.i128(i128, i128)
declare i128 @llvm.fshl.i128(i128, i128, i128)
declare i128 @llvm.ctlz.i128(i128, i1)

define void @i128_kernel(i128 addrspace(1)* %in, i32 addrspace(1)* %out) {
entry:
  %v = load i128, i128 addrspace(1)* %in, align 16
  %hi = lshr i128 %v, 64
  %lo = and i128 %v, 18446744073709551615
  %mul = mul i128 %hi, %lo
  %sum = add i128 %mul, 1
  %ovf_res = call { i128, i1 } @llvm.uadd.with.overflow.i128(i128 %sum, i128 1)
  %s2 = extractvalue { i128, i1 } %ovf_res, 0
  %rot = call i128 @llvm.fshl.i128(i128 %s2, i128 %s2, i128 0)
  %lz = call i128 @llvm.ctlz.i128(i128 %rot, i1 false)
  %vec = bitcast i128 %rot to <2 x i64>
  %back = bitcast <2 x i64> %vec to i128
  %f = uitofp i128 %back to float
  %back_i = fptoui float %f to i128
  %ok = icmp eq i128 %back_i, %rot
  %ok_z = zext i1 %ok to i128
  %zero_lz = icmp ule i128 %lz, 128
  %z2 = zext i1 %zero_lz to i128
  %idx128 = add i128 %back_i, %ok_z
  %idx128b = sub i128 %idx128, %z2
  %idx = trunc i128 %idx128b to i32
  %p = getelementptr i32, i32 addrspace(1)* %out, i32 %idx
  store i32 42, i32 addrspace(1)* %p, align 4
  ret void
}

!air.kernel = !{!0}
!0 = !{void (i128 addrspace(1)*, i32 addrspace(1)*)* @i128_kernel, !1, !2}
!1 = !{}
!2 = !{!3, !4}
!3 = !{i32 0, !"air.buffer", !"air.location_index", i32 0, i32 1, !"air.read", !"air.address_space", i32 1, !"air.arg_type_name", !"i128*", !"air.arg_name", !"in"}
!4 = !{i32 1, !"air.buffer", !"air.location_index", i32 1, i32 1, !"air.read_write", !"air.address_space", i32 1, !"air.arg_type_name", !"uint*", !"air.arg_name", !"out"}
"""
    ll = tmp_path / "i128_test.ll"
    ll.write_text(ir)
    assert _coverage_blocked(ll, "i128_kernel") == []

    # Buggy: lo=3, hi=4 -> mul=12, +1+1=14 -> out[14] on 4-elem out buffer -> DEFINITE oob-write
    in_bug = struct.pack("<2Q", 3, 4)
    d_b, want_b, got_b = _both(ll, "i128_kernel", [_buf(0, in_bug, "in"), _buf(1, bytes(16), "out")])
    assert not want_b.unsupported and not got_b.unsupported, (want_b.unsupported, got_b.unsupported)
    assert [(f.kind, f.tier) for f in got_b.findings] == [("oob-write", DEFINITE)]
    assert _view(got_b) == _view(want_b)

    rep = analyze_dispatch(d_b, None)
    assert rep.unsupported is None
    (f,) = [f for f in rep.findings if f.kind == "oob-write"]
    assert f.tier == DEFINITE and f.details["lean_monitor"] == DEFINITE, f.details

    # Fixed: lo=1, hi=1 -> mul=1, +1+1=3 -> out[3] in 4-elem buffer -> clean
    in_ok = struct.pack("<2Q", 1, 1)
    _, want_f, got_f = _both(ll, "i128_kernel", [_buf(0, in_ok, "in"), _buf(1, bytes(16), "out")])
    assert not want_f.unsupported and not got_f.unsupported
    assert got_f.findings == [] and want_f.findings == []


def test_f8_vec_i1_bitcast_and_memory_encoding(tmp_path: Path) -> None:
    """<8 x i1> packed memory load/store and bitcast to/from i8 round-trip bit-exactingly,
    catching DEFINITE OOB and staying clean when fixed."""
    ir = """
define void @vec_i1_kernel(i8 addrspace(1)* %in, i32 addrspace(1)* %out) {
entry:
  %slot = alloca <8 x i1>, align 1
  %b = load i8, i8 addrspace(1)* %in, align 1
  %v = bitcast i8 %b to <8 x i1>
  store <8 x i1> %v, <8 x i1>* %slot, align 1
  %v2 = load <8 x i1>, <8 x i1>* %slot, align 1
  %b2 = bitcast <8 x i1> %v2 to i8
  %idx = zext i8 %b2 to i32
  %p = getelementptr i32, i32 addrspace(1)* %out, i32 %idx
  store i32 99, i32 addrspace(1)* %p, align 4
  ret void
}

!air.kernel = !{!0}
!0 = !{void (i8 addrspace(1)*, i32 addrspace(1)*)* @vec_i1_kernel, !1, !2}
!1 = !{}
!2 = !{!3, !4}
!3 = !{i32 0, !"air.buffer", !"air.location_index", i32 0, i32 1, !"air.read", !"air.address_space", i32 1, !"air.arg_type_name", !"uchar*", !"air.arg_name", !"in"}
!4 = !{i32 1, !"air.buffer", !"air.location_index", i32 1, i32 1, !"air.read_write", !"air.address_space", i32 1, !"air.arg_type_name", !"uint*", !"air.arg_name", !"out"}
"""
    ll = tmp_path / "vec_i1.ll"
    ll.write_text(ir)
    assert _coverage_blocked(ll, "vec_i1_kernel") == []

    # Buggy: byte 0b00001010 = 10 -> out[10] on 4-elem out buffer -> DEFINITE oob-write
    d_b, want_b, got_b = _both(ll, "vec_i1_kernel", [_buf(0, bytes([10]), "in"), _buf(1, bytes(16), "out")])
    assert not want_b.unsupported and not got_b.unsupported, (want_b.unsupported, got_b.unsupported)
    assert [(f.kind, f.tier) for f in got_b.findings] == [("oob-write", DEFINITE)]
    assert _view(got_b) == _view(want_b)

    rep = analyze_dispatch(d_b, None)
    assert rep.unsupported is None
    (f,) = [f for f in rep.findings if f.kind == "oob-write"]
    assert f.tier == DEFINITE and f.details["lean_monitor"] == DEFINITE, f.details

    # Fixed: byte 0b00000011 = 3 -> out[3] in bounds -> clean
    _, want_f, got_f = _both(ll, "vec_i1_kernel", [_buf(0, bytes([3]), "in"), _buf(1, bytes(16), "out")])
    assert not want_f.unsupported and not got_f.unsupported
    assert got_f.findings == [] and want_f.findings == []


def test_f8_aggregate_freeze_buggy_and_fixed(tmp_path: Path) -> None:
    """freeze on struct/array aggregates recursively freezes poison/undef leaves while preserving
    exact fields (no unsupported stop, DEFINITE OOB on exact field, no false poison-use)."""
    ir = """
define void @agg_freeze_kernel(i32 addrspace(1)* %in, i32 addrspace(1)* %out) {
entry:
  %x = load i32, i32 addrspace(1)* %in, align 4
  %s0 = insertvalue { i32, i32 } { i32 poison, i32 0 }, i32 %x, 1
  %sf = freeze { i32, i32 } %s0
  %p0 = extractvalue { i32, i32 } %sf, 0
  %idx = extractvalue { i32, i32 } %sf, 1
  %zero_check = icmp eq i32 %p0, %p0
  br i1 %zero_check, label %go, label %done
go:
  %p = getelementptr i32, i32 addrspace(1)* %out, i32 %idx
  store i32 1, i32 addrspace(1)* %p, align 4
  br label %done
done:
  ret void
}

!air.kernel = !{!0}
!0 = !{void (i32 addrspace(1)*, i32 addrspace(1)*)* @agg_freeze_kernel, !1, !2}
!1 = !{}
!2 = !{!3, !4}
!3 = !{i32 0, !"air.buffer", !"air.location_index", i32 0, i32 1, !"air.read", !"air.address_space", i32 1, !"air.arg_type_name", !"uint*", !"air.arg_name", !"in"}
!4 = !{i32 1, !"air.buffer", !"air.location_index", i32 1, i32 1, !"air.read_write", !"air.address_space", i32 1, !"air.arg_type_name", !"uint*", !"air.arg_name", !"out"}
"""
    ll = tmp_path / "agg_freeze.ll"
    ll.write_text(ir)
    assert _coverage_blocked(ll, "agg_freeze_kernel") == []

    # Buggy: in[0]=10 -> field 1 is exact 10 -> out[10] on 4-elem buffer -> DEFINITE oob-write
    # (and field 0 was frozen poison, so icmp %p0, %p0 must NOT report poison-use!)
    d_b, want_b, got_b = _both(ll, "agg_freeze_kernel", [_buf(0, struct.pack("<I", 10), "in"), _buf(1, bytes(16), "out")])
    assert not want_b.unsupported and not got_b.unsupported, (want_b.unsupported, got_b.unsupported)
    assert [(f.kind, f.tier) for f in got_b.findings] == [("oob-write", DEFINITE)]
    assert _view(got_b) == _view(want_b)

    # Fixed: in[0]=2 -> out[2] in bounds -> 0 findings (no poison-use on frozen field 0!)
    _, want_f, got_f = _both(ll, "agg_freeze_kernel", [_buf(0, struct.pack("<I", 2), "in"), _buf(1, bytes(16), "out")])
    assert not want_f.unsupported and not got_f.unsupported
    assert got_f.findings == [] and want_f.findings == []
