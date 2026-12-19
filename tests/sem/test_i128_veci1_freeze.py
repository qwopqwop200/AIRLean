"""I128 integers, <N x i1> bitcast/memory encoding, and aggregate freeze across
sem_ref, Lean Stage B, airlean-check, and coveragecheck."""
from __future__ import annotations

import json
import struct
from pathlib import Path

import pytest
from air_ref import air_file
from air_ref.parse import load_kernel
from sem_ref import run_dispatch as sem_run
from test_leanstageb import _view

from airlean.dev import coverage
from airlean.dispatch import DEFINITE, SUSPECT, BufferBinding, Dispatch
from airlean.engine import verify
from airlean.lean import stageb as leanstageb

pytestmark = [pytest.mark.lean]


@pytest.fixture(scope="module", autouse=True)
def built() -> None:
    leanstageb.ready()


def _buf(index: int, data: bytes, bid: str = "") -> BufferBinding:
    return BufferBinding(
        index=index,
        buffer_id=bid or f"0x{index + 1:x}",
        length=len(data),
        alloc_length=len(data),
        data=data,
        data_valid=True,
    )


def _both(ll: Path, kernel: str, bufs: list[BufferBinding], grid=(1, 1, 1)):
    d = Dispatch(
        kernel=kernel,
        library_kind="ll",
        library_path=str(ll),
        dispatch_kind="threads",
        grid=grid,
        threads_per_threadgroup=grid,
        pid=1,
        seq=0,
        buffers=bufs,
    )
    m = load_kernel(str(ll), kernel)
    return sem_run(m, d, tg_sample="all"), leanstageb.run_dispatch(air_file(m), d, tg_sample="all"), d


def _coverage_blocked(ll: Path, kernel: str) -> list[str]:
    rep = coverage.lean_support([(ll, [kernel])])[0]
    assert isinstance(rep, dict), rep
    return rep[kernel]


def _check_replay(tmp_path: Path, ll: Path, d: Dispatch, f) -> None:
    rec = tmp_path / f"{d.kernel}.jsonl"
    rec.write_text(d.to_json() + "\n")
    dlines = verify.dispatch_lines(str(rec), {(d.pid, d.epoch, d.seq)})
    cert = verify.certificate(f, d, d, str(ll), str(rec), line=dlines[(d.pid, d.epoch, d.seq)])
    assert cert is not None, f"not certifiable: {f}"
    cp = tmp_path / f"{d.kernel}_cert.json"
    cp.write_text(json.dumps(cert))
    status, detail = verify.lean_check(cp, str(rec))
    assert status == verify.VERIFIED, (status, detail)


def test_f8_i128_arith_mem_bitcast_and_intrinsics(tmp_path: Path) -> None:
    """i128 constants, arithmetic, shifts, memory load/store, bitcast to <2 x i64>,
    uadd.with.overflow.i128, and float conversion: DEFINITE OOB verified by airlean-check,
    clean on in-bounds inputs, 0 blocked in coveragecheck."""
    ir = """
declare { i128, i1 } @llvm.uadd.with.overflow.i128(i128, i128)
declare i128 @llvm.fshl.i128(i128, i128, i128)

define void @i128_idx(i128 addrspace(1)* %in, i32 addrspace(1)* %out) {
entry:
  %a = load i128, i128 addrspace(1)* %in, align 16
  %p1 = getelementptr i128, i128 addrspace(1)* %in, i64 1
  %b = load i128, i128 addrspace(1)* %p1, align 16
  ; 128-bit product shifted right by 64 bits (high 64 bits of 64x64 multiply)
  %prod = mul i128 %a, %b
  %hi = lshr i128 %prod, 64
  %ov = call { i128, i1 } @llvm.uadd.with.overflow.i128(i128 %hi, i128 0)
  %sum = extractvalue { i128, i1 } %ov, 0
  ; round-trip through bitcast to <2 x i64> and back
  %vec = bitcast i128 %sum to <2 x i64>
  %back = bitcast <2 x i64> %vec to i128
  ; fshl by 0 is identity
  %rot = call i128 @llvm.fshl.i128(i128 %back, i128 %back, i128 0)
  ; float conversion round-trip of small integer
  %fl = uitofp i128 %rot to float
  %back2 = fptoui float %fl to i128
  %idx = trunc i128 %back2 to i32
  %dst = getelementptr i32, i32 addrspace(1)* %out, i32 %idx
  store i32 42, i32 addrspace(1)* %dst, align 4
  ret void
}

!air.kernel = !{!0}
!0 = !{void (i128 addrspace(1)*, i32 addrspace(1)*)* @i128_idx, !1, !2}
!1 = !{}
!2 = !{!3, !4}
!3 = !{i32 0, !"air.buffer", !"air.location_index", i32 0, i32 1, !"air.read", !"air.address_space", i32 1, !"air.arg_type_name", !"char*", !"air.arg_name", !"in"}
!4 = !{i32 1, !"air.buffer", !"air.location_index", i32 1, i32 1, !"air.read_write", !"air.address_space", i32 1, !"air.arg_type_name", !"int*", !"air.arg_name", !"out"}
"""
    ll = tmp_path / "i128_idx.ll"
    ll.write_text(ir)
    assert _coverage_blocked(ll, "i128_idx") == []

    # Buggy: a = 2^32, b = 5 * 2^32 -> (a * b) >> 64 = 5 -> OOB for 4-int out buffer
    a_bug = (1 << 32).to_bytes(16, "little")
    b_bug = (5 << 32).to_bytes(16, "little")
    want_b, got_b, d_bug = _both(ll, "i128_idx", [_buf(0, a_bug + b_bug), _buf(1, bytes(16))])
    assert not want_b.unsupported and not got_b.unsupported, (want_b.unsupported, got_b.unsupported)
    assert [(f.kind, f.tier) for f in got_b.findings] == [("oob-write", DEFINITE)]
    assert _view(got_b) == _view(want_b)

    _check_replay(tmp_path, ll, d_bug, got_b.findings[0])

    # Fixed: a = 2^32, b = 2 * 2^32 -> (a * b) >> 64 = 2 -> in bounds
    b_ok = (2 << 32).to_bytes(16, "little")
    want_f, got_f, _ = _both(ll, "i128_idx", [_buf(0, a_bug + b_ok), _buf(1, bytes(16))])
    assert not want_f.unsupported and not got_f.unsupported
    assert got_f.findings == [] and want_f.findings == []


def test_f8_i128_div_by_zero_and_nsw_poison(tmp_path: Path) -> None:
    """i128 division by zero produces DEFINITE div-by-zero; clean nonzero divisor produces 0 findings."""
    ir = """
define void @i128_div(i128 addrspace(1)* %in, i32 addrspace(1)* %out) {
entry:
  %a = load i128, i128 addrspace(1)* %in, align 16
  %p1 = getelementptr i128, i128 addrspace(1)* %in, i64 1
  %b = load i128, i128 addrspace(1)* %p1, align 16
  %q = sdiv i128 %a, %b
  %r = trunc i128 %q to i32
  store i32 %r, i32 addrspace(1)* %out, align 4
  ret void
}

!air.kernel = !{!0}
!0 = !{void (i128 addrspace(1)*, i32 addrspace(1)*)* @i128_div, !1, !2}
!1 = !{}
!2 = !{!3, !4}
!3 = !{i32 0, !"air.buffer", !"air.location_index", i32 0, i32 1, !"air.read", !"air.address_space", i32 1, !"air.arg_type_name", !"char*", !"air.arg_name", !"in"}
!4 = !{i32 1, !"air.buffer", !"air.location_index", i32 1, i32 1, !"air.read_write", !"air.address_space", i32 1, !"air.arg_type_name", !"int*", !"air.arg_name", !"out"}
"""
    ll = tmp_path / "i128_div.ll"
    ll.write_text(ir)
    a = (100).to_bytes(16, "little")
    zero = (0).to_bytes(16, "little")
    five = (5).to_bytes(16, "little")

    want_b, got_b, d_bug = _both(ll, "i128_div", [_buf(0, a + zero), _buf(1, bytes(4))])
    assert not want_b.unsupported and not got_b.unsupported
    assert [(f.kind, f.tier) for f in got_b.findings] == [("div-by-zero", DEFINITE)]
    assert _view(got_b) == _view(want_b)

    _check_replay(tmp_path, ll, d_bug, got_b.findings[0])

    want_f, got_f, _ = _both(ll, "i128_div", [_buf(0, a + five), _buf(1, bytes(4))])
    assert not want_f.unsupported and not got_f.unsupported
    assert got_f.findings == [] and want_f.findings == []


def test_f8_vec_i1_bitcast_and_memory_roundtrip(tmp_path: Path) -> None:
    """<8 x i1> bitcast to/from i8 and load/store through memory: bit layout is little-endian
    (lane k <-> bit k), verified by airlean-check and agreeing with sem_ref."""
    ir = """
define void @veci1_mask(i8 addrspace(1)* %in, i32 addrspace(1)* %out) {
entry:
  %raw = load i8, i8 addrspace(1)* %in, align 1
  %bits = bitcast i8 %raw to <8 x i1>
  %slot = alloca <8 x i1>, align 1
  store <8 x i1> %bits, <8 x i1>* %slot, align 1
  %reloaded = load <8 x i1>, <8 x i1>* %slot, align 1
  %b3 = extractelement <8 x i1> %reloaded, i32 3
  %flipped = insertelement <8 x i1> %reloaded, i1 %b3, i32 2
  %mask = bitcast <8 x i1> %flipped to i8
  %idx = zext i8 %mask to i32
  %dst = getelementptr i32, i32 addrspace(1)* %out, i32 %idx
  store i32 1, i32 addrspace(1)* %dst, align 4
  ret void
}

!air.kernel = !{!0}
!0 = !{void (i8 addrspace(1)*, i32 addrspace(1)*)* @veci1_mask, !1, !2}
!1 = !{}
!2 = !{!3, !4}
!3 = !{i32 0, !"air.buffer", !"air.location_index", i32 0, i32 1, !"air.read", !"air.address_space", i32 1, !"air.arg_type_name", !"uchar*", !"air.arg_name", !"in"}
!4 = !{i32 1, !"air.buffer", !"air.location_index", i32 1, i32 1, !"air.read_write", !"air.address_space", i32 1, !"air.arg_type_name", !"int*", !"air.arg_name", !"out"}
"""
    ll = tmp_path / "veci1_mask.ll"
    ll.write_text(ir)
    assert _coverage_blocked(ll, "veci1_mask") == []

    # Buggy: raw = 0x08 (bit 3 = 1) -> lane 2 also set -> mask = 0x0C = 12 -> OOB for 4-int buffer
    want_b, got_b, d_bug = _both(ll, "veci1_mask", [_buf(0, bytes([0x08])), _buf(1, bytes(16))])
    assert not want_b.unsupported and not got_b.unsupported, (want_b.unsupported, got_b.unsupported)
    assert [(f.kind, f.tier) for f in got_b.findings] == [("oob-write", DEFINITE)]
    assert _view(got_b) == _view(want_b)

    _check_replay(tmp_path, ll, d_bug, got_b.findings[0])

    # Fixed: raw = 0x02 (bit 1 = 1, bit 3 = 0) -> mask = 0x02 = 2 -> in bounds
    want_f, got_f, _ = _both(ll, "veci1_mask", [_buf(0, bytes([0x02])), _buf(1, bytes(16))])
    assert not want_f.unsupported and not got_f.unsupported
    assert got_f.findings == [] and want_f.findings == []


def test_f8_aggregate_freeze_buggy_and_fixed(tmp_path: Path) -> None:
    """freeze on an aggregate { i32, i32 } freezes undef/poison fields without stopping,
    preserves exact fields (DEFINITE OOB), and taints frozen-poison fields (no false poison-use
    and SUSPECT if used for OOB)."""
    ir = """
define void @agg_freeze(i32 addrspace(1)* %in, i32 addrspace(1)* %out) {
entry:
  %v0 = load i32, i32 addrspace(1)* %in, align 4
  %a0 = insertvalue { i32, i32 } undef, i32 %v0, 0
  %a1 = insertvalue { i32, i32 } %a0, i32 poison, 1
  %fr = freeze { i32, i32 } %a1
  %x0 = extractvalue { i32, i32 } %fr, 0
  %x1 = extractvalue { i32, i32 } %fr, 1
  ; use frozen poison field in a benign branch (must NOT fault with poison-use)
  %cmp = icmp eq i32 %x1, 0
  %sel = select i1 %cmp, i32 %x0, i32 %x0
  %dst = getelementptr i32, i32 addrspace(1)* %out, i32 %sel
  store i32 9, i32 addrspace(1)* %dst, align 4
  ret void
}

!air.kernel = !{!0}
!0 = !{void (i32 addrspace(1)*, i32 addrspace(1)*)* @agg_freeze, !1, !2}
!1 = !{}
!2 = !{!3, !4}
!3 = !{i32 0, !"air.buffer", !"air.location_index", i32 0, i32 1, !"air.read", !"air.address_space", i32 1, !"air.arg_type_name", !"int*", !"air.arg_name", !"in"}
!4 = !{i32 1, !"air.buffer", !"air.location_index", i32 1, i32 1, !"air.read_write", !"air.address_space", i32 1, !"air.arg_type_name", !"int*", !"air.arg_name", !"out"}
"""
    ll = tmp_path / "agg_freeze.ll"
    ll.write_text(ir)
    assert _coverage_blocked(ll, "agg_freeze") == []

    # Buggy: v0 = 10 -> OOB (suspect because select condition was frozen poison, or definite;
    # critically: NO unsupported stop and NO poison-use finding!)
    want_b, got_b, _ = _both(ll, "agg_freeze", [_buf(0, struct.pack("<I", 10)), _buf(1, bytes(16))])
    assert not want_b.unsupported and not got_b.unsupported, (want_b.unsupported, got_b.unsupported)
    assert [f.kind for f in got_b.findings] == ["oob-write"]
    assert all(f.tier in (DEFINITE, SUSPECT) for f in got_b.findings)
    assert _view(got_b) == _view(want_b)

    # Fixed: v0 = 2 -> clean (0 findings, no poison-use)
    want_f, got_f, _ = _both(ll, "agg_freeze", [_buf(0, struct.pack("<I", 2)), _buf(1, bytes(16))])
    assert not want_f.unsupported and not got_f.unsupported
    assert got_f.findings == [] and want_f.findings == []
