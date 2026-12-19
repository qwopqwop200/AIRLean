"""FP8/FP4 NaN/Inf counting & origin, FP8 pack/unpack birth & quantization precision,
simdgroup_matrix MMA birth & precision, and Metal 4 matmul2d birth & precision."""
from __future__ import annotations

import numpy as np
import pytest
from air_ref import air_file
from air_ref.parse import parse_module
from test_sem_ir import DL, mod
from test_sem_tensor import EXTRA as MATMUL_EXTRA
from test_sem_tensor import _body as matmul_body

from airlean.checks import nan, precision
from airlean.dispatch import SUSPECT, BufferBinding, Dispatch
from airlean.lean import airinfo
from airlean.lean import nan as nanlean

pytestmark = pytest.mark.lean


# ----------------------------------------------------------------------- 1. FP8/FP4 origin + count
def test_airinfo_recognises_fp8_and_fp4_buffer_types():
    src = DL + """
define void @fp8_k(i8 addrspace(1)* %a, i8 addrspace(1)* %b, i8 addrspace(1)* %c, i8 addrspace(1)* %d) {
  ret void
}
!air.kernel = !{!0}
!0 = !{void (i8 addrspace(1)*, i8 addrspace(1)*, i8 addrspace(1)*, i8 addrspace(1)*)* @fp8_k, !1, !2}
!1 = !{}
!2 = !{!3, !4, !5, !6}
!3 = !{i32 0, !"air.buffer", !"air.location_index", i32 0, i32 1, !"air.read_write", !"air.address_space", i32 1, !"air.arg_type_size", i32 1, !"air.arg_type_align_size", i32 1, !"air.arg_type_name", !"metal_fp8_e4m3_format", !"air.arg_name", !"a"}
!4 = !{i32 1, !"air.buffer", !"air.location_index", i32 1, i32 1, !"air.read_write", !"air.address_space", i32 1, !"air.arg_type_size", i32 1, !"air.arg_type_align_size", i32 1, !"air.arg_type_name", !"metal_fp8_e5m2_format", !"air.arg_name", !"b"}
!5 = !{i32 2, !"air.buffer", !"air.location_index", i32 2, i32 1, !"air.read_write", !"air.address_space", i32 1, !"air.arg_type_size", i32 1, !"air.arg_type_align_size", i32 1, !"air.arg_type_name", !"metal_fp8_ue8m0_format", !"air.arg_name", !"c"}
!6 = !{i32 3, !"air.buffer", !"air.location_index", i32 3, i32 1, !"air.read_write", !"air.address_space", i32 1, !"air.arg_type_size", i32 1, !"air.arg_type_align_size", i32 1, !"air.arg_type_name", !"metal_fp4_e2m1_format", !"air.arg_name", !"d"}
"""
    info = airinfo.kernel(air_file(parse_module(src, "fp8_types.ll")), "fp8_k")
    elems = {a["location_index"]: a["elem"] for a in info["args"] if a["kind"] == "buffer"}
    assert elems == {0: "fp8_e4m3", 1: "fp8_e5m2", 2: "fp8_ue8m0", 3: "fp4_e2m1"}


def test_nancheck_counts_fp8_and_fp4_nonfinite():
    # E4M3FN: 0x38=1.0, 0x7e=448.0, 0x7f=NaN, 0xff=-NaN (no Inf)
    assert nan.count("fp8_e4m3", bytes([0x38, 0x7E, 0x7F, 0xFF])) == (2, 0, 0x7F, None)

    # E5M2: 0x3c=1.0, 0x7c=+Inf, 0xfc=-Inf, 0x7d=NaN
    assert nan.count("fp8_e5m2", bytes([0x3C, 0x7C, 0xFC, 0x7D])) == (1, 2, 0x7C, None)

    # UE8M0: 0x7f=1.0, 0xfe=2^127, 0xff=NaN
    assert nan.count("fp8_ue8m0", bytes([0x7F, 0xFE, 0xFF])) == (1, 0, 0xFF, None)

    # FP4 E2M1: every nibble is finite (0 NaN, 0 Inf)
    assert nan.count("fp4_e2m1", bytes(range(256))) == (0, 0, None, None)

    # Changed-only filtering works on FP8 too
    assert nan.count("fp8_e4m3", bytes([0x7F, 0x7F]), changed_from=bytes([0x7F, 0x38])) == (1, 0, 0x7F, 0x38)


def test_nancheck_origin_accepts_and_rejects_fp8_witnesses():
    # Valid E4M3 NaN witness (0x7f), E5M2 Inf witness (0x7c), and UE8M0 NaN witness (0xff)
    from airlean.errors import ToolError
    for elem, good_byte, bad_byte, out_counts in (
        ("fp8_e4m3", 0x7F, 0x38, (1, 0)),
        ("fp8_e5m2", 0x7C, 0x3C, (0, 1)),
        ("fp8_ue8m0", 0xFF, 0x7F, (1, 0)),
    ):
        (res,) = nanlean.ask([{"op": "origin", "launches": [{
            "seq": 0, "skip": None,
            "binds": [[0, elem, "write", True, 0, 0, [out_counts[0], out_counts[1], good_byte, None, "after-snapshot"]]],
        }]}])
        assert res["origin"][0] == 0
        assert res["origin"][1]["outputs"] == [[0, elem, out_counts[0], out_counts[1], "after-snapshot"]]
        with pytest.raises(ToolError, match="not NaN or Inf"):
            nanlean.ask([{"op": "origin", "launches": [{
                "seq": 0, "skip": None,
                "binds": [[0, elem, "write", True, 0, 0, [1, 0, bad_byte, None, "after-snapshot"]]],
            }]}])


# ------------------------------------------------------------ 2. FP8 pack/unpack birth & precision
_FP8_HDR = """
declare <4 x i8> @air.pack.f.pn4e5m2.f.v4f32(<4 x float>, i32, i32)
declare <4 x i8> @air.pack.f.pn4e4m3.f.v4f32(<4 x float>, i32, i32)
declare <4 x float> @air.unpack.f.pn4e4m3.f.v4f32(<4 x i8>)
define void @k(float addrspace(1)* %out, float addrspace(1)* %in, i32 %gid) {
"""
_FP8_MD = """
!air.kernel = !{!0}
!0 = !{void (float addrspace(1)*, float addrspace(1)*, i32)* @k, !1, !2}
!1 = !{}
!2 = !{!3, !4, !5}
!3 = !{i32 0, !"air.buffer", !"air.location_index", i32 0, i32 1, !"air.read_write", !"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4, !"air.arg_type_name", !"float", !"air.arg_name", !"out"}
!4 = !{i32 1, !"air.buffer", !"air.location_index", i32 1, i32 1, !"air.read", !"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4, !"air.arg_type_name", !"float", !"air.arg_name", !"in"}
!5 = !{i32 2, !"air.thread_position_in_grid", !"air.arg_type_name", !"uint", !"air.arg_name", !"gid"}
"""


def _fp8_dispatch(vals):
    arr = np.array(vals, np.float32)
    return Dispatch(
        kernel="k", dispatch_kind="threads", grid=(1, 1, 1), threads_per_threadgroup=(1, 1, 1),
        buffers=[
            BufferBinding(0, 16, data=bytes(16), data_valid=True),
            BufferBinding(1, arr.nbytes, data=arr.tobytes(), data_valid=True),
        ],
    )


def test_fp8_pack_overflow_birth_and_clean_twin():
    body = """
  %vp = bitcast float addrspace(1)* %in to <4 x float> addrspace(1)*
  %v = load <4 x float>, <4 x float> addrspace(1)* %vp, align 16
  %p = call <4 x i8> @air.pack.f.pn4e5m2.f.v4f32(<4 x float> %v, i32 0, i32 0)
  ret void
"""
    path = air_file(parse_module(DL + _FP8_HDR + body + "}\n" + _FP8_MD, "fp8_birth.ll"))
    # Buggy: 1e5 exceeds E5M2 max (57344) -> non-saturating pack overflows to +Inf
    births, notes = nan.nan_births(_fp8_dispatch([1e5, 1.0, 2.0, 3.0]), path)
    assert not [n for n in notes if "stopped" in n], notes
    assert len(births) == 1 and "pack.f.pn4e5m2" in births[0]["callee"]
    # Clean twin: all finite values within E5M2 range
    clean_births, clean_notes = nan.nan_births(_fp8_dispatch([1.0, 2.0, 3.0, 4.0]), path)
    assert not [n for n in clean_notes if "stopped" in n], clean_notes
    assert clean_births == []


def test_fp8_pack_unpack_quantization_precision_loss_and_clean_twin():
    body = """
  %vp = bitcast float addrspace(1)* %in to <4 x float> addrspace(1)*
  %v = load <4 x float>, <4 x float> addrspace(1)* %vp, align 16
  %p = call <4 x i8> @air.pack.f.pn4e4m3.f.v4f32(<4 x float> %v, i32 0, i32 1)
  %u = call <4 x float> @air.unpack.f.pn4e4m3.f.v4f32(<4 x i8> %p)
  %op = bitcast float addrspace(1)* %out to <4 x float> addrspace(1)*
  store <4 x float> %u, <4 x float> addrspace(1)* %op, align 16
  ret void
"""
    path = air_file(parse_module(DL + _FP8_HDR + body + "}\n" + _FP8_MD, "fp8_prec.ll"))
    # Buggy: 1.0625 rounds to 1.0 in E4M3 (20 bits lost in fp32, threshold 12)
    fs, notes = precision.shadow_run(path, _fp8_dispatch([1.0625, 1.0625, 1.0625, 1.0625]))
    assert not [n for n in notes if "stopped" in n], notes
    assert len(fs) == 1 and fs[0].kind == "precision-loss" and fs[0].tier == SUSPECT
    assert fs[0].details["bits"] >= 19
    # Clean twin: exact E4M3 values lose 0 bits
    clean_fs, clean_notes = precision.shadow_run(path, _fp8_dispatch([1.0, 2.0, 4.0, 8.0]))
    assert not [n for n in clean_notes if "stopped" in n], clean_notes
    assert clean_fs == []


# --------------------------------------------------------------- 3. simdgroup_matrix MMA birth & prec
_MMA_HDR = """
declare <2 x half> @air.simdgroup_matrix_8x8_multiply_accumulate.v2f16.v2f16.v2f16(<2 x half>, <2 x half>, <2 x half>)
define void @k(half addrspace(1)* %out, half addrspace(1)* %in, i32 %gid) {
  %off = mul i32 %gid, 2
  %p0 = getelementptr inbounds half, half addrspace(1)* %in, i32 %off
  %a0 = load half, half addrspace(1)* %p0, align 2
  %i1 = add i32 %off, 1
  %p1 = getelementptr inbounds half, half addrspace(1)* %in, i32 %i1
  %a1 = load half, half addrspace(1)* %p1, align 2
  %av0 = insertelement <2 x half> undef, half %a0, i32 0
  %av = insertelement <2 x half> %av0, half %a1, i32 1

  %boff = add i32 %off, 64
  %bp0 = getelementptr inbounds half, half addrspace(1)* %in, i32 %boff
  %b0 = load half, half addrspace(1)* %bp0, align 2
  %bi1 = add i32 %boff, 1
  %bp1 = getelementptr inbounds half, half addrspace(1)* %in, i32 %bi1
  %b1 = load half, half addrspace(1)* %bp1, align 2
  %bv0 = insertelement <2 x half> undef, half %b0, i32 0
  %bv = insertelement <2 x half> %bv0, half %b1, i32 1

  %coff = add i32 %off, 128
  %cp0 = getelementptr inbounds half, half addrspace(1)* %in, i32 %coff
  %c0 = load half, half addrspace(1)* %cp0, align 2
  %ci1 = add i32 %coff, 1
  %cp1 = getelementptr inbounds half, half addrspace(1)* %in, i32 %ci1
  %c1 = load half, half addrspace(1)* %cp1, align 2
  %cv0 = insertelement <2 x half> undef, half %c0, i32 0
  %cv = insertelement <2 x half> %cv0, half %c1, i32 1

  %dv = call <2 x half> @air.simdgroup_matrix_8x8_multiply_accumulate.v2f16.v2f16.v2f16(<2 x half> %av, <2 x half> %bv, <2 x half> %cv)
  %d0 = extractelement <2 x half> %dv, i32 0
  %op0 = getelementptr inbounds half, half addrspace(1)* %out, i32 %off
  store half %d0, half addrspace(1)* %op0, align 2
  %d1 = extractelement <2 x half> %dv, i32 1
  %op1 = getelementptr inbounds half, half addrspace(1)* %out, i32 %i1
  store half %d1, half addrspace(1)* %op1, align 2
  ret void
}
"""
_MMA_MD = """
!air.kernel = !{!0}
!0 = !{void (half addrspace(1)*, half addrspace(1)*, i32)* @k, !1, !2}
!1 = !{}
!2 = !{!3, !4, !5}
!3 = !{i32 0, !"air.buffer", !"air.location_index", i32 0, i32 1, !"air.read_write", !"air.address_space", i32 1, !"air.arg_type_size", i32 2, !"air.arg_type_align_size", i32 2, !"air.arg_type_name", !"half", !"air.arg_name", !"out"}
!4 = !{i32 1, !"air.buffer", !"air.location_index", i32 1, i32 1, !"air.read", !"air.address_space", i32 1, !"air.arg_type_size", i32 2, !"air.arg_type_align_size", i32 2, !"air.arg_type_name", !"half", !"air.arg_name", !"in"}
!5 = !{i32 2, !"air.thread_position_in_grid", !"air.arg_type_name", !"uint", !"air.arg_name", !"gid"}
"""


def _frag_at(lane: int) -> int:
    # Matches Apple GPU 8x8 simdgroup_matrix lane mapping (AIRLean.Sem.Group.fragAt)
    q = lane // 4
    r_in_q = lane % 4
    row = ((q & 1) * 4) + ((q >> 2) * 2) + (r_in_q >> 1)
    col = (((q >> 1) & 1) * 4) + ((r_in_q & 1) * 2)
    return row * 8 + col


def _pack_mma_mats(a8: np.ndarray, b8: np.ndarray, c8: np.ndarray) -> np.ndarray:
    buf = np.zeros(192, dtype=np.float16)
    for lane in range(32):
        p = _frag_at(lane)
        for e in range(2):
            r, c = divmod(p + e, 8)
            buf[lane * 2 + e] = a8[r, c]
            buf[64 + lane * 2 + e] = b8[r, c]
            buf[128 + lane * 2 + e] = c8[r, c]
    return buf


def _mma_dispatch(buf: np.ndarray) -> Dispatch:
    return Dispatch(
        kernel="k", dispatch_kind="threads", grid=(32, 1, 1), threads_per_threadgroup=(32, 1, 1),
        buffers=[
            BufferBinding(0, 128, data=bytes(128), data_valid=True),
            BufferBinding(1, buf.nbytes, data=buf.tobytes(), data_valid=True),
        ],
    )


def test_mma_overflow_birth_and_clean_twin():
    path = air_file(parse_module(DL + _MMA_HDR + _MMA_MD, "mma_birth.ll"))
    # Buggy: 8 * (200 * 200) = 320000 > 65504 -> half Inf birth inside MMA
    bug_buf = _pack_mma_mats(
        np.full((8, 8), 200.0, np.float16),
        np.full((8, 8), 200.0, np.float16),
        np.zeros((8, 8), np.float16),
    )
    births, notes = nan.nan_births(_mma_dispatch(bug_buf), path)
    assert not [n for n in notes if "stopped" in n], notes
    assert len(births) == 1 and "simdgroup_matrix_8x8_multiply_accumulate" in births[0]["callee"]

    # Clean twin: 8 * (1 * 1) = 8.0
    clean_buf = _pack_mma_mats(
        np.ones((8, 8), np.float16),
        np.ones((8, 8), np.float16),
        np.zeros((8, 8), np.float16),
    )
    clean_births, clean_notes = nan.nan_births(_mma_dispatch(clean_buf), path)
    assert not [n for n in clean_notes if "stopped" in n], clean_notes
    assert clean_births == []


def test_mma_precision_loss_and_clean_twin():
    path = air_file(parse_module(DL + _MMA_HDR + _MMA_MD, "mma_prec.ll"))
    # Buggy: C=0.5, k=0 adds +2048 (absorbs 0.5 in half), k=1 adds -2048 -> half=0.0, exact=0.5 (11 bits lost)
    a_bug = np.zeros((8, 8), np.float16)
    a_bug[:, 0] = 2048.0
    a_bug[:, 1] = -2048.0
    b_bug = np.zeros((8, 8), np.float16)
    b_bug[0, :] = 1.0
    b_bug[1, :] = 1.0
    c_bug = np.full((8, 8), 0.5, np.float16)
    fs, notes = precision.shadow_run(path, _mma_dispatch(_pack_mma_mats(a_bug, b_bug, c_bug)))
    assert not [n for n in notes if "stopped" in n], notes
    assert len(fs) == 1 and fs[0].kind == "precision-loss" and fs[0].tier == SUSPECT
    assert fs[0].details["bits"] >= 10

    # Clean twin: k=0 adds +1.0, k=1 adds -1.0 -> half=0.5 == exact=0.5
    a_ok = np.zeros((8, 8), np.float16)
    a_ok[:, 0] = 1.0
    a_ok[:, 1] = -1.0
    clean_fs, clean_notes = precision.shadow_run(path, _mma_dispatch(_pack_mma_mats(a_ok, b_bug, c_bug)))
    assert not [n for n in clean_notes if "stopped" in n], clean_notes
    assert clean_fs == []


# --------------------------------------------------------------- 4. Metal 4 matmul2d birth & prec
def _matmul_dispatch(a16: np.ndarray, b16: np.ndarray) -> Dispatch:
    inp = np.concatenate([a16.astype(np.float32).ravel(), b16.astype(np.float32).ravel()])
    return Dispatch(
        kernel="k", dispatch_kind="threads", grid=(32, 1, 1), threads_per_threadgroup=(32, 1, 1),
        buffers=[
            BufferBinding(0, 1024, data=bytes(1024), data_valid=True),
            BufferBinding(1, inp.nbytes, data=inp.tobytes(), data_valid=True),
        ],
    )


def test_matmul2d_overflow_birth_and_clean_twin():
    path = air_file(mod(matmul_body(), MATMUL_EXTRA))
    # Buggy: 1e20 * 1e20 = 1e40 overflows binary32 to +Inf inside matmul2d
    births, notes = nan.nan_births(_matmul_dispatch(np.full((16, 16), 1e20, np.float32),
                                                    np.full((16, 16), 1e20, np.float32)), path)
    assert not [n for n in notes if "stopped" in n], notes
    assert len(births) == 1 and "matmul2d" in births[0]["callee"]

    # Clean twin
    clean_births, clean_notes = nan.nan_births(_matmul_dispatch(np.ones((16, 16), np.float32),
                                                                np.ones((16, 16), np.float32)), path)
    assert not [n for n in clean_notes if "stopped" in n], clean_notes
    assert clean_births == []


def test_matmul2d_precision_loss_and_clean_twin():
    path = air_file(mod(matmul_body(), MATMUL_EXTRA))
    # Buggy: k=0 adds 0.3, k=1 adds +1e8 (absorbs 0.3 in f32), k=2 adds -1e8 -> f32=0.0, f64=0.3 (24 bits lost)
    a_bug = np.zeros((16, 16), np.float32)
    a_bug[:, 0] = 0.3
    a_bug[:, 1] = 1e8
    a_bug[:, 2] = -1e8
    b_bug = np.zeros((16, 16), np.float32)
    b_bug[0, :] = 1.0
    b_bug[1, :] = 1.0
    b_bug[2, :] = 1.0
    fs, notes = precision.shadow_run(path, _matmul_dispatch(a_bug, b_bug))
    assert not [n for n in notes if "stopped" in n], notes
    assert len(fs) == 1 and fs[0].kind == "precision-loss" and fs[0].tier == SUSPECT
    assert fs[0].details["bits"] >= 23

    # Clean twin: k=0 adds 0.3, k=1 adds +1.0, k=2 adds -1.0 -> exact 0.3
    a_ok = np.zeros((16, 16), np.float32)
    a_ok[:, 0] = 0.3
    a_ok[:, 1] = 1.0
    a_ok[:, 2] = -1.0
    clean_fs, clean_notes = precision.shadow_run(path, _matmul_dispatch(a_ok, b_bug))
    assert not [n for n in clean_notes if "stopped" in n], clean_notes
    assert clean_fs == []
