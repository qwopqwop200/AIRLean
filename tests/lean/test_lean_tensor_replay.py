"""Lean 4 witness replay (`airlean-check`, `lean/AIRLean/Check/Replay.lean`) of Metal 4 tensor
operations (`matmul2d`, `convolution2d`, `tensor-op-scope`, `tensor-op-uniform`): buggy/fixed pairs
end-to-end through `verify.lean_check` and `analyze.run_pipeline`."""
from __future__ import annotations

import copy
import json
from pathlib import Path

import numpy as np
import pytest
from air_ref import air_file
from conftest import lean_bin
from test_sem_conv import SRC as CONV_SRC
from test_sem_conv import _case as conv_case
from test_sem_conv import _dispatch as conv_dispatch
from test_sem_conv import _st as conv_st
from test_sem_ir import mod
from test_sem_tensor import EXTRA, _body

from airlean import analyze
from airlean.dispatch import DEFINITE, SUSPECT, BufferBinding, Dispatch, load_jsonl
from airlean.engine import verify
from airlean.lean import stageb as leanstageb

pytestmark = pytest.mark.lean


@pytest.fixture(scope="module")
def check_bin() -> Path:
    return lean_bin("airlean-check")


def _write_rec_and_cert(tmp_path: Path, name: str, d: Dispatch, ll: str, f):
    rec = tmp_path / f"{name}.jsonl"
    rec.write_text(d.to_json() + "\n")
    lines = verify.dispatch_lines(rec, {d.key()})
    cert = verify.certificate(f, d, d, ll, rec, lines[d.key()])
    cp = tmp_path / f"{name}.cert.json"
    cp.write_text(json.dumps(cert))
    return rec, cert, cp


def _matmul_dispatch(in_bytes: int = 2048, tpt: int = 32) -> Dispatch:
    a = np.random.default_rng(0).integers(-4, 5, 512).astype(np.float32)
    return Dispatch(
        kernel="k", dispatch_kind="threads", grid=(tpt, 1, 1),
        threads_per_threadgroup=(tpt, 1, 1), pid=1, seq=0,
        buffers=[
            BufferBinding(0, 1024, buffer_id="0xa", alloc_length=1024, data=bytes(1024), data_valid=True),
            BufferBinding(1, in_bytes, buffer_id="0xb", alloc_length=in_bytes,
                          data=a.tobytes()[:in_bytes], data_valid=True),
        ],
    )


def test_matmul2d_oob_verified_and_fixed_clean(check_bin, tmp_path):
    """Short input buffer: `airlean-check` confirms the `oob-read`; tampered offset is refuted;
    full buffer (fixed) produces no finding."""
    ll = str(air_file(mod(_body(), EXTRA)))
    d_bug = _matmul_dispatch(in_bytes=2048 - 64)
    r_bug = leanstageb.run_dispatch(ll, d_bug)
    (f,) = [x for x in r_bug.findings if x.kind == "oob-read"]
    assert f.tier == DEFINITE and f.details["source"] == "tensor-op"
    assert verify.certifiable(f) and verify.replayed(f)

    _, cert, cp = _write_rec_and_cert(tmp_path, "mm_oob", d_bug, ll, f)
    verdict, why = verify.lean_check(cp)
    assert verdict == verify.VERIFIED, why

    bad = copy.deepcopy(cert)
    bad["finding"]["fact"]["offset"] += 4096
    bp = tmp_path / "mm_oob_bad.cert.json"
    bp.write_text(json.dumps(bad))
    verdict_bad, why_bad = verify.lean_check(bp)
    assert verdict_bad != verify.VERIFIED, why_bad

    d_fix = _matmul_dispatch(in_bytes=2048)
    r_fix = leanstageb.run_dispatch(ll, d_fix)
    assert [x for x in r_fix.findings if x.tier != SUSPECT] == []

    # Forged OOB certificate on the fixed (in-bounds) launch is refuted by replay.
    f_forged = copy.deepcopy(f)
    f_forged.details = dict(f.details, offset=2048, size=2048)
    _, _, cp_fix = _write_rec_and_cert(tmp_path, "mm_fix_forged", d_fix, ll, f_forged)
    v_fix, w_fix = verify.lean_check(cp_fix)
    assert v_fix == verify.REFUTED, w_fix


def test_tensor_op_scope_mismatch_verified_and_fixed_clean(check_bin, tmp_path):
    """4-SIMD-group `matmul2d` run in a 2-SG launch: `tensor-op-scope` is verified; matching 4-SG
    launch has no scope finding; tampered `scope_simdgroups == launch_simdgroups` is refuted."""
    body = ("  %s = call i32 @air.get_simdgroup_size.i32()\n  %t = shl i32 %s, 2\n"
            "  call void @__tensorops_impl_matmul2d_op_run_cooperative_dv_f32_dv_f32_f32(i8* null, i32 %t)\n"
            "  ret void")
    extra = ("declare i32 @air.get_simdgroup_size.i32()\n"
             "declare void @__tensorops_impl_matmul2d_op_run_cooperative_dv_f32_dv_f32_f32(i8*, i32)\n")
    ll = str(air_file(mod(body, extra)))

    d_bug = Dispatch(
        kernel="k", dispatch_kind="threadgroups", grid=(1, 1, 1),
        threads_per_threadgroup=(64, 1, 1), pid=1, seq=0,
        buffers=[BufferBinding(i, 4, buffer_id=f"0x{i + 1}", alloc_length=4, data=bytes(4), data_valid=True)
                 for i in (0, 1)],
    )
    r_bug = leanstageb.run_dispatch(ll, d_bug)
    (f,) = [x for x in r_bug.findings if x.details.get("rule") == "tensor-op-scope"]
    assert f.tier == DEFINITE and f.kind == "launch-limit"
    assert verify.certifiable(f) and verify.replayed(f)

    _, cert, cp = _write_rec_and_cert(tmp_path, "scope", d_bug, ll, f)
    verdict, why = verify.lean_check(cp)
    assert verdict == verify.VERIFIED, why

    bad_eq = copy.deepcopy(cert)
    bad_eq["finding"]["fact"]["scope_simdgroups"] = 2
    p_eq = tmp_path / "scope_eq.cert.json"
    p_eq.write_text(json.dumps(bad_eq))
    v_eq, w_eq = verify.lean_check(p_eq)
    assert v_eq == verify.REFUTED, w_eq

    bad_n = copy.deepcopy(cert)
    bad_n["finding"]["fact"]["scope_simdgroups"] = 8
    p_n = tmp_path / "scope_wrong.cert.json"
    p_n.write_text(json.dumps(bad_n))
    v_n, w_n = verify.lean_check(p_n)
    assert v_n == verify.REFUTED, w_n

    d_fix = Dispatch(
        kernel="k", dispatch_kind="threadgroups", grid=(1, 1, 1),
        threads_per_threadgroup=(128, 1, 1), pid=1, seq=0,
        buffers=d_bug.buffers,
    )
    r_fix = leanstageb.run_dispatch(ll, d_fix)
    assert [x for x in r_fix.findings if x.details.get("rule") == "tensor-op-scope"] == []


def test_tensor_op_uniform_verified_and_returned_lane_not_certified(check_bin, tmp_path):
    """Half the scope enters a second `run` site -> `verified`; uniform entry -> clean; half the
    scope returns before `run` -> stays SUSPECT and a crafted DEFINITE certificate is refuted."""
    d = _matmul_dispatch(in_bytes=2048, tpt=32)

    ll_site = str(air_file(mod(_body(split="site"), EXTRA)))
    r_site = leanstageb.run_dispatch(ll_site, d)
    (f_site,) = [x for x in r_site.findings if x.details.get("rule") == "tensor-op-uniform"]
    assert f_site.tier == DEFINITE and f_site.kind == "barrier-divergence"
    assert verify.certifiable(f_site) and verify.replayed(f_site)

    _, _, cp_site = _write_rec_and_cert(tmp_path, "unif_site", d, ll_site, f_site)
    verdict, why = verify.lean_check(cp_site)
    assert verdict == verify.VERIFIED, why

    ll_clean = str(air_file(mod(_body(split=None), EXTRA)))
    r_clean = leanstageb.run_dispatch(ll_clean, d)
    assert [x for x in r_clean.findings if x.tier != SUSPECT] == []

    ll_ret = str(air_file(mod(_body(split="ret"), EXTRA)))
    r_ret = leanstageb.run_dispatch(ll_ret, d)
    (f_ret,) = [x for x in r_ret.findings if x.details.get("rule") == "tensor-op-uniform"]
    assert f_ret.tier == SUSPECT
    assert not verify.certifiable(f_ret) and not verify.replayed(f_ret)

    f_ret_forged = copy.deepcopy(f_ret)
    f_ret_forged.tier = DEFINITE
    _, _, cp_ret = _write_rec_and_cert(tmp_path, "unif_ret", d, ll_ret, f_ret_forged)
    v_ret, w_ret = verify.lean_check(cp_ret)
    assert v_ret == verify.REFUTED, w_ret


def _conv_pipeline_run(tmp_path: Path, name: str, lengths, *, preview: bool):
    from airlean.air.compile import std_supported
    if not std_supported("metal4.0"):
        pytest.skip("Metal 4.0 toolchain required")
    nt, arrays = conv_case("f32_acc_b2", "dv", edge=False)
    d = conv_dispatch("f32_acc_b2_dv", arrays, nt, lengths)
    d.library_kind = "source"
    d.source = CONV_SRC
    d.compile_options = {"languageVersionStr": "4.0"}
    d.pid, d.seq = 1, 0
    for i, b in enumerate(d.buffers):
        b.buffer_id = f"0x{i + 1}"
        b.alloc_length = b.length
    rec = tmp_path / f"{name}.jsonl"
    rec.write_text(d.to_json() + "\n")
    opts = analyze.Options(gpu=False, hazard=False, workers=1, preview=preview, witness=True)
    return analyze.run_pipeline(load_jsonl(str(rec)), rec=str(rec), opts=opts)


@pytest.mark.toolchain
@pytest.mark.parametrize("preview", [True, False], ids=["preview-on", "preview-off"])
def test_pipeline_preview_gate_and_lean_verification(check_bin, tmp_path, preview):
    """End-to-end `run_pipeline`: `preview=True` yields `DEFINITE` verified by `airlean-check`;
    `preview=False` stays capped at `SUSPECT` by `gate_preview` while still recording Lean verification."""
    _, arrays = conv_case("f32_acc_b2", "dv", edge=False)
    cut = 4 * conv_st(arrays[0].shape)[2] * 4
    res = _conv_pipeline_run(tmp_path, f"pipe_{preview}", {0: cut}, preview=preview)
    (f,) = [x for x in res.findings if x.kind == "oob-read"]
    assert f.details["source"] == "tensor-op"
    assert str(f.details.get("lean", "")).startswith("verified"), f.details
    if preview:
        assert f.tier == DEFINITE
        assert f.details.get("verdict") == "lean"
    else:
        assert f.tier == SUSPECT
        assert f.details.get("preview") is True
        assert f.details.get("preview_tier") == DEFINITE


@pytest.mark.toolchain
def test_convolution2d_oob_verified_and_fixed_clean(check_bin, tmp_path):
    """Compiled Metal 4 `convolution2d` with short activation buffer: `airlean-check` confirms
    the `oob-read` through `run_pipeline(preview=True)`; full buffer is clean."""
    _, arrays = conv_case("f32_acc_b2", "dv", edge=False)
    cut = 4 * conv_st(arrays[0].shape)[2] * 4

    res_bug = _conv_pipeline_run(tmp_path, "conv_bug", {0: cut}, preview=True)
    (f,) = [x for x in res_bug.findings if x.kind == "oob-read"]
    assert f.tier == DEFINITE and f.details["source"] == "tensor-op"
    assert str(f.details.get("lean", "")).startswith("verified"), f.details

    res_fix = _conv_pipeline_run(tmp_path, "conv_fix", None, preview=True)
    assert [x for x in res_fix.findings if x.tier != SUSPECT] == []


def test_tensor_slice_data_pointer_oob_verified_and_fixed_clean(check_bin, tmp_path):
    """`air.slice_private_tensor_private_tensor` + `air.get_data_pointer_private_tensor`:
    `airlean-check` confirms the OOB read through the sliced pointer, refutes a tampered offset,
    and reports clean on the full-size buffer."""
    from test_lean_tensor import SLICE_EXTRA, _slice_body
    ll = str(air_file(mod(_slice_body(1, 1), SLICE_EXTRA)))
    a = np.arange(16, dtype=np.float32) + 1.5

    def disp(in_bytes: int) -> Dispatch:
        return Dispatch(
            kernel="k", dispatch_kind="threads", grid=(1, 1, 1),
            threads_per_threadgroup=(1, 1, 1), pid=1, seq=0,
            buffers=[
                BufferBinding(0, 16, buffer_id="0xa", alloc_length=16, data=bytes(16), data_valid=True),
                BufferBinding(1, in_bytes, buffer_id="0xb", alloc_length=in_bytes,
                              data=a.tobytes()[:in_bytes], data_valid=True),
            ],
        )

    d_bug = disp(24)
    r_bug = leanstageb.run_dispatch(ll, d_bug)
    (f,) = [x for x in r_bug.findings if x.kind == "oob-read"]
    assert f.tier == DEFINITE and verify.certifiable(f) and verify.replayed(f)

    _, cert, cp = _write_rec_and_cert(tmp_path, "slice_oob", d_bug, ll, f)
    verdict, why = verify.lean_check(cp)
    assert verdict == verify.VERIFIED, why

    bad = copy.deepcopy(cert)
    bad["finding"]["fact"]["offset"] += 64
    bp = tmp_path / "slice_oob_bad.cert.json"
    bp.write_text(json.dumps(bad))
    verdict_bad, why_bad = verify.lean_check(bp)
    assert verdict_bad != verify.VERIFIED, why_bad

    d_fix = disp(64)
    r_fix = leanstageb.run_dispatch(ll, d_fix)
    assert r_fix.findings == []


def test_noncoop_matmul2d_v2_and_stride_null_ir_buggy_and_fixed(check_bin, tmp_path):
    """F2 toolchain-free IR tests: non-cooperative `dv` `matmul2d_op_run_*_v2` OOB write and
    `get_stride`/`is_null` tensor helpers (buggy/fixed + `airlean-check` replay)."""
    from test_sem_tensor import _desc

    body_mm = (
        "  %pa = bitcast i32 addrspace(1)* %in to i8 addrspace(1)*\n"
        "  %pb = getelementptr i8, i8 addrspace(1)* %pa, i64 1024\n"
        "  %pc = bitcast i32 addrspace(1)* %out to i8 addrspace(1)*"
        + _desc("a", "%pa", 16)
        + _desc("b", "%pb", 16)
        + _desc("c", "%pc", 16)
        + """
  %md = alloca [5 x i32], align 4
  %md0 = getelementptr [5 x i32], [5 x i32]* %md, i64 0, i64 0
  store i32 16, i32* %md0, align 4
  %md1 = getelementptr [5 x i32], [5 x i32]* %md, i64 0, i64 1
  store i32 16, i32* %md1, align 4
  %md2 = getelementptr [5 x i32], [5 x i32]* %md, i64 0, i64 2
  store i32 16, i32* %md2, align 4
  %md3 = getelementptr [5 x i32], [5 x i32]* %md, i64 0, i64 3
  store i32 0, i32* %md3, align 4
  %md4 = getelementptr [5 x i32], [5 x i32]* %md, i64 0, i64 4
  store i32 0, i32* %md4, align 4
  %mdp = bitcast [5 x i32]* %md to i8*
  call void @__tensorops_impl_matmul2d_op_run_dv_f32_dv_f32_dv_f32_v2("""
        "i8* %mdp, i8* %ap, i32 2, i32 0, i32 0, i32 0, i32 -1, i32 -1, "
        "i8* %bp, i32 2, i32 0, i32 0, i32 0, i32 -1, i32 -1, "
        "i8* %cp, i32 2, i32 16, i32 16, i32 32)\n"
        "  ret void"
    )
    extra_mm = (
        "declare void @air.init_strided_private_tensor.i32.global(i8*, i16, i8 addrspace(1)*, i8*, i8*, i8)\n"
        "declare void @__tensorops_impl_matmul2d_op_run_dv_f32_dv_f32_dv_f32_v2("
        "i8*, i8*, i32, i32, i32, i32, i32, i32, i8*, i32, i32, i32, i32, i32, i32, i8*, i32, i32, i32, i32)\n"
    )
    ll_mm = str(air_file(mod(body_mm, extra_mm)))

    def mm_disp(out_bytes: int) -> Dispatch:
        a = np.zeros(512, dtype=np.float32)
        return Dispatch(
            kernel="k", dispatch_kind="threads", grid=(32, 1, 1),
            threads_per_threadgroup=(32, 1, 1), pid=1, seq=0,
            buffers=[
                BufferBinding(0, out_bytes, buffer_id="0xa", alloc_length=out_bytes,
                              data=bytes(out_bytes), data_valid=True),
                BufferBinding(1, 2048, buffer_id="0xb", alloc_length=2048,
                              data=a.tobytes(), data_valid=True),
            ],
        )

    d_bug = mm_disp(512)
    r_bug = leanstageb.run_dispatch(ll_mm, d_bug)
    assert not r_bug.unsupported, r_bug.unsupported
    (f,) = [x for x in r_bug.findings if x.kind == "oob-write"]
    assert f.tier == DEFINITE and f.details["source"] == "tensor-op"
    _, cert, cp = _write_rec_and_cert(tmp_path, "noncoop_oob_w", d_bug, ll_mm, f)
    verdict, why = verify.lean_check(cp)
    assert verdict == verify.VERIFIED, why

    bad = copy.deepcopy(cert)
    bad["finding"]["fact"]["offset"] += 4096
    bp = tmp_path / "noncoop_oob_w_bad.cert.json"
    bp.write_text(json.dumps(bad))
    assert verify.lean_check(bp)[0] != verify.VERIFIED

    d_fix = mm_disp(1024)
    r_fix = leanstageb.run_dispatch(ll_mm, d_fix)
    assert not r_fix.unsupported, r_fix.unsupported
    assert [x for x in r_fix.findings if x.tier != SUSPECT] == []

    # `air.get_stride_private_tensor.i32` + `air.is_null_private_tensor`
    body_sn = (
        "  %pa = bitcast i32 addrspace(1)* %in to i8 addrspace(1)*"
        + _desc("a", "%pa", 4)
        + _desc("n", "null", 4)
        + """
  %s1 = call i32 @air.get_stride_private_tensor.i32(i8* %ap, i16 2, i16 1, i16 0)
  %n0 = call i1 @air.is_null_private_tensor(i8* %ap)
  %n1 = call i1 @air.is_null_private_tensor(i8* %np)
  %z0 = zext i1 %n0 to i32
  %z1 = zext i1 %n1 to i32
  %idx0 = add i32 %s1, %z1
  %idx = sub i32 %idx0, %z0
  %idx64 = zext i32 %idx to i64
  %dst = getelementptr i32, i32 addrspace(1)* %out, i64 %idx64
  store i32 7, i32 addrspace(1)* %dst, align 4
  ret void"""
    )
    extra_sn = (
        "declare void @air.init_strided_private_tensor.i32.global(i8*, i16, i8 addrspace(1)*, i8*, i8*, i8)\n"
        "declare i32 @air.get_stride_private_tensor.i32(i8*, i16, i16, i16)\n"
        "declare i1 @air.is_null_private_tensor(i8*)\n"
    )
    ll_sn = str(air_file(mod(body_sn, extra_sn)))

    def sn_disp(out_bytes: int) -> Dispatch:
        return Dispatch(
            kernel="k", dispatch_kind="threads", grid=(1, 1, 1),
            threads_per_threadgroup=(1, 1, 1), pid=1, seq=0,
            buffers=[
                BufferBinding(0, out_bytes, buffer_id="0xa", alloc_length=out_bytes,
                              data=bytes(out_bytes), data_valid=True),
                BufferBinding(1, 256, buffer_id="0xb", alloc_length=256,
                              data=bytes(256), data_valid=True),
            ],
        )

    # s1=16, n0=0, n1=1 -> idx=17 -> writes offset 68 (OOB on 64-byte buffer, OK on 72-byte buffer)
    r_sn_bug = leanstageb.run_dispatch(ll_sn, sn_disp(64))
    assert not r_sn_bug.unsupported, r_sn_bug.unsupported
    (f_sn,) = [x for x in r_sn_bug.findings if x.kind == "oob-write"]
    assert f_sn.tier == DEFINITE and f_sn.details["offset"] == 68
    _, _, cp_sn = _write_rec_and_cert(tmp_path, "sn_oob", sn_disp(64), ll_sn, f_sn)
    v_sn, w_sn = verify.lean_check(cp_sn)
    assert v_sn == verify.VERIFIED, w_sn

    r_sn_fix = leanstageb.run_dispatch(ll_sn, sn_disp(72))
    assert not r_sn_fix.unsupported, r_sn_fix.unsupported
    assert r_sn_fix.findings == []


@pytest.mark.toolchain
def test_metal41_noncoop_matmul2d_and_scaled_fp8_mx_verified(check_bin, tmp_path):
    """F2 Metal 4.1 compiled kernels: non-cooperative `tg`/`dv` `matmul2d::run` (matching
    llama.cpp `fa_tensor.metal`) and scaled blockwise FP8 MX `matmul2d::run`."""
    from airlean.air.compile import compile_metal, std_supported

    if not std_supported("metal4.1"):
        pytest.skip("Metal 4.1 toolchain required")

    src = """
#include <metal_stdlib>
#include <metal_tensor>
#include <metal_packed_numeric>
#include <MetalPerformancePrimitives/MetalPerformancePrimitives.h>
using namespace metal;
using namespace mpp::tensor_ops;

kernel void noncoop_tg_dv_tg(
    device half *A_in [[buffer(0)]],
    device half *B_in [[buffer(1)]],
    device float *C_out [[buffer(2)]],
    uint tid [[thread_index_in_threadgroup]])
{
    threadgroup half A_tg[16 * 16];
    threadgroup float C_tg[16 * 16];
    for (uint i = tid; i < 256; i += 32) {
        A_tg[i] = A_in[i];
        C_tg[i] = 0.0f;
    }
    threadgroup_barrier(mem_flags::mem_threadgroup);
    auto tA = tensor<threadgroup half, extents<int, 16, 16>, tensor_inline>(A_tg, extents<int, 16, 16>());
    auto tB = tensor<device half, dextents<int, 2>, tensor_inline>(B_in, dextents<int, 2>(16, 16));
    auto tC = tensor<threadgroup float, extents<int, 16, 16>, tensor_inline>(C_tg, extents<int, 16, 16>());
    constexpr auto desc = matmul2d_descriptor(16, 16, 16, false, false, false, matmul2d_descriptor::mode::multiply);
    matmul2d<desc, execution_simdgroup> op;
    op.run(tA, tB, tC);
    threadgroup_barrier(mem_flags::mem_threadgroup);
    for (uint i = tid; i < 256; i += 32) {
        C_out[i] = C_tg[i];
    }
}

kernel void scaled_fp8_mx_mm(
    device uchar *A_data [[buffer(0)]],
    device uchar *A_scales [[buffer(1)]],
    device uchar *B_data [[buffer(2)]],
    device uchar *B_scales [[buffer(3)]],
    device float *C_out [[buffer(4)]])
{
    auto pA = tensor_blockwise<tensor_plane_scales, device metal_fp8_ue8m0_format, 32, 1>(A_scales);
    auto pB = tensor_blockwise<tensor_plane_scales, device metal_fp8_ue8m0_format, 32, 1>(B_scales);
    tensor<device metal_fp8_e4m3_format, dextents<int, 2>, tensor_inline,
           tensor_blockwise<tensor_plane_scales, device metal_fp8_ue8m0_format, 32, 1>>
        tA(A_data, dextents<int, 2>(32, 16), pA);
    tensor<device metal_fp8_e4m3_format, dextents<int, 2>, tensor_inline,
           tensor_blockwise<tensor_plane_scales, device metal_fp8_ue8m0_format, 32, 1>>
        tB(B_data, dextents<int, 2>(32, 16), pB);
    auto tC = tensor<device float, dextents<int, 2>, tensor_inline>(C_out, dextents<int, 2>(16, 16));
    constexpr auto desc = matmul2d_descriptor(16, 16, 32, false, true, false, matmul2d_descriptor::mode::multiply);
    matmul2d<desc, execution_simdgroup> op;
    op.run(tA, tB, tC);
}
"""
    p = tmp_path / "f2_m41.metal"
    p.write_text(src)
    ll = str(compile_metal(p, std="metal4.1"))

    # 1. noncoop_tg_dv_tg: short B_in -> VERIFIED oob-read; full -> clean
    d_tg_bug = Dispatch(
        kernel="noncoop_tg_dv_tg", dispatch_kind="threads", grid=(32, 1, 1),
        threads_per_threadgroup=(32, 1, 1), pid=1, seq=0,
        buffers=[
            BufferBinding(0, 512, buffer_id="0x1", alloc_length=512, data=bytes(512), data_valid=True),
            BufferBinding(1, 256, buffer_id="0x2", alloc_length=256, data=bytes(256), data_valid=True),
            BufferBinding(2, 1024, buffer_id="0x3", alloc_length=1024, data=bytes(1024), data_valid=True),
        ],
    )
    r_tg_bug = leanstageb.run_dispatch(ll, d_tg_bug)
    assert not r_tg_bug.unsupported, r_tg_bug.unsupported
    (f_tg,) = [x for x in r_tg_bug.findings if x.kind == "oob-read"]
    assert f_tg.tier == DEFINITE and f_tg.details["source"] == "tensor-op"
    _, _, cp_tg = _write_rec_and_cert(tmp_path, "tg_dv_tg_oob", d_tg_bug, ll, f_tg)
    assert verify.lean_check(cp_tg)[0] == verify.VERIFIED

    d_tg_fix = Dispatch(
        kernel="noncoop_tg_dv_tg", dispatch_kind="threads", grid=(32, 1, 1),
        threads_per_threadgroup=(32, 1, 1), pid=1, seq=0,
        buffers=[
            BufferBinding(0, 512, buffer_id="0x1", alloc_length=512, data=bytes(512), data_valid=True),
            BufferBinding(1, 512, buffer_id="0x2", alloc_length=512, data=bytes(512), data_valid=True),
            BufferBinding(2, 1024, buffer_id="0x3", alloc_length=1024, data=bytes(1024), data_valid=True),
        ],
    )
    r_tg_fix = leanstageb.run_dispatch(ll, d_tg_fix)
    assert not r_tg_fix.unsupported and r_tg_fix.findings == []

    # 2. scaled_fp8_mx_mm: short A_scales -> VERIFIED oob-read; full -> clean
    d_mx_bug = Dispatch(
        kernel="scaled_fp8_mx_mm", dispatch_kind="threads", grid=(32, 1, 1),
        threads_per_threadgroup=(32, 1, 1), pid=1, seq=0,
        buffers=[
            BufferBinding(0, 512, buffer_id="0x1", alloc_length=512, data=bytes([0x38] * 512), data_valid=True),
            BufferBinding(1, 8, buffer_id="0x2", alloc_length=8, data=bytes([0x7F] * 8), data_valid=True),
            BufferBinding(2, 512, buffer_id="0x3", alloc_length=512, data=bytes([0x38] * 512), data_valid=True),
            BufferBinding(3, 16, buffer_id="0x4", alloc_length=16, data=bytes([0x7F] * 16), data_valid=True),
            BufferBinding(4, 1024, buffer_id="0x5", alloc_length=1024, data=bytes(1024), data_valid=True),
        ],
    )
    r_mx_bug = leanstageb.run_dispatch(ll, d_mx_bug)
    assert not r_mx_bug.unsupported, r_mx_bug.unsupported
    (f_mx,) = [x for x in r_mx_bug.findings if x.kind == "oob-read"]
    assert f_mx.tier == DEFINITE and f_mx.details["source"] == "tensor-op"
    _, _, cp_mx = _write_rec_and_cert(tmp_path, "fp8_mx_oob", d_mx_bug, ll, f_mx)
    assert verify.lean_check(cp_mx)[0] == verify.VERIFIED

    d_mx_fix = Dispatch(
        kernel="scaled_fp8_mx_mm", dispatch_kind="threads", grid=(32, 1, 1),
        threads_per_threadgroup=(32, 1, 1), pid=1, seq=0,
        buffers=[
            BufferBinding(0, 512, buffer_id="0x1", alloc_length=512, data=bytes([0x38] * 512), data_valid=True),
            BufferBinding(1, 16, buffer_id="0x2", alloc_length=16, data=bytes([0x7F] * 16), data_valid=True),
            BufferBinding(2, 512, buffer_id="0x3", alloc_length=512, data=bytes([0x38] * 512), data_valid=True),
            BufferBinding(3, 16, buffer_id="0x4", alloc_length=16, data=bytes([0x7F] * 16), data_valid=True),
            BufferBinding(4, 1024, buffer_id="0x5", alloc_length=1024, data=bytes(1024), data_valid=True),
        ],
    )
    r_mx_fix = leanstageb.run_dispatch(ll, d_mx_fix)
    assert not r_mx_fix.unsupported and r_mx_fix.findings == []
