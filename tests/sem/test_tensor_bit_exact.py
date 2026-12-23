"""Tests for bit-exact tensor op value model for matmul2d and convolution2d."""
from __future__ import annotations

import numpy as np
import pytest

from airlean.air.compile import compile_metal, std_supported
from airlean.dispatch import DEFINITE, BufferBinding, Dispatch
from airlean.hazard.access import access_sets
from airlean.hw import is_nax_build
from airlean.lean.stageb import run_dispatch
from eval.research.harness import gpu

pytestmark = [pytest.mark.toolchain, pytest.mark.lean]


def _f32_to_bf16_u16(arr: np.ndarray) -> np.ndarray:
    u = np.asarray(arr, np.float32).view(np.uint32)
    return ((u + 0x7FFF + ((u >> 16) & 1)) >> 16).astype(np.uint16)


@pytest.mark.gpu
@pytest.mark.parametrize(
    "lt,rt,dt,ta,tb,tc",
    [
        ("f16", "f32", "f32", "half", "float", "float"),
        ("f32", "bf16", "f32", "float", "bfloat", "float"),
        ("bf16", "f32", "f32", "bfloat", "float", "float"),
        ("f16", "bf16", "f32", "half", "bfloat", "float"),
        ("bf16", "f16", "f32", "bfloat", "half", "float"),
        ("u8", "u8", "i32", "uint8_t", "uint8_t", "int32_t"),
    ],
)
def test_matmul2d_newly_exact_types_match_gpu_bit_for_bit(lt, rt, dt, ta, tb, tc):
    M, N, K = 16, 16, 32
    src = f"""
#include <metal_stdlib>
#include <metal_tensor>
#include <MetalPerformancePrimitives/MetalPerformancePrimitives.h>
using namespace metal;
using namespace mpp::tensor_ops;
kernel void mm_exact(device {ta}* a [[buffer(0)]], device {tb}* b [[buffer(1)]], device {tc}* c [[buffer(2)]]) {{
  auto A = tensor<device {ta}, dextents<int32_t, 2>, tensor_inline>(a, dextents<int32_t, 2>({K}, {M}));
  auto B = tensor<device {tb}, dextents<int32_t, 2>, tensor_inline>(b, dextents<int32_t, 2>({N}, {K}));
  auto C = tensor<device {tc}, dextents<int32_t, 2>, tensor_inline>(c, dextents<int32_t, 2>({N}, {M}));
  constexpr auto desc = matmul2d_descriptor({M}, {N}, {K}, false, false, false);
  matmul2d<desc, execution_simdgroups<1>> op;
  auto cT = op.template get_destination_cooperative_tensor<decltype(A), decltype(B), {tc}>();
  for (uint16_t i = 0; i < cT.get_capacity(); ++i) if (cT.is_valid_element(i)) cT[i] = 0;
  op.run(A, B, cT);
  cT.store(C);
}}
"""
    rng = np.random.default_rng(77)

    def _mk(t: str, shape: tuple[int, int]) -> np.ndarray:
        if t == "u8":
            return rng.integers(0, 256, shape, dtype=np.uint8)
        raw = rng.standard_normal(shape).astype(np.float32) * 3.0
        if t == "f32":
            return raw
        if t == "f16":
            return raw.astype(np.float16)
        return _f32_to_bf16_u16(raw)

    A = _mk(lt, (M, K))
    B = _mk(rt, (K, N))
    C = np.zeros((M, N), dtype=np.int32 if dt == "i32" else np.float32)

    if not std_supported("metal4.0"):
        pytest.skip("Metal 4.0 toolchain required")
    if is_nax_build():
        if (lt, rt, dt) in {("f16", "bf16", "f32"), ("bf16", "f16", "f32")}:
            pytest.skip(f"{lt}x{rt}->{dt} uses approximate NAX accumulation on Apple10+/11")
        # On Apple10+/11 NAX, cooperative_tensor_store stops conservatively because per-lane
        # layout differs from Apple9's 8x8 simdgroup_matrix; test non-cooperative run(A, B, C).
        src = src.replace(
            f"  auto cT = op.template get_destination_cooperative_tensor<decltype(A), decltype(B), {tc}>();\n"
            f"  for (uint16_t i = 0; i < cT.get_capacity(); ++i) if (cT.is_valid_element(i)) cT[i] = 0;\n"
            f"  op.run(A, B, cT);\n"
            f"  cT.store(C);",
            "  op.run(A, B, C);",
        )
    g = gpu()
    r_gpu = g.run(src, "mm_exact", (1,), (32,), [A, B, C], kind="threadgroups", std="4.0")
    assert r_gpu.ok, r_gpu.error

    ll = compile_metal(text=src, std="metal4.0")
    d = Dispatch(
        kernel="mm_exact",
        dispatch_kind="threadgroups",
        grid=(1, 1, 1),
        threads_per_threadgroup=(32, 1, 1),
        source=src,
        compile_options={"languageVersion": "4.0"},
        buffers=[
            BufferBinding(0, A.nbytes, data=A.tobytes(), data_valid=True, buffer_id="b0"),
            BufferBinding(1, B.nbytes, data=B.tobytes(), data_valid=True, buffer_id="b1"),
            BufferBinding(2, C.nbytes, data=C.tobytes(), data_valid=True, buffer_id="b2"),
        ],
    )
    res = run_dispatch(ll, d)
    assert not res.unsupported, res.unsupported
    assert res.findings == [], res.findings
    acc = access_sets(d)
    assert acc.final["b2"][0].tobytes() == r_gpu.bufs[2].tobytes()


@pytest.mark.gpu
@pytest.mark.parametrize(
    "ta_n,tw_n,ta,tw",
    [
        ("u8", "u8", "uint8_t", "uint8_t"),
        ("i8", "u8", "int8_t", "uint8_t"),
    ],
)
def test_conv2d_newly_exact_int8_types_match_gpu_bit_for_bit(ta_n, tw_n, ta, tw):
    O, C, W, H, KW, KH = 8, 8, 4, 4, 3, 3
    src = f"""
#include <metal_stdlib>
#include <metal_tensor>
#include <MetalPerformancePrimitives/MetalPerformancePrimitives.h>
using namespace metal;
using namespace mpp::tensor_ops;
kernel void cv_exact(device {ta}* a [[buffer(0)]], device {tw}* w [[buffer(1)]], device int32_t* d [[buffer(2)]]) {{
  auto A = tensor<device {ta}, dextents<int32_t, 4>, tensor_inline>(a, dextents<int32_t, 4>({C}, {W}, {H}, 1));
  auto Wt = tensor<device {tw}, dextents<int32_t, 4>, tensor_inline>(w, dextents<int32_t, 4>({C}, {KW}, {KH}, {O}));
  auto D = tensor<device int32_t, dextents<int32_t, 4>, tensor_inline>(d, dextents<int32_t, 4>({O}, {W}, {H}, 1));
  constexpr auto desc = convolution2d_descriptor(int4({O}, {W}, {H}, 1), int4({C}, {W}, {H}, 1), int2({KW}, {KH}));
  convolution2d<desc, execution_simdgroups<1>> op;
  auto cT = op.template get_destination_cooperative_tensor<decltype(A), decltype(Wt), int32_t>();
  for (uint16_t i = 0; i < cT.get_capacity(); ++i) if (cT.is_valid_element(i)) cT[i] = 0;
  op.run(A, Wt, cT);
  cT.store(D);
}}
"""
    rng = np.random.default_rng(19)
    A = rng.integers(-64, 64, (1, H, W, C), dtype=np.int8) if ta_n == "i8" else rng.integers(0, 128, (1, H, W, C), dtype=np.uint8)
    Wt = rng.integers(0, 128, (O, KH, KW, C), dtype=np.uint8)
    D = np.zeros((1, H, W, O), dtype=np.int32)

    if not std_supported("metal4.0"):
        pytest.skip("Metal 4.0 toolchain required")
    g = gpu()
    r_gpu = g.run(src, "cv_exact", (1,), (32,), [A, Wt, D], kind="threadgroups", std="4.0")
    assert r_gpu.ok, r_gpu.error

    ll = compile_metal(text=src, std="metal4.0")
    d = Dispatch(
        kernel="cv_exact",
        dispatch_kind="threadgroups",
        grid=(1, 1, 1),
        threads_per_threadgroup=(32, 1, 1),
        source=src,
        compile_options={"languageVersion": "4.0"},
        buffers=[
            BufferBinding(0, A.nbytes, data=A.tobytes(), data_valid=True, buffer_id="b0"),
            BufferBinding(1, Wt.nbytes, data=Wt.tobytes(), data_valid=True, buffer_id="b1"),
            BufferBinding(2, D.nbytes, data=D.tobytes(), data_valid=True, buffer_id="b2"),
        ],
    )
    res = run_dispatch(ll, d)
    assert not res.unsupported, res.unsupported
    assert res.findings == [], res.findings
    acc = access_sets(d)
    assert acc.final["b2"][0].tobytes() == r_gpu.bufs[2].tobytes()


def _u8_matmul2d_air(guarded: bool) -> str:
    """Toolchain-independent AIR for cooperative u8 x u8 -> i32 matmul2d + downstream store."""
    from test_sem_ir import mod
    U8, I32 = 8, 0x20000020
    PRE = "i32 2, i32 16, i32 16, i32 16, i8 0, i8 0, i8 0, i32 0"

    def desc(name: str, base: str, code: int) -> str:
        return f"""
  %{name} = alloca [32 x i8], align 8
  %{name}e = alloca [2 x i32], align 4
  %{name}s = alloca [2 x i32], align 4
  %{name}e0 = getelementptr [2 x i32], [2 x i32]* %{name}e, i64 0, i64 0
  store i32 16, i32* %{name}e0, align 4
  %{name}e1 = getelementptr [2 x i32], [2 x i32]* %{name}e, i64 0, i64 1
  store i32 16, i32* %{name}e1, align 4
  %{name}s0 = getelementptr [2 x i32], [2 x i32]* %{name}s, i64 0, i64 0
  store i32 1, i32* %{name}s0, align 4
  %{name}s1 = getelementptr [2 x i32], [2 x i32]* %{name}s, i64 0, i64 1
  store i32 16, i32* %{name}s1, align 4
  %{name}p = bitcast [32 x i8]* %{name} to i8*
  %{name}ep = bitcast [2 x i32]* %{name}e to i8*
  %{name}sp = bitcast [2 x i32]* %{name}s to i8*
  call void @air.init_strided_private_tensor.i32.global(i8* %{name}p, i16 2, i8 addrspace(1)* {base}, i8* %{name}ep, i8* %{name}sp, i8 {code})"""

    guard_ir = """
  %ok = icmp slt i32 %v0, 4
  br i1 %ok, label %wr, label %done""" if guarded else """
  br label %wr"""

    body = """
  %pa = bitcast i32 addrspace(1)* %in to i8 addrspace(1)*
  %pb = getelementptr i8, i8 addrspace(1)* %pa, i64 256
  %pc = getelementptr i8, i8 addrspace(1)* %pa, i64 512""" + \
        desc("a", "%pa", 4) + desc("b", "%pb", 4) + desc("c", "%pc", 7) + f"""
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
  %ct = alloca [8 x i32], align 4
  %ctp = bitcast [8 x i32]* %ct to i8*
  call void @__tensorops_impl_matmul2d_op_run_cooperative_dv_ui8_dv_ui8_i32(i8* %mdp, i8* %ap, i32 2, i8* %bp, i32 2, i8* %ctp, i32 32)
  call void @__tensorops_impl_matmul2d_op_cooperative_tensor_store_dv_i32({PRE}, i8* %ctp, i8* %cp, i32 2, i32 {U8}, i32 {U8}, i32 {I32}, i32 32)
  call void @air.wg.barrier(i32 1, i32 1)
  %is0 = icmp eq i32 %gid, 0
  br i1 %is0, label %use, label %done
use:
  %c0p = bitcast i8 addrspace(1)* %pc to i32 addrspace(1)*
  %v0 = load i32, i32 addrspace(1)* %c0p, align 4{guard_ir}
wr:
  %idx = sext i32 %v0 to i64
  %op = getelementptr i32, i32 addrspace(1)* %out, i64 %idx
  store i32 1, i32 addrspace(1)* %op, align 4
  br label %done
done:
  ret void"""
    extra = """
declare void @air.init_strided_private_tensor.i32.global(i8*, i16, i8 addrspace(1)*, i8*, i8*, i8)
declare void @__tensorops_impl_matmul2d_op_run_cooperative_dv_ui8_dv_ui8_i32(i8*, i8*, i32, i8*, i32, i8*, i32)
declare void @__tensorops_impl_matmul2d_op_cooperative_tensor_store_dv_i32(i32, i32, i32, i32, i8, i8, i8, i32, i8*, i8*, i32, i32, i32, i32, i32)
declare void @air.wg.barrier(i32, i32)
"""
    return mod(body, extra)


def test_exact_matmul2d_u8_u8_i32_downstream_oob_is_definite_and_fixed_is_clean(tmp_path):
    """Verify exact (non-APPROX) taint on newly exact `u8 x u8 -> i32` produces DEFINITE OOB on bug and 0 on fix."""
    A = np.ones((16, 16), dtype=np.uint8)
    B = np.ones((16, 16), dtype=np.uint8)
    C = np.zeros((16, 16), dtype=np.int32)
    out = np.zeros(4, dtype=np.uint32)

    # Toolchain-independent AIR test (runs on both Metal 4.0 and Metal 4.1 toolchains).
    in_buf = A.tobytes() + B.tobytes() + C.tobytes()
    d_ir = Dispatch(
        kernel="k",
        dispatch_kind="threads",
        grid=(32, 1, 1),
        threads_per_threadgroup=(32, 1, 1),
        buffers=[
            BufferBinding(0, out.nbytes, data=out.tobytes(), data_valid=True, buffer_id="b0"),
            BufferBinding(1, len(in_buf), data=in_buf, data_valid=True, buffer_id="b1"),
        ],
    )
    from airlean.engine.runopts import SemOptions
    bug_ll = tmp_path / "mm_bug.ll"
    bug_ll.write_text(_u8_matmul2d_air(guarded=False).text)
    r_ir_bug = run_dispatch(bug_ll, d_ir, options=SemOptions(ftz=True, nax=False))
    assert not r_ir_bug.unsupported, r_ir_bug.unsupported
    assert any(f.kind == "oob-write" and f.tier == DEFINITE for f in r_ir_bug.findings), r_ir_bug.findings

    # Under NAX (Apple10+), `u8 x u8 -> i32` uses the measured 16x16 NAX layout and bit-exact
    # integer accumulation, so the buggy kernel produces DEFINITE OOB and the fixed kernel is clean.
    r_ir_nax = run_dispatch(bug_ll, d_ir, options=SemOptions(ftz=True, nax=True))
    assert not r_ir_nax.unsupported, r_ir_nax.unsupported
    assert any(f.kind == "oob-write" and f.tier == DEFINITE for f in r_ir_nax.findings), r_ir_nax.findings

    ok_ll = tmp_path / "mm_ok.ll"
    ok_ll.write_text(_u8_matmul2d_air(guarded=True).text)
    r_ir_ok = run_dispatch(ok_ll, d_ir, options=SemOptions(ftz=True, nax=False))
    assert not r_ir_ok.unsupported, r_ir_ok.unsupported
    assert r_ir_ok.findings == [], r_ir_ok.findings
    r_ir_ok_nax = run_dispatch(ok_ll, d_ir, options=SemOptions(ftz=True, nax=True))
    assert not r_ir_ok_nax.unsupported, r_ir_ok_nax.unsupported
    assert r_ir_ok_nax.findings == [], r_ir_ok_nax.findings


def test_exact_matmul2d_u8_u8_i32_downstream_oob_metal41_compile():
    """Compile the `u8 x u8 -> i32` matmul2d downstream-OOB pair on Metal 4.1+ toolchains."""
    if not std_supported("metal4.1"):
        pytest.skip("Metal 4.1 toolchain required")

    A = np.ones((16, 16), dtype=np.uint8)
    B = np.ones((16, 16), dtype=np.uint8)
    C = np.zeros((16, 16), dtype=np.int32)
    out = np.zeros(4, dtype=np.uint32)

    src = """
#include <metal_stdlib>
#include <metal_tensor>
#include <MetalPerformancePrimitives/MetalPerformancePrimitives.h>
using namespace metal;
using namespace mpp::tensor_ops;

kernel void mm_idx_bug(device uint8_t* a [[buffer(0)]], device uint8_t* b [[buffer(1)]],
                       device int32_t* c [[buffer(2)]], device uint* out [[buffer(3)]],
                       uint tid [[thread_index_in_threadgroup]]) {
  auto A = tensor<device uint8_t, dextents<int32_t, 2>, tensor_inline>(a, dextents<int32_t, 2>(16, 16));
  auto B = tensor<device uint8_t, dextents<int32_t, 2>, tensor_inline>(b, dextents<int32_t, 2>(16, 16));
  auto C = tensor<device int32_t, dextents<int32_t, 2>, tensor_inline>(c, dextents<int32_t, 2>(16, 16));
  constexpr auto desc = matmul2d_descriptor(16, 16, 16, false, false, false);
  matmul2d<desc, execution_simdgroups<1>> op;
  auto cT = op.template get_destination_cooperative_tensor<decltype(A), decltype(B), int32_t>();
  for (uint16_t i = 0; i < cT.get_capacity(); ++i) if (cT.is_valid_element(i)) cT[i] = 0;
  op.run(A, B, cT);
  cT.store(C);
  threadgroup_barrier(mem_flags::mem_device);
  if (tid == 0) {
    out[c[0]] = 1u;  // c[0] == 16 -> OOB write on 4-element `out`
  }
}

kernel void mm_idx_ok(device uint8_t* a [[buffer(0)]], device uint8_t* b [[buffer(1)]],
                      device int32_t* c [[buffer(2)]], device uint* out [[buffer(3)]],
                      uint tid [[thread_index_in_threadgroup]]) {
  auto A = tensor<device uint8_t, dextents<int32_t, 2>, tensor_inline>(a, dextents<int32_t, 2>(16, 16));
  auto B = tensor<device uint8_t, dextents<int32_t, 2>, tensor_inline>(b, dextents<int32_t, 2>(16, 16));
  auto C = tensor<device int32_t, dextents<int32_t, 2>, tensor_inline>(c, dextents<int32_t, 2>(16, 16));
  constexpr auto desc = matmul2d_descriptor(16, 16, 16, false, false, false);
  matmul2d<desc, execution_simdgroups<1>> op;
  auto cT = op.template get_destination_cooperative_tensor<decltype(A), decltype(B), int32_t>();
  for (uint16_t i = 0; i < cT.get_capacity(); ++i) if (cT.is_valid_element(i)) cT[i] = 0;
  op.run(A, B, cT);
  cT.store(C);
  threadgroup_barrier(mem_flags::mem_device);
  if (tid == 0 && c[0] < 4) {
    out[c[0]] = 1u;
  }
}
"""
    if is_nax_build():
        # NAX uses non-cooperative run(A, B, C) for exact destination writes (cT.store stops conservatively).
        src = src.replace(
            "  auto cT = op.template get_destination_cooperative_tensor<decltype(A), decltype(B), int32_t>();\n"
            "  for (uint16_t i = 0; i < cT.get_capacity(); ++i) if (cT.is_valid_element(i)) cT[i] = 0;\n"
            "  op.run(A, B, cT);\n"
            "  cT.store(C);",
            "  op.run(A, B, C);",
        )
    ll = compile_metal(text=src, std="metal4.0")

    def _d(name: str) -> Dispatch:
        return Dispatch(
            kernel=name,
            dispatch_kind="threadgroups",
            grid=(1, 1, 1),
            threads_per_threadgroup=(32, 1, 1),
            source=src,
            compile_options={"languageVersion": "4.0"},
            buffers=[
                BufferBinding(0, A.nbytes, data=A.tobytes(), data_valid=True, buffer_id="b0"),
                BufferBinding(1, B.nbytes, data=B.tobytes(), data_valid=True, buffer_id="b1"),
                BufferBinding(2, C.nbytes, data=C.tobytes(), data_valid=True, buffer_id="b2"),
                BufferBinding(3, out.nbytes, data=out.tobytes(), data_valid=True, buffer_id="b3"),
            ],
        )

    r_bug = run_dispatch(ll, _d("mm_idx_bug"))
    assert not r_bug.unsupported, r_bug.unsupported
    assert any(f.kind == "oob-write" and f.tier == DEFINITE for f in r_bug.findings), r_bug.findings

    r_ok = run_dispatch(ll, _d("mm_idx_ok"))
    assert not r_ok.unsupported, r_ok.unsupported
    assert r_ok.findings == [], r_ok.findings
