"""Tests for exact-width Prove float terms, llvm.lifetime.*, fptosi/fptoui,
air.convert[.sat].*, and exact scalar float & integer intrinsics."""
from __future__ import annotations

from pathlib import Path

import pytest

from airlean.air.compile import compile_metal
from airlean.checks import prove

pytestmark = [pytest.mark.lean, pytest.mark.toolchain]


@pytest.fixture(scope="module", autouse=True)
def built():
    prove.require()


def _run(tmp_path: Path, src_name: str, src: str, spec: str, *, fast_math: bool = True, **kwargs) -> dict:
    p_src = tmp_path / src_name
    p_spec = tmp_path / "k.spec"
    p_src.write_text(src)
    p_spec.write_text(spec)
    target = compile_metal(p_src, fast_math=False) if (not fast_math and p_src.suffix == ".metal") else p_src
    return prove.prove(target, p_spec, **kwargs)


METAL_FLOAT_MEM = """
#include <metal_stdlib>
using namespace metal;

kernel void f32_tg_roundtrip(device const float* a [[buffer(0)]],
                             device float* out [[buffer(1)]],
                             threadgroup float* s [[threadgroup(0)]],
                             uint i [[thread_position_in_threadgroup]]) {
  s[i] = a[i] + 1.0f;
  threadgroup_barrier(mem_flags::mem_threadgroup);
  out[i] = s[i ^ 1u] * 2.0f;
}

kernel void f16_tg_roundtrip(device const half* a [[buffer(0)]],
                             device half* out [[buffer(1)]],
                             threadgroup half* s [[threadgroup(0)]],
                             uint i [[thread_position_in_threadgroup]]) {
  s[i] = a[i] + half(1.0h);
  threadgroup_barrier(mem_flags::mem_threadgroup);
  out[i] = s[i ^ 1u];
}

kernel void f32_bits_select(device const float* a [[buffer(0)]],
                            device const uint* flag [[buffer(1)]],
                            device uint* out [[buffer(2)]],
                            uint i [[thread_position_in_grid]]) {
  float v = flag[i] != 0u ? a[i] : -a[i];
  out[i] = as_type<uint>(v);
}

kernel void f32_intrinsics(device const float* a [[buffer(0)]],
                           device const float* b [[buffer(1)]],
                           device float* out [[buffer(2)]],
                           uint i [[thread_position_in_grid]]) {
  float y = fmin(a[i], b[i]);
  float z = fmax(a[i], b[i]);
  out[i] = saturate(ceil(y) + fabs(z) + floor(a[i]) + trunc(b[i]) - rint(a[i]));
}

kernel void f32_sqrt_precise(device const float* a [[buffer(0)]],
                             device float* out [[buffer(1)]],
                             uint i [[thread_position_in_grid]]) {
  out[i] = precise::sqrt(a[i]);
}
"""


def test_f32_store_load_roundtrip_proved_and_buggy_twin(tmp_path):
    spec_ok = """
kernel f32_tg_roundtrip
grid 4
threadgroup 4
threadgroup_memory 0 16
buffer 0 a f32[4]
buffer 1 out f32[4]
ensure for i in 0..4: out[i] == (a[i ^ 1] + 1.0) * 2.0
"""
    r = _run(tmp_path, "flt.metal", METAL_FLOAT_MEM, spec_ok, fast_math=False)
    assert r["status"] == "proved", r

    # Buggy twin: omits the + 1.0 before storing to threadgroup memory
    spec_bad = spec_ok.replace("(a[i ^ 1] + 1.0) * 2.0", "a[i ^ 1] * 2.0")
    r_bad = _run(tmp_path, "flt.metal", METAL_FLOAT_MEM, spec_bad, fast_math=False)
    assert r_bad["status"] == "refuted", r_bad


def test_f16_store_load_roundtrip_proved(tmp_path):
    spec = """
kernel f16_tg_roundtrip
grid 4
threadgroup 4
threadgroup_memory 0 8
buffer 0 a f16[4]
buffer 1 out f16[4]
ensure for i in 0..4: out[i] == a[i ^ 1] + f16(1.0)
"""
    r = _run(tmp_path, "flt.metal", METAL_FLOAT_MEM, spec, fast_math=False)
    assert r["status"] == "proved", r


def test_f32_bitcast_and_select_proved(tmp_path):
    spec = """
kernel f32_bits_select
grid 4
threadgroup 4
buffer 0 a f32[4]
buffer 1 flag u32[4]
buffer 2 out u32[4]
ensure for i in 0..4: out[i] == bits(flag[i] != 0 ? a[i] : -a[i])
"""
    r = _run(tmp_path, "flt.metal", METAL_FLOAT_MEM, spec)
    assert r["status"] == "proved", r


def test_exact_float_intrinsics_proved_and_buggy_twin(tmp_path):
    spec = """
kernel f32_intrinsics
grid 4
threadgroup 4
buffer 0 a f32[4]
buffer 1 b f32[4]
buffer 2 out f32[4]
ensure for i in 0..4: out[i] == saturate(ceil(fmin(a[i], b[i])) + fabs(fmax(a[i], b[i])) + floor(a[i]) + trunc(b[i]) - rint(a[i]))
"""
    r = _run(tmp_path, "flt.metal", METAL_FLOAT_MEM, spec, fast_math=False)
    assert r["status"] == "proved", r

    spec_sqrt = """
kernel f32_sqrt_precise
grid 4
threadgroup 4
buffer 0 a f32[4]
buffer 1 out f32[4]
ensure for i in 0..4: out[i] == sqrt(a[i])
"""
    r_sq = _run(tmp_path, "flt.metal", METAL_FLOAT_MEM, spec_sqrt, fast_math=False)
    assert r_sq["status"] == "proved", r_sq

    spec_sqrt_bad = spec_sqrt.replace("sqrt(a[i])", "fabs(a[i])")
    r_bad = _run(tmp_path, "flt.metal", METAL_FLOAT_MEM, spec_sqrt_bad, fast_math=False)
    assert r_bad["status"] == "refuted", r_bad


METAL_INT_INTR = """
#include <metal_stdlib>
using namespace metal;

kernel void int_med_rot(device const int* a [[buffer(0)]],
                        device const int* b [[buffer(1)]],
                        device const int* c [[buffer(2)]],
                        device int* out [[buffer(3)]],
                        uint i [[thread_position_in_grid]]) {
  int m = median3(a[i], b[i], c[i]);
  out[i] = rotate(m, 3);
}

kernel void int_sat_hadd_mulhi(device const ushort* a [[buffer(0)]],
                               device const ushort* b [[buffer(1)]],
                               device ushort* o_add [[buffer(2)]],
                               device ushort* o_sub [[buffer(3)]],
                               device ushort* o_hadd [[buffer(4)]],
                               device ushort* o_rhadd [[buffer(5)]],
                               device ushort* o_mulhi [[buffer(6)]],
                               device ushort* o_madhi [[buffer(7)]],
                               uint i [[thread_position_in_grid]]) {
  ushort x = a[i];
  ushort y = b[i];
  o_add[i] = addsat(x, y);
  o_sub[i] = subsat(x, y);
  o_hadd[i] = hadd(x, y);
  o_rhadd[i] = rhadd(x, y);
  o_mulhi[i] = mulhi(x, y);
  o_madhi[i] = madhi(x, y, x);
}
"""


def test_exact_int_intrinsics_proved_and_buggy_twin(tmp_path):
    spec_mr = """
kernel int_med_rot
grid 4
threadgroup 4
buffer 0 a i32[4]
buffer 1 b i32[4]
buffer 2 c i32[4]
buffer 3 out i32[4]
ensure for i in 0..4: out[i] == i32((u32(max(min(a[i], b[i]), min(max(a[i], b[i]), c[i]))) << 3) | (u32(max(min(a[i], b[i]), min(max(a[i], b[i]), c[i]))) >> 29))
"""
    r = _run(tmp_path, "int_intr.metal", METAL_INT_INTR, spec_mr)
    assert r["status"] == "proved", r

    spec_sat = """
kernel int_sat_hadd_mulhi
grid 4
threadgroup 4
buffer 0 a u16[4]
buffer 1 b u16[4]
buffer 2 o_add u16[4]
buffer 3 o_sub u16[4]
buffer 4 o_hadd u16[4]
buffer 5 o_rhadd u16[4]
buffer 6 o_mulhi u16[4]
buffer 7 o_madhi u16[4]
ensure for i in 0..4: o_add[i] == u16(min(u32(a[i]) + u32(b[i]), 65535))
ensure for i in 0..4: o_sub[i] == (a[i] < b[i] ? 0 : a[i] - b[i])
ensure for i in 0..4: o_hadd[i] == u16((u32(a[i]) + u32(b[i])) >> 1)
ensure for i in 0..4: o_rhadd[i] == u16((u32(a[i]) + u32(b[i]) + 1) >> 1)
ensure for i in 0..4: o_mulhi[i] == u16((u32(a[i]) * u32(b[i])) >> 16)
ensure for i in 0..4: o_madhi[i] == u16(((u32(a[i]) * u32(b[i])) >> 16) + u32(a[i]))
"""
    r2 = _run(tmp_path, "int_intr.metal", METAL_INT_INTR, spec_sat)
    assert r2["status"] == "proved", r2

    spec_sat_bad = spec_sat.replace("min(u32(a[i]) + u32(b[i]), 65535)", "u32(a[i]) + u32(b[i])")
    r_bad = _run(tmp_path, "int_intr.metal", METAL_INT_INTR, spec_sat_bad)
    assert r_bad["status"] == "refuted", r_bad


AIR_LIFETIME_AND_OPS = """
target datalayout = "e-p:64:64:64-i1:8:8-i8:8:8-i16:16:16-i32:32:32-i64:64:64-f32:32:32-f64:64:64-v16:16:16-v24:32:32-v32:32:32-v48:64:64-v64:64:64-v96:128:128-v128:128:128-v192:256:256-v256:256:256-v512:512:512-v1024:1024:1024-n8:16:32"
target triple = "air64-apple-macosx15.0.0"

declare void @llvm.lifetime.start.p1i8(i64, i8 addrspace(1)*)
declare void @llvm.lifetime.end.p1i8(i64, i8 addrspace(1)*)
declare void @llvm.lifetime.start.p0i8(i64, i8*)
declare void @llvm.lifetime.end.p0i8(i64, i8*)
declare i16 @llvm.abs.i16(i16, i1)
declare i16 @llvm.sadd.sat.i16(i16, i16)
declare i16 @llvm.ssub.sat.i16(i16, i16)
declare i8 @air.convert.sat.u.i8.s.i32(i32)
declare i16 @air.convert.s.i16.s.i32(i32)
declare i32 @air.normalize_function_constant_predicate.i32(i32)

define void @k_lifetime(i32 addrspace(1)* %a, i32 addrspace(1)* %out, i32 %tid) {
entry:
  %p1 = bitcast i32 addrspace(1)* %a to i8 addrspace(1)*
  call void @llvm.lifetime.start.p1i8(i64 16, i8 addrspace(1)* %p1)
  call void @llvm.lifetime.start.p0i8(i64 4, i8* null)
  %idx = zext i32 %tid to i64
  %pa = getelementptr inbounds i32, i32 addrspace(1)* %a, i64 %idx
  %v = load i32, i32 addrspace(1)* %pa, align 4
  %po = getelementptr inbounds i32, i32 addrspace(1)* %out, i64 %idx
  store i32 %v, i32 addrspace(1)* %po, align 4
  call void @llvm.lifetime.end.p0i8(i64 4, i8* null)
  call void @llvm.lifetime.end.p1i8(i64 16, i8 addrspace(1)* %p1)
  ret void
}

define void @k_fptosi_safe(i8 addrspace(1)* %a, i32 addrspace(1)* %out, i32 %tid) {
entry:
  %idx = zext i32 %tid to i64
  %pa = getelementptr inbounds i8, i8 addrspace(1)* %a, i64 %idx
  %v = load i8, i8 addrspace(1)* %pa, align 1
  %f = sitofp i8 %v to float
  %r = fptosi float %f to i32
  %po = getelementptr inbounds i32, i32 addrspace(1)* %out, i64 %idx
  store i32 %r, i32 addrspace(1)* %po, align 4
  ret void
}

define void @k_fptosi_unsafe(float addrspace(1)* %a, i32 addrspace(1)* %out, i32 %tid) {
entry:
  %idx = zext i32 %tid to i64
  %pa = getelementptr inbounds float, float addrspace(1)* %a, i64 %idx
  %f = load float, float addrspace(1)* %pa, align 4
  %r = fptosi float %f to i32
  %po = getelementptr inbounds i32, i32 addrspace(1)* %out, i64 %idx
  store i32 %r, i32 addrspace(1)* %po, align 4
  ret void
}

define void @k_conv_abs_sat_fc(i32 addrspace(1)* %a, i16 addrspace(1)* %b, i16 addrspace(1)* %c, i8 addrspace(1)* %o_u8, i16 addrspace(1)* %o_i16, i16 addrspace(1)* %o_abs, i16 addrspace(1)* %o_sadd, i16 addrspace(1)* %o_ssub, i32 addrspace(1)* %o_fc, i32 %tid) {
entry:
  %idx = zext i32 %tid to i64
  %pa = getelementptr inbounds i32, i32 addrspace(1)* %a, i64 %idx
  %va = load i32, i32 addrspace(1)* %pa, align 4
  %pb = getelementptr inbounds i16, i16 addrspace(1)* %b, i64 %idx
  %vb = load i16, i16 addrspace(1)* %pb, align 2
  %pc = getelementptr inbounds i16, i16 addrspace(1)* %c, i64 %idx
  %vc = load i16, i16 addrspace(1)* %pc, align 2
  %r_u8 = call i8 @air.convert.sat.u.i8.s.i32(i32 %va)
  %r_i16 = call i16 @air.convert.s.i16.s.i32(i32 %va)
  %r_abs = call i16 @llvm.abs.i16(i16 %vb, i1 true)
  %r_sadd = call i16 @llvm.sadd.sat.i16(i16 %vb, i16 %vc)
  %r_ssub = call i16 @llvm.ssub.sat.i16(i16 %vb, i16 %vc)
  %r_fc = call i32 @air.normalize_function_constant_predicate.i32(i32 %va)
  %p0 = getelementptr inbounds i8, i8 addrspace(1)* %o_u8, i64 %idx
  store i8 %r_u8, i8 addrspace(1)* %p0, align 1
  %p1 = getelementptr inbounds i16, i16 addrspace(1)* %o_i16, i64 %idx
  store i16 %r_i16, i16 addrspace(1)* %p1, align 2
  %p2 = getelementptr inbounds i16, i16 addrspace(1)* %o_abs, i64 %idx
  store i16 %r_abs, i16 addrspace(1)* %p2, align 2
  %p3 = getelementptr inbounds i16, i16 addrspace(1)* %o_sadd, i64 %idx
  store i16 %r_sadd, i16 addrspace(1)* %p3, align 2
  %p4 = getelementptr inbounds i16, i16 addrspace(1)* %o_ssub, i64 %idx
  store i16 %r_ssub, i16 addrspace(1)* %p4, align 2
  %p5 = getelementptr inbounds i32, i32 addrspace(1)* %o_fc, i64 %idx
  store i32 %r_fc, i32 addrspace(1)* %p5, align 4
  ret void
}

!air.kernel = !{!0, !10, !20, !30}

!0 = !{void (i32 addrspace(1)*, i32 addrspace(1)*, i32)* @k_lifetime, !1, !2}
!1 = !{}
!2 = !{!3, !4, !5}
!3 = !{i32 0, !"air.buffer", !"air.location_index", i32 0, i32 1, !"air.read", !"air.address_space", i32 1, !"air.arg_type_name", !"int", !"air.arg_name", !"a"}
!4 = !{i32 1, !"air.buffer", !"air.location_index", i32 1, i32 1, !"air.write", !"air.address_space", i32 1, !"air.arg_type_name", !"int", !"air.arg_name", !"out"}
!5 = !{i32 2, !"air.thread_position_in_grid", !"air.arg_type_name", !"uint", !"air.arg_name", !"tid"}

!10 = !{void (i8 addrspace(1)*, i32 addrspace(1)*, i32)* @k_fptosi_safe, !1, !12}
!12 = !{!13, !14, !5}
!13 = !{i32 0, !"air.buffer", !"air.location_index", i32 0, i32 1, !"air.read", !"air.address_space", i32 1, !"air.arg_type_name", !"char", !"air.arg_name", !"a"}
!14 = !{i32 1, !"air.buffer", !"air.location_index", i32 1, i32 1, !"air.write", !"air.address_space", i32 1, !"air.arg_type_name", !"int", !"air.arg_name", !"out"}

!20 = !{void (float addrspace(1)*, i32 addrspace(1)*, i32)* @k_fptosi_unsafe, !1, !22}
!22 = !{!23, !14, !5}
!23 = !{i32 0, !"air.buffer", !"air.location_index", i32 0, i32 1, !"air.read", !"air.address_space", i32 1, !"air.arg_type_name", !"float", !"air.arg_name", !"a"}

!30 = !{void (i32 addrspace(1)*, i16 addrspace(1)*, i16 addrspace(1)*, i8 addrspace(1)*, i16 addrspace(1)*, i16 addrspace(1)*, i16 addrspace(1)*, i16 addrspace(1)*, i32 addrspace(1)*, i32)* @k_conv_abs_sat_fc, !1, !32}
!32 = !{!3, !33, !34, !35, !36, !37, !38, !39, !40, !41}
!33 = !{i32 1, !"air.buffer", !"air.location_index", i32 1, i32 1, !"air.read", !"air.address_space", i32 1, !"air.arg_type_name", !"short", !"air.arg_name", !"b"}
!34 = !{i32 2, !"air.buffer", !"air.location_index", i32 2, i32 1, !"air.read", !"air.address_space", i32 1, !"air.arg_type_name", !"short", !"air.arg_name", !"c"}
!35 = !{i32 3, !"air.buffer", !"air.location_index", i32 3, i32 1, !"air.write", !"air.address_space", i32 1, !"air.arg_type_name", !"uchar", !"air.arg_name", !"o_u8"}
!36 = !{i32 4, !"air.buffer", !"air.location_index", i32 4, i32 1, !"air.write", !"air.address_space", i32 1, !"air.arg_type_name", !"short", !"air.arg_name", !"o_i16"}
!37 = !{i32 5, !"air.buffer", !"air.location_index", i32 5, i32 1, !"air.write", !"air.address_space", i32 1, !"air.arg_type_name", !"short", !"air.arg_name", !"o_abs"}
!38 = !{i32 6, !"air.buffer", !"air.location_index", i32 6, i32 1, !"air.write", !"air.address_space", i32 1, !"air.arg_type_name", !"short", !"air.arg_name", !"o_sadd"}
!39 = !{i32 7, !"air.buffer", !"air.location_index", i32 7, i32 1, !"air.write", !"air.address_space", i32 1, !"air.arg_type_name", !"short", !"air.arg_name", !"o_ssub"}
!40 = !{i32 8, !"air.buffer", !"air.location_index", i32 8, i32 1, !"air.write", !"air.address_space", i32 1, !"air.arg_type_name", !"int", !"air.arg_name", !"o_fc"}
!41 = !{i32 9, !"air.thread_position_in_grid", !"air.arg_type_name", !"uint", !"air.arg_name", !"tid"}
"""


def test_llvm_lifetime_shared_and_null_private_proved(tmp_path):
    spec = """
kernel k_lifetime
grid 4
threadgroup 4
buffer 0 a i32[4]
buffer 1 out i32[4]
ensure for i in 0..4: out[i] == a[i]
"""
    r = _run(tmp_path, "j5.ll", AIR_LIFETIME_AND_OPS, spec)
    assert r["status"] == "proved", r


def test_fptosi_obligations_and_refutation(tmp_path):
    # Unconstrained float can be NaN / out of i32 range -> fptosi obligation must NOT be proved
    spec_unsafe = """
kernel k_fptosi_unsafe
grid 2
threadgroup 2
buffer 0 a f32[2]
buffer 1 out i32[2]
ensure for i in 0..2: out[i] == i32(a[i])
"""
    r_unsafe = _run(tmp_path, "j5.ll", AIR_LIFETIME_AND_OPS, spec_unsafe)
    assert r_unsafe["status"] != "proved", r_unsafe

    # Constant in-range float literal -> fptosi obligation holds -> proved
    spec_const = """
kernel k_fptosi_unsafe
grid 2
threadgroup 2
buffer 0 a f32[2] = 3.5, -7.25
buffer 1 out i32[2]
ensure for i in 0..2: out[i] == i32(a[i])
"""
    r_const = _run(tmp_path, "j5.ll", AIR_LIFETIME_AND_OPS, spec_const)
    assert r_const["status"] == "proved", r_const


def test_air_convert_llvm_abs_sat_and_norm_fc(tmp_path):
    spec = """
kernel k_conv_abs_sat_fc
grid 2
threadgroup 2
buffer 0 a i32[2]
buffer 1 b i16[2]
buffer 2 c i16[2]
buffer 3 o_u8 u8[2]
buffer 4 o_i16 i16[2]
buffer 5 o_abs i16[2]
buffer 6 o_sadd i16[2]
buffer 7 o_ssub i16[2]
buffer 8 o_fc i32[2]
require for i in 0..2: b[i] != -32768
ensure for i in 0..2: o_u8[i] == u8(a[i] < 0 ? 0 : (a[i] > 255 ? 255 : a[i]))
ensure for i in 0..2: o_i16[i] == i16(a[i])
ensure for i in 0..2: o_abs[i] == (b[i] < 0 ? -b[i] : b[i])
ensure for i in 0..2: o_sadd[i] == i16(max(min(i32(b[i]) + i32(c[i]), 32767), -32768))
ensure for i in 0..2: o_ssub[i] == i16(max(min(i32(b[i]) - i32(c[i]), 32767), -32768))
ensure for i in 0..2: o_fc[i] == (a[i] != 0 ? i32(1) : i32(0))
"""
    r = _run(tmp_path, "j5.ll", AIR_LIFETIME_AND_OPS, spec)
    assert r["status"] == "proved", r

    # Removing the b[i] != -32768 precondition lets llvm.abs(..., true) hit INT_MIN poison -> NOT proved!
    spec_intmin = spec.replace("require for i in 0..2: b[i] != -32768\n", "")
    r_bad = _run(tmp_path, "j5.ll", AIR_LIFETIME_AND_OPS, spec_intmin)
    assert r_bad["status"] == "refuted", r_bad
