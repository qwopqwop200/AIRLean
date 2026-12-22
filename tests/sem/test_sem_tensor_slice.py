"""Buggy/fixed kernel test pairs for Metal 4 tensor `slice`, element pointers, element
load/store intrinsics (`i32`/`i64`, signed/unsigned, `global`/`local`/`constant`/`private`,
null-argument copy/conversion slices, races through element pointers), and `--preview` graduation."""
from __future__ import annotations

import copy
import json
from pathlib import Path

import numpy as np
import pytest
from air_ref import air_file
from test_sem_ir import mod

from airlean.air.compile import compile_metal, std_supported
from airlean.dispatch import DEFINITE, BufferBinding, Dispatch
from airlean.engine import verify
from airlean.engine.findings import gate_preview, guard_tiers, tier_violation
from airlean.engine.runopts import SemOptions
from airlean.lean import stageb as leanstageb

pytestmark = pytest.mark.lean


def _write_cert(tmp_path: Path, name: str, d: Dispatch, ll: str, f) -> tuple[dict, Path]:
    rec = tmp_path / f"{name}.jsonl"
    rec.write_text(d.to_json() + "\n")
    lines = verify.dispatch_lines(rec, {d.key()})
    cert = verify.certificate(f, d, d, ll, rec, lines[d.key()])
    cp = tmp_path / f"{name}.cert.json"
    cp.write_text(json.dumps(cert))
    return cert, cp


def _two_buf_dispatch(in_bytes: int, out_bytes: int = 16, *, tpt: int = 1, grid: int = 1) -> Dispatch:
    a = np.arange(32, dtype=np.float32) + 1.0
    return Dispatch(
        kernel="k",
        dispatch_kind="threads",
        grid=(grid, 1, 1),
        threads_per_threadgroup=(tpt, 1, 1),
        pid=1,
        seq=0,
        buffers=[
            BufferBinding(0, out_bytes, buffer_id="0xa", alloc_length=out_bytes,
                          data=bytes(out_bytes), data_valid=True),
            BufferBinding(1, in_bytes, buffer_id="0xb", alloc_length=in_bytes,
                          data=a.tobytes()[:in_bytes], data_valid=True),
        ],
    )


def _slice_u32_ir(off0: int, off1: int, ext0: int, ext1: int, idx0: int, idx1: int) -> str:
    body = f"""  %d0 = alloca [32 x i8], align 8
  %d1 = alloca [32 x i8], align 8
  %ext = alloca [2 x i32], align 4
  %str = alloca [2 x i32], align 4
  %off = alloca [2 x i32], align 4
  %sext = alloca [2 x i32], align 4
  %idx = alloca [2 x i32], align 4
  %e0 = getelementptr inbounds [2 x i32], [2 x i32]* %ext, i32 0, i32 0
  store i32 4, i32* %e0, align 4
  %e1 = getelementptr inbounds [2 x i32], [2 x i32]* %ext, i32 0, i32 1
  store i32 4, i32* %e1, align 4
  %s0 = getelementptr inbounds [2 x i32], [2 x i32]* %str, i32 0, i32 0
  store i32 1, i32* %s0, align 4
  %s1 = getelementptr inbounds [2 x i32], [2 x i32]* %str, i32 0, i32 1
  store i32 4, i32* %s1, align 4
  %o0 = getelementptr inbounds [2 x i32], [2 x i32]* %off, i32 0, i32 0
  store i32 {off0}, i32* %o0, align 4
  %o1 = getelementptr inbounds [2 x i32], [2 x i32]* %off, i32 0, i32 1
  store i32 {off1}, i32* %o1, align 4
  %se0 = getelementptr inbounds [2 x i32], [2 x i32]* %sext, i32 0, i32 0
  store i32 {ext0}, i32* %se0, align 4
  %se1 = getelementptr inbounds [2 x i32], [2 x i32]* %sext, i32 0, i32 1
  store i32 {ext1}, i32* %se1, align 4
  %i0 = getelementptr inbounds [2 x i32], [2 x i32]* %idx, i32 0, i32 0
  store i32 {idx0}, i32* %i0, align 4
  %i1 = getelementptr inbounds [2 x i32], [2 x i32]* %idx, i32 0, i32 1
  store i32 {idx1}, i32* %i1, align 4
  %base = bitcast i32 addrspace(1)* %in to i8 addrspace(1)*
  %d0p = bitcast [32 x i8]* %d0 to i8*
  %d1p = bitcast [32 x i8]* %d1 to i8*
  %ep = bitcast [2 x i32]* %ext to i8*
  %sp = bitcast [2 x i32]* %str to i8*
  %op = bitcast [2 x i32]* %off to i8*
  %sep = bitcast [2 x i32]* %sext to i8*
  %ip = bitcast [2 x i32]* %idx to i8*
  call void @air.init_strided_private_tensor.i32.global(i8* %d0p, i16 2, i8 addrspace(1)* %base, i8* %ep, i8* %sp, i8 0)
  call void @air.slice_private_tensor_private_tensor.u.i32(i8* %d1p, i8* %d0p, i16 2, i8* %op, i8* %sep)
  %dp = call i8 addrspace(1)* @air.get_data_pointer_private_tensor.u.i32.global(i8* %d1p, i16 2, i8* %ip, i8 0, i16 0)
  %fp = bitcast i8 addrspace(1)* %dp to float addrspace(1)*
  %v = load float, float addrspace(1)* %fp, align 4
  %vi = bitcast float %v to i32
  store i32 %vi, i32 addrspace(1)* %out, align 4
  ret void"""
    extra = """declare void @air.init_strided_private_tensor.i32.global(i8*, i16, i8 addrspace(1)*, i8*, i8*, i8)
declare void @air.slice_private_tensor_private_tensor.u.i32(i8*, i8*, i16, i8*, i8*)
declare i8 addrspace(1)* @air.get_data_pointer_private_tensor.u.i32.global(i8*, i16, i8*, i8, i16)
"""
    return str(air_file(mod(body, extra)))


def test_tensor_slice_u32_and_data_pointer_buggy_fixed(tmp_path):
    """Unsigned `u.i32` slice + element pointer: catches DEFINITE OOB read on truncated buffer,
    replayed by `airlean-check`, stays DEFINITE without `--preview`, clean on full buffer."""
    ll = _slice_u32_ir(off0=2, off1=2, ext0=2, ext1=2, idx0=1, idx1=1)  # element (3, 3) -> byte 60..64

    d_bug = _two_buf_dispatch(in_bytes=56)
    r_bug = leanstageb.run_dispatch(ll, d_bug)
    assert not r_bug.unsupported, r_bug.unsupported
    (f,) = [x for x in r_bug.findings if x.kind == "oob-read"]
    assert f.tier == DEFINITE and f.details["source"] == "tensor-op"
    assert f.details["offset"] == 60
    assert tier_violation(f) is None

    _, cp = _write_cert(tmp_path, "u32_slice_oob", d_bug, ll, f)
    verdict, why = verify.lean_check(cp)
    assert verdict == verify.VERIFIED, why

    f.details["lean"] = "verified"
    guarded = guard_tiers([f])
    gate_preview(guarded, preview=False)
    assert guarded[0].tier == DEFINITE and "preview" not in guarded[0].details
    assert "AIRLean.Sem.TensorProof.slice_elemPtrAddr_bounds" in guarded[0].details["trust"]["theorems"]

    d_fix = _two_buf_dispatch(in_bytes=64)
    r_fix = leanstageb.run_dispatch(ll, d_fix)
    assert not r_fix.unsupported and r_fix.findings == []


def test_tensor_slice_i64_load_store_buggy_fixed(tmp_path):
    """64-bit `i64` tensor descriptor, `slice.u.i64`, `get_extent.i64`, `get_stride.i64`,
    `load_private_tensor.u.i64.global.f32`, and `store_private_tensor.u.i64.global.f32`."""
    body = """  %d0 = alloca [64 x i8], align 8
  %d1 = alloca [64 x i8], align 8
  %ext = alloca [2 x i64], align 8
  %str = alloca [2 x i64], align 8
  %off = alloca [2 x i64], align 8
  %sext = alloca [2 x i64], align 8
  %idx = alloca [2 x i64], align 8
  %e0 = getelementptr inbounds [2 x i64], [2 x i64]* %ext, i64 0, i64 0
  store i64 4, i64* %e0, align 8
  %e1 = getelementptr inbounds [2 x i64], [2 x i64]* %ext, i64 0, i64 1
  store i64 4, i64* %e1, align 8
  %s0 = getelementptr inbounds [2 x i64], [2 x i64]* %str, i64 0, i64 0
  store i64 1, i64* %s0, align 8
  %s1 = getelementptr inbounds [2 x i64], [2 x i64]* %str, i64 0, i64 1
  store i64 4, i64* %s1, align 8
  %o0 = getelementptr inbounds [2 x i64], [2 x i64]* %off, i64 0, i64 0
  store i64 2, i64* %o0, align 8
  %o1 = getelementptr inbounds [2 x i64], [2 x i64]* %off, i64 0, i64 1
  store i64 2, i64* %o1, align 8
  %se0 = getelementptr inbounds [2 x i64], [2 x i64]* %sext, i64 0, i64 0
  store i64 2, i64* %se0, align 8
  %se1 = getelementptr inbounds [2 x i64], [2 x i64]* %sext, i64 0, i64 1
  store i64 2, i64* %se1, align 8
  %i0 = getelementptr inbounds [2 x i64], [2 x i64]* %idx, i64 0, i64 0
  store i64 1, i64* %i0, align 8
  %i1 = getelementptr inbounds [2 x i64], [2 x i64]* %idx, i64 0, i64 1
  store i64 1, i64* %i1, align 8
  %base = bitcast i32 addrspace(1)* %out to i8 addrspace(1)*
  %inb = bitcast i32 addrspace(1)* %in to i8 addrspace(1)*
  %d0p = bitcast [64 x i8]* %d0 to i8*
  %d1p = bitcast [64 x i8]* %d1 to i8*
  %ep = bitcast [2 x i64]* %ext to i8*
  %sp = bitcast [2 x i64]* %str to i8*
  %op = bitcast [2 x i64]* %off to i8*
  %sep = bitcast [2 x i64]* %sext to i8*
  %ip = bitcast [2 x i64]* %idx to i8*
  call void @air.init_strided_private_tensor.i64.global(i8* %d0p, i16 2, i8 addrspace(1)* %base, i8* %ep, i8* %sp, i8 0)
  call void @air.slice_private_tensor_private_tensor.u.i64(i8* %d1p, i8* %d0p, i16 2, i8* %op, i8* %sep)
  %ex0 = call i64 @air.get_extent_private_tensor.i64(i8* %d1p, i16 2, i16 0, i16 0)
  %st1 = call i64 @air.get_stride_private_tensor.i64(i8* %d1p, i16 2, i16 1, i16 0)
  %sum = add i64 %ex0, %st1
  %sumf = sitofp i64 %sum to float
  call void @air.store_private_tensor.u.i64.global.f32(i8* %d1p, i16 2, i8* %ip, i8* null, i8* null, float %sumf, i16 4, i16 0)
  %rd = call float @air.load_private_tensor.u.i64.global.f32(i8* %d1p, i16 2, i8* %ip, i8* null, i8* null, i16 4, i16 0)
  %ri = bitcast float %rd to i32
  store i32 %ri, i32 addrspace(1)* %in, align 4
  ret void"""
    extra = """declare void @air.init_strided_private_tensor.i64.global(i8*, i16, i8 addrspace(1)*, i8*, i8*, i8)
declare void @air.slice_private_tensor_private_tensor.u.i64(i8*, i8*, i16, i8*, i8*)
declare i64 @air.get_extent_private_tensor.i64(i8*, i16, i16, i16)
declare i64 @air.get_stride_private_tensor.i64(i8*, i16, i16, i16)
declare float @air.load_private_tensor.u.i64.global.f32(i8*, i16, i8*, i8*, i8*, i16, i16)
declare void @air.store_private_tensor.u.i64.global.f32(i8*, i16, i8*, i8*, i8*, float, i16, i16)
"""
    ll = str(air_file(mod(body, extra)))

    # Buggy: out buffer is 48 bytes, sliced store at (2+1, 2+1) writes offset 60 -> DEFINITE oob-write
    d_bug = _two_buf_dispatch(in_bytes=16, out_bytes=48)
    r_bug = leanstageb.run_dispatch(ll, d_bug)
    assert not r_bug.unsupported, r_bug.unsupported
    (f,) = [x for x in r_bug.findings if x.kind == "oob-write"]
    assert f.tier == DEFINITE and f.details["offset"] == 60
    _, cp = _write_cert(tmp_path, "i64_slice_oob", d_bug, ll, f)
    assert verify.lean_check(cp)[0] == verify.VERIFIED

    # Fixed: 64-byte out buffer -> clean
    d_fix = _two_buf_dispatch(in_bytes=16, out_bytes=64)
    r_fix = leanstageb.run_dispatch(ll, d_fix)
    assert not r_fix.unsupported and r_fix.findings == []


def test_tensor_slice_null_args_copy_and_dynamic_extents_buggy_fixed(tmp_path):
    """Metal 4 copy/conversion constructors pass `null` for `offsets` and/or `extents` in
    `air.slice_private_tensor_private_tensor`: must never emit false-positive `null-access`,
    and must compute `new_ext = old_ext - off` when `extents == null`."""
    body = """  %d0 = alloca [32 x i8], align 8
  %d1 = alloca [32 x i8], align 8
  %d2 = alloca [32 x i8], align 8
  %ext = alloca [2 x i32], align 4
  %str = alloca [2 x i32], align 4
  %off = alloca [2 x i32], align 4
  %idx = alloca [2 x i32], align 4
  %e0 = getelementptr inbounds [2 x i32], [2 x i32]* %ext, i32 0, i32 0
  store i32 4, i32* %e0, align 4
  %e1 = getelementptr inbounds [2 x i32], [2 x i32]* %ext, i32 0, i32 1
  store i32 4, i32* %e1, align 4
  %s0 = getelementptr inbounds [2 x i32], [2 x i32]* %str, i32 0, i32 0
  store i32 1, i32* %s0, align 4
  %s1 = getelementptr inbounds [2 x i32], [2 x i32]* %str, i32 0, i32 1
  store i32 4, i32* %s1, align 4
  %o0 = getelementptr inbounds [2 x i32], [2 x i32]* %off, i32 0, i32 0
  store i32 2, i32* %o0, align 4
  %o1 = getelementptr inbounds [2 x i32], [2 x i32]* %off, i32 0, i32 1
  store i32 2, i32* %o1, align 4
  %i0 = getelementptr inbounds [2 x i32], [2 x i32]* %idx, i32 0, i32 0
  store i32 1, i32* %i0, align 4
  %i1 = getelementptr inbounds [2 x i32], [2 x i32]* %idx, i32 0, i32 1
  store i32 1, i32* %i1, align 4
  %base = bitcast i32 addrspace(1)* %in to i8 addrspace(1)*
  %d0p = bitcast [32 x i8]* %d0 to i8*
  %d1p = bitcast [32 x i8]* %d1 to i8*
  %d2p = bitcast [32 x i8]* %d2 to i8*
  %ep = bitcast [2 x i32]* %ext to i8*
  %sp = bitcast [2 x i32]* %str to i8*
  %op = bitcast [2 x i32]* %off to i8*
  %ip = bitcast [2 x i32]* %idx to i8*
  call void @air.init_strided_private_tensor.i32.global(i8* %d0p, i16 2, i8 addrspace(1)* %base, i8* %ep, i8* %sp, i8 0)
  ; copy constructor: both offsets and extents are null
  call void @air.slice_private_tensor_private_tensor.s.i32(i8* %d1p, i8* %d0p, i16 2, i8* null, i8* null)
  ; dynamic-extent slice: offsets non-null, extents null -> ext = (4-2, 4-2) = (2, 2)
  call void @air.slice_private_tensor_private_tensor.s.i32(i8* %d2p, i8* %d1p, i16 2, i8* %op, i8* null)
  %dp = call i8 addrspace(1)* @air.get_data_pointer_private_tensor.s.i32.global(i8* %d2p, i16 2, i8* %ip, i8 0, i16 0)
  %fp = bitcast i8 addrspace(1)* %dp to float addrspace(1)*
  %v = load float, float addrspace(1)* %fp, align 4
  %vi = bitcast float %v to i32
  store i32 %vi, i32 addrspace(1)* %out, align 4
  ret void"""
    extra = """declare void @air.init_strided_private_tensor.i32.global(i8*, i16, i8 addrspace(1)*, i8*, i8*, i8)
declare void @air.slice_private_tensor_private_tensor.s.i32(i8*, i8*, i16, i8*, i8*)
declare i8 addrspace(1)* @air.get_data_pointer_private_tensor.s.i32.global(i8*, i16, i8*, i8, i16)
"""
    ll = str(air_file(mod(body, extra)))

    # Buggy: truncated input buffer -> DEFINITE oob-read at offset 60 (NOT null-access!)
    d_bug = _two_buf_dispatch(in_bytes=56)
    r_bug = leanstageb.run_dispatch(ll, d_bug)
    assert not r_bug.unsupported, r_bug.unsupported
    (f,) = [x for x in r_bug.findings if x.kind == "oob-read"]
    assert f.tier == DEFINITE and f.details["rule"] == "out-of-bounds" and f.details["offset"] == 60
    _, cp = _write_cert(tmp_path, "null_slice_oob", d_bug, ll, f)
    assert verify.lean_check(cp)[0] == verify.VERIFIED

    # Fixed: full 64-byte buffer -> clean (0 findings)
    d_fix = _two_buf_dispatch(in_bytes=64)
    r_fix = leanstageb.run_dispatch(ll, d_fix)
    assert not r_fix.unsupported and r_fix.findings == []


def test_tensor_negative_slice_offset_oob_and_empty_slice_zero_fp(tmp_path):
    """Negative slice offset (-1, 0) shifts backing address to offset -4 -> DEFINITE oob-read;
    empty slice (offset 6 on extent 4 -> ext -2) read via `load_private_tensor` returns 0 cleanly
    with zero false positives."""
    # 1. Negative slice offset: buggy (-1, 0) vs fixed (0, 0)
    ll_bug = _slice_u32_ir(off0=-1, off1=0, ext0=2, ext1=2, idx0=0, idx1=0)
    # Note: _slice_u32_ir uses `.u.i32`, so switch to `.s.i32` for signed negative offset -1
    ll_bug_s = str(air_file(mod(
        Path(ll_bug).read_text().split("define void @k")[1].split("{\n", 1)[1].rsplit("\n}", 1)[0]
        .replace(".u.i32", ".s.i32"),
        """declare void @air.init_strided_private_tensor.i32.global(i8*, i16, i8 addrspace(1)*, i8*, i8*, i8)
declare void @air.slice_private_tensor_private_tensor.s.i32(i8*, i8*, i16, i8*, i8*)
declare i8 addrspace(1)* @air.get_data_pointer_private_tensor.s.i32.global(i8*, i16, i8*, i8, i16)
""",
    )))
    d = _two_buf_dispatch(in_bytes=64)
    r_bug = leanstageb.run_dispatch(ll_bug_s, d)
    assert not r_bug.unsupported, r_bug.unsupported
    (f,) = [x for x in r_bug.findings if x.kind == "oob-read"]
    assert f.tier == DEFINITE and f.details["offset"] == -4
    _, cp = _write_cert(tmp_path, "neg_slice_oob", d, ll_bug_s, f)
    assert verify.lean_check(cp)[0] == verify.VERIFIED

    ll_fix = _slice_u32_ir(off0=0, off1=0, ext0=2, ext1=2, idx0=0, idx1=0)
    r_fix = leanstageb.run_dispatch(ll_fix, d)
    assert not r_fix.unsupported and r_fix.findings == []

    # 2. Empty boundary-tile slice (offset 6 on extent 4 -> ext -2): load_private_tensor gives 0, 0 FP
    body_empty = """  %d0 = alloca [32 x i8], align 8
  %d1 = alloca [32 x i8], align 8
  %ext = alloca [2 x i32], align 4
  %str = alloca [2 x i32], align 4
  %off = alloca [2 x i32], align 4
  %idx = alloca [2 x i32], align 4
  %e0 = getelementptr inbounds [2 x i32], [2 x i32]* %ext, i32 0, i32 0
  store i32 4, i32* %e0, align 4
  %e1 = getelementptr inbounds [2 x i32], [2 x i32]* %ext, i32 0, i32 1
  store i32 4, i32* %e1, align 4
  %s0 = getelementptr inbounds [2 x i32], [2 x i32]* %str, i32 0, i32 0
  store i32 1, i32* %s0, align 4
  %s1 = getelementptr inbounds [2 x i32], [2 x i32]* %str, i32 0, i32 1
  store i32 4, i32* %s1, align 4
  %o0 = getelementptr inbounds [2 x i32], [2 x i32]* %off, i32 0, i32 0
  store i32 6, i32* %o0, align 4
  %o1 = getelementptr inbounds [2 x i32], [2 x i32]* %off, i32 0, i32 1
  store i32 0, i32* %o1, align 4
  %i0 = getelementptr inbounds [2 x i32], [2 x i32]* %idx, i32 0, i32 0
  store i32 0, i32* %i0, align 4
  %i1 = getelementptr inbounds [2 x i32], [2 x i32]* %idx, i32 0, i32 1
  store i32 0, i32* %i1, align 4
  %base = bitcast i32 addrspace(1)* %in to i8 addrspace(1)*
  %d0p = bitcast [32 x i8]* %d0 to i8*
  %d1p = bitcast [32 x i8]* %d1 to i8*
  %ep = bitcast [2 x i32]* %ext to i8*
  %sp = bitcast [2 x i32]* %str to i8*
  %op = bitcast [2 x i32]* %off to i8*
  %ip = bitcast [2 x i32]* %idx to i8*
  call void @air.init_strided_private_tensor.i32.global(i8* %d0p, i16 2, i8 addrspace(1)* %base, i8* %ep, i8* %sp, i8 0)
  call void @air.slice_private_tensor_private_tensor.s.i32(i8* %d1p, i8* %d0p, i16 2, i8* %op, i8* null)
  %v = call float @air.load_private_tensor.s.i32.global.f32(i8* %d1p, i16 2, i8* %ip, i8* null, i8* null, i16 4, i16 0)
  %vi = bitcast float %v to i32
  store i32 %vi, i32 addrspace(1)* %out, align 4
  ret void"""
    extra_empty = """declare void @air.init_strided_private_tensor.i32.global(i8*, i16, i8 addrspace(1)*, i8*, i8*, i8)
declare void @air.slice_private_tensor_private_tensor.s.i32(i8*, i8*, i16, i8*, i8*)
declare float @air.load_private_tensor.s.i32.global.f32(i8*, i16, i8*, i8*, i8*, i16, i16)
"""
    ll_empty = str(air_file(mod(body_empty, extra_empty)))
    r_empty = leanstageb.run_dispatch(ll_empty, d)
    assert not r_empty.unsupported and r_empty.findings == []


def test_tensor_element_pointer_race_buggy_and_barrier_fixed(tmp_path):
    """Data race through `air.get_data_pointer_private_tensor.s.i32.local` across two SIMD groups:
    missing `threadgroup_barrier` -> DEFINITE `race` (verified by `airlean-check`, graduated out
    of `--preview`); with barrier -> clean."""
    def make_race_ll(with_barrier: bool) -> str:
        bar = "  call void @air.wg.barrier(i32 2, i32 1)\n" if with_barrier else ""
        body = f"""  %d0 = alloca [32 x i8], align 8
  %d1 = alloca [32 x i8], align 8
  %ext = alloca [2 x i32], align 4
  %str = alloca [2 x i32], align 4
  %off = alloca [2 x i32], align 4
  %sext = alloca [2 x i32], align 4
  %idx = alloca [2 x i32], align 4
  %e0 = getelementptr inbounds [2 x i32], [2 x i32]* %ext, i32 0, i32 0
  store i32 4, i32* %e0, align 4
  %e1 = getelementptr inbounds [2 x i32], [2 x i32]* %ext, i32 0, i32 1
  store i32 4, i32* %e1, align 4
  %s0 = getelementptr inbounds [2 x i32], [2 x i32]* %str, i32 0, i32 0
  store i32 1, i32* %s0, align 4
  %s1 = getelementptr inbounds [2 x i32], [2 x i32]* %str, i32 0, i32 1
  store i32 4, i32* %s1, align 4
  %o0 = getelementptr inbounds [2 x i32], [2 x i32]* %off, i32 0, i32 0
  store i32 1, i32* %o0, align 4
  %o1 = getelementptr inbounds [2 x i32], [2 x i32]* %off, i32 0, i32 1
  store i32 1, i32* %o1, align 4
  %se0 = getelementptr inbounds [2 x i32], [2 x i32]* %sext, i32 0, i32 0
  store i32 2, i32* %se0, align 4
  %se1 = getelementptr inbounds [2 x i32], [2 x i32]* %sext, i32 0, i32 1
  store i32 2, i32* %se1, align 4
  %i0 = getelementptr inbounds [2 x i32], [2 x i32]* %idx, i32 0, i32 0
  store i32 1, i32* %i0, align 4
  %i1 = getelementptr inbounds [2 x i32], [2 x i32]* %idx, i32 0, i32 1
  store i32 1, i32* %i1, align 4
  %base = bitcast [16 x float] addrspace(3)* @tg_arr to i8 addrspace(3)*
  %d0p = bitcast [32 x i8]* %d0 to i8*
  %d1p = bitcast [32 x i8]* %d1 to i8*
  %ep = bitcast [2 x i32]* %ext to i8*
  %sp = bitcast [2 x i32]* %str to i8*
  %op = bitcast [2 x i32]* %off to i8*
  %sep = bitcast [2 x i32]* %sext to i8*
  %ip = bitcast [2 x i32]* %idx to i8*
  call void @air.init_strided_private_tensor.i32.local(i8* %d0p, i16 2, i8 addrspace(3)* %base, i8* %ep, i8* %sp, i8 0)
  call void @air.slice_private_tensor_private_tensor.s.i32(i8* %d1p, i8* %d0p, i16 2, i8* %op, i8* %sep)
  %dp = call i8 addrspace(3)* @air.get_data_pointer_private_tensor.s.i32.local(i8* %d1p, i16 2, i8* %ip, i8 0, i16 0)
  %fp = bitcast i8 addrspace(3)* %dp to float addrspace(3)*
  %is0 = icmp eq i32 %gid, 0
  br i1 %is0, label %wr, label %after_wr
wr:
  store float 7.5, float addrspace(3)* %fp, align 4
  br label %after_wr
after_wr:
{bar}  %is32 = icmp eq i32 %gid, 32
  br i1 %is32, label %rd, label %done
rd:
  %v = load float, float addrspace(3)* %fp, align 4
  %vi = bitcast float %v to i32
  store i32 %vi, i32 addrspace(1)* %out, align 4
  br label %done
done:
  ret void"""
        extra = """@tg_arr = internal addrspace(3) global [16 x float] undef, align 4
declare void @air.init_strided_private_tensor.i32.local(i8*, i16, i8 addrspace(3)*, i8*, i8*, i8)
declare void @air.slice_private_tensor_private_tensor.s.i32(i8*, i8*, i16, i8*, i8*)
declare i8 addrspace(3)* @air.get_data_pointer_private_tensor.s.i32.local(i8*, i16, i8*, i8, i16)
declare void @air.wg.barrier(i32, i32)
"""
        return str(air_file(mod(body, extra)))

    d = _two_buf_dispatch(in_bytes=16, out_bytes=16, tpt=64, grid=64)

    ll_bug = make_race_ll(with_barrier=False)
    r_bug = leanstageb.run_dispatch(ll_bug, d)
    assert not r_bug.unsupported, r_bug.unsupported
    races = [x for x in r_bug.findings if x.kind == "race"]
    assert races and races[0].tier == DEFINITE and races[0].details["source"] == "tensor-op"
    _, cp = _write_cert(tmp_path, "tensor_ptr_race", d, ll_bug, races[0])
    assert verify.lean_check(cp)[0] == verify.VERIFIED

    f_copy = copy.deepcopy(races[0])
    f_copy.details["lean"] = "verified"
    gate_preview([f_copy], preview=False)
    assert f_copy.tier == DEFINITE and "preview" not in f_copy.details

    ll_fix = make_race_ll(with_barrier=True)
    r_fix = leanstageb.run_dispatch(ll_fix, d)
    assert not r_fix.unsupported and r_fix.findings == []


@pytest.mark.toolchain
def test_metal41_compiled_slice_copy_u64_constant_private_null_buggy_fixed(tmp_path):
    """End-to-end Metal 4.1 compiled kernel exercising:
    - `tensor_inline` copy constructor (`slice` with `null, null`)
    - `uint64_t` `dextents<uint64_t, 2>` slice + `get`/`set`
    - `constant float` tensor slice + element pointer `t[x, y]`
    - `thread float` (private address space 0) tensor slice + element pointer
    - null tensor `is_null_tensor`
    Buggy (short constant buffer) catches DEFINITE `oob-read` verified by `airlean-check` and
    graduated out of `--preview`; fixed (full buffers) is clean."""
    if not std_supported("metal4.1"):
        pytest.skip("Metal 4.1 toolchain required")

    src = """
#include <metal_stdlib>
#include <metal_tensor>
using namespace metal;

kernel void tensor_slice_suite(
    device float *buf [[buffer(0)]],
    constant float *cbuf [[buffer(1)]],
    device float *out [[buffer(2)]],
    uint tid [[thread_position_in_grid]])
{
    // 1. null tensor check
    tensor<device float, dextents<int32_t, 2>, tensor_inline> t_null;
    float null_bonus = is_null_tensor(t_null) ? 1.0f : 0.0f;

    // 2. copy constructor (null, null slice) + u64 slice + get/set
    auto t_u64 = tensor<device float, dextents<uint64_t, 2>, tensor_inline>(buf, dextents<uint64_t, 2>(4, 4));
    auto t_copy = t_u64;
    auto sl_u64 = t_copy.slice<2, 2>(uint64_t(1), uint64_t(1));
    float v_u64 = sl_u64.get(uint64_t(tid % 2), uint64_t(tid / 2));

    // 3. constant-space tensor slice + element pointer operator[]
    auto t_c = tensor<constant float, dextents<int32_t, 2>, tensor_inline>(cbuf, dextents<int32_t, 2>(4, 4));
    auto sl_c = t_c.slice<2, 2>(2, 2);
    float v_c = sl_c[int32_t(tid % 2), int32_t(tid / 2)];

    // 4. thread-private tensor slice + element pointer
    float priv[4] = {10.0f, 20.0f, 30.0f, 40.0f};
    auto t_p = tensor<thread float, dextents<int32_t, 2>, tensor_inline>(priv, dextents<int32_t, 2>(2, 2));
    auto sl_p = t_p.slice<1, 2>(1, 0);
    float v_p = sl_p[0, int32_t(tid % 2)];

    out[tid] = null_bonus + v_u64 + v_c + v_p;
}
"""
    ll = str(compile_metal(text=src, std="metal4.1"))
    a = np.arange(16, dtype=np.float32) + 1.0

    def mk_disp(c_bytes: int) -> Dispatch:
        return Dispatch(
            kernel="tensor_slice_suite",
            dispatch_kind="threads",
            grid=(4, 1, 1),
            threads_per_threadgroup=(4, 1, 1),
            pid=1,
            seq=0,
            buffers=[
                BufferBinding(0, 64, buffer_id="0x1", alloc_length=64, data=a.tobytes(), data_valid=True),
                BufferBinding(1, c_bytes, buffer_id="0x2", alloc_length=c_bytes,
                              data=a.tobytes()[:c_bytes], data_valid=True),
                BufferBinding(2, 16, buffer_id="0x3", alloc_length=16, data=bytes(16), data_valid=True),
            ],
        )

    # Buggy: constant buffer truncated to 48 bytes -> sl_c[1, 1] reads element (3, 3) at offset 60
    d_bug = mk_disp(48)
    r_bug = leanstageb.run_dispatch(ll, d_bug)
    assert not r_bug.unsupported, r_bug.unsupported
    (f,) = [x for x in r_bug.findings if x.kind == "oob-read"]
    assert f.tier == DEFINITE and f.details["source"] == "tensor-op"
    _, cp = _write_cert(tmp_path, "m41_const_slice_oob", d_bug, ll, f)
    assert verify.lean_check(cp)[0] == verify.VERIFIED
    f.details["lean"] = "verified"
    gate_preview([f], preview=False)
    assert f.tier == DEFINITE and "preview" not in f.details

    # Fixed: full 64-byte constant buffer -> clean
    d_fix = mk_disp(64)
    r_fix = leanstageb.run_dispatch(ll, d_fix)
    assert not r_fix.unsupported and r_fix.findings == []


def test_graduated_tensor_checks_out_of_preview_and_unmeasured_layout_stays_conservative():
    """Verify graduation matrix:
    - `tensor-op` (`oob-read`, `launch-limit`/`tensor-op-scope`, `barrier-divergence`/`tensor-op-uniform`)
      and `oob-tensor` stay DEFINITE without `--preview`.
    - Unmeasured cooperative layout (e.g. 16x16 over 2 SIMD-groups) keeps downstream value-dependent
      faults conservatively SUSPECT / unverified (0% FP)."""
    from airlean.dispatch import Finding

    graduated = [
        Finding("oob-read", DEFINITE, "k", "m", line=10,
                details={"source": "tensor-op", "rule": "out-of-bounds", "offset": 64, "size": 64, "bytes": 4}),
        Finding("launch-limit", DEFINITE, "k", "m", line=10,
                details={"source": "tensor-op", "rule": "tensor-op-scope",
                         "scope_simdgroups": 4, "launch_simdgroups": 2}),
        Finding("barrier-divergence", DEFINITE, "k", "m", line=10,
                details={"source": "tensor-op", "rule": "tensor-op-uniform"}),
        Finding("oob-tensor", DEFINITE, "k", "m", line=10,
                details={"source": "sem", "rule": "stale-tensor-use"}),
    ]
    gate_preview(graduated, preview=False)
    for f in graduated:
        assert f.tier == DEFINITE and "preview" not in f.details, f

    # Unmeasured cooperative layout (16x16 over 2 SIMD-groups -> exact=False) keeps downstream OOB SUSPECT
    from test_sem_tensor import EXTRA, _body
    ll_unmeas = str(air_file(mod(_body().replace("i32 32)", "i32 64)"), EXTRA)))
    a = np.ones(512, dtype=np.float32)
    d = Dispatch(
        kernel="k",
        dispatch_kind="threads",
        grid=(64, 1, 1),
        threads_per_threadgroup=(64, 1, 1),
        pid=1,
        seq=0,
        buffers=[
            BufferBinding(0, 1024, buffer_id="0xa", alloc_length=1024, data=bytes(1024), data_valid=True),
            BufferBinding(1, 2048, buffer_id="0xb", alloc_length=2048, data=a.tobytes(), data_valid=True),
        ],
    )
    r = leanstageb.run_dispatch(ll_unmeas, d, options=SemOptions(ftz=True, nax=False))
    # Unmeasured 16x16/2-SG layout produces approx address shadow on store -> conservative stop, 0 FP
    assert r.unsupported is not None and r.findings == []
