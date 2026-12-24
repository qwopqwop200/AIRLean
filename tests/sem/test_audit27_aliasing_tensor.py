"""Regression tests for Audit 27 Wave 2A:
- P0-8a: `aliasLoc` / `aliasPtr` lower bound (`0 <= off`), negative-offset view OOB, and
  multi-view `logical_length` address-space preservation (`(bufferId, as)` keying).
- P0-8b: `MTLHeap` cross-buffer physical aliasing in `Check/Replay` (`HeapAlias.aliasOverlap`:
  exact overlap linked into `la.alias`, inexact `makeAliasable` automatic heap failing closed,
  disjoint placement zero FP) and `llvm.memcpy` overlap UB vs `llvm.memmove` (shared + private).
- P0-11a: `Sem/Tensor.lean` 64-bit pointer-window & `Ptr.ofAddr` `2^40` slot preservation guard
  (rejects wraparound and slot escape fail-closed while allowing valid empty boundary slices).
"""
from __future__ import annotations

import json
from pathlib import Path

import numpy as np
import pytest
from air_ref import air_file
from test_sem_ir import mod

from airlean.dispatch import DEFINITE, BufferBinding, Dispatch, Finding
from airlean.engine import verify
from airlean.engine.findings import tier_violation
from airlean.lean import stageb as leanstageb

pytestmark = pytest.mark.lean


def _write_cert(
    tmp_path: Path,
    name: str,
    d: Dispatch,
    ll: str,
    f: Finding,
    *,
    patch_line=None,
) -> tuple[dict, Path]:
    raw_obj = json.loads(d.to_json())
    if patch_line is not None:
        patch_line(raw_obj)
    raw_text = json.dumps(raw_obj, separators=(",", ":"))
    rec = tmp_path / f"{name}.jsonl"
    rec.write_text(raw_text + "\n")
    lines = verify.dispatch_lines(rec, {d.key()})
    cert = verify.certificate(f, d, d, ll, rec, lines[d.key()])
    cp = tmp_path / f"{name}.cert.json"
    cp.write_text(json.dumps(cert))
    return cert, cp


def _two_buf_dispatch(
    in_bytes: int = 32,
    out_bytes: int = 32,
    *,
    in_data: bytes | None = None,
    out_data: bytes | None = None,
    tpt: int = 1,
    grid: int = 1,
) -> Dispatch:
    if in_data is None:
        in_data = (np.arange(max(1, in_bytes // 4), dtype=np.int32) + 1).tobytes()[:in_bytes]
    if out_data is None:
        out_data = bytes(out_bytes)
    return Dispatch(
        kernel="k",
        dispatch_kind="threads",
        grid=(grid, 1, 1),
        threads_per_threadgroup=(tpt, 1, 1),
        pid=1,
        seq=0,
        buffers=[
            BufferBinding(0, out_bytes, buffer_id="0xa", alloc_length=out_bytes, data=out_data, data_valid=True),
            BufferBinding(1, in_bytes, buffer_id="0xb", alloc_length=in_bytes, data=in_data, data_valid=True),
        ],
    )


# ---------------------------------------------------------------------------
# P0-8a: aliasLoc negative offset & multi-view address-space preservation
# ---------------------------------------------------------------------------


def test_multiview_negative_offset_faults_on_view_not_backing(tmp_path):
    """P0-8a: Two `logical_length` views of one `MTLBuffer`: accessing offset -4 of the second
    view (bound at buffer offset +16) must fault as DEFINITE `oob-read` on the view instead of
    silently aliasing into byte +12 of the backing buffer, and `airlean-check` must verify it."""
    body = """  %p = getelementptr i32, i32 addrspace(1)* %in, i32 -1
  %v = load i32, i32 addrspace(1)* %p, align 4
  store i32 %v, i32 addrspace(1)* %out, align 4
  ret void"""
    ll = str(air_file(mod(body)))
    full = (np.arange(16, dtype=np.int32) + 10).tobytes()  # 64 bytes
    d = Dispatch(
        kernel="k",
        dispatch_kind="threads",
        grid=(1, 1, 1),
        threads_per_threadgroup=(1, 1, 1),
        pid=1,
        seq=0,
        buffers=[
            BufferBinding(
                0, 16, offset=0, buffer_id="0xshared", alloc_length=64,
                logical_length=16, data=full[:16], data_valid=True,
            ),
            BufferBinding(
                1, 16, offset=16, buffer_id="0xshared", alloc_length=64,
                logical_length=16, data=full[16:32], data_valid=True,
            ),
        ],
    )
    r = leanstageb.run_dispatch(ll, d)
    assert not r.unsupported, r.unsupported
    (f,) = [x for x in r.findings if x.kind == "oob-read"]
    assert f.tier == DEFINITE and f.details["offset"] == -4 and f.details["size"] == 16
    assert tier_violation(f) is None

    _, cp = _write_cert(tmp_path, "multiview_neg_off", d, ll, f)
    verdict, why = verify.lean_check(cp)
    assert verdict == verify.VERIFIED, why


def test_multiview_constant_space_preserved_buggy_fixed(tmp_path):
    """P0-8a: Multi-view `logical_length` buffers bound in `constant` (`addrspace(2)`) preserve
    address space `2` on their backing allocation: in-bounds constant reads are clean, while
    writing through a constant view produces DEFINITE `constant-write` verified by `airlean-check`."""
    def make_const_mod(write_const: bool) -> str:
        store_ins = (
            "  store i32 %v, i32 addrspace(2)* %b0, align 4\n"
            if write_const
            else "  store i32 %v, i32 addrspace(1)* %out, align 4\n"
        )
        p = tmp_path / f"const_{'bug' if write_const else 'fix'}.ll"
        p.write_text(f"""target datalayout = "e-p:64:64:64-i1:8:8-i8:8:8-i16:16:16-i32:32:32-i64:64:64-f32:32:32"
target triple = "air64-apple-macosx15.0.0"

define void @k(i32 addrspace(2)* %b0, i32 addrspace(2)* %b1, i32 addrspace(1)* %out, i32 %gid) {{
entry:
  %v = load i32, i32 addrspace(2)* %b1, align 4
{store_ins}  ret void
}}

!air.kernel = !{{!0}}
!0 = !{{void (i32 addrspace(2)*, i32 addrspace(2)*, i32 addrspace(1)*, i32)* @k, !1, !2}}
!1 = !{{}}
!2 = !{{!3, !4, !5, !6}}
!3 = !{{i32 0, !"air.buffer", !"air.location_index", i32 0, i32 1, !"air.read", !"air.address_space", i32 2, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4, !"air.arg_type_name", !"int", !"air.arg_name", !"b0"}}
!4 = !{{i32 1, !"air.buffer", !"air.location_index", i32 1, i32 1, !"air.read", !"air.address_space", i32 2, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4, !"air.arg_type_name", !"int", !"air.arg_name", !"b1"}}
!5 = !{{i32 2, !"air.buffer", !"air.location_index", i32 2, i32 1, !"air.read_write", !"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4, !"air.arg_type_name", !"int", !"air.arg_name", !"out"}}
!6 = !{{i32 3, !"air.thread_position_in_grid", !"air.arg_type_name", !"uint"}}
""")
        return str(p)

    full = (np.arange(16, dtype=np.int32) + 1).tobytes()
    d = Dispatch(
        kernel="k",
        dispatch_kind="threads",
        grid=(1, 1, 1),
        threads_per_threadgroup=(1, 1, 1),
        pid=1,
        seq=0,
        buffers=[
            BufferBinding(
                0, 16, offset=0, buffer_id="0xconst_shared", alloc_length=64,
                logical_length=16, data=full[:16], data_valid=True,
            ),
            BufferBinding(
                1, 16, offset=16, buffer_id="0xconst_shared", alloc_length=64,
                logical_length=16, data=full[16:32], data_valid=True,
            ),
            BufferBinding(2, 16, offset=0, buffer_id="0xout", alloc_length=16, data=bytes(16), data_valid=True),
        ],
    )

    ll_bug = make_const_mod(write_const=True)
    r_bug = leanstageb.run_dispatch(ll_bug, d)
    assert not r_bug.unsupported, r_bug.unsupported
    (f,) = [x for x in r_bug.findings if x.kind == "oob-write"]
    assert f.tier == DEFINITE and f.details["rule"] == "constant-write"
    assert tier_violation(f) is None
    _, cp = _write_cert(tmp_path, "multiview_const_write", d, ll_bug, f)
    verdict, why = verify.lean_check(cp)
    assert verdict == verify.VERIFIED, why

    ll_fix = make_const_mod(write_const=False)
    r_fix = leanstageb.run_dispatch(ll_fix, d)
    assert not r_fix.unsupported and r_fix.findings == []


# ---------------------------------------------------------------------------
# P0-8b: llvm.memcpy overlap UB vs llvm.memmove (shared & private)
# ---------------------------------------------------------------------------


def _memcpy_shared_ll(intrinsic: str, dst_off: int, src_off: int, nbytes: int) -> str:
    body = f"""  %base = bitcast i32 addrspace(1)* %out to i8 addrspace(1)*
  %dst = getelementptr inbounds i8, i8 addrspace(1)* %base, i64 {dst_off}
  %src = getelementptr inbounds i8, i8 addrspace(1)* %base, i64 {src_off}
  call void @{intrinsic}(i8 addrspace(1)* %dst, i8 addrspace(1)* %src, i64 {nbytes}, i1 false)
  ret void"""
    extra = f"declare void @{intrinsic}(i8 addrspace(1)*, i8 addrspace(1)*, i64, i1)\n"
    return str(air_file(mod(body, extra)))


def test_llvm_memcpy_shared_overlap_vs_memmove_and_disjoint(tmp_path):
    """P0-8b: Overlapping `llvm.memcpy` on shared/device memory is caught as DEFINITE
    `memcpy-overlap` and verified by `airlean-check`, while overlapping `llvm.memmove`,
    disjoint `llvm.memcpy`, and zero-length `llvm.memcpy` produce zero findings."""
    d = _two_buf_dispatch(in_bytes=32, out_bytes=32)

    # Buggy: overlapping device memcpy [4, 12) <- [0, 8)
    ll_bug = _memcpy_shared_ll("llvm.memcpy.p1i8.p1i8.i64", dst_off=4, src_off=0, nbytes=8)
    r_bug = leanstageb.run_dispatch(ll_bug, d)
    assert not r_bug.unsupported, r_bug.unsupported
    (f,) = [x for x in r_bug.findings if x.kind == "memcpy-overlap"]
    assert f.tier == DEFINITE and f.details["rule"] == "poison-use"
    assert tier_violation(f) is None
    _, cp = _write_cert(tmp_path, "shared_memcpy_overlap", d, ll_bug, f)
    verdict, why = verify.lean_check(cp)
    assert verdict == verify.VERIFIED, why

    # Clean 1: overlapping llvm.memmove [4, 12) <- [0, 8)
    ll_move = _memcpy_shared_ll("llvm.memmove.p1i8.p1i8.i64", dst_off=4, src_off=0, nbytes=8)
    r_move = leanstageb.run_dispatch(ll_move, d)
    assert not r_move.unsupported and r_move.findings == []

    # Clean 2: disjoint llvm.memcpy [8, 16) <- [0, 8)
    ll_disj = _memcpy_shared_ll("llvm.memcpy.p1i8.p1i8.i64", dst_off=8, src_off=0, nbytes=8)
    r_disj = leanstageb.run_dispatch(ll_disj, d)
    assert not r_disj.unsupported and r_disj.findings == []

    # Clean 3: zero-length llvm.memcpy [0, 0) <- [0, 0)
    ll_zero = _memcpy_shared_ll("llvm.memcpy.p1i8.p1i8.i64", dst_off=0, src_off=0, nbytes=0)
    r_zero = leanstageb.run_dispatch(ll_zero, d)
    assert not r_zero.unsupported and r_zero.findings == []


def _memcpy_private_ll(intrinsic: str, dst_off: int, src_off: int, nbytes: int) -> str:
    body = f"""  %buf = alloca [16 x i8], align 4
  %base = bitcast [16 x i8]* %buf to i8*
  call void @llvm.memset.p0i8.i64(i8* %base, i8 7, i64 16, i1 false)
  %dst = getelementptr inbounds i8, i8* %base, i64 {dst_off}
  %src = getelementptr inbounds i8, i8* %base, i64 {src_off}
  call void @{intrinsic}(i8* %dst, i8* %src, i64 {nbytes}, i1 false)
  ret void"""
    extra = (
        "declare void @llvm.memset.p0i8.i64(i8*, i8, i64, i1)\n"
        f"declare void @{intrinsic}(i8*, i8*, i64, i1)\n"
    )
    return str(air_file(mod(body, extra)))


def test_llvm_memcpy_private_overlap_vs_memmove_and_disjoint(tmp_path):
    """P0-8b: Overlapping `llvm.memcpy` on thread-private `alloca` memory is caught as DEFINITE
    `memcpy-overlap` and verified by `airlean-check`, while overlapping `llvm.memmove` and
    disjoint `llvm.memcpy` are clean."""
    d = _two_buf_dispatch(in_bytes=16, out_bytes=16)

    ll_bug = _memcpy_private_ll("llvm.memcpy.p0i8.p0i8.i64", dst_off=2, src_off=0, nbytes=8)
    r_bug = leanstageb.run_dispatch(ll_bug, d)
    assert not r_bug.unsupported, r_bug.unsupported
    (f,) = [x for x in r_bug.findings if x.kind == "memcpy-overlap"]
    assert f.tier == DEFINITE and f.details["rule"] == "poison-use"
    assert tier_violation(f) is None
    _, cp = _write_cert(tmp_path, "priv_memcpy_overlap", d, ll_bug, f)
    verdict, why = verify.lean_check(cp)
    assert verdict == verify.VERIFIED, why

    ll_move = _memcpy_private_ll("llvm.memmove.p0i8.p0i8.i64", dst_off=2, src_off=0, nbytes=8)
    r_move = leanstageb.run_dispatch(ll_move, d)
    assert not r_move.unsupported and r_move.findings == []

    ll_disj = _memcpy_private_ll("llvm.memcpy.p0i8.p0i8.i64", dst_off=8, src_off=0, nbytes=8)
    r_disj = leanstageb.run_dispatch(ll_disj, d)
    assert not r_disj.unsupported and r_disj.findings == []


# ---------------------------------------------------------------------------
# P0-8b: Stage B Replay MTLHeap cross-buffer physical aliasing
# ---------------------------------------------------------------------------


def test_replay_mtlheap_exact_inexact_and_disjoint_aliasing(tmp_path):
    """P0-8b: `Check/Replay` wires `Hazard.HeapAlias.aliasOverlap`:
    1. Exact placement overlap (`heap_type = 1`, `buf0` at `+0`, `buf1` at `+4`): a store of `10`
       to `buf0[1]` is physically visible through `buf1[0]`, so `airlean-check` confirms the
       resulting OOB load at `buf1[10]` (offset 40).
    2. Disjoint placement (`heap_type = 1`, `buf0` at `+0`, `buf1` at `+16`): `buf0[1] = 10` does
       NOT leak into `buf1[0]` (which stays `0`), so the OOB claim at offset 40 is REFUTED.
    3. Inexact `makeAliasable` automatic heap (`heap_type = 0`, `aliasable = True`, no GPU addr):
       `airlean-check` fails closed (`CANNOT_CHECK`) instead of falsely refuting or confirming."""
    # Kernel writes 10 to out[1] (offset 4), loads idx = in[0] (offset 0), then reads in[idx].
    body = """  %p1 = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 1
  store i32 10, i32 addrspace(1)* %p1, align 4
  %idx = load i32, i32 addrspace(1)* %in, align 4
  %q = getelementptr i32, i32 addrspace(1)* %in, i32 %idx
  %v = load i32, i32 addrspace(1)* %q, align 4
  store i32 %v, i32 addrspace(1)* %out, align 4
  ret void"""
    ll = str(air_file(mod(body)))
    lines = Path(ll).read_text().splitlines()
    load_line = next(i + 1 for i, ln in enumerate(lines) if "%v = load i32" in ln)

    d = _two_buf_dispatch(in_bytes=16, out_bytes=16, in_data=bytes(16), out_data=bytes(16))
    claim = Finding(
        kind="oob-read",
        tier=DEFINITE,
        kernel="k",
        message="read of 4 bytes at offset 40 of buffer(1) 'in', size 16",
        line=load_line,
        thread=((0, 0, 0), (0, 0, 0)),
        details={"rule": "out-of-bounds", "alloc": "buffer(1) 'in'", "size": 16, "offset": 40, "bytes": 4},
    )

    # 1. Exact MTLHeap placement overlap: out at heap_offset=0, in at heap_offset=4 -> VERIFIED!
    def patch_exact(obj: dict) -> None:
        obj["buffers"][0].update({"heap_uid": 77, "heap_type": 1, "heap_offset": 0})
        obj["buffers"][1].update({"heap_uid": 77, "heap_type": 1, "heap_offset": 4})

    _, cp_exact = _write_cert(tmp_path, "heap_exact", d, ll, claim, patch_line=patch_exact)
    verdict, why = verify.lean_check(cp_exact)
    assert verdict == verify.VERIFIED, why

    # 2. Disjoint MTLHeap placement: out at heap_offset=0, in at heap_offset=16 -> REFUTED!
    def patch_disjoint(obj: dict) -> None:
        obj["buffers"][0].update({"heap_uid": 77, "heap_type": 1, "heap_offset": 0})
        obj["buffers"][1].update({"heap_uid": 77, "heap_type": 1, "heap_offset": 16})

    _, cp_disj = _write_cert(tmp_path, "heap_disjoint", d, ll, claim, patch_line=patch_disjoint)
    verdict_disj, why_disj = verify.lean_check(cp_disj)
    assert verdict_disj == verify.REFUTED, why_disj

    # 3. Inexact aliasable automatic heap (no GPU address) -> UNCHECKED (fail closed)!
    def patch_inexact(obj: dict) -> None:
        obj["buffers"][0].update({"heap_uid": 77, "heap_type": 0, "aliasable": True})
        obj["buffers"][1].update({"heap_uid": 77, "heap_type": 0, "aliasable": True})

    _, cp_inexact = _write_cert(tmp_path, "heap_inexact", d, ll, claim, patch_line=patch_inexact)
    verdict_inex, why_inex = verify.lean_check(cp_inexact)
    assert verdict_inex == verify.UNCHECKED, why_inex
    assert "MTLHeap" in why_inex


# ---------------------------------------------------------------------------
# P0-11a: Sem/Tensor.lean 64-bit pointer-window & 2^40 slot preservation guard
# ---------------------------------------------------------------------------


def _slice_i64_ll(off0: int, ext0: int | None, *, signed: bool = True) -> str:
    sgn = "s" if signed else "u"
    ext_ptr = "i8* null" if ext0 is None else "i8* %sep"
    ext_init = (
        ""
        if ext0 is None
        else f"  store i64 {ext0}, i64* %se0, align 8\n"
    )
    body = f"""  %d0 = alloca [64 x i8], align 8
  %d1 = alloca [64 x i8], align 8
  %ext = alloca [1 x i64], align 8
  %str = alloca [1 x i64], align 8
  %off = alloca [1 x i64], align 8
  %sext = alloca [1 x i64], align 8
  %idx = alloca [1 x i64], align 8
  %e0 = getelementptr inbounds [1 x i64], [1 x i64]* %ext, i64 0, i64 0
  store i64 4, i64* %e0, align 8
  %s0 = getelementptr inbounds [1 x i64], [1 x i64]* %str, i64 0, i64 0
  store i64 1, i64* %s0, align 8
  %o0 = getelementptr inbounds [1 x i64], [1 x i64]* %off, i64 0, i64 0
  store i64 {off0}, i64* %o0, align 8
  %se0 = getelementptr inbounds [1 x i64], [1 x i64]* %sext, i64 0, i64 0
{ext_init}  %i0 = getelementptr inbounds [1 x i64], [1 x i64]* %idx, i64 0, i64 0
  store i64 0, i64* %i0, align 8
  %base = bitcast i32 addrspace(1)* %in to i8 addrspace(1)*
  %d0p = bitcast [64 x i8]* %d0 to i8*
  %d1p = bitcast [64 x i8]* %d1 to i8*
  %ep = bitcast [1 x i64]* %ext to i8*
  %sp = bitcast [1 x i64]* %str to i8*
  %op = bitcast [1 x i64]* %off to i8*
  %sep = bitcast [1 x i64]* %sext to i8*
  %ip = bitcast [1 x i64]* %idx to i8*
  call void @air.init_strided_private_tensor.i64.global(i8* %d0p, i16 1, i8 addrspace(1)* %base, i8* %ep, i8* %sp, i8 0)
  call void @air.slice_private_tensor_private_tensor.{sgn}.i64(i8* %d1p, i8* %d0p, i16 1, i8* %op, {ext_ptr})
  %v = call float @air.load_private_tensor.{sgn}.i64.global.f32(i8* %d1p, i16 1, i8* %ip, i8* null, i8* null, i16 4, i16 0)
  %vi = bitcast float %v to i32
  store i32 %vi, i32 addrspace(1)* %out, align 4
  ret void"""
    extra = f"""declare void @air.init_strided_private_tensor.i64.global(i8*, i16, i8 addrspace(1)*, i8*, i8*, i8)
declare void @air.slice_private_tensor_private_tensor.{sgn}.i64(i8*, i8*, i16, i8*, i8*)
declare float @air.load_private_tensor.{sgn}.i64.global.f32(i8*, i16, i8*, i8*, i8*, i16, i16)
"""
    return str(air_file(mod(body, extra)))


def test_tensor_slice_rejects_slot_escape_and_wraparound_allows_empty_boundary():
    """P0-11a: `parseSliceTensor?` fails closed (`unsupported`, 0 FPs) when a slice base shift
    escapes the `2^40` `Ptr.ofAddr` slot or wraps 64-bit, while continuing to allow valid empty
    boundary slices (`oi >= ext[i]` with `ei <= 0`)."""
    d = _two_buf_dispatch(in_bytes=32, out_bytes=16)

    # 1. Positive 2^40 slot escape: offset = 2^37 f32 elems = +2^39 bytes -> crosses into alloc+1!
    ll_escape_pos = _slice_i64_ll(off0=1 << 37, ext0=1, signed=True)
    r_pos = leanstageb.run_dispatch(ll_escape_pos, d)
    assert r_pos.unsupported is not None and "pointer window" in r_pos.unsupported
    assert r_pos.findings == []

    # 2. Negative 2^40 slot escape: offset = -(2^37) - 1 f32 elems = -(2^39) - 4 bytes -> crosses below slot!
    ll_escape_neg = _slice_i64_ll(off0=-(1 << 37) - 1, ext0=1, signed=True)
    r_neg = leanstageb.run_dispatch(ll_escape_neg, d)
    assert r_neg.unsupported is not None and "pointer window" in r_neg.unsupported
    assert r_neg.findings == []

    # 3. 64-bit unsigned wraparound: offset = 2^62 f32 elems = 2^64 bytes -> wraps mod 2^64!
    ll_wrap = _slice_i64_ll(off0=1 << 62, ext0=1, signed=False)
    r_wrap = leanstageb.run_dispatch(ll_wrap, d)
    assert r_wrap.unsupported is not None and "pointer window" in r_wrap.unsupported
    assert r_wrap.findings == []

    # 4. Valid empty boundary slice (explicit ext0 = 0 at oi = 4 >= ext = 4): allowed, 0 FPs!
    ll_empty_explicit = _slice_i64_ll(off0=4, ext0=0, signed=True)
    r_ee = leanstageb.run_dispatch(ll_empty_explicit, d)
    assert not r_ee.unsupported and r_ee.findings == []

    # 5. Valid empty boundary slice (null ext -> new_ext = 4 - 6 = -2 <= 0): allowed, 0 FPs!
    ll_empty_dyn = _slice_i64_ll(off0=6, ext0=None, signed=True)
    r_ed = leanstageb.run_dispatch(ll_empty_dyn, d)
    assert not r_ed.unsupported and r_ed.findings == []
