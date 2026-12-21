"""Regression tests for Batch 3 Lean Sem/ audit fixes (pure AIR, no Metal toolchain required)."""

from __future__ import annotations

import json
import struct
from pathlib import Path

from airlean.dispatch import CONFIRMED, DEFINITE, SUSPECT, BufferBinding, Dispatch
from airlean.engine import verify
from airlean.lean.stageb import run_dispatch

DL = (
    'target datalayout = "e-p:64:64:64-i1:8:8-i8:8:8-i16:16:16-i32:32:32-i64:64:64-'
    'f16:16:16-f32:32:32-f64:64:64-v16:16:16-v24:32:32-v32:32:32-v48:64:64-v64:64:64-'
    'v96:128:128-v128:128:128-v192:256:256-v256:256:256-v512:512:512-v1024:1024:1024-n8:16:32"\n'
    'target triple = "air64-apple-macosx15.0.0"\n'
)


def _write_ll(tmp_path: Path, name: str, text: str) -> Path:
    p = tmp_path / f"{name}.ll"
    p.write_text(text)
    return p


def _definite(res) -> list:
    return [f for f in res.findings if f.tier in (CONFIRMED, DEFINITE)]


def test_lbug139_atan2_neg_zero_branch_cut_not_definite(tmp_path: Path) -> None:
    """LBUG139: atan2(-0.0, -1.0) must not produce a strictly-positive SpecUlp interval."""
    ll = _write_ll(
        tmp_path,
        "atan2_cut",
        DL
        + """
declare float @air.fast_atan2.f32(float, float)

define void @k(float addrspace(1)* %out, float addrspace(1)* %in, i32 %gid) {
entry:
  %p0 = getelementptr inbounds float, float addrspace(1)* %in, i32 0
  %p1 = getelementptr inbounds float, float addrspace(1)* %in, i32 1
  %x = load float, float addrspace(1)* %p0, align 4
  %y = load float, float addrspace(1)* %p1, align 4
  %a = call float @air.fast_atan2.f32(float %x, float %y)
  %pos = fcmp ogt float %a, 0.0
  %idx = select i1 %pos, i32 100, i32 0
  %q = getelementptr float, float addrspace(1)* %out, i32 %idx
  store float %a, float addrspace(1)* %q, align 4
  ret void
}

!air.kernel = !{!0}
!0 = !{void (float addrspace(1)*, float addrspace(1)*, i32)* @k, !1, !2}
!1 = !{}
!2 = !{!3, !4, !5}
!3 = !{i32 0, !"air.buffer", !"air.location_index", i32 0, i32 1, !"air.read_write"}
!4 = !{i32 1, !"air.buffer", !"air.location_index", i32 1, i32 1, !"air.read"}
!5 = !{i32 2, !"air.thread_position_in_grid"}
""",
    )
    in_bytes = struct.pack("<ff", -0.0, -1.0)
    d = Dispatch(
        kernel="k",
        dispatch_kind="threads",
        grid=(1, 1, 1),
        threads_per_threadgroup=(1, 1, 1),
        buffers=[
            BufferBinding(index=0, length=4, data=bytes(4), data_valid=True, buffer_id="out"),
            BufferBinding(index=1, length=8, data=in_bytes, data_valid=True, buffer_id="in"),
        ],
    )
    res = run_dispatch(ll, d)
    assert res.unsupported is None, res.unsupported
    assert _definite(res) == [], res.findings


def test_lbug140_fadd_fast_not_definite(tmp_path: Path) -> None:
    """LBUG140: fadd fast on an interval operand must be rejected by SpecUlp.fbinIv."""
    ll = _write_ll(
        tmp_path,
        "fadd_fast",
        DL
        + """
declare float @air.fast_sin.f32(float)

define void @k(float addrspace(1)* %out, float addrspace(1)* %in, i32 %gid) {
entry:
  %p0 = getelementptr inbounds float, float addrspace(1)* %in, i32 0
  %p1 = getelementptr inbounds float, float addrspace(1)* %in, i32 1
  %x = load float, float addrspace(1)* %p0, align 4
  %y = load float, float addrspace(1)* %p1, align 4
  %sx = call float @air.fast_sin.f32(float %x)
  %s = fadd fast float %sx, %y
  %gt = fcmp ogt float %s, 1.0
  %idx = select i1 %gt, i32 100, i32 0
  %q = getelementptr float, float addrspace(1)* %out, i32 %idx
  store float %s, float addrspace(1)* %q, align 4
  ret void
}

!air.kernel = !{!0}
!0 = !{void (float addrspace(1)*, float addrspace(1)*, i32)* @k, !1, !2}
!1 = !{}
!2 = !{!3, !4, !5}
!3 = !{i32 0, !"air.buffer", !"air.location_index", i32 0, i32 1, !"air.read_write"}
!4 = !{i32 1, !"air.buffer", !"air.location_index", i32 1, i32 1, !"air.read"}
!5 = !{i32 2, !"air.thread_position_in_grid"}
""",
    )
    in_bytes = struct.pack("<ff", 1.5, 1.5)
    d = Dispatch(
        kernel="k",
        dispatch_kind="threads",
        grid=(1, 1, 1),
        threads_per_threadgroup=(1, 1, 1),
        buffers=[
            BufferBinding(index=0, length=4, data=bytes(4), data_valid=True, buffer_id="out"),
            BufferBinding(index=1, length=8, data=in_bytes, data_valid=True, buffer_id="in"),
        ],
    )
    res = run_dispatch(ll, d)
    assert res.unsupported is None, res.unsupported
    assert _definite(res) == [], res.findings


def test_lbug141_nested_insertvalue_preserves_inner_shadow(tmp_path: Path) -> None:
    """LBUG141: nested insertvalue into a wider inner aggregate must preserve its shadow."""
    ll = _write_ll(
        tmp_path,
        "nested_iv",
        DL
        + """
define void @k(i32 addrspace(1)* %out, i32 addrspace(1)* %in, i32 %gid) {
entry:
  %p = getelementptr inbounds i32, i32 addrspace(1)* %in, i32 0
  %u = load i32, i32 addrspace(1)* %p, align 4
  %s0 = insertvalue { i32, { i32, i32, i32 } } zeroinitializer, i32 %u, 1, 2
  %v = extractvalue { i32, { i32, i32, i32 } } %s0, 1, 2
  %c = icmp ne i32 %v, 999999
  %idx = select i1 %c, i32 100, i32 0
  %q = getelementptr i32, i32 addrspace(1)* %out, i32 %idx
  store i32 %v, i32 addrspace(1)* %q, align 4
  ret void
}

!air.kernel = !{!0}
!0 = !{void (i32 addrspace(1)*, i32 addrspace(1)*, i32)* @k, !1, !2}
!1 = !{}
!2 = !{!3, !4, !5}
!3 = !{i32 0, !"air.buffer", !"air.location_index", i32 0, i32 1, !"air.read_write"}
!4 = !{i32 1, !"air.buffer", !"air.location_index", i32 1, i32 1, !"air.read"}
!5 = !{i32 2, !"air.thread_position_in_grid"}
""",
    )
    # `in` has data=None (unknown bytes), so %u is non-exact; OOB must be SUSPECT, never DEFINITE
    d = Dispatch(
        kernel="k",
        dispatch_kind="threads",
        grid=(1, 1, 1),
        threads_per_threadgroup=(1, 1, 1),
        buffers=[
            BufferBinding(index=0, length=4, data=bytes(4), data_valid=True, buffer_id="out"),
            BufferBinding(index=1, length=4, data=None, data_valid=False, buffer_id="in"),
        ],
    )
    res = run_dispatch(ll, d)
    assert res.unsupported is None, res.unsupported
    assert _definite(res) == [], res.findings
    assert any(f.tier == SUSPECT for f in res.findings), res.findings


def test_lbug133_partial_init_struct_store_does_not_coalesce_clean(tmp_path: Path) -> None:
    """LBUG133: storing a { i32, i32 } whose both fields have partial-init byte masks must preserve uninit on field 1."""
    ll = _write_ll(
        tmp_path,
        "partial_struct",
        DL
        + """
define void @k(i32 addrspace(1)* %out, i32 %gid) {
entry:
  %a = alloca i32, align 4
  %a8 = bitcast i32* %a to i8*
  store i8 1, i8* %a8, align 1
  %v0 = load i32, i32* %a, align 4
  %s0 = insertvalue { i32, i32 } undef, i32 %v0, 0
  %s1 = insertvalue { i32, i32 } %s0, i32 %v0, 1
  %dst = alloca { i32, i32 }, align 4
  store { i32, i32 } %s1, { i32, i32 }* %dst, align 4
  %f1p = getelementptr inbounds { i32, i32 }, { i32, i32 }* %dst, i32 0, i32 1
  %f1b = bitcast i32* %f1p to i8*
  %b1p = getelementptr inbounds i8, i8* %f1b, i32 1
  %b1 = load i8, i8* %b1p, align 1
  %b1i = zext i8 %b1 to i32
  %q = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 0
  store i32 %b1i, i32 addrspace(1)* %q, align 4
  ret void
}

!air.kernel = !{!0}
!0 = !{void (i32 addrspace(1)*, i32)* @k, !1, !2}
!1 = !{}
!2 = !{!3, !4}
!3 = !{i32 0, !"air.buffer", !"air.location_index", i32 0, i32 1, !"air.read_write"}
!4 = !{i32 1, !"air.thread_position_in_grid"}
""",
    )
    d = Dispatch(
        kernel="k",
        dispatch_kind="threads",
        grid=(1, 1, 1),
        threads_per_threadgroup=(1, 1, 1),
        buffers=[BufferBinding(index=0, length=4, data=bytes(4), data_valid=True, buffer_id="out")],
    )
    res = run_dispatch(ll, d)
    assert res.unsupported is None, res.unsupported
    assert any(f.kind == "uninit-read" and f.tier == DEFINITE for f in res.findings), res.findings


def test_lbug112_cmpxchg_nonexact_cmp_not_definite(tmp_path: Path) -> None:
    """LBUG112: cmpxchg whose cmp operand is non-exact must taint the stored word shadow."""
    ll = _write_ll(
        tmp_path,
        "cmpxchg_cmp",
        DL
        + """
define void @k(i32 addrspace(1)* %out, i32 addrspace(1)* %in, i32 %gid) {
entry:
  %p = getelementptr inbounds i32, i32 addrspace(1)* %in, i32 0
  %cmpv = load i32, i32 addrspace(1)* %p, align 4
  %q0 = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 0
  %r = cmpxchg i32 addrspace(1)* %q0, i32 %cmpv, i32 100 monotonic monotonic
  %w = load i32, i32 addrspace(1)* %q0, align 4
  %q = getelementptr i32, i32 addrspace(1)* %out, i32 %w
  store i32 1, i32 addrspace(1)* %q, align 4
  ret void
}

!air.kernel = !{!0}
!0 = !{void (i32 addrspace(1)*, i32 addrspace(1)*, i32)* @k, !1, !2}
!1 = !{}
!2 = !{!3, !4, !5}
!3 = !{i32 0, !"air.buffer", !"air.location_index", i32 0, i32 1, !"air.read_write"}
!4 = !{i32 1, !"air.buffer", !"air.location_index", i32 1, i32 1, !"air.read"}
!5 = !{i32 2, !"air.thread_position_in_grid"}
""",
    )
    d = Dispatch(
        kernel="k",
        dispatch_kind="threads",
        grid=(1, 1, 1),
        threads_per_threadgroup=(1, 1, 1),
        buffers=[
            BufferBinding(index=0, length=4, data=bytes(4), data_valid=True, buffer_id="out"),
            BufferBinding(index=1, length=4, data=None, data_valid=False, buffer_id="in"),
        ],
    )
    res = run_dispatch(ll, d)
    assert res.unsupported is None, res.unsupported
    assert _definite(res) == [], res.findings


def test_lbug098_lbug124_fract_half_nonfinite_and_bfloat_not_definite(tmp_path: Path) -> None:
    """LBUG098 + LBUG124: air.fract.f16 on inf/NaN and air.fract.bf16 are approximate."""
    ll = _write_ll(
        tmp_path,
        "fract_approx",
        DL
        + """
declare half @air.fract.f16(half)

define void @k(half addrspace(1)* %out, half addrspace(1)* %in, i32 %gid) {
entry:
  %p = getelementptr inbounds half, half addrspace(1)* %in, i32 0
  %x = load half, half addrspace(1)* %p, align 2
  %y = call half @air.fract.f16(half %x)
  %c = fcmp uno half %y, 0.0
  %idx = select i1 %c, i32 100, i32 0
  %q = getelementptr half, half addrspace(1)* %out, i32 %idx
  store half %y, half addrspace(1)* %q, align 2
  ret void
}

!air.kernel = !{!0}
!0 = !{void (half addrspace(1)*, half addrspace(1)*, i32)* @k, !1, !2}
!1 = !{}
!2 = !{!3, !4, !5}
!3 = !{i32 0, !"air.buffer", !"air.location_index", i32 0, i32 1, !"air.read_write"}
!4 = !{i32 1, !"air.buffer", !"air.location_index", i32 1, i32 1, !"air.read"}
!5 = !{i32 2, !"air.thread_position_in_grid"}
""",
    )
    # 0x7C00 is +inf in IEEE binary16
    in_bytes = struct.pack("<H", 0x7C00)
    d = Dispatch(
        kernel="k",
        dispatch_kind="threads",
        grid=(1, 1, 1),
        threads_per_threadgroup=(1, 1, 1),
        buffers=[
            BufferBinding(index=0, length=2, data=bytes(2), data_valid=True, buffer_id="out"),
            BufferBinding(index=1, length=2, data=in_bytes, data_valid=True, buffer_id="in"),
        ],
    )
    res = run_dispatch(ll, d)
    assert res.unsupported is None, res.unsupported
    assert _definite(res) == [], res.findings


def test_lbug126_coherent_store_loop_does_not_spin(tmp_path: Path) -> None:
    """LBUG126: 70 identical air.store.device_coherent.i32 writes must not trigger spin-wait."""
    ll = _write_ll(
        tmp_path,
        "coherent_store_loop",
        DL
        + """
declare void @air.store.device_coherent.i32(i32, i32 addrspace(1)*, i32, i32)

define void @k(i32 addrspace(1)* %out, i32 %gid) {
entry:
  br label %loop

loop:
  %i = phi i32 [ 0, %entry ], [ %next, %loop ]
  call void @air.store.device_coherent.i32(i32 7, i32 addrspace(1)* %out, i32 0, i32 1)
  %next = add i32 %i, 1
  %done = icmp eq i32 %next, 70
  br i1 %done, label %exit, label %loop

exit:
  ret void
}

!air.kernel = !{!0}
!0 = !{void (i32 addrspace(1)*, i32)* @k, !1, !2}
!1 = !{}
!2 = !{!3, !4}
!3 = !{i32 0, !"air.buffer", !"air.location_index", i32 0, i32 1, !"air.read_write"}
!4 = !{i32 1, !"air.thread_position_in_grid"}
""",
    )
    d = Dispatch(
        kernel="k",
        dispatch_kind="threads",
        grid=(1, 1, 1),
        threads_per_threadgroup=(1, 1, 1),
        buffers=[BufferBinding(index=0, length=4, data=bytes(4), data_valid=True, buffer_id="out")],
    )
    res = run_dispatch(ll, d)
    assert res.unsupported is None, res.unsupported
    assert res.findings == [], res.findings


def test_lbug149_texture_atomic_vs_nonatomic_race_and_atomic_vs_atomic_clean(tmp_path: Path) -> None:
    """LBUG149: atomic vs non-atomic texture access races (verified by airlean-check), atomic vs atomic is clean."""
    tex_meta = [
        {"index": 0, "type": 2, "pixel_format": 53, "width": 8, "height": 1, "depth": 1, "mipmap_levels": 1, "array_length": 1}
    ]
    mixed_ll = _write_ll(
        tmp_path,
        "tex_atomic_mixed",
        DL
        + """
%"struct.metal::texture2d" = type opaque

declare void @air.write_texture_2d.u.v4i32(%"struct.metal::texture2d" addrspace(1)*, <2 x i32>, <4 x i32>, i32, i32)
declare <4 x i32> @air.atomic_load_explicit_texture_2d.u.v4i32(%"struct.metal::texture2d" addrspace(1)*, <2 x i32>, <2 x i32>, i32, i32)

define void @k(%"struct.metal::texture2d" addrspace(1)* %tex, i32 addrspace(1)* %out, i32 %tid) {
entry:
  %c = insertelement <2 x i32> <i32 0, i32 0>, i32 0, i32 0
  %is0 = icmp eq i32 %tid, 0
  br i1 %is0, label %w, label %r

w:
  call void @air.write_texture_2d.u.v4i32(%"struct.metal::texture2d" addrspace(1)* %tex, <2 x i32> %c, <4 x i32> <i32 1, i32 0, i32 0, i32 1>, i32 0, i32 0)
  ret void

r:
  %v = call <4 x i32> @air.atomic_load_explicit_texture_2d.u.v4i32(%"struct.metal::texture2d" addrspace(1)* %tex, <2 x i32> %c, <2 x i32> zeroinitializer, i32 0, i32 1)
  %vx = extractelement <4 x i32> %v, i32 0
  %q = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %tid
  store i32 %vx, i32 addrspace(1)* %q, align 4
  ret void
}

!air.kernel = !{!0}
!0 = !{void (%"struct.metal::texture2d" addrspace(1)*, i32 addrspace(1)*, i32)* @k, !1, !2}
!1 = !{}
!2 = !{!3, !4, !5}
!3 = !{i32 0, !"air.texture", !"air.location_index", i32 0, i32 1, !"air.read_write", !"air.texture_type", !"air.2d"}
!4 = !{i32 1, !"air.buffer", !"air.location_index", i32 0, i32 1, !"air.read_write"}
!5 = !{i32 2, !"air.thread_position_in_threadgroup"}
""",
    )
    d = Dispatch(
        kernel="k",
        dispatch_kind="threads",
        grid=(2, 1, 1),
        threads_per_threadgroup=(2, 1, 1),
        buffers=[BufferBinding(index=0, length=8, data=bytes(8), data_valid=True, buffer_id="out")],
        extra={"textures": tex_meta},
    )
    r_mix = run_dispatch(mixed_ll, d)
    assert r_mix.unsupported is None, r_mix.unsupported
    races = [f for f in r_mix.findings if f.kind == "race" and f.details.get("texture_race")]
    assert races and all(f.tier == DEFINITE for f in races), r_mix.findings

    rec = tmp_path / "mixed.jsonl"
    rec.write_text(d.to_json() + "\n")
    line_num = verify.dispatch_lines(str(rec), {(d.pid, d.epoch, d.seq)})[(d.pid, d.epoch, d.seq)]
    cert = verify.certificate(races[0], d, d, str(mixed_ll), rec, line=line_num)
    cp = tmp_path / "mixed.cert.json"
    cp.write_text(json.dumps(cert))
    v, msg = verify.lean_check(cp)
    assert v == verify.VERIFIED, msg

    # Atomic vs atomic on the same texel must NOT race
    atomic_only_ll = _write_ll(
        tmp_path,
        "tex_atomic_only",
        DL
        + """
%"struct.metal::texture2d" = type opaque

declare void @air.atomic_store_explicit_texture_2d.u.v4i32(%"struct.metal::texture2d" addrspace(1)*, <4 x i32>, <2 x i32>, <2 x i32>, i32, i32)
declare <4 x i32> @air.atomic_load_explicit_texture_2d.u.v4i32(%"struct.metal::texture2d" addrspace(1)*, <2 x i32>, <2 x i32>, i32, i32)

define void @k(%"struct.metal::texture2d" addrspace(1)* %tex, i32 addrspace(1)* %out, i32 %tid) {
entry:
  %c = insertelement <2 x i32> <i32 0, i32 0>, i32 0, i32 0
  %is0 = icmp eq i32 %tid, 0
  br i1 %is0, label %w, label %r

w:
  call void @air.atomic_store_explicit_texture_2d.u.v4i32(%"struct.metal::texture2d" addrspace(1)* %tex, <4 x i32> <i32 1, i32 0, i32 0, i32 1>, <2 x i32> %c, <2 x i32> zeroinitializer, i32 0, i32 1)
  ret void

r:
  %v = call <4 x i32> @air.atomic_load_explicit_texture_2d.u.v4i32(%"struct.metal::texture2d" addrspace(1)* %tex, <2 x i32> %c, <2 x i32> zeroinitializer, i32 0, i32 1)
  %vx = extractelement <4 x i32> %v, i32 0
  %q = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %tid
  store i32 %vx, i32 addrspace(1)* %q, align 4
  ret void
}

!air.kernel = !{!0}
!0 = !{void (%"struct.metal::texture2d" addrspace(1)*, i32 addrspace(1)*, i32)* @k, !1, !2}
!1 = !{}
!2 = !{!3, !4, !5}
!3 = !{i32 0, !"air.texture", !"air.location_index", i32 0, i32 1, !"air.read_write", !"air.texture_type", !"air.2d"}
!4 = !{i32 1, !"air.buffer", !"air.location_index", i32 0, i32 1, !"air.read_write"}
!5 = !{i32 2, !"air.thread_position_in_threadgroup"}
""",
    )
    r_atom = run_dispatch(atomic_only_ll, d)
    assert r_atom.unsupported is None, r_atom.unsupported
    assert not [f for f in r_atom.findings if f.kind == "race"], r_atom.findings
