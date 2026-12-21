"""Regression tests for Batch 4 Lean Prove/ audit fixes (pure AIR, no Metal toolchain required)."""

from __future__ import annotations

from pathlib import Path

from airlean.checks import prove

DL = (
    'target datalayout = "e-p:64:64:64-i1:8:8-i8:8:8-i16:16:16-i32:32:32-i64:64:64-'
    'f16:16:16-f32:32:32-f64:64:64-v16:16:16-v24:32:32-v32:32:32-v48:64:64-v64:64:64-'
    'v96:128:128-v128:128:128-v192:256:256-v256:256:256-v512:512:512-v1024:1024:1024-n8:16:32"\n'
    'target triple = "air64-apple-macosx15.0.0"\n'
)


def _ll(tmp_path: Path, name: str, body: str) -> Path:
    p = tmp_path / f"{name}.ll"
    p.write_text(DL + body)
    return p


def _spec(tmp_path: Path, name: str, text: str) -> Path:
    p = tmp_path / f"{name}.spec"
    p.write_text(text)
    return p


def test_lbug153_uninit_alloca_is_not_proved_and_init_is_proved(tmp_path: Path) -> None:
    """LBUG153: uninitialized private alloca read must fault rather than evaluating to 0 and proving."""
    spec = _spec(
        tmp_path,
        "alloca",
        """
kernel k
grid 1
threadgroup 1
buffer 0 out u32[1]
ensure out[0] == 0
""",
    )
    buggy = _ll(
        tmp_path,
        "alloca_uninit",
        """
define void @k(i32 addrspace(1)* %out) {
entry:
  %a = alloca i32, align 4
  %v = load i32, i32* %a, align 4
  store i32 %v, i32 addrspace(1)* %out, align 4
  ret void
}

!air.kernel = !{!0}
!0 = !{void (i32 addrspace(1)*)* @k, !1, !2}
!1 = !{}
!2 = !{!3}
!3 = !{i32 0, !"air.buffer", !"air.location_index", i32 0, i32 1, !"air.read_write"}
""",
    )
    r_bug = prove.prove(buggy, spec)
    assert r_bug["status"] == "unknown", r_bug
    assert any(
        "uninitialised private memory" in s["label"] and s["status"] == "counterexample"
        for s in r_bug["slice_details"]
    ), r_bug

    fixed = _ll(
        tmp_path,
        "alloca_init",
        """
define void @k(i32 addrspace(1)* %out) {
entry:
  %a = alloca i32, align 4
  store i32 0, i32* %a, align 4
  %v = load i32, i32* %a, align 4
  store i32 %v, i32 addrspace(1)* %out, align 4
  ret void
}

!air.kernel = !{!0}
!0 = !{void (i32 addrspace(1)*)* @k, !1, !2}
!1 = !{}
!2 = !{!3}
!3 = !{i32 0, !"air.buffer", !"air.location_index", i32 0, i32 1, !"air.read_write"}
""",
    )
    r_fix = prove.prove(fixed, spec)
    assert r_fix["status"] == "proved", r_fix


def test_lbug154_lifetime_start_clears_stale_alloca_bytes(tmp_path: Path) -> None:
    """LBUG154: llvm.lifetime.start must clear initialized bytes from a prior lifetime."""
    spec = _spec(
        tmp_path,
        "life",
        """
kernel k
grid 1
threadgroup 1
buffer 0 out u32[1]
ensure out[0] == 42
""",
    )
    ll = _ll(
        tmp_path,
        "life_stale",
        """
declare void @llvm.lifetime.start.p0i8(i64, i8*)
declare void @llvm.lifetime.end.p0i8(i64, i8*)

define void @k(i32 addrspace(1)* %out) {
entry:
  %a = alloca i32, align 4
  %p = bitcast i32* %a to i8*
  call void @llvm.lifetime.start.p0i8(i64 4, i8* %p)
  store i32 42, i32* %a, align 4
  call void @llvm.lifetime.end.p0i8(i64 4, i8* %p)
  call void @llvm.lifetime.start.p0i8(i64 4, i8* %p)
  %v = load i32, i32* %a, align 4
  store i32 %v, i32 addrspace(1)* %out, align 4
  ret void
}

!air.kernel = !{!0}
!0 = !{void (i32 addrspace(1)*)* @k, !1, !2}
!1 = !{}
!2 = !{!3}
!3 = !{i32 0, !"air.buffer", !"air.location_index", i32 0, i32 1, !"air.read_write"}
""",
    )
    r = prove.prove(ll, spec)
    assert r["status"] == "unknown", r
    assert any(
        "uninitialised private memory" in s["label"] and s["status"] == "counterexample"
        for s in r["slice_details"]
    ), r


def test_lbug155_constant_address_space_write_is_refuted(tmp_path: Path) -> None:
    """LBUG155: writing to constant address space (addrspace(2)) must fault, never prove."""
    spec = _spec(
        tmp_path,
        "const_wr",
        """
kernel k
grid 1
threadgroup 1
buffer 0 c u32[1]
ensure c[0] == 7
""",
    )
    ll = _ll(
        tmp_path,
        "const_wr",
        """
define void @k(i32 addrspace(2)* %c) {
entry:
  store i32 7, i32 addrspace(2)* %c, align 4
  ret void
}

!air.kernel = !{!0}
!0 = !{void (i32 addrspace(2)*)* @k, !1, !2}
!1 = !{}
!2 = !{!3}
!3 = !{i32 0, !"air.buffer", !"air.location_index", i32 0, i32 1, !"air.read"}
""",
    )
    r = prove.prove(ll, spec)
    assert r["status"] == "refuted", r
    assert r["counterexample"]["kind"] == "fault", r
    assert "constant memory" in r["counterexample"]["fault"], r


def test_lbug159_duplicate_active_buffer_slot_rejected(tmp_path: Path) -> None:
    """LBUG159: duplicate active [[buffer(0)]] slots must be rejected instead of creating disjoint allocations."""
    spec = _spec(
        tmp_path,
        "dup_buf",
        """
kernel k
grid 1
threadgroup 1
buffer 0 out u32[1]
ensure out[0] == 1
""",
    )
    ll = _ll(
        tmp_path,
        "dup_buf",
        """
define void @k(i32 addrspace(1)* %a, i32 addrspace(1)* %b) {
entry:
  store i32 1, i32 addrspace(1)* %a, align 4
  store i32 2, i32 addrspace(1)* %b, align 4
  ret void
}

!air.kernel = !{!0}
!0 = !{void (i32 addrspace(1)*, i32 addrspace(1)*)* @k, !1, !2}
!1 = !{}
!2 = !{!3, !4}
!3 = !{i32 0, !"air.buffer", !"air.location_index", i32 0, i32 1, !"air.read_write"}
!4 = !{i32 1, !"air.buffer", !"air.location_index", i32 0, i32 1, !"air.read_write"}
""",
    )
    r = prove.prove(ll, spec)
    assert r["status"] == "error", r
    assert "duplicate" in r["reason"].lower(), r


def test_lbug160_neg_zero_float_literal_preserves_sign_bit(tmp_path: Path) -> None:
    """LBUG160: -0.0 in a bit-exact float spec must preserve the IEEE 754 negative-zero sign bit."""
    ll = _ll(
        tmp_path,
        "neg_zero",
        """
define void @k(float addrspace(1)* %out) {
entry:
  store float -0.0, float addrspace(1)* %out, align 4
  ret void
}

!air.kernel = !{!0}
!0 = !{void (float addrspace(1)*)* @k, !1, !2}
!1 = !{}
!2 = !{!3}
!3 = !{i32 0, !"air.buffer", !"air.location_index", i32 0, i32 1, !"air.read_write"}
""",
    )
    spec_neg = _spec(
        tmp_path,
        "neg_zero",
        """
kernel k
grid 1
threadgroup 1
buffer 0 out f32[1]
ensure out[0] == -0.0
""",
    )
    spec_pos = _spec(
        tmp_path,
        "pos_zero",
        """
kernel k
grid 1
threadgroup 1
buffer 0 out f32[1]
ensure out[0] == 0.0
""",
    )
    r_neg = prove.prove(ll, spec_neg)
    assert r_neg["status"] == "proved", r_neg
    r_pos = prove.prove(ll, spec_pos)
    assert r_pos["status"] == "refuted", r_pos


def test_lbug161_and_lbug164_spec_parser_rejects_signed_const_wrap_and_missing_bracket(tmp_path: Path) -> None:
    """LBUG161 + LBUG164: signed const overflow and missing closing ']' in buffer decl are rejected."""
    ll = _ll(
        tmp_path,
        "simple_i8",
        """
define void @k(i8 addrspace(1)* %out) {
entry:
  store i8 -56, i8 addrspace(1)* %out, align 1
  ret void
}

!air.kernel = !{!0}
!0 = !{void (i8 addrspace(1)*)* @k, !1, !2}
!1 = !{}
!2 = !{!3}
!3 = !{i32 0, !"air.buffer", !"air.location_index", i32 0, i32 1, !"air.read_write"}
""",
    )
    spec_wrap = _spec(
        tmp_path,
        "wrap",
        """
kernel k
grid 1
threadgroup 1
const K = 200
buffer 0 out i8[1]
ensure out[0] == K
""",
    )
    r_wrap = prove.prove(ll, spec_wrap)
    assert r_wrap["status"] == "error", r_wrap

    spec_bad_bracket = _spec(
        tmp_path,
        "bad_bracket",
        """
kernel k
grid 1
threadgroup 1
buffer 0 out i8[1x
ensure out[0] == 0
""",
    )
    r_br = prove.prove(ll, spec_bad_bracket)
    assert r_br["status"] == "error", r_br
