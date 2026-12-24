"""Tests for Wave 1B overflow false-positive guards (P0-3 DemandedBits `shrunkConst`/`zextIn`)
and loop-carried integer reduction accumulator bounds (T1-4b `Overflow/AccumBounds.lean`).

* P0-3: LLVM DemandedBits shrunk negative constants (`(x + 0x3FFFFFFF) << 2`,
  `(x + 16776704) * 256`) and `zext -> trunc` congruent terms downgrade otherwise-untainted
  recorded-launch wraps from `DEFINITE` to `undecided`/SUSPECT with explicit reason strings,
  while genuine overflows (`(x + 1) << 2`, huge `x`, real lossy `trunc`) remain `DEFINITE`.
* T1-4b: Loop-carried signed 32-bit reduction accumulator bounds (`i8*i8 -> i32`,
  `i16*i16 -> i32`, `i32` sum) prove safe bounds (`K = 1000`) and flag overflowing bounds
  (`K = 200000`) strictly as `SUSPECT` (never `DEFINITE`).
"""
from __future__ import annotations

from pathlib import Path

import pytest
from conftest import lean_bin

from airlean.checks import overflow

pytestmark = [pytest.mark.lean]

DL = (
    'target datalayout = "e-p:64:64:64-i1:8:8-i8:8:8-i16:16:16-i32:32:32-'
    'i64:64:64-f32:32:32-f64:64:64-v16:16:16-v24:32:32-v32:32:32-v48:64:64-'
    'v64:64:64-v96:128:128-v128:128:128-v192:256:256-v256:256:256-v512:512:512-'
    'v1024:1024:1024-n8:16:32"\n'
    'target triple = "air64-apple-macosx15.0.0"\n\n'
)


def _kmeta_buf_tid(kname: str) -> str:
    return (
        "\n!air.kernel = !{!0}\n"
        f"!0 = !{{void (float addrspace(1)*, i32)* @{kname}, !1, !2}}\n"
        "!1 = !{}\n"
        "!2 = !{!3, !4}\n"
        '!3 = !{i32 0, !"air.buffer", !"air.location_index", i32 0, i32 1, !"air.read_write", '
        '!"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", '
        'i32 4, !"air.arg_type_name", !"float", !"air.arg_name", !"out"}\n'
        '!4 = !{i32 1, !"air.thread_position_in_grid", !"air.arg_type_name", !"uint", '
        '!"air.arg_name", !"tid"}\n'
    )


def _kmeta_buf_const_tid(kname: str, arg1_type: str = "uint") -> str:
    return (
        "\n!air.kernel = !{!0}\n"
        f"!0 = !{{void (float addrspace(1)*, i32 addrspace(2)*, i32)* @{kname}, !1, !2}}\n"
        "!1 = !{}\n"
        "!2 = !{!3, !4, !5}\n"
        '!3 = !{i32 0, !"air.buffer", !"air.location_index", i32 0, i32 1, !"air.read_write", '
        '!"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", '
        'i32 4, !"air.arg_type_name", !"float", !"air.arg_name", !"out"}\n'
        '!4 = !{i32 1, !"air.buffer", !"air.location_index", i32 1, i32 1, !"air.read", '
        '!"air.address_space", i32 2, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", '
        f'i32 4, !"air.arg_type_name", !"{arg1_type}", !"air.arg_name", !"param"}}\n'
        '!5 = !{i32 2, !"air.thread_position_in_grid", !"air.arg_type_name", !"uint", '
        '!"air.arg_name", !"tid"}\n'
    )


def _kmeta_i8_accum(kname: str) -> str:
    return (
        "\n!air.kernel = !{!0}\n"
        f"!0 = !{{void (i8 addrspace(1)*, i8 addrspace(1)*, i32 addrspace(1)*, i32)* @{kname}, !1, !2}}\n"
        "!1 = !{}\n"
        "!2 = !{!3, !4, !5, !6}\n"
        '!3 = !{i32 0, !"air.buffer", !"air.location_index", i32 0, i32 1, !"air.read", '
        '!"air.address_space", i32 1, !"air.arg_type_size", i32 1, !"air.arg_type_align_size", '
        'i32 1, !"air.arg_type_name", !"char", !"air.arg_name", !"a"}\n'
        '!4 = !{i32 1, !"air.buffer", !"air.location_index", i32 1, i32 1, !"air.read", '
        '!"air.address_space", i32 1, !"air.arg_type_size", i32 1, !"air.arg_type_align_size", '
        'i32 1, !"air.arg_type_name", !"char", !"air.arg_name", !"b"}\n'
        '!5 = !{i32 2, !"air.buffer", !"air.location_index", i32 2, i32 1, !"air.read_write", '
        '!"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", '
        'i32 4, !"air.arg_type_name", !"int", !"air.arg_name", !"out"}\n'
        '!6 = !{i32 3, !"air.thread_position_in_grid", !"air.arg_type_name", !"uint", '
        '!"air.arg_name", !"tid"}\n'
    )


@pytest.fixture(scope="module")
def exe() -> Path:
    return lean_bin("overflowcheck") / "overflowcheck"


def test_shrunk_const_shl_downgrades_from_definite(exe):
    """P0-3 FP guard: `(tid + 0x3FFFFFFF) << 2` (LLVM DemandedBits encoding of `(tid - 1) * 4`)
    wraps in 32-bit IR at `tid = 1`, but `(1 + 0x3FFFFFFF - 2^30) << 2 = 0` fits without wrap;
    must downgrade from DEFINITE to undecided/SUSPECT with reason `demanded-bits shrunk constant`."""
    ir = (
        DL
        + """
define void @k_shrunk_shl(float addrspace(1)* %out, i32 %tid) {
entry:
  %a = add i32 %tid, 1073741823
  %b = shl i32 %a, 2
  %idx = zext i32 %b to i64
  %p = getelementptr inbounds float, float addrspace(1)* %out, i64 %idx
  store float 1.0, float addrspace(1)* %p, align 4
  ret void
}
"""
        + _kmeta_buf_tid("k_shrunk_shl")
    )
    req = {
        "kernel": "k_shrunk_shl",
        "text": ir,
        "recorded": True,
        "rec": [],
        "tptg": [1, 1, 1],
        "tgpg": [2, 1, 1],
        "tpg": [2, 1, 1],
    }
    (ans,) = overflow.lean_run([req])
    assert ans.get("error") is None and ans["checked"], ans
    (store,) = ans["accesses"]
    assert store["wrap"] is not None and not store["wrap"]["tainted"], store
    assert store["definite"] is False, store
    assert overflow.lean_definite(ans) == [], ans
    assert "demanded-bits shrunk constant" in store["undecided_reasons"], store
    assert store["wrap"]["undecided"] is True, store


def test_shrunk_const_mul_pow2_downgrades_from_definite(exe):
    """P0-3 FP guard: `(tid + 16776704) * 256` (LLVM DemandedBits encoding of `(tid - 512) * 256`)
    downgrades from DEFINITE to undecided/SUSPECT at `tid = 512`."""
    ir = (
        DL
        + """
define void @k_shrunk_mul(float addrspace(1)* %out, i32 %tid) {
entry:
  %a = add i32 %tid, 16776704
  %b = mul i32 %a, 256
  %idx = zext i32 %b to i64
  %p = getelementptr inbounds float, float addrspace(1)* %out, i64 %idx
  store float 1.0, float addrspace(1)* %p, align 4
  ret void
}
"""
        + _kmeta_buf_tid("k_shrunk_mul")
    )
    req = {
        "kernel": "k_shrunk_mul",
        "text": ir,
        "recorded": True,
        "rec": [],
        "tptg": [1, 1, 1],
        "tgpg": [513, 1, 1],
        "tpg": [513, 1, 1],
    }
    (ans,) = overflow.lean_run([req])
    assert ans.get("error") is None and ans["checked"], ans
    (store,) = ans["accesses"]
    assert store["wrap"] is not None and not store["wrap"]["tainted"], store
    assert store["definite"] is False, store
    assert overflow.lean_definite(ans) == [], ans
    assert "demanded-bits shrunk constant" in store["undecided_reasons"], store


def test_genuine_shl_overflow_stays_definite(exe):
    """P0-3 positive control: `(tid + 1) << 2` with `tid = 2^30 - 1` has no shrunk constant
    and must stay DEFINITE."""
    ir = (
        DL
        + """
define void @k_real_shl(float addrspace(1)* %out, i32 %tid) {
entry:
  %a = add i32 %tid, 1
  %b = shl i32 %a, 2
  %idx = zext i32 %b to i64
  %p = getelementptr inbounds float, float addrspace(1)* %out, i64 %idx
  store float 1.0, float addrspace(1)* %p, align 4
  ret void
}
"""
        + _kmeta_buf_tid("k_real_shl")
    )
    req = {
        "kernel": "k_real_shl",
        "text": ir,
        "recorded": True,
        "rec": [],
        "tptg": [1, 1, 1],
        "tgpg": [(1 << 30), 1, 1],
        "tpg": [(1 << 30), 1, 1],
    }
    (ans,) = overflow.lean_run([req])
    assert ans.get("error") is None and ans["checked"], ans
    (store,) = ans["accesses"]
    assert store["definite"] is True, store
    assert store["undecided_reasons"] == [], store
    assert len(overflow.lean_definite(ans)) == 1, ans


def test_shrunk_const_with_huge_x_genuine_overflow_stays_definite(exe):
    """P0-3 precision: even when a shrunk constant `0x3FFFFFFF` is present, if `tid = 2^30 + 1`
    so the unshrunk source `(tid - 1) << 2 = 2^32` STILL overflows both signed and unsigned 32-bit,
    the wrap must NOT be suppressed and must stay DEFINITE."""
    ir = (
        DL
        + """
define void @k_shrunk_huge(float addrspace(1)* %out, i32 %tid) {
entry:
  %a = add i32 %tid, 1073741823
  %b = shl i32 %a, 2
  %idx = zext i32 %b to i64
  %p = getelementptr inbounds float, float addrspace(1)* %out, i64 %idx
  store float 1.0, float addrspace(1)* %p, align 4
  ret void
}
"""
        + _kmeta_buf_tid("k_shrunk_huge")
    )
    req = {
        "kernel": "k_shrunk_huge",
        "text": ir,
        "recorded": True,
        "rec": [],
        "tptg": [1, 1, 1],
        "tgpg": [(1 << 30) + 2, 1, 1],
        "tpg": [(1 << 30) + 2, 1, 1],
    }
    (ans,) = overflow.lean_run([req])
    assert ans.get("error") is None and ans["checked"], ans
    (store,) = ans["accesses"]
    assert store["definite"] is True, store
    assert store["undecided_reasons"] == [], store
    assert len(overflow.lean_definite(ans)) == 1, ans


def test_zext_trunc_congruent_downgrades_from_definite(exe):
    """P0-3 FP guard: `trunc i64 (add i64 (zext i32 base), (zext i32 tid)) to i32` with
    `base = 0xFFFFFFFF` (`-1` in signed i32) and `tid = 3` has congruent representative
    `(2^32 + 2) - 2^32 = 2` fitting in signed i32; must downgrade from DEFINITE to undecided/SUSPECT."""
    ir = (
        DL
        + """
define void @k_zext_trunc(float addrspace(1)* %out, i32 addrspace(2)* %param, i32 %tid) {
entry:
  %base = load i32, i32 addrspace(2)* %param, align 4
  %z = zext i32 %base to i64
  %t64 = zext i32 %tid to i64
  %sum64 = add i64 %z, %t64
  %t32 = trunc i64 %sum64 to i32
  %idx = sext i32 %t32 to i64
  %p = getelementptr inbounds float, float addrspace(1)* %out, i64 %idx
  store float 1.0, float addrspace(1)* %p, align 4
  ret void
}
"""
        + _kmeta_buf_const_tid("k_zext_trunc", arg1_type="uint")
    )
    req = {
        "kernel": "k_zext_trunc",
        "text": ir,
        "recorded": True,
        "rec": [[1, 0, 32, 0xFFFFFFFF]],
        "tptg": [1, 1, 1],
        "tgpg": [4, 1, 1],
        "tpg": [4, 1, 1],
    }
    (ans,) = overflow.lean_run([req])
    assert ans.get("error") is None and ans["checked"], ans
    stores = [x for x in ans["accesses"] if x["kind"] == "store"]
    assert len(stores) == 1, ans
    store = stores[0]
    assert store["wrap"] is not None and not store["wrap"]["tainted"], store
    assert store["definite"] is False, store
    assert overflow.lean_definite(ans) == [], ans
    assert "zext-trunc congruent" in store["undecided_reasons"], store


def test_real_lossy_trunc_stays_definite(exe):
    """P0-3 positive control: `trunc i64 (mul i64 (zext i32 stride), (zext i32 tid)) to i32`
    with `stride = 65536`, `tid = 65536` is a genuine lossy truncation (`zextIn = 0`) and must
    stay DEFINITE."""
    ir = (
        DL
        + """
define void @k_real_trunc(float addrspace(1)* %out, i32 addrspace(2)* %param, i32 %tid) {
entry:
  %stride = load i32, i32 addrspace(2)* %param, align 4
  %s64 = zext i32 %stride to i64
  %t64 = zext i32 %tid to i64
  %prod64 = mul i64 %s64, %t64
  %t32 = trunc i64 %prod64 to i32
  %idx = zext i32 %t32 to i64
  %p = getelementptr inbounds float, float addrspace(1)* %out, i64 %idx
  store float 1.0, float addrspace(1)* %p, align 4
  ret void
}
"""
        + _kmeta_buf_const_tid("k_real_trunc", arg1_type="uint")
    )
    req = {
        "kernel": "k_real_trunc",
        "text": ir,
        "recorded": True,
        "rec": [[1, 0, 32, 65536]],
        "tptg": [1, 1, 1],
        "tgpg": [65537, 1, 1],
        "tpg": [65537, 1, 1],
    }
    (ans,) = overflow.lean_run([req])
    assert ans.get("error") is None and ans["checked"], ans
    stores = [x for x in ans["accesses"] if x["kind"] == "store"]
    assert len(stores) == 1, ans
    store = stores[0]
    assert store["definite"] is True, store
    assert store["undecided_reasons"] == [], store
    assert len(overflow.lean_definite(ans)) == 1, ans


def test_accum_bounds_i8_mul_i8_safe_vs_overflow(exe):
    """T1-4b: `i8 * i8 -> i32` accumulator bounds for safe `K = 1000` vs overflowing `K = 200000`."""
    safe_ans, ovf_ans = overflow.lean_accum_check([
        {"kind": "i8_mul_i8", "trip_count": 1000, "init": 0},
        {"kind": "i8_mul_i8", "trip_count": 200000, "init": 0},
    ])
    assert safe_ans["safe"] is True and safe_ans["exceeds"] is False, safe_ans
    assert safe_ans["verdict"] == "safe" and safe_ans["tier"] == "SAFE", safe_ans
    assert safe_ans["definite"] is False, safe_ans
    assert safe_ans["bound"] == 1000 * 16384, safe_ans

    assert ovf_ans["safe"] is False and ovf_ans["exceeds"] is True, ovf_ans
    assert ovf_ans["verdict"] == "suspect" and ovf_ans["tier"] == "SUSPECT", ovf_ans
    assert ovf_ans["definite"] is False, ovf_ans
    assert ovf_ans["witness_step"] == 16384, ovf_ans
    assert ovf_ans["witness_end"] == 200000 * 16384 > (1 << 31) - 1, ovf_ans


def test_accum_bounds_i16_and_i32_sum_always_suspect(exe):
    """T1-4b: `i16 * i16 -> i32` and `i32` sum reductions remain strictly SUSPECT when overflowing."""
    i16_safe, i16_ovf, i32_ovf = overflow.lean_accum_check([
        {"kind": "i16_mul_i16", "trip_count": 1, "init": 0},
        {"kind": "i16_mul_i16", "trip_count": 2, "init": 0},
        {"kind": "i32_sum", "trip_count": 2, "init": 0},
    ])
    assert i16_safe["safe"] is True and i16_safe["tier"] == "SAFE", i16_safe
    assert i16_ovf["safe"] is False and i16_ovf["exceeds"] is True, i16_ovf
    assert i16_ovf["tier"] == "SUSPECT" and i16_ovf["definite"] is False, i16_ovf
    assert i16_ovf["witness_step"] == 1073741824 and i16_ovf["witness_end"] == 1 << 31, i16_ovf
    assert i32_ovf["exceeds"] is True and i32_ovf["tier"] == "SUSPECT", i32_ovf
    assert i32_ovf["definite"] is False, i32_ovf


def _i8_dot_kernel(kname: str, trip_count: int) -> str:
    return (
        DL
        + f"""
define void @{kname}(i8 addrspace(1)* %a, i8 addrspace(1)* %b, i32 addrspace(1)* %out, i32 %tid) {{
entry:
  br label %loop
loop:
  %i = phi i32 [ 0, %entry ], [ %i.next, %loop ]
  %acc = phi i32 [ 0, %entry ], [ %acc.next, %loop ]
  %i64 = zext i32 %i to i64
  %pa = getelementptr inbounds i8, i8 addrspace(1)* %a, i64 %i64
  %pb = getelementptr inbounds i8, i8 addrspace(1)* %b, i64 %i64
  %va = load i8, i8 addrspace(1)* %pa, align 1
  %vb = load i8, i8 addrspace(1)* %pb, align 1
  %va32 = sext i8 %va to i32
  %vb32 = sext i8 %vb to i32
  %prod = mul i32 %va32, %vb32
  %acc.next = add i32 %acc, %prod
  %i.next = add i32 %i, 1
  %cmp = icmp slt i32 %i.next, {trip_count}
  br i1 %cmp, label %loop, label %exit
exit:
  %tid64 = zext i32 %tid to i64
  %po = getelementptr inbounds i32, i32 addrspace(1)* %out, i64 %tid64
  store i32 %acc.next, i32 addrspace(1)* %po, align 4
  ret void
}}
"""
        + _kmeta_i8_accum(kname)
    )


def test_accum_bounds_air_kernel_loop_detection(exe):
    """T1-4b end-to-end: AIR `i8*i8 -> i32` reduction loops are detected automatically in
    `overflowcheck`: `K = 1000` is SAFE, `K = 200000` is SUSPECT (never DEFINITE)."""
    safe_req = {"kernel": "k_dot_safe", "text": _i8_dot_kernel("k_dot_safe", 1000)}
    ovf_req = {"kernel": "k_dot_ovf", "text": _i8_dot_kernel("k_dot_ovf", 200000)}
    a_safe, a_ovf = overflow.lean_run([safe_req, ovf_req])
    assert a_safe.get("error") is None and a_safe["checked"], a_safe
    assert a_ovf.get("error") is None and a_ovf["checked"], a_ovf

    (c_safe,) = a_safe["accum_checks"]
    assert c_safe["kind"] == "i8*i8->i32" and c_safe["trip_count"] == 1000, c_safe
    assert c_safe["safe"] is True and c_safe["exceeds"] is False, c_safe
    assert c_safe["tier"] == "SAFE" and c_safe["definite"] is False, c_safe

    (c_ovf,) = a_ovf["accum_checks"]
    assert c_ovf["kind"] == "i8*i8->i32" and c_ovf["trip_count"] == 200000, c_ovf
    assert c_ovf["safe"] is False and c_ovf["exceeds"] is True, c_ovf
    assert c_ovf["tier"] == "SUSPECT" and c_ovf["definite"] is False, c_ovf
    assert c_ovf["witness_step"] == 16384 and c_ovf["witness_end"] == 200000 * 16384, c_ovf


def test_phi_shrunk_guard_isolated_from_unrelated_definite_access(exe):
    """Non-rematted shrunk shift flowing through a phi downgrades only the access that depends on
    it, while a sibling access with a genuine overflow in the same kernel remains DEFINITE."""
    ir = (
        DL
        + """
define void @k_phi_isolated(float addrspace(1)* %out, i32 %tid) {
entry:
  %a = add i32 %tid, 1073741823
  %b = shl i32 %a, 2
  %cond = icmp eq i32 %tid, 0
  br i1 %cond, label %left, label %right
left:
  br label %merge
right:
  br label %merge
merge:
  %m = phi i32 [ %b, %left ], [ %b, %right ]
  %idx0 = zext i32 %m to i64
  %p0 = getelementptr inbounds float, float addrspace(1)* %out, i64 %idx0
  store float 1.0, float addrspace(1)* %p0, align 4
  %g0 = add i32 %tid, 1
  %g1 = shl i32 %g0, 2
  %idx1 = zext i32 %g1 to i64
  %p1 = getelementptr inbounds float, float addrspace(1)* %out, i64 %idx1
  store float 2.0, float addrspace(1)* %p1, align 4
  ret void
}
"""
        + _kmeta_buf_tid("k_phi_isolated")
    )
    # Use tid = 2^30 - 1 so g1 = (tid + 1) << 2 = 2^32 genuinely overflows, while
    # for tid = 2^30 - 1: (tid - 1) * 4 = 2^32 - 8 fits unsigned 32-bit!
    req = {
        "kernel": "k_phi_isolated",
        "text": ir,
        "recorded": True,
        "rec": [],
        "tptg": [1, 1, 1],
        "tgpg": [(1 << 30), 1, 1],
        "tpg": [(1 << 30), 1, 1],
    }
    (ans,) = overflow.lean_run([req])
    assert ans.get("error") is None and ans["checked"], ans
    assert len(ans["accesses"]) == 2, ans
    s0, s1 = ans["accesses"]
    assert s0["definite"] is False and "demanded-bits shrunk constant" in s0["undecided_reasons"], s0
    assert s1["definite"] is True and s1["undecided_reasons"] == [], s1
    assert [x["id"] for x in overflow.lean_definite(ans)] == [s1["id"]], ans

