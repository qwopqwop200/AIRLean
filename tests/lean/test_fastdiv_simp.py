"""Tests for inverse Granlund-Montgomery reciprocal-division recovery (`Prove/FastDivmod.lean`)
and pre-bit-blasting canonicalization in `Symb/Simp.lean` (`nocomp-13`).
"""

from __future__ import annotations

import subprocess
import sys
from pathlib import Path

import pytest
from conftest import lean_bin

from airlean.checks import prove

LEAN_DIR = Path(__file__).resolve().parents[2] / "lean"

pytestmark = pytest.mark.lean


def _run_lean_stdin(snippet: str) -> str:
    lean_bin("AIRLean")
    r = subprocess.run(
        ["lake", "env", "lean", "--stdin"],
        input=snippet,
        cwd=LEAN_DIR,
        capture_output=True,
        text=True,
        timeout=300,
    )
    assert r.returncode == 0, r.stdout + "\n" + r.stderr
    return r.stdout


def _write(tmp_path: Path, name: str, text: str) -> Path:
    p = tmp_path / name
    p.write_text(text)
    return p


DIV10_LL = """
define void @div10(i32 addrspace(1)* %a, i32 addrspace(1)* %out) {
entry:
  %v = load i32, i32 addrspace(1)* %a, align 4
  %q = udiv i32 %v, 10
  store i32 %q, i32 addrspace(1)* %out, align 4
  ret void
}

!air.kernel = !{!0}
!0 = !{void (i32 addrspace(1)*, i32 addrspace(1)*)* @div10, !1, !2}
!1 = !{}
!2 = !{!3, !4}
!3 = !{i32 0, !"air.buffer", !"air.location_index", i32 0, i32 1, !"air.read", !"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4}
!4 = !{i32 1, !"air.buffer", !"air.location_index", i32 1, i32 1, !"air.write", !"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4}
"""

FASTDIV10_LL = """
define void @div10(i32 addrspace(1)* %a, i32 addrspace(1)* %out) {
entry:
  %v = load i32, i32 addrspace(1)* %a, align 4
  %w = zext i32 %v to i64
  %p = mul nuw i64 %w, 3435973837
  %s = lshr i64 %p, 35
  %q = trunc i64 %s to i32
  store i32 %q, i32 addrspace(1)* %out, align 4
  ret void
}

!air.kernel = !{!0}
!0 = !{void (i32 addrspace(1)*, i32 addrspace(1)*)* @div10, !1, !2}
!1 = !{}
!2 = !{!3, !4}
!3 = !{i32 0, !"air.buffer", !"air.location_index", i32 0, i32 1, !"air.read", !"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4}
!4 = !{i32 1, !"air.buffer", !"air.location_index", i32 1, i32 1, !"air.write", !"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4}
"""

DIV7_LL = """
define void @div7(i32 addrspace(1)* %a, i32 addrspace(1)* %out) {
entry:
  %v = load i32, i32 addrspace(1)* %a, align 4
  %q = udiv i32 %v, 7
  store i32 %q, i32 addrspace(1)* %out, align 4
  ret void
}

!air.kernel = !{!0}
!0 = !{void (i32 addrspace(1)*, i32 addrspace(1)*)* @div7, !1, !2}
!1 = !{}
!2 = !{!3, !4}
!3 = !{i32 0, !"air.buffer", !"air.location_index", i32 0, i32 1, !"air.read", !"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4}
!4 = !{i32 1, !"air.buffer", !"air.location_index", i32 1, i32 1, !"air.write", !"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4}
"""

FASTDIV7_ADD_LL = """
define void @div7(i32 addrspace(1)* %a, i32 addrspace(1)* %out) {
entry:
  %v = load i32, i32 addrspace(1)* %a, align 4
  %w = zext i32 %v to i64
  %p = mul nuw nsw i64 %w, 613566757
  %s0 = lshr i64 %p, 32
  %q0 = trunc i64 %s0 to i32
  %diff = sub i32 %v, %q0
  %half = lshr i32 %diff, 1
  %sum = add nuw i32 %half, %q0
  %q = lshr i32 %sum, 2
  store i32 %q, i32 addrspace(1)* %out, align 4
  ret void
}

!air.kernel = !{!0}
!0 = !{void (i32 addrspace(1)*, i32 addrspace(1)*)* @div7, !1, !2}
!1 = !{}
!2 = !{!3, !4}
!3 = !{i32 0, !"air.buffer", !"air.location_index", i32 0, i32 1, !"air.read", !"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4}
!4 = !{i32 1, !"air.buffer", !"air.location_index", i32 1, i32 1, !"air.write", !"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4}
"""

FASTDIV7_BOGUS_LL = """
define void @div7(i32 addrspace(1)* %a, i32 addrspace(1)* %out) {
entry:
  %v = load i32, i32 addrspace(1)* %a, align 4
  %w = zext i32 %v to i64
  %p = mul nuw i64 %w, 2454267027
  %s = lshr i64 %p, 34
  %q = trunc i64 %s to i32
  store i32 %q, i32 addrspace(1)* %out, align 4
  ret void
}

!air.kernel = !{!0}
!0 = !{void (i32 addrspace(1)*, i32 addrspace(1)*)* @div7, !1, !2}
!1 = !{}
!2 = !{!3, !4}
!3 = !{i32 0, !"air.buffer", !"air.location_index", i32 0, i32 1, !"air.read", !"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4}
!4 = !{i32 1, !"air.buffer", !"air.location_index", i32 1, i32 1, !"air.write", !"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4}
"""

DIV10_BASE_METAL = """
#include <metal_stdlib>
using namespace metal;

kernel void div10_k(
    device const uint* a [[buffer(0)]],
    device uint* out [[buffer(1)]],
    uint gid [[thread_position_in_grid]]) {
  out[gid] = a[gid] / 10u;
}
"""

DIV10_FAST_METAL = """
#include <metal_stdlib>
using namespace metal;

kernel void div10_fast(
    device const uint* a [[buffer(0)]],
    device uint* out [[buffer(1)]],
    uint gid [[thread_position_in_grid]]) {
  out[gid] = (uint)(((ulong)a[gid] * 0xcccccccdULL) >> 35);
}

kernel void div10_mulhi(
    device const uint* a [[buffer(0)]],
    device uint* out [[buffer(1)]],
    uint gid [[thread_position_in_grid]]) {
  out[gid] = mulhi(a[gid], 0xcccccccdU) >> 3;
}
"""

DIV7_BASE_METAL = """
#include <metal_stdlib>
using namespace metal;

kernel void div7_k(
    device const uint* a [[buffer(0)]],
    device uint* out [[buffer(1)]],
    uint gid [[thread_position_in_grid]]) {
  out[gid] = a[gid] / 7u;
}
"""

DIV7_CAND_METAL = """
#include <metal_stdlib>
using namespace metal;

kernel void div7_addshift(
    device const uint* a [[buffer(0)]],
    device uint* out [[buffer(1)]],
    uint gid [[thread_position_in_grid]]) {
  uint x = a[gid];
  uint q0 = (uint)(((ulong)x * 0x24924925ULL) >> 32);
  out[gid] = (q0 + ((x - q0) >> 1)) >> 2;
}

kernel void div7_bogus(
    device const uint* a [[buffer(0)]],
    device uint* out [[buffer(1)]],
    uint gid [[thread_position_in_grid]]) {
  out[gid] = (uint)(((ulong)a[gid] * 2454267027ULL) >> 34);
}
"""


def test_fastdiv_inverse_recovery_and_simp_canonicalization():
    """Verify `candidateDivisor32`, `recoverUnsignedDiv32`, `recoverUnsignedDiv32Add`,
    `fastSDivBV32CheckB` / `recoverSignedDiv32`, and pre-bit-blasting `Symb.Prog.simp`
    canonicalization (reducing valid reciprocal-division equivalences directly to `.imm 1`
    while refusing bogus multipliers)."""
    snippet = """
import AIRLean.Prove.FastDivmod
import AIRLean.Symb.Simp

open AIRLean.Prove.FastDivmod AIRLean.Symb

private def signedSamples : List Nat :=
  [ 0, 1, 2, 3, 6, 7, 9, 10, 11, 12, 100, 0x7FFFFFFE, 0x7FFFFFFF
  , 0x80000000, 0x80000001, 0xFFFFFFF5, 0xFFFFFFF6, 0xFFFFFFF9, 0xFFFFFFFD, 0xFFFFFFFF ]

private def validSigned : List (Nat × Nat × Nat) :=
  [ (3,  0x55555556, 0)
  , (5,  0x66666667, 1)
  , (6,  0x2AAAAAAB, 0)
  , (7,  2454267027, 2)
  , (9,  0x38E38E39, 1)
  , (10, 0x66666667, 2)
  , (12, 0x2AAAAAAB, 1)
  ]

private def checkRecovery : Bool :=
  recoverUnsignedDiv32 0xCCCCCCCD 3 == some 10 &&
  recoverUnsignedDiv32 0xAAAAAAAB 1 == some 3 &&
  recoverUnsignedDiv32 0xCCCCCCCD 2 == some 5 &&
  recoverUnsignedDiv32 67108864 0 == some 64 &&
  recoverUnsignedDiv32 6700417 0 == some 641 &&
  recoverUnsignedDiv32 2454267027 2 == none &&
  recoverUnsignedDiv32 0xCCCCCCCC 3 == none &&
  recoverUnsignedDiv32 0 0 == none &&
  recoverUnsignedDiv32 1 0 == none &&
  recoverUnsignedDiv32Add 0x24924925 3 == some 7 &&
  recoverUnsignedDiv32Add 0x24924924 3 == none &&
  validSigned.all (fun (d, m, s) =>
    recoverSignedDiv32 m s == some d &&
    fastSDivBV32CheckB d m s &&
    signedSamples.all fun xv =>
      let x := BitVec.ofNat 32 xv
      fastSDivBV32 m s x == x.smtSDiv (BitVec.ofNat 32 d)) &&
  recoverSignedDiv32 0x66666666 2 == none &&
  recoverSignedDiv32 (2 ^ 31) 0 == none

private def progDiv10 : Prog := {
  nodes := #[
    { op := .var, w := 32 },
    { op := .udiv, w := 32, a := .node 0, b := .imm 10 },
    { op := .zext, w := 64, aw := 32, a := .node 0 },
    { op := .mul, w := 64, a := .node 2, b := .imm 0xCCCCCCCD },
    { op := .lshr, w := 64, a := .node 3, b := .imm 35 },
    { op := .extract 0, w := 32, aw := 64, a := .node 4 },
    { op := .eq, w := 1, aw := 32, a := .node 1, b := .node 5 }
  ],
  goal := .node 6
}

private def progDiv10Chained : Prog := {
  nodes := #[
    { op := .var, w := 32 },
    { op := .udiv, w := 32, a := .node 0, b := .imm 10 },
    { op := .zext, w := 64, aw := 32, a := .node 0 },
    { op := .mul, w := 64, a := .node 2, b := .imm 0xCCCCCCCD },
    { op := .lshr, w := 64, a := .node 3, b := .imm 32 },
    { op := .lshr, w := 64, a := .node 4, b := .imm 3 },
    { op := .extract 0, w := 32, aw := 64, a := .node 5 },
    { op := .eq, w := 1, aw := 32, a := .node 1, b := .node 6 }
  ],
  goal := .node 7
}

private def progDiv10MulHi : Prog := {
  nodes := #[
    { op := .var, w := 32 },
    { op := .udiv, w := 32, a := .node 0, b := .imm 10 },
    { op := .zext, w := 64, aw := 32, a := .node 0 },
    { op := .mul, w := 64, a := .node 2, b := .imm 0xCCCCCCCD },
    { op := .extract 32, w := 32, aw := 64, a := .node 3 },
    { op := .lshr, w := 32, a := .node 4, b := .imm 3 },
    { op := .eq, w := 1, aw := 32, a := .node 1, b := .node 5 }
  ],
  goal := .node 6
}

private def progDiv7Add : Prog := {
  nodes := #[
    { op := .var, w := 32 },
    { op := .udiv, w := 32, a := .node 0, b := .imm 7 },
    { op := .zext, w := 64, aw := 32, a := .node 0 },
    { op := .mul, w := 64, a := .node 2, b := .imm 0x24924925 },
    { op := .lshr, w := 64, a := .node 3, b := .imm 32 },
    { op := .extract 0, w := 32, aw := 64, a := .node 4 },
    { op := .sub, w := 32, a := .node 0, b := .node 5 },
    { op := .lshr, w := 32, a := .node 6, b := .imm 1 },
    { op := .add, w := 32, a := .node 7, b := .node 5 },
    { op := .lshr, w := 32, a := .node 8, b := .imm 2 },
    { op := .eq, w := 1, aw := 32, a := .node 1, b := .node 9 }
  ],
  goal := .node 10
}

private def progDiv64Pow2 : Prog := {
  nodes := #[
    { op := .var, w := 32 },
    { op := .udiv, w := 32, a := .node 0, b := .imm 64 },
    { op := .zext, w := 64, aw := 32, a := .node 0 },
    { op := .mul, w := 64, a := .node 2, b := .imm 67108864 },
    { op := .lshr, w := 64, a := .node 3, b := .imm 32 },
    { op := .extract 0, w := 32, aw := 64, a := .node 4 },
    { op := .eq, w := 1, aw := 32, a := .node 1, b := .node 5 }
  ],
  goal := .node 6
}

private def progBogusDiv7 : Prog := {
  nodes := #[
    { op := .var, w := 32 },
    { op := .udiv, w := 32, a := .node 0, b := .imm 7 },
    { op := .zext, w := 64, aw := 32, a := .node 0 },
    { op := .mul, w := 64, a := .node 2, b := .imm 2454267027 },
    { op := .lshr, w := 64, a := .node 3, b := .imm 34 },
    { op := .extract 0, w := 32, aw := 64, a := .node 4 },
    { op := .eq, w := 1, aw := 32, a := .node 1, b := .node 5 }
  ],
  goal := .node 6
}

private def checkSimp : Bool :=
  progDiv10.goal.rep progDiv10.simp.reps == .imm 1 &&
  progDiv10Chained.goal.rep progDiv10Chained.simp.reps == .imm 1 &&
  progDiv10MulHi.goal.rep progDiv10MulHi.simp.reps == .imm 1 &&
  progDiv7Add.goal.rep progDiv7Add.simp.reps == .imm 1 &&
  progDiv64Pow2.goal.rep progDiv64Pow2.simp.reps == .imm 1 &&
  progBogusDiv7.goal.rep progBogusDiv7.simp.reps != .imm 1

#eval (checkRecovery, checkSimp)
"""
    out = _run_lean_stdin(snippet)
    assert "(true, true)" in out, out


def test_prove_equiv_air_div10_and_div7_fastdiv(tmp_path: Path):
    """End-to-end `proveCheck --equiv` on AIR `.ll` kernels: `a[gid] / 10u` vs
    `(uint)(((ulong)a[gid] * 0xcccccccdULL) >> 35)`, `a[gid] / 7u` vs 33-bit add-shift,
    and refutation of the buggy naive `d = 7` multiplier."""
    prove.require()

    ll_div10 = _write(tmp_path, "div10.ll", DIV10_LL)
    ll_fast10 = _write(tmp_path, "fastdiv10.ll", FASTDIV10_LL)
    spec10 = prove.SpecBuilder("div10").grid(1).threadgroup(1).buf("a", 0, "u32", 1).buf("out", 1, "u32", 1)
    r10 = spec10.prove_equiv(ll_div10, ll_fast10, use_cache=False)
    assert r10["status"] == "proved", r10

    ll_div7 = _write(tmp_path, "div7.ll", DIV7_LL)
    ll_fast7 = _write(tmp_path, "fastdiv7_add.ll", FASTDIV7_ADD_LL)
    ll_bogus7 = _write(tmp_path, "fastdiv7_bogus.ll", FASTDIV7_BOGUS_LL)
    spec7 = prove.SpecBuilder("div7").grid(1).threadgroup(1).buf("a", 0, "u32", 1).buf("out", 1, "u32", 1)
    r7 = spec7.prove_equiv(ll_div7, ll_fast7, use_cache=False)
    assert r7["status"] == "proved", r7

    r7_bad = spec7.prove_equiv(ll_div7, ll_bogus7, use_cache=False)
    assert r7_bad["status"] == "refuted", r7_bad
    assert r7_bad["counterexample"]["kind"] == "equiv-mismatch", r7_bad


@pytest.mark.skipif(sys.platform != "darwin", reason="Metal compiler requires macOS")
def test_prove_equiv_metal_fastdiv_pairs(tmp_path: Path):
    """Real Metal-compiled kernels: `a[gid] / 10u` vs Granlund-Montgomery multiply-shift
    and `mulhi`, plus `a[gid] / 7u` vs 33-bit add-shift (proved) and buggy naive `d = 7`
    (refuted)."""
    prove.require()

    src10_base = _write(tmp_path, "div10_base.metal", DIV10_BASE_METAL)
    src10_fast = _write(tmp_path, "div10_fast.metal", DIV10_FAST_METAL)
    spec10 = prove.SpecBuilder("div10_k").grid(4).threadgroup(4).buf("a", 0, "u32", 4).buf("out", 1, "u32", 4)

    r_fast = spec10.prove_equiv(src10_base, src10_fast, kernel2="div10_fast", use_cache=False)
    assert r_fast["status"] == "proved", r_fast

    r_mulhi = spec10.prove_equiv(src10_base, src10_fast, kernel2="div10_mulhi", use_cache=False)
    assert r_mulhi["status"] == "proved", r_mulhi

    src7_base = _write(tmp_path, "div7_base.metal", DIV7_BASE_METAL)
    src7_cand = _write(tmp_path, "div7_cand.metal", DIV7_CAND_METAL)
    spec7 = prove.SpecBuilder("div7_k").grid(4).threadgroup(4).buf("a", 0, "u32", 4).buf("out", 1, "u32", 4)

    r_add7 = spec7.prove_equiv(src7_base, src7_cand, kernel2="div7_addshift", use_cache=False)
    assert r_add7["status"] == "proved", r_add7

    r_bad7 = spec7.prove_equiv(src7_base, src7_cand, kernel2="div7_bogus", use_cache=False)
    assert r_bad7["status"] == "refuted", r_bad7
    assert r_bad7["counterexample"]["kind"] == "equiv-mismatch", r_bad7
