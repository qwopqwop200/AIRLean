"""Wave 2B regression tests for:
- Bit-exact commutative float canonicalization in `Prove/Dag.lean` & `DagSem.lean` (`Opq.commAB`),
- Disjoint bit-packing (`or`/`add` of `shl`/`zext` -> `concat`) and `bf16` promotion normalization,
- Finite-domain 4-bit / 8-bit `PackedDecode` equivalence & fail-closed `SingleVarOnly` guards.
"""
from __future__ import annotations

import subprocess
from pathlib import Path

import pytest
from conftest import lean_bin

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


def test_commutative_float_opaque_hash_consing():
    """Bit-exact commutative `Opq` ops (`fadd`, `fmul`, `fma`, symmetric `fcmp`) hash-cons to the
    exact same DAG node ID when `(a, b)` are swapped, while non-commutative / unproved ops
    (`fsub`, `fdiv`, `fminmax`, `fpick`, `mmaFma32`, ordered `fcmp .olt`) stay distinct."""
    snippet = """
import AIRLean.Prove.Dag

open AIRLean.Prove AIRLean.Symb AIRLean.IR AIRLean.Sem

#eval do
  let d : Dag := {}
  let (d, a0) := d.inputByte ⟨1, 0, 0⟩
  let (d, a1) := d.inputByte ⟨1, 0, 1⟩
  let (d, a2) := d.inputByte ⟨1, 0, 2⟩
  let (d, a3) := d.inputByte ⟨1, 0, 3⟩
  let (d, b0) := d.inputByte ⟨1, 0, 4⟩
  let (d, b1) := d.inputByte ⟨1, 0, 5⟩
  let (d, b2) := d.inputByte ⟨1, 0, 6⟩
  let (d, b3) := d.inputByte ⟨1, 0, 7⟩
  let (d, c0) := d.inputByte ⟨1, 0, 8⟩
  let (d, x) := d.zext 8 32 a0
  let (d, y) := d.zext 8 32 b0
  let (d, z) := d.zext 8 32 c0
  let _ := (a1, a2, a3, b1, b2, b3)

  -- Commutative ops must share identical node IDs across swapped (x, y)
  let (d, add1) := d.opaque (.fbin .add .float true) x y
  let (d, add2) := d.opaque (.fbin .add .float true) y x
  let (d, addH1) := d.opaque (.fbin .add .half false) x y
  let (d, addH2) := d.opaque (.fbin .add .half false) y x
  let (d, mul1) := d.opaque (.fbin .mul .float true) x y
  let (d, mul2) := d.opaque (.fbin .mul .float true) y x
  let (d, fma1) := d.opaque (.fma .float true) x y z
  let (d, fma2) := d.opaque (.fma .float true) y x z
  let (d, fmaB1) := d.opaque (.fma .bfloat true) x y z
  let (d, fmaB2) := d.opaque (.fma .bfloat true) y x z
  let (d, oeq1) := d.opaque (.fcmp .oeq .float true) x y
  let (d, oeq2) := d.opaque (.fcmp .oeq .float true) y x
  let (d, one1) := d.opaque (.fcmp .one .float true) x y
  let (d, one2) := d.opaque (.fcmp .one .float true) y x
  let (d, ueq1) := d.opaque (.fcmp .ueq .float true) x y
  let (d, ueq2) := d.opaque (.fcmp .ueq .float true) y x
  let (d, une1) := d.opaque (.fcmp .une .float true) x y
  let (d, une2) := d.opaque (.fcmp .une .float true) y x
  let (d, ord1) := d.opaque (.fcmp .ord .float true) x y
  let (d, ord2) := d.opaque (.fcmp .ord .float true) y x
  let (d, uno1) := d.opaque (.fcmp .uno .float true) x y
  let (d, uno2) := d.opaque (.fcmp .uno .float true) y x

  let commOk :=
    add1 == add2 && addH1 == addH2 && mul1 == mul2 &&
    fma1 == fma2 && fmaB1 == fmaB2 &&
    oeq1 == oeq2 && one1 == one2 && ueq1 == ueq2 &&
    une1 == une2 && ord1 == ord2 && uno1 == uno2

  -- Non-commutative / unproved ops must NOT merge swapped operands
  let (d, sub1) := d.opaque (.fbin .sub .float true) x y
  let (d, sub2) := d.opaque (.fbin .sub .float true) y x
  let (d, div1) := d.opaque (.fbin .div .float true) x y
  let (d, div2) := d.opaque (.fbin .div .float true) y x
  let (d, mm1) := d.opaque (.fminmax true .float true) x y
  let (d, mm2) := d.opaque (.fminmax true .float true) y x
  let (d, pk1) := d.opaque (.fpick true true .float) x y
  let (d, pk2) := d.opaque (.fpick true true .float) y x
  let (d, mma1) := d.opaque (.mmaFma32 true) x y z
  let (d, mma2) := d.opaque (.mmaFma32 true) y x z
  let (d, olt1) := d.opaque (.fcmp .olt .float true) x y
  let (d, olt2) := d.opaque (.fcmp .olt .float true) y x

  let nonCommOk :=
    sub1 != sub2 && div1 != div2 && mm1 != mm2 &&
    pk1 != pk2 && mma1 != mma2 && olt1 != olt2

  IO.println s!"RESULT:{commOk},{nonCommOk},{d.wfB}"
"""
    out = _run_lean_stdin(snippet)
    assert "RESULT:true,true,true" in out, out


def test_disjoint_bit_packing_concat_and_extract_roundtrip():
    """`(zext hi <<< 16) | zext lo` and `(zext hi <<< 16) + zext lo` (in either operand order)
    normalize to `concat 16 32 hi lo` and round-trip through `extract` to exact `hi` and `lo`;
    4-bit nibble packing into 8 bits does the same."""
    snippet = """
import AIRLean.Prove.Dag

open AIRLean.Prove AIRLean.Symb

#eval do
  let d : Dag := {}
  let (d, b0) := d.inputByte ⟨1, 0, 0⟩
  let (d, b1) := d.inputByte ⟨1, 0, 1⟩
  let (d, b2) := d.inputByte ⟨1, 0, 2⟩
  let (d, b3) := d.inputByte ⟨1, 0, 3⟩
  let (d, lo) := d.concat 8 16 b1 b0
  let (d, hi) := d.concat 8 16 b3 b2

  let (d, zhi) := d.zext 16 32 hi
  let (d, zlo) := d.zext 16 32 lo
  let (d, shHi) := d.bin .shl 32 zhi (.imm 16)

  -- Direct concat reference
  let (d, refCat) := d.concat 16 32 hi lo

  -- OR and ADD in both operand orders must all normalize to the exact same concat node
  let (d, or1) := d.bin .or 32 shHi zlo
  let (d, or2) := d.bin .or 32 zlo shHi
  let (d, add1) := d.bin .add 32 shHi zlo
  let (d, add2) := d.bin .add 32 zlo shHi

  let sameCat := or1 == refCat && or2 == refCat && add1 == refCat && add2 == refCat

  -- Extracting high and low 16-bit halves must cancel back to exact hi and lo
  let (d, uHiOr) := d.extract 32 16 16 or1
  let (d, uLoOr) := d.extract 32 0 16 or1
  let (d, uHiAdd) := d.extract 32 16 16 add2
  let (d, uLoAdd) := d.extract 32 0 16 add2
  let roundtrip16 := uHiOr == hi && uLoOr == lo && uHiAdd == hi && uLoAdd == lo

  -- 4-bit nibble packing: (zext 4 8 hiNib <<< 4) | zext 4 8 loNib -> concat 4 8 hiNib loNib
  let (d, loNib) := d.extract 8 0 4 b0
  let (d, hiNib) := d.extract 8 0 4 b1
  let (d, zHiNib) := d.zext 4 8 hiNib
  let (d, zLoNib) := d.zext 4 8 loNib
  let (d, shNib) := d.bin .shl 8 zHiNib (.imm 4)
  let (d, packNib) := d.bin .or 8 shNib zLoNib
  let (d, refNib) := d.concat 4 8 hiNib loNib
  let (d, extHiNib) := d.extract 8 4 4 packNib
  let (d, extLoNib) := d.extract 8 0 4 packNib
  let roundtrip4 := packNib == refNib && extHiNib == hiNib && extLoNib == loNib

  IO.println s!"RESULT:{sameCat},{roundtrip16},{roundtrip4},{d.wfB}"
"""
    out = _run_lean_stdin(snippet)
    assert "RESULT:true,true,true,true" in out, out


def test_bf16_promotion_extract_and_mask_simplification():
    """`bf16` promotion `(zext 16 32 x <<< 16)` simplifies upper/lower 16-bit extracts directly to
    `x` / `.imm 0`, absorbs covering masks (`0xFFFF0000`) in either operand order, and leaves
    non-covering masks (`0x7FFF0000`) intact."""
    snippet = """
import AIRLean.Prove.Dag

open AIRLean.Prove AIRLean.Symb

#eval do
  let d : Dag := {}
  let (d, b0) := d.inputByte ⟨1, 0, 0⟩
  let (d, b1) := d.inputByte ⟨1, 0, 1⟩
  let (d, x) := d.concat 8 16 b1 b0

  let (d, zx) := d.zext 16 32 x
  let (d, bf32) := d.bin .shl 32 zx (.imm 16)

  -- Extract upper 16 bits -> exact x; lower 16 bits -> Arg.imm 0
  let (d, hi16) := d.extract 32 16 16 bf32
  let (d, lo16) := d.extract 32 0 16 bf32
  let extractOk := hi16 == x && lo16 == Arg.imm 0

  -- Covering mask 0xFFFF0000 absorbed in both operand orders
  let (d, m1) := d.bin .and 32 bf32 (.imm 0xFFFF0000)
  let (d, m2) := d.bin .and 32 (.imm 0xFFFF0000) bf32
  let (d, m3) := d.bin .and 32 bf32 (.imm 0xFFFF1234)
  let maskAbsorbOk := m1 == bf32 && m2 == bf32 && m3 == bf32

  -- Non-covering mask 0x7FFF0000 (clears sign bit) must NOT be dropped
  let (d, mNeg) := d.bin .and 32 bf32 (.imm 0x7FFF0000)
  let nonCoverPreserved := mNeg != bf32

  IO.println s!"RESULT:{extractOk},{maskAbsorbOk},{nonCoverPreserved},{d.wfB}"
"""
    out = _run_lean_stdin(snippet)
    assert "RESULT:true,true,true,true" in out, out


def test_packed_decode_int4_and_fp8_equivalence():
    """`PackedDecode.tablesEq4` proves two distinct INT4 sign-extension implementations
    (`(zext x <<< 28) >>a 28` vs `(zext x ^^^ 8) - 8`) equivalent without SAT, matches
    `int4SignedTable 32`, proves 8-bit INT8 decoders via `tablesEq8`, checks FP4/FP8 tables,
    and fails closed on wider/multi-var/opaque inputs."""
    snippet = """
import AIRLean.Prove.PackedDecode

open AIRLean.Prove AIRLean.Prove.PackedDecode AIRLean.Symb AIRLean.Sem

#eval do
  -- Build a DAG with a 4-bit input var at node 0
  let d : Dag := { nodes := #[{ op := .var, w := 4 }] }
  let x : Arg := .node 0

  -- Impl 1: shift-left by 28, arithmetic shift-right by 28
  let (d, zx1) := d.zext 4 32 x
  let (d, shl1) := d.bin .shl 32 zx1 (.imm 28)
  let (d, implShift) := d.bin .ashr 32 shl1 (.imm 28)

  -- Impl 2: (zext 4 32 x ^^^ 8) - 8
  let (d, zx2) := d.zext 4 32 x
  let (d, xored) := d.bin .xor 32 zx2 (.imm 8)
  let (d, implXorSub) := d.bin .sub 32 xored (.imm 8)

  -- Impl 3: direct sext 4 32 x
  let (d, implSext) := d.sext 4 32 x

  -- Broken impl: wrong bias 7 instead of 8
  let (d, badXor) := d.bin .xor 32 zx2 (.imm 7)
  let (d, implBad) := d.bin .sub 32 badXor (.imm 7)

  let eqInt4 :=
    tablesEq4 d 0 implShift implXorSub 32 &&
    tablesEq4 d 0 implShift implSext 32 &&
    matchesTable d 0 implShift 4 32 (int4SignedTable 32) &&
    matchesTable d 0 implXorSub 4 32 (int4SignedTable 32) &&
    !tablesEq4 d 0 implShift implBad 32

  -- Fail-closed checks:
  -- (a) 2-variable expression must fail SingleVarOnly / tablesEq4
  let (d, otherByte) := d.inputByte ⟨1, 0, 0⟩
  let (d, other32) := d.zext 8 32 otherByte
  let (d, twoVar) := d.bin .add 32 implShift other32
  let rejectTwoVar := !SingleVarOnly d 0 4 twoVar && !tablesEq4 d 0 twoVar twoVar 32

  -- (b) opaque node must fail SingleVarOnly / tablesEq4
  let (d, opqArg) := d.opaque (.fbin .add .float true) implShift implShift
  let rejectOpq := !SingleVarOnly d 0 4 opqArg && !tablesEq4 d 0 opqArg opqArg 32

  -- (c) 8-bit input var must be rejected by tablesEq4 (inW = 4 < var.w = 8)
  let (d, b8) := d.inputByte ⟨1, 0, 1⟩
  let b8Idx := match b8 with | .node i => i | .imm _ => 999
  let (d, z8) := d.zext 8 32 b8
  let rejectWiderVar := !SingleVarOnly d b8Idx 4 z8 && !tablesEq4 d b8Idx z8 z8 32

  -- (d) 8-bit INT8 sign-extension equivalence via tablesEq8
  let (d, shl8) := d.bin .shl 32 z8 (.imm 24)
  let (d, int8Shift) := d.bin .ashr 32 shl8 (.imm 24)
  let (d, xor8) := d.bin .xor 32 z8 (.imm 128)
  let (d, int8XorSub) := d.bin .sub 32 xor8 (.imm 128)
  let eqInt8 := tablesEq8 d b8Idx int8Shift int8XorSub 32

  -- Reference table sanity against Sem.PackedFloat
  let refTablesOk :=
    fp4E2M1F32Table.size == 16 &&
    fp4E2M1F32Table[0]! == 0x00000000 &&
    fp4E2M1F32Table[2]! == 0x3f800000 &&
    fp4E2M1F32Table[15]! == 0xc0c00000 &&
    fp8E4M3F32Table.size == 256 &&
    fp8E4M3F32Table[0x7f]! == PackedFloat.qnan32.toNat &&
    fp8E5M2F32Table.size == 256 &&
    fp8E5M2F32Table[0x7c]! == 0x7f800000

  IO.println s!"RESULT:{eqInt4},{rejectTwoVar},{rejectOpq},{rejectWiderVar},{eqInt8},{refTablesOk}"
"""
    out = _run_lean_stdin(snippet)
    assert "RESULT:true,true,true,true,true,true" in out, out
