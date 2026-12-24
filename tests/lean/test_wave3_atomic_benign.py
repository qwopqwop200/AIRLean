"""Wave 3D regression tests for:
- Element-wise exact `BitVec` atomic reduction cells (`Prove/AtomicCell.lean`, Item 3.1),
- Symbolic same-value write-write tolerance (`Prove/BenignWrite.lean`, Item 3.2).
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


def test_atomic_cell_all_ops_perm_invariance_32_and_64():
    """All 8 `AtomicRedOp`s (add/and/or/xor/umin/umax/smin/smax) evaluate identically under
    original, reversed, and shuffled contribution orders at both 32-bit and 64-bit widths,
    including signed negative boundary values (`INT_MIN`, `INT_MAX`, `-1`), inactive guards,
    symbolic guards, and identity elements at widths 0, 32, and 64."""
    snippet = """
import AIRLean.Prove.AtomicCell

open AIRLean.Prove AIRLean.Symb AIRLean.Sem.Group

private def allOps : List AtomicRedOp :=
  [.add, .and, .or, .xor, .umin, .umax, .smin, .smax]

private def checkWidth32 : Bool := Id.run do
  let d : Dag := {}
  let (d, b0) := d.inputByte ⟨1, 0, 0⟩
  let (d, b1) := d.inputByte ⟨1, 0, 1⟩
  let (d, b2) := d.inputByte ⟨1, 0, 2⟩
  let (d, b3) := d.inputByte ⟨1, 0, 3⟩
  let (d, gByte) := d.inputByte ⟨1, 0, 4⟩
  let (d, w01) := d.concat 8 16 b1 b0
  let (d, w23) := d.concat 8 16 b3 b2
  let (d, symVal) := d.concat 16 32 w23 w01
  let (d, symGuard) := d.cmp .ult 8 gByte (.imm 128)
  -- Mix signed negative edge cases, INT32_MIN, INT32_MAX, -1, inactive guard, and symbolic contrib
  let c0 : AtomicContrib := { cond := .imm 1, val := .imm 0x80000000 }  -- INT32_MIN (-2^31)
  let c1 : AtomicContrib := { cond := .imm 1, val := .imm 0x7FFFFFFF }  -- INT32_MAX (2^31 - 1)
  let c2 : AtomicContrib := { cond := .imm 1, val := .imm 0xFFFFFFFF }  -- -1 / UINT32_MAX
  let c3 : AtomicContrib := { cond := .imm 0, val := .imm 0x12345678 }  -- disabled contrib
  let c4 : AtomicContrib := { cond := symGuard, val := symVal }         -- symbolic contrib
  let orig := [c0, c1, c2, c3, c4]
  let rev := orig.reverse
  let shuf := [c2, c4, c0, c3, c1]

  let mut ok := true
  for op in allOps do
    let base : Arg := .imm 0xFFFFFFFE  -- -2 signed / 2^32 - 2 unsigned
    let (d1, rOrig) := evalReducedCell d { width := 32, op, base, contribs := orig }
    let (d2, rRev) := evalReducedCell d1 { width := 32, op, base, contribs := rev }
    let (d3, rShuf) := evalReducedCell d2 { width := 32, op, base, contribs := shuf }
    if !d3.wfB then ok := false
    for (v3, g) in ([(0x80, 10), (0x00, 200), (0xFF, 42), (0x7F, 127)] : List (UInt8 × UInt8)) do
      let m0 : Loc → UInt8 := fun l =>
        if l == ⟨1, 0, 0⟩ then 0x05
        else if l == ⟨1, 0, 1⟩ then 0x00
        else if l == ⟨1, 0, 2⟩ then 0x00
        else if l == ⟨1, 0, 3⟩ then v3
        else if l == ⟨1, 0, 4⟩ then g
        else 0
      let V := d3.evalV m0 m0
      let vo := rOrig.val V 32
      let vr := rRev.val V 32
      let vs := rShuf.val V 32
      let vRef := foldRed op (base.val V 32) (evalContribs V 32 orig)
      if vo != vr || vo != vs || vo != vRef then ok := false
  return ok

private def checkWidth64 : Bool := Id.run do
  let d : Dag := {}
  let (d, b0) := d.inputByte ⟨1, 0, 0⟩
  let (d, b7) := d.inputByte ⟨1, 0, 7⟩
  let (d, gByte) := d.inputByte ⟨1, 0, 8⟩
  let (d, z0) := d.zext 8 64 b0
  let (d, z7) := d.zext 8 64 b7
  let (d, hi) := d.bin .shl 64 z7 (.imm 56)
  let (d, symVal) := d.bin .or 64 hi z0
  let (d, symGuard) := d.cmp .ult 8 gByte (.imm 64)
  let c0 : AtomicContrib := { cond := .imm 1, val := .imm 0x8000000000000000 } -- INT64_MIN
  let c1 : AtomicContrib := { cond := .imm 1, val := .imm 0x7FFFFFFFFFFFFFFF } -- INT64_MAX
  let c2 : AtomicContrib := { cond := .imm 1, val := .imm 0xFFFFFFFFFFFFFFFF } -- -1 / UINT64_MAX
  let c3 : AtomicContrib := { cond := .imm 0, val := .imm 0xDEADBEEFCAFEBABE } -- disabled
  let c4 : AtomicContrib := { cond := symGuard, val := symVal }
  let orig := [c0, c1, c2, c3, c4]
  let rev := orig.reverse
  let shuf := [c4, c1, c3, c2, c0]

  let mut ok := true
  for op in allOps do
    let base : Arg := .imm 0xFFFFFFFFFFFFFFFB  -- -5 signed
    let (d1, rOrig) := evalReducedCell d { width := 64, op, base, contribs := orig }
    let (d2, rRev) := evalReducedCell d1 { width := 64, op, base, contribs := rev }
    let (d3, rShuf) := evalReducedCell d2 { width := 64, op, base, contribs := shuf }
    if !d3.wfB then ok := false
    for (v7, g) in ([(0x80, 1), (0x7F, 100), (0xFF, 63), (0x00, 0)] : List (UInt8 × UInt8)) do
      let m0 : Loc → UInt8 := fun l =>
        if l == ⟨1, 0, 0⟩ then 0x07
        else if l == ⟨1, 0, 7⟩ then v7
        else if l == ⟨1, 0, 8⟩ then g
        else 0
      let V := d3.evalV m0 m0
      let vo := rOrig.val V 64
      let vr := rRev.val V 64
      let vs := rShuf.val V 64
      let vRef := foldRed op (base.val V 64) (evalContribs V 64 orig)
      if vo != vr || vo != vs || vo != vRef then ok := false
  return ok

private def checkSignedUnsignedAndIdent : Bool := Id.run do
  -- Signed vs unsigned distinction at 32-bit and 64-bit
  let neg1_32 : BitVec 32 := BitVec.ofNat 32 0xFFFFFFFF
  let pos1_32 : BitVec 32 := BitVec.ofNat 32 1
  let imin_32 : BitVec 32 := BitVec.ofNat 32 0x80000000
  let imax_32 : BitVec 32 := BitVec.ofNat 32 0x7FFFFFFF
  let neg1_64 : BitVec 64 := BitVec.ofNat 64 0xFFFFFFFFFFFFFFFF
  let pos1_64 : BitVec 64 := BitVec.ofNat 64 1
  let imin_64 : BitVec 64 := BitVec.ofNat 64 0x8000000000000000
  let imax_64 : BitVec 64 := BitVec.ofNat 64 0x7FFFFFFFFFFFFFFF

  let signOk :=
    AtomicRedOp.smin.eval neg1_32 pos1_32 == neg1_32 &&
    AtomicRedOp.umin.eval neg1_32 pos1_32 == pos1_32 &&
    AtomicRedOp.smax.eval imin_32 imax_32 == imax_32 &&
    AtomicRedOp.umax.eval imin_32 imax_32 == imin_32 &&
    AtomicRedOp.smin.eval neg1_64 pos1_64 == neg1_64 &&
    AtomicRedOp.umin.eval neg1_64 pos1_64 == pos1_64 &&
    AtomicRedOp.smax.eval imin_64 imax_64 == imax_64 &&
    AtomicRedOp.umax.eval imin_64 imax_64 == imin_64

  -- Two-sided identity check at widths 0, 32, and 64
  let mut idOk := true
  for op in allOps do
    let z0 : BitVec 0 := 0#0
    if op.eval (AtomicRedOp.ident 0 op) z0 != z0 || op.eval z0 (AtomicRedOp.ident 0 op) != z0 then
      idOk := false
    for x in [0#32, pos1_32, neg1_32, imin_32, imax_32] do
      if op.eval (AtomicRedOp.ident 32 op) x != x || op.eval x (AtomicRedOp.ident 32 op) != x then
        idOk := false
    for x in [0#64, pos1_64, neg1_64, imin_64, imax_64] do
      if op.eval (AtomicRedOp.ident 64 op) x != x || op.eval x (AtomicRedOp.ident 64 op) != x then
        idOk := false
  return signOk && idOk

#eval IO.println s!"RESULT:{checkWidth32},{checkWidth64},{checkSignedUnsignedAndIdent}"
"""
    out = _run_lean_stdin(snippet)
    assert "RESULT:true,true,true" in out, out


def test_benign_write_obl_fast_path_and_implication():
    """`benignWriteObl` short-circuits to `.imm 1` with 0 new DAG nodes when `v1 == v2`, and
    otherwise constructs the exact implication `(wc1 ∧ wc2) → (v1 =₈ v2)`."""
    snippet = """
import AIRLean.Prove.BenignWrite

open AIRLean.Prove AIRLean.Symb AIRLean.Sem.Group

#eval do
  let d : Dag := {}
  let (d, g1Byte) := d.inputByte ⟨1, 0, 0⟩
  let (d, g2Byte) := d.inputByte ⟨1, 0, 1⟩
  let (d, v1) := d.inputByte ⟨1, 0, 2⟩
  let (d, v2) := d.inputByte ⟨1, 0, 3⟩
  let (d, wc1) := d.cmp .ult 8 g1Byte (.imm 1)  -- true iff g1Byte == 0
  let (d, wc2) := d.cmp .ult 8 g2Byte (.imm 1)  -- true iff g2Byte == 0

  -- Fast path: identical hash-consed DAG node adds 0 DAG nodes and returns .imm 1
  let (d, v1Plus) := d.bin .add 8 v1 (.imm 7)
  let (d, v1PlusAgain) := d.bin .add 8 v1 (.imm 7)
  let nBefore := d.nodes.size
  let (dFast, oblFast) := benignWriteObl d wc1 wc2 v1Plus v1PlusAgain
  let fastOk := v1Plus == v1PlusAgain && oblFast == Arg.imm 1 && dFast.nodes.size == nBefore

  -- General path: distinct symbolic values build (wc1 ∧ wc2) → (v1 =₈ v2)
  let (dGen, oblGen) := benignWriteObl dFast wc1 wc2 v1 v2
  let mut truthTableOk := oblGen != Arg.imm 1 && oblGen != Arg.imm 0 && dGen.wfB
  for g1 in [(0 : UInt8), 1] do
    for g2 in [(0 : UInt8), 1] do
      for (x1, x2) in ([(0x42, 0x42), (0x42, 0x43)] : List (UInt8 × UInt8)) do
        let m0 : Loc → UInt8 := fun l =>
          if l == (⟨1, 0, 0⟩ : Loc) then g1
          else if l == (⟨1, 0, 1⟩ : Loc) then g2
          else if l == (⟨1, 0, 2⟩ : Loc) then x1
          else if l == (⟨1, 0, 3⟩ : Loc) then x2
          else 0
        let V := dGen.evalV m0 m0
        let got := (oblGen.val V 1).getLsbD 0
        let expect := !((g1 == 0) && (g2 == 0)) || (x1 == x2)
        if got != expect then truthTableOk := false

  -- Immediate folding: unconditional distinct bytes fold to .imm 0; congruent mod 256 folds to .imm 1
  let (_, oblDiffImm) := benignWriteObl dGen (.imm 1) (.imm 1) (.imm 0xAA) (.imm 0xBB)
  let (_, oblSameMod8) := benignWriteObl dGen (.imm 1) (.imm 1) (.imm 0x1AA) (.imm 0xAA)
  let immOk := oblDiffImm == Arg.imm 0 && oblSameMod8 == Arg.imm 1

  IO.println s!"RESULT:{fastOk},{truthTableOk},{immOk}"
"""
    out = _run_lean_stdin(snippet)
    assert "RESULT:true,true,true" in out, out


def test_benign_race_check_ww_wr_and_fail_closed():
    """`benignRaceCheck` accepts identical-DAG concurrent writes with 0 obligations, emits
    `benignWriteObl` for distinct symbolic writes, rejects unconditional differing writes, fails
    closed when a written byte value is missing, and enforces strict disjointness on write-read
    and region-read conflicts."""
    snippet = """
import AIRLean.Prove.BenignWrite

open AIRLean.Prove AIRLean.Symb AIRLean.Sem.Group

private def mkWriteSum (l : Loc) (wc : Arg) (val? : Option Arg) : TSum :=
  let writes := match val? with | some v => #[(l, v)] | none => #[]
  let wset := ({} : Std.HashSet Loc).insert l
  let wcond := ({} : Std.HashMap Loc Arg).insert l wc
  { endAt := .done, th := default, writes, reads := {}, wset, wcond, rcond := {},
    regions := #[], obls := #[] }

private def mkReadSum (l : Loc) (rc : Arg) : TSum :=
  let reads := ({} : Std.HashSet Loc).insert l
  let rcond := ({} : Std.HashMap Loc Arg).insert l rc
  { endAt := .done, th := default, writes := #[], reads, wset := {}, wcond := {}, rcond,
    regions := #[], obls := #[] }

private def mkRegionSum (as al : Nat) : TSum :=
  { endAt := .done, th := default, writes := #[], reads := {}, wset := {}, wcond := {},
    rcond := {}, regions := #[(as, al)], obls := #[] }

#eval do
  let loc : Loc := ⟨1, 0, 4⟩
  let d : Dag := {}
  let (d, v1) := d.inputByte ⟨1, 0, 0⟩
  let (d, v2) := d.inputByte ⟨1, 0, 1⟩
  let (d, gByte) := d.inputByte ⟨1, 0, 2⟩
  let (d, g1) := d.cmp .ult 8 gByte (.imm 10)
  let (d, g2) := d.cmp .ult 8 gByte (.imm 20)

  -- A: Unconditional identical DAG node writes -> 0 obligations, no error
  let caseA := match (benignRaceCheck #[mkWriteSum loc (.imm 1) (some v1),
                                        mkWriteSum loc (.imm 1) (some v1)]).run d with
    | .ok (obls, _) => obls.size == 0
    | .error _ => false

  -- B: Conditional distinct symbolic writes -> 1 implication obligation
  let caseB := match (benignRaceCheck #[mkWriteSum loc g1 (some v1),
                                        mkWriteSum loc g2 (some v2)]).run d with
    | .ok (obls, d') =>
      if obls.size == 1 && d'.wfB then
        let obl := obls[0]!.1
        -- gByte = 5 -> both g1 and g2 hold; check v1 = v2 passes, v1 ≠ v2 fails
        let mEq : Loc → UInt8 := fun l =>
          if l == (⟨1, 0, 0⟩ : Loc) then 9
          else if l == (⟨1, 0, 1⟩ : Loc) then 9
          else if l == (⟨1, 0, 2⟩ : Loc) then 5
          else 0
        let mNe : Loc → UInt8 := fun l =>
          if l == (⟨1, 0, 0⟩ : Loc) then 9
          else if l == (⟨1, 0, 1⟩ : Loc) then 8
          else if l == (⟨1, 0, 2⟩ : Loc) then 5
          else 0
        let mOff : Loc → UInt8 := fun l =>
          if l == (⟨1, 0, 0⟩ : Loc) then 9
          else if l == (⟨1, 0, 1⟩ : Loc) then 8
          else if l == (⟨1, 0, 2⟩ : Loc) then 15
          else 0
        (obl.val (d'.evalV mEq mEq) 1).getLsbD 0 == true &&
        (obl.val (d'.evalV mNe mNe) 1).getLsbD 0 == false &&
        (obl.val (d'.evalV mOff mOff) 1).getLsbD 0 == true
      else false
    | .error _ => false

  -- C: Unconditional distinct concrete writes -> rejected immediately
  let caseC := match (benignRaceCheck #[mkWriteSum loc (.imm 1) (some (.imm 1)),
                                        mkWriteSum loc (.imm 1) (some (.imm 2))]).run d with
    | .error _ => true
    | .ok _ => false

  -- D: Unknown write value -> fail-closed (rejected when unconditional)
  let caseD := match (benignRaceCheck #[mkWriteSum loc (.imm 1) (some v1),
                                        mkWriteSum loc (.imm 1) none]).run d with
    | .error _ => true
    | .ok _ => false

  -- E: Write-read conflict -> strict disjointness (unconditional rejected, conditional emits ¬(g1 ∧ g2))
  let caseE1 := match (benignRaceCheck #[mkWriteSum loc (.imm 1) (some v1),
                                         mkReadSum loc (.imm 1)]).run d with
    | .error _ => true
    | .ok _ => false
  let caseE2 := match (benignRaceCheck #[mkWriteSum loc g1 (some v1),
                                         mkReadSum loc g2]).run d with
    | .ok (obls, d') =>
      if obls.size == 1 && d'.wfB then
        let obl := obls[0]!.1
        let mBoth : Loc → UInt8 := fun l => if l == (⟨1, 0, 2⟩ : Loc) then 5 else 0
        let mOne : Loc → UInt8 := fun l => if l == (⟨1, 0, 2⟩ : Loc) then 15 else 0
        (obl.val (d'.evalV mBoth mBoth) 1).getLsbD 0 == false &&
        (obl.val (d'.evalV mOne mOne) 1).getLsbD 0 == true
      else false
    | .error _ => false

  -- F: Region read vs unconditional write -> rejected immediately
  let caseF := match (benignRaceCheck #[mkWriteSum loc (.imm 1) (some v1),
                                        mkRegionSum 1 0]).run d with
    | .error _ => true
    | .ok _ => false

  IO.println s!"RESULT:{caseA},{caseB},{caseC},{caseD},{caseE1},{caseE2},{caseF}"
"""
    out = _run_lean_stdin(snippet)
    assert "RESULT:true,true,true,true,true,true,true" in out, out
