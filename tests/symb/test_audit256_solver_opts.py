"""Audit-256 / Wave 7-C regression tests for proved pure-Lean solver optimizations:

1. `AIRLean.Symb.SolverOpts`:
   - ESBMC BV-only `Prog.withExtremumFacts` & `Prog.holds_of_withExtremumFacts` (all 8 BV
     min/max `ite` patterns, non-extremum preservation, signed/unsigned boundary soundness,
     live CaDiCaL+LRAT verification);
   - Alive2 `DisjointExpr::factor` `factorCommonConjuncts` / `factorCommonAll` and
     `factorCommonConjuncts_equiv` / `factorCommonConjuncts_disjoint`;
   - Verus `block_to_assert` `MiniStmt`, `lowerLinear`, `lowerLinear_sound`,
     `lowerLinear_valid_iff`, and `lowerLinear_size_linear` (exponential vs linear blowup check).
2. `AIRLean.Symb.Solve`:
   - Veil untrimmed LRAT replay fallback `checkProofWithFallback` &
     `Prog.holds_of_checkProofWithFallback_opt` (accepts valid proofs, rejects corrupted proofs).
3. `AIRLean.Symb.Enum`:
   - KLEE `Tab.sliceIndependent` (transitive slicing + live UNSAT target skips disconnected stack);
   - Tamarin `Tab.alphaCanonKey` + `alphaSatCache` + concretely verified inverse model remapping
     (renamed vars + reordered conjuncts hit; width mismatch & var-sharing mismatch never collide);
   - Bounded ring buffer `modelPool` (cap 64) concrete `Tab.value` pre-SAT reuse;
   - Bounded `unsatCache` (cap 256) UNSAT-subset superset pruning (`isSortedSubset_sound`).
"""
from __future__ import annotations

import subprocess
from pathlib import Path

import pytest

from airlean.lean import exe as leanexe

LEAN_DIR = Path(__file__).resolve().parents[2] / "lean"

pytestmark = pytest.mark.lean


def _run_lean_stdin(snippet: str, timeout: int = 180) -> str:
    r = subprocess.run(
        ["lake", "env", "lean", "--stdin"],
        input=snippet,
        cwd=LEAN_DIR,
        capture_output=True,
        text=True,
        timeout=timeout,
    )
    assert r.returncode == 0, r.stdout + "\n" + r.stderr
    return r.stdout


def test_esbmc_with_extremum_facts_soundness_and_lrat():
    """ESBMC BV-only `Prog.withExtremumFacts` recognizes all 8 integer BV min/max `ite` forms,
    ignores non-extremum `ite` nodes, preserves invalid counterexamples (Zero-FP), and passes
    end-to-end CaDiCaL + Lean LRAT verification."""
    cadical = leanexe.cadical().replace("\\", "\\\\").replace('"', '\\"')
    snippet = f"""
import AIRLean.Symb.SolverOpts

open AIRLean.Symb

#print axioms AIRLean.Symb.Prog.holds_of_withExtremumFacts
#print axioms AIRLean.Symb.Prog.holds_of_check_extremumFacts

-- Helper building an 8-bit `ite (cmp x y) t e` and testing `a <= max(a, b)` or `min(a, b) <= a`
def mkExtremumProg (cmpOp : Op) (swapBranches : Bool) (goalOp : Op) (goalLeftIsExt : Bool) : Prog :=
  let iteA := if swapBranches then Arg.node 1 else Arg.node 0
  let iteB := if swapBranches then Arg.node 0 else Arg.node 1
  let gA := if goalLeftIsExt then Arg.node 3 else Arg.node 0
  let gB := if goalLeftIsExt then Arg.node 0 else Arg.node 3
  {{
    nodes := #[
      {{ op := .var, w := 8 }},                                            -- 0: x
      {{ op := .var, w := 8 }},                                            -- 1: y
      {{ op := cmpOp, w := 1, aw := 8, a := .node 0, b := .node 1 }},      -- 2: cmp x y
      {{ op := .ite, w := 8, a := iteA, b := iteB, c := .node 2 }},        -- 3: ext(x, y)
      {{ op := goalOp, w := 1, aw := 8, a := gA, b := gB }}                -- 4: bound check
    ]
    goal := .node 4
  }}

-- Non-extremum ite (different operands `z`, `w`) must NOT be augmented
def pNonExt : Prog := {{
  nodes := #[
    {{ op := .var, w := 8 }},
    {{ op := .var, w := 8 }},
    {{ op := .var, w := 8 }},
    {{ op := .ult, w := 1, aw := 8, a := .node 0, b := .node 1 }},
    {{ op := .ite, w := 8, a := .node 2, b := .node 0, c := .node 3 }},
    {{ op := .ule, w := 1, aw := 8, a := .node 0, b := .node 4 }}
  ]
  goal := .node 5
}}

-- Signed/unsigned mismatch (buggy property): `smax(x, y)` is NOT always unsigned >= x
-- (e.g. x = 0xFF (-1 signed, 255 unsigned), y = 0x01 (+1 signed, 1 unsigned) -> smax = 1 <u 255).
-- `withExtremumFacts` MUST keep this INVALID (Zero-FP!).
def pInvalidSignedAsUnsigned : Prog := mkExtremumProg .slt true .ule false

#eval do
  -- 1. All 8 pure BV extremum patterns detected and augmented by 4 nodes
  let cases : List (Op × Bool × ExtremumKind × Op × Bool) := [
    (.ult, true,  .umax, .ule, false),
    (.ule, true,  .umax, .ule, false),
    (.ult, false, .umin, .ule, true),
    (.ule, false, .umin, .ule, true),
    (.slt, true,  .smax, .sle, false),
    (.sle, true,  .smax, .sle, false),
    (.slt, false, .smin, .sle, true),
    (.sle, false, .smin, .sle, true)
  ]
  for (cmpOp, swap, expectedKind, goalOp, leftIsExt) in cases do
    let p := mkExtremumProg cmpOp swap goalOp leftIsExt
    assert! p.wf
    assert! p.detectExtremum 3 == some (expectedKind, Arg.node 0, Arg.node 1)
    let pExt := p.withExtremumFacts
    assert! pExt.wf
    assert! pExt.nodes.size == p.nodes.size + 4
    -- Check semantics on corner values (0, 1, 127, 128, 255)
    for xv in [0, 1, 127, 128, 255] do
      for yv in [0, 1, 127, 128, 255] do
        let env := fun i => if i == 0 then xv else yv
        assert! pExt.goalBit env == true
        assert! p.goalBit env == true

  -- 2. Non-extremum ite untouched
  assert! pNonExt.detectExtremum 4 == none
  assert! pNonExt.withExtremumFacts.nodes.size == pNonExt.nodes.size

  -- 3. Invalid property stays invalid after `withExtremumFacts` (Zero-FP!)
  let pBad := pInvalidSignedAsUnsigned.withExtremumFacts
  assert! pBad.wf
  let badEnv := fun i => if i == 0 then 255 else 1
  assert! pInvalidSignedAsUnsigned.goalBit badEnv == false
  assert! pBad.goalBit badEnv == false

  -- 4. End-to-end CaDiCaL + Lean LRAT solve on augmented valid & invalid formulas
  let opts : Opts := {{ cadical := "{cadical}", timeout := 30 }}
  let pSmax := (mkExtremumProg .slt true .sle false).withExtremumFacts
  match ← AIRLean.Symb.solve opts pSmax with
  | .valid .. => pure ()
  | _ => throw (IO.userError "expected valid on augmented smax prog")
  match ← AIRLean.Symb.solve opts pBad with
  | .invalid .. => pure ()
  | _ => throw (IO.userError "expected invalid on buggy signed-as-unsigned prog")

  IO.println "ESBMC_EXTREMUM_OK"
"""
    out = _run_lean_stdin(snippet)
    assert "ESBMC_EXTREMUM_OK" in out, out
    assert "sorryAx" not in out, out
    assert "Lean.ofReduceBool" not in out, out


def test_alive2_factor_common_conjuncts_and_all():
    """Alive2 `DisjointExpr::factor` extracts shared conjuncts cleanly, keeps remainders disjoint,
    and preserves exact Boolean semantics across all valuations."""
    snippet = """
import AIRLean.Symb.SolverOpts

open AIRLean.Symb

#print axioms AIRLean.Symb.factorCommonConjuncts_equiv
#print axioms AIRLean.Symb.factorCommonConjuncts_disjoint
#print axioms AIRLean.Symb.factorCommonAll_equiv

#eval do
  -- Basic common factor extraction with duplicates
  let (c, ra, rb) := factorCommonConjuncts [1, 2, 3, 2, 4] [4, 2, 5, 6]
  assert! c == [2, 4]
  assert! ra == [1, 3]
  assert! rb == [5, 6]

  -- Disjoint lists -> empty common
  let (c2, ra2, rb2) := factorCommonConjuncts [0, 1] [2, 3]
  assert! c2 == [] && ra2 == [0, 1] && rb2 == [2, 3]

  -- Identical lists -> empty remainders
  let (c3, ra3, rb3) := factorCommonConjuncts [1, 2] [2, 1]
  assert! c3 == [1, 2] && ra3 == [] && rb3 == []

  -- Exhaustive truth-table verification over all 2^6 = 64 valuations
  let pairs : List (List Nat × List Nat) := [
    ([0, 1, 2], [1, 2, 3]),
    ([0, 0, 1, 4], [1, 4, 4, 5]),
    ([], [0, 1]),
    ([2, 3], [2, 3]),
    ([0, 2, 4], [1, 3, 5])
  ]
  for (a, b) in pairs do
    let (common, remA, remB) := factorCommonConjuncts a b
    for mask in [0:64] do
      let ev : Nat → Bool := fun k => (mask >>> k) % 2 == 1
      let lhs := evalConj ev a || evalConj ev b
      let rhs := evalConj ev common && (evalConj ev remA || evalConj ev remB)
      assert! lhs == rhs

  -- N-ary `factorCommonAll` over 3 branches
  let ds := [[0, 1, 2], [1, 2, 3], [2, 1, 4]]
  let (cAll, rems) := factorCommonAll ds
  assert! cAll == [1, 2]
  assert! rems == [[0], [3], [4]]
  for mask in [0:32] do
    let ev : Nat → Bool := fun k => (mask >>> k) % 2 == 1
    assert! ds.any (evalConj ev) == (evalConj ev cAll && rems.any (evalConj ev))

  IO.println "ALIVE2_FACTOR_OK"
"""
    out = _run_lean_stdin(snippet)
    assert "ALIVE2_FACTOR_OK" in out, out
    assert "sorryAx" not in out, out


def test_verus_linear_wp_soundness_and_no_exponential_blowup():
    """Verus `block_to_assert` continuation-label WP encoding stays strictly linear on a 12-stage
    sequential diamond chain (where naive `MiniStmt.wp` blows up exponentially), and matches exact
    validity on both safe and unsafe programs."""
    snippet = """
import AIRLean.Symb.SolverOpts

open AIRLean.Symb

#print axioms AIRLean.Symb.lowerLinear_sound
#print axioms AIRLean.Symb.lowerLinear_valid_iff
#print axioms AIRLean.Symb.lowerLinear_size_linear

def diamondChain : Nat → MiniStmt
  | 0 => .assert .tt
  | n + 1 =>
    .seq
      (.branch (.atom n) (.assume (.atom (n + 20))) (.assume (.not (.atom (n + 20)))))
      (diamondChain n)

-- Safe program: `branch c0 (assume p1; assert p1) (assume p2; assert p2)` followed by `assert (c0 || !c0)`
def pSafe : MiniStmt :=
  .seq
    (.branch (.atom 0)
      (.seq (.assume (.atom 1)) (.assert (.atom 1)))
      (.seq (.assume (.atom 2)) (.assert (.atom 2))))
    (.assert (.or (.atom 0) (.not (.atom 0))))

-- Unsafe program: missing assumption in else arm (`assert p2` fails when `c0 = false, p2 = false`)
def pUnsafe : MiniStmt :=
  .seq
    (.branch (.atom 0)
      (.seq (.assume (.atom 1)) (.assert (.atom 1)))
      (.assert (.atom 2)))
    (.assert .tt)

#eval do
  -- 1. Linear vs exponential blowup on a 12-diamond chain
  let chain := diamondChain 12
  let naiveWp := chain.wp .tt
  let lin := lowerLinear chain .tt
  assert! naiveWp.size > 10000
  assert! lin.totalSize ≤ 6 * chain.size + 1
  assert! lin.totalSize < 300
  assert! lin.defs.length == 12

  -- 2. Safe program: both `lowerLinear` and naive `wp` valid across all state + label assignments
  assert! pSafe.labelFree
  let linSafe := lowerLinear pSafe .tt
  let fSafe := linSafe.toFormula
  for stMask in [0:8] do
    let st : Nat → Bool := fun k => (stMask >>> k) % 2 == 1
    assert! (pSafe.wp .tt).eval st (fun _ => false) == true
    for lblMask in [0:4] do
      let lbl : Nat → Bool := fun k => (lblMask >>> k) % 2 == 1
      assert! fSafe.eval st lbl == true

  -- 3. Unsafe program: `lowerLinear` has a counterexample (st=0, canonical lbl) -> Zero-FP!
  assert! pUnsafe.labelFree
  let linUnsafe := lowerLinear pUnsafe .tt
  let badSt : Nat → Bool := fun _ => false
  let badLbl := buildLblEnv badSt linUnsafe.defs (fun _ => false)
  assert! (pUnsafe.wp .tt).eval badSt (fun _ => false) == false
  assert! linUnsafe.toFormula.eval badSt badLbl == false

  IO.println "VERUS_LINEAR_WP_OK"
"""
    out = _run_lean_stdin(snippet)
    assert "VERUS_LINEAR_WP_OK" in out, out
    assert "sorryAx" not in out, out


def test_veil_lrat_fallback_accepts_valid_and_rejects_corrupt():
    """Veil `Solve.checkProofWithFallback` accepts genuine CaDiCaL LRAT proofs (trimmed and
    untrimmed), verifies untrimmed fallback on a raw text LRAT proof, and rejects corrupted proofs
    fail-closed (Zero-FP)."""
    cadical = leanexe.cadical().replace("\\", "\\\\").replace('"', '\\"')
    snippet = f"""
import AIRLean.Symb.Solve

open AIRLean.Symb Std.Sat

#print axioms AIRLean.Symb.exists_lrat_of_checkProof
#print axioms AIRLean.Symb.exists_lrat_of_checkProofWithFallback
#print axioms AIRLean.Symb.Prog.holds_of_checkProofWithFallback_opt
#print axioms AIRLean.Symb.Prog.holds_of_checkProofWithFallback

def pComm : Prog := {{
  nodes := #[
    {{ op := .var, w := 8 }},
    {{ op := .var, w := 8 }},
    {{ op := .add, w := 8, a := .node 0, b := .node 1 }},
    {{ op := .add, w := 8, a := .node 1, b := .node 0 }},
    {{ op := .eq,  w := 1, aw := 8, a := .node 2, b := .node 3 }}
  ]
  goal := .node 4
}}

#eval do
  -- 1. End-to-end solve (both trimmed=true and trimmed=false, plain=true to exercise CaDiCaL+LRAT)
  let optsTrim : Opts := {{ cadical := "{cadical}", timeout := 30, plain := true, trim := true }}
  let optsNoTrim : Opts := {{ cadical := "{cadical}", timeout := 30, plain := true, trim := false }}
  match ← AIRLean.Symb.solve optsTrim pComm with
  | .valid .. => pure ()
  | _ => throw (IO.userError "expected valid with trim=true")
  match ← AIRLean.Symb.solve optsNoTrim pComm with
  | .valid .. => pure ()
  | _ => throw (IO.userError "expected valid with trim=false")

  -- 2. Direct unit check of `checkProofWithFallback` on a 2-SAT UNSAT CNF (no initial unit clauses):
  --    `CNF Nat` is 0-based (atoms 0, 1 -> DIMACS/LRAT vars 1, 2):
  --    1: (1 ∨ 2), 2: (1 ∨ ¬2), 3: (¬1 ∨ 2), 4: (¬1 ∨ ¬2)
  --    5: (1) [hints: 1 2], 6: () [hints: 5 3 4]
  let unsatCnf : CNF Nat := {{
    clauses := #[
      [(0, true), (1, true)],
      [(0, true), (1, false)],
      [(0, false), (1, true)],
      [(0, false), (1, false)]
    ]
  }}
  let goodLrat : ByteArray := "5 1 0 1 2 0\\n6 0 5 3 4 0\\n".toUTF8
  let badLrat  : ByteArray := "5 0 1 2 0\\n".toUTF8
  let garbage  : ByteArray := "not an lrat proof".toUTF8
  assert! checkProofWithFallback unsatCnf goodLrat true == true
  assert! checkProofWithFallback unsatCnf goodLrat false == true
  -- Corrupted & bogus proofs MUST be rejected fail-closed by BOTH passes!
  assert! checkProofWithFallback unsatCnf badLrat true == false
  assert! checkProofWithFallback unsatCnf badLrat false == false
  assert! checkProofWithFallback unsatCnf garbage true == false
  assert! checkProofWithFallback unsatCnf garbage false == false

  -- 3. SAT CNF with empty-clause claim MUST be rejected
  let satCnf : CNF Nat := {{ clauses := #[ [(0, true), (1, true)], [(0, false), (1, true)] ] }}
  assert! checkProofWithFallback satCnf goodLrat true == false
  assert! checkProofWithFallback satCnf goodLrat false == false

  IO.println "VEIL_LRAT_FALLBACK_OK"
"""
    out = _run_lean_stdin(snippet)
    assert "VEIL_LRAT_FALLBACK_OK" in out, out
    assert "sorryAx" not in out, out


def test_enum_slice_alpha_modelpool_and_unsat_subset_cache():
    """End-to-end verification of all 4 `Enum.lean` optimizations:
    1. KLEE `Tab.sliceIndependent` (transitive slicing + UNSAT target skips disconnected stack);
    2. Tamarin `Tab.alphaCanonKey` + `alphaSatCache` + concretely verified inverse model remapping
       (renamed vars & reordered conjuncts hit; width mismatch & var-sharing mismatch do not collide);
    3. Bounded ring buffer `modelPool` (cap 64) concrete `Tab.value` pre-SAT reuse;
    4. Bounded `unsatCache` (cap 256) UNSAT-subset superset pruning."""
    cadical = leanexe.cadical().replace("\\", "\\\\").replace('"', '\\"')
    snippet = f"""
import AIRLean.Symb.Enum

open AIRLean.Symb AIRLean.Symb.Search

#print axioms AIRLean.Symb.Search.isSortedSubset_sound

#eval do
  let opts : Opts := {{ cadical := "{cadical}", timeout := 30 }}
  let build : TM _ := do
    -- Group 1: 64-bit vars a, b
    let a ← var "a" 64
    let b ← var "b" 64
    let c10 := Tm.c 10 64
    let c20 := Tm.c 20 64
    let abSum ← bin .add a b
    let c_abEq10 ← eqT abSum c10       -- a + b == 10
    let c_aLtB ← ultT a b              -- a < b
    let c_aEqB ← eqT a b               -- a == b
    let c_abLt20 ← ultT abSum c20      -- a + b < 20
    let c_aLtA ← ultT a a              -- a < a (folds to false, so build non-trivial x < y vs x == x)

    -- Group 2: renamed 64-bit vars p, q (alpha-equivalent to a, b)
    let p ← var "p" 64
    let q ← var "q" 64
    let pqSum ← bin .add p q
    let c_pqEq10 ← eqT pqSum c10       -- p + q == 10
    let c_pLtQ ← ultT p q              -- p < q
    let c_pEqQ ← eqT p q               -- p == q

    -- Group 3: 32-bit vars u, v (DIFFERENT bit width -> must NOT collide in alphaCanonKey!)
    let u ← var "u" 32
    let v ← var "v" 32
    let uvSum ← bin .add u v
    let c_uvEq10 ← eqT uvSum (Tm.c 10 32)
    let c_uLtV ← ultT u v

    -- Group 4: transitive chain vars x1, x2, x3, x4 and disconnected y1, y2
    let x1 ← var "x1" 64
    let x2 ← var "x2" 64
    let x3 ← var "x3" 64
    let x4 ← var "x4" 64
    let y1 ← var "y1" 64
    let y2 ← var "y2" 64
    let c_x12 ← ultT x1 x2
    let c_x23 ← ultT x2 x3
    let c_x34 ← ultT x3 x4
    let c_x14 ← eqT x1 x4
    let c_y12 ← eqT (← bin .mul y1 y2) (Tm.c 12345 64)
    let c_aPlusY ← ultT (← bin .add a y1) (Tm.c 100 64)

    -- Var-sharing test: `(a + a == 10)` vs `(a + b == 10)` must have DIFFERENT AlphaKeys!
    let c_aaEq10 ← eqT (← bin .add a a) c10

    pure (a, b, p, q, c_abEq10, c_aLtB, c_aEqB, c_abLt20, c_aLtA,
          c_pqEq10, c_pLtQ, c_pEqQ, c_uvEq10, c_uLtV,
          c_x12, c_x23, c_x34, c_x14, c_y12, c_aPlusY, c_aaEq10)

  let ((a, b, p, q, c_abEq10, c_aLtB, c_aEqB, c_abLt20, _c_aLtA,
        c_pqEq10, c_pLtQ, c_pEqQ, c_uvEq10, c_uLtV,
        c_x12, c_x23, c_x34, c_x14, c_y12, c_aPlusY, c_aaEq10), tab) := build.run {{}}

  -- 1. KLEE `Tab.sliceIndependent` transitive variable slicing
  let sl := tab.sliceIndependent #[c_x12, c_x23, c_x34, c_y12] c_x14
  assert! sl == tab.canonKey #[c_x12, c_x23, c_x34, c_x14]
  assert! !(sl.contains c_y12)

  -- Live `Solver.check` with disconnected stack `c_y12` and UNSAT target `(c_aLtB ∧ c_aEqB)`:
  -- `sliceIndependent` isolates the UNSAT target without solving `c_y12`!
  let sSlice : Solver := {{ opts, useSatCache := true, extBounds := true }}
  let sSlice := sSlice.push c_y12
  let (tab2, targetUnsat) := let (tm, t') := (bin .and c_aLtB c_aEqB).run tab; (t', tm)
  let (rSl, _, sSlice') ← sSlice.check tab2 (some targetUnsat)
  assert! rSl == Result.unsat
  assert! sSlice'.symbcheck == 1 -- only solved the UNSAT target slice, NOT `c_y12`!

  -- 2. Tamarin `Tab.alphaCanonKey` structural invariants
  let some (kAB, voAB) := tab.alphaCanonKey #[c_abEq10, c_aLtB] | throw (IO.userError "alpha AB none")
  let some (kPQ, voPQ) := tab.alphaCanonKey #[c_pLtQ, c_pqEq10] | throw (IO.userError "alpha PQ none")
  assert! kAB == kPQ
  assert! voAB.size == 2 && voPQ.size == 2
  -- Bit-width difference (32 vs 64) MUST NOT collide
  let some (kUV, _) := tab.alphaCanonKey #[c_uvEq10, c_uLtV] | throw (IO.userError "alpha UV none")
  assert! kAB != kUV
  -- Variable-sharing difference (`a + a == 10` vs `a + b == 10`) MUST NOT collide
  let some (kAA, _) := tab.alphaCanonKey #[c_aaEq10] | throw (IO.userError "alpha AA none")
  let some (kAB1, _) := tab.alphaCanonKey #[c_abEq10] | throw (IO.userError "alpha AB1 none")
  assert! kAA != kAB1

  -- Live `alphaSatCache` hit on renamed variables + reversed conjunct order (SAT)
  let mut s : Solver := {{ opts, useSatCache := true, extBounds := true }}
  let (r1, m1, s1) ← s.solve tab #[c_abEq10, c_aLtB]
  assert! r1 == Result.sat && s1.symbcheck == 1 && s1.alphaCacheHits == 0
  assert! tab.value (m1.getD · 0) c_abEq10 == 1 && tab.value (m1.getD · 0) c_aLtB == 1
  s := s1

  let (r2, m2, s2) ← s.solve tab #[c_pLtQ, c_pqEq10]
  assert! r2 == Result.sat && s2.symbcheck == 1 && s2.alphaCacheHits == 1
  assert! tab.value (m2.getD · 0) c_pqEq10 == 1 && tab.value (m2.getD · 0) c_pLtQ == 1
  let pNode := p.node?.get!
  let qNode := q.node?.get!
  assert! (m2.getD pNode 0 + m2.getD qNode 0) % (2 ^ 64) == 10
  assert! m2.getD pNode 0 < m2.getD qNode 0
  s := s2

  -- 3. `modelPool` ring-buffer reuse on a NEW weaker SAT query `a < b ∧ a + b < 20`:
  --    satisfied by `m1` concretely via `Tab.value` with 0 CaDiCaL calls!
  let (r3, m3, s3) ← s.solve tab #[c_aLtB, c_abLt20]
  assert! r3 == Result.sat && s3.symbcheck == 1 && s3.modelPoolHits == 1
  assert! tab.value (m3.getD · 0) c_aLtB == 1 && tab.value (m3.getD · 0) c_abLt20 == 1
  s := s3

  -- 4. UNSAT query + `alphaSatCache` UNSAT hit + `unsatCache` superset pruning
  let (r4, _, s4) ← s.solve tab #[c_aLtB, c_aEqB]
  assert! r4 == Result.unsat && s4.symbcheck == 2
  s := s4

  -- Alpha-equivalent UNSAT (`p < q ∧ p == q`) hits `alphaSatCache` with 0 CaDiCaL calls!
  let (r5, _, s5) ← s.solve tab #[c_pEqQ, c_pLtQ]
  assert! r5 == Result.unsat && s5.symbcheck == 2 && s5.alphaCacheHits == 2
  s := s5

  -- Strict superset of proven-UNSAT `#[c_aLtB, c_aEqB]` hits `unsatCache` with 0 CaDiCaL calls!
  let (r6, _, s6) ← s.solve tab #[c_aLtB, c_aEqB, c_y12, c_aPlusY]
  assert! r6 == Result.unsat && s6.symbcheck == 2 && s6.unsatCacheHits == 1
  s := s6

  -- 5. Bounded capacity checks: `modelPool` cap = 64, `unsatCache` cap = 256
  let mut sCap : Solver := {{ opts }}
  for i in [0:80] do
    let m : Model := ({{}} : Model).insert 0 i
    sCap := sCap.recordModel m
  assert! sCap.modelPool.size == SOLVER_MODEL_POOL_CAP

  for i in [0:300] do
    let sub : Array Tm := #[⟨1, .node i⟩]
    sCap := sCap.recordUnsat sub
  assert! sCap.unsatCache.size == UNSAT_CACHE_CAP
  -- Empty subset must NEVER be recorded in `unsatCache`
  let sEmpty := ({{ opts }} : Solver).recordUnsat #[]
  assert! sEmpty.unsatCache.isEmpty

  IO.println "ENUM_SOLVER_OPTS_OK"
"""
    out = _run_lean_stdin(snippet)
    assert "ENUM_SOLVER_OPTS_OK" in out, out
    assert "sorryAx" not in out, out
