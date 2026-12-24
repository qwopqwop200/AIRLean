"""Audit-256 W6-D regression tests covering:
- P0-5 (`Prove/Roundoff.lean`): Apple Silicon `appleRoundEta`, IEEE RNE `maxFinite`/`rneOverflow`,
  overflow-checked `roundFmtChecked?`, Apple `viaF32` `fmaRoundFmt`/`fmaRoundFmtChecked?`,
  FTZ `flushInput`, `roundAddFmt`, Daisy-bug-free `select`, guarded `actualRange` Sterbenz,
  and `intToFloatCanOverflow`.
- P0-6 (`Prove/RealBridge.lean`, `Cmd/ProveCheck.lean`): side-tagged `AtomKey.fuelLimit`,
  fail-closed `dagToExpReal?`/`dagPairToExpReal?` (fuel exhaustion, dangling node, NaN),
  linear diamond-DAG `LiftMemo`, distinct exact-vs-fast transcendental atoms, `ExpRat`
  (monomial-denominator folding + `O(|d|)` monomial-quotient fast path), AC+I `max`/`min`
  canonicalization, and non-constant `Dual3` Schwartz-Zippel refutation.
- P0-8 (`Prove/BenignWrite.lean`): fail-closed `writeValMap` (`Option Arg`) on multi-write
  conflict (`writeValMap_unique_of_some`, `writeValMap_conflict_none`).
- T1-bug4 (`Prove/RedundantBarrier.lean`): `ThreadFp.writeRegions` fail-closed dynamic writes
  and per-address-space `barrierRedundantForSpaceB`.
- P0-7 & T1-bug3 (`Prove/Equiv.lean`, `Cmd/ProveCheck.lean`): `equivAliasLayoutOK` in
  `equivLayoutOK`, `asymmetricEmptyWrites` enforcement, `vacuous: "unknown"` fail-closed gate
  with `--allow-unproven-sat`, and `backingBufs`-based `A-PROVE-DISJOINT-BUFS`.
- P0-9 (`Verdict/Assumptions.lean`, `Verdict/Trust.lean`, `Verdict/Seal.lean`,
  `Verdict/Guards.lean`, `StatementsAudit.lean`): 25 canonical IDs (`A-OPAQUE-POINTWISE`),
  `"prove"` arm in `Trust.forFinding` and `Seal.allowed`, `TriggerState.violated` blocking
  `CONFIRMED`/`DEFINITE`, `multiBackingBufs` refinement, and `TrustedClosure` + `citedTheorems`
  verification in `StatementsAudit.lean`.
"""
from __future__ import annotations

import subprocess
from pathlib import Path

import pytest

REPO = Path(__file__).resolve().parents[2]
LEAN_DIR = REPO / "lean"

pytestmark = pytest.mark.lean


def _run_lean_stdin(snippet: str) -> str:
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


def test_p0_5_roundoff_apple_eta_overflow_fma_flush_select_sterbenz():
    """P0-5: Apple Silicon `appleRoundEta`, RNE overflow gate, `viaF32` bf16 FMA double-rounding,
    FTZ `flushInput`, `roundAddFmt`, unstable-test `select`, guarded Sterbenz, and `intToFloatCanOverflow`."""
    snippet = """
import AIRLean.Prove.Roundoff

open AIRLean.Prove AIRLean.IR

#eval do
  -- 1. appleRoundEta: bfloat always ftzTau (2^-126), half always subnormalEta (2^-25)
  let etaOk :=
    Dy.appleRoundEta .bfloat false == Dy.ftzTau .bfloat &&
    Dy.appleRoundEta .bfloat true == Dy.ftzTau .bfloat &&
    Dy.appleRoundEta .half false == Dy.subnormalEta .half &&
    Dy.appleRoundEta .half true == Dy.subnormalEta .half &&
    Dy.appleRoundEta .float false == Dy.subnormalEta .float &&
    Dy.appleRoundEta .float true == Dy.ftzTau .float

  -- 2. maxFinite / rneOverflow / roundFmtChecked?
  let safeHalf := DyEst.var (Dy.ofInt 0) (Dy.ofInt 65504)
  let ovfHalf := DyEst.var (Dy.ofInt 0) (Dy.ofInt 65520)
  let checkedOk :=
    (Dy.rneOverflow .half).toRat == (65520 : Rat) &&
    (safeHalf.roundFmtChecked? .half false).isSome &&
    (ovfHalf.roundFmtChecked? .half false).isNone

  -- 3. Apple bf16 FMA double-rounding via fp32 has strictly larger relErr than single bf16 round
  let x := DyEst.var (Dy.ofInt 1) (Dy.ofInt 4)
  let fmaBf := x.fmaRoundFmt .bfloat false
  let singleBf := x.roundFmt .bfloat true
  let fmaOk :=
    singleBf.relErr.ltB fmaBf.relErr &&
    (x.fmaRoundFmtChecked? .bfloat false).isSome &&
    ((DyEst.var (Dy.ofInt 0) (Dy.rneOverflow .float)).fmaRoundFmtChecked? .bfloat false).isNone

  -- 4. flushInput: subnormal-free skips tau; interval spanning 0 adds tau under FTZ
  let posNormal := DyEst.var (Dy.ofInt 1) (Dy.ofInt 2)
  let nearZero := DyEst.var (Dy.ofInt (-1)) (Dy.ofInt 1)
  let flushOk :=
    posNormal.subnormalFreeB .float &&
    (posNormal.flushInput .float true).absErr == Dy.zero &&
    !(nearZero.subnormalFreeB .float) &&
    (nearZero.flushInput .float true).absErr == Dy.ftzTau .float &&
    (nearZero.flushInput .half true).absErr == Dy.zero

  -- 5. roundAddFmt: zero eta on IEEE ftz=false add/sub & half; nonzero on float FTZ & bfloat
  let addEtaOk :=
    (x.roundAddFmt .float false).absErr == Dy.zero &&
    (x.roundAddFmt .half true).absErr == Dy.zero &&
    (x.roundAddFmt .float true).absErr == Dy.ftzTau .float &&
    (x.roundAddFmt .bfloat false).absErr == Dy.ftzTau .bfloat

  -- 6. select: unstable test accounts for cross-branch jump [0, 1] vs [10, 11] (>= 11)
  let brA := DyEst.var (Dy.ofInt 0) (Dy.ofInt 1)
  let brB := DyEst.var (Dy.ofInt 10) (Dy.ofInt 11)
  let selStable := DyEst.select brA brB true
  let selUnstable := DyEst.select brA brB false
  let selectOk :=
    selStable.absErr == Dy.zero &&
    (Dy.ofInt 11).leB selUnstable.absErr

  -- 7. Guarded Sterbenz over actualRange + no-FTZ
  let sA := DyEst.var (Dy.ofInt 2) (Dy.ofInt 3)
  let sB := DyEst.var (Dy.ofInt 2) (Dy.ofInt 3)
  let noisyA : DyEst := { lo := Dy.ofInt 2, hi := Dy.ofInt 3, absErr := Dy.ofInt 3, relErr := Dy.zero }
  let sterbOk :=
    DyEst.sterbenzExactB sA sB .float false &&
    DyEst.sterbenzExactB sA sB .half true &&
    !(DyEst.sterbenzExactB sA sB .float true) &&
    !(DyEst.sterbenzExactB sA sB .bfloat false) &&
    !(DyEst.sterbenzExactB noisyA sB .float false) &&
    (DyEst.subRoundFmt sA sB .float false).relErr == Dy.zero

  -- 8. intToFloatCanOverflow
  let itofOk :=
    Dy.intToFloatCanOverflow 16 .half &&
    !(Dy.intToFloatCanOverflow 15 .half) &&
    !(Dy.intToFloatCanOverflow 64 .float) &&
    Dy.intToFloatCanOverflow 128 .float &&
    !(Dy.intToFloatCanOverflow 1023 .double) &&
    Dy.intToFloatCanOverflow 1024 .double

  IO.println s!"P0_5:{etaOk},{checkedOk},{fmaOk},{flushOk},{addEtaOk},{selectOk},{sterbOk},{itofOk}"
"""
    out = _run_lean_stdin(snippet)
    assert "P0_5:true,true,true,true,true,true,true,true" in out, out


def test_p0_6_realbridge_fail_closed_memo_transcendental_exprat_aci_dual3():
    """P0-6: Cross-DAG side-tagged fuelLimit, fail-closed NaN/dangling/fuel, linear diamond memo,
    exact-vs-fast transcendental atoms, ExpRat (monomial-denom folding + O(|d|) quotient),
    AC+I max/min canonicalization, and non-constant Dual3 Schwartz-Zippel refutation."""
    snippet = """
import AIRLean.Prove.RealBridge
import Cmd.ProveCheck

open AIRLean.Prove AIRLean.Prove.RealBridge AIRLean.Symb AIRLean.Sem.Group AIRLean.Cmd.ProveCheck

#eval do
  -- 1. Side-tagged fuelLimit & distinct exact-vs-fast transcendental atoms
  let keyOk :=
    (AtomKey.fuelLimit false 7 != AtomKey.fuelLimit true 7) &&
    (transcendentalAtomKey "air.exp" [] != transcendentalAtomKey "air.fast_exp" []) &&
    (transcendentalAtomKey "air.exp2" [] != transcendentalAtomKey "air.fast_exp2" []) &&
    (transcendentalAtomKey "air.rsqrt" [] != transcendentalAtomKey "air.fast_rsqrt" [])

  -- 2. Fail-closed on NaN immediate, dangling node, and fuel exhaustion
  let qnan32 : Nat := 0x7fc00000
  let dEmpty : Dag := {}
  let nanFail := match dagToExpReal? dEmpty (.imm qnan32) (some .float) with
    | .error _ => !(dagIdealRealEquivB dEmpty (.imm qnan32) dEmpty (.imm qnan32) (some .float))
    | .ok _ => false
  let danglingFail := match dagToExpReal? dEmpty (.node 99) (some .float) with
    | .error _ => !(dagIdealRealEquivB dEmpty (.node 99) dEmpty (.node 99) (some .float))
    | .ok _ => false
  let fuelFail := match dagToExpRealAux dEmpty false 0 (some .float) {} {} (.imm 0) with
    | .error _ => true
    | .ok _ => false

  -- 3. Linear memoization on a depth-24 diamond DAG (2^24 paths!)
  let mut dDia : Dag := {}
  let (d0, inp) := dDia.inputByte ⟨1, 0, 0⟩
  dDia := d0
  let mut cur := inp
  for _ in [0:24] do
    let (dNext, nxt) := dDia.opaque (.fbin .add .float false) cur cur
    dDia := dNext
    cur := nxt
  let memoOk := match dagToExpReal? dDia cur (some .float) with
    | .ok _ => true
    | .error _ => false

  -- 4. ExpRat: monomial-denominator folding + O(|d|) online softmax quotient + zero-denom reject
  let x0 := ExpRealExpr.var 0
  let x1 := ExpRealExpr.var 1
  let m1 := ExpRealExpr.var 2
  let m2 := ExpRealExpr.var 3
  let rFold1 : ExpRat := ⟨ExpPoly.const 1, (ExpPoly.const 2).mul (ExpPoly.mkExp (ExpPoly.var 0))⟩
  let rFold2 : ExpRat := ⟨(ExpPoly.const (1 / 2)).mul (ExpPoly.mkExp (ExpPoly.var 0).neg), ExpPoly.const 1⟩
  let smNum1 := ExpPoly.ofExpr (.exp (.sub x0 m1))
  let smDen1 := ExpPoly.ofExpr (.add (.exp (.sub x0 m1)) (.exp (.sub x1 m1)))
  let smNum2 := ExpPoly.ofExpr (.exp (.sub x0 m2))
  let smDen2 := ExpPoly.ofExpr (.add (.exp (.sub x0 m2)) (.exp (.sub x1 m2)))
  let smBadNum2 := ExpPoly.ofExpr (.exp (.sub x1 m2))
  let rZero : ExpRat := ⟨ExpPoly.const 1, ExpPoly.zero⟩
  let expRatOk :=
    expRatEquivB rFold1 rFold2 &&
    (smDen1.monoQuotient? smDen2).isSome &&
    expRatEquivB ⟨smNum1, smDen1⟩ ⟨smNum2, smDen2⟩ &&
    !(expRatEquivB ⟨smNum1, smDen1⟩ ⟨smBadNum2, smDen2⟩) &&
    !(expRatEquivB rZero rZero)

  -- 5. AC+I flattened/sorted/deduped max/min canonicalization (both LatticeExpr and Dag fminmax)
  let la := LatticeExpr.leaf x0
  let lb := LatticeExpr.leaf x1
  let lc := LatticeExpr.leaf m1
  let maxTree1 := LatticeExpr.bin .fmax (.bin .fmax la lb) lc
  let maxTree2 := LatticeExpr.bin .fmax lc (.bin .fmax lb (.bin .fmax la la))
  let minTree1 := LatticeExpr.bin .fmin la (.bin .fmin lb lc)
  let minTree2 := LatticeExpr.bin .fmin (.bin .fmin lc lb) la
  let dm1 : Dag := {}
  let (dm1, da1) := dm1.inputByte ⟨1, 0, 0⟩
  let (dm1, db1) := dm1.inputByte ⟨1, 0, 1⟩
  let (dm1, dc1) := dm1.inputByte ⟨1, 0, 2⟩
  let (dm1, dab1) := dm1.opaque (.fminmax true .float false) da1 db1
  let (dm1, dabc1) := dm1.opaque (.fminmax true .float false) dab1 dc1
  let dm2 : Dag := {}
  let (dm2, da2) := dm2.inputByte ⟨1, 0, 0⟩
  let (dm2, db2) := dm2.inputByte ⟨1, 0, 1⟩
  let (dm2, dc2) := dm2.inputByte ⟨1, 0, 2⟩
  let (dm2, dcb2) := dm2.opaque (.fminmax true .float false) dc2 db2
  let (dm2, daa2) := dm2.opaque (.fminmax true .float false) da2 da2
  let (dm2, dabc2) := dm2.opaque (.fminmax true .float false) dcb2 daa2
  let aciOk :=
    latticeEquivB .fmax maxTree1 maxTree2 &&
    latticeEquivB .fmin minTree1 minTree2 &&
    !(latticeEquivB .fmax maxTree1 (.bin .fmax la lb)) &&
    dagIdealRealEquivB dm1 dabc1 dm2 dabc2 (some .float)

  -- 6. Non-constant Dual3 Schwartz-Zippel seeds (ProveCheck.defaultExpSeeds)
  let seeds := ProveCheck.defaultExpSeeds 8
  let eExpA := ExpRealExpr.exp x0
  let eExpB := ExpRealExpr.exp x1
  let eExp2A := ExpRealExpr.exp2 x0
  let eExp2B := ExpRealExpr.exp2 x1
  let eSoftL := ExpRealExpr.mul (.exp (.sub x0 m1)) (.exp (.sub m1 m2))
  let eSoftR := ExpRealExpr.exp (.sub x0 m2)
  let eExpSq := ExpRealExpr.mul eExpA eExpA
  let eLin := ExpRealExpr.sub (.mul (.const 2) eExpA) (.const 1)
  let szOk :=
    (schwartzZippelRefuteExpDualB eExpA eExpB seeds).isSome &&
    (schwartzZippelRefuteExpDualB eExp2A eExp2B seeds).isSome &&
    (schwartzZippelRefuteExpDualB eExpA eExp2A seeds).isSome &&
    (schwartzZippelRefuteExpDualB eExpSq eLin seeds).isSome &&
    (schwartzZippelRefuteExpDualB eSoftL eSoftR seeds).isNone

  IO.println s!"P0_6:{keyOk},{nanFail},{danglingFail},{fuelFail},{memoOk},{expRatOk},{aciOk},{szOk}"
"""
    out = _run_lean_stdin(snippet)
    assert "P0_6:true,true,true,true,true,true,true,true" in out, out


def test_p0_8_benign_write_multi_write_fails_closed():
    """P0-8: `writeValMap` maps a location with two distinct `Arg`s to `some none`, forcing
    `benignRaceCheck` to fail closed to strict disjointness."""
    snippet = """
import AIRLean.Prove.BenignWrite

open AIRLean.Prove AIRLean.Symb AIRLean.Sem.Group

private def mkSum (l : Loc) (ws : Array (Loc × Arg)) : TSum :=
  { endAt := .done
    th := default
    writes := ws
    reads := {}
    wset := ({} : Std.HashSet Loc).insert l
    wcond := ({} : Std.HashMap Loc Arg).insert l (.imm 1)
    rcond := {}
    regions := #[]
    obls := #[] }

#eval do
  let l : Loc := ⟨1, 0, 0⟩
  let sUnique := mkSum l #[(l, .imm 7), (l, .imm 7)]
  let sConflict := mkSum l #[(l, .imm 5), (l, .imm 7)]
  let sOther := mkSum l #[(l, .imm 7)]
  let mapOk :=
    (writeValMap sUnique).get? l == some (some (Arg.imm 7)) &&
    (writeValMap sConflict).get? l == some none &&
    ((writeValMap sConflict).get? l).join == none
  let d : Dag := {}
  let okSame := match (benignRaceCheck #[sUnique, sOther]).run d with
    | .ok (obls, _) => obls.isEmpty
    | .error _ => false
  -- Even though last write of sConflict is .imm 7 == sOther's .imm 7, earlier .imm 5 forces fail-closed!
  let rejConflict := match (benignRaceCheck #[sConflict, sOther]).run d with
    | .error _ => true
    | .ok _ => false
  IO.println s!"P0_8:{mapOk},{okSame},{rejConflict}"
"""
    out = _run_lean_stdin(snippet)
    assert "P0_8:true,true,true" in out, out


def test_t1_bug4_redundant_barrier_write_regions_and_space_filter():
    """T1-bug4: `ThreadFp.writeRegions` fails closed on dynamic writes across reads/writes/regions,
    and `barrierRedundantForSpaceB` checks per-address-space conflicts."""
    snippet = """
import AIRLean.Prove.RedundantBarrier

open AIRLean.Sem.Group (Loc)
open AIRLean.Prove.RedundantBarrier

def loc (sp al off : Nat) : Loc := { space := sp, alloc := al, off := off }

#eval do
  -- 1. Dynamic write region in (3, 0) conflicts with read, write, read-region, and write-region in (3, 0)
  let e1DynW : IntervalFp := #[
    { writeRegions := [(3, 0)] },
    {}
  ]
  let e2Read : IntervalFp := #[{}, { reads := [loc 3 0 8] }]
  let e2Write : IntervalFp := #[{}, { writes := [loc 3 0 8] }]
  let e2RegR : IntervalFp := #[{}, { regions := [(3, 0)] }]
  let e2RegW : IntervalFp := #[{}, { writeRegions := [(3, 0)] }]
  let e2Other : IntervalFp := #[{}, { reads := [loc 3 1 0], writeRegions := [(3, 1)] }]
  let dynOk :=
    !(barrierRedundantB e1DynW e2Read) &&
    !(barrierRedundantB e1DynW e2Write) &&
    !(barrierRedundantB e1DynW e2RegR) &&
    !(barrierRedundantB e1DynW e2RegW) &&
    barrierRedundantB e1DynW e2Other

  -- 2. Per-address-space filtering: device conflict (space 1) vs threadgroup barrier (space 3)
  let e1Dev : IntervalFp := #[{ writes := [loc 1 0 0] }, {}]
  let e2Dev : IntervalFp := #[{}, { reads := [loc 1 0 0] }]
  let spaceOk :=
    !(barrierRedundantB e1Dev e2Dev) &&
    barrierRedundantForSpaceB (memFlagsMatchSpace 2) e1Dev e2Dev &&
    !(barrierRedundantForSpaceB (memFlagsMatchSpace 1) e1Dev e2Dev) &&
    !(barrierRedundantForSpaceB (memFlagsMatchSpace 3) e1Dev e2Dev) &&
    (barrierRedundantForSpaceB (fun _ => true) e1Dev e2Dev == barrierRedundantB e1Dev e2Dev)

  IO.println s!"T1_BUG4:{dynOk},{spaceOk}"
"""
    out = _run_lean_stdin(snippet)
    assert "T1_BUG4:true,true" in out, out


def test_p0_9_assumptions_trust_seal_guards_and_provecheck_backing_bufs():
    """P0-9 & P0-7: 25 canonical IDs (`A-OPAQUE-POINTWISE`), `"prove"` arm in `Trust.forFinding`
    and `Seal.allowed`, `TriggerState.violated` blocks `CONFIRMED`/`DEFINITE`, `multiBackingBufs`
    refinement, `backingBufs` disjoint-bufs emission, and `StatementsAudit` closure checks."""
    snippet = """
import AIRLean.Verdict.Assumptions
import AIRLean.Verdict.Trust
import AIRLean.Verdict.Seal
import AIRLean.Verdict.Guards
import Cmd.ProveCheck

open Lean AIRLean.Verdict AIRLean.Verdict.Assumptions AIRLean.Verdict.Trust
open AIRLean.Prove AIRLean.Cmd.ProveCheck

#eval do
  -- 1. 25 canonical assumption IDs including A-OPAQUE-POINTWISE
  let regOk :=
    Assumptions.registry.length == 25 &&
    Assumptions.isKnown "A-OPAQUE-POINTWISE" &&
    (TriggerState.violated.toJson == Json.str "violated")

  -- 2. Explicit "prove" arm in Trust.forFinding and Seal.allowed
  let trIdeal := Trust.forFinding "prove" "equiv" "ideal-real"
  let trExact := Trust.forFinding "prove" "prove" "prove"
  let proveClaim : Seal.Claim := {
    source := "prove", kind := "equiv", tier := Seal.DEFINITE,
    kernel := "k", line := none, rule := "ideal-real", observed := "", hasThread := false
  }
  let proveArmOk :=
    trIdeal.decider == "proveCheck" &&
    trIdeal.assumptions.contains "A-IDEAL-REAL" &&
    trIdeal.assumptions.contains "A-PROVE-DISJOINT-BUFS" &&
    trIdeal.assumptions.contains "A-OPAQUE-POINTWISE" &&
    trExact.decider == "proveCheck" &&
    trExact.assumptions.contains "A-PROVE-DISJOINT-BUFS" &&
    trExact.assumptions.contains "A-OPAQUE-POINTWISE" &&
    Seal.allowed proveClaim == [("proveCheck", "prove")]

  -- 3. refineOne for A-PROVE-DISJOINT-BUFS + .violated blocks CONFIRMED / DEFINITE
  let rfAliased : RuntimeFacts := { aliasedBuffers := true, multiBackingBufs := true }
  let rfSingle : RuntimeFacts := { aliasedBuffers := false, multiBackingBufs := false }
  let rfMulti : RuntimeFacts := { aliasedBuffers := false, multiBackingBufs := true }
  let trViolated := Trust.forFindingWith "prove" "equiv" "ideal-real" false (some rfAliased)
  let fDef : Finding := {
    kind := "equiv", tier := DEFINITE, kernel := "k", message := "m", origin := "",
    address := .null, thread := .null, otherThread := .null,
    details := Json.mkObj [("trust", trViolated.toJson)]
  }
  let fConf : Finding := { fDef with tier := CONFIRMED }
  let violatedOk :=
    Trust.refineOne rfAliased "A-PROVE-DISJOINT-BUFS" .triggered == TriggerState.violated &&
    Trust.refineOne rfSingle "A-PROVE-DISJOINT-BUFS" .triggered == TriggerState.notApplicable &&
    Trust.refineOne rfMulti "A-PROVE-DISJOINT-BUFS" .triggered == TriggerState.triggered &&
    Trust.gateTier trViolated CONFIRMED == SUSPECT &&
    Trust.gateTier trViolated DEFINITE == SUSPECT &&
    assumptionGate fDef trViolated.assumptionStates == (true, SUSPECT) &&
    assumptionGate fConf trViolated.assumptionStates == (true, SUSPECT) &&
    assumptionGateJson fDef == (true, SUSPECT) &&
    assumptionGateJson fConf == (true, SUSPECT)

  -- 4. ProveCheck.backingBufs: 2 backing bufs + unrelated alias STILL emits A-PROVE-DISJOINT-BUFS;
  --    1 backing buf + aliased view omits A-PROVE-DISJOINT-BUFS.
  let bA : Buf := { slot := 0, name := "a", ty := .int 32 false, count := 1 }
  let bOut : Buf := { slot := 1, name := "out", ty := .int 32 false, count := 1 }
  let spTwoWithAlias : Spec := { bufs := #[bA, bOut], aliases := [("out_view", "out", 0)] }
  let spOneWithView : Spec := { bufs := #[bA, bOut], aliases := [("out", "a", 0)] }
  let backingOk :=
    (ProveCheck.backingBufs spTwoWithAlias).size == 2 &&
    !(ProveCheck.assumptionFields spTwoWithAlias).isEmpty &&
    (ProveCheck.backingBufs spOneWithView).size == 1 &&
    (ProveCheck.assumptionFields spOneWithView).isEmpty

  IO.println s!"P0_9:{regOk},{proveArmOk},{violatedOk},{backingOk}"
"""
    out = _run_lean_stdin(snippet)
    assert "P0_9:true,true,true,true" in out, out


def test_statements_audit_contains_trusted_closure_and_cited_theorems_checks():
    """Verify `lean/StatementsAudit.lean` implements the one-way `TrustedClosure` check
    and audits `AIRLean.Verdict.Trust.citedTheorems`."""
    text = (LEAN_DIR / "StatementsAudit.lean").read_text(encoding="utf-8")
    for required in (
        "def isCoreModule",
        "def isUntrustedRuntimeConst",
        "private partial def findUntrustedDep",
        "TrustedClosure",
        "AIRLean.Verdict.Trust.citedTheorems",
    ):
        assert required in text, f"missing {required!r} in StatementsAudit.lean"


def test_provecheck_source_enforces_asymmetric_empty_writes_and_vacuous_unknown():
    """Verify `lean/Cmd/ProveCheck.lean` enforces `asymmetricEmptyWrites` in both equiv paths
    and fails closed with `vacuous: unknown` unless `--allow-unproven-sat`."""
    text = (LEAN_DIR / "Cmd" / "ProveCheck.lean").read_text(encoding="utf-8")
    assert text.count("if s.asymmetricEmptyWrites && !sp.allowNoop then") == 2
    assert '"--allow-unproven-sat"' in text
    assert '("vacuous", Json.str "unknown")' in text
    assert "defaultExpDualSeeds" in text
    assert "dagPairToExpReal?" in text
    assert "schwartzZippelRefuteExpDualB" in text
