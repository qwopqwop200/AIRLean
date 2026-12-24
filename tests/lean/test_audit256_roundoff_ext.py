"""Audit 256 / W7-A tests for extended round-off envelopes and `Sem.Float` bridge:
- `AIRLean.Prove.RoundoffExt`:
  - `DyAffine` (Daisy correlated affine forms with exact `x - x = 0` cancellation and O(1)
    diagonal quadratic midpoint shift `ε_i^2 ∈ [0, 1]`),
  - `DyEst.inv?` / `DyEst.div?` (outward-rounded GCD-free dyadic reciprocal verified by
    multiplication and `0 ∉ [implLo, implHi]`),
  - `DyEst.sqrt?` (guarded `implLo ≥ 0` + verified dyadic square-root enclosure witness),
  - `DyEst.approxUlp` / `DyEst.approxUlpFmt` (`k`-ULP approximate op bound),
  - `DyEst.permInvariantSum` (`m`-way unordered sum syntactically invariant under `List.Perm`),
  - `DyEst.tighten` / `DyEst.tightenDual` (Frama-C Numerors bidirectional `absErr ↔ relErr`),
  - `RoundDir` (`rne | rtz | rtp | rtn`) + `Dy.dirUnitRoundoff` + `DyEst.roundDir`,
  - `checkDichotomyB` (Gappa certified interval dichotomy cover checker).
- `AIRLean.Prove.RoundoffBridge`:
  - Format parameter bridges (`dy_unitRoundoff_eq_half_ulp`, `dy_subnormalEta_eq_half_minSubnormal`,
    `dy_ftzTau_eq_minNormal`, `dy_maxFinite_eq_format`, `dy_rneOverflow_eq_format`),
  - Apple Silicon `Sem.Float.roundBf` flush bound (`2^-126`) and `2^-127` refutation of `2^-134`,
  - End-to-end `roundE` / `fz32` / `roundBf` / `fmaRoundFmtChecked?` discharge theorems.
"""
from __future__ import annotations

import functools
import importlib.util
import re
import subprocess
from pathlib import Path

import pytest

REPO_ROOT = Path(__file__).resolve().parents[2]
LEAN_DIR = REPO_ROOT / "lean"

pytestmark = pytest.mark.lean

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

NEW_MODULES = [
    ("AIRLean.Prove.RoundoffExt", LEAN_DIR / "AIRLean" / "Prove" / "RoundoffExt.lean"),
    ("AIRLean.Prove.RoundoffBridge", LEAN_DIR / "AIRLean" / "Prove" / "RoundoffBridge.lean"),
]


@functools.cache
def _ensure_roundoff_oleans() -> None:
    """Build only the 2 new roundoff Lean modules if missing or stale."""
    need: list[str] = []
    for mod, src in NEW_MODULES:
        olean = LEAN_DIR / ".lake" / "build" / "lib" / "lean" / Path(*mod.split(".")).with_suffix(".olean")
        if not olean.is_file() or olean.stat().st_mtime < src.stat().st_mtime:
            need.append(mod)
    if need:
        r = subprocess.run(
            ["lake", "build", *need],
            cwd=LEAN_DIR,
            capture_output=True,
            text=True,
            timeout=300,
        )
        assert r.returncode == 0, r.stdout + "\n" + r.stderr


def _run_lean_stdin(snippet: str) -> str:
    _ensure_roundoff_oleans()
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


def test_dyaffine_cancellation_and_diagonal_quadratic_shift():
    """`DyAffine` performs exact correlated linear cancellation (`x - x = 0`, `(x + y) - x = y`)
    and Daisy's O(1) diagonal quadratic midpoint shift (`[-1, 1]^2 = [0, 1]` exact)."""
    snippet = """
import AIRLean.Prove.RoundoffExt

open AIRLean.Prove

private def checkDyAffine : Bool :=
  let x := DyAffine.var 0 (Dy.ofInt (-1)) (Dy.ofInt 1)   -- 0 + 1*ε_0
  let y := DyAffine.var 1 (Dy.ofInt 2) (Dy.ofInt 6)      -- 4 + 2*ε_1
  let z := DyAffine.var 0 (Dy.ofInt 0) (Dy.ofInt 2)      -- 1 + 1*ε_0

  -- 1. Exact self-cancellation: x - x = 0 with empty noise and exact [0, 0] interval
  let diffXX := x.sub x
  let selfCancelOk :=
    diffXX.x0.toRat == (0 : Rat) &&
    diffXX.noise.isEmpty &&
    diffXX.rem == Dy.zero &&
    diffXX.toInterval.1.toRat == (0 : Rat) &&
    diffXX.toInterval.2.toRat == (0 : Rat)

  -- 2. Correlated cancellation: (x + y) - x recovers exact y interval [2, 6]
  let cancelXY := (x.add y).sub x
  let corrCancelOk :=
    cancelXY.toInterval.1.toRat == (2 : Rat) &&
    cancelXY.toInterval.2.toRat == (6 : Rat) &&
    cancelXY.noise.length == 1

  -- 3. Diagonal quadratic midpoint shift: [-1, 1] * [-1, 1] = [0, 1] EXACT!
  let xSq := x.mul x
  let diagUnitOk :=
    xSq.x0.toRat == (1 / 2 : Rat) &&
    xSq.rem.toRat == (1 / 2 : Rat) &&
    xSq.noise.isEmpty &&
    xSq.toInterval.1.toRat == (0 : Rat) &&
    xSq.toInterval.2.toRat == (1 : Rat)

  -- 4. Diagonal shift on [0, 2] * [0, 2]: center 3/2, noise [(0, 2)], rem 1/2 => [-1, 4]
  let zSq := z.mul z
  let diagShiftOk :=
    zSq.x0.toRat == (3 / 2 : Rat) &&
    zSq.rem.toRat == (1 / 2 : Rat) &&
    zSq.toInterval.1.toRat == (-1 : Rat) &&
    zSq.toInterval.2.toRat == (4 : Rat)

  -- 5. Off-diagonal independent product [-1, 1] * [-1, 1] (different noise indices 0 vs 2) => [-1, 1]
  let w := DyAffine.var 2 (Dy.ofInt (-1)) (Dy.ofInt 1)
  let xw := x.mul w
  let offDiagOk :=
    xw.x0.toRat == (0 : Rat) &&
    xw.rem.toRat == (1 : Rat) &&
    xw.toInterval.1.toRat == (-1 : Rat) &&
    xw.toInterval.2.toRat == (1 : Rat)

  -- 6. Negation and const
  let negY := y.neg
  let negOk := negY.toInterval.1.toRat == (-6 : Rat) && negY.toInterval.2.toRat == (-2 : Rat)
  let c3 := DyAffine.const (Dy.ofInt 3)
  let constOk := c3.toInterval.1.toRat == (3 : Rat) && c3.toInterval.2.toRat == (3 : Rat)

  selfCancelOk && corrCancelOk && diagUnitOk && diagShiftOk && offDiagOk && negOk && constOk

#eval checkDyAffine
"""
    out = _run_lean_stdin(snippet)
    assert "true" in out, out


def test_dyest_inv_div_sqrt_and_guards():
    """`DyEst.inv?`, `DyEst.div?`, and `DyEst.sqrt?` compute tight outward-rounded verified
    enclosures on valid domains and fail closed (`none`) when `0 ∈ [implLo, implHi]` or
    `implLo < 0`."""
    snippet = """
import AIRLean.Prove.RoundoffExt

open AIRLean.Prove AIRLean.IR

private def checkInvDivSqrt : Bool :=
  -- 1. Positive reciprocal [2, 4] -> [1/4, 1/2], exact zero error
  let pos := DyEst.var (Dy.ofInt 2) (Dy.ofInt 4)
  let invPosOk := match pos.inv? 32 with
    | some e =>
      e.lo.leB ⟨1, -2⟩ && (⟨1, -2⟩ : Dy).leB e.lo &&
      e.hi.leB ⟨1, -1⟩ && (⟨1, -1⟩ : Dy).leB e.hi &&
      e.absErr.toRat == (0 : Rat) && e.relErr.toRat == (0 : Rat)
    | none => false

  -- 2. Negative reciprocal [-4, -2] -> [-1/2, -1/4]
  let neg := DyEst.var (Dy.ofInt (-4)) (Dy.ofInt (-2))
  let invNegOk := match neg.inv? 32 with
    | some e =>
      e.lo.toRat == (-1 / 2 : Rat) && e.hi.toRat == (-1 / 4 : Rat)
    | none => false

  -- 3. Zero-guard failures: [-1, 1], [0, 2], and positive exact [1/16, 1] with absErr = 1/8 (implLo < 0!)
  let straddle := DyEst.var (Dy.ofInt (-1)) (Dy.ofInt 1)
  let touchZero := DyEst.var Dy.zero (Dy.ofInt 2)
  let noisyZero : DyEst := { lo := ⟨1, -4⟩, hi := Dy.one, absErr := ⟨1, -3⟩, relErr := Dy.zero }
  let invFailClosed :=
    straddle.inv?.isNone &&
    touchZero.inv?.isNone &&
    noisyZero.inv?.isNone

  -- 4. Division [1, 2] / [2, 4] (with fp32 rounding on denominator)
  let num := DyEst.var Dy.one (Dy.ofInt 2)
  let denNoisy := pos.roundFmt .float false
  let divOk := match num.div? denNoisy 48 with
    | some q =>
      q.lo.leB ⟨1, -2⟩ && Dy.one.leB q.hi &&
      q.withinTolB (Dy.pow2 (-20)) (Dy.pow2 (-20))
    | none => false
  let divFailClosed := (num.div? straddle).isNone

  -- 5. Positive sqrt [4, 9] -> [2, 3], and narrow sqrt [4, 4 + 1/16] halves relErr!
  let s49 := DyEst.var (Dy.ofInt 4) (Dy.ofInt 9)
  let sqrtExactOk := match s49.sqrt? 24 with
    | some s => s.lo.toRat == (2 : Rat) && s.hi.toRat == (3 : Rat)
    | none => false
  let narrow : DyEst := { lo := Dy.ofInt 4, hi := ⟨65, -4⟩, absErr := Dy.zero, relErr := Dy.pow2 (-20) }
  let sqrtHalvesRelOk := match narrow.sqrt? 24 with
    | some s =>
      -- relErr should strictly decrease (roughly halved, well below 3/4 * 2^-20)
      s.relErr.ltB (⟨3, -22⟩ : Dy)
    | none => false

  -- 6. Zero-touching sqrt [0, 4] succeeds via Hölder-1/2 fallback; negative implLo fails closed
  let zeroTouch : DyEst := { lo := Dy.zero, hi := Dy.ofInt 4, absErr := Dy.pow2 (-20), relErr := Dy.zero }
  let zeroTouchOk :=
    match (DyEst.var Dy.zero (Dy.ofInt 4)).sqrt? 16 with
    | some s => s.lo.toRat == (0 : Rat) && s.hi.toRat == (2 : Rat) && s.absErr.toRat == (0 : Rat)
    | none => false
  -- Note: zeroTouch has implLo = 0 - 2^-20 < 0, so sqrt? MUST reject it (impl could be negative!)
  let negImplFailClosed := zeroTouch.sqrt?.isNone && (DyEst.var (Dy.ofInt (-1)) (Dy.ofInt 4)).sqrt?.isNone

  invPosOk && invNegOk && invFailClosed && divOk && divFailClosed &&
    sqrtExactOk && sqrtHalvesRelOk && zeroTouchOk && negImplFailClosed

#eval checkInvDivSqrt
"""
    out = _run_lean_stdin(snippet)
    assert "true" in out, out


def test_dyest_approx_ulp_perm_sum_tighten_and_round_dir():
    """Tests `approxUlp`, `permInvariantSum` (exact equality across all 6 permutations of 3
    operands), `tighten` / `tightenDual`, and `RoundDir` (`rne`/`rtz`/`rtp`/`rtn`)."""
    snippet = """
import AIRLean.Prove.RoundoffExt

open AIRLean.Prove AIRLean.IR

private def checkCombos : Bool :=
  let e1 := (DyEst.var (Dy.ofInt 1) (Dy.ofInt 2)).roundFmt .float false
  let e2 := (DyEst.var (Dy.ofInt 3) (Dy.ofInt 5)).roundFmt .float false
  let e3 := (DyEst.var (Dy.ofInt (-2)) (Dy.ofInt 4)).roundFmt .float false
  let u := Dy.unitRoundoff .float
  let eta := Dy.appleRoundEta .float true

  -- 1. permInvariantSum is LITERALLY equal across all 6 permutations of [e1, e2, e3]
  let s123 := DyEst.permInvariantSum [e1, e2, e3] u eta
  let perms := [
    [e1, e3, e2], [e2, e1, e3], [e2, e3, e1], [e3, e1, e2], [e3, e2, e1]
  ]
  let permEqOk := perms.all fun ps => DyEst.permInvariantSum ps u eta == s123
  let permTolOk :=
    s123.lo.toRat == (2 : Rat) &&
    s123.hi.toRat == (11 : Rat) &&
    s123.withinTolB (Dy.pow2 (-18)) Dy.zero &&
    !(s123.withinTolB (Dy.pow2 (-30)) Dy.zero)

  -- 2. approxUlp: k = 1 matches appleRoundFmt; k = 4 (e.g. 2-ULP fast_sqrt) has 4x larger error
  let r1 := e1.approxUlpFmt 1 .float true
  let r4 := e1.approxUlpFmt 4 .float true
  let rBase := e1.appleRoundFmt .float true
  let approxOk :=
    r1.relErr.toRat == rBase.relErr.toRat &&
    r1.absErr.toRat == rBase.absErr.toRat &&
    r1.relErr.ltB r4.relErr &&
    r4.withinTolB (Dy.pow2 (-120)) (Dy.pow2 (-20)) &&
    !(r4.withinTolB (Dy.pow2 (-120)) (Dy.pow2 (-23)))

  -- 3. tighten (absErr -> relErr when minAbs > 0; relErr -> absErr when preferRel = false)
  let noisy : DyEst := { lo := Dy.ofInt 4, hi := Dy.ofInt 8, absErr := Dy.pow2 (-20), relErr := Dy.pow2 (-22) }
  let tRel := noisy.tighten true 32
  let tAbs := noisy.tighten false 32
  let tZero := e3.tighten true 32  -- 0 in [-2, 4] => minAbs = 0 => unchanged
  let tightenOk :=
    tRel.absErr == Dy.zero &&
    tRel.relErr.toRat == (Dy.pow2 (-22)).toRat + (Dy.pow2 (-22)).toRat &&
    tAbs.relErr == Dy.zero &&
    tAbs.absErr.toRat == noisy.totalErr.toRat &&
    tZero == e3

  -- 4. tightenDual bidirectional narrowing: relCap tightens loose absCap, then abs1 tightens loose relCap!
  let (aDual, rDual) := noisy.tightenDual (Dy.ofInt 10) (Dy.pow2 (-10)) 32
  let (aDual2, rDual2) := noisy.tightenDual (Dy.pow2 (-16)) (Dy.ofInt 1) 32
  let dualOk :=
    aDual.ltB (Dy.ofInt 1) &&          -- narrowed from 10 down to totalErr (~3 * 2^-20)
    rDual.ltB (Dy.pow2 (-10)) &&       -- narrowed from 2^-10 down to totalErr / 4
    aDual2.ltB (Dy.pow2 (-16)) &&      -- narrowed by noisy.totalErr
    rDual2.ltB (Dy.pow2 (-18))         -- narrowed from 1 down to totalErr / 4

  -- 5. Directed rounding modes RoundDir: rne uses u, rtz/rtp/rtn use 2*u
  let x := DyEst.var (Dy.ofInt 1) (Dy.ofInt 2)
  let dRne := x.roundDir .rne .half false
  let dRtz := x.roundDir .rtz .half false
  let dRtp := x.roundDir .rtp .half false
  let dRtn := x.roundDir .rtn .half false
  let dirOk :=
    (Dy.dirUnitRoundoff .rne .half).toRat == (Dy.unitRoundoff .half).toRat &&
    (Dy.dirUnitRoundoff .rtz .half).toRat == 2 * (Dy.unitRoundoff .half).toRat &&
    (Dy.dirUnitRoundoff .rtp .half).toRat == 2 * (Dy.unitRoundoff .half).toRat &&
    (Dy.dirUnitRoundoff .rtn .half).toRat == 2 * (Dy.unitRoundoff .half).toRat &&
    dRne.withinTolB (Dy.pow2 (-24)) (Dy.pow2 (-11)) &&
    !(dRtz.withinTolB (Dy.pow2 (-24)) (Dy.pow2 (-11))) &&
    dRtz.withinTolB (Dy.pow2 (-23)) (Dy.pow2 (-10)) &&
    dRtp == dRtz && dRtn == dRtz

  permEqOk && permTolOk && approxOk && tightenOk && dualOk && dirOk

#eval checkCombos
"""
    out = _run_lean_stdin(snippet)
    assert "true" in out, out


def test_gappa_dichotomy_cover_checker():
    """`checkDichotomyB` accepts valid contiguous/overlapping covers, rejects gaps/empty/uncovered
    endpoints/inverted boxes/failing predicates, and enables tighter tolerance proofs via interval
    splitting."""
    snippet = """
import AIRLean.Prove.RoundoffExt

open AIRLean.Prove AIRLean.IR

private def checkDichotomy : Bool :=
  let lo := Dy.ofInt 0
  let hi := Dy.ofInt 1
  let half : Dy := ⟨1, -1⟩
  let qtr : Dy := ⟨1, -2⟩
  let threeQtr : Dy := ⟨3, -2⟩
  let alwaysTrue : Dy → Dy → Bool := fun _ _ => true

  -- 1. Valid covers (contiguous and overlapping)
  let validContig := checkDichotomyB lo hi [(lo, half), (half, hi)] alwaysTrue
  let validOverlap := checkDichotomyB lo hi [(⟨-1, -2⟩, threeQtr), (qtr, ⟨5, -2⟩)] alwaysTrue

  -- 2. Invalid covers MUST fail
  let badEmpty := !(checkDichotomyB lo hi [] alwaysTrue)
  let badGap := !(checkDichotomyB lo hi [(lo, qtr), (half, hi)] alwaysTrue)
  let badStart := !(checkDichotomyB lo hi [(qtr, hi)] alwaysTrue)
  let badEnd := !(checkDichotomyB lo hi [(lo, threeQtr)] alwaysTrue)
  let badInverted := !(checkDichotomyB lo hi [(lo, half), (hi, half), (half, hi)] alwaysTrue)
  let badPred := !(checkDichotomyB lo hi [(lo, half), (half, hi)] (fun a _ => a.leB lo))

  -- 3. Practical Gappa dichotomy win: x * (1 - x) or (x - 1) + 1 in fp16 on [1, 4]
  -- Evaluate f(x) = round_f16(x) * round_f16(1 / x) vs tight abs tolerance 2^-8:
  -- Single box [1, 4] has large worst-case product width, while 4 sub-boxes shrink error!
  let build : Dy → Dy → DyEst := fun a b =>
    let x := DyEst.var a b
    let x16 := x.roundFmt .half false
    match x16.inv? 32 with
    | some invX => (x16.mul invX).roundFmt .half false
    | none => DyEst.var (Dy.ofInt (-100)) (Dy.ofInt 100)
  let tightAtol : Dy := ⟨5, -10⟩   -- 5 / 1024 ≈ 0.00488
  let singleFails := !((build (Dy.ofInt 1) (Dy.ofInt 4)).withinTolB tightAtol Dy.zero)
  let splits : List (Dy × Dy) := [
    (Dy.ofInt 1, ⟨3, -1⟩),
    (⟨3, -1⟩, Dy.ofInt 2),
    (Dy.ofInt 2, Dy.ofInt 3),
    (Dy.ofInt 3, Dy.ofInt 4)
  ]
  let splitPasses := checkDichotomyB (Dy.ofInt 1) (Dy.ofInt 4) splits
    (fun a b => (build a b).withinTolB tightAtol Dy.zero)

  validContig && validOverlap && badEmpty && badGap && badStart && badEnd &&
    badInverted && badPred && singleFails && splitPasses

#eval checkDichotomy
"""
    out = _run_lean_stdin(snippet)
    assert "true" in out, out


def test_roundoff_bridge_sem_float_and_apple_bfloat():
    """Tests executable `RoundoffBridge` semantics against `Sem.Float.roundE`, `Sem.Float.roundBf`,
    `Sem.Float.fz32`, `DyEst.roundFmtChecked?`, and `DyEst.fmaRoundFmtChecked?`, including the
    Apple Silicon `bfloat` flush at `2^-127`."""
    snippet = """
import AIRLean.Prove.RoundoffBridge

open AIRLean.Prove AIRLean.IR AIRLean.Sem

private def checkBridge : Bool :=
  -- 1. Apple bfloat flush at x = 2^-127: roundBf returns 0, error is 2^-127 <= 2^-126 (appleRoundEta),
  --    while 2^-127 strictly exceeds u * 2^-127 + 2^-134 (naive IEEE subnormalEta)!
  let bfBits := Float.roundBf false 1 (-127) false
  let bfRat := floatBitsToRat? .bfloat bfBits
  let x127 := signedDyRat false 1 (-127)
  let err127 := (0 - x127).abs
  let appleBound := (Dy.unitRoundoff .bfloat).toRat * x127.abs + (Dy.appleRoundEta .bfloat false).toRat
  let ieeeBound := (Dy.unitRoundoff .bfloat).toRat * x127.abs + (Dy.subnormalEta .bfloat).toRat
  let bfFlushOk :=
    bfBits == 0 &&
    bfRat == some (0 : Rat) &&
    decide (err127 ≤ appleBound) &&
    !(decide (err127 ≤ ieeeBound))

  -- 2. roundE normal + subnormal + binade carry across half, bfloat, float, double
  let checkRoundEOne (fk : FKind) (ng : Bool) (m : UInt64) (e : Int) : Bool :=
    match floatBitsToRat? fk (Float.roundE fk ng m e false) with
    | none => false
    | some impl' =>
      let x := signedDyRat ng m.toNat e
      decide ((impl' - x).abs ≤ (Dy.unitRoundoff fk).toRat * x.abs + (Dy.subnormalEta fk).toRat)
  let roundEOk :=
    checkRoundEOne .half false 3 (-1) &&          -- 1.5 exact
    checkRoundEOne .half true 4095 (-11) &&       -- rounds up across binade (carry!)
    checkRoundEOne .half false 1 (-25) &&         -- half-way subnormal
    checkRoundEOne .half false 65519 0 &&         -- max non-overflowing integer < 65520
    checkRoundEOne .bfloat false 511 (-8) &&      -- carry across binade in bfloat
    checkRoundEOne .float true 16777217 (-23) &&  -- fp32 rounding
    checkRoundEOne .double false 9007199254740993 (-52)

  -- 3. roundFmtChecked? overflow gate: 65519 succeeds in half, 65520 returns none (fails closed!)
  let okHalf := (DyEst.const (Dy.ofInt 65519)).roundFmtChecked? .half false
  let ovfHalf := (DyEst.const (Dy.ofInt 65520)).roundFmtChecked? .half false
  let ovfGateOk := okHalf.isSome && ovfHalf.isNone

  -- 4. fmaRoundFmtChecked? for bfloat viaF32: succeeds on normal range, fails closed above bf16 rneOverflow
  let fmaOk := (DyEst.var (Dy.ofInt 1) (Dy.ofInt 100)).fmaRoundFmtChecked? .bfloat true
  let fmaOvf := (DyEst.const (Dy.rneOverflow .bfloat)).fmaRoundFmtChecked? .bfloat true
  let fmaGateOk := fmaOk.isSome && fmaOvf.isNone

  bfFlushOk && roundEOk && ovfGateOk && fmaGateOk

#eval checkBridge
"""
    out = _run_lean_stdin(snippet)
    assert "true" in out, out


def test_axioms_and_forbidden_clean():
    """Every headline theorem in `RoundoffExt` and `RoundoffBridge` depends only on the 3 standard
    Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), passes `scripts/lean_forbidden.py`,
    and contains zero `partial def`."""
    snippet = """
import AIRLean.Prove.RoundoffExt
import AIRLean.Prove.RoundoffBridge

#print axioms AIRLean.Prove.DyAffine.const_sound
#print axioms AIRLean.Prove.DyAffine.var_sound
#print axioms AIRLean.Prove.DyAffine.neg_sound
#print axioms AIRLean.Prove.DyAffine.add_sound
#print axioms AIRLean.Prove.DyAffine.sub_sound
#print axioms AIRLean.Prove.DyAffine.sub_self_zero
#print axioms AIRLean.Prove.DyAffine.mul_sound
#print axioms AIRLean.Prove.DyAffine.toInterval_sound

#print axioms AIRLean.Prove.DyEst.inv?_sound
#print axioms AIRLean.Prove.DyEst.div?_sound
#print axioms AIRLean.Prove.DyEst.sqrt?_sound
#print axioms AIRLean.Prove.DyEst.approxUlp_sound
#print axioms AIRLean.Prove.DyEst.approxUlpFmt_sound
#print axioms AIRLean.Prove.DyEst.permInvariantSum_perm
#print axioms AIRLean.Prove.DyEst.permInvariantSum_sound
#print axioms AIRLean.Prove.DyEst.tighten_sound
#print axioms AIRLean.Prove.DyEst.tightenDual_sound
#print axioms AIRLean.Prove.DyEst.roundDir_sound

#print axioms AIRLean.Prove.checkDichotomyB_sound
#print axioms AIRLean.Prove.checkDichotomyB_withinTol_sound

#print axioms AIRLean.Prove.dy_unitRoundoff_eq_half_ulp
#print axioms AIRLean.Prove.dy_unitRoundoff_eq_fmt_prec
#print axioms AIRLean.Prove.dy_subnormalEta_eq_half_minSubnormal
#print axioms AIRLean.Prove.dy_ftzTau_eq_minNormal
#print axioms AIRLean.Prove.dy_maxFinite_eq_format
#print axioms AIRLean.Prove.dy_rneOverflow_eq_format
#print axioms AIRLean.Prove.roundE_exact_error_bound
#print axioms AIRLean.Prove.apple_bfloat_flush_bound
#print axioms AIRLean.Prove.apple_bfloat_subnormalEta_insufficient
#print axioms AIRLean.Prove.roundBf_exact_error_bound
#print axioms AIRLean.Prove.roundE_fz32_exact_error_bound
#print axioms AIRLean.Prove.roundE_hrnd_of_exact_bound
#print axioms AIRLean.Prove.roundE_fz32_hrnd_bridge
#print axioms AIRLean.Prove.roundBf_hrnd_bridge
#print axioms AIRLean.Prove.fmaRoundFmtChecked?_hrnd_bridge
#print axioms AIRLean.Prove.fmaRoundFmtChecked?_bfloat_viaF32_bridge
"""
    out = _run_lean_stdin(snippet)
    axiom_lines = [ln.strip() for ln in out.splitlines() if "depends on axioms:" in ln]
    assert len(axiom_lines) == 36, out
    for ln in axiom_lines:
        m = re.search(r"\[(.*)\]", ln)
        assert m is not None, ln
        axioms = {a.strip() for a in m.group(1).split(",") if a.strip()}
        bad = axioms - ALLOWED_AXIOMS
        assert not bad, f"Disallowed axiom(s) {bad} in: {ln}"

    # Check scripts/lean_forbidden.py on lean/AIRLean/Prove
    r = subprocess.run(
        ["python3", str(REPO_ROOT / "scripts" / "lean_forbidden.py"), str(LEAN_DIR / "AIRLean" / "Prove")],
        cwd=REPO_ROOT,
        capture_output=True,
        text=True,
        timeout=60,
    )
    assert r.returncode == 0, r.stdout + "\n" + r.stderr

    # Verify zero `partial def` declarations in stripped code of both new Lean files
    spec = importlib.util.spec_from_file_location("lean_forbidden", REPO_ROOT / "scripts" / "lean_forbidden.py")
    assert spec is not None and spec.loader is not None
    lf = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(lf)
    for _, src in NEW_MODULES:
        code = lf.strip(src.read_text(encoding="utf-8"))
        assert not re.search(r"\bpartial\s+def\b", code), f"Found partial def in {src}"
