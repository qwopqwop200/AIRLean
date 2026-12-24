"""Audit 256 / W7-B tests for certified symbolic abstract domains:
- `AIRLean.Symb.DiffBound`: UPPAAL/Muntac certified DBM negative-cycle UNSAT checker & total
  Bellman-Ford cycle finder (`checkNegCycleB`, `checkNegCycleB_unsat`, `findNegCycle?`).
- `AIRLean.Symb.WrappedInterval`: Crab/Navas et al. APLAS'12 wrapped intervals over `BitVec w`
  (`WInt`, `add`, `sub`, `neg`, `join`, `meet`, `exactMeet`, `disjointB`, `crossUnsignedLimitB`,
  `crossSignedLimitB`).
- `AIRLean.Symb.Congruence`: IKOS `Congruence`, Granger `IntervalCongruence.reduce`, and
  GPUVerify `PowerOfTwo` / `StrideMod` domains.
"""
from __future__ import annotations

import functools
import re
import subprocess
from pathlib import Path

import pytest

REPO_ROOT = Path(__file__).resolve().parents[2]
LEAN_DIR = REPO_ROOT / "lean"

pytestmark = pytest.mark.lean

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

NEW_MODULES = [
    ("AIRLean.Symb.DiffBound", LEAN_DIR / "AIRLean" / "Symb" / "DiffBound.lean"),
    ("AIRLean.Symb.WrappedInterval", LEAN_DIR / "AIRLean" / "Symb" / "WrappedInterval.lean"),
    ("AIRLean.Symb.Congruence", LEAN_DIR / "AIRLean" / "Symb" / "Congruence.lean"),
]


@functools.cache
def _ensure_domain_oleans() -> None:
    """Build only the 3 abstract-domain Lean modules if missing or stale."""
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
    _ensure_domain_oleans()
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


def test_diffbound_checker_and_bellman_ford():
    """`checkNegCycleB` accepts valid negative cycles, rejects malformed/non-negative certs,
    and `findNegCycle?` discovers certified negative cycles on UNSAT systems while returning
    `none` on satisfiable difference-constraint systems."""
    snippet = """
import AIRLean.Symb.DiffBound

open AIRLean.Symb

private def checkDiffBound : Bool :=
  -- 1. Self-loop negative cycle: x0 - x0 <= -1
  let csSelf : Array DiffConstraint := #[⟨0, 0, -1⟩]
  let selfOk := checkNegCycleB csSelf [0] && (findNegCycle? csSelf == some [0])

  -- 2. 3-cycle with negative sum: x0 - x1 <= 2, x1 - x2 <= -5, x2 - x0 <= 2 (sum = -1)
  let csTri : Array DiffConstraint := #[⟨0, 1, 2⟩, ⟨1, 2, -5⟩, ⟨2, 0, 2⟩]
  let triCertOk :=
    checkNegCycleB csTri [0, 1, 2] &&
    checkNegCycleB csTri [1, 2, 0] &&
    !(checkNegCycleB csTri []) &&
    !(checkNegCycleB csTri [0, 1]) &&          -- unclosed path
    !(checkNegCycleB csTri [0, 2, 1]) &&       -- broken chain
    !(checkNegCycleB csTri [0, 1, 3])          -- out-of-range index
  let triFound :=
    match findNegCycle? csTri with
    | some cert => checkNegCycleB csTri cert
    | none => false

  -- 3. Zero-weight cycle is satisfiable (x0=0, x1=2, x2=-1): checker rejects, finder returns none
  let csZero : Array DiffConstraint := #[⟨0, 1, -2⟩, ⟨1, 2, 3⟩, ⟨2, 0, -1⟩]
  let zeroOk := !(checkNegCycleB csZero [0, 1, 2]) && (findNegCycle? csZero == none)

  -- 4. Disconnected negative cycle on high variable IDs (5 -> 9 -> 12 -> 5, sum = -2)
  let csDisc : Array DiffConstraint := #[
    ⟨0, 1, 10⟩, ⟨1, 2, 10⟩,
    ⟨5, 9, 3⟩, ⟨9, 12, -7⟩, ⟨12, 5, 2⟩
  ]
  let discOk :=
    match findNegCycle? csDisc with
    | some cert => checkNegCycleB csDisc cert
    | none => false

  -- 5. Empty constraint set
  let emptyOk := findNegCycle? #[] == none

  selfOk && triCertOk && triFound && zeroOk && discOk && emptyOk

#eval checkDiffBound
"""
    out = _run_lean_stdin(snippet)
    assert "true" in out, out


def test_wrapped_interval_exhaustive_bv4_and_bv8():
    """Exhaustively checks `WInt` operations (`const`, `add`, `sub`, `neg`, `join`, `meet`,
    `exactMeet`, `disjointB`, `crossUnsignedLimitB`, `crossSignedLimitB`) over `BitVec 4` and
    wrap-around edge cases on `BitVec 8`."""
    snippet = """
import AIRLean.Symb.WrappedInterval

open AIRLean.Symb

private def allBV4 : List (BitVec 4) :=
  (List.range 16).map (BitVec.ofNat 4)

private def checkWIntOps : Bool :=
  -- Sample wrapped arcs on BitVec 4 (mod 16), including wrap-around and full-coverage pairs
  let arcs : List (WInt 4) := [
    WInt.bot 4,
    WInt.top 4,
    WInt.const 0#4,
    WInt.const 15#4,
    WInt.mkArc 1#4 4#4,      -- [1, 4]
    WInt.mkArc 14#4 2#4,     -- wraps unsigned limit 15 -> 0
    WInt.mkArc 6#4 9#4,      -- wraps signed limit 7 -> -8 (8)
    WInt.mkArc 10#4 5#4,     -- [-6, 5]: wraps unsigned, NOT signed!
    WInt.mkArc 0#4 10#4,     -- overlaps [8, 2] on TWO arcs: [0, 2] and [8, 10]
    WInt.mkArc 8#4 2#4
  ]

  -- 1. Exhaustive soundness of add, sub, neg, join, meet, exactMeet, disjointB on all pairs
  let pairChecks := arcs.all fun a =>
    arcs.all fun b =>
      let addOk := allBV4.all fun x => allBV4.all fun y =>
        !(a.memB x && b.memB y) || (a.add b).memB (x + y)
      let subOk := allBV4.all fun x => allBV4.all fun y =>
        !(a.memB x && b.memB y) || (a.sub b).memB (x - y)
      let negOk := allBV4.all fun x =>
        !(a.memB x) || a.neg.memB (-x)
      let joinOk := allBV4.all fun x =>
        (!(a.memB x) || (a.join b).memB x) &&
        (!(b.memB x) || (a.join b).memB x)
      let meetOk := allBV4.all fun x =>
        !(a.memB x && b.memB x) || (a.meet b).memB x
      let exactMeetOk := allBV4.all fun x =>
        ((a.exactMeet b).any fun iv => iv.memB x) == (a.memB x && b.memB x)
      let disjOk :=
        if a.disjointB b then
          allBV4.all fun x => !(a.memB x && b.memB x)
        else true
      addOk && subOk && negOk && joinOk && meetOk && exactMeetOk && disjOk

  -- 2. Specific precision checks on wrap-around & 2-arc overlap
  let a := WInt.mkArc 0#4 10#4
  let b := WInt.mkArc 8#4 2#4
  let twoArcOk := (a.exactMeet b).length == 2 && (a.join b).isTop
  let disjTrue := (WInt.mkArc 1#4 4#4).disjointB (WInt.mkArc 6#4 9#4)
  let disjFalse := !((WInt.mkArc 14#4 2#4).disjointB (WInt.mkArc 1#4 4#4))

  -- 3. Limit-crossing predicates
  let limitOk :=
    (WInt.mkArc 14#4 2#4).crossUnsignedLimitB &&
    !((WInt.mkArc 14#4 2#4).crossSignedLimitB) &&     -- [-2, 2] does NOT cross signed limit
    (WInt.mkArc 6#4 9#4).crossSignedLimitB &&
    !((WInt.mkArc 6#4 9#4).crossUnsignedLimitB) &&    -- [6, 9] does NOT cross unsigned limit
    !((WInt.mkArc 8#4 7#4).crossSignedLimitB) &&      -- [-8, 7] does NOT cross signed limit
    (WInt.mkArc 8#4 7#4).crossUnsignedLimitB

  -- 4. 8-bit wrap addition: [250, 255] + [4, 6] = [254, 5] (span 7 < 256)
  let w8Add := (WInt.mkArc 250#8 255#8).add (WInt.mkArc 4#8 6#8)
  let w8Ok := !w8Add.isTop && w8Add.start == 254#8 && w8Add.stop == 5#8

  pairChecks && twoArcOk && disjTrue && disjFalse && limitOk && w8Ok

#eval checkWIntOps
"""
    out = _run_lean_stdin(snippet)
    assert "true" in out, out


def test_congruence_granger_reduce_and_pow2_stride():
    """Tests IKOS `Congruence` arithmetic/join/disjointness, Granger `IntervalCongruence.reduce`
    tightening and UNSAT detection, and GPUVerify `PowerOfTwo` / `StrideMod`."""
    snippet = """
import AIRLean.Symb.Congruence

open AIRLean.Symb

private def checkCongruenceAll : Bool :=
  -- 1. Congruence add/sub/mul/join/disjointB
  let c4_1 : Congruence := ⟨4, 1, false⟩
  let c4_3 : Congruence := ⟨4, 3, false⟩
  let c6_2 : Congruence := ⟨6, 2, false⟩
  let cSing3 : Congruence := Congruence.const 3
  let cSing5 : Congruence := Congruence.const 5

  let arithOk :=
    c4_1.add c4_3 == ⟨4, 0, false⟩ &&
    c4_1.sub c4_3 == ⟨4, 2, false⟩ &&
    c4_1.add c6_2 == ⟨2, 1, false⟩ &&
    c4_1.mul c4_3 == ⟨4, 3, false⟩ &&
    (⟨4, 2, false⟩ : Congruence).mul ⟨4, 2, false⟩ == ⟨8, 4, false⟩ &&
    cSing3.mul c4_1 == ⟨12, 3, false⟩ &&
    cSing5.sub cSing3 == Congruence.const 2 &&
    cSing3.sub cSing5 == Congruence.top &&
    c4_1.join c4_3 == ⟨2, 1, false⟩ &&
    cSing3.join (Congruence.const 7) == ⟨4, 3, false⟩

  let disjOk :=
    c4_1.disjointB c4_3 &&
    c4_1.disjointB c6_2 &&             -- gcd(4,6)=2 does not divide |1-2|=1
    !(c4_1.disjointB ⟨6, 3, false⟩) && -- 9 satisfies both 4k+1 and 6k+3
    cSing3.disjointB cSing5 &&
    !(cSing3.disjointB cSing3)

  -- 2. Granger IntervalCongruence.reduce: positive, negative, singleton collapse, and UNSAT
  let ic1 : IntervalCongruence := ⟨2, 12, ⟨4, 1, false⟩, false⟩
  let r1 := ic1.reduce               -- tightens [2, 12] to [5, 9]
  let icNeg : IntervalCongruence := ⟨-6, -2, ⟨4, 1, false⟩, false⟩
  let rNeg := icNeg.reduce           -- tightens [-6, -2] to [-3, -3]
  let icSing : IntervalCongruence := ⟨4, 7, ⟨4, 1, false⟩, false⟩
  let rSing := icSing.reduce         -- tightens [4, 7] to [5, 5] and singleton const 5
  let icUnsat : IntervalCongruence := ⟨2, 4, ⟨4, 1, false⟩, false⟩
  let rUnsat := icUnsat.reduce       -- empty: lo'=5 > hi'=1 => isBot = true
  let icSingUnsat : IntervalCongruence := ⟨10, 20, Congruence.const 5, false⟩
  let rSingUnsat := icSingUnsat.reduce

  let grangerOk :=
    !r1.isBot && r1.lo == 5 && r1.hi == 9 &&
    !rNeg.isBot && rNeg.lo == -3 && rNeg.hi == -3 &&
    !rSing.isBot && rSing.lo == 5 && rSing.hi == 5 && rSing.cong == Congruence.const 5 &&
    rUnsat.isBot &&
    rSingUnsat.isBot

  -- 3. PowerOfTwo & Pow2Abs & StrideMod
  let pow2Set : List Nat := [1, 2, 4, 8, 16, 32, 64]
  let pow2Ok :=
    (List.range 66).all fun n => isPow2B n == pow2Set.contains n
  let log2Ok :=
    exactLog2? 0 == none &&
    exactLog2? 1 == some 0 &&
    exactLog2? 32 == some 5 &&
    exactLog2? 48 == none
  let absOk :=
    Pow2Abs.ofNat 16 == Pow2Abs.exact 4 &&
    (Pow2Abs.exact 3).mul (Pow2Abs.exact 5) == Pow2Abs.exact 8 &&
    (Pow2Abs.exact 3).join (Pow2Abs.exact 5) == Pow2Abs.anyPow2 &&
    (Pow2Abs.exact 4).join (Pow2Abs.exact 4) == Pow2Abs.exact 4
  let strideOk :=
    (StrideMod.toCongruence 4 1).disjointB (StrideMod.toCongruence 8 3) &&
    !((StrideMod.toCongruence 4 1).disjointB (StrideMod.toCongruence 8 5))

  arithOk && disjOk && grangerOk && pow2Ok && log2Ok && absOk && strideOk

#eval checkCongruenceAll
"""
    out = _run_lean_stdin(snippet)
    assert "true" in out, out


def test_axioms_and_forbidden_clean():
    """Every headline theorem in the 3 new modules depends only on the 3 standard Lean axioms
    (`propext`, `Classical.choice`, `Quot.sound`), and all 3 files pass `scripts/lean_forbidden.py`
    with zero `partial def`."""
    snippet = """
import AIRLean.Symb.DiffBound
import AIRLean.Symb.WrappedInterval
import AIRLean.Symb.Congruence

#print axioms AIRLean.Symb.checkNegCycleB_unsat
#print axioms AIRLean.Symb.findNegCycle?_check
#print axioms AIRLean.Symb.findNegCycle?_unsat

#print axioms AIRLean.Symb.WInt.mem_top
#print axioms AIRLean.Symb.WInt.not_mem_bot
#print axioms AIRLean.Symb.WInt.mem_const
#print axioms AIRLean.Symb.WInt.mem_add
#print axioms AIRLean.Symb.WInt.mem_sub
#print axioms AIRLean.Symb.WInt.mem_neg
#print axioms AIRLean.Symb.WInt.mem_join_left
#print axioms AIRLean.Symb.WInt.mem_join_right
#print axioms AIRLean.Symb.WInt.mem_meet
#print axioms AIRLean.Symb.WInt.mem_exactMeet_iff
#print axioms AIRLean.Symb.WInt.disjointB_sound
#print axioms AIRLean.Symb.WInt.not_crossUnsignedLimitB_mem_iff
#print axioms AIRLean.Symb.WInt.not_crossSignedLimitB_mem_iff

#print axioms AIRLean.Symb.Congruence.mem_add
#print axioms AIRLean.Symb.Congruence.mem_sub
#print axioms AIRLean.Symb.Congruence.mem_mul
#print axioms AIRLean.Symb.Congruence.mem_join_left
#print axioms AIRLean.Symb.Congruence.mem_join_right
#print axioms AIRLean.Symb.Congruence.disjointB_sound
#print axioms AIRLean.Symb.IntervalCongruence.reduce_sound
#print axioms AIRLean.Symb.IntervalCongruence.reduce_subset
#print axioms AIRLean.Symb.IntervalCongruence.reduce_bot_unsat
#print axioms AIRLean.Symb.pow2_mul
#print axioms AIRLean.Symb.pow2_ne_zero
#print axioms AIRLean.Symb.isPow2B_iff
#print axioms AIRLean.Symb.StrideMod.no_alias_of_disjointB
"""
    out = _run_lean_stdin(snippet)
    axiom_lines = [ln.strip() for ln in out.splitlines() if "depends on axioms:" in ln]
    assert len(axiom_lines) >= 20, out
    for ln in axiom_lines:
        m = re.search(r"\[(.*)\]", ln)
        assert m is not None, ln
        axioms = {a.strip() for a in m.group(1).split(",") if a.strip()}
        bad = axioms - ALLOWED_AXIOMS
        assert not bad, f"Disallowed axiom(s) {bad} in: {ln}"

    # Check scripts/lean_forbidden.py on lean/AIRLean/Symb
    r = subprocess.run(
        ["python3", str(REPO_ROOT / "scripts" / "lean_forbidden.py"), str(LEAN_DIR / "AIRLean" / "Symb")],
        cwd=REPO_ROOT,
        capture_output=True,
        text=True,
        timeout=60,
    )
    assert r.returncode == 0, r.stdout + "\n" + r.stderr

    # Verify zero `partial def` declarations in stripped code of the 3 new Lean files
    import importlib.util
    spec = importlib.util.spec_from_file_location("lean_forbidden", REPO_ROOT / "scripts" / "lean_forbidden.py")
    assert spec is not None and spec.loader is not None
    lf = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(lf)
    for _, src in NEW_MODULES:
        code = lf.strip(src.read_text(encoding="utf-8"))
        assert not re.search(r"\bpartial\s+def\b", code), f"Found partial def in {src}"
