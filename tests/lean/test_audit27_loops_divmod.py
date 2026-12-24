"""Wave 4B tests for:
- T1-3 (`Prove/LoopSummary.lean`): TensorLean `SemiringLaw` closed-form affine loop summarization
  and LePallas Theorem 2 double-buffered ping-pong parity-cycle invariant.
- T1-5 (`Prove/FastDivmod.lean`): Granlund-Montgomery `FastDivmod` 32-bit strength-reduction
  soundness, bitwise `fneg`/`fabs` involutions, `bf16 <-> f32` round-trip, and `+1.0` unit
  `mul`/`div` identities.
"""
from __future__ import annotations

import functools
import subprocess
from pathlib import Path

import pytest

LEAN_DIR = Path(__file__).resolve().parents[2] / "lean"

pytestmark = pytest.mark.lean


@functools.cache
def _ensure_wave4b_oleans() -> None:
    """Build only the Wave 4B Lean modules if missing or stale."""
    modules = [
        ("AIRLean.Prove.LoopSummary", LEAN_DIR / "AIRLean" / "Prove" / "LoopSummary.lean"),
        ("AIRLean.Prove.FastDivmod", LEAN_DIR / "AIRLean" / "Prove" / "FastDivmod.lean"),
    ]
    need: list[str] = []
    for mod, src in modules:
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
    _ensure_wave4b_oleans()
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


def test_semiring_loop_summary_rat_bv32_int_tropical():
    """Verify `runAffineLoop_eq_summary`, `summarizeSteps_append`, `summarizeSteps_chunks`,
    and `summarizePow_eq_replicate` on linear-attention / tiled-sum recurrences over `Rat`,
    `BitVec 32`, `Int`, and max-plus tropical `Option Int`."""
    snippet = """
import AIRLean.Prove.LoopSummary

open AIRLean.Prove.LoopSummary

-- 1. Linear-attention recurrence h_t = g_t * h_{t-1} + k_t * v_t over exact Rat
private def ratSteps1 : List (Rat × Rat) :=
  [ ((1 : Rat) / 2, (3 : Rat) / 4)
  , ((2 : Rat) / 3, (-5 : Rat) / 6)
  , ((5 : Rat) / 8, (7 : Rat) / 2) ]

private def ratSteps2 : List (Rat × Rat) :=
  [ ((3 : Rat) / 5, (1 : Rat) / 10)
  , ((-1 : Rat) / 4, (9 : Rat) / 7)
  , ((4 : Rat) / 3, (-2 : Rat) / 3) ]

private def ratSteps3 : List (Rat × Rat) :=
  [ ((7 : Rat) / 9, (11 : Rat) / 12)
  , ((1 : Rat) / 1, (5 : Rat) / 8) ]

private def checkRat : Bool :=
  let all := ratSteps1 ++ ratSteps2 ++ ratSteps3
  let init : Rat := (13 : Rat) / 5
  let sAll := summarizeSteps ratSemiringOps all
  let s12 := summarizeSteps ratSemiringOps (ratSteps1 ++ ratSteps2)
  let sComp12 := composeStep ratSemiringOps
    (summarizeSteps ratSemiringOps ratSteps2)
    (summarizeSteps ratSemiringOps ratSteps1)
  let chunks := [ratSteps1, ratSteps2, ratSteps3]
  let sChunks := chunks.foldl
    (fun acc ch => composeStep ratSemiringOps (summarizeSteps ratSemiringOps ch) acc)
    (ratSemiringOps.one, ratSemiringOps.zero)
  let lhs := runAffineLoop ratSemiringOps all init
  let rhs := ratSemiringOps.add (ratSemiringOps.mul sAll.1 init) sAll.2
  let cStep : Rat × Rat := ((3 : Rat) / 4, (1 : Rat) / 2)
  let powOk := ([0, 1, 2, 7, 16, 17] : List Nat).all fun n =>
    summarizePow ratSemiringOps cStep n ==
      summarizeSteps ratSemiringOps (List.replicate n cStep)
  lhs == rhs && s12 == sComp12 && sAll == sChunks && powOk

-- 2. Tiled modular affine recurrence over BitVec 32 (including overflow/wrap boundaries)
private def bvSteps1 : List (BitVec 32 × BitVec 32) :=
  [ (0x00000003#32, 0xFFFFFFFF#32)
  , (0x80000001#32, 0x12345678#32)
  , (0x00000001#32, 0x80000000#32) ]

private def bvSteps2 : List (BitVec 32 × BitVec 32) :=
  [ (0x00000005#32, 0xDEADBEEF#32)
  , (0xFFFFFFFD#32, 0x00000007#32)
  , (0x00000011#32, 0xCAFEBABE#32) ]

private def checkBV32 : Bool :=
  let ops := bvSemiringOps 32
  let all := bvSteps1 ++ bvSteps2
  let init : BitVec 32 := 0x7FFFFFFF#32
  let sAll := summarizeSteps ops all
  let sComp := composeStep ops (summarizeSteps ops bvSteps2) (summarizeSteps ops bvSteps1)
  let lhs := runAffineLoop ops all init
  let rhs := ops.add (ops.mul sAll.1 init) sAll.2
  let cStep : BitVec 32 × BitVec 32 := (0x00010001#32, 0x00000003#32)
  let powOk := ([0, 1, 2, 5, 16, 33] : List Nat).all fun n =>
    summarizePow ops cStep n == summarizeSteps ops (List.replicate n cStep)
  lhs == rhs && sAll == sComp && powOk

-- 3. Online-softmax running max via max-plus tropical semiring (Option Int)
private def tropSteps1 : List (Option Int × Option Int) :=
  [ (some 0, some (-5))
  , (some 0, some 12)
  , (some (-3), some 4) ]

private def tropSteps2 : List (Option Int × Option Int) :=
  [ (some 2, some 10)
  , (some 0, some 20) ]

private def checkTrop : Bool :=
  let ops := tropMaxSemiringOps
  let all := tropSteps1 ++ tropSteps2
  let sAll := summarizeSteps ops all
  let sComp := composeStep ops (summarizeSteps ops tropSteps2) (summarizeSteps ops tropSteps1)
  ([none, some (-100), some 0, some 50] : List (Option Int)).all (fun init =>
    runAffineLoop ops all init == ops.add (ops.mul sAll.1 init) sAll.2) &&
  sAll == sComp

-- Type-check theorem instantiation with concrete SemiringLaw proofs
example (steps : List (Rat × Rat)) (init : Rat) :
    runAffineLoop ratSemiringOps steps init =
      ratSemiringOps.add (ratSemiringOps.mul (summarizeSteps ratSemiringOps steps).1 init)
        (summarizeSteps ratSemiringOps steps).2 :=
  runAffineLoop_eq_summary ratSemiringLaw steps init

example (s1 s2 : List (BitVec 32 × BitVec 32)) :
    summarizeSteps (bvSemiringOps 32) (s1 ++ s2) =
      composeStep (bvSemiringOps 32)
        (summarizeSteps (bvSemiringOps 32) s2)
        (summarizeSteps (bvSemiringOps 32) s1) :=
  summarizeSteps_append (bvSemiringLaw 32) s1 s2

#eval (checkRat, checkBV32, checkTrop)
"""
    out = _run_lean_stdin(snippet)
    assert "(true, true, true)" in out, out


def test_ping_pong_parity_equiv_and_disjoint_slots():
    """Verify `pingPong_parity_equiv`, `pingPongUnrolled2_parity_equiv`, alternating parity
    slot traces, slot disjointness, and intra-epoch producer/consumer commutativity across
    `n = 0, 1, 2, 5, 16, 17`."""
    snippet = """
import AIRLean.Prove.LoopSummary

open AIRLean.Prove.LoopSummary

-- Non-commutative rolling hash accumulator catches any reordering or slot-clobbering bug
private def loadTile (k : Nat) : Nat := (k + 1) * 17 + 3
private def consume (acc t : Nat) : Nat := acc * 31 + t

private def checkPingPongAll : Bool :=
  let ns : List Nat := [0, 1, 2, 5, 16, 17]
  let equivOk := ns.all fun n =>
    let seq := runSequential loadTile consume 7 n
    let pp := runPingPong loadTile consume 7 n
    let pp2 := runPingPongUnrolled2 loadTile consume 7 n
    let traceRef := (List.range n).map (fun k => (k, k % 2))
    pp.acc == seq &&
    pp2.acc == seq &&
    pp == pp2 &&
    pingPongSlotTrace n == traceRef &&
    pingPongUnrolled2SlotTrace n == traceRef
  let disjointOk := (List.range 64).all fun k =>
    (k % 2 != (k + 1) % 2)
  let commOk := (List.range 32).all fun k =>
    let st := runSteadyLoop loadTile consume (pingPongPrologue loadTile 7) k
    pingPongSteadyStep loadTile consume st k ==
      pingPongSteadyStepRev loadTile consume st k
  equivOk && disjointOk && commOk

#eval checkPingPongAll
"""
    out = _run_lean_stdin(snippet)
    assert "true" in out, out


def test_fast_divmod_metal_multipliers_and_bogus_rejections():
    """Verify `fastDivCheckB`, `fastDivBV32CheckB`, and `fastDivBV32AddCheckB` accept real
    Metal/LLVM Granlund-Montgomery magic multipliers (`d = 3, 5, 7, 10, 12, 64, 128`), reject
    bogus multipliers (including the notorious naive 32-bit `d = 7, m = 2454267027, s = 2`
    case), and match exact `BitVec 32` division/remainder on boundary dividends."""
    snippet = """
import AIRLean.Prove.FastDivmod

open AIRLean.Prove.FastDivmod

-- Real Metal/LLVM 32-bit unsigned magic multipliers (standard 32-bit m < 2^32)
private def validBV32 : List (Nat × Nat × Nat) :=
  [ (3,   2863311531, 1)  -- 0xAAAAAAAB, shift 33
  , (5,   3435973837, 2)  -- 0xCCCCCCCD, shift 34
  , (10,  3435973837, 3)  -- 0xCCCCCCCD, shift 35
  , (12,  2863311531, 3)  -- 0xAAAAAAAB, shift 35
  , (64,  67108864,   0)  -- 2^26, shift 32
  , (128, 33554432,   0)  -- 2^25, shift 32
  ]

-- Real Metal/LLVM 33-bit add-shift magic multiplier for d = 7:
-- m = 2^32 + 0x24924925 = 4908534053, s = 3 (shift 35)
private def validAdd7 : Nat × Nat × Nat := (7, 0x24924925, 3)

-- Bogus multipliers that MUST be rejected by fastDivCheckB
private def bogusCases : List (Nat × Nat × Nat) :=
  [ (0,   1,          0)  -- divisor 0
  , (3,   2863311530, 1)  -- under-approximation (m - 1)
  , (3,   2863311532, 1)  -- over-approximation error too large
  , (5,   3435973837, 1)  -- wrong shift
  , (7,   2454267027, 2)  -- naive ceil(2^34 / 7): fails at x = 2^32 - 5 (x % 7 = 6)!
  , (10,  3435973836, 3)  -- under-approximation
  , (12,  2863311531, 2)  -- wrong shift
  , (64,  67108863,   0)  -- under-approximation
  , (128, 33554433,   0)  -- error (2^32 - 1) * 128 >= 2^32
  ]

private def testDividends : List Nat :=
  [ 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 63, 64, 65, 127, 128, 129
  , 65535, 65536, 0x7FFFFFFF, 0x80000000, 0xFFFFFFF9, 0xFFFFFFFB, 0xFFFFFFFE, 0xFFFFFFFF ]

private def checkValid : Bool :=
  let stdOk := validBV32.all fun (d, m, s) =>
    fastDivCheckB d m s &&
    fastDivBV32CheckB d m s &&
    testDividends.all fun xv =>
      let x := BitVec.ofNat 32 xv
      let dv := BitVec.ofNat 32 d
      fastDivBV32 m s x == x / dv &&
      fastRemBV32 d m s x == x % dv
  let (d7, mLow7, s7) := validAdd7
  let d7Ok :=
    fastDivCheckB d7 (2 ^ 32 + mLow7) s7 &&
    fastDivBV32AddCheckB d7 mLow7 s7 &&
    testDividends.all fun xv =>
      let x := BitVec.ofNat 32 xv
      let dv := BitVec.ofNat 32 d7
      let q := fastDivBV32Add mLow7 s7 x
      q == x / dv && x - q * dv == x % dv
  stdOk && d7Ok

private def checkRejectBogus : Bool :=
  let allRejected := bogusCases.all fun (d, m, s) => !fastDivCheckB d m s
  -- Confirm concrete counterexample for bogus (7, 2454267027, 2) at x = 2^32 - 5 (x % 7 = 6)
  let xBad : Nat := 2 ^ 32 - 5
  let badWitness := (xBad * 2454267027) / 2 ^ 34 != xBad / 7
  allRejected && badWitness

#eval (checkValid, checkRejectBogus)
"""
    out = _run_lean_stdin(snippet)
    assert "(true, true)" in out, out


def test_bf16_roundtrip_fneg_fabs_and_unit_one():
    """Verify bit-exact `fneg`/`fabs` involutions (including NaNs & `-0.0`), `bf16 <-> f32`
    round-trip (IEEE `roundE` preserving subnormals + Apple `roundBf` flushing subnormals),
    and `+1.0` unit `mul`/`div` identities across `half`, `bfloat`, `float`, and `double`."""
    snippet = """
import AIRLean.Prove.FastDivmod

open AIRLean.IR AIRLean.Sem AIRLean.Sem.Float AIRLean.Prove.FastDivmod

private def halfSamples : List UInt64 :=
  [ 0x0000, 0x8000, 0x0001, 0x03FF, 0x8001, 0x83FF, 0x0400, 0x3C00, 0xBC00, 0x7BFF, 0xFBFF,
    0x7C00, 0xFC00, 0x7E00, 0xFE01, 0x7C01 ]

private def bf16Samples : List UInt64 :=
  [ 0x0000, 0x8000, 0x0001, 0x007F, 0x8001, 0x807F, 0x0080, 0x3F80, 0xBF80, 0x7F7F, 0xFF7F,
    0x7F80, 0xFF80, 0x7FC0, 0xFFC1, 0x7F81 ]

private def f32Samples : List UInt64 :=
  [ 0x00000000, 0x80000000, 0x00000001, 0x007FFFFF, 0x80000001, 0x00800000, 0x80800000,
    0x3F800000, 0xBF800000, 0x7F7FFFFF, 0xFF7FFFFF, 0x7F800000, 0xFF800000,
    0x7FC00000, 0xFFC01234, 0x7F800001 ]

private def f64Samples : List UInt64 :=
  [ 0x0000000000000000, 0x8000000000000000, 0x0000000000000001, 0x8000000000000001,
    0x0010000000000000, 0x3FF0000000000000, 0xBFF0000000000000, 0x7FEFFFFFFFFFFFFF,
    0x7FF0000000000000, 0xFFF0000000000000, 0x7FF8000000000000, 0xFFF8000000000042 ]

private def checkSignOps (k : FKind) (xs : List UInt64) : Bool :=
  xs.all fun x =>
    fneg k (fneg k x) == x &&
    fabs k (fabs k x) == fabs k x &&
    fabs k (fneg k x) == fabs k x

private def checkBf16Roundtrip : Bool :=
  let nonNaN := bf16Samples.filter fun x => !isNaN .bfloat x
  nonNaN.all fun x =>
    ([false, true] : List Bool).all fun ftz =>
      let w := fpext .bfloat .float ftz x
      let ieeeRt := cvtR .float .bfloat (roundE .bfloat) w
      let appleRt := fptrunc .float .bfloat ftz w
      ieeeRt == x &&
      appleRt == flush .bfloat x &&
      (if isSub .bfloat x then appleRt == (x &&& signBit .bfloat) else appleRt == x)

private def checkUnitOne (k : FKind) (xs : List UInt64) : Bool :=
  let nonNaN := xs.filter fun x => !isNaN k x
  nonNaN.all fun x =>
    let specOk :=
      FloatSpec.mul k x (one k) == x &&
      FloatSpec.mul k (one k) x == x &&
      FloatSpec.div k x (one k) == x
    let execOk :=
      if k == .double then true
      else
        mulR k (roundE k) x (one k) == x &&
        mulR k (roundE k) (one k) x == x &&
        divR k (roundE k) x (one k) == x
    let binopOk :=
      ([false, true] : List Bool).all fun ftz =>
        if ((ftz && k == .float) || k == .bfloat) && isSub k x then true
        else
          (binop .mul k ftz x (one k)).bits == x &&
          (binop .div k ftz x (one k)).bits == x
    specOk && execOk && binopOk

#eval
  ( checkSignOps .half halfSamples &&
    checkSignOps .bfloat bf16Samples &&
    checkSignOps .float f32Samples &&
    checkSignOps .double f64Samples
  , checkBf16Roundtrip
  , checkUnitOne .half halfSamples &&
    checkUnitOne .bfloat bf16Samples &&
    checkUnitOne .float f32Samples &&
    checkUnitOne .double f64Samples )
"""
    out = _run_lean_stdin(snippet)
    assert "(true, true, true)" in out, out
