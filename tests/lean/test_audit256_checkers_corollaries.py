"""Tests for W7-D standalone Lean modules:
- `AIRLean.Prove.FoldExt`: F* `doubleFoldBV` loop interchange (`doubleFoldBV_transpose`) and
  HACL* log-depth interleave-network matrix transpose (`transpose4x4`, `transpose8x8`,
  `transposeWxW`, `transpose_entry_eq`, `transpose_transpose_id`).
- `AIRLean.Prove.AtomicSlotAxioms`: Faial `atomicFetchAdd_unique_returns` & `cas_single_winner`,
  LKV `RClass`/`freeKeyB` (`rclassCompatibleB_sound`), and LKV `ORun`/`Offs` offset compression
  (`ORun.mem_iff`, `Offs.expand_pushRun_eq`).
- `AIRLean.Overflow.ShiftAlignCheck`: IKOS `ShiftCountChecker` (`shiftCountOobB`,
  `scanShiftCountLeads`), TensorLean `i32` loop-counter wrap (`loopCounterCanWrap32B`),
  IKOS `PointerAlignment` (`alignOkB`, `sliceAlignOkB`), HACL* `constMutOverlapB`, and
  Lachesis `privateScopedAtomicB` (`scanPrivateScopedAtomics`).
- `AIRLean.Verdict.FeatureCheck`: UPPAAL-style per-engine upfront applicability bitmask
  (`EngineSupport`, `checkModuleFeatures`, `clean_module_supports_all`,
  `disqualifiers_nonempty_iff_restricted`).
"""
from __future__ import annotations

import functools
import re
import subprocess
from pathlib import Path

import pytest

ROOT_DIR = Path(__file__).resolve().parents[2]
LEAN_DIR = ROOT_DIR / "lean"

pytestmark = pytest.mark.lean

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


@functools.cache
def _ensure_w7d_oleans() -> None:
    """Build only the 4 W7-D Lean modules if missing or stale."""
    modules = [
        ("AIRLean.Prove.FoldExt", LEAN_DIR / "AIRLean" / "Prove" / "FoldExt.lean"),
        ("AIRLean.Prove.AtomicSlotAxioms", LEAN_DIR / "AIRLean" / "Prove" / "AtomicSlotAxioms.lean"),
        ("AIRLean.Overflow.ShiftAlignCheck", LEAN_DIR / "AIRLean" / "Overflow" / "ShiftAlignCheck.lean"),
        ("AIRLean.Verdict.FeatureCheck", LEAN_DIR / "AIRLean" / "Verdict" / "FeatureCheck.lean"),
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
    _ensure_w7d_oleans()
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


def test_fold_ext_double_fold_transpose_and_interleave_matrices():
    """Verify `doubleFoldBV_transpose`, `doubleFoldBV_eq_foldBV_flatten`, `transpose4x4`,
    `transpose8x8`, `transposeWxW`, `transpose_entry_eq`, and `transpose_transpose_id`."""
    snippet = """
import AIRLean.Prove.FoldExt

open AIRLean.Prove

private def allOps : List IntRedOp :=
  [.add, .mul, .and, .or, .xor, .umin, .umax, .smin, .smax]

private def sampleGrid (w : Nat) (i j : Nat) : BitVec w :=
  BitVec.ofNat w ((i * 37 + j * 13 + 7) ^^^ (i * j * 5))

private def checkDoubleFold : Bool :=
  ([8, 16, 32] : List Nat).all fun w =>
    allOps.all fun op =>
      let f := sampleGrid w
      let lhs := doubleFoldBV op w 5 7 f
      let rhs := doubleFoldBV op w 7 5 (fun j i => f i j)
      let flat := foldBV op (op.ident w)
        ((List.range 5).flatMap fun i => (List.range 7).map fun j => f i j)
      let emptyOk := doubleFoldBV op w 0 4 f == op.ident w &&
                     doubleFoldBV op w 4 0 f == op.ident w
      lhs == rhs && lhs == flat && emptyOk

private def checkMat {n : Nat} (T : (Fin n → Fin n → Nat) → (Fin n → Fin n → Nat)) : Bool :=
  let M : Fin n → Fin n → Nat := fun r c => r.val * 100 + c.val
  let MT := T M
  let MTT := T MT
  let idxs := List.finRange n
  idxs.all fun r =>
    idxs.all fun c =>
      MT r c == M c r && MTT r c == M r c

private def checkTransposes : Bool :=
  checkMat (transpose4x4 (α := Nat)) &&
  checkMat (transpose8x8 (α := Nat)) &&
  checkMat (transposeWxW 4 (α := Nat)) &&
  checkMat (transposeWxW 8 (α := Nat)) &&
  checkMat (transposeWxW 5 (α := Nat))

-- Type-check theorem instantiation
example (op : IntRedOp) (w m n : Nat) (f : Nat → Nat → BitVec w) :
    doubleFoldBV op w m n f = doubleFoldBV op w n m (fun j i => f i j) :=
  doubleFoldBV_transpose op w m n f

example {α : Type} (w : Nat) (M : Fin w → Fin w → α) :
    transposeWxW w (transposeWxW w M) = M :=
  transpose_transpose_id w M

#eval (checkDoubleFold, checkTransposes)
"""
    out = _run_lean_stdin(snippet)
    assert "(true, true)" in out, out


def test_atomic_slot_axioms_rclass_and_offs():
    """Verify `atomicFetchAdd_unique_returns`, `cas_single_winner`, `rclassCompatibleB` /
    `freeKeyB`, `ORun.mem_iff`, and `Offs.expand_pushRun_eq` (including O(1) run coalescing)."""
    snippet = """
import AIRLean.Prove.AtomicSlotAxioms

open AIRLean.Prove

private def checkFetchAdd : Bool :=
  -- Start near 2^32 wrap boundary: modular cancellation still guarantees distinct slots!
  let init : BitVec 32 := 0xFFFFFFF0#32
  let (fin, rets) := runFetchAddSeq init (List.replicate 16 4)
  let finOk := fin == init + BitVec.ofNat 32 64
  let uniqueOk := rets.length == 16 && rets.eraseDups.length == 16
  let (_, varRets) := runFetchAddSeq (0#16) [1, 3, 2, 5, 7, 11]
  let varOk := varRets.length == 6 && varRets.eraseDups.length == 6
  finOk && uniqueOk && varOk

private def checkCas : Bool :=
  let trace : List (CasStep Nat Nat) :=
    [ .cas 0 0 10
    , .cas 1 0 11
    , .otherWrite 99
    , .cas 2 0 12
    , .cas 3 0 13 ]
  let wFrom0 := casWinners 0 trace
  let wFrom5 := casWinners 5 trace
  wFrom0 == [(0, 0)] && wFrom5 == []

private def checkRClass : Bool :=
  rclassCompatibleB [] &&
  rclassCompatibleB [.add, .add, .add] &&
  rclassCompatibleB [.smax, .smax] &&
  !rclassCompatibleB [.plain] &&
  !rclassCompatibleB [.add, .or] &&
  !rclassCompatibleB [.umin, .smin] &&
  -- freeKeyB: single TG with plain write is conflict-free; multi-TG plain is NOT; multi-TG same atomic IS
  freeKeyB [(0, .plain), (0, .plain)] &&
  !freeKeyB [(0, .plain), (1, .plain)] &&
  freeKeyB [(0, .add), (1, .add), (2, .add)] &&
  !freeKeyB [(0, .add), (1, .xor)]

private def checkORunAndOffs : Bool :=
  let r0 : ORun := { base := 10, stride := 4, count := 0 }
  let rZeroStride : ORun := { base := 7, stride := 0, count := 3 }
  let rStrided : ORun := { base := 16, stride := 4, count := 5 }
  let memOk :=
    !r0.contains 10 &&
    rZeroStride.contains 7 && !rZeroStride.contains 8 &&
    (List.range 64).all (fun x => rStrided.contains x == rStrided.expand.contains x)
  -- Push 0, 4, 8, 12, 16 one by one: must coalesce into a single ORun!
  let o1 := ([0, 4, 8, 12, 16] : List Nat).foldl Offs.pushSingle Offs.empty
  let coalescedOk := o1.revRuns.length == 1 && o1.expand == [0, 4, 8, 12, 16]
  -- Append a matching run [20, 24, 28] -> still 1 ORun!
  let o2 := o1.pushRun { base := 20, stride := 4, count := 3 }
  let concatSameOk := o2.revRuns.length == 1 && o2.expand == [0, 4, 8, 12, 16, 20, 24, 28]
  -- Append a disjoint run [100, 108, 116] -> 2 ORuns, exact expansion & contains
  let o3 := o2.pushRun { base := 100, stride := 8, count := 3 }
  let disjointOk :=
    o3.revRuns.length == 2 &&
    o3.expand == [0, 4, 8, 12, 16, 20, 24, 28, 100, 108, 116] &&
    o3.contains 24 && o3.contains 108 && !o3.contains 26 && !o3.contains 104
  memOk && coalescedOk && concatSameOk && disjointOk

#eval (checkFetchAdd, checkCas, checkRClass, checkORunAndOffs)
"""
    out = _run_lean_stdin(snippet)
    assert "(true, true, true, true)" in out, out


def test_shift_align_loop_wrap_overlap_and_private_atomic():
    """Verify `shiftCountOobB`, `scanShiftCountLeads`, `loopCounterCanWrap32B`, `alignOkB`,
    `sliceAlignOkB`, `constMutOverlapB`, `privateScopedAtomicB`, and `scanPrivateScopedAtomics`."""
    snippet = """
import AIRLean.Overflow.ShiftAlignCheck

open AIRLean.IR AIRLean.Overflow

private def checkShift : Bool :=
  !shiftCountOobB 32 (0#32) &&
  !shiftCountOobB 32 (31#32) &&
  shiftCountOobB 32 (32#32) &&
  shiftCountOobB 32 (63#32) &&
  shiftCountOobB 16 (16#16) &&
  !shiftCountOobB 16 (15#16)

private def shiftMod : Module :=
  { functions := [
      { name := "k_shift"
      , ret := .void
      , params := [{ ty := .int 32, name := "x" }, { ty := .int 16, name := "y" }]
      , blocks := #[{
          label := "entry"
          instrs := #[
            { res := some "ok1", ty := .int 32, op := .bin .shl (.local "x" (.int 32)) (.int (.int 32) 31), line := 10 },
            { res := some "bad1", ty := .int 32, op := .bin .shl (.local "x" (.int 32)) (.int (.int 32) 32), line := 11 },
            { res := some "bad2", ty := .int 16, op := .bin .ashr (.local "y" (.int 16)) (.int (.int 16) (-1)), line := 12 },
            { res := none, ty := .void, op := .ret none, line := 13 }
          ]
        }]
      }
    ] }

private def checkShiftScan : Bool :=
  let leads := scanShiftCountLeads shiftMod
  leads.length == 2 &&
  leads.all (fun l => l.tier == "SUSPECT") &&
  (leads.map (·.line)) == [11, 12]

private def checkLoopWrap : Bool :=
  -- Liger #1573 pattern: limit = INT32_MAX, stride = 256 -> wraps!
  loopCounterCanWrap32B 2147483647 256 &&
  -- Exact boundary: limit = 2^31 - 256 = 2147483392 -> max i is 2^31 - 257, i + 256 = 2^31 - 1 (safe!)
  !loopCounterCanWrap32B 2147483392 256 &&
  -- One above boundary: limit = 2^31 - 255 = 2147483393 -> max i is 2^31 - 256, i + 256 = 2^31 (wraps!)
  loopCounterCanWrap32B 2147483393 256 &&
  -- Non-positive limit or stride -> false (no false positives)
  !loopCounterCanWrap32B 0 256 &&
  !loopCounterCanWrap32B 2147483647 0 &&
  !loopCounterCanWrap32B 1000000 256

private def checkAlign : Bool :=
  !alignOkB 0 0 &&
  alignOkB 0 4 &&
  alignOkB 16 4 &&
  !alignOkB 18 4 &&
  sliceAlignOkB 16 12 4 &&
  !sliceAlignOkB 16 2 4

private def checkConstMut : Bool :=
  let cBuf : BufferBinding := { slot := 0, base := 100, size := 64, isConst := true }
  let mOverlap : BufferBinding := { slot := 1, base := 132, size := 64, isConst := false }
  let mDisjoint : BufferBinding := { slot := 2, base := 164, size := 64, isConst := false }
  let cOverlap : BufferBinding := { slot := 3, base := 120, size := 32, isConst := true }
  let mEmpty : BufferBinding := { slot := 4, base := 120, size := 0, isConst := false }
  constMutOverlapB cBuf mOverlap &&
  constMutOverlapB mOverlap cBuf &&
  !constMutOverlapB cBuf mDisjoint &&
  !constMutOverlapB cBuf cOverlap &&
  !constMutOverlapB cBuf mEmpty &&
  (checkConstMutBindings [cBuf, mOverlap, mDisjoint, cOverlap, mEmpty]).length == 2

private def atomicMod : Module :=
  { functions := [
      { name := "k_atomic"
      , ret := .void
      , params := []
      , blocks := #[{
          label := "entry"
          instrs := #[
            -- Invalid: atomicrmw on addrspace(0)
            { res := some "r0", ty := .int 32
            , op := .atomicrmw .add (.local "priv" (.ptr (.int 32) 0)) (.int (.int 32) 1) .monotonic
            , line := 20 },
            -- Invalid: air.atomic.fetch_add on addrspace(0) with scope = 2 (threadgroup)
            { res := some "r1", ty := .int 32
            , op := .call "air.atomic.fetch_add.i32" .void
                [.local "priv" (.ptr (.int 32) 0), .int (.int 32) 1, .int (.int 32) 2] []
            , line := 21 },
            -- Valid: atomicrmw on addrspace(1) (device) and addrspace(3) (threadgroup)
            { res := some "r2", ty := .int 32
            , op := .atomicrmw .add (.local "dev" (.ptr (.int 32) 1)) (.int (.int 32) 1) .monotonic
            , line := 22 },
            { res := some "r3", ty := .int 32
            , op := .atomicrmw .add (.local "tg" (.ptr (.int 32) 3)) (.int (.int 32) 1) .monotonic
            , line := 23 },
            { res := none, ty := .void, op := .ret none, line := 24 }
          ]
        }]
      }
    ] }

private def checkPrivateAtomic : Bool :=
  privateScopedAtomicB 0 1 &&
  privateScopedAtomicB 0 2 &&
  !privateScopedAtomicB 0 0 &&
  !privateScopedAtomicB 1 1 &&
  !privateScopedAtomicB 3 2 &&
  let leads := scanPrivateScopedAtomics atomicMod
  leads.length == 2 &&
  leads.all (fun l => l.tier == "SUSPECT") &&
  (leads.map (·.line)) == [20, 21]

#eval (checkShift, checkShiftScan, checkLoopWrap, checkAlign, checkConstMut, checkPrivateAtomic)
"""
    out = _run_lean_stdin(snippet)
    assert "(true, true, true, true, true, true)" in out, out


def test_feature_check_clean_vs_disqualified_modules():
    """Verify `checkModuleFeatures`, `clean_module_supports_all`, and
    `disqualifiers_nonempty_iff_restricted` on clean vs disqualified AIR modules."""
    snippet = """
import AIRLean.Verdict.FeatureCheck

open AIRLean.IR AIRLean.Verdict.FeatureCheck

private def cleanMod : Module :=
  { kernels := [
      { name := "k_clean"
      , args := [
          { index := 0, kind := .buffer, addressSpace := some 1 },
          { index := 1, kind := .threadgroup, addressSpace := some 3 },
          { index := 2, kind := .builtin, builtin := some "air.thread_position_in_grid" }
        ] }
    ]
  , functions := [
      { name := "k_clean"
      , ret := .void
      , params := [
          { ty := .ptr (.float .float) 1, name := "out" },
          { ty := .ptr (.float .float) 3, name := "smem" },
          { ty := .int 32, name := "tid" }
        ]
      , blocks := #[{
          label := "entry"
          instrs := #[
            { res := some "v", ty := .float .float
            , op := .load (.float .float) (.local "smem" (.ptr (.float .float) 3)) (some 4), line := 1 },
            { res := none, ty := .void
            , op := .store (.local "v" (.float .float)) (.local "out" (.ptr (.float .float) 1)) (some 4), line := 2 },
            { res := none, ty := .void, op := .ret none, line := 3 }
          ]
        }] }
    ] }

private def fastExpMod : Module :=
  { functions := [
      { name := "k_exp"
      , ret := .void
      , params := [{ ty := .float .float, name := "x" }]
      , blocks := #[{
          label := "entry"
          instrs := #[
            { res := some "y", ty := .float .float
            , op := .call "air.fast_exp.f32" (.func (.float .float) [.float .float] false)
                [.local "x" (.float .float)] [], line := 5 },
            { res := none, ty := .void, op := .ret none, line := 6 }
          ]
        }] }
    ] }

private def indirectMod : Module :=
  { functions := [
      { name := "k_ind"
      , ret := .void
      , params := []
      , blocks := #[{
          label := "entry"
          instrs := #[
            { res := none, ty := .void, op := .call "%fp" (.func .void [] false) [] [], line := 7 },
            { res := none, ty := .void, op := .ret none, line := 8 }
          ]
        }] }
    ] }

private def closureAsMod : Module :=
  { globals := [
      { name := "g_closure", ty := .int 32, as := 8, init := none, isConst := false }
    ] }

private def inlineAsmMod : Module :=
  { functions := [
      { name := "k_asm"
      , ret := .void
      , params := []
      , blocks := #[{
          label := "entry"
          instrs := #[
            { res := none, ty := .void, op := .call "asm" (.func .void [] false) [] [], line := 9 },
            { res := none, ty := .void, op := .ret none, line := 10 }
          ]
        }] }
    ] }

private def inttoptrMod : Module :=
  { functions := [
      { name := "k_i2p"
      , ret := .void
      , params := [{ ty := .int 64, name := "raw" }]
      , blocks := #[{
          label := "entry"
          instrs := #[
            { res := some "p", ty := .ptr (.int 32) 1
            , op := .cast .inttoptr (.local "raw" (.int 64)) (.ptr (.int 32) 1), line := 11 },
            { res := none, ty := .void, op := .ret none, line := 12 }
          ]
        }] }
    ] }

private def checkAll : Bool :=
  let sClean := checkModuleFeatures cleanMod
  let sExp := checkModuleFeatures fastExpMod
  let sInd := checkModuleFeatures indirectMod
  let sAs := checkModuleFeatures closureAsMod
  let sAsm := checkModuleFeatures inlineAsmMod
  let sI2p := checkModuleFeatures inttoptrMod
  (isClean cleanMod && sClean.allSupported && sClean.disqualifiers.isEmpty) &&
  -- Non-exact transcendental disables prove & stageC while keeping stageB, overflow, nan
  (sExp.stageB && sExp.overflow && sExp.nan && !sExp.prove && !sExp.stageC &&
   !sExp.allSupported && !sExp.disqualifiers.isEmpty) &&
  -- Indirect call disables all 5 engines
  (!sInd.stageB && !sInd.stageC && !sInd.prove && !sInd.overflow && !sInd.nan &&
   !sInd.disqualifiers.isEmpty) &&
  -- Unsupported addrspace(8) disables all 5 engines
  (!sAs.stageB && !sAs.prove && !sAs.allSupported && !sAs.disqualifiers.isEmpty) &&
  -- Inline asm disables all 5 engines
  (!sAsm.stageB && !sAsm.prove && !sAsm.allSupported && !sAsm.disqualifiers.isEmpty) &&
  -- inttoptr disables prove, stageC, overflow while keeping stageB and nan
  (sI2p.stageB && sI2p.nan && !sI2p.prove && !sI2p.stageC && !sI2p.overflow &&
   !sI2p.disqualifiers.isEmpty)

#eval checkAll
"""
    out = _run_lean_stdin(snippet)
    assert "true" in out, out


def test_w7d_theorems_standard_axioms_and_forbidden_clean():
    """Audit that all headline theorems in the 4 W7-D modules depend ONLY on
    `{propext, Classical.choice, Quot.sound}` and that `scripts/lean_forbidden.py` is clean."""
    # 1. Forbidden-construct scan over lean/
    r = subprocess.run(
        ["python3", str(ROOT_DIR / "scripts" / "lean_forbidden.py"), str(LEAN_DIR)],
        cwd=ROOT_DIR,
        capture_output=True,
        text=True,
        timeout=60,
    )
    assert r.returncode == 0, r.stdout + "\n" + r.stderr

    # 2. Axiom audit over all headline theorems
    theorems = [
        "AIRLean.Prove.doubleFoldBV_transpose",
        "AIRLean.Prove.transposePow2_entry_eq",
        "AIRLean.Prove.transpose4x4_entry_eq",
        "AIRLean.Prove.transpose8x8_entry_eq",
        "AIRLean.Prove.transpose_entry_eq",
        "AIRLean.Prove.transpose_transpose_id",
        "AIRLean.Prove.doubleFoldBV_transposePow2",
        "AIRLean.Prove.atomicFetchAdd_unique_returns",
        "AIRLean.Prove.cas_single_winner",
        "AIRLean.Prove.rclassCompatibleB_sound",
        "AIRLean.Prove.freeKeyB_sound",
        "AIRLean.Prove.ORun.mem_iff",
        "AIRLean.Prove.Offs.expand_pushRun_eq",
        "AIRLean.Overflow.shiftCountOobB_iff",
        "AIRLean.Overflow.scanShiftCountLeads_sound",
        "AIRLean.Overflow.loopCounterCanWrap32B_witness",
        "AIRLean.Overflow.loopCounterCanWrap32B_safe",
        "AIRLean.Overflow.alignOkB_iff",
        "AIRLean.Overflow.sliceAlignOkB_of_parts",
        "AIRLean.Overflow.constMutOverlapB_iff",
        "AIRLean.Overflow.privateScopedAtomicB_iff",
        "AIRLean.Overflow.scanPrivateScopedAtomics_sound",
        "AIRLean.Verdict.FeatureCheck.clean_module_supports_all",
        "AIRLean.Verdict.FeatureCheck.disqualifiers_nonempty_iff_restricted",
    ]
    snippet = (
        "import AIRLean.Prove.FoldExt\n"
        "import AIRLean.Prove.AtomicSlotAxioms\n"
        "import AIRLean.Overflow.ShiftAlignCheck\n"
        "import AIRLean.Verdict.FeatureCheck\n"
        + "\n".join(f"#print axioms {t}" for t in theorems)
        + "\n"
    )
    out = _run_lean_stdin(snippet)
    # Normalize line wraps in Lean `#print axioms` output
    normalized = re.sub(r"\n\s+", " ", out)
    for thm in theorems:
        m = re.search(rf"'{re.escape(thm)}' depends on axioms: \[([^\]]*)\]", normalized)
        assert m is not None, f"missing axiom output for {thm}:\n{out}"
        used = {a.strip() for a in m.group(1).split(",") if a.strip()}
        assert used <= ALLOWED_AXIOMS, f"{thm} uses forbidden axioms: {used - ALLOWED_AXIOMS}"
