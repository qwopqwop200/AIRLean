"""Wave 8 tests: Pure-Lean Static Scaling, Binary Bitcode Lifter, Bourdoncle WTO,
Parametric SCEV, Multi-Dim Bounds, SliceMap, Region Slicing, Cube-and-Conquer LRAT,
Concolic Coverage & AIR Delta-Debugger, plus Python drivers (`air_reduce`, `eqsat_diff`,
`compiler_fuzz`).
"""
from __future__ import annotations

import ast
import re
import subprocess
import sys
from pathlib import Path

import numpy as np
import pytest

from airlean.checks import air_reduce
from airlean.fuzz import compiler_fuzz, eqsat_diff

REPO_ROOT = Path(__file__).resolve().parents[2]
LEAN_DIR = REPO_ROOT / "lean"

STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

WAVE8_LEAN_FILES = [
    "AIRLean/IR/BitcodeLift.lean",
    "AIRLean/IR/WTO.lean",
    "AIRLean/IR/Reduce.lean",
    "AIRLean/Prove/ScalarEvol.lean",
    "AIRLean/Prove/MultiDimBounds.lean",
    "AIRLean/Prove/SliceMap.lean",
    "AIRLean/Prove/RegionSlice.lean",
    "AIRLean/Symb/CubeTree.lean",
    "AIRLean/Sem/CovTrace.lean",
    "AIRLean/Symb/Concolic.lean",
]

WAVE8_LEAN_MODULES = [
    "AIRLean.IR.BitcodeLift",
    "AIRLean.IR.WTO",
    "AIRLean.IR.Reduce",
    "AIRLean.Prove.ScalarEvol",
    "AIRLean.Prove.MultiDimBounds",
    "AIRLean.Prove.SliceMap",
    "AIRLean.Prove.RegionSlice",
    "AIRLean.Symb.CubeTree",
    "AIRLean.Sem.CovTrace",
    "AIRLean.Symb.Concolic",
]

HEADLINE_THEOREMS = [
    "AIRLean.IR.BitcodeLift.liftType_total_sound",
    "AIRLean.IR.BitcodeLift.liftBitcode_failClosed_unknownOp",
    "AIRLean.IR.BitcodeLift.liftBitcode_deterministic",
    "AIRLean.IR.WTO.checkWtoB_backedge_to_head",
    "AIRLean.IR.WTO.checkLoopInvCertB_sound",
    "AIRLean.IR.Reduce.backwardSlice_preserves_target",
    "AIRLean.IR.Reduce.reduceStep_monotone_size",
    "AIRLean.IR.Reduce.reduceStep_preserves_wfCFG",
    "AIRLean.Prove.ScalarEvol.scev_closedForm_eq",
    "AIRLean.Prove.ScalarEvol.scev_gridStride_noWrap_sound",
    "AIRLean.Prove.ScalarEvol.scev_tail_bound_sound",
    "AIRLean.Prove.MultiDimBounds.multiDimBounds_inRange",
    "AIRLean.Prove.MultiDimBounds.multiDimBounds_noWrap32",
    "AIRLean.Prove.MultiDimBounds.telescoping_contiguous_bound",
    "AIRLean.Prove.SliceMap.readAt_disjoint_writeRange",
    "AIRLean.Prove.SliceMap.readAt_hit_writeRange",
    "AIRLean.Prove.SliceMap.sliceMap_frame_preserved",
    "AIRLean.Prove.RegionSlice.regionChain_sound",
    "AIRLean.Prove.RegionSlice.checkRegionPlanB_sound",
    "AIRLean.Symb.CubeTree.cubeTree_covers_all_assignments",
    "AIRLean.Symb.CubeTree.cubeTree_complete_unsat",
    "AIRLean.Symb.CubeTree.checkCubeTreeLratB_sound",
    "AIRLean.Sem.CovTrace.covTrace_noninterfering",
    "AIRLean.Sem.CovTrace.runObserved_noninterfering",
    "AIRLean.Symb.Concolic.negateTraceAt_spec",
    "AIRLean.Symb.Concolic.genNegatedPrefixes_sound",
]


def _ensure_wave8_built() -> None:
    r = subprocess.run(
        ["lake", "build", *WAVE8_LEAN_MODULES],
        cwd=LEAN_DIR,
        capture_output=True,
        text=True,
        timeout=300,
    )
    assert r.returncode == 0, r.stdout + "\n" + r.stderr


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


@pytest.mark.lean
def test_wave8_lean_compile_and_forbidden_clean():
    """All 10 Wave 8 Lean files typecheck cleanly, have zero `partial def`, and pass `lean_forbidden.py`."""
    _ensure_wave8_built()
    for rel in WAVE8_LEAN_FILES:
        r = subprocess.run(
            ["lake", "env", "lean", rel],
            cwd=LEAN_DIR,
            capture_output=True,
            text=True,
            timeout=180,
        )
        assert r.returncode == 0, f"{rel} failed:\n{r.stdout}\n{r.stderr}"

    forb = subprocess.run(
        [sys.executable, str(REPO_ROOT / "scripts" / "lean_forbidden.py"), str(LEAN_DIR)],
        capture_output=True,
        text=True,
        timeout=120,
    )
    assert forb.returncode == 0, forb.stdout + "\n" + forb.stderr

    arch = subprocess.run(
        [sys.executable, str(REPO_ROOT / "scripts" / "arch_lint.py")],
        cwd=REPO_ROOT,
        capture_output=True,
        text=True,
        timeout=120,
    )
    assert arch.returncode == 0, arch.stdout + "\n" + arch.stderr


@pytest.mark.lean
def test_wave8_axioms_standard_only():
    """Every Wave 8 headline theorem depends ONLY on `{propext, Classical.choice, Quot.sound}`."""
    _ensure_wave8_built()
    imports = "\n".join(f"import {m}" for m in WAVE8_LEAN_MODULES)
    prints = "\n".join(f"#print axioms {t}" for t in HEADLINE_THEOREMS)
    out = _run_lean_stdin(f"{imports}\n{prints}\n")

    for thm in HEADLINE_THEOREMS:
        m = re.search(rf"'{re.escape(thm)}'\s+depends on axioms:\s*\[([^\]]*)\]", out)
        no_ax = re.search(rf"'{re.escape(thm)}'\s+does not depend on any axioms", out)
        assert m or no_ax, f"Missing axiom line for {thm} in:\n{out}"
        if m:
            used = {a.strip() for a in m.group(1).split(",") if a.strip()}
            extra = used - STANDARD_AXIOMS
            assert not extra, f"{thm} uses non-standard axioms: {extra}"


@pytest.mark.lean
def test_wave8_bitcode_lift_wto_reduce_oracles():
    """Executable Lean oracle tests for `BitcodeLift`, `WTO`, and `Reduce`."""
    _ensure_wave8_built()
    snippet = r"""
import AIRLean.IR.BitcodeLift
import AIRLean.IR.WTO
import AIRLean.IR.Reduce

open AIRLean.IR AIRLean.IR.Bitcode AIRLean.IR.BitcodeLift AIRLean.IR.WTO AIRLean.IR.Reduce AIRLean.IR.WF
open AIRLean.Symb AIRLean

#eval do
  -- 1. BitcodeLift: types, constants, instructions, fail-closed unknown op, wrapper determinism
  let types : Array BitcodeType := #[
    .void, .integer 32, .float, .pointer 1 1, .function false 0 #[3, 1], .unknown 99
  ]
  let tyOk := match liftType types 4 8 with | .ok (.func .void [.ptr (.int 32) 1, .int 32] false) => true | _ => false
  let tyFail := match liftType types 5 8 with | .error _ => true | .ok _ => false
  let tyOob := match liftType types 99 8 with | .error _ => true | .ok _ => false

  let cstOk := match decodeConstantRecord types 8 (some (.int 32)) 4 #[10] with
    | .ok (_, some c) => match c.val with | .int (.int 32) 5 => true | _ => false
    | _ => false
  let cstNeg := match decodeConstantRecord types 8 (some (.int 32)) 4 #[11] with
    | .ok (_, some c) => match c.val with | .int (.int 32) (-5) => true | _ => false
    | _ => false
  let cstFail := match decodeConstantRecord types 8 (some (.int 32)) 99 #[] with | .error _ => true | _ => false

  let fn0 : FnLiftState := {
    valTable := #[
      (.local "p" (.ptr (.int 32) 1), .ptr (.int 32) 1),
      (.int (.int 32) 1, .int 32),
      (.int (.int 32) 42, .int 32)
    ]
  }
  let recs : List RawInstRecord := [
    { code := 1, ops := #[1] },           -- DECLAREBLOCKS 1
    { code := 2, ops := #[1, 2, 0] },     -- BINOP add (42, 1) -> v3
    { code := 28, ops := #[1, 2, 32] },   -- CMP2 icmp eq -> v4
    { code := 24, ops := #[5, 2, 0, 0] }, -- STORE v3 -> p
    { code := 10, ops := #[] }            -- RET void
  ]
  let liftOk := match liftInstRecords types 8 fn0 recs with
    | .ok st => st.blocks.size == 1 && st.blocks[0]!.instrs.size == 4
    | .error _ => false
  let unkOpFail := match liftInstRecord types 8 fn0 { code := 77, ops := #[] } with
    | .error _ => true
    | .ok _ => false
  let unresValFail := match liftInstRecord types 8 fn0 { code := 2, ops := #[99, 1, 0] } with
    | .error _ => true
    | .ok _ => false

  -- 2. WTO: loop 0 -> 1 -> 2 -> 1, 2 -> 3
  let g : CFG.Graph := #[#[1], #[2], #[1, 3], #[]]
  let reach := computeReachable g 0
  let wto := buildWto g 0
  let wtoOk := checkWtoB g reach wto
  -- Bad WTO: back-edge 2 -> 1 without enclosing head 1
  let badWto : List WtoElem := [.vertex 0, .vertex 1, .vertex 2, .vertex 3]
  let wtoReject := !checkWtoB g reach badWto

  -- LoopInvCert: x starts in [0, 0] even (low bit 0), body adds 2; invariant = top WInt + LSB known 0
  let evenKb : KnownBits 8 := ⟨1#8, 0#8⟩
  let invAbs : AbsVal 8 := { wint := WInt.top 8, kb := evenKb }
  let initAbs : AbsVal 8 := { wint := WInt.const 0#8, kb := KnownBits.const 0#8 }
  let goodCert : LoopInvCert 8 := {
    g := g, reachable := reach, wto := wto, headBlock := 1,
    initAbs := initAbs, invAbs := invAbs, postAbs := invAbs,
    bodyOps := [.addConst 2#8]
  }
  let badCert : LoopInvCert 8 := { goodCert with bodyOps := [.addConst 1#8] }
  let invOk := checkLoopInvCertB goodCert && !checkLoopInvCertB badCert

  -- 3. Reduce: backward slice + branch folding + dead elim
  let fn : Function := {
    name := "k", ret := .void, params := [],
    blocks := #[
      { label := "entry", instrs := #[
          { res := some "a", ty := .int 32, op := .bin .add (.int (.int 32) 1) (.int (.int 32) 2), line := 1 },
          { res := some "dead", ty := .int 32, op := .bin .mul (.int (.int 32) 3) (.int (.int 32) 4), line := 2 },
          { res := some "b", ty := .int 32, op := .bin .add (.local "a" (.int 32)) (.int (.int 32) 5), line := 3 },
          { res := none, ty := .void, op := .condbr (.int (.int 1) 1) "exit" "exit", line := 4 }
        ] },
      { label := "exit", instrs := #[
          { res := none, ty := .void, op := .ret none, line := 5 }
        ] }
    ]
  }
  let sliced := reduceStep (.backwardSlice "entry" 2) fn
  let folded := reduceStep .simplifyBranches sliced
  let redOk := wfCFG fn && wfCFG folded &&
    decide (fnInstrCount sliced < fnInstrCount fn) &&
    decide (fnInstrCount folded ≤ fnInstrCount fn)

  IO.println s!"ORACLES1:{tyOk},{tyFail},{tyOob},{cstOk},{cstNeg},{cstFail},{liftOk},{unkOpFail},{unresValFail},{wtoOk},{wtoReject},{invOk},{redOk}"
"""
    out = _run_lean_stdin(snippet)
    assert "ORACLES1:true,true,true,true,true,true,true,true,true,true,true,true,true" in out, out


@pytest.mark.lean
def test_wave8_scev_multidim_slicemap_region_cubetree_cov_concolic_oracles():
    """Executable Lean oracle tests for `ScalarEvol`, `MultiDimBounds`, `SliceMap`,
    `RegionSlice`, `CubeTree`, `CovTrace`, and `Concolic`."""
    _ensure_wave8_built()
    snippet = r"""
import AIRLean.Prove.ScalarEvol
import AIRLean.Prove.MultiDimBounds
import AIRLean.Prove.SliceMap
import AIRLean.Prove.RegionSlice
import AIRLean.Symb.CubeTree
import AIRLean.Sem.CovTrace
import AIRLean.Symb.Concolic

open AIRLean.Prove.ScalarEvol AIRLean.Prove.MultiDimBounds AIRLean.Prove.SliceMap
open AIRLean.Prove.RegionSlice AIRLean.Symb.CubeTree AIRLean.Sem.CovTrace AIRLean.Symb.Concolic
open Std.Sat Std.Tactic.BVDecide

#eval do
  -- 4. ScalarEvol
  let env : SymEnv := fun i => if i == 0 then 3 else if i == 1 then 16 else 100
  let expr : ScevExpr := .addRec 0 (.symVar 0) (.symVar 1)
  let scevEq := (evalRec env expr 5 == evalAt env expr 5) && (evalAt env expr 5 == 83)
  let noWrapOk := checkGridStrideNoWrapB 1000000 65536 32 &&
                  !checkGridStrideNoWrapB (2 ^ 32 - 10) 64 32
  let tripOk := (gridStrideTripCount 3 16 100 == 7) && (gridStrideTripCount 100 16 100 == 0)

  -- 5. MultiDimBounds
  let acc3d : MultiDimAccess := {
    base := 0,
    dims := [{ dim := 4, strideBound := 24 }, { dim := 3, strideBound := 8 }, { dim := 2, strideBound := 4 }],
    off := 0, elemBytes := 4, bufBytes := 96
  }
  let mdOk := checkMultiDimBoundsB acc3d && checkMultiDimNoWrap32B acc3d &&
              !checkMultiDimBoundsB { acc3d with bufBytes := 92 } &&
              isContiguousStridesB [4, 3, 2] [6, 2, 1] &&
              !isContiguousStridesB [4, 3, 2] [8, 2, 1]

  -- 6. SliceMap
  let initMem : Nat → Nat := fun a => a + 1000
  let s1 : SliceNode := .writeRange 10 5 77 .base
  let s2 : SliceNode := .copyRange 20 10 5 s1
  let s3 : SliceNode := .writeRange 100 16 99 s2
  let smOk := (readAt initMem s3 12 == 77) &&
              (readAt initMem s3 22 == 77) &&
              (readAt initMem s3 105 == 99) &&
              (readAt initMem s3 50 == 1050) &&
              writesDisjointFromB s3 40 20 &&
              !writesDisjointFromB s3 12 4

  -- 7. RegionSlice
  let goodPlan : RegionPlanSpec := {
    entryFacts := [1],
    goalFacts := [3],
    protectedSlots := [10, 11],
    regions := [
      { name := "R1", reqFacts := [1], ensFacts := [2], modSlots := [0], cutAfter := some (.barrier 3) },
      { name := "R2", reqFacts := [2], ensFacts := [3], modSlots := [1], cutAfter := none }
    ]
  }
  let badPlanFrame : RegionPlanSpec := {
    goodPlan with
    regions := [{ name := "R1", reqFacts := [1], ensFacts := [3], modSlots := [10] }]
  }
  let regOk := checkRegionPlanB goodPlan && !checkRegionPlanB badPlanFrame

  -- 8. CubeTree + real per-cube LRAT verification!
  -- UNSAT CNF over 0-indexed vars 0, 1 (DIMACS literals 1, 2):
  -- Clause IDs (1-indexed): 1:(0,1), 2:(0,-1), 3:(-0,1), 4:(-0,-1)
  -- Leaf 0 (cube var0 = true) adds unit clause 5: (DIMACS +1).
  --   Clause 3 (-1, +2) + 5 (+1) -> unit (+2) (id 6); Clause 4 (-1, -2) + 5 (+1) + 6 (+2) -> empty (id 7)
  -- Leaf 1 (cube var0 = false) adds unit clause 5: (DIMACS -1).
  --   Clause 1 (+1, +2) + 5 (-1) -> unit (+2) (id 6); Clause 2 (+1, -2) + 5 (-1) + 6 (+2) -> empty (id 7)
  let cnf : CNF Nat := ⟨#[
    [(0, true), (1, true)],
    [(0, true), (1, false)],
    [(0, false), (1, true)],
    [(0, false), (1, false)]
  ]⟩
  let tree : CubeTree := .branch 0 (.leaf 0) (.leaf 1)
  let p0 : Array LRAT.IntAction := #[
    .addRup 6 #[2] #[5, 3],
    .addEmpty 7 #[5, 6, 4]
  ]
  let p1 : Array LRAT.IntAction := #[
    .addRup 6 #[2] #[5, 1],
    .addEmpty 7 #[5, 6, 2]
  ]
  let cubeOk := (tree.numLeaves == 2) &&
                checkCubeTreeLratB cnf tree [(0, p0), (1, p1)] &&
                !checkCubeTreeLratB cnf tree [(0, p0)]

  -- 9. CovTrace
  let stepFn : Nat → Nat := fun s => s + 1
  let obsFn : Nat → CovEvent := fun s =>
    if s % 2 == 0 then .edge 0 s (s + 1)
    else .branchInt 0 s true (Int.ofNat s) 10
  let (stObs, cov) := runObserved stepFn obsFn 4 (0, {})
  let stRaw := runUnobserved stepFn 4 0
  let fpDist := fp32BranchDist false 0x3f800000 0x40000000
  let fpNan := fp32BranchDist false 0x7fc00000 0x3f800000
  let covOk := (stObs == stRaw) && (cov.edges.length == 2) && (cov.totalSteps == 4) &&
               (fpDist.1 > 0 && fpDist.2 == 0) && (fpNan.1 == 0xffffffff)

  -- 10. Concolic
  let tr : BranchTrace := [
    { branchId := 10, taken := true, guardId := 100 },
    { branchId := 20, taken := false, guardId := 200 },
    { branchId := 30, taken := true, guardId := 300 }
  ]
  let neg1Ok := match negateTraceAt tr 1 with
    | some [e0, e1] => (e0 == tr[0]!) && (e1.branchId == 20) && (e1.taken == true)
    | _ => false
  let negOob := (negateTraceAt tr 3).isNone
  let genOk := (genNegatedPrefixes tr 1).length == 2

  IO.println s!"ORACLES2:{scevEq},{noWrapOk},{tripOk},{mdOk},{smOk},{regOk},{cubeOk},{covOk},{neg1Ok},{negOob},{genOk}"
"""
    out = _run_lean_stdin(snippet)
    assert "ORACLES2:true,true,true,true,true,true,true,true,true,true,true" in out, out


def test_air_reduce_shipped_import_hygiene():
    """`airlean/checks/air_reduce.py` is shipped and must never import dev-only packages."""
    path = REPO_ROOT / "airlean" / "checks" / "air_reduce.py"
    tree = ast.parse(path.read_text(encoding="utf-8"))
    forbidden = ("airlean.dev", "airlean.fuzz", "airlean.hunt", "airlean.targets")
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for alias in node.names:
                assert not alias.name.startswith(forbidden), f"Forbidden import: {alias.name}"
        elif isinstance(node, ast.ImportFrom):
            mod = node.module or ""
            assert not mod.startswith(forbidden), f"Forbidden import-from: {mod}"


def test_air_reduce_slice_fold_ddmin_and_witness_guard():
    """`air_reduce` backward-slices, folds constant branches, ddmins dead code, and preserves witnesses."""
    sample_ir = (
        "define void @k(i32 %x, ptr addrspace(1) %out) {\n"
        "entry:\n"
        "  %u0 = add i32 %x, 1\n"
        "  %noise1 = mul i32 %x, 99\n"
        "  %noise2 = xor i32 %noise1, 7\n"
        "  %idx = add i32 %u0, 4\n"
        "  store i32 %idx, ptr addrspace(1) %out\n"
        "  br i1 true, label %exit, label %dead_bb\n"
        "dead_bb:\n"
        "  %unused = sub i32 %x, 3\n"
        "  br label %exit\n"
        "exit:\n"
        "  ret void\n"
        "}\n"
    )

    def witness_has_store_and_u0(ir: str) -> bool:
        return "store i32 %idx" in ir and "%u0 = add i32 %x, 1" in ir and "%idx = add i32 %u0, 4" in ir

    res = air_reduce.reduce_air_kernel(
        sample_ir,
        witness_has_store_and_u0,
        target_block="entry",
        target_idx=4,
        run_ddmin=True,
    )
    assert res.witness_preserved is True
    assert res.reduced_instrs < res.original_instrs
    assert "%noise1" not in res.reduced_ir
    assert "%noise2" not in res.reduced_ir
    assert "br label %exit" in res.reduced_ir
    assert witness_has_store_and_u0(res.reduced_ir)

    # Fail-closed when initial witness does not hold
    res_fail = air_reduce.reduce_air_kernel(sample_ir, lambda _ir: False)
    assert res_fail.witness_preserved is False
    assert res_fail.reduced_ir == sample_ir


@pytest.mark.lean
def test_air_reduce_lean_bridge():
    """`verify_reduce_via_lean` verifies CFG well-formedness & monotone size in Lean `IR.Reduce`."""
    _ensure_wave8_built()
    sample_ir = (
        "define void @k(i32 %x) {\n"
        "entry:\n"
        "  %a = add i32 %x, 1\n"
        "  %dead = add i32 %x, 2\n"
        "  %b = add i32 %a, 3\n"
        "  br i1 true, label %exit, label %exit\n"
        "exit:\n"
        "  ret void\n"
        "}\n"
    )
    fn = air_reduce.parse_air_function(sample_ir)
    ok, out = air_reduce.verify_reduce_via_lean(fn, target_block="entry", target_idx=2, lean_dir=LEAN_DIR)
    assert ok, out


def test_eqsat_diff_certified_variants_and_miscompile_detection():
    """`eqsat_diff` saturates `BvExpr`, rejects uncertified variants, and flags AGX miscompiles."""
    x = eqsat_diff.BvExpr.var("x", 32)
    y = eqsat_diff.BvExpr.var("y", 32)
    # (x * 8) + (y % 16) + (x / 10)
    orig = eqsat_diff.BvExpr.add(
        eqsat_diff.BvExpr.add(
            eqsat_diff.BvExpr.mul(x, eqsat_diff.BvExpr.const(8, 32), 32),
            eqsat_diff.BvExpr.urem(y, eqsat_diff.BvExpr.const(16, 32), 32),
            32,
        ),
        eqsat_diff.BvExpr.udiv(x, eqsat_diff.BvExpr.const(10, 32), 32),
        32,
    )

    eg = eqsat_diff.CertifiedEGraph(orig)
    n_nodes = eg.saturate(max_depth=2, max_nodes=32)
    cands = eg.candidate_variants(limit=16)
    assert n_nodes >= 4
    assert len(cands) >= 3

    # Exact reference equivalence check across random & boundary inputs
    xs = np.array([0, 1, 7, 15, 16, 255, 0x7FFFFFFF, 0xFFFFFFFF], dtype=np.uint32)
    ys = np.array([0, 1, 15, 16, 17, 1023, 0x80000000, 0xFFFFFFFF], dtype=np.uint32)
    for var_expr, _steps in cands:
        for xv, yv in zip(xs.tolist(), ys.tolist(), strict=True):
            assert eqsat_diff.eval_bv_expr(orig, {"x": xv, "y": yv}) == eqsat_diff.eval_bv_expr(
                var_expr, {"x": xv, "y": yv}
            )

    # Uncertified variants must be strictly rejected
    rep_rej = eqsat_diff.run_eqsat_differential(
        orig,
        inputs=(xs, ys),
        runner=lambda _msl, inp: inp[0],
        certify_fn=lambda _o, _v, _s: (False, "rejected"),
        max_variants=4,
    )
    assert rep_rej.certified_count == 0
    assert rep_rej.rejected_uncertified == rep_rej.candidates_generated
    assert rep_rej.findings == []

    # Simulated AGX miscompile on `<<` variant is caught!
    def buggy_agx_runner(msl: str, inp: tuple[np.ndarray, np.ndarray]) -> np.ndarray:
        out = (inp[0] * np.uint32(8)) + (inp[1] % np.uint32(16)) + (inp[0] // np.uint32(10))
        if "<<" in msl:
            out = out.copy()
            out[2] = np.uint32(int(out[2]) ^ 1)
        return out

    rep_bug = eqsat_diff.run_eqsat_differential(
        orig,
        inputs=(xs, ys),
        runner=buggy_agx_runner,
        certify_fn=lambda _o, _v, _s: (True, "ok"),
        max_variants=6,
    )
    assert rep_bug.certified_count >= 1
    assert len(rep_bug.findings) >= 1
    assert rep_bug.findings[0].first_index == 2


@pytest.mark.lean
def test_eqsat_diff_lean_verified_rewrites_certification():
    """`certify_steps_in_lean` certifies `mulPow2ToShl` & `fastDivmod32` via Lean `VerifiedRewrites`."""
    _ensure_wave8_built()
    x = eqsat_diff.BvExpr.var("x", 32)
    orig = eqsat_diff.BvExpr.udiv(x, eqsat_diff.BvExpr.const(10, 32), 32)
    eg = eqsat_diff.CertifiedEGraph(orig)
    eg.saturate(max_depth=1, max_nodes=8)
    cands = eg.candidate_variants(limit=4)
    assert len(cands) == 1
    var_expr, steps = cands[0]
    assert steps[0].rule == "fastDivmod32"
    ok, out = eqsat_diff.certify_steps_in_lean(orig, var_expr, steps, lean_dir=LEAN_DIR)
    assert ok, out

    # Tampered magic multiplier must be rejected by Lean VerifiedRewrites!
    bad_step = eqsat_diff.RewriteStepSpec("fastDivmod32", ("fastDiv32", 10, 12345, 0), orig, var_expr)
    ok_bad, _ = eqsat_diff.certify_steps_in_lean(orig, var_expr, (bad_step,), lean_dir=LEAN_DIR)
    assert not ok_bad


def test_compiler_fuzz_4stage_and_ice_classification():
    """`compiler_fuzz` enforces Stage-0 WF gate, deduplicates ICEs, and ignores normal errors."""
    # ICE classifier tests
    ice_sig, sig1 = compiler_fuzz.classify_compiler_failure("msl_to_air", -11, "")
    assert ice_sig and sig1.startswith("msl_to_air:sig11:")
    ice_assert, sig2 = compiler_fuzz.classify_compiler_failure(
        "air_to_metallib", 1, "Assertion failed: (Ty && \"bad\"), file AGX.cpp"
    )
    assert ice_assert and "assertion failed" in sig2
    ice_to, sig3 = compiler_fuzz.classify_compiler_failure("metallib_to_pso", -1, "", timed_out=True)
    assert ice_to and sig3 == "metallib_to_pso:timeout"
    not_ice, sig4 = compiler_fuzz.classify_compiler_failure("msl_to_air", 1, "error: undeclared identifier 'foo'")
    assert not not_ice and sig4 == ""

    # 4-stage pipeline with mock stages: seed 0 passes, seed 1 rejected at WF gate, seed 2 ICEs at Stage 3
    def mock_wf(air: str) -> tuple[bool, str]:
        return ("fuzz_k_1" not in air, "mock")

    def mock_s1(_msl: str, wd: Path, _cfg: compiler_fuzz.CompilerFuzzConfig) -> compiler_fuzz.StageOutcome:
        p = wd / "a.air"
        p.write_bytes(b"air")
        return compiler_fuzz.StageOutcome("msl_to_air", True, artifact_path=str(p))

    def mock_s2(_air: str, wd: Path, _cfg: compiler_fuzz.CompilerFuzzConfig) -> compiler_fuzz.StageOutcome:
        p = wd / "a.metallib"
        p.write_bytes(b"lib")
        return compiler_fuzz.StageOutcome("air_to_metallib", True, artifact_path=str(p))

    def mock_s3(_lib: str, kname: str, _cfg: compiler_fuzz.CompilerFuzzConfig) -> compiler_fuzz.StageOutcome:
        if kname == "fuzz_k_2":
            is_ice, sig = compiler_fuzz.classify_compiler_failure(
                "metallib_to_pso", -6, "AGX compiler crashed with SIGABRT"
            )
            return compiler_fuzz.StageOutcome("metallib_to_pso", False, is_ice=is_ice, returncode=-6, signature=sig)
        return compiler_fuzz.StageOutcome("metallib_to_pso", True)

    summary = compiler_fuzz.fuzz_compiler_4stage(
        [0, 1, 2],
        wf_checker=mock_wf,
        stage1_fn=mock_s1,
        stage2_fn=mock_s2,
        stage3_fn=mock_s3,
    )
    assert summary.total_seeds == 3
    assert summary.wf_rejected == 1
    assert summary.completed_all_stages == 1
    assert summary.ice_count == 1
    assert len(summary.unique_ice_signatures) == 1
    assert summary.reports[1].reached_stage == "wf_gate"
    assert not summary.reports[1].ice_detected
    assert summary.reports[2].ice_detected and summary.reports[2].ice_stage == "metallib_to_pso"


@pytest.mark.lean
def test_compiler_fuzz_lean_wf_gate_accepts_valid_and_rejects_broken_ir():
    """Stage-0 Lean `IR.WF` precondition gate accepts generated valid AIR and rejects broken CFG IR."""
    _ensure_wave8_built()
    _msl, valid_air = compiler_fuzz.generate_valid_msl_and_air(42)
    ok_valid, out_valid = compiler_fuzz.check_air_wf_via_lean(valid_air, lean_dir=LEAN_DIR)
    assert ok_valid, out_valid

    broken_air = (
        "define void @bad(i32 %x) {\n"
        "entry:\n"
        "  br label %nonexistent_block\n"
        "}\n"
    )
    ok_bad, _out_bad = compiler_fuzz.check_air_wf_via_lean(broken_air, lean_dir=LEAN_DIR)
    assert not ok_bad
