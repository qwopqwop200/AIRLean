"""Wave 6 regression & soundness test suite:
Graphics, Mesh, Quad-Uniformity, TexelRace, Raytracing (BLAS/TLAS/IFT/LBVH),
RenderFeedback, Video/IOSurface, FFT `bitReverse`, Parallel Algorithm Oracles,
FrontierLint, AllocRing, and `--cpu-ref` Differential & CPU LLVM-IR Bridge.
"""
from __future__ import annotations

import ast
import shutil
import stat
import struct
import subprocess
import sys
from pathlib import Path

import numpy as np
import pytest

from airlean.air import cpu_ir
from airlean.checks import cpu_ref
from airlean.dispatch import CONFIRMED, SUSPECT
from airlean.fuzz import lbvh_synth
from airlean.gpu import algo_oracle

REPO_ROOT = Path(__file__).resolve().parents[2]
LEAN_DIR = REPO_ROOT / "lean"

WAVE6_LEAN_MODULES = [
    "AIRLean.Sem.MeshState",
    "AIRLean.Sem.QuadUniform",
    "AIRLean.Sem.TexelRace",
    "AIRLean.Hazard.AccelOrder",
    "AIRLean.Hazard.RenderFeedback",
    "AIRLean.Api.IosurfaceCheck",
    "AIRLean.Overflow.BitRevKnownBits",
    "AIRLean.Verdict.SortCheck",
    "AIRLean.Verdict.AlgoOracle",
    "AIRLean.Verdict.FrontierLint",
    "AIRLean.Check.AllocRing",
    "AIRLean.Verdict.CpuRefGate",
]

WAVE6_LEAN_FILES = [
    LEAN_DIR / (mod.replace(".", "/") + ".lean") for mod in WAVE6_LEAN_MODULES
]

HEADLINE_THEOREMS = [
    "AIRLean.Sem.MeshState.mesh_benign_uniform_primCount_safe",
    "AIRLean.Sem.MeshState.mesh_oob_vertex_detected",
    "AIRLean.Sem.MeshState.mesh_primCount_overflow_detected",
    "AIRLean.Sem.QuadUniform.quadFlow_join_comm",
    "AIRLean.Sem.QuadUniform.quadFlow_join_assoc",
    "AIRLean.Sem.QuadUniform.afterDiscard_deriv_definite_ub",
    "AIRLean.Sem.QuadUniform.uniform_deriv_safe",
    "AIRLean.Sem.TexelRace.texelRace_disjoint_coords_safe",
    "AIRLean.Sem.TexelRace.texelRace_barrierScope_sound",
    "AIRLean.Hazard.AccelOrder.accelOrder_missing_fence_sound",
    "AIRLean.Hazard.AccelOrder.ift_unset_slot_detected",
    "AIRLean.Hazard.AccelOrder.scratch_overlap_detected",
    "AIRLean.Hazard.RenderFeedback.renderFeedback_same_tex_rw_detected",
    "AIRLean.Hazard.RenderFeedback.memoryless_store_invalid",
    "AIRLean.Hazard.RenderFeedback.renderCompute_stageMask_sound",
    "AIRLean.Api.IosurfaceCheck.oddWidth_half_underalloc",
    "AIRLean.Api.IosurfaceCheck.iosurface_stride_sound",
    "AIRLean.Overflow.BitRevKnownBits.bitrev_knownBits_sound",
    "AIRLean.Overflow.BitRevKnownBits.bitrev_lshr_lt_pow2",
    "AIRLean.Verdict.SortCheck.sortCheck_valid_perm_sorted",
    "AIRLean.Verdict.SortCheck.sortCheck_inversion_witness_sound",
    "AIRLean.Verdict.AlgoOracle.scanOracle_sound",
    "AIRLean.Verdict.AlgoOracle.histogramOracle_conservation_sound",
    "AIRLean.Verdict.FrontierLint.frontierLint_never_definite",
    "AIRLean.Check.AllocRing.allocRing_doubleAlloc_witness_sound",
    "AIRLean.Verdict.CpuRefGate.cpuRefGate_mismatch_sound",
]

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def _ensure_wave6_built() -> None:
    r = subprocess.run(
        ["lake", "build", *WAVE6_LEAN_MODULES],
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
        timeout=180,
    )
    assert r.returncode == 0, r.stdout + "\n" + r.stderr
    return r.stdout


@pytest.fixture(scope="module", autouse=True)
def _build_lean_once() -> None:
    _ensure_wave6_built()


# ---------------------------------------------------------------------------
# 1. Lean Compilation, Axiom Audit, Forbidden Constructs & Import Hygiene
# ---------------------------------------------------------------------------


@pytest.mark.lean
def test_wave6_lean_all_files_compile_and_zero_partial():
    """Every Wave 6 Lean module exists, compiles cleanly, and has zero `partial def`."""
    for path in WAVE6_LEAN_FILES:
        assert path.exists(), f"Missing Lean module: {path}"
        text = path.read_text(encoding="utf-8")
        assert "partial def" not in text, f"Forbidden `partial def` in {path}"
        r = subprocess.run(
            ["lake", "env", "lean", str(path.relative_to(LEAN_DIR))],
            cwd=LEAN_DIR,
            capture_output=True,
            text=True,
            timeout=120,
        )
        assert r.returncode == 0, f"{path.name} failed:\n{r.stdout}\n{r.stderr}"


@pytest.mark.lean
def test_wave6_lean_forbidden_clean():
    """`scripts/lean_forbidden.py` reports clean across the Lean tree."""
    r = subprocess.run(
        [sys.executable, str(REPO_ROOT / "scripts" / "lean_forbidden.py"), str(LEAN_DIR)],
        capture_output=True,
        text=True,
        timeout=120,
    )
    assert r.returncode == 0, r.stdout + "\n" + r.stderr


@pytest.mark.lean
def test_wave6_headline_theorems_standard_axioms_only():
    """All 26 Wave 6 headline theorems depend ONLY on `propext`, `Classical.choice`, `Quot.sound`."""
    imports = "\n".join(f"import {m}" for m in WAVE6_LEAN_MODULES)
    prints = "\n".join(f"#print axioms {thm}" for thm in HEADLINE_THEOREMS)
    out = _run_lean_stdin(imports + "\n\n" + prints + "\n")

    for thm in HEADLINE_THEOREMS:
        # Lean prints either `'<thm>' does not depend on any axioms` or
        # `'<thm>' depends on axioms: [a, b, ...]`
        matching = [ln for ln in out.splitlines() if f"'{thm}'" in ln]
        assert matching, f"Missing #print axioms output for {thm}:\n{out}"
        line = matching[0]
        if "does not depend on any axioms" in line:
            continue
        assert "depends on axioms:" in line, f"Unexpected axiom line: {line}"
        bracket = line.split("[", 1)[1].rsplit("]", 1)[0]
        used = {a.strip() for a in bracket.split(",") if a.strip()}
        forbidden = used - ALLOWED_AXIOMS
        assert not forbidden, f"{thm} uses disallowed axioms {forbidden}: {line}"


def test_shipped_modules_do_not_import_dev_packages():
    """Shipped Python modules (`algo_oracle.py`, `cpu_ref.py`, `cpu_ir.py`) must never import
    dev-only packages (`airlean.fuzz`, `airlean.dev`, `airlean.hunt`, `airlean.targets`)."""
    shipped = [
        REPO_ROOT / "airlean/gpu/algo_oracle.py",
        REPO_ROOT / "airlean/checks/cpu_ref.py",
        REPO_ROOT / "airlean/air/cpu_ir.py",
    ]
    forbidden_prefixes = ("airlean.fuzz", "airlean.dev", "airlean.hunt", "airlean.targets")
    for p in shipped:
        tree = ast.parse(p.read_text(encoding="utf-8"), filename=str(p))
        for node in ast.walk(tree):
            if isinstance(node, ast.Import):
                for alias in node.names:
                    assert not alias.name.startswith(forbidden_prefixes), (p, alias.name)
            elif isinstance(node, ast.ImportFrom) and node.module:
                assert not node.module.startswith(forbidden_prefixes), (p, node.module)


# ---------------------------------------------------------------------------
# 2. Lean Buggy vs Fixed Pairs for All 12 Pure Lean 4 Modules
# ---------------------------------------------------------------------------


@pytest.mark.lean
def test_lean_mesh_state_buggy_vs_fixed():
    snippet = """
import AIRLean.Sem.MeshState
open AIRLean.Sem.MeshState

#eval do
  let cfg : MeshConfig := { maxVertices := 64, maxPrimitives := 32, topology := .triangle }
  -- Fixed: two threads writing the SAME valid primitive count + valid vertex/position/index
  let fixed := runMeshOps cfg [
    .setPrimitiveCount 0 16,
    .setPrimitiveCount 1 16,
    .setVertex 0 63,
    .setPosition 0 63,
    .setIndex 0 95 63
  ]
  -- Buggy 1: primitive count overflow (33 > 32)
  let bugOvf := runMeshOps cfg [.setPrimitiveCount 0 33]
  -- Buggy 2: conflicting multi-thread primitive count race (10 vs 12)
  let bugRace := runMeshOps cfg [.setPrimitiveCount 0 10, .setPrimitiveCount 1 12]
  -- Buggy 3: OOB vertex (64 >= 64) and OOB index (96 >= 32*3)
  let bugOob := runMeshOps cfg [.setVertex 2 64, .setIndex 2 96 0]
  -- Object shader: fixed vs unset grid vs exceeding total limit
  let objFixed := ObjectGridState.finalize ((ObjectGridState.setThreadgroupsPerGrid {} 8 8 1))
  let objUnset := ObjectGridState.finalize {}
  let objOver := ObjectGridState.finalize (ObjectGridState.setThreadgroupsPerGrid {} 64 64 1)
  IO.println s!"MESH:{fixed.findings.isEmpty},{!bugOvf.findings.isEmpty},{!bugRace.findings.isEmpty},{bugOob.findings.length == 2},{objFixed.findings.isEmpty},{!objUnset.findings.isEmpty},{!objOver.findings.isEmpty}"
"""
    out = _run_lean_stdin(snippet)
    assert "MESH:true,true,true,true,true,true,true" in out, out


@pytest.mark.lean
def test_lean_quad_uniform_buggy_vs_fixed():
    snippet = """
import AIRLean.Sem.QuadUniform
open AIRLean.Sem.QuadUniform

#eval do
  -- Buggy 1: derivative after discard_fragment -> DEFINITE
  let cfgDiscard : QuadCFG := {
    entry := 0,
    blocks := [
      { id := 0, instrs := [.discardFragment, .deriv .dfdx 42], term := .ret }
    ]
  }
  let fDiscard := analyzeCFG cfgDiscard
  let okDiscard := fDiscard.any fun f => f.tier == QuadTier.definite && f.flow == QuadFlow.afterDiscard

  -- Buggy 2: implicit-LOD sample in provably non-uniform branch -> DEFINITE
  let cfgNonUnif : QuadCFG := {
    entry := 0,
    blocks := [
      { id := 0, instrs := [], term := .condBr false true 1 2 (some 3) },
      { id := 1, instrs := [.deriv .sampleImplicitLod 77], term := .br 3 },
      { id := 2, instrs := [], term := .br 3 },
      { id := 3, instrs := [], term := .ret }
    ]
  }
  let fNonUnif := analyzeCFG cfgNonUnif
  let okNonUnif := fNonUnif.any fun f => f.tier == QuadTier.definite && f.flow == QuadFlow.nonUniform

  -- Zero-FP: unknown branch uniformity -> SUSPECT only, never DEFINITE
  let cfgUnknown : QuadCFG := {
    entry := 0,
    blocks := [
      { id := 0, instrs := [], term := .condBr false false 1 2 (some 3) },
      { id := 1, instrs := [.deriv .fwidth 88], term := .br 3 },
      { id := 2, instrs := [], term := .br 3 },
      { id := 3, instrs := [], term := .ret }
    ]
  }
  let fUnk := analyzeCFG cfgUnknown
  let okUnk := fUnk.all (fun f => f.tier == QuadTier.suspect) && !fUnk.isEmpty

  -- Fixed: uniform branch + explicit-LOD sample after discard -> SAFE (0 findings)
  let cfgFixed : QuadCFG := {
    entry := 0,
    blocks := [
      { id := 0, instrs := [.deriv .dfdy 10], term := .condBr true false 1 2 (some 3) },
      { id := 1, instrs := [.discardFragment, .sampleExplicitLod 20], term := .br 3 },
      { id := 2, instrs := [.deriv .dfdx 30], term := .br 3 },
      { id := 3, instrs := [], term := .ret }
    ]
  }
  let fFixed := analyzeCFG cfgFixed
  IO.println s!"QUAD:{okDiscard},{okNonUnif},{okUnk},{fFixed.isEmpty}"
"""
    out = _run_lean_stdin(snippet)
    assert "QUAD:true,true,true,true" in out, out


@pytest.mark.lean
def test_lean_texel_race_buggy_vs_fixed():
    snippet = """
import AIRLean.Sem.TexelRace
open AIRLean.Sem.TexelRace

#eval do
  let locA : TexelLoc := { texId := 1, mip := 0, slice := 0, x := 4, y := 5, z := 0 }
  let locB : TexelLoc := { texId := 1, mip := 0, slice := 0, x := 4, y := 6, z := 0 }
  let w0 : TexelEvent := { pos := 1, passId := 10, threadId := 0, loc := locA, kind := .write }
  let r1 : TexelEvent := { pos := 3, passId := 10, threadId := 1, loc := locA, kind := .read }
  let rDisj : TexelEvent := { pos := 3, passId := 10, threadId := 1, loc := locB, kind := .read }

  -- Buggy 1: intra-pass RAW with buffersOnly barrier (must NOT suppress texel race)
  let trBufOnly : TexelTrace := {
    events := [w0, r1],
    barriers := [{ pos := 2, passId := 10, scope := .buffersOnly }]
  }
  -- Fixed 1: intra-pass RAW with textures barrier
  let trTexBar : TexelTrace := {
    events := [w0, r1],
    barriers := [{ pos := 2, passId := 10, scope := .textures }]
  }
  -- Fixed 2: disjoint coordinates without barrier
  let trDisj : TexelTrace := { events := [w0, rDisj] }

  -- Buggy 2: inter-pass ping-pong texture RAW without pass edge
  let rPass2 : TexelEvent := { pos := 5, passId := 20, threadId := 0, loc := locA, kind := .read }
  let trPingBug : TexelTrace := { events := [w0, rPass2], passEdges := [] }
  -- Fixed 3: inter-pass ping-pong ordered by pass edge 10 -> 20
  let trPingFix : TexelTrace := { events := [w0, rPass2], passEdges := [{ srcPass := 10, dstPass := 20 }] }

  IO.println s!"TEXEL:{!(checkTexelRaces trBufOnly).isEmpty},{(checkTexelRaces trTexBar).isEmpty},{(checkTexelRaces trDisj).isEmpty},{!(checkTexelRaces trPingBug).isEmpty},{(checkTexelRaces trPingFix).isEmpty}"
"""
    out = _run_lean_stdin(snippet)
    assert "TEXEL:true,true,true,true,true" in out, out


@pytest.mark.lean
def test_lean_accel_order_buggy_vs_fixed():
    snippet = """
import AIRLean.Hazard.AccelOrder
open AIRLean.Hazard.AccelOrder

#eval do
  let blasBuild : AccelEvent := {
    id := 1, pos := 1, encId := 10, kind := .build, accelId := 100,
    scratch? := some { bufId := 9, offset := 0, size := 4096 }
  }
  let blasBuild2 : AccelEvent := {
    id := 2, pos := 2, encId := 11, kind := .build, accelId := 101,
    scratch? := some { bufId := 9, offset := 2048, size := 4096 }
  }
  let tlasBuild : AccelEvent := {
    id := 3, pos := 3, encId := 20, kind := .build, accelId := 200,
    childBlas := [100]
  }
  let writeSz : AccelEvent := {
    id := 4, pos := 4, encId := 21, kind := .writeSize, accelId := 100,
    sizeBuf? := some 77
  }
  let compactOp : AccelEvent := {
    id := 5, pos := 5, encId := 22, kind := .compact, accelId := 100,
    sizeBuf? := some 77
  }
  let traceBadIft : AccelEvent := {
    id := 6, pos := 6, encId := 30, kind := .traceRay, accelId := 200,
    ift? := some { iftId := 50, tableSize := 4, boundSlots := [0, 1], usedSlots := [0, 2, 5] }
  }
  let traceGoodIft : AccelEvent := {
    id := 6, pos := 6, encId := 30, kind := .traceRay, accelId := 200,
    ift? := some { iftId := 50, tableSize := 4, boundSlots := [0, 1, 2], usedSlots := [0, 2] }
  }

  -- Buggy: missing fences, scratch overlap, unset + OOB IFT slots
  let trBug : AccelTrace := {
    events := [blasBuild, blasBuild2, tlasBuild, writeSz, compactOp, traceBadIft]
  }
  let fsBug := checkAccelTrace trBug
  let hasFence := fsBug.any fun | .missingFence 1 3 _ => true | _ => false
  let hasCompactFence := fsBug.any fun | .missingFence 4 5 _ => true | _ => false
  let hasScratch := fsBug.any fun | .scratchOverlap 1 2 9 => true | _ => false
  let hasUnset := fsBug.any fun | .iftUnsetSlot 6 50 2 => true | _ => false
  let hasOob := fsBug.any fun | .iftOobSlot 6 50 5 4 => true | _ => false

  -- Fixed: ordered encoders, non-overlapping scratch, bound IFT slots
  let blasBuild2Ok := { blasBuild2 with scratch? := some { bufId := 9, offset := 4096, size := 4096 } }
  let trFix : AccelTrace := {
    events := [blasBuild, blasBuild2Ok, tlasBuild, writeSz, compactOp, traceGoodIft],
    orderedEncs := [(10, 20), (10, 21), (21, 22), (20, 30), (22, 30)]
  }
  let fsFix := checkAccelTrace trFix
  IO.println s!"ACCEL:{hasFence},{hasCompactFence},{hasScratch},{hasUnset},{hasOob},{fsFix.isEmpty}"
"""
    out = _run_lean_stdin(snippet)
    assert "ACCEL:true,true,true,true,true,true" in out, out


@pytest.mark.lean
def test_lean_render_feedback_buggy_vs_fixed():
    snippet = """
import AIRLean.Hazard.RenderFeedback
open AIRLean.Hazard.RenderFeedback

#eval do
  -- Buggy pass: feedback loop on tex 5 + memoryless store on tex 6 + MSAA resolve missing target on tex 7
  let bugPass : RenderPass := {
    passId := 1,
    attachments := [
      { texId := 5, kind := .color, loadAction := .clear, storeAction := .store, storageMode := .privateMode },
      { texId := 6, kind := .depth, loadAction := .clear, storeAction := .store, storageMode := .memoryless },
      { texId := 7, kind := .color, loadAction := .clear, storeAction := .multisampleResolve,
        storageMode := .memoryless, sampleCount := 4, resolveTexId? := none }
    ],
    sampledTexIds := [5]
  }
  let fsBug := checkRenderPass bugPass
  let hasFb := fsBug.any fun | .feedbackLoop 1 5 .color => true | _ => false
  let hasMem := fsBug.any fun | .memorylessStoreInvalid 1 6 => true | _ => false
  let hasMsaa := fsBug.any fun | .msaaResolveInvalid 1 7 _ => true | _ => false

  -- Fixed pass: distinct sampled tex, memoryless depth dontCare, valid MSAA resolve to tex 8
  let fixPass : RenderPass := {
    passId := 1,
    attachments := [
      { texId := 5, kind := .color, loadAction := .clear, storeAction := .store, storageMode := .privateMode },
      { texId := 6, kind := .depth, loadAction := .clear, storeAction := .dontCare, storageMode := .memoryless },
      { texId := 7, kind := .color, loadAction := .clear, storeAction := .multisampleResolve,
        storageMode := .memoryless, sampleCount := 4, resolveTexId? := some 8 }
    ],
    sampledTexIds := [9]
  }
  let fsFix := checkRenderPass fixPass

  -- Compute -> Fragment stage-exact ordering: wrong stage mask vs right stage mask
  let compWrite : StageOp := { opId := 1, passId := 10, pos := 1, stageMask := stageDispatch, texId := 42, isWrite := true }
  let fragRead  : StageOp := { opId := 2, passId := 20, pos := 2, stageMask := stageFragment, texId := 42, isWrite := false }
  let wrongBar  : StageBarrier := { srcPassId := 10, dstPassId := 20, afterStages := stageDispatch, beforeStages := stageVertex }
  let rightBar  : StageBarrier := { srcPassId := 10, dstPassId := 20, afterStages := stageDispatch, beforeStages := stageFragment }
  let hazBug := checkStageHazards [compWrite, fragRead] [wrongBar]
  let hazFix := checkStageHazards [compWrite, fragRead] [rightBar]

  IO.println s!"RENDER:{hasFb},{hasMem},{hasMsaa},{fsFix.isEmpty},{!hazBug.isEmpty},{hazFix.isEmpty}"
"""
    out = _run_lean_stdin(snippet)
    assert "RENDER:true,true,true,true,true,true" in out, out


@pytest.mark.lean
def test_lean_iosurface_and_bitrev_buggy_vs_fixed():
    snippet = """
import AIRLean.Api.IosurfaceCheck
import AIRLean.Overflow.BitRevKnownBits
open AIRLean.Api.IosurfaceCheck AIRLean.Overflow.BitRevKnownBits AIRLean

#eval do
  -- Buggy NV12 odd width 1921x1081 with floor division chroma width 960 (< 961)
  let nv12Bug : IosurfaceDesc := {
    format := .nv12, lumaWidth := 1921, lumaHeight := 1081,
    planes := [
      { planeIdx := 0, width := 1921, height := 1081, bytesPerRow := 1936,
        bytesPerElement := 1, offset := 0, allocBytes := 1936 * 1081, minRowAlign := 16 },
      { planeIdx := 1, width := 960, height := 540, bytesPerRow := 1920,
        bytesPerElement := 2, offset := 0, allocBytes := 1920 * 540, minRowAlign := 16 }
    ]
  }
  -- Fixed NV12 odd width 1921x1081 with ceiling chroma 961x541 and 16-byte aligned stride 1936
  let nv12Fix : IosurfaceDesc := {
    format := .nv12, lumaWidth := 1921, lumaHeight := 1081,
    planes := [
      { planeIdx := 0, width := 1921, height := 1081, bytesPerRow := 1936,
        bytesPerElement := 1, offset := 0, allocBytes := 1936 * 1081, minRowAlign := 16 },
      { planeIdx := 1, width := 961, height := 541, bytesPerRow := 1936,
        bytesPerElement := 2, offset := 0, allocBytes := 1936 * 541, minRowAlign := 16 }
    ]
  }
  -- Buggy stride alignment (1922 not divisible by 16)
  let badStride : PlaneSpec := {
    planeIdx := 0, width := 1921, height := 10, bytesPerRow := 1922,
    bytesPerElement := 1, offset := 0, allocBytes := 19220, minRowAlign := 16
  }

  -- BitRev KnownBits for N = 1024 (log2N = 10) and N = 65536 (log2N = 16)
  let kb10 := KnownBits.lshr (knownBitsBitReverse (KnownBits.top 32)) (32 - 10)
  let kb16 := KnownBits.lshr (knownBitsBitReverse (KnownBits.top 32)) (32 - 16)
  let x : BitVec 32 := 0xCAFEBABE#32
  let fft10 := (bitReverse x >>> 22).toNat
  let fft16 := (bitReverse x >>> 16).toNat
  let invOk := bitReverse (bitReverse x) == x
  IO.println s!"IOBIT:{!(checkIosurface nv12Bug).isEmpty},{(checkIosurface nv12Fix).isEmpty},{!(checkPlaneStride badStride).isEmpty},{kb10.uMax == 1023},{kb16.uMax == 65535},{decide (fft10 < 1024)},{decide (fft16 < 65536)},{invOk}"
"""
    out = _run_lean_stdin(snippet)
    assert "IOBIT:true,true,true,true,true,true,true,true" in out, out


@pytest.mark.lean
def test_lean_sort_algo_frontier_allocring_cpurefgate():
    snippet = """
import AIRLean.Verdict.SortCheck
import AIRLean.Verdict.AlgoOracle
import AIRLean.Verdict.FrontierLint
import AIRLean.Check.AllocRing
import AIRLean.Verdict.CpuRefGate

open AIRLean.Verdict.SortCheck
open AIRLean.Verdict.AlgoOracle
open AIRLean.Verdict.FrontierLint
open AIRLean.Check.AllocRing
open AIRLean.Verdict.CpuRefGate

#eval do
  -- 1. SortCheck: IEEE f32 totalOrder (-Inf < -0.0 < +0.0 < +1.0)
  let negInf : KVEntry := { keyBits := 0xFF800000, origIdx := 0 }
  let negZ   : KVEntry := { keyBits := 0x80000000, origIdx := 1 }
  let posZ   : KVEntry := { keyBits := 0x00000000, origIdx := 2 }
  let posOne : KVEntry := { keyBits := 0x3F800000, origIdx := 3 }
  let sortOk := checkSort .f32Total true [posOne, posZ, negInf, negZ] [negInf, negZ, posZ, posOne] == SortVerdict.ok
  let sortBug := match checkSort .f32Total true [posOne, posZ, negInf, negZ] [negInf, posZ, negZ, posOne] with
    | .failed (.inversion 1 _ _) => true
    | _ => false
  let topKOk := checkTopK .u32 false 2
    [{ keyBits := 9, origIdx := 0 }, { keyBits := 1, origIdx := 1 }, { keyBits := 5, origIdx := 2 }, { keyBits := 2, origIdx := 3 }]
    [{ keyBits := 1, origIdx := 1 }, { keyBits := 2, origIdx := 3 }]
    [{ keyBits := 9, origIdx := 0 }, { keyBits := 5, origIdx := 2 }] == SortVerdict.ok

  -- 2. AlgoOracle: scan, histogram, compact
  let scanOk := checkScan .exclusive [3, 1, 4, 2] [0, 3, 4, 8] == none
  let scanBug := match checkScan .inclusive [3, 1, 4, 2] [3, 4, 9, 10] with
    | some (.valueMismatch 2 8 9) => true | _ => false
  let histOk := checkHistogram 4 [0, 2, 2, 3, 0] [2, 0, 2, 1] == none
  let histBug := match checkHistogram 4 [0, 2, 2, 3, 0] [2, 0, 1, 1] with
    | some (.conservationViolation 5 4) => true | _ => false
  let compOk := checkCompact [10, 20, 30, 40] [true, false, true, true] [10, 30, 40] == none

  -- 3. FrontierLint: unguarded atomicrmw add -> SUSPECT, guarded -> empty
  let irUnguarded :=
    "define void @push_frontier(i32 addrspace(1)* %cnt, i32 addrspace(1)* %q, i32 %val) {\\n" ++
    "entry:\\n" ++
    "  %slot = atomicrmw add i32 addrspace(1)* %cnt, i32 1 monotonic\\n" ++
    "  %idx = zext i32 %slot to i64\\n" ++
    "  %ptr = getelementptr inbounds i32, i32 addrspace(1)* %q, i64 %idx\\n" ++
    "  store i32 %val, i32 addrspace(1)* %ptr\\n" ++
    "  ret void\\n" ++
    "}\\n"
  let irGuarded :=
    "define void @push_frontier_safe(i32 addrspace(1)* %cnt, i32 addrspace(1)* %q, i32 %val, i32 %cap) {\\n" ++
    "entry:\\n" ++
    "  %slot = atomicrmw add i32 addrspace(1)* %cnt, i32 1 monotonic\\n" ++
    "  %ok = icmp ult i32 %slot, %cap\\n" ++
    "  br i1 %ok, label %do_store, label %done\\n" ++
    "do_store:\\n" ++
    "  %idx = zext i32 %slot to i64\\n" ++
    "  %ptr = getelementptr inbounds i32, i32 addrspace(1)* %q, i64 %idx\\n" ++
    "  store i32 %val, i32 addrspace(1)* %ptr\\n" ++
    "  br label %done\\n" ++
    "done:\\n" ++
    "  ret void\\n" ++
    "}\\n"
  let flBug := match lintText irUnguarded with
    | .ok [l] => l.tier == LintTier.suspect && l.kind == "frontier-queue-atomic-overflow"
    | _ => false
  let flFix := match lintText irGuarded with
    | .ok [] => true
    | _ => false

  -- 4. AllocRing: slab double-alloc & ring wraparound
  let slabBug := match checkSlabTrace [.alloc 1 7, .writeSlot 1 7, .alloc 2 7] with
    | some (.doubleAlloc 7 1 2 2) => true | _ => false
  let slabFix := checkSlabTrace [.alloc 1 7, .writeSlot 1 7, .free 1 7, .alloc 2 7, .writeSlot 2 7] == none
  let ringBug := match checkRingTrace 2 [.produce 0, .produce 1, .produce 2] with
    | some (.ringWrapOverwrite 2 0 2 0 2 2) => true | _ => false
  let ringFix := checkRingTrace 2 [.produce 0, .produce 1, .consume 9, .produce 2] == none

  -- 5. CpuRefGate: qNaN canonicalization pass vs 3/3 mismatch confirmed
  let qnan1 : List UInt8 := [0x01, 0x00, 0xC0, 0x7F] -- +qNaN payload 1
  let qnan2 : List UInt8 := [0x2A, 0x00, 0xC0, 0xFF] -- -qNaN payload 42
  let oneF32 : List UInt8 := [0x00, 0x00, 0x80, 0x3F]
  let gateQNaN := gateCpuRef {
    dtype := .f32, canonicalizeQNaN := true, cpuExitOk := true, sandboxClean := true,
    gpuRuns := [qnan1, qnan1, qnan1], cpuOut := qnan2
  } == CpuRefVerdict.pass
  let gateConf := match gateCpuRef {
    dtype := .f32, canonicalizeQNaN := true, cpuExitOk := true, sandboxClean := true,
    gpuRuns := [oneF32, oneF32, oneF32], cpuOut := [0x00, 0x00, 0x00, 0x40]
  } with | .confirmed (.byteMismatch 2 _ _) => true | _ => false
  let gateNonDet := match gateCpuRef {
    dtype := .f32, canonicalizeQNaN := true, cpuExitOk := true, sandboxClean := true,
    gpuRuns := [oneF32, [0x00, 0x00, 0x00, 0x40], oneF32], cpuOut := oneF32
  } with | .suspect _ => true | _ => false

  IO.println s!"BATCH2:{sortOk},{sortBug},{topKOk},{scanOk},{scanBug},{histOk},{histBug},{compOk},{flBug},{flFix},{slabBug},{slabFix},{ringBug},{ringFix},{gateQNaN},{gateConf},{gateNonDet}"
"""
    out = _run_lean_stdin(snippet)
    assert "BATCH2:" + ",".join(["true"] * 17) in out, out


# ---------------------------------------------------------------------------
# 3. Python Drivers & Oracles Tests
# ---------------------------------------------------------------------------


@pytest.mark.lean
def test_python_algo_oracle_abab_and_lean_verification():
    """`airlean.gpu.algo_oracle` verifies sort, scan, histogram, and compact with A/B/A/B + Lean."""
    # Sort: fixed vs buggy (swaps -0.0 and +0.0 under f32Total) vs nondeterministic
    inp_a = [
        algo_oracle.KVItem(algo_oracle.float32_to_u32(1.5), 0),
        algo_oracle.KVItem(algo_oracle.float32_to_u32(+0.0), 1),
        algo_oracle.KVItem(algo_oracle.float32_to_u32(-0.0), 2),
        algo_oracle.KVItem(algo_oracle.float32_to_u32(-2.0), 3),
    ]
    inp_b = [
        algo_oracle.KVItem(algo_oracle.float32_to_u32(3.0), 0),
        algo_oracle.KVItem(algo_oracle.float32_to_u32(-1.0), 1),
    ]

    def f32_total_key(bits: int) -> int:
        b = bits & 0xFFFFFFFF
        return ((~b) & 0xFFFFFFFF) if (b & 0x80000000) else (b ^ 0x80000000)

    good_sort = lambda xs: sorted(xs, key=lambda it: (f32_total_key(it.key_bits), it.orig_idx))  # noqa: E731
    bad_sort = lambda xs: sorted(xs, key=lambda it: struct.unpack("<f", struct.pack("<I", it.key_bits))[0])  # noqa: E731
    # Note: bad_sort leaves +0.0 before -0.0 because Python float(+0.0) == float(-0.0)!

    v_ok = algo_oracle.run_sort_oracle(good_sort, inp_a, inp_b, order="f32Total", require_stable=True)
    assert v_ok.status == "pass" and v_ok.deterministic and v_ok.lean_verified

    v_bug = algo_oracle.run_sort_oracle(bad_sort, inp_a, inp_b, order="f32Total", require_stable=True)
    assert v_bug.status == "confirmed" and v_bug.finding is not None
    assert v_bug.finding.tier == CONFIRMED
    assert "inversion" in (v_bug.witness or "")

    # Nondeterministic runner -> SUSPECT (never CONFIRMED)
    call_count = {"n": 0}

    def flaky_scan(xs: list[int]) -> list[int]:
        call_count["n"] += 1
        acc = 0
        out = []
        for x in xs:
            acc += x
            out.append(acc + (1 if call_count["n"] == 3 else 0))
        return out

    v_nondet = algo_oracle.run_scan_oracle(flaky_scan, [1, 2, 3], [4, 5], mode="inclusive")
    assert v_nondet.status == "suspect" and not v_nondet.deterministic
    assert v_nondet.finding is not None and v_nondet.finding.tier == SUSPECT

    # Histogram conservation violation -> CONFIRMED
    def buggy_hist(xs: list[int]) -> list[int]:
        bins = [0, 0, 0, 0]
        for x in xs[:-1]:  # drops last element!
            bins[x] += 1
        return bins

    v_hist = algo_oracle.run_histogram_oracle(buggy_hist, 4, [0, 1, 2, 3, 1], [3, 3, 0])
    assert v_hist.status == "confirmed"
    assert "conservationViolation" in (v_hist.witness or "")

    # Stream compaction pass
    def good_compact(pair: tuple[list[int], list[bool]]) -> list[int]:
        vals, mask = pair
        return [v for v, m in zip(vals, mask) if m]

    v_comp = algo_oracle.run_compact_oracle(
        good_compact,
        ([10, 20, 30], [True, False, True]),
        ([5, 6], [False, True]),
    )
    assert v_comp.status == "pass" and v_comp.lean_verified


@pytest.mark.lean
def test_python_cpu_ref_cli_dylib_and_lean_gate(tmp_path: Path):
    """`airlean.checks.cpu_ref` runs sandboxed CLI & dylib refs and gates via Lean `CpuRefGate`."""
    # 1. Sandboxed CLI executable (doubles each float32 element)
    cli_script = tmp_path / "double_f32.py"
    cli_script.write_text(
        f"#!{sys.executable}\n"
        "import struct, sys\n"
        "from pathlib import Path\n"
        "data = Path(sys.argv[1]).read_bytes()\n"
        "vals = struct.unpack(f'<{len(data)//4}f', data)\n"
        "out = struct.pack(f'<{len(vals)}f', *[v * 2.0 for v in vals])\n"
        "Path(sys.argv[2]).write_bytes(out)\n",
        encoding="utf-8",
    )
    cli_script.chmod(cli_script.stat().st_mode | stat.S_IXUSR)

    inp = struct.pack("<4f", 1.0, -2.5, 0.0, float("nan"))
    res = cpu_ref.run_cpu_ref_cli([sys.executable, str(cli_script)], inp, len(inp))
    assert res.exit_ok and res.sandbox_clean and len(res.output_bytes) == 16

    # GPU runs match (with a different quiet-NaN payload on lane 3!)
    gpu_qnan_alt = struct.pack("<3fI", 2.0, -5.0, 0.0, 0xFFC0007B)
    assert cpu_ref.canonicalize_qnan(gpu_qnan_alt, "f32") == cpu_ref.canonicalize_qnan(
        res.output_bytes, "f32"
    )
    v_pass = cpu_ref.decide_cpu_ref_with_lean([gpu_qnan_alt] * 3, res, dtype="f32")
    assert v_pass.status == "pass" and v_pass.lean_verified

    # Buggy GPU run (lane 1 wrong: -4.0 instead of -5.0) -> CONFIRMED
    gpu_bug = struct.pack("<3fI", 2.0, -4.0, 0.0, 0x7FC00000)
    v_conf = cpu_ref.decide_cpu_ref_with_lean([gpu_bug] * 3, res, dtype="f32")
    assert v_conf.status == "confirmed" and v_conf.finding is not None
    assert v_conf.finding.tier == CONFIRMED

    # 2. Sandboxed C dylib (if clang is available)
    clang = shutil.which("clang")
    if clang is not None:
        c_src = tmp_path / "ref_add1.c"
        c_src.write_text(
            "#include <stddef.h>\n"
            "#include <stdint.h>\n"
            "int airlean_ref(const uint8_t *in_b, size_t in_n, uint8_t *out_b, size_t out_n) {\n"
            "  if (in_n != out_n) return 1;\n"
            "  for (size_t i = 0; i < in_n; ++i) out_b[i] = (uint8_t)(in_b[i] + 1);\n"
            "  return 0;\n"
            "}\n",
            encoding="utf-8",
        )
        dylib = tmp_path / "libref_add1.dylib"
        comp = subprocess.run(
            [clang, "-shared", "-fPIC", "-O1", str(c_src), "-o", str(dylib)],
            capture_output=True,
            text=True,
            timeout=30,
        )
        assert comp.returncode == 0, comp.stderr
        dres = cpu_ref.run_cpu_ref_dylib(dylib, "airlean_ref", b"\x01\x02\x03\x04", 4)
        assert dres.exit_ok and dres.output_bytes == b"\x02\x03\x04\x05"


@pytest.mark.lean
def test_python_cpu_ir_normalizer_parses_in_lean():
    """`airlean.air.cpu_ir.normalize_cpu_ir` lowers opaque-pointer LLVM 18/19 IR so
    `AIRLean.IR.Parse.parseModule` parses it cleanly into a valid AIR module."""
    opaque_llvm_ir = """
source_filename = "saxpy.c"
target datalayout = "e-m:o-i64:64-i128:128-n32:64-S128"
target triple = "arm64-apple-macosx15.0.0"

define dso_local void @saxpy_cpu(ptr nocapture noundef readonly align 4 %x, ptr nocapture noundef align 4 %y, float noundef %a, i64 noundef %i) local_unnamed_addr #0 {
entry:
  %px = getelementptr inbounds nuw float, ptr %x, i64 %i
  %vx = load float, ptr %px, align 4, !tbaa !5
  %py = getelementptr inbounds float, ptr %y, i64 %i
  %vy = load float, ptr %py, align 4, !tbaa !5
  %mul = fmul float %a, %vx
  %add = fadd float %mul, %vy
  store float %add, ptr %py, align 4, !tbaa !5
  ret void
}

attributes #0 = { mustprogress nofree norecurse nosync nounwind willreturn memory(argmem: readwrite) uwtable }
!5 = !{!"float", !6, i64 0}
"""
    norm = cpu_ir.normalize_cpu_ir(opaque_llvm_ir)
    assert len(norm.functions) == 1
    assert "float addrspace(1)* %x" in norm.ir_text
    assert "float addrspace(1)* %y" in norm.ir_text
    assert "!air.kernel" in norm.ir_text
    assert "dso_local" not in norm.ir_text
    assert "!tbaa" not in norm.ir_text

    # Verify Lean's own `AIRLean.IR.Parse.parseModule` accepts the normalized IR!
    escaped = norm.ir_text.replace("\\", "\\\\").replace('"', '\\"').replace("\n", "\\n")
    snippet = (
        "import AIRLean.IR.Parse\n"
        f'def _ir : String := "{escaped}"\n'
        "#eval do\n"
        "  match AIRLean.IR.Parse.parseModule _ir.toUTF8 with\n"
        '  | .ok m => IO.println s!"PARSE_OK:{m.functions.length}:{m.kernels.length}"\n'
        '  | .error e => IO.println s!"PARSE_ERR:{reprStr e}"\n'
    )
    out = _run_lean_stdin(snippet)
    assert "PARSE_OK:1:1" in out, out


def test_python_lbvh_synth_catches_naive_karras_bug_and_fixed_passes():
    """`airlean.fuzz.lbvh_synth` synthesizes duplicate-key Morton cases that trigger
    Karras `clz(k_i ^ k_j)` direction-zero/cycle bugs on naive builders while tie-broken
    Karras builders produce valid acyclic trees on every case."""
    suite = lbvh_synth.synth_lbvh_suite(n=64)
    assert len(suite) >= 6

    # All-identical Morton case MUST fail naive Karras (`tie_break_index=False`)
    all_dup = lbvh_synth.synth_all_identical_morton(n=32)
    res_naive = lbvh_synth.simulate_karras_lbvh(all_dup.morton_codes, tie_break_index=False)
    assert not res_naive.ok
    assert res_naive.bug_kind == "karras-zero-direction-duplicate-key"

    # Boundary duplicate runs MUST also fail naive Karras
    bdup = lbvh_synth.synth_boundary_duplicate_runs(n=64)
    res_bdup_naive = lbvh_synth.simulate_karras_lbvh(bdup.morton_codes, tie_break_index=False)
    assert not res_bdup_naive.ok

    # Fixed Karras (`tie_break_index=True`) MUST pass every synthesized case with an acyclic tree!
    for tc in suite:
        res_fixed = lbvh_synth.simulate_karras_lbvh(tc.morton_codes, tie_break_index=True)
        assert res_fixed.ok, f"Fixed Karras failed on {tc.name}: {res_fixed.bug_kind}"
        if len(tc.morton_codes) > 1:
            n = len(tc.morton_codes)
            assert len(res_fixed.parents) == 2 * n - 1
            assert res_fixed.parents[0] == -1  # root has no parent
            assert all(p >= 0 for p in res_fixed.parents[1:])  # every non-root has a parent
            assert np.all(tc.morton_codes[:-1] <= tc.morton_codes[1:])
