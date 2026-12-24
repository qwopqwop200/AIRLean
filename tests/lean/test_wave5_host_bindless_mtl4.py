"""Wave 5 tests: Full Host-GPU Memory, Bindless Argument Buffers ([[id(N)]]),
Frame-Epoch Ring Buffers, MTL4 ML Stage Ordering, Placement-MTLHeap Remanence &
Lifecycle/Fence Deadlock Provers.

Covers:
1. Lean 4 compilation, `#print axioms` audit (standard 3 axioms only), and buggy vs fixed pairs
   for all 6 new Lean modules:
   - `AIRLean.Hazard.Remanence`
   - `AIRLean.Hazard.FrameRing`
   - `AIRLean.Hazard.Mtl4Order`
   - `AIRLean.Api.ArgBufCheck`
   - `AIRLean.Api.HostLifecycle`
   - `AIRLean.Api.FenceRules`
2. Python unit tests for `airlean.hazard.remanence`, `airlean.hazard.frame_ring`, and
   `airlean.gpu.init_disclosure` (including zero-FP / strictly-SUSPECT guarantees and
   shipped-vs-dev import hygiene).
"""
from __future__ import annotations

import ast
import re
import subprocess
from pathlib import Path

import pytest

from airlean.dispatch import SUSPECT
from airlean.gpu import init_disclosure
from airlean.hazard import frame_ring, remanence
from airlean.hazard.trace import Op, Trace

REPO_ROOT = Path(__file__).resolve().parents[2]
LEAN_DIR = REPO_ROOT / "lean"

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

WAVE5_LEAN_FILES = [
    "AIRLean/Hazard/Remanence.lean",
    "AIRLean/Hazard/FrameRing.lean",
    "AIRLean/Hazard/Mtl4Order.lean",
    "AIRLean/Api/ArgBufCheck.lean",
    "AIRLean/Api/HostLifecycle.lean",
    "AIRLean/Api/FenceRules.lean",
]

HEADLINE_THEOREMS = [
    "AIRLean.Hazard.Remanence.remanence_chain_sound",
    "AIRLean.Hazard.Remanence.full_overwrite_clears_remanence",
    "AIRLean.Hazard.Remanence.indirect_unwritten_sound",
    "AIRLean.Hazard.FrameRing.frameRing_reuse_sound",
    "AIRLean.Hazard.FrameRing.cpuWriteDiff_definite_sound",
    "AIRLean.Hazard.Mtl4Order.mtl4_stageBarrier_sound",
    "AIRLean.Hazard.Mtl4Order.mtl4_allocator_fsm_sound",
    "AIRLean.Api.ArgBufCheck.argBuf_residency_sound",
    "AIRLean.Api.ArgBufCheck.argBuf_uaf_requires_proven_access",
    "AIRLean.Api.ArgBufCheck.argBuf_slotType_sound",
    "AIRLean.Api.HostLifecycle.waitForCycle_deadlock_sound",
    "AIRLean.Api.HostLifecycle.uncommittedWait_definite_sound",
    "AIRLean.Api.HostLifecycle.purgeableEvicted_read_sound",
    "AIRLean.Api.FenceRules.selfWait_always_illegal",
    "AIRLean.Api.FenceRules.fenceCycle_witness_sound",
    "AIRLean.Api.FenceRules.acyclic_never_flagged",
]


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


def _parse_axioms(stdout: str) -> dict[str, set[str]]:
    parsed: dict[str, set[str]] = {}
    for line in stdout.splitlines():
        m_none = re.match(r"^'([^']+)' does not depend on any axioms$", line.strip())
        if m_none:
            parsed[m_none.group(1)] = set()
            continue
        m_dep = re.match(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$", line.strip())
        if m_dep:
            axs = {a.strip() for a in m_dep.group(2).split(",") if a.strip()}
            parsed[m_dep.group(1)] = axs
    return parsed


@pytest.mark.lean
@pytest.mark.parametrize("rel_path", WAVE5_LEAN_FILES)
def test_wave5_lean_files_compile_cleanly(rel_path: str) -> None:
    r = subprocess.run(
        ["lake", "env", "lean", rel_path],
        cwd=LEAN_DIR,
        capture_output=True,
        text=True,
        timeout=300,
    )
    assert r.returncode == 0, f"{rel_path} failed:\n{r.stdout}\n{r.stderr}"


@pytest.mark.lean
def test_wave5_headline_theorems_standard_axioms_only() -> None:
    imports = "\n".join(
        [
            "import AIRLean.Hazard.Remanence",
            "import AIRLean.Hazard.FrameRing",
            "import AIRLean.Hazard.Mtl4Order",
            "import AIRLean.Api.ArgBufCheck",
            "import AIRLean.Api.HostLifecycle",
            "import AIRLean.Api.FenceRules",
        ]
    )
    prints = "\n".join(f"#print axioms {thm}" for thm in HEADLINE_THEOREMS)
    out = _run_lean_stdin(f"{imports}\n{prints}\n")
    axioms_by_thm = _parse_axioms(out)
    for thm in HEADLINE_THEOREMS:
        assert thm in axioms_by_thm, f"missing axiom output for {thm}:\n{out}"
        bad = axioms_by_thm[thm] - ALLOWED_AXIOMS
        assert not bad, f"{thm} depends on forbidden axioms {bad}"


@pytest.mark.lean
def test_wave5_lean_buggy_vs_fixed_pairs() -> None:
    snippet = """
import AIRLean.Hazard.Remanence
import AIRLean.Hazard.FrameRing
import AIRLean.Hazard.Mtl4Order
import AIRLean.Api.ArgBufCheck
import AIRLean.Api.HostLifecycle
import AIRLean.Api.FenceRules

#eval do
  let hDef : AIRLean.HazardRules.Tier := .definite
  let hNone : AIRLean.HazardRules.Tier := .none
  let aDef : AIRLean.ApiRules.Tier := .definite
  let aNone : AIRLean.ApiRules.Tier := .none
  -- 1. Remanence: buggy multi-hop partial write + blit copy & indirect 12B unwritten vs fixed full overwrite
  let open1 := do
    let rPrior : AIRLean.HeapAlias.BufRange := ⟨1, 99, 1, 0, 0, 64, true, false⟩
    let rNew   : AIRLean.HeapAlias.BufRange := ⟨2, 99, 1, 0, 32, 64, true, false⟩
    let rDisj  : AIRLean.HeapAlias.BufRange := ⟨3, 99, 1, 0, 128, 64, true, false⟩
    let buggyChain : List AIRLean.Hazard.Remanence.HopStep := [
      .allocUninit 1 10 32,
      .dispatchWrite 2 10 [(0, 16)],
      .blitCopy 3 10 20 0 0 32
    ]
    let fixedChain : List AIRLean.Hazard.Remanence.HopStep :=
      buggyChain ++ [AIRLean.Hazard.Remanence.HopStep.dispatchWrite 4 20 [(0, 32)]]
    let tRemBuggy := AIRLean.Hazard.Remanence.remanenceTier [] buggyChain 20 [(0, 32)] true true
    let tRemFixed := AIRLean.Hazard.Remanence.remanenceTier [] fixedChain 20 [(0, 32)] true true
    let tHeapBuggy := AIRLean.Hazard.Remanence.remanenceTier [] [.heapAlias 1 rPrior rNew] 2 [(0, 32)] true true
    let tHeapFixed := AIRLean.Hazard.Remanence.remanenceTier [] [.heapAlias 1 rPrior rDisj] 3 [(0, 32)] true true
    let indBuggyChain : List AIRLean.Hazard.Remanence.HopStep := [
      .allocUninit 1 50 12,
      .dispatchWrite 2 50 [(0, 8)]
    ]
    let indFixedChain : List AIRLean.Hazard.Remanence.HopStep :=
      indBuggyChain ++ [AIRLean.Hazard.Remanence.HopStep.blitFill 3 50 0 12]
    let tIndBuggy := AIRLean.Hazard.Remanence.indirectUnwrittenTier [] indBuggyChain 50 0 12 true
    let tIndFixed := AIRLean.Hazard.Remanence.indirectUnwrittenTier [] indFixedChain 50 0 12 true
    pure (tRemBuggy == hDef && tRemFixed == hNone &&
          tHeapBuggy == hDef && tHeapFixed == hNone &&
          tIndBuggy == hDef && tIndFixed == hNone)

  -- 2. FrameRing: buggy unsynced triple-buffer reuse with differing byte vs synced / unchanged byte
  let open2 := do
    let uOld : AIRLean.Hazard.FrameRing.FrameSlotUse := ⟨0, 3, 100, 7, 0, [(0, 64)], [], false⟩
    let uNew : AIRLean.Hazard.FrameRing.FrameSlotUse := ⟨3, 3, 103, 7, 3, [], [(16, 48)], true⟩
    let diffChanged : AIRLean.Hazard.FrameRing.CpuByteDiff := ⟨20, 1, 2, true⟩
    let diffSame    : AIRLean.Hazard.FrameRing.CpuByteDiff := ⟨20, 7, 7, true⟩
    let syncEdge    : AIRLean.Hazard.FrameRing.SyncEdge := ⟨100, 103, .semaphoreSignalWait, true⟩
    let tRingBuggy := AIRLean.Hazard.FrameRing.frameRingTier [] uOld uNew [diffChanged]
    let tRingSynced := AIRLean.Hazard.FrameRing.frameRingTier [syncEdge] uOld uNew [diffChanged]
    let tRingUnchanged := AIRLean.Hazard.FrameRing.frameRingTier [] uOld uNew [diffSame]
    let tDiffSame := AIRLean.Hazard.FrameRing.cpuWriteDiffTier true diffSame
    pure (tRingBuggy == hDef && tRingSynced == hNone &&
          tRingUnchanged != hDef && tDiffSame != hDef)

  -- 3. Mtl4Order: ML->compute missing stageML barrier & allocator reset faults vs fixed
  let open3 := do
    let mlOp : AIRLean.Hazard.Mtl4Order.Mtl4Op := ⟨1, 10, 1, AIRLean.CmdOrder.stageML, 42, none⟩
    let cmpOp : AIRLean.Hazard.Mtl4Order.Mtl4Op := ⟨3, 10, 1, AIRLean.CmdOrder.stageDispatch, 42, none⟩
    let badBar : AIRLean.Hazard.Mtl4Order.Mtl4Barrier :=
      ⟨2, 10, 1, AIRLean.CmdOrder.stageCompute, AIRLean.CmdOrder.stageCompute, AIRLean.CmdOrder.visDevice, false, false⟩
    let goodBar : AIRLean.Hazard.Mtl4Order.Mtl4Barrier :=
      ⟨2, 10, 1, AIRLean.CmdOrder.stageML, AIRLean.CmdOrder.stageDispatch, AIRLean.CmdOrder.visDevice, false, false⟩
    let tBarBuggy := AIRLean.Hazard.Mtl4Order.mtl4OrderTier [badBar] mlOp cmpOp true
    let tBarFixed := AIRLean.Hazard.Mtl4Order.mtl4OrderTier [goodBar] mlOp cmpOp true
    let tAllocRec := AIRLean.Hazard.Mtl4Order.allocFaultTier
      (AIRLean.Hazard.Mtl4Order.allocRun .idle [.beginCB 1, .reset])
    let tAllocPre := AIRLean.Hazard.Mtl4Order.allocFaultTier
      (AIRLean.Hazard.Mtl4Order.allocRun .idle [.beginCB 1, .endCB 1, .reset])
    let tAllocOk := AIRLean.Hazard.Mtl4Order.allocFaultTier
      (AIRLean.Hazard.Mtl4Order.allocRun .idle [.beginCB 1, .endCB 1, .commitCB 1, .completeCB 1, .reset])
    pure (tBarBuggy == hDef && tBarFixed == hNone &&
          tAllocRec == hDef && tAllocPre == hDef && tAllocOk == hNone)

  -- 4. ArgBufCheck: slot type/align/residency/usage/UAF buggy vs fixed
  let open4 := do
    let refl : AIRLean.Api.ArgBufCheck.ReflectedSlot := ⟨0, .texture, 16, .tex2D, 1, true, true⟩
    let reflUnused : AIRLean.Api.ArgBufCheck.ReflectedSlot := ⟨0, .texture, 16, .tex2D, 1, false, true⟩
    let badType : AIRLean.Api.ArgBufCheck.ArgBufSlot := ⟨9, 0, 0, .buffer, 11, 16, .any, true, 1, false⟩
    let badRes  : AIRLean.Api.ArgBufCheck.ArgBufSlot := ⟨9, 0, 0, .texture, 11, 16, .tex2D, false, 1, false⟩
    let badUaf  : AIRLean.Api.ArgBufCheck.ArgBufSlot := ⟨9, 0, 0, .texture, 11, 16, .tex2D, true, 1, true⟩
    let goodSlot : AIRLean.Api.ArgBufCheck.ArgBufSlot := ⟨9, 0, 0, .texture, 11, 16, .tex2D, true, 1, false⟩
    pure (AIRLean.Api.ArgBufCheck.slotTypeMismatchTier badType refl == aDef &&
          AIRLean.Api.ArgBufCheck.slotTypeMismatchTier goodSlot refl == aNone &&
          AIRLean.Api.ArgBufCheck.residencyTier badRes refl == aDef &&
          AIRLean.Api.ArgBufCheck.residencyTier goodSlot refl == aNone &&
          AIRLean.Api.ArgBufCheck.bindlessUafTier badUaf refl == aDef &&
          AIRLean.Api.ArgBufCheck.bindlessUafTier badUaf reflUnused != aDef &&
          AIRLean.Api.ArgBufCheck.checkSlotTier goodSlot refl == aNone)

  -- 5. HostLifecycle: wait-for cycle, uncommitted wait, missing endEncoding, silent error, purgeable eviction
  let open5 := do
    let cycEdges : List AIRLean.Api.HostLifecycle.WaitEdge := [
      ⟨.thread 1, .cb 10, .waitUntilCompleted⟩,
      ⟨.cb 10, .event 5 1, .waitEvent⟩,
      ⟨.event 5 1, .thread 1, .signalsEvent⟩
    ]
    let cycW : List AIRLean.Api.HostLifecycle.WaitNode := [.thread 1, .cb 10, .event 5 1, .thread 1]
    let tCycBuggy := AIRLean.Api.HostLifecycle.waitForCycleTier cycEdges cycW
    let tCycFixed := AIRLean.Api.HostLifecycle.waitForCycleTier (cycEdges.take 2) cycW
    let tUncomBuggy := AIRLean.Api.HostLifecycle.uncommittedWaitTier ⟨10, 5, true, false, false, false⟩
    let tUncomFixed := AIRLean.Api.HostLifecycle.uncommittedWaitTier ⟨10, 5, true, true, false, false⟩
    let tEncBuggy := AIRLean.Api.HostLifecycle.missingEndEncodingTier
      (AIRLean.Api.HostLifecycle.encLifecycleStep (.openEnc 1 10) (.commitCB 10))
    let tEncFixed := AIRLean.Api.HostLifecycle.missingEndEncodingTier
      (AIRLean.Api.HostLifecycle.encLifecycleStep
        (AIRLean.Api.HostLifecycle.encLifecycleStep (.openEnc 1 10) (.endEncoding 1))
        (.commitCB 10))
    let tPurgeBuggy := AIRLean.Api.HostLifecycle.purgeReadTier
      (AIRLean.Api.HostLifecycle.purgeRun .nonVolatile [.setEmpty, .setNonVolatile]) true
    let tPurgeFixed := AIRLean.Api.HostLifecycle.purgeReadTier
      (AIRLean.Api.HostLifecycle.purgeRun .nonVolatile [.setEmpty, .setNonVolatile, .gpuWriteFull]) true
    pure (tCycBuggy == aDef && tCycFixed == aNone &&
          tUncomBuggy == aDef && tUncomFixed == aNone &&
          tEncBuggy == aDef && tEncFixed == aNone &&
          tPurgeBuggy == aDef && tPurgeFixed == aNone)

  -- 6. FenceRules: Metal 3 intra-encoder self-wait & cross-CB cyclic fence deadlock vs fixed
  let open6 := do
    let selfOps : List AIRLean.Api.FenceRules.FenceOp := [
      ⟨1, 10, 1, 1, 77, true, none⟩,
      ⟨2, 10, 1, 1, 77, false, none⟩
    ]
    let okOps : List AIRLean.Api.FenceRules.FenceOp := [
      ⟨1, 10, 1, 1, 77, true, none⟩,
      ⟨2, 11, 2, 1, 77, false, none⟩
    ]
    let cycDeps : List AIRLean.Api.FenceRules.FenceDep := [
      ⟨1, 2, .fenceWait 10⟩,
      ⟨2, 1, .fenceWait 20⟩
    ]
    let acycDeps : List AIRLean.Api.FenceRules.FenceDep := [
      ⟨2, 1, .fenceWait 10⟩
    ]
    pure (AIRLean.Api.FenceRules.selfWaitTier selfOps == aDef &&
          AIRLean.Api.FenceRules.selfWaitTier okOps == aNone &&
          AIRLean.Api.FenceRules.fenceCycleTier cycDeps [1, 2, 1] == aDef &&
          AIRLean.Api.FenceRules.fenceCycleTier acycDeps [1, 2, 1] == aNone)

  IO.println s!"WAVE5_PAIRS:{← open1},{← open2},{← open3},{← open4},{← open5},{← open6}"
"""
    out = _run_lean_stdin(snippet)
    assert "WAVE5_PAIRS:true,true,true,true,true,true" in out, out


# --- Python unit tests: remanence.py ---


def test_remanence_multihop_copy_and_full_overwrite_clears() -> None:
    t = Trace(pid=1)
    t.buffers[10] = {"uid": 10, "len": 64, "uninit": True, "n": 0}
    t.buffers[20] = {"uid": 20, "len": 64, "n": 0}
    t.ops = [
        Op(n=1, pid=1, enc=1, cb=1, kind="dispatch", bufs={10: "b10"}),
        Op(n=2, pid=1, enc=2, cb=1, kind="copy", bufs={10: "b10", 20: "b20"}, reads={10: [(0, 64)]}, writes={20: [(0, 64)]}),
        Op(n=3, pid=1, enc=3, cb=1, kind="dispatch", bufs={20: "b20"}),
    ]

    # Buggy: op 1 only writes [0, 32), leaving [32, 64) uninit across blit copy to uid 20
    obs_buggy = remanence.extract_remanence_obligations(
        t,
        written_by_op={1: {10: [(0, 32)]}},
        read_by_op={3: {20: [(0, 64)]}},
    )
    assert len(obs_buggy) == 1
    assert obs_buggy[0].kind == "remanence-chain"
    assert obs_buggy[0].remaining_dirty == [(32, 64)]
    assert obs_buggy[0].exact_chain is True
    assert obs_buggy[0].proven_origin is True
    findings = remanence.to_suspect_findings(obs_buggy, kernel_by_op={3: "consumer_k"})
    assert len(findings) == 1 and findings[0].tier == SUSPECT

    # Fixed: op 1 writes the full [0, 64) -> zero remanence obligations
    obs_fixed = remanence.extract_remanence_obligations(
        t,
        written_by_op={1: {10: [(0, 64)]}},
        read_by_op={3: {20: [(0, 64)]}},
    )
    assert obs_fixed == []


def test_remanence_placement_heap_alias_and_indirect_args() -> None:
    t = Trace(pid=1)
    t.buffers[1] = {"uid": 1, "heap_uid": 7, "heap_type": 1, "heap_offset": 0, "len": 32, "aliasable": True, "n": 0}
    t.buffers[2] = {"uid": 2, "heap_uid": 7, "heap_type": 1, "heap_offset": 16, "len": 32, "aliasable": True, "n": 1}
    t.buffers[3] = {"uid": 3, "len": 12, "uninit": True, "n": 2}
    t.ops = [
        Op(n=5, pid=1, enc=1, cb=1, kind="dispatch", bufs={2: "b2"}),
        Op(n=6, pid=1, enc=2, cb=1, kind="dispatch", bufs={3: "b3"}),
        Op(n=7, pid=1, enc=2, cb=1, kind="indirect_args", bufs={3: "b3"}, reads={3: [(0, 12)]}),
    ]
    obs = remanence.extract_remanence_obligations(
        t,
        read_by_op={5: {2: [(0, 16)]}},
        written_by_op={6: {3: [(0, 8)]}},
    )
    kinds = {o.kind: o for o in obs}
    assert "remanence-chain" in kinds
    assert kinds["remanence-chain"].remaining_dirty == [(0, 16)]
    assert "indirect-unwritten-read" in kinds
    assert kinds["indirect-unwritten-read"].remaining_dirty == [(8, 12)]
    assert kinds["indirect-unwritten-read"].indirect_size == 12
    # Fixed with blit fill before indirect read
    t.ops.insert(2, Op(n=6, pid=1, enc=2, cb=1, kind="fill", bufs={3: "b3"}, writes={3: [(0, 12)]}))
    t.ops[3] = Op(n=8, pid=1, enc=2, cb=1, kind="indirect_args", bufs={3: "b3"}, reads={3: [(0, 12)]})
    obs2 = remanence.extract_remanence_obligations(t, read_by_op={})
    assert not any(o.kind == "indirect-unwritten-read" for o in obs2)


# --- Python unit tests: frame_ring.py ---


def test_frame_ring_unsynced_vs_synced_and_unchanged_cpu_write() -> None:
    t = Trace(pid=1)
    t.cbs[100] = {"q": 1, "commit": 10, "host": None, "complete": None}
    t.cbs[103] = {"q": 1, "commit": 30, "host": None, "complete": None}

    slots = [
        frame_ring.FrameSlotRecord(
            frame_idx=0, ring_size=3, cb_id=100, buf_uid=55, present_epoch=0,
            gpu_read_ranges=[(0, 64)], cpu_write_ranges=[], is_cpu_write=False,
        ),
        frame_ring.FrameSlotRecord(
            frame_idx=3, ring_size=3, cb_id=103, buf_uid=55, present_epoch=3,
            gpu_read_ranges=[], cpu_write_ranges=[(16, 48)], is_cpu_write=True,
        ),
    ]

    pre = bytes([1] * 64)
    post_diff = bytes([1] * 20 + [9] + [1] * 43)
    obs = frame_ring.extract_frame_ring_obligations(
        t, slots, pre_post_bytes={(103, 55): (pre, post_diff)},
    )
    assert len(obs) == 1
    assert obs[0].overlap_ranges == [(16, 48)]
    assert obs[0].has_differing_exact_byte is True
    assert obs[0].byte_diffs[0].byte_off == 20
    findings = frame_ring.to_suspect_findings(obs)
    assert len(findings) == 1 and findings[0].tier == SUSPECT

    # Unchanged CPU write (`pre == post`): never claims a differing byte witness
    obs_same = frame_ring.extract_frame_ring_obligations(
        t, slots, pre_post_bytes={(103, 55): (pre, pre)},
    )
    assert len(obs_same) == 1
    assert obs_same[0].has_differing_exact_byte is False
    assert obs_same[0].byte_diffs == []

    # Synchronized via semaphore edge -> zero obligations (zero FP)
    sync = [frame_ring.SyncEdge(src_cb=100, dst_cb=103, kind="semaphoreSignalWait", verified=True)]
    obs_synced = frame_ring.extract_frame_ring_obligations(t, slots, extra_edges=sync)
    assert obs_synced == []


# --- Python unit tests: init_disclosure.py ---


def test_init_disclosure_complement_oracle_buffer_texture_and_nondet() -> None:
    p1 = init_disclosure.DEFAULT_P1_BYTES
    c1 = init_disclosure.complement_pattern(p1)
    assert all((a ^ b) == 0xFF for a, b in zip(p1, c1))

    # 1. Clean kernel: overwrites entire buffer with constant 0x2A
    rep_clean = init_disclosure.run_complement_disclosure_oracle(lambda buf: b"\x2a" * len(buf), 16)
    assert rep_clean.is_clean and not rep_clean.disclosed
    assert init_disclosure.to_suspect_findings("k_clean", 0, rep_clean) == []

    # 2. Verbatim leak: leaves bytes [8, 16) untouched
    rep_verbatim = init_disclosure.run_complement_disclosure_oracle(
        lambda buf: b"\x00" * 8 + buf[8:], 16,
    )
    assert rep_verbatim.deterministic and rep_verbatim.disclosed
    assert rep_verbatim.status == "verbatim_disclosure"
    assert rep_verbatim.verbatim_spans == [(8, 16)]
    assert rep_verbatim.bit_flip_fraction == pytest.approx(1.0)
    fs = init_disclosure.to_suspect_findings("k_leak", 0, rep_verbatim)
    assert len(fs) == 1 and fs[0].tier == SUSPECT and fs[0].kind == "init-disclosure"

    # 3. Transformed disclosure on 2D texture (adds 1 mod 256 to pixel 0)
    rep_tex = init_disclosure.run_texture_complement_oracle(
        lambda buf: bytes([(buf[0] + 1) & 0xFF]) + b"\x00" * (len(buf) - 1),
        width=2, height=2, bytes_per_pixel=4,
    )
    assert rep_tex.deterministic and rep_tex.disclosed
    assert rep_tex.resource_kind == "texture"
    assert rep_tex.status == "transformed_disclosure"
    assert rep_tex.transformed_spans == [(0, 4)]

    # 4. Nondeterministic kernel -> MUST emit zero findings (zero FP)
    counter = {"n": 0}

    def nondet_runner(buf: bytes) -> bytes:
        counter["n"] += 1
        return bytes([counter["n"] & 0xFF]) * len(buf)

    rep_nd = init_disclosure.run_complement_disclosure_oracle(nondet_runner, 8)
    assert rep_nd.nondeterministic and not rep_nd.disclosed
    assert rep_nd.status == "nondeterministic"
    assert init_disclosure.to_suspect_findings("k_nd", 0, rep_nd) == []


def test_wave5_python_modules_no_dev_imports() -> None:
    forbidden_prefixes = ("airlean.fuzz", "airlean.dev", "airlean.hunt", "airlean.targets")
    py_files = [
        REPO_ROOT / "airlean/hazard/remanence.py",
        REPO_ROOT / "airlean/hazard/frame_ring.py",
        REPO_ROOT / "airlean/gpu/init_disclosure.py",
    ]
    for path in py_files:
        tree = ast.parse(path.read_text(encoding="utf-8"), filename=str(path))
        for node in ast.walk(tree):
            if isinstance(node, ast.Import):
                for alias in node.names:
                    assert not alias.name.startswith(forbidden_prefixes), (path, alias.name)
            elif isinstance(node, ast.ImportFrom) and node.module:
                assert not node.module.startswith(forbidden_prefixes), (path, node.module)
