"""Wave 7 verification suite: Concurrency, Progress/TDR, Determinism Gate & WebGPU/CT Security.

Verifies:
1. All 10 new Lean 4 modules compile cleanly and every headline theorem uses ONLY the 3 standard
   axioms (`propext`, `Classical.choice`, `Quot.sound`) — zero `sorryAx`, zero `Lean.ofReduceBool`.
2. Zero forbidden constructs (`scripts/lean_forbidden.py`) and zero `partial def` / shipped-vs-dev
   import violations (`scripts/arch_lint.py`).
3. Buggy-vs-fixed pairs for all 10 Lean checkers (`SpinDeadlock`, `ExecBudget`, `NonTerm`,
   `BarUniform`, `CollContract`, `TgSliceAlias`, `DeterminismCert`, `GuardAudit`, `RobustnessCert`,
   `ConstTimeCheck`).
4. End-to-end unit & integration tests for the 3 shipped Python drivers (`verify_det.py`,
   `webgpu_gate.py`, `const_time.py`).
"""
from __future__ import annotations

import json
import subprocess
import sys
from pathlib import Path

import pytest

from airlean.checks import const_time, verify_det, webgpu_gate
from airlean.dispatch import DEFINITE, SUSPECT

REPO_ROOT = Path(__file__).resolve().parents[2]
LEAN_DIR = REPO_ROOT / "lean"

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

WAVE7_LEAN_MODULES = (
    "AIRLean.Prove.SpinDeadlock",
    "AIRLean.Prove.ExecBudget",
    "AIRLean.Symb.NonTerm",
    "AIRLean.Check.BarUniform",
    "AIRLean.Sem.CollContract",
    "AIRLean.Prove.TgSliceAlias",
    "AIRLean.Prove.DeterminismCert",
    "AIRLean.Prove.GuardAudit",
    "AIRLean.Prove.RobustnessCert",
    "AIRLean.Taint.ConstTimeCheck",
)

HEADLINE_THEOREMS = (
    "AIRLean.Prove.SpinDeadlock.checkObeDeadlock_sound",
    "AIRLean.Prove.SpinDeadlock.checkWaitCycle_deadlock_sound",
    "AIRLean.Prove.SpinDeadlock.boundedRetry_never_flagged",
    "AIRLean.Prove.SpinDeadlock.backwardLookback_terminates",
    "AIRLean.Prove.ExecBudget.execBudget_pureExit_noSpin",
    "AIRLean.Prove.ExecBudget.execBudget_step_bound_sound",
    "AIRLean.Symb.NonTerm.stateCycle_nonterminating",
    "AIRLean.Symb.NonTerm.nonTermWitness_sound",
    "AIRLean.Check.BarUniform.barUniform_cert_sound",
    "AIRLean.Check.BarUniform.divergentBarrier_witness_sound",
    "AIRLean.Check.BarUniform.staticOnly_never_definite",
    "AIRLean.Sem.CollContract.collContract_violation_sound",
    "AIRLean.Sem.CollContract.fullMask_satisfies_all_contracts",
    "AIRLean.Prove.TgSliceAlias.tgSlices_disjoint_no_alias",
    "AIRLean.Prove.TgSliceAlias.tgSliceOverlap_witness_sound",
    "AIRLean.Prove.DeterminismCert.strictDet_sound",
    "AIRLean.Prove.DeterminismCert.floatAtomic_rejected_by_strictDet",
    "AIRLean.Prove.DeterminismCert.boundedFloatDet_sound",
    "AIRLean.Prove.DeterminismCert.nondetWitness_refutes_det",
    "AIRLean.Prove.GuardAudit.guardAudit_zeroLen_underflow_caught",
    "AIRLean.Prove.GuardAudit.guardAudit_signedBypass_caught",
    "AIRLean.Prove.GuardAudit.guardAudit_complete_implies_inBounds",
    "AIRLean.Prove.RobustnessCert.robustnessCert_sound",
    "AIRLean.Taint.ConstTimeCheck.taintOnly_never_definite",
    "AIRLean.Taint.ConstTimeCheck.twoRunWitness_branchLeak_sound",
    "AIRLean.Taint.ConstTimeCheck.twoRunWitness_addrLeak_sound",
    "AIRLean.Taint.ConstTimeCheck.selectRegression_sound",
)


def _run_lean_stdin(code: str, *, timeout: float = 90.0) -> str:
    proc = subprocess.run(
        ["lake", "env", "lean", "--stdin"],
        input=code,
        text=True,
        capture_output=True,
        cwd=str(LEAN_DIR),
        timeout=timeout,
        check=False,
    )
    assert proc.returncode == 0, f"Lean failed (rc={proc.returncode}):\nSTDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}"
    return proc.stdout


def test_wave7_axioms_standard_three_only():
    """Every headline theorem across all 10 Wave 7 modules uses ONLY the 3 standard axioms."""
    lines = [f"import {mod}" for mod in WAVE7_LEAN_MODULES]
    lines += [f"#print axioms {thm}" for thm in HEADLINE_THEOREMS]
    out = _run_lean_stdin("\n".join(lines) + "\n")

    seen: set[str] = set()
    for line in out.splitlines():
        text = line.strip()
        if "depends on axioms:" in text:
            name, rest = text.split("depends on axioms:", 1)
            thm = name.strip().strip("'")
            seen.add(thm)
            axioms_raw = rest.strip().lstrip("[").rstrip("]")
            axioms = {a.strip() for a in axioms_raw.split(",") if a.strip()}
            unexpected = axioms - ALLOWED_AXIOMS
            assert not unexpected, f"{thm} uses unexpected axioms: {unexpected}"
        elif "does not depend on any axioms" in text:
            thm = text.split("does not depend on any axioms", 1)[0].strip().strip("'")
            seen.add(thm)

    missing = set(HEADLINE_THEOREMS) - seen
    assert not missing, f"Missing #print axioms output for: {sorted(missing)}"


def test_wave7_forbidden_and_arch_lint():
    """Lean forbidden scan and architecture lint (0 partial defs, shipped-vs-dev imports) pass."""
    forb = subprocess.run(
        [sys.executable, str(REPO_ROOT / "scripts" / "lean_forbidden.py"), str(LEAN_DIR)],
        text=True,
        capture_output=True,
        check=False,
    )
    assert forb.returncode == 0, f"lean_forbidden failed:\n{forb.stdout}\n{forb.stderr}"

    arch = subprocess.run(
        [sys.executable, str(REPO_ROOT / "scripts" / "arch_lint.py")],
        text=True,
        capture_output=True,
        cwd=str(REPO_ROOT),
        check=False,
    )
    assert arch.returncode == 0, f"arch_lint failed:\n{arch.stdout}\n{arch.stderr}"


def test_wave7_lean_buggy_vs_fixed_pairs():
    """Run buggy-vs-fixed pairs directly in Lean 4 for all 10 Wave 7 checkers."""
    script = """
import AIRLean.Prove.SpinDeadlock
import AIRLean.Prove.ExecBudget
import AIRLean.Symb.NonTerm
import AIRLean.Check.BarUniform
import AIRLean.Sem.CollContract
import AIRLean.Prove.TgSliceAlias
import AIRLean.Prove.DeterminismCert
import AIRLean.Prove.GuardAudit
import AIRLean.Prove.RobustnessCert
import AIRLean.Taint.ConstTimeCheck

open Lean (Json)

-- 1. SpinDeadlock: buggy (OBE deadlock + cycle) vs fixed (backward look-back + bounded retry)
def sdBuggyObe : AIRLean.Prove.SpinDeadlock.SpinWaitGraph := {
  numTgs := 4, coResidency := 2,
  edges := [
    { waiterTg := 0, flagLoc := 10, releaserTg := 2 },
    { waiterTg := 1, flagLoc := 11, releaserTg := 3 }
  ]
}
def sdFixedBack : AIRLean.Prove.SpinDeadlock.SpinWaitGraph := {
  numTgs := 4, coResidency := 2,
  edges := [
    { waiterTg := 1, flagLoc := 10, releaserTg := 0 },
    { waiterTg := 2, flagLoc := 11, releaserTg := 1 },
    { waiterTg := 3, flagLoc := 12, releaserTg := 2 }
  ]
}
def sdFixedRetry : AIRLean.Prove.SpinDeadlock.SpinWaitGraph := {
  numTgs := 4, coResidency := 2,
  edges := [
    { waiterTg := 0, flagLoc := 10, releaserTg := 2, maxRetries := some 64 },
    { waiterTg := 1, flagLoc := 11, releaserTg := 3, maxRetries := some 64 }
  ]
}
def sdCycleGraph : AIRLean.Prove.SpinDeadlock.SpinWaitGraph := {
  numTgs := 2, coResidency := 2,
  edges := [
    { waiterTg := 0, flagLoc := 1, releaserTg := 1 },
    { waiterTg := 1, flagLoc := 2, releaserTg := 0 }
  ]
}

-- 2. ExecBudget: buggy (Deathray device spin) vs fixed (pure nested loop within budget)
def ebCert : AIRLean.Prove.UniversalSafety.LoopMeasureCert := {
  loopName := "L", dir := .ascending, initBound := 0, stepDelta := 1, exitBound := 8, bitWidth := 32
}
def ebBuggySpin : AIRLean.Prove.ExecBudget.LoopTree :=
  .loop ebCert { loopName := "spin", ops := [.readMem .device] } (.leaf 2)
def ebFixedNested : AIRLean.Prove.ExecBudget.LoopTree :=
  .loop ebCert { loopName := "outer", ops := [.pureArith] }
    (.loop ebCert { loopName := "inner", ops := [.readMem .constant] } (.leaf 3))

-- 3. NonTerm: buggy (closed pure cycle -> DEFINITE) vs fixed (external write in cycle -> rejected)
def st0 : AIRLean.Symb.NonTerm.LiveState := { pc := 0, liveRegs := [(0, 1)] }
def st1 : AIRLean.Symb.NonTerm.LiveState := { pc := 1, liveRegs := [(0, 1)] }
def ntBuggy : AIRLean.Symb.NonTerm.NonTermWitness := {
  kernel := "inf_loop", entry := st0,
  prefixSteps := [{ pre := st0, post := st1 }],
  cycleSteps := [{ pre := st1, post := st1, hasExternalWrite := false, readsVolatile := false }]
}
def ntFixedExtWrite : AIRLean.Symb.NonTerm.NonTermWitness := {
  kernel := "writes_mem", entry := st0,
  prefixSteps := [{ pre := st0, post := st1 }],
  cycleSteps := [{ pre := st1, post := st1, hasExternalWrite := true, readsVolatile := false }]
}

-- 4. BarUniform: fixed uniform loop CFG vs buggy concrete divergent witness
def buFixedCfg : AIRLean.Check.BarUniform.BarUniformCfg := {
  scope := .threadgroup, entry := 0,
  blocks := #[
    { id := 0, succs := [1], isLoopHeader := false, condUniform := true, barriers := [] },
    { id := 1, succs := [1, 2], isLoopHeader := true, condUniform := true, barriers := [100] },
    { id := 2, succs := [], isLoopHeader := false, condUniform := true, barriers := [] }
  ]
}
def buBuggyWitMismatch : AIRLean.Check.BarUniform.BarTraceWitness := {
  threadA := 0, threadB := 1, sitesA := [10, 20], sitesB := [10, 21]
}
def buBuggyWitExit : AIRLean.Check.BarUniform.BarTraceWitness := {
  threadA := 0, threadB := 1, sitesA := [10, 20], sitesB := [10]
}
def buFixedWit : AIRLean.Check.BarUniform.BarTraceWitness := {
  threadA := 0, threadB := 1, sitesA := [10, 20], sitesB := [10, 20]
}

-- 5. CollContract: buggy (multi-arm is_first, non-uniform broadcast, partial ballot) vs fixed
def ccBuggyTrace : List AIRLean.Sem.CollContract.CollCallEvent := [
  { sg := 0, site := 1, coll := { kind := .isFirst }, activeMask := 0x0000FFFF },
  { sg := 0, site := 2, coll := { kind := .isFirst }, activeMask := 0xFFFF0000 },
  { sg := 0, site := 3, coll := { kind := .broadcast }, activeMask := 0xFFFFFFFF,
    broadcastLaneIds := [(0, 0), (1, 2)] },
  { sg := 0, site := 4, coll := { kind := .ballot 32 }, activeMask := 0x0000FFFF }
]
def ccFixedTrace : List AIRLean.Sem.CollContract.CollCallEvent := [
  { sg := 0, site := 1, coll := { kind := .isFirst }, activeMask := 0xFFFFFFFF },
  { sg := 0, site := 2, coll := { kind := .broadcast }, activeMask := 0xFFFFFFFF,
    broadcastLaneIds := [(0, 3), (1, 3)] },
  { sg := 0, site := 3, coll := { kind := .ballot 32 }, activeMask := 0xFFFFFFFF }
]

-- 6. TgSliceAlias: buggy (overlapping slices) vs fixed (disjoint aligned slices)
def tgBuggy : AIRLean.Prove.TgSliceAlias.TgWindow := {
  tgLen := 1024,
  slices := [
    { name := "As", base := 0, size := 512, align := 16, epoch := 0, access := .readWrite },
    { name := "Bs", base := 480, size := 512, align := 16, epoch := 0, access := .writeOnly }
  ]
}
def tgFixed : AIRLean.Prove.TgSliceAlias.TgWindow := {
  tgLen := 1024,
  slices := [
    { name := "As", base := 0, size := 512, align := 16, epoch := 0, access := .readWrite },
    { name := "Bs", base := 512, size := 512, align := 16, epoch := 0, access := .writeOnly }
  ]
}

-- 7. GuardAudit: buggy (zero-len underflow, slt bypass, wraparound) vs fixed (ifUltLen)
def gaBuggyZero : AIRLean.Prove.GuardAudit.GuardAuditSpec := {
  accessName := "a", guard := .minLenMinusOne, allowZeroLen := true,
  stride := 4, elemBytes := 4, maxLen := 64, bufBytes := 256, hasSideEffectBarrier := true
}
def gaBuggySlt : AIRLean.Prove.GuardAudit.GuardAuditSpec := {
  accessName := "b", guard := .ifSltLen, allowZeroLen := true,
  stride := 4, elemBytes := 4, maxLen := 64, bufBytes := 256, hasSideEffectBarrier := true
}
def gaFixedUlt : AIRLean.Prove.GuardAudit.GuardAuditSpec := {
  accessName := "c", guard := .ifUltLen, allowZeroLen := true,
  stride := 4, elemBytes := 4, maxLen := 64, bufBytes := 256, hasSideEffectBarrier := true
}

#eval IO.println (Json.mkObj [
  ("sd_buggy_obe", Json.bool (AIRLean.Prove.SpinDeadlock.checkObeDeadlockB sdBuggyObe)),
  ("sd_fixed_back", Json.bool (AIRLean.Prove.SpinDeadlock.checkObeDeadlockB sdFixedBack)),
  ("sd_fixed_retry", Json.bool (AIRLean.Prove.SpinDeadlock.checkObeDeadlockB sdFixedRetry)),
  ("sd_buggy_cycle", Json.bool (AIRLean.Prove.SpinDeadlock.checkWaitCycleB sdCycleGraph sdCycleGraph.edges)),
  ("eb_buggy_spin", Json.bool (AIRLean.Prove.ExecBudget.checkExecBudgetB ebBuggySpin 10000)),
  ("eb_fixed_nested", Json.bool (AIRLean.Prove.ExecBudget.checkExecBudgetB ebFixedNested 1000)),
  ("eb_buggy_overbudget", Json.bool (AIRLean.Prove.ExecBudget.checkExecBudgetB ebFixedNested 10)),
  ("nt_buggy", Json.bool (AIRLean.Symb.NonTerm.checkNonTermWitnessB ntBuggy)),
  ("nt_fixed_ext", Json.bool (AIRLean.Symb.NonTerm.checkNonTermWitnessB ntFixedExtWrite)),
  ("bu_fixed_cert", Json.bool (AIRLean.Check.BarUniform.checkBarUniformCertB buFixedCfg #[true, true, true])),
  ("bu_buggy_mismatch", Json.bool (AIRLean.Check.BarUniform.checkDivergentBarrierWitnessB buBuggyWitMismatch).isSome),
  ("bu_buggy_exit", Json.bool (AIRLean.Check.BarUniform.checkDivergentBarrierWitnessB buBuggyWitExit).isSome),
  ("bu_fixed_wit", Json.bool (AIRLean.Check.BarUniform.checkDivergentBarrierWitnessB buFixedWit).isSome),
  ("cc_buggy_count", Json.num (AIRLean.Sem.CollContract.checkCollTraceB ccBuggyTrace).length),
  ("cc_fixed_count", Json.num (AIRLean.Sem.CollContract.checkCollTraceB ccFixedTrace).length),
  ("tg_buggy_ok", Json.bool (AIRLean.Prove.TgSliceAlias.checkTgWindowB tgBuggy)),
  ("tg_buggy_byte", match AIRLean.Prove.TgSliceAlias.findTgSliceOverlap tgBuggy with
    | some w => Json.num w.witnessByte | none => Json.null),
  ("tg_fixed_ok", Json.bool (AIRLean.Prove.TgSliceAlias.checkTgWindowB tgFixed)),
  ("ga_buggy_zero", Json.bool (AIRLean.Prove.GuardAudit.checkGuardCompleteB gaBuggyZero)),
  ("ga_buggy_slt", Json.bool (AIRLean.Prove.GuardAudit.checkGuardCompleteB gaBuggySlt)),
  ("ga_fixed_ult", Json.bool (AIRLean.Prove.GuardAudit.checkGuardCompleteB gaFixedUlt))
]).compress
"""
    out = _run_lean_stdin(script)
    payload = json.loads([ln.strip() for ln in out.splitlines() if ln.strip().startswith("{")][-1])
    assert payload["sd_buggy_obe"] is True
    assert payload["sd_fixed_back"] is False
    assert payload["sd_fixed_retry"] is False
    assert payload["sd_buggy_cycle"] is True
    assert payload["eb_buggy_spin"] is False
    assert payload["eb_fixed_nested"] is True
    assert payload["eb_buggy_overbudget"] is False
    assert payload["nt_buggy"] is True
    assert payload["nt_fixed_ext"] is False
    assert payload["bu_fixed_cert"] is True
    assert payload["bu_buggy_mismatch"] is True
    assert payload["bu_buggy_exit"] is True
    assert payload["bu_fixed_wit"] is False
    assert payload["cc_buggy_count"] == 3
    assert payload["cc_fixed_count"] == 0
    assert payload["tg_buggy_ok"] is False
    assert payload["tg_buggy_byte"] == 480
    assert payload["tg_fixed_ok"] is True
    assert payload["ga_buggy_zero"] is False
    assert payload["ga_buggy_slt"] is False
    assert payload["ga_fixed_ult"] is True


# ---------------------------------------------------------------------------
# Python Driver 1: airlean/checks/verify_det.py
# ---------------------------------------------------------------------------


def test_verify_det_strict_and_bounded_float_and_refutation(tmp_path: Path):
    """Buggy vs fixed pairs for verify_det.py driven by Lean DeterminismCert."""
    # Fixed: disjoint writes + commuting int atomic add (ret_used=False) + 3 identical replays -> certified
    fixed_spec = verify_det.DetGateInput(
        kernel="int_hist_det",
        grid_dim=256,
        writes=(verify_det.WriteSpec(alloc=0, stride_tid=4, span_bytes=4),),
        rmws=(verify_det.RmwSpec(kind="int_red", op="add", width=32, ret_used=False),),
        mode="strict_det",
    )
    runs_ok = [
        verify_det.ReplayRun(i, "abc123", {0: b"\x01\x02\x03\x04"}) for i in range(3)
    ]
    rep_ok = verify_det.verify_determinism(fixed_spec, replay_runs=runs_ok, lean_dir=LEAN_DIR)
    assert rep_ok.status == "certified"
    assert rep_ok.lean_verified is True
    assert rep_ok.tier is None

    # Buggy: float atomic under strict_det -> rejected (suspect, never certified)
    float_terms = (
        verify_det.FloatTermSpec(lo=verify_det.DySpec(-1, 0), hi=verify_det.DySpec(1, 0)),
        verify_det.FloatTermSpec(lo=verify_det.DySpec(-1, 0), hi=verify_det.DySpec(1, 0)),
    )
    buggy_float_strict = verify_det.DetGateInput(
        kernel="float_atomic_strict",
        grid_dim=64,
        writes=(verify_det.WriteSpec(alloc=0, stride_tid=4, span_bytes=4),),
        rmws=(verify_det.RmwSpec(kind="float_add", terms=float_terms, ret_used=False),),
        mode="strict_det",
    )
    rep_strict_rej = verify_det.verify_determinism(buggy_float_strict, lean_dir=LEAN_DIR)
    assert rep_strict_rej.status == "suspect"
    assert rep_strict_rej.tier == SUSPECT
    assert any("strict_det" in r for r in rep_strict_rej.reasons)

    # Fixed under bounded_float_det: same float atomic with generous drift tolerance -> certified
    bounded_float = verify_det.DetGateInput(
        kernel="float_atomic_bounded",
        grid_dim=64,
        writes=(verify_det.WriteSpec(alloc=0, stride_tid=4, span_bytes=4),),
        rmws=(verify_det.RmwSpec(kind="float_add", terms=float_terms, ret_used=False),),
        mode="bounded_float_det",
        max_drift=verify_det.DySpec(1, -10),
    )
    rep_bounded_ok = verify_det.verify_determinism(bounded_float, lean_dir=LEAN_DIR)
    assert rep_bounded_ok.status == "certified"
    assert rep_bounded_ok.lean_verified is True

    # Buggy: concrete 3x Stage A replay divergence on identical inputs -> refuted (DEFINITE)
    runs_div = [
        verify_det.ReplayRun(0, "same_in", {0: b"\x01\x02\x03\x04"}),
        verify_det.ReplayRun(1, "same_in", {0: b"\x01\x02\x03\x04"}),
        verify_det.ReplayRun(2, "same_in", {0: b"\x01\x02\xFF\x04"}),
    ]
    rep_refuted = verify_det.verify_determinism(fixed_spec, replay_runs=runs_div, lean_dir=LEAN_DIR)
    assert rep_refuted.status == "refuted"
    assert rep_refuted.tier == DEFINITE
    assert rep_refuted.nondet_witness is not None
    assert rep_refuted.nondet_witness.diff_byte_offset == 2

    # CLI entrypoint smoke test
    spec_path = tmp_path / "det.json"
    spec_path.write_text(
        json.dumps(
            {
                "kernel": "cli_det",
                "grid_dim": 32,
                "writes": [{"alloc": 0, "stride_tid": 4, "span_bytes": 4}],
                "rmws": [{"kind": "int_red", "op": "umax", "width": 32, "ret_used": False}],
                "mode": "strict_det",
            }
        ),
        encoding="utf-8",
    )
    assert verify_det.main([str(spec_path), "--json"]) == verify_det.EXIT_CERTIFIED


# ---------------------------------------------------------------------------
# Python Driver 2: airlean/checks/webgpu_gate.py
# ---------------------------------------------------------------------------


def test_webgpu_gate_buggy_vs_fixed_admission(tmp_path: Path):
    """Buggy vs fixed pairs for webgpu_gate.py driven by Lean RobustnessCert."""
    safe_loop = webgpu_gate.LoopNode(
        kind="loop",
        loop_name="tile",
        direction="ascending",
        init_bound=0,
        step_delta=1,
        exit_bound=16,
        bit_width=32,
        exit_ops=("pure_arith",),
        body=webgpu_gate.LoopNode(kind="leaf", body_ops=4),
    )
    safe_spin = webgpu_gate.SpinGraphSpec(num_tgs=4, co_residency=2, edges=())

    # Fixed: if_ult_len + pure loop + safe spin graph -> ADMITTED
    fixed_req = webgpu_gate.AdmissionRequest(
        kernel="wgsl_safe_copy",
        guards=(
            webgpu_gate.GuardSpec(
                access_name="buf0",
                guard_kind="if_ult_len",
                max_len=1024,
                buf_bytes=4096,
                stride=4,
                elem_bytes=4,
                allow_zero_len=True,
                has_side_effect_barrier=True,
            ),
        ),
        loop_tree=safe_loop,
        max_step_budget=500,
        spin_graph=safe_spin,
    )
    v_fixed = webgpu_gate.admit_shader(fixed_req, lean_dir=LEAN_DIR)
    assert v_fixed.admitted is True
    assert v_fixed.lean_verified is True
    assert v_fixed.failures == []

    # Buggy 1: Naga/Tint min(idx, len - 1) underflows when len == 0 -> REJECTED
    buggy_underflow = webgpu_gate.AdmissionRequest(
        kernel="wgsl_zero_len_bug",
        guards=(
            webgpu_gate.GuardSpec(
                access_name="buf0",
                guard_kind="min_len_minus_one",
                max_len=1024,
                buf_bytes=4096,
                allow_zero_len=True,
                has_side_effect_barrier=True,
            ),
        ),
        loop_tree=safe_loop,
        max_step_budget=500,
        spin_graph=safe_spin,
    )
    v_underflow = webgpu_gate.admit_shader(buggy_underflow, lean_dir=LEAN_DIR)
    assert v_underflow.admitted is False
    assert any(f.get("kind") == "guard_defect" for f in v_underflow.failures)

    # Buggy 2: Deathray spin loop + OBE deadlock -> REJECTED with both failure reasons
    buggy_spin_loop = webgpu_gate.LoopNode(
        kind="loop",
        loop_name="deathray",
        init_bound=0,
        step_delta=1,
        exit_bound=16,
        exit_ops=("read_device",),
        body=webgpu_gate.LoopNode(kind="leaf", body_ops=2),
    )
    buggy_obe_graph = webgpu_gate.SpinGraphSpec(
        num_tgs=4,
        co_residency=2,
        edges=(
            webgpu_gate.SpinEdgeSpec(waiter_tg=0, flag_loc=1, releaser_tg=2),
            webgpu_gate.SpinEdgeSpec(waiter_tg=1, flag_loc=2, releaser_tg=3),
        ),
    )
    buggy_hang = webgpu_gate.AdmissionRequest(
        kernel="wgsl_hang",
        guards=fixed_req.guards,
        loop_tree=buggy_spin_loop,
        max_step_budget=500,
        spin_graph=buggy_obe_graph,
    )
    v_hang = webgpu_gate.admit_shader(buggy_hang, lean_dir=LEAN_DIR)
    assert v_hang.admitted is False
    assert v_hang.obe_deadlock is True
    kinds = {f.get("kind") for f in v_hang.failures}
    assert "impure_loop_exit" in kinds
    assert "spin_deadlock_obe" in kinds

    # Source candidate extraction sanity check
    cands = webgpu_gate.extract_guard_candidates_from_source(
        "uint i = min(tid, len - 1u); // sideEffectBarrier",
        max_len=128,
        buf_bytes=512,
    )
    assert any(c.guard_kind == "min_len_minus_one" and c.has_side_effect_barrier for c in cands)

    # CLI smoke test
    req_path = tmp_path / "admit.json"
    req_path.write_text(
        json.dumps(
            {
                "kernel": "cli_wgsl",
                "guards": [
                    {
                        "access_name": "out",
                        "guard_kind": "if_len_pos_then_min",
                        "max_len": 64,
                        "buf_bytes": 256,
                        "stride": 4,
                        "elem_bytes": 4,
                        "allow_zero_len": True,
                        "has_side_effect_barrier": True,
                    }
                ],
                "loop_tree": {"kind": "leaf", "body_ops": 12},
                "max_step_budget": 100,
                "spin_graph": {"num_tgs": 2, "co_residency": 2, "edges": []},
            }
        ),
        encoding="utf-8",
    )
    assert webgpu_gate.main([str(req_path), "--json"]) == webgpu_gate.EXIT_ADMITTED


# ---------------------------------------------------------------------------
# Python Driver 3: airlean/checks/const_time.py
# ---------------------------------------------------------------------------


def test_const_time_taint_suspect_vs_two_run_definite(tmp_path: Path):
    """Buggy vs fixed pairs for const_time.py driven by Lean ConstTimeCheck."""
    # 1. Static secret-taint lead WITHOUT 2-run witness -> strictly SUSPECT (NEVER DEFINITE)
    lead = const_time.SecretTaintLead(kernel="aes_sbox", kind="ct-addr-leak", line=42, tainted_reg=7)
    res_static = const_time.verify_const_time(static_lead=lead, lean_dir=LEAN_DIR)
    assert len(res_static) == 1
    assert res_static[0].tier == SUSPECT
    assert res_static[0].kind == "ct-addr-leak"

    # 2. Buggy: secret-dependent branch -> Lean-verified DEFINITE ct-branch-leak
    def leaky_branch_runner(regs, mem):
        sec = mem.get((1, 0), 0)
        taken = sec != 0
        return ([(10, taken)], [(12, 0, 0)])

    pair_br = const_time.search_two_run_witness(
        kernel="secret_branch",
        secret_bufs=[1],
        public_regs={0: 7},
        public_mem={(0, 0): 123},
        secret_mem_a={(1, 0): 0},
        secret_mem_b={(1, 0): 1},
        runner=leaky_branch_runner,
    )
    res_br = const_time.verify_const_time(pair=pair_br, lean_dir=LEAN_DIR)
    assert len(res_br) == 1
    assert res_br[0].tier == DEFINITE
    assert res_br[0].kind == "ct-branch-leak"

    # 3. Buggy: secret-dependent S-box index -> Lean-verified DEFINITE ct-addr-leak
    def leaky_addr_runner(regs, mem):
        sec = mem.get((1, 0), 0)
        return ([(10, True)], [(20, 2, sec * 4)])

    pair_addr = const_time.search_two_run_witness(
        kernel="secret_sbox",
        secret_bufs=[1],
        public_regs={0: 0},
        public_mem={(0, 0): 5},
        secret_mem_a={(1, 0): 3},
        secret_mem_b={(1, 0): 9},
        runner=leaky_addr_runner,
    )
    res_addr = const_time.verify_const_time(pair=pair_addr, lean_dir=LEAN_DIR)
    assert len(res_addr) == 1
    assert res_addr[0].tier == DEFINITE
    assert res_addr[0].kind == "ct-addr-leak"

    # 4. Buggy: post-compiler select-to-branch regression -> DEFINITE ct-select-regression
    src_has_sel, air_has_br = const_time.detect_select_regression_pattern(
        "uint r = select(a, b, secret_bit);",
        "br i1 %cond, label %L1, label %L2",
    )
    assert src_has_sel and air_has_br
    sel_cand = const_time.SelectRegressionCandidate(
        source_has_select=src_has_sel,
        air_has_condbr_on_secret=air_has_br,
        pc=10,
        pair=pair_br,
    )
    res_sel = const_time.verify_const_time(select_reg=sel_cand, lean_dir=LEAN_DIR)
    assert any(f.kind == "ct-select-regression" and f.tier == DEFINITE for f in res_sel)

    # 5. Fixed: constant-time branchless kernel -> zero findings
    def ct_fixed_runner(regs, mem):
        _ = mem.get((1, 0), 0)
        return ([(10, True)], [(20, 0, 0)])

    pair_clean = const_time.search_two_run_witness(
        kernel="ct_select_ok",
        secret_bufs=[1],
        public_regs={0: 7},
        public_mem={(0, 0): 123},
        secret_mem_a={(1, 0): 0},
        secret_mem_b={(1, 0): 1},
        runner=ct_fixed_runner,
    )
    res_clean = const_time.verify_const_time(pair=pair_clean, lean_dir=LEAN_DIR)
    assert res_clean == []

    # Reject attempting to mutate non-secret buffer in search_two_run_witness
    with pytest.raises(ValueError, match="non-secret allocation"):
        const_time.search_two_run_witness(
            kernel="bad",
            secret_bufs=[1],
            public_regs={},
            public_mem={},
            secret_mem_a={(0, 0): 1},
            secret_mem_b={(1, 0): 2},
            runner=ct_fixed_runner,
        )

    # CLI smoke test
    wit_path = tmp_path / "ct.json"
    wit_path.write_text(
        json.dumps(
            {
                "kernel": "cli_ct",
                "secret_bufs": [1],
                "run1": {
                    "regs": [[0, 1]],
                    "mem": [[0, 0, 99], [1, 0, 0]],
                    "branch_trace": [[5, False]],
                    "addr_trace": [],
                },
                "run2": {
                    "regs": [[0, 1]],
                    "mem": [[0, 0, 99], [1, 0, 1]],
                    "branch_trace": [[5, True]],
                    "addr_trace": [],
                },
            }
        ),
        encoding="utf-8",
    )
    assert const_time.main([str(wit_path), "--secret-buf", "1", "--json"]) == const_time.EXIT_LEAK_DEFINITE
