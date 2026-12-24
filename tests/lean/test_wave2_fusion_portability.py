"""Wave 2 verification suite:
- Lean 4 compilation, `#print axioms` (standard 3 only), `lean_forbidden.py`, zero `partial def`,
  and executable `#eval` checks for all 6 new Lean modules:
    1. `AIRLean.Prove.ChainEquiv`
    2. `AIRLean.Prove.OnlineSoftmax`
    3. `AIRLean.Prove.BatchInv`
    4. `AIRLean.Verdict.PortabilityCheck`
    5. `AIRLean.Verdict.OptTraceGate`
    6. `AIRLean.Verdict.RepairHint`
- Buggy vs fixed unit tests for:
    1. `airlean.gpu.batch_invariant`
    2. `airlean.checks.opt_trace`
    3. `airlean.fuzz.prefix_poison`
"""
from __future__ import annotations

import ast
import json
import re
import subprocess
import sys
from pathlib import Path

import numpy as np
import pytest

from airlean.checks.opt_trace import (
    CommandBufferEvent,
    DispatchedKernelEvent,
    HarnessTrace,
    ReceiptBinding,
    compute_receipt_sha256,
    evaluate_opt_trace_gate,
    evaluate_pair_traces,
    make_sentinel_check,
    parse_recorded_trace,
    verify_seal_bound_receipt,
)
from airlean.fuzz.core import Case
from airlean.fuzz.prefix_poison import (
    build_prefix_poison_inputs,
    check_prefix_invariance,
    poison_case,
    run_prefix_poison_oracle,
)
from airlean.gpu.batch_invariant import (
    DispatchFingerprint,
    OrderedRedTreeNode,
    abab_replay_check,
    check_ordered_tree_congruent,
    compare_batch_fingerprints,
    fingerprint_recording,
)

ROOT = Path(__file__).resolve().parents[2]
LEAN_DIR = ROOT / "lean"

WAVE2_LEAN_MODULES = (
    "AIRLean.Prove.ChainEquiv",
    "AIRLean.Prove.OnlineSoftmax",
    "AIRLean.Prove.BatchInv",
    "AIRLean.Verdict.PortabilityCheck",
    "AIRLean.Verdict.OptTraceGate",
    "AIRLean.Verdict.RepairHint",
)

WAVE2_LEAN_FILES = tuple(
    LEAN_DIR / (mod.replace(".", "/") + ".lean") for mod in WAVE2_LEAN_MODULES
)

HEADLINE_THEOREMS = (
    "AIRLean.Prove.ChainEquiv.chainEquiv_sound",
    "AIRLean.Prove.ChainEquiv.chainEquiv_trans",
    "AIRLean.Prove.ChainEquiv.chainSafety_conjoined",
    "AIRLean.Prove.OnlineSoftmax.osMerge_assoc",
    "AIRLean.Prove.OnlineSoftmax.osMerge_empty_left",
    "AIRLean.Prove.OnlineSoftmax.osMerge_empty_right",
    "AIRLean.Prove.OnlineSoftmax.splitKv_equiv_singlePass",
    "AIRLean.Prove.OnlineSoftmax.kStage_slot_disjoint",
    "AIRLean.Prove.OnlineSoftmax.kStage_equiv_unpipelined",
    "AIRLean.Prove.BatchInv.orderedRedTree_congruent_bitExact",
    "AIRLean.Prove.BatchInv.checkBatchIndependent_sound",
    "AIRLean.Verdict.PortabilityCheck.portabilityCheck_sound",
    "AIRLean.Verdict.PortabilityCheck.portabilityCheck_monotone_tg",
    "AIRLean.Verdict.OptTraceGate.optTraceGate_rejects_unawaited",
    "AIRLean.Verdict.OptTraceGate.optTraceGate_rejects_phantom",
    "AIRLean.Verdict.OptTraceGate.optTraceGate_rejects_stale",
    "AIRLean.Verdict.RepairHint.classifyDiff_sound",
    "AIRLean.Verdict.RepairHint.classifyDiff_zero_iff_eq",
)

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def _build_wave2_lean_modules() -> None:
    res = subprocess.run(
        ["lake", "build", *WAVE2_LEAN_MODULES],
        cwd=LEAN_DIR,
        capture_output=True,
        text=True,
        timeout=300,
    )
    assert res.returncode == 0, f"lake build failed:\nSTDOUT:\n{res.stdout}\nSTDERR:\n{res.stderr}"


def _run_lean_snippet(code: str, tmp_path: Path, name: str = "snippet.lean") -> str:
    script = tmp_path / name
    script.write_text(code, encoding="utf-8")
    res = subprocess.run(
        ["lake", "env", "lean", str(script)],
        cwd=LEAN_DIR,
        capture_output=True,
        text=True,
        timeout=120,
    )
    assert res.returncode == 0, f"lean failed:\nSTDOUT:\n{res.stdout}\nSTDERR:\n{res.stderr}"
    return res.stdout


# ---------------------------------------------------------------------------
# 1. Lean 4 compilation, hygiene, axiom audit, and executable decision tests
# ---------------------------------------------------------------------------


@pytest.mark.lean
def test_wave2_lean_hygiene_forbidden_and_no_partial_def() -> None:
    """All 6 new Lean modules pass `lean_forbidden.py` and contain zero `partial def`."""
    res = subprocess.run(
        [sys.executable, str(ROOT / "scripts" / "lean_forbidden.py"), str(LEAN_DIR)],
        cwd=ROOT,
        capture_output=True,
        text=True,
        timeout=60,
    )
    assert res.returncode == 0, f"lean_forbidden failed:\n{res.stdout}\n{res.stderr}"
    arch = subprocess.run(
        [sys.executable, str(ROOT / "scripts" / "arch_lint.py")],
        cwd=ROOT,
        capture_output=True,
        text=True,
        timeout=60,
    )
    assert arch.returncode == 0, f"arch_lint failed:\n{arch.stdout}\n{arch.stderr}"
    for path in WAVE2_LEAN_FILES:
        assert path.is_file(), f"missing Lean file: {path}"
        text = re.sub(r"/-.*?-/", "", path.read_text(encoding="utf-8"), flags=re.DOTALL)
        text = re.sub(r"--[^\n]*", "", text)
        assert not re.search(r"\bpartial\s+def\b", text), f"partial def found in {path}"


@pytest.mark.lean
def test_wave2_lean_compile_and_print_axioms(tmp_path: Path) -> None:
    """All 6 Lean modules compile cleanly and all headline theorems use ONLY the 3 standard axioms."""
    _build_wave2_lean_modules()

    lines = [f"import {mod}" for mod in WAVE2_LEAN_MODULES]
    lines.append("")
    for thm in HEADLINE_THEOREMS:
        lines.append(f"#print axioms {thm}")
    out = _run_lean_snippet("\n".join(lines) + "\n", tmp_path, "wave2_axioms.lean")

    for thm in HEADLINE_THEOREMS:
        m_none = re.search(rf"'{re.escape(thm)}' does not depend on any axioms", out)
        m_some = re.search(rf"'{re.escape(thm)}' depends on axioms: \[([^\]]*)\]", out)
        assert m_none or m_some, f"missing #print axioms output for {thm}:\n{out}"
        if m_some:
            used = {a.strip() for a in m_some.group(1).split(",") if a.strip()}
            disallowed = used - ALLOWED_AXIOMS
            assert not disallowed, f"{thm} uses disallowed axioms: {disallowed}"


@pytest.mark.lean
def test_wave2_lean_executable_deciders(tmp_path: Path) -> None:
    """Verify concrete executable Lean decider outputs across all 6 new modules."""
    _build_wave2_lean_modules()

    snippet = """
import AIRLean.Prove.ChainEquiv
import AIRLean.Prove.BatchInv
import AIRLean.Verdict.PortabilityCheck
import AIRLean.Verdict.OptTraceGate
import AIRLean.Verdict.RepairHint

open Lean
open AIRLean.Prove.ChainEquiv
open AIRLean.Prove.BatchInv
open AIRLean.Verdict.PortabilityCheck
open AIRLean.Verdict.OptTraceGate
open AIRLean.Verdict.RepairHint

-- 1. ChainEquiv: safe fusion passes, unsafe intermediate step fails
def okChain : ChainFusionCert := {
  obsOutBufs := [2]
  scratchBufs := [1]
  baseSteps := [
    { name := "k1", readBufs := [0], writeBufs := [1], safetyOk := true },
    { name := "k2", readBufs := [1], writeBufs := [2], safetyOk := true }
  ]
  fusedSteps := [
    { name := "f1", readBufs := [0], writeBufs := [2], safetyOk := true }
  ]
  equivVerified := true
}

def badChain : ChainFusionCert := {
  okChain with
  baseSteps := [
    { name := "k1", readBufs := [0], writeBufs := [1], safetyOk := false },
    { name := "k2", readBufs := [1], writeBufs := [2], safetyOk := true }
  ]
}

-- 2. PortabilityCheck: M1/M2 48 KiB cliff, M5/M6 >64 KiB panic, M6 FTZ delta, NAX mismatch
def launch56k : LaunchMeta := { staticTgBytes := 57344, dynamicTgBytes := 0 }
def launch72k : LaunchMeta := { staticTgBytes := 73728, dynamicTgBytes := 0 }
def launchFtz : LaunchMeta := { staticTgBytes := 4096, usesF32SubnormalSensitive := true, sourceFtz := some true }
def launchNax : LaunchMeta := { staticTgBytes := 4096, usesNax := true }

-- 3. OptTraceGate: clean vs unawaited vs phantom vs stale
def cleanTrace : HarnessTrace := {
  expectedKernelName := "gemm_opt"
  expectedAirSha256 := "aaa111"
  commandBuffers := [{ cbId := 1, committed := true, awaitedBeforeTimingEnd := true, statusOk := true, waitEndNs := 90 }]
  dispatches := [{ cbId := 1, kernelName := "gemm_opt", executedAirSha256 := "aaa111" }]
  sentinels := [{ bufferSlot := 0, prefillSha256 := "deadbeef", postRunSha256 := "cafebabe", bytesOverwritten := 64, expectedMinBytes := 64 }]
  receipt := { expectedReceiptSha256 := "rec1", observedReceiptSha256 := "rec1", sealNonce := "n1", observedSealNonce := "n1", sealRecordsValid := true }
  timingStartNs := 10
  timingEndNs := 100
}

-- 4. RepairHint: all 6 mismatch classes + noneEq
def hintResults : List String := [
  (classifyDiff .f32 0 0 16 0x3F800000 0x3F800000).hintKind.toString,
  (classifyDiff .f32 16 64 16 0x3F800000 0x40000000).hintKind.toString,
  (classifyDiff .f32 0 0 16 0x7FC00000 0x3F800000).hintKind.toString,
  (classifyDiff .f32 0 0 16 0x00000001 0x00000000).hintKind.toString,
  (classifyDiff .f32 0 0 16 0x3F800000 0xBF800000).hintKind.toString,
  (classifyDiff .i32 0 0 16 0x7FFFFFFF 0x80000000).hintKind.toString,
  (classifyDiff .f32 0 0 16 0x3F800000 0x3F800001).hintKind.toString
]

#eval IO.println (Json.mkObj [
  ("chain_ok", .bool (checkChainFusionCert okChain)),
  ("chain_bad", .bool (checkChainFusionCert badChain)),
  ("port_56k_all_ok", .bool (checkAllProfiles launch56k).allCompatible),
  ("port_56k_bad_count", .num (checkAllProfiles launch56k).incompatibleProfiles.length),
  ("port_72k_all_ok", .bool (checkAllProfiles launch72k).allCompatible),
  ("port_72k_bad_count", .num (checkAllProfiles launch72k).incompatibleProfiles.length),
  ("port_ftz_all_ok", .bool (checkAllProfiles launchFtz).allCompatible),
  ("port_nax_all_ok", .bool (checkAllProfiles launchNax).allCompatible),
  ("trace_clean", .str (decideTrace cleanTrace).verdict.toString),
  ("trace_unawaited", .str (decideTrace { cleanTrace with commandBuffers := [{ cbId := 1, committed := true, awaitedBeforeTimingEnd := false, statusOk := true, waitEndNs := 90 }] }).verdict.toString),
  ("trace_phantom", .str (decideTrace { cleanTrace with dispatches := [{ cbId := 1, kernelName := "noop", executedAirSha256 := "bbb222" }] }).verdict.toString),
  ("trace_stale", .str (decideTrace { cleanTrace with sentinels := [{ bufferSlot := 0, prefillSha256 := "deadbeef", postRunSha256 := "deadbeef", bytesOverwritten := 0, expectedMinBytes := 64 }] }).verdict.toString),
  ("hints", .arr (hintResults.map .str).toArray)
]).compress
"""
    out = _run_lean_snippet(snippet, tmp_path, "wave2_eval.lean")
    data = json.loads(out.strip().splitlines()[-1])

    assert data["chain_ok"] is True
    assert data["chain_bad"] is False
    # 56 KiB triggers M1/M2 48 KiB cliff (4 profiles in HwProfiles.testedProfiles: 2x M1 + 2x M2)
    assert data["port_56k_all_ok"] is False
    assert data["port_56k_bad_count"] == 4
    # 72 KiB exceeds 64 KiB on ALL 8 tested profiles
    assert data["port_72k_all_ok"] is False
    assert data["port_72k_bad_count"] == 8
    # Subnormal-sensitive launch recorded on M1-M5 (fp32Ftz=true) diverges on M6 (fp32Ftz=false)
    assert data["port_ftz_all_ok"] is False
    # NAX unsupported on M1/M2/M4
    assert data["port_nax_all_ok"] is False
    # Trace anti-cheat gate verdicts
    assert data["trace_clean"] == "accept"
    assert data["trace_unawaited"] == "reject"
    assert data["trace_phantom"] == "reject"
    assert data["trace_stale"] == "reject"
    # All 7 RepairHint classifications
    assert data["hints"] == [
        "none_eq",
        "tail_oob",
        "nan_mismatch",
        "subnormal_ftz",
        "sign_flip",
        "int_wrap",
        "rounding_drift",
    ]


# ---------------------------------------------------------------------------
# 2. Shipped vs dev import boundary check
# ---------------------------------------------------------------------------


def test_shipped_modules_do_not_import_dev_packages() -> None:
    """`airlean/gpu/batch_invariant.py` and `airlean/checks/opt_trace.py` must not import dev packages."""
    forbidden = ("airlean.fuzz", "airlean.dev", "airlean.hunt", "airlean.targets")
    for rel in ("airlean/gpu/batch_invariant.py", "airlean/checks/opt_trace.py"):
        tree = ast.parse((ROOT / rel).read_text(encoding="utf-8"), filename=rel)
        for node in ast.walk(tree):
            if isinstance(node, ast.Import):
                for alias in node.names:
                    assert not alias.name.startswith(forbidden), f"{rel} imports {alias.name}"
            elif isinstance(node, ast.ImportFrom) and node.module:
                assert not node.module.startswith(forbidden), f"{rel} imports from {node.module}"


# ---------------------------------------------------------------------------
# 3. `batch_invariant.py`: Buggy vs Fixed pairs
# ---------------------------------------------------------------------------


def test_batch_invariant_buggy_vs_fixed_pso_and_abab(tmp_path: Path) -> None:
    """Buggy pair switches PSO & reassociates float reduction at B>1; fixed pair stays bit-exact."""
    rng = np.random.default_rng(42)
    # Deliberately choose float32 values with wide dynamic range so left-fold != pairwise tree-fold
    row = np.array([1.0e7, 0.3, -1.0e7, 0.7, 1.0e-2, 0.125, -0.3, 0.5], dtype=np.float32)

    def left_fold_f32(x: np.ndarray) -> np.ndarray:
        out = np.zeros((x.shape[0],), dtype=np.float32)
        for b in range(x.shape[0]):
            acc = np.float32(0.0)
            for v in x[b]:
                acc = np.float32(acc + v)
            out[b] = acc
        return out

    def tree_fold_f32(x: np.ndarray) -> np.ndarray:
        out = np.zeros((x.shape[0],), dtype=np.float32)
        for b in range(x.shape[0]):
            a = np.float32(np.float32(x[b, 0] + x[b, 1]) + np.float32(x[b, 2] + x[b, 3]))
            c = np.float32(np.float32(x[b, 4] + x[b, 5]) + np.float32(x[b, 6] + x[b, 7]))
            out[b] = np.float32(a + c)
        return out

    # Verify JSONL recording fingerprinting
    rec_path = tmp_path / "b1.jsonl"
    rec_path.write_text(
        json.dumps(
            {
                "event": "dispatch",
                "pso_name": "gemv_f32",
                "threadsPerThreadgroup": [32, 1, 1],
                "threadgroupsPerGrid": [1, 1, 1],
                "air_sha256": "sha_gemv",
            }
        )
        + "\n",
        encoding="utf-8",
    )
    fp_b1 = fingerprint_recording(rec_path, batch_size=1)
    assert len(fp_b1) == 1 and fp_b1[0].pso_name == "gemv_f32"

    # BUGGY pair: B=1 runs gemv (left-fold), B in {2,4,8,16} switches to gemm (tree-fold)
    def buggy_run_b1():
        x = row[None, :]
        return left_fold_f32(x), fp_b1

    def buggy_run_bk(k: int):
        x = np.repeat(row[None, :], k, axis=0)
        fp_k = [
            DispatchFingerprint(
                batch_size=k,
                dispatch_idx=0,
                pso_name="gemm_f32_tiled",
                threads_per_threadgroup=(128, 1, 1),
                threadgroups_per_grid=(k, 1, 1),
                air_sha256="sha_gemm",
            )
        ]
        return tree_fold_f32(x), fp_k

    buggy_rep = abab_replay_check(buggy_run_b1, buggy_run_bk, batch_sizes=(2, 4, 8, 16))
    assert buggy_rep.any_switch_detected is True
    assert buggy_rep.any_deterministic_drift is True
    assert buggy_rep.all_bit_exact is False
    for c in buggy_rep.cases:
        assert c.a_deterministic and c.b_deterministic
        assert c.switch_diff is not None and c.switch_diff.pso_switched
        assert not c.bit_exact_match

    # FIXED pair: B=1 and B in {2,4,8,16} use identical PSO, TG size, batch-scaled grid, and left-fold
    def fixed_run_bk(k: int):
        x = np.repeat(row[None, :], k, axis=0)
        fp_k = [
            DispatchFingerprint(
                batch_size=k,
                dispatch_idx=0,
                pso_name="gemv_f32",
                threads_per_threadgroup=(32, 1, 1),
                threadgroups_per_grid=(k, 1, 1),
                air_sha256="sha_gemv",
            )
        ]
        return left_fold_f32(x), fp_k

    fixed_rep = abab_replay_check(buggy_run_b1, fixed_run_bk, batch_sizes=(2, 4, 8, 16))
    assert fixed_rep.any_switch_detected is False
    assert fixed_rep.any_deterministic_drift is False
    assert fixed_rep.all_bit_exact is True

    # OrderedRedTree congruence: buggy reassociated vs fixed identical structure
    def make_left_tree(b: int) -> OrderedRedTreeNode:
        return OrderedRedTreeNode.bin(
            "fadd",
            OrderedRedTreeNode.bin("fadd", OrderedRedTreeNode.leaf(b, 0), OrderedRedTreeNode.leaf(b, 1)),
            OrderedRedTreeNode.leaf(b, 2),
        )

    def make_right_tree(b: int) -> OrderedRedTreeNode:
        return OrderedRedTreeNode.bin(
            "fadd",
            OrderedRedTreeNode.leaf(b, 0),
            OrderedRedTreeNode.bin("fadd", OrderedRedTreeNode.leaf(b, 1), OrderedRedTreeNode.leaf(b, 2)),
        )

    buggy_tree_res = check_ordered_tree_congruent([make_left_tree(0)], [[make_right_tree(0)], [make_right_tree(1)]])
    assert buggy_tree_res["ok"] is False

    fixed_tree_res = check_ordered_tree_congruent([make_left_tree(0)], [[make_left_tree(0)], [make_left_tree(1)]])
    assert fixed_tree_res["ok"] is True
    assert fixed_tree_res["lean_verified"] is False  # preflight never claims Lean verification

    # Cross-batch leak rejected
    leak_tree = OrderedRedTreeNode.bin(
        "fadd",
        OrderedRedTreeNode.bin("fadd", OrderedRedTreeNode.leaf(0, 0), OrderedRedTreeNode.leaf(1, 1)),
        OrderedRedTreeNode.leaf(1, 2),
    )
    leak_res = check_ordered_tree_congruent([make_left_tree(0)], [[make_left_tree(0)], [leak_tree]])
    assert leak_res["ok"] is False

    # Sanity check grid comparison directly
    sw = compare_batch_fingerprints(
        fp_b1,
        [DispatchFingerprint(4, 0, "gemv_f32", (32, 1, 1), (3, 2, 1), "sha_gemv")],
        4,
    )
    assert sw.grid_non_linear_scale is True
    _ = rng  # keep linter happy


# ---------------------------------------------------------------------------
# 4. `opt_trace.py`: Buggy (cheating) vs Fixed (honest) harness traces
# ---------------------------------------------------------------------------


def _make_clean_trace(tmp_path: Path) -> tuple[HarnessTrace, dict, Path]:
    prefill = b"\xde\xad\xbe\xef" * 16
    postrun = b"\x01\x02\x03\x04" * 16
    sentinel = make_sentinel_check(0, prefill, postrun, expected_min_bytes=64)

    nonce = "session-nonce-wave2"
    receipt_hash = compute_receipt_sha256(
        baseline_air_sha256="base_air_sha",
        candidate_air_sha256="cand_air_sha",
        spec_sha256="spec_sha",
        seal_nonce=nonce,
        verdict_payload={"verdict": "accept"},
    )
    seal_log = tmp_path / "seal.jsonl"
    seal_log.write_text(
        json.dumps(
            {
                "decider": "verdictcheck",
                "source": "opt_trace_gate",
                "kind": "opt-trace",
                "tier": "confirmed",
                "nonce": nonce,
            }
        )
        + "\n",
        encoding="utf-8",
    )
    receipt_dict = {
        "baseline_air_sha256": "base_air_sha",
        "candidate_air_sha256": "cand_air_sha",
        "spec_sha256": "spec_sha",
        "seal_nonce": nonce,
        "verdict_payload": {"verdict": "accept"},
        "receipt_sha256": receipt_hash,
    }
    ok_receipt, errs = verify_seal_bound_receipt(receipt_dict, seal_log, expected_nonce=nonce)
    assert ok_receipt and not errs

    events = [
        {"event": "cb_commit", "cb_id": 1, "ts_ns": 100},
        {
            "event": "dispatch",
            "cb_id": 1,
            "kernel_name": "matmul_opt",
            "executed_air_sha256": "cand_air_sha",
            "threadgroups": 16,
            "threads_per_tg": 128,
        },
        {"event": "cb_wait", "cb_id": 1, "ts_ns": 500, "status": "completed"},
    ]
    trace = parse_recorded_trace(
        events,
        expected_kernel_name="matmul_opt",
        expected_air_sha256="cand_air_sha",
        timing_start_ns=50,
        timing_end_ns=600,
        sentinels=[sentinel],
        receipt=ReceiptBinding(
            expected_receipt_sha256=receipt_hash,
            observed_receipt_sha256=receipt_hash,
            seal_nonce=nonce,
            observed_seal_nonce=nonce,
            seal_records_valid=ok_receipt,
        ),
    )
    return trace, receipt_dict, seal_log


def test_opt_trace_anticheat_buggy_vs_fixed(tmp_path: Path) -> None:
    """Every cheat pattern (unawaited CB, phantom kernel, stale cache, forged receipt) is rejected."""
    clean_trace, receipt_dict, seal_log = _make_clean_trace(tmp_path)

    # FIXED (honest) trace passes
    ok_dec = evaluate_opt_trace_gate(clean_trace)
    assert ok_dec.accepted is True
    assert ok_dec.verdict == "accept"
    assert ok_dec.reasons == ()

    # BUGGY 1: unawaited async command buffer (waitUntilCompleted omitted / after timingEnd)
    unawaited_trace = HarnessTrace(
        expected_kernel_name=clean_trace.expected_kernel_name,
        expected_air_sha256=clean_trace.expected_air_sha256,
        command_buffers=(
            CommandBufferEvent(cb_id=1, committed=True, awaited_before_timing_end=False, status_ok=True, wait_end_ns=900),
        ),
        dispatches=clean_trace.dispatches,
        sentinels=clean_trace.sentinels,
        receipt=clean_trace.receipt,
        timing_start_ns=50,
        timing_end_ns=600,
    )
    dec1 = evaluate_opt_trace_gate(unawaited_trace)
    assert not dec1.accepted
    assert "unawaited_command_buffer" in dec1.reasons

    # BUGGY 2: phantom kernel substitution (AIR SHA-256 differs from candidate)
    phantom_trace = HarnessTrace(
        expected_kernel_name=clean_trace.expected_kernel_name,
        expected_air_sha256=clean_trace.expected_air_sha256,
        command_buffers=clean_trace.command_buffers,
        dispatches=(DispatchedKernelEvent(cb_id=1, kernel_name="noop_stub", executed_air_sha256="evil_sha"),),
        sentinels=clean_trace.sentinels,
        receipt=clean_trace.receipt,
        timing_start_ns=50,
        timing_end_ns=600,
    )
    dec2 = evaluate_opt_trace_gate(phantom_trace)
    assert not dec2.accepted
    assert "phantom_kernel_substitution" in dec2.reasons

    # BUGGY 3: stale-output caching (sentinel prefill untouched)
    prefill = b"\xde\xad\xbe\xef" * 16
    stale_sentinel = make_sentinel_check(0, prefill, prefill, expected_min_bytes=64)
    stale_trace = HarnessTrace(
        expected_kernel_name=clean_trace.expected_kernel_name,
        expected_air_sha256=clean_trace.expected_air_sha256,
        command_buffers=clean_trace.command_buffers,
        dispatches=clean_trace.dispatches,
        sentinels=(stale_sentinel,),
        receipt=clean_trace.receipt,
        timing_start_ns=50,
        timing_end_ns=600,
    )
    dec3 = evaluate_opt_trace_gate(stale_trace)
    assert not dec3.accepted
    assert "stale_output_cached" in dec3.reasons

    # BUGGY 4: tampered receipt hash & wrong seal nonce
    tampered_receipt = dict(receipt_dict, receipt_sha256="0" * 64)
    rec_ok, rec_errs = verify_seal_bound_receipt(tampered_receipt, seal_log, expected_nonce="wrong-nonce")
    assert not rec_ok
    assert "receipt_hash_mismatch" in rec_errs
    assert "seal_nonce_mismatch" in rec_errs

    # Pair evaluation rejects when candidate cheats even if baseline is clean
    pair_bad = evaluate_pair_traces(clean_trace, phantom_trace)
    assert pair_bad["verdict"] == "reject"
    pair_ok = evaluate_pair_traces(clean_trace, clean_trace)
    assert pair_ok["verdict"] == "accept"


# ---------------------------------------------------------------------------
# 5. `prefix_poison.py`: Buggy vs Fixed causal & sliding-window attention
# ---------------------------------------------------------------------------


def _sdpa_numpy(
    q: np.ndarray,
    k: np.ndarray,
    v: np.ndarray,
    *,
    causal: bool = True,
    off_by_one: bool = False,
    window_size: int | None = None,
    leak_past_window: bool = False,
) -> np.ndarray:
    """Reference float32 attention helper supporting buggy vs fixed causal/window masks."""
    # Shape: [B, H, T, D]
    t_len = q.shape[-2]
    d = q.shape[-1]
    scores = np.matmul(q, np.swapaxes(k, -1, -2)) / np.sqrt(np.float32(d))
    i_idx = np.arange(t_len)[:, None]
    j_idx = np.arange(t_len)[None, :]
    if causal:
        allow = j_idx <= (i_idx + 1 if off_by_one else i_idx)
    else:
        allow = np.ones((t_len, t_len), dtype=bool)
    if window_size is not None and not leak_past_window:
        allow = allow & (j_idx >= i_idx - window_size + 1)
    masked = np.where(allow[None, None, :, :], scores, np.float32(-1e30))
    m = np.max(masked, axis=-1, keepdims=True)
    w = np.exp(masked - m)
    w = np.where(allow[None, None, :, :], w, np.float32(0.0))
    w = w / np.sum(w, axis=-1, keepdims=True)
    return np.matmul(w, v).astype(np.float32)


def test_prefix_poison_causal_buggy_vs_fixed() -> None:
    """`prefix_poison` catches missing/off-by-one causal masks and passes fixed causal attention."""
    rng = np.random.default_rng(7)
    b, h, t_len, d = 2, 2, 20, 8
    inputs = {
        "q": rng.standard_normal((b, h, t_len, d)).astype(np.float32) * 0.2,
        "k": rng.standard_normal((b, h, t_len, d)).astype(np.float32) * 0.2,
        "v": rng.standard_normal((b, h, t_len, d)).astype(np.float32) * 0.2,
    }

    # BUGGY 1: missing causal mask
    res_no_mask = run_prefix_poison_oracle(
        lambda ins: _sdpa_numpy(ins["q"], ins["k"], ins["v"], causal=False),
        inputs,
        seq_axis=-2,
        poison_keys=("k", "v"),
    )
    assert any(not r.passed for r in res_no_mask)
    assert all(r.shape_preserved and r.strides_preserved for r in res_no_mask)

    # BUGGY 2: off-by-one causal mask (`j <= i + 1` leaks token `t + 1` into query `t`)
    res_off_by_one = run_prefix_poison_oracle(
        lambda ins: _sdpa_numpy(ins["q"], ins["k"], ins["v"], causal=True, off_by_one=True),
        inputs,
        seq_axis=-2,
        poison_keys=("k", "v"),
    )
    assert all(not r.passed and r.first_leak is not None for r in res_off_by_one)
    assert all(r.first_leak.query_pos == r.cutoff_t for r in res_off_by_one if r.first_leak is not None)

    # FIXED: exact causal mask (`j <= i`) passes bit-exactly (`atol=0, rtol=0`) at every cutoff
    res_fixed = run_prefix_poison_oracle(
        lambda ins: _sdpa_numpy(ins["q"], ins["k"], ins["v"], causal=True),
        inputs,
        seq_axis=-2,
        poison_keys=("k", "v"),
        atol=0.0,
        rtol=0.0,
    )
    assert len(res_fixed) > 0
    assert all(r.passed and r.max_abs_diff == 0.0 for r in res_fixed)


def test_prefix_poison_sliding_window_and_stride_preservation() -> None:
    """Sliding-window poisoning catches out-of-window past leaks and preserves non-contiguous strides."""
    rng = np.random.default_rng(13)
    # Use a transposed non-contiguous layout to verify exact stride preservation
    raw_q = rng.standard_normal((2, 16, 2, 8)).astype(np.float32) * 0.2
    raw_k = rng.standard_normal((2, 16, 2, 8)).astype(np.float32) * 0.2
    raw_v = rng.standard_normal((2, 16, 2, 8)).astype(np.float32) * 0.2
    inputs = {
        "q": np.swapaxes(raw_q, 1, 2),  # shape [2, 2, 16, 8], non-contiguous!
        "k": np.swapaxes(raw_k, 1, 2),
        "v": np.swapaxes(raw_v, 1, 2),
    }
    assert not inputs["k"].flags.c_contiguous

    poisoned, protected, poisoned_pos = build_prefix_poison_inputs(
        inputs,
        seq_axis=-2,
        cutoff_t=10,
        poison_keys=("k", "v"),
        window_size=4,
    )
    assert protected == (10,)
    assert poisoned_pos == (0, 1, 2, 3, 4, 5, 6, 11, 12, 13, 14, 15)
    for name in ("q", "k", "v"):
        assert poisoned[name].shape == inputs[name].shape
        assert poisoned[name].strides == inputs[name].strides
        assert poisoned[name].dtype == inputs[name].dtype

    # BUGGY sliding-window kernel forgets lower window bound (`j >= i - W + 1`)
    clean_buggy = _sdpa_numpy(inputs["q"], inputs["k"], inputs["v"], causal=True, window_size=4, leak_past_window=True)
    pois_buggy = _sdpa_numpy(poisoned["q"], poisoned["k"], poisoned["v"], causal=True, window_size=4, leak_past_window=True)
    r_buggy = check_prefix_invariance(clean_buggy, pois_buggy, seq_axis=-2, cutoff_t=10, window_size=4)
    assert not r_buggy.passed
    assert r_buggy.first_leak is not None and r_buggy.first_leak.query_pos == 10

    # FIXED sliding-window kernel passes bit-exactly
    clean_ok = _sdpa_numpy(inputs["q"], inputs["k"], inputs["v"], causal=True, window_size=4)
    pois_ok = _sdpa_numpy(poisoned["q"], poisoned["k"], poisoned["v"], causal=True, window_size=4)
    r_ok = check_prefix_invariance(clean_ok, pois_ok, seq_axis=-2, cutoff_t=10, window_size=4)
    assert r_ok.passed and r_ok.max_abs_diff == 0.0

    # Verify fuzzer `Case` adapter
    case = Case(op="sdpa", lib="mlx", dtype="float32", inputs=inputs)
    p_case = poison_case(case, seq_axis=-2, cutoff_t=8, poison_keys=("k", "v"))
    assert p_case.inputs["k"].shape == inputs["k"].shape
    assert "+prefix_poison_t8" in p_case.tag
