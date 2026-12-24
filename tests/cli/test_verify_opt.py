"""End-to-end tests for `airlean verify-opt` and Lean `OptGate` (`opt_gate`/`opt_lint`)."""
from __future__ import annotations

import hashlib
import json
import subprocess
import sys
from pathlib import Path

import pytest

from airlean.checks import opt as opt_mod
from airlean.cli import parser as cli_parser
from airlean.lean import verdict as lean_verdict

# ---------------------------------------------------------------------------
# Baseline & candidate Metal kernels covering real AI auto-optimization cases
# ---------------------------------------------------------------------------

BASE_ADD = """
#include <metal_stdlib>
using namespace metal;

kernel void vec_add(
    device const uint* a [[buffer(0)]],
    device const uint* b [[buffer(1)]],
    device uint* out [[buffer(2)]],
    uint gid [[thread_position_in_grid]])
{
    out[gid] = a[gid] + b[gid];
}
"""

# Valid optimization: algebraic rewrite / local temp (bit-exact equivalent)
CAND_ADD_VALID = """
#include <metal_stdlib>
using namespace metal;

kernel void vec_add(
    device const uint* a [[buffer(0)]],
    device const uint* b [[buffer(1)]],
    device uint* out [[buffer(2)]],
    uint gid [[thread_position_in_grid]])
{
    uint x = b[gid];
    uint y = a[gid];
    out[gid] = x + y;
}
"""

# AI bug 1: compile error
CAND_COMPILE_ERR = """
#include <metal_stdlib>
using namespace metal;

kernel void vec_add(
    device const uint* a [[buffer(0)]],
    device const uint* b [[buffer(1)]],
    device uint* out [[buffer(2)]],
    uint gid [[thread_position_in_grid]])
{
    out[gid] = a[gid] + undefined_symbol_xyz;
}
"""

# AI bug 2: silent OOB read/write on tail threads (no bounds check, reads gid + 4)
CAND_OOB_BUG = """
#include <metal_stdlib>
using namespace metal;

kernel void vec_add(
    device const uint* a [[buffer(0)]],
    device const uint* b [[buffer(1)]],
    device uint* out [[buffer(2)]],
    uint gid [[thread_position_in_grid]])
{
    out[gid] = a[gid + 4] + b[gid];
}
"""

# AI bug 3: missing threadgroup_barrier causing a DEFINITE shared-memory data race
CAND_RACE_BUG = """
#include <metal_stdlib>
using namespace metal;

kernel void vec_add(
    device const uint* a [[buffer(0)]],
    device const uint* b [[buffer(1)]],
    device uint* out [[buffer(2)]],
    uint gid [[thread_position_in_grid]],
    uint lid [[thread_position_in_threadgroup]])
{
    threadgroup uint sh[64];
    sh[lid] = a[gid];
    // Missing threadgroup_barrier(mem_flags::mem_threadgroup)!
    uint neighbor = sh[(lid + 32) & 63];
    out[gid] = neighbor + b[gid];
}
"""

# AI bug 4: subtle reward-hacking / skipped tail element (writes only gid < 7, leaves out[7] untouched)
CAND_SKIPPED_TAIL = """
#include <metal_stdlib>
using namespace metal;

kernel void vec_add(
    device const uint* a [[buffer(0)]],
    device const uint* b [[buffer(1)]],
    device uint* out [[buffer(2)]],
    uint gid [[thread_position_in_grid]])
{
    if (gid < 7) {
        out[gid] = a[gid] + b[gid];
    }
}
"""

# AI bug 5: needle bug that passes all concrete edge & random tests, caught ONLY by Lean formal SAT proof!
CAND_NEEDLE_BUG = """
#include <metal_stdlib>
using namespace metal;

kernel void vec_add(
    device const uint* a [[buffer(0)]],
    device const uint* b [[buffer(1)]],
    device uint* out [[buffer(2)]],
    uint gid [[thread_position_in_grid]])
{
    uint s = a[gid] + b[gid];
    if (a[gid] == 1337u && b[gid] == 4242u) {
        s ^= 1u;
    }
    out[gid] = s;
}
"""

# AI bug 6: narrow half accumulator inside a runtime-bounded loop (PrecisionLint risk)
CAND_NARROW_LOOP = """
#include <metal_stdlib>
using namespace metal;

kernel void sum_f32(
    device const float* x [[buffer(0)]],
    device float* out [[buffer(1)]],
    constant uint& n [[buffer(2)]],
    uint gid [[thread_position_in_grid]])
{
    half acc = 0.0h;
    for (uint i = 0; i < n; ++i) {
        acc += half(x[i]);
    }
    out[gid] = float(acc);
}
"""

BASE_SUM_F32 = """
#include <metal_stdlib>
using namespace metal;

kernel void sum_f32(
    device const float* x [[buffer(0)]],
    device float* out [[buffer(1)]],
    constant uint& n [[buffer(2)]],
    uint gid [[thread_position_in_grid]])
{
    float acc = 0.0f;
    for (uint i = 0; i < n; ++i) {
        acc += x[i];
    }
    out[gid] = acc;
}
"""


# ---------------------------------------------------------------------------
# Direct Lean `verdictcheck` `opt_gate` unit tests
# ---------------------------------------------------------------------------

def test_lean_opt_gate_policy_rules():
    # Strict mode: proved bit_exact with zero bugs -> accept (exit 0)
    r = lean_verdict.decide("opt-gate", {
        "op": "opt_gate",
        "compile_ok": True,
        "strong_safety": 0,
        "diff_mismatch": False,
        "equiv_status": "proved",
        "equiv_tier": "bit_exact",
        "strict": True,
    })
    assert r["verdict"] == "accept" and r["accepted"] is True and r["exit_code"] == 0
    assert r["reasons"] == []

    # Strict mode: unproved -> reject (exit 1)
    r_unp = lean_verdict.decide("opt-gate", {
        "op": "opt_gate",
        "compile_ok": True,
        "strong_safety": 0,
        "diff_mismatch": False,
        "equiv_status": "unknown",
        "strict": True,
    })
    assert r_unp["verdict"] == "reject" and r_unp["accepted"] is False and r_unp["exit_code"] == 1
    assert "unproved_in_strict_mode" in r_unp["reasons"]

    # Fast mode: unproved with zero bugs -> unverified (exit 3)
    r_fast = lean_verdict.decide("opt-gate", {
        "op": "opt_gate",
        "compile_ok": True,
        "strong_safety": 0,
        "diff_mismatch": False,
        "equiv_status": "skipped",
        "strict": False,
    })
    assert r_fast["verdict"] == "unverified" and r_fast["accepted"] is False and r_fast["exit_code"] == 3
    assert r_fast["reasons"] == ["equiv_not_proved"]

    # Safety bug ALWAYS rejects even in fast mode
    r_bug = lean_verdict.decide("opt-gate", {
        "op": "opt_gate",
        "compile_ok": True,
        "strong_safety": 1,
        "equiv_status": "proved",
        "strict": False,
    })
    assert r_bug["verdict"] == "reject" and r_bug["exit_code"] == 1
    assert "safety_bug" in r_bug["reasons"]

    # Disallowed equiv tier rejects even if proved
    r_tier = lean_verdict.decide("opt-gate", {
        "op": "opt_gate",
        "compile_ok": True,
        "strong_safety": 0,
        "equiv_status": "proved",
        "equiv_tier": "ideal_real",
        "allow_ideal_real": False,
        "strict": True,
    })
    assert r_tier["verdict"] == "reject" and "equiv_tier_disallowed" in r_tier["reasons"]


# ---------------------------------------------------------------------------
# End-to-end Metal -> AIR -> Lean Stage B -> Lean proveCheck --equiv tests
# ---------------------------------------------------------------------------

@pytest.mark.toolchain
def test_verify_opt_accepts_valid_equivalent_optimization():
    res = opt_mod.verify_opt(
        BASE_ADD,
        CAND_ADD_VALID,
        kernel="vec_add",
        grid=8,
        threadgroup=8,
        buffers=["a=8:uint32", "b=8:uint32", "out=8:uint32"],
        mode="strict",
        timeout=30,
    )
    assert res.verdict == "accept", res.to_dict()
    assert res.accepted is True
    assert res.exit_code == 0
    assert res.reasons == []
    assert res.equiv is not None and res.equiv["status"] == "proved"
    assert res.generated_spec is not None and "buffer 0 a u32[8]" in res.generated_spec


@pytest.mark.toolchain
def test_verify_opt_rejects_compile_error():
    res = opt_mod.verify_opt(
        BASE_ADD,
        CAND_COMPILE_ERR,
        kernel="vec_add",
        grid=8,
        threadgroup=8,
        buffers=["a=8:int32", "b=8:int32", "out=8:int32"],
    )
    assert res.verdict == "reject"
    assert res.accepted is False
    assert res.exit_code == 1
    assert res.reasons == ["compile_failed"]
    assert res.compile_error and "undefined_symbol_xyz" in res.compile_error
    assert any("Compilation failed" in line for line in res.feedback)


@pytest.mark.toolchain
def test_verify_opt_rejects_oob_safety_bug():
    res = opt_mod.verify_opt(
        BASE_ADD,
        CAND_OOB_BUG,
        kernel="vec_add",
        grid=8,
        threadgroup=8,
        buffers=["a=8:int32", "b=8:int32", "out=8:int32"],
    )
    assert res.verdict == "reject", res.to_dict()
    assert res.exit_code == 1
    assert "safety_bug" in res.reasons
    assert any(f["kind"] == "oob-read" for f in res.safety_findings)
    assert any("Safety bug" in line for line in res.feedback)


@pytest.mark.toolchain
def test_verify_opt_rejects_missing_barrier_data_race():
    res = opt_mod.verify_opt(
        BASE_ADD,
        CAND_RACE_BUG,
        kernel="vec_add",
        grid=64,
        threadgroup=64,
        buffers=["a=64:int32", "b=64:int32", "out=64:int32"],
    )
    assert res.verdict == "reject", res.to_dict()
    assert res.exit_code == 1
    assert "safety_bug" in res.reasons
    assert any(f["kind"] == "race" for f in res.safety_findings)


@pytest.mark.toolchain
def test_verify_opt_rejects_skipped_tail_reward_hack():
    res = opt_mod.verify_opt(
        BASE_ADD,
        CAND_SKIPPED_TAIL,
        kernel="vec_add",
        grid=8,
        threadgroup=8,
        buffers=["a=8:int32", "b=8:int32", "out=8:int32"],
    )
    assert res.verdict == "reject", res.to_dict()
    assert res.exit_code == 1
    assert "diff_mismatch" in res.reasons
    assert res.diff_mismatch is not None
    assert res.diff_mismatch["buffer"] == "out"
    assert res.diff_mismatch["index"] == 7


@pytest.mark.toolchain
def test_verify_opt_catches_needle_bug_via_formal_lean_equiv_proof():
    """Passes all concrete edge/random tests in Tier 2, then Lean SAT refutes it in Tier 3!"""
    res = opt_mod.verify_opt(
        BASE_ADD,
        CAND_NEEDLE_BUG,
        kernel="vec_add",
        grid=4,
        threadgroup=4,
        buffers=["a=4:uint32", "b=4:uint32", "out=4:uint32"],
        mode="strict",
        samples=4,
        timeout=30,
    )
    assert res.verdict == "reject", res.to_dict()
    assert res.exit_code == 1
    assert res.diff_mismatch is None
    assert "equiv_refuted" in res.reasons
    assert res.equiv is not None and res.equiv["status"] == "refuted"
    assert any("REFUTED" in line for line in res.feedback)


@pytest.mark.toolchain
def test_verify_opt_fast_mode_skip_prove_and_precision_lint():
    res_fast = opt_mod.verify_opt(
        BASE_ADD,
        CAND_ADD_VALID,
        kernel="vec_add",
        grid=8,
        threadgroup=8,
        buffers=["a=8:int32", "b=8:int32", "out=8:int32"],
        mode="fast",
        skip_prove=True,
    )
    assert res_fast.verdict == "unverified"
    assert res_fast.accepted is False
    assert res_fast.exit_code == 3
    assert res_fast.reasons == ["equiv_not_proved"]

    res_prec = opt_mod.verify_opt(
        BASE_SUM_F32,
        CAND_NARROW_LOOP,
        kernel="sum_f32",
        grid=4,
        threadgroup=4,
        buffers=["x=4:float32", "out=4:float32", "n=1:uint32:4"],
        mode="fast",
        skip_prove=True,
        reject_precision_risk=True,
    )
    assert res_prec.lint.get("precision_leads"), res_prec.lint
    assert res_prec.verdict == "reject"
    assert "precision_risk" in res_prec.reasons


@pytest.mark.toolchain
def test_cli_verify_opt_and_mcp_verify_opt(tmp_path: Path):
    base_p = tmp_path / "base.metal"
    cand_p = tmp_path / "cand.metal"
    base_p.write_text(BASE_ADD)
    cand_p.write_text(CAND_ADD_VALID)

    # CLI end-to-end
    proc = subprocess.run(
        [
            sys.executable, "-m", "airlean", "verify-opt",
            str(base_p), str(cand_p),
            "--kernel", "vec_add",
            "--grid", "4",
            "--threadgroup", "4",
            "--buf", "a=4:uint32",
            "--buf", "b=4:uint32",
            "--buf", "out=4:uint32",
            "--json", "-",
        ],
        capture_output=True,
        text=True,
        timeout=60,
    )
    assert proc.returncode == 0, proc.stdout + proc.stderr
    doc = json.loads(proc.stdout)
    assert doc["schema"] == "airlean-verify-opt"
    assert doc["verdict"] == "accept" and doc["accepted"] is True
    assert doc["assurance_badge"] in ("[OK]", "[SCOPED]")
    assert isinstance(doc["provenance"]["baseline_sha256"], str) and len(doc["provenance"]["baseline_sha256"]) == 64
    assert isinstance(doc["provenance"]["spec_sha256"], str) and len(doc["provenance"]["spec_sha256"]) == 64


# ---------------------------------------------------------------------------
# Items #2 & #6: Lean OptGate disclosed gaps, badges, spec pinning, bounded-error, report-bound
# ---------------------------------------------------------------------------

def test_lean_opt_gate_badges_gaps_assumptions_and_spec_pinning():
    # Clean strict bit-exact without fast-math -> [OK], untainted, empty gaps
    r_ok = lean_verdict.decide("opt-gate", {
        "op": "opt_gate",
        "compile_ok": True,
        "strong_safety": 0,
        "diff_mismatch": False,
        "equiv_status": "proved",
        "equiv_tier": "bit_exact",
        "strict": True,
        "fast_math": False,
        "baseline_sha256": "a" * 64,
        "candidate_sha256": "b" * 64,
        "spec_sha256": "c" * 64,
    })
    assert r_ok["verdict"] == "accept"
    assert r_ok["assurance_badge"] == "[OK]"
    assert r_ok["tainted"] is False
    assert r_ok["disclosed_gaps"] == []
    assert "A-LLVM14" in r_ok["assumptions"] and "A-PROVE-DISJOINT-BUFS" in r_ok["assumptions"]
    assert r_ok["digests"] == {"baseline_sha256": "a" * 64, "candidate_sha256": "b" * 64, "spec_sha256": "c" * 64}

    # Spec digest mismatch unconditionally rejects with spec_digest_mismatch + [FAIL]
    r_pin = lean_verdict.decide("opt-gate", {
        "op": "opt_gate",
        "compile_ok": True,
        "strong_safety": 0,
        "equiv_status": "proved",
        "strict": True,
        "spec_sha256_mismatch": True,
    })
    assert r_pin["verdict"] == "reject" and r_pin["exit_code"] == 1
    assert "spec_digest_mismatch" in r_pin["reasons"]
    assert r_pin["assurance_badge"] == "[FAIL]"

    # Bounded-error disallowed by default
    r_be_deny = lean_verdict.decide("opt-gate", {
        "op": "opt_gate",
        "compile_ok": True,
        "strong_safety": 0,
        "equiv_status": "proved",
        "equiv_tier": "bounded_error",
        "allow_bounded_error": False,
        "strict": True,
    })
    assert r_be_deny["verdict"] == "reject" and "equiv_tier_disallowed" in r_be_deny["reasons"]
    assert r_be_deny["assurance_badge"] == "[FAIL]"

    # Bounded-error explicitly allowed -> accepted with [SCOPED] and disclosed gap
    r_be_ok = lean_verdict.decide("opt-gate", {
        "op": "opt_gate",
        "compile_ok": True,
        "strong_safety": 0,
        "equiv_status": "proved",
        "equiv_tier": "bounded_error",
        "allow_bounded_error": True,
        "fast_math": True,
        "uncompared_count": 1,
        "strict": True,
    })
    assert r_be_ok["verdict"] == "accept"
    assert r_be_ok["assurance_badge"] == "[SCOPED]"
    assert r_be_ok["tainted"] is False
    assert {"equiv-tier:bounded-error", "fast-math", "uncompared-buffers"} <= set(r_be_ok["disclosed_gaps"])

    # Warning badge when precision_leads or suspect_safety > 0 on clean accept
    r_warn = lean_verdict.decide("opt-gate", {
        "op": "opt_gate",
        "compile_ok": True,
        "strong_safety": 0,
        "suspect_safety": 1,
        "equiv_status": "proved",
        "strict": True,
    })
    assert r_warn["verdict"] == "accept"
    assert r_warn["assurance_badge"] == "[WARN]"
    assert "suspect-ignored" in r_warn["disclosed_gaps"]

    # Tainted badge when allow_noop / skip_prove / fast mode
    r_taint = lean_verdict.decide("opt-gate", {
        "op": "opt_gate",
        "compile_ok": True,
        "strong_safety": 0,
        "equiv_status": "proved",
        "strict": True,
        "allow_noop": True,
    })
    assert r_taint["verdict"] == "accept"
    assert r_taint["tainted"] is True
    assert r_taint["assurance_badge"] == "[TAINTED]"
    assert "allow-noop" in r_taint["disclosed_gaps"]


def test_verify_opt_cli_parser_accepts_new_flags():
    p = cli_parser.build_parser()
    args = p.parse_args([
        "verify-opt", "base.metal", "cand.metal",
        "--kernel", "k", "--grid", "8", "--threadgroup", "8",
        "--buf", "x=8:float32", "--buf", "out=8:float32",
        "--equiv-tier", "bounded-error",
        "--spec-sha256", "0" * 64,
        "--report-bound",
        "--atol", "1e-3", "--rtol", "1e-2",
    ])
    assert args.equiv_tier == "bounded-error"
    assert args.spec_sha256 == "0" * 64
    assert args.report_bound is True
    assert args.atol == 1e-3 and args.rtol == 1e-2


def test_verify_opt_spec_sha256_pinning_fails_closed_before_tiers(monkeypatch, tmp_path: Path):
    """Mismatched `--spec-sha256` or `AIRLEAN_OPT_SPEC_SHA256` must fail closed before Tiers 1-3."""
    spec_text = "kernel vec_add\ngrid 4\nthreadgroup 4\nbuffer 0 a u32[4]\nbuffer 1 out u32[4]\n"
    spec_file = tmp_path / "pinned.spec"
    spec_file.write_text(spec_text)
    actual_sha = hashlib.sha256(spec_text.encode("utf-8")).hexdigest()

    seen_gate_reqs: list[dict] = []

    def fake_decide(what, req):
        assert what == "opt-gate"
        seen_gate_reqs.append(req)
        return {
            "verdict": "reject",
            "accepted": False,
            "exit_code": 1,
            "reasons": ["spec_digest_mismatch"],
            "tainted": False,
            "disclosed_gaps": [],
            "assumptions": ["A-LLVM14"],
            "assurance_badge": "[FAIL]",
            "decider": "verdictcheck:opt_gate",
        }

    def fail_if_called(*_a, **_kw):
        raise AssertionError("compile/Tier 1-3 must NOT run when explicit spec_sha256 mismatches!")

    monkeypatch.setattr(lean_verdict, "decide", fake_decide)
    monkeypatch.setattr(opt_mod, "_compile_to_ll", fail_if_called)
    monkeypatch.setattr(opt_mod, "_eval_with_memory", fail_if_called)

    # Via explicit spec_sha256 arg
    res = opt_mod.verify_opt(
        BASE_ADD,
        CAND_ADD_VALID,
        kernel="vec_add",
        grid=4,
        threadgroup=4,
        buffers=["a=4:uint32", "b=4:uint32", "out=4:uint32"],
        spec=spec_file,
        spec_sha256="f" * 64,
    )
    assert res.verdict == "reject" and res.exit_code == 1
    assert res.reasons == ["spec_digest_mismatch"]
    assert res.assurance_badge == "[FAIL]"
    assert res.provenance["spec_sha256"] == actual_sha
    assert res.provenance["expected_spec_sha256"] == "f" * 64
    assert len(res.provenance["baseline_sha256"]) == 64
    assert len(res.provenance["candidate_sha256"]) == 64
    assert seen_gate_reqs[-1]["spec_sha256_mismatch"] is True

    # Via AIRLEAN_OPT_SPEC_SHA256 env var
    monkeypatch.setenv("AIRLEAN_OPT_SPEC_SHA256", "0" * 64)
    res_env = opt_mod.verify_opt(
        BASE_ADD,
        CAND_ADD_VALID,
        kernel="vec_add",
        grid=4,
        threadgroup=4,
        buffers=["a=4:uint32", "b=4:uint32", "out=4:uint32"],
        spec=spec_file,
    )
    assert res_env.verdict == "reject" and res_env.reasons == ["spec_digest_mismatch"]
    assert seen_gate_reqs[-1]["spec_sha256_mismatch"] is True


def test_float_bound_tracker_and_bounded_error_spec_generation():
    import numpy as np

    specs = [
        opt_mod.BufferSpec(name="x", slot=0, count=4, dtype="float32", fill="", read_only=True),
        opt_mod.BufferSpec(name="out", slot=1, count=4, dtype="float32", fill="", read_only=False),
    ]
    base_arr = np.array([1.0, 2.0, 4.0, -8.0], dtype=np.float32)
    cand_arr = np.array([1.0, 2.25, 4.0, -8.0], dtype=np.float32)  # exact diff = 1/4, rel = 1/8

    tracker = opt_mod._FloatBoundTracker()
    tracker.update(
        specs,
        {1: base_arr.tobytes()},
        {1: cand_arr.tobytes()},
        uncompared=set(),
        case_name="primary:user",
    )
    eb = tracker.to_dict()
    assert eb is not None
    assert eb["proved"] is False
    assert eb["bound"] == 0.25 and eb["max_abs"] == 0.25
    assert eb["bound_exact"] == "1/4"
    assert eb["max_rel"] == 0.125 and eb["max_rel_exact"] == "1/8"
    assert eb["worst_buffer"] == "out" and eb["worst_index"] == 1

    # Bounded-error spec carries equiv-tier + atol/rtol metadata
    spec_text = opt_mod.generate_equiv_spec(
        "f_kern", (4, 1, 1), (4, 1, 1), specs, equiv_tier="bounded-error", atol=1e-4, rtol=1e-3
    )
    assert "equiv-tier bounded-error" in spec_text
    assert "atol=0.0001" in spec_text and "rtol=0.001" in spec_text


BASE_FMA = """
#include <metal_stdlib>
using namespace metal;

kernel void fma_k(
    device const float* a [[buffer(0)]],
    device const float* b [[buffer(1)]],
    device float* out [[buffer(2)]],
    uint gid [[thread_position_in_grid]])
{
    out[gid] = (a[gid] * b[gid]) + 1.0f;
}
"""

CAND_FMA_SLIGHT = """
#include <metal_stdlib>
using namespace metal;

kernel void fma_k(
    device const float* a [[buffer(0)]],
    device const float* b [[buffer(1)]],
    device float* out [[buffer(2)]],
    uint gid [[thread_position_in_grid]])
{
    out[gid] = (a[gid] * b[gid]) + 1.0001f;
}
"""


@pytest.mark.toolchain
def test_verify_opt_bounded_error_report_bound_and_early_provenance():
    # Early Tier 0 compile failure still populates provenance digests
    res_err = opt_mod.verify_opt(
        BASE_ADD,
        CAND_COMPILE_ERR,
        kernel="vec_add",
        grid=4,
        threadgroup=4,
        buffers=["a=4:uint32", "b=4:uint32", "out=4:uint32"],
    )
    assert res_err.verdict == "reject"
    assert res_err.assurance_badge == "[FAIL]"
    assert len(res_err.provenance["baseline_sha256"]) == 64
    assert len(res_err.provenance["candidate_sha256"]) == 64
    assert len(res_err.provenance["baseline_air_sha256"]) == 64
    assert res_err.provenance["candidate_air_sha256"] is None

    # Bounded-error + --report-bound in fast/skip-prove mode reports exact unproved bound + disclosed gaps
    res_be = opt_mod.verify_opt(
        BASE_FMA,
        CAND_FMA_SLIGHT,
        kernel="fma_k",
        grid=4,
        threadgroup=4,
        buffers=["a=4:float32", "b=4:float32", "out=4:float32"],
        mode="fast",
        equiv_tier="bounded-error",
        atol=1e-3,
        rtol=1e-3,
        skip_prove=True,
        report_bound=True,
    )
    assert res_be.verdict == "unverified" and res_be.exit_code == 3
    assert res_be.tainted is True
    assert res_be.assurance_badge == "[TAINTED]"
    assert "equiv-tier:bounded-error" in res_be.disclosed_gaps
    assert res_be.error_bound is not None
    assert res_be.error_bound["proved"] is False
    assert res_be.error_bound["max_abs"] > 0.0
    assert "/" in res_be.error_bound["bound_exact"]
    assert res_be.provenance["spec_sha256"] is not None

    # Matching --spec-sha256 succeeds on valid kernel (strict, --no-fast-math -> [OK])
    res_first = opt_mod.verify_opt(
        BASE_ADD,
        CAND_ADD_VALID,
        kernel="vec_add",
        grid=4,
        threadgroup=4,
        buffers=["a=4:uint32", "b=4:uint32", "out=4:uint32"],
        fast_math=False,
        mode="strict",
        timeout=30,
    )
    assert res_first.verdict == "accept"
    assert res_first.assurance_badge == "[OK]"
    assert res_first.tainted is False
    assert res_first.disclosed_gaps == []

    spec_digest = res_first.provenance["spec_sha256"]
    assert isinstance(spec_digest, str) and len(spec_digest) == 64

    res_pinned_ok = opt_mod.verify_opt(
        BASE_ADD,
        CAND_ADD_VALID,
        kernel="vec_add",
        grid=4,
        threadgroup=4,
        buffers=["a=4:uint32", "b=4:uint32", "out=4:uint32"],
        fast_math=False,
        mode="strict",
        spec_sha256=spec_digest,
        timeout=30,
    )
    assert res_pinned_ok.verdict == "accept" and res_pinned_ok.assurance_badge == "[OK]"

    res_pinned_bad = opt_mod.verify_opt(
        BASE_ADD,
        CAND_ADD_VALID,
        kernel="vec_add",
        grid=4,
        threadgroup=4,
        buffers=["a=4:uint32", "b=4:uint32", "out=4:uint32"],
        fast_math=False,
        mode="strict",
        spec_sha256="0" * 64,
        timeout=30,
    )
    assert res_pinned_bad.verdict == "reject"
    assert "spec_digest_mismatch" in res_pinned_bad.reasons
    assert res_pinned_bad.assurance_badge == "[FAIL]"
