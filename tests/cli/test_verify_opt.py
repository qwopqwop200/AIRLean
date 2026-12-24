"""End-to-end tests for `airlean verify-opt`, Lean `OptGate` (`opt_gate`/`opt_lint`), and MCP `verify_opt`."""
from __future__ import annotations

import json
import subprocess
import sys
from pathlib import Path

import pytest

from airlean.checks import opt as opt_mod
from airlean.cli import mcp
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

    # MCP tool end-to-end (inline source strings, zero files needed)
    resp = mcp.handle_message({
        "jsonrpc": "2.0",
        "id": 99,
        "method": "tools/call",
        "params": {
            "name": "verify_opt",
            "arguments": {
                "baseline": BASE_ADD,
                "candidate": CAND_SKIPPED_TAIL,
                "kernel": "vec_add",
                "grid": 8,
                "threadgroup": 8,
                "buffers": ["a=8:int32", "b=8:int32", "out=8:int32"],
            },
        },
    })
    assert resp is not None
    assert resp["result"]["isError"] is False
    payload = resp["result"]["structuredContent"]
    assert payload["verdict"] == "reject"
    assert "diff_mismatch" in payload["reasons"]
