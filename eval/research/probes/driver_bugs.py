"""Mesa KosmicKrisp Metal driver / MSL compiler workaround probes.

Each probe ports a compute-relevant Metal bug tracked in Mesa's
``docs/drivers/kosmickrisp/workarounds.rst`` and checks whether it reproduces on the
current host (both directly on the GPU and via AIRLean's ``--diffexec`` Stage D comparison
against the Lean evaluator):

1. ``KK_WORKAROUND_18`` (barrier_stale_read): stale device read after a memory barrier /
   device fence in message passing (reported on macOS 26.x, fixed in macOS 27).
2. ``KK_WORKAROUND_19`` (indirect_tg_spill): register spill to threadgroup memory under
   ``dispatchThreadgroupsWithIndirectBuffer:`` / ``dispatchThreadsWithIndirectBuffer:``
   reading back zeros past the first few bytes (FB25516856; reported on M1/M2).
3. ``KK_WORKAROUND_15`` (volatile_coherent): miscompilation of ``device volatile coherent``
   accesses vs ``device volatile`` (reported on macOS 27.0 beta 26A5353q).
4. ``KK_WORKAROUND_14`` (nan_zero_fold): folding ``NaN * 0.0`` to ``0.0`` and
   ``0.0 < abs(NaN)`` to ``true`` under relaxed math / safe math (reported on macOS 26.5 / 27.0b1).
5. ``KK_WORKAROUND_9`` (loop_break_reorder): reordering the sole ``break`` branch of a loop
   so ``simd_ballot(true)`` inside ``if (simd_is_first()) { ... break; }`` observes all lanes
   (``0xFFFFFFFF``) instead of a single lane (reported on macOS 26.4.1).
"""
from __future__ import annotations

import sys
import tempfile
from pathlib import Path

import numpy as np

from eval.research.harness import gpu

# --------------------------------------------------------------------------- KK_WORKAROUND_18
SRC_KK18 = r"""
#include <metal_stdlib>
using namespace metal;

// Message passing across threadgroups using release/acquire atomic + device fence.
// Pair p: tg 2*p writes payload[p] = 0xCAFEBABEu, device fence, release-stores flag[p] = 1;
// tg 2*p+1 spins on acquire-load flag[p] (bounded), device fence, reads payload[p].
kernel void kk18_barrier_stale_read(
    device uint* payload [[buffer(0)]],
    device atomic_uint* flag [[buffer(1)]],
    device uint* out [[buffer(2)]],
    uint tg [[threadgroup_position_in_grid]],
    uint lid [[thread_position_in_threadgroup]]) {
  if (lid != 0) return;
  uint p = tg >> 1;
  if ((tg & 1u) == 0u) {
    payload[p] = 0xCAFEBABEu + p;
    atomic_thread_fence(mem_flags::mem_device, memory_order_seq_cst, thread_scope_device);
    atomic_store_explicit(&flag[p], 1u, memory_order_relaxed);
  } else {
    uint seen = 0u;
    for (uint s = 0; s < 100000u; ++s) {
      if (atomic_load_explicit(&flag[p], memory_order_relaxed) != 0u) {
        seen = 1u;
        break;
      }
    }
    atomic_thread_fence(mem_flags::mem_device, memory_order_seq_cst, thread_scope_device);
    threadgroup_barrier(mem_flags::mem_device);
    uint v = payload[p];
    // out[p]: 0 = did not observe flag, 1 = observed fresh payload, 2 = STALE READ after barrier
    if (!seen) out[p] = 0u;
    else out[p] = (v == (0xCAFEBABEu + p)) ? 1u : 2u;
  }
}
"""


def kk18_barrier_stale_read(pairs: int = 256, runs: int = 20) -> dict:
    g = gpu()
    stale = 0
    fresh = 0
    timed_out = 0
    for _ in range(runs):
        r = g.run(
            SRC_KK18,
            "kk18_barrier_stale_read",
            (pairs * 2, 1, 1),
            (1, 1, 1),
            [np.zeros(pairs, np.uint32), np.zeros(pairs, np.uint32), np.zeros(pairs, np.uint32)],
            kind="threadgroups",
        )
        if not r.ok:
            return {"status": r.status, "error": r.error, "reproduced": False}
        out = r.bufs[2]
        stale += int(np.sum(out == 2))
        fresh += int(np.sum(out == 1))
        timed_out += int(np.sum(out == 0))
    return {
        "workaround": "KK_WORKAROUND_18",
        "runs": runs,
        "pairs": pairs,
        "fresh": fresh,
        "stale": stale,
        "not_observed": timed_out,
        "reproduced": stale > 0,
    }


# --------------------------------------------------------------------------- KK_WORKAROUND_19
SRC_KK19 = r"""
#include <metal_stdlib>
using namespace metal;

// High register pressure kernel to force spilling; dispatched indirectly via
// dispatchThreadgroupsWithIndirectBuffer:.
kernel void kk19_indirect_spill(
    device const uint* inp [[buffer(0)]],
    device uint* out [[buffer(1)]],
    uint tid [[thread_position_in_grid]]) {
  uint a[48];
  uint base = inp[tid & 63u] + tid * 17u + 1u;
  for (uint i = 0; i < 48u; ++i) {
    a[i] = (base + i * 0x9e3779b9u) ^ ((base << (i & 7u)) | 1u);
  }
  uint acc = 0u;
  for (uint r = 0; r < 4u; ++r) {
    for (uint i = 0; i < 48u; ++i) {
      uint j = (i + r * 7u + (inp[i & 15u] & 3u)) % 48u;
      a[i] ^= (a[j] * 1664525u + 1013904223u);
    }
  }
  for (uint i = 0; i < 48u; ++i) {
    acc ^= a[i];
  }
  out[tid] = acc;
}
"""


def kk19_indirect_tg_spill(n_threads: int = 512, tg_size: int = 256) -> dict:
    g = gpu()
    M = g.M
    inp = np.arange(1, 65, dtype=np.uint32) * np.uint32(2654435761)
    # Direct dispatch reference.
    ref = g.run(
        SRC_KK19, "kk19_indirect_spill",
        (n_threads // tg_size, 1, 1), (tg_size, 1, 1),
        [inp, np.zeros(n_threads, np.uint32)],
        kind="threadgroups",
    )
    if not ref.ok:
        return {"workaround": "KK_WORKAROUND_19", "status": ref.status, "error": ref.error, "reproduced": False}

    # Indirect dispatch via dispatchThreadgroupsWithIndirectBuffer:indirectBufferOffset:threadsPerThreadgroup:
    p = g.pso(SRC_KK19, "kk19_indirect_spill")
    b_in = g.buffer(inp)
    b_out = g.buffer(np.zeros(n_threads, np.uint32))
    ind = g.buffer(np.array([n_threads // tg_size, 1, 1], dtype=np.uint32))
    cb = g.q.commandBuffer()
    enc = cb.computeCommandEncoder()
    enc.setComputePipelineState_(p)
    enc.setBuffer_offset_atIndex_(b_in, 0, 0)
    enc.setBuffer_offset_atIndex_(b_out, 0, 1)
    enc.dispatchThreadgroupsWithIndirectBuffer_indirectBufferOffset_threadsPerThreadgroup_(
        ind, 0, M.MTLSizeMake(tg_size, 1, 1)
    )
    enc.endEncoding()
    cb.commit()
    cb.waitUntilCompleted()
    err = cb.error()
    if cb.status() != M.MTLCommandBufferStatusCompleted or err is not None:
        return {
            "workaround": "KK_WORKAROUND_19",
            "status": "gpu_error",
            "error": str(err) if err is not None else f"command buffer status={cb.status()}",
            "reproduced": False,
        }
    got = g.read(b_out, np.uint32, n_threads)
    mismatches = int(np.sum(got != ref.bufs[1]))
    zeros = int(np.sum(got == 0))
    return {
        "workaround": "KK_WORKAROUND_19",
        "threads": n_threads,
        "tg_size": tg_size,
        "mismatches_vs_direct": mismatches,
        "zero_outputs": zeros,
        "reproduced": mismatches > 0,
    }


# --------------------------------------------------------------------------- KK_WORKAROUND_15
SRC_KK15_VC = r"""
#include <metal_stdlib>
using namespace metal;

kernel void kk15_volatile_coherent(
    device volatile coherent(device) uint4* inp [[buffer(0)]],
    device uint4* out [[buffer(1)]],
    uint tid [[thread_position_in_grid]]) {
  uint4 v = inp[tid];
  out[tid] = uint4(v.x ^ 0x11111111u, v.y ^ 0x22222222u, v.z ^ 0x33333333u, v.w ^ 0x44444444u);
}
"""

SRC_KK15_VO = r"""
#include <metal_stdlib>
using namespace metal;

kernel void kk15_volatile_only(
    device volatile uint4* inp [[buffer(0)]],
    device uint4* out [[buffer(1)]],
    uint tid [[thread_position_in_grid]]) {
  uint4 v = inp[tid];
  out[tid] = uint4(v.x ^ 0x11111111u, v.y ^ 0x22222222u, v.z ^ 0x33333333u, v.w ^ 0x44444444u);
}
"""


def kk15_volatile_coherent(n: int = 16) -> dict:
    g = gpu()
    inp = np.arange(1, n * 4 + 1, dtype=np.uint32) * np.uint32(0x01010101)
    r_vc = g.run(SRC_KK15_VC, "kk15_volatile_coherent", (n,), (min(n, 32),), [inp, np.zeros_like(inp)])
    r_vo = g.run(SRC_KK15_VO, "kk15_volatile_only", (n,), (min(n, 32),), [inp, np.zeros_like(inp)])
    if not r_vc.ok or not r_vo.ok:
        return {
            "workaround": "KK_WORKAROUND_15",
            "vc_status": r_vc.status,
            "vc_error": r_vc.error[:300],
            "vo_status": r_vo.status,
            "vo_error": r_vo.error[:300],
            "reproduced": r_vc.status != "ok" and r_vo.status == "ok",
        }
    mask = np.tile(np.array([0x11111111, 0x22222222, 0x33333333, 0x44444444], dtype=np.uint32), n)
    expect = inp ^ mask
    mismatches_vc = int(np.sum(r_vc.bufs[1] != expect))
    mismatches_vo = int(np.sum(r_vo.bufs[1] != expect))
    return {
        "workaround": "KK_WORKAROUND_15",
        "mismatches_volatile_coherent": mismatches_vc,
        "mismatches_volatile_only": mismatches_vo,
        "reproduced": mismatches_vc > 0,
    }


# --------------------------------------------------------------------------- KK_WORKAROUND_14
SRC_KK14_SAFE = r"""
#include <metal_stdlib>
using namespace metal;

kernel void kk14_nan_zero(
    device const float* inp [[buffer(0)]],
    device uint* out [[buffer(1)]],
    uint tid [[thread_position_in_grid]]) {
  float x = inp[tid];
  float m = x * 0.0f;
  uint cmp = (0.0f < abs(x)) ? 1u : 0u;
  out[tid * 2 + 0] = as_type<uint>(m);
  out[tid * 2 + 1] = cmp;
}
"""

SRC_KK14_RELAXED = r"""
#include <metal_stdlib>
using namespace metal;

kernel void kk14_nan_zero_relaxed(
    device const float* inp [[buffer(0)]],
    device uint* out [[buffer(1)]],
    uint tid [[thread_position_in_grid]]) {
  #pragma clang fp reassociate(on)
  float x = inp[tid];
  float m = x * 0.0f;
  uint cmp = (0.0f < abs(x)) ? 1u : 0u;
  out[tid * 2 + 0] = as_type<uint>(m);
  out[tid * 2 + 1] = cmp;
}
"""


def _run_with_math_mode(g, src: str, kernel: str, inp: np.ndarray, mode: int):
    M = g.M
    o = M.MTLCompileOptions.new()
    o.setMathMode_(mode)
    o.setLanguageVersion_((3 << 16) | 2)
    lib, err = g.dev.newLibraryWithSource_options_error_(src, o, None)
    if lib is None:
        return None, str(err)
    fn = lib.newFunctionWithName_(kernel)
    p, err = g.dev.newComputePipelineStateWithFunction_error_(fn, None)
    if p is None:
        return None, str(err)
    b_in = g.buffer(inp)
    b_out = g.buffer(np.zeros(len(inp) * 2, np.uint32))
    cb = g.q.commandBuffer()
    enc = cb.computeCommandEncoder()
    enc.setComputePipelineState_(p)
    enc.setBuffer_offset_atIndex_(b_in, 0, 0)
    enc.setBuffer_offset_atIndex_(b_out, 0, 1)
    enc.dispatchThreads_threadsPerThreadgroup_(M.MTLSizeMake(len(inp), 1, 1), M.MTLSizeMake(len(inp), 1, 1))
    enc.endEncoding()
    cb.commit()
    cb.waitUntilCompleted()
    err = cb.error()
    if cb.status() != M.MTLCommandBufferStatusCompleted or err is not None:
        msg = str(err) if err is not None else f"command buffer status={cb.status()}"
        return None, f"gpu_error: {msg}"
    return g.read(b_out, np.uint32, len(inp) * 2), ""


def kk14_nan_zero_fold() -> dict:
    g = gpu()
    M = g.M
    # [qNaN, -qNaN, +Inf, -Inf, 1.0, 0.0]
    inp = np.array([np.nan, -np.nan, np.inf, -np.inf, 1.0, 0.0], dtype=np.float32)
    out = {}
    modes = [
        ("safe", M.MTLMathModeSafe),
        ("fast_math", M.MTLMathModeFast),
    ]
    if hasattr(M, "MTLMathModeRelaxed"):
        modes.append(("relaxed", M.MTLMathModeRelaxed))
    for label, mode in modes:
        res, err = _run_with_math_mode(g, SRC_KK14_SAFE, "kk14_nan_zero", inp, mode)
        if res is None:
            status = "gpu_error" if err.startswith("gpu_error:") else "compile_error"
            out[label] = {"status": status, "error": err[:200]}
            continue
        nan_mul_bits = hex(int(res[0]))
        nan_cmp = int(res[1])
        # IEEE requires NaN * 0.0 = NaN (exp=0xFF, frac!=0) and (0.0 < abs(NaN)) == 0.
        mul_is_nan = ((int(res[0]) & 0x7F800000) == 0x7F800000) and ((int(res[0]) & 0x007FFFFF) != 0)
        out[label] = {
            "nan_mul_0_bits": nan_mul_bits,
            "nan_mul_0_is_nan": mul_is_nan,
            "zero_lt_abs_nan": nan_cmp,
            "folded": (not mul_is_nan) or (nan_cmp != 0),
        }
    return {
        "workaround": "KK_WORKAROUND_14",
        "modes": out,
        "reproduced_safe": bool(out.get("safe", {}).get("folded", False)),
        "reproduced_relaxed": bool(out.get("relaxed", {}).get("folded", False)),
        "reproduced_fast_math": bool(out.get("fast_math", {}).get("folded", False)),
        "reproduced": bool(out.get("safe", {}).get("folded", False) or out.get("relaxed", {}).get("folded", False)),
    }


# --------------------------------------------------------------------------- KK_WORKAROUND_9
SRC_KK9 = r"""
#include <metal_stdlib>
using namespace metal;

// Sole break branch inside a loop using simd_is_first() + simd_ballot(true).
// Expected: only one bit set per iteration (popcount == 1), total 32 iterations.
// KK_WORKAROUND_9 bug: Metal reorders ballot past loop reconvergence, yielding 0xFFFFFFFF.
kernel void kk9_loop_break_reorder(
    device uint* ballots [[buffer(0)]],
    device uint* counts [[buffer(1)]],
    uint lane [[thread_index_in_simdgroup]],
    uint lid [[thread_position_in_threadgroup]]) {
  uint my_ballot = 0u;
  uint iter = 0u;
  while (iter < 64u) {
    if (simd_is_first()) {
      counts[lid] = iter + 1u;
      my_ballot = uint(simd_vote::vote_t(simd_ballot(true)));
      break;
    }
    iter++;
  }
  ballots[lid] = my_ballot;
}
"""


def kk9_loop_break_reorder() -> dict:
    g = gpu()
    r = g.run(
        SRC_KK9,
        "kk9_loop_break_reorder",
        (32,),
        (32,),
        [np.zeros(32, np.uint32), np.zeros(32, np.uint32)],
    )
    if not r.ok:
        return {"workaround": "KK_WORKAROUND_9", "status": r.status, "error": r.error, "reproduced": False}
    ballots = [int(x) for x in r.bufs[0]]
    # Each lane i should break on iteration i+1 with ballot == (1 << i), popcount == 1.
    full_mask_lanes = sum(1 for b in ballots if b == 0xFFFFFFFF)
    single_bit_lanes = sum(1 for i, b in enumerate(ballots) if b == (1 << i))
    return {
        "workaround": "KK_WORKAROUND_9",
        "ballots_hex": [hex(b) for b in ballots[:8]],
        "single_bit_lanes": single_bit_lanes,
        "full_mask_lanes": full_mask_lanes,
        "reproduced": full_mask_lanes > 0 or single_bit_lanes != 32,
    }


def diffexec_audit() -> dict:
    """Run the single-dispatch deterministic probes through AIRLean's ``--diffexec`` Stage D."""
    from airlean import analyze, record

    cases = [
        ("kk15_volatile_coherent",
         "from eval.research.probes.driver_bugs import kk15_volatile_coherent; kk15_volatile_coherent()"),
        ("kk14_nan_zero_safe",
         "import numpy as np; from eval.research.harness import gpu; "
         "from eval.research.probes.driver_bugs import SRC_KK14_SAFE, _run_with_math_mode; "
         "g = gpu(); inp = np.array([np.nan, -np.nan, np.inf, -np.inf, 1.0, 0.0], np.float32); "
         "_run_with_math_mode(g, SRC_KK14_SAFE, 'kk14_nan_zero', inp, g.M.MTLMathModeSafe)"),
        ("kk9_loop_break_reorder",
         "from eval.research.probes.driver_bugs import kk9_loop_break_reorder; kk9_loop_break_reorder()"),
        ("kk19_indirect_tg_spill",
         "from eval.research.probes.driver_bugs import kk19_indirect_tg_spill; kk19_indirect_tg_spill(64, 32)"),
    ]
    if hasattr(gpu().M, "MTLMathModeRelaxed"):
        cases.insert(
            2,
            ("kk14_nan_zero_relaxed",
             "import numpy as np; from eval.research.harness import gpu; "
             "from eval.research.probes.driver_bugs import SRC_KK14_SAFE, _run_with_math_mode; "
             "g = gpu(); inp = np.array([np.nan, -np.nan, np.inf, -np.inf, 1.0, 0.0], np.float32); "
             "_run_with_math_mode(g, SRC_KK14_SAFE, 'kk14_nan_zero', inp, g.M.MTLMathModeRelaxed)"),
        )
    summary = {}
    with tempfile.TemporaryDirectory(prefix="airlean-kk-") as td:
        tmp = Path(td)
        for name, code in cases:
            rec = tmp / f"{name}.jsonl"
            ds = record.record([sys.executable, "-c", code], rec)
            opts = analyze.Options(diffexec=True, sem_time_limit=10.0, diffexec_time_limit=10.0, workers=2)
            res = analyze.run_pipeline(ds, rec, opts)
            bugs = [
                {"tier": f.tier, "kind": f.kind, "kernel": f.kernel, "rule": (f.details or {}).get("rule", "")}
                for f in res.findings
                if f.tier in ("confirmed", "definite")
            ]
            summary[name] = {
                "dispatches": len(ds),
                "confirmed_or_definite": bugs,
                "clean": len(bugs) == 0,
            }
    return summary


def run_all() -> dict:
    return {
        "kk18_barrier_stale_read": kk18_barrier_stale_read(),
        "kk19_indirect_tg_spill": kk19_indirect_tg_spill(),
        "kk15_volatile_coherent": kk15_volatile_coherent(),
        "kk14_nan_zero_fold": kk14_nan_zero_fold(),
        "kk9_loop_break_reorder": kk9_loop_break_reorder(),
    }


if __name__ == "__main__":
    import json
    print(json.dumps(run_all(), indent=2))
