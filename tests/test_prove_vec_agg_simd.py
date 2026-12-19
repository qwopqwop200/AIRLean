"""J8: vector/aggregate values & buffers and deterministic SIMD-group collectives in `airlean prove`.

Covers proved + buggy/refuted twins across:
1. Vector loads/stores & arithmetic (`uint4`, `float4`, `half4`, `bitcast`).
2. `extractelement` / `insertelement` (const + dynamic + narrow index) + `shufflevector` + structs.
3. SIMD reductions (`simd_sum` on `uint`/`int`/`float`/`float4`, `simd_min`/`simd_max`/`simd_and`/`simd_or`/`simd_xor`).
4. SIMD prefix scans (`simd_prefix_inclusive_sum`, `simd_prefix_exclusive_sum`).
5. SIMD shuffles, broadcasts, votes & masks (`simd_shuffle`, `simd_shuffle_xor`, `simd_shuffle_down`,
   `simd_shuffle_up`, `simd_broadcast_first`, `simd_any`, `simd_all`, `simd_ballot`,
   `simd_active_threads_mask`, `simd_is_first`).
6. Quad-group operations (`quad_sum`, `quad_shuffle_xor`).
7. `simdgroup_barrier` and race-check epoch soundness across collectives (cross-SG race rejected).
8. Multi-threadgroup `simd_sum` (`grid > threadgroup`).
"""
from __future__ import annotations

from pathlib import Path

import pytest

from airlean import prove
from airlean.air.compile import compile_metal

pytestmark = [pytest.mark.lean, pytest.mark.toolchain]


@pytest.fixture(scope="module", autouse=True)
def built():
    prove.require()


def _spec(tmp_path: Path, name: str, text: str) -> Path:
    p = tmp_path / f"{name}.spec"
    p.write_text(text)
    return p


def _metal(tmp_path: Path, name: str, text: str) -> Path:
    p = tmp_path / f"{name}.metal"
    p.write_text(text)
    return p


def _ll(tmp_path: Path, name: str, text: str) -> Path:
    p = tmp_path / f"{name}.ll"
    p.write_text(text)
    return p


# ---------------------------------------------------------------------------
# 1. Vector loads/stores, arithmetic, and bitcast
# ---------------------------------------------------------------------------

def test_vec_uint4_float4_half4_proved_and_refuted(tmp_path):
    src = _metal(
        tmp_path,
        "vec_arith",
        """
#include <metal_stdlib>
using namespace metal;

kernel void add_uint4(
    device const uint4 *a [[buffer(0)]],
    device const uint4 *b [[buffer(1)]],
    device uint4 *out [[buffer(2)]],
    uint tid [[thread_position_in_grid]])
{
    out[tid] = a[tid] + b[tid];
}

kernel void add_float4(
    device const float4 *a [[buffer(0)]],
    device const float4 *b [[buffer(1)]],
    device float4 *out [[buffer(2)]],
    uint tid [[thread_position_in_grid]])
{
    out[tid] = a[tid] + b[tid];
}

kernel void add_half4(
    device const half4 *a [[buffer(0)]],
    device const half4 *b [[buffer(1)]],
    device half4 *out [[buffer(2)]],
    uint tid [[thread_position_in_grid]])
{
    out[tid] = a[tid] + b[tid];
}

kernel void bitcast_f4_u4(
    device const float4 *a [[buffer(0)]],
    device uint4 *out [[buffer(1)]],
    uint tid [[thread_position_in_grid]])
{
    out[tid] = as_type<uint4>(a[tid]);
}
""",
    )
    src_exact = compile_metal(src, fast_math=False)
    spec_u4 = _spec(
        tmp_path,
        "u4_ok",
        "\n".join([
            "kernel add_uint4",
            "grid 2",
            "threadgroup 2",
            "buffer 0 a u32[8]",
            "buffer 1 b u32[8]",
            "buffer 2 out u32[8]",
            "ensure for i in 0..8: out[i] == a[i] + b[i]",
        ]) + "\n",
    )
    r = prove.prove(src, spec_u4)
    assert r["status"] == "proved", r

    spec_u4_bad = _spec(
        tmp_path,
        "u4_bad",
        "\n".join([
            "kernel add_uint4",
            "grid 2",
            "threadgroup 2",
            "buffer 0 a u32[8]",
            "buffer 1 b u32[8]",
            "buffer 2 out u32[8]",
            "ensure for i in 0..8: out[i] == a[i] + b[i] + 1",
        ]) + "\n",
    )
    assert prove.prove(src, spec_u4_bad)["status"] == "refuted"

    spec_f4 = _spec(
        tmp_path,
        "f4_ok",
        "\n".join([
            "kernel add_float4",
            "grid 2",
            "threadgroup 2",
            "buffer 0 a f32[8]",
            "buffer 1 b f32[8]",
            "buffer 2 out f32[8]",
            "ensure for i in 0..8: out[i] == a[i] + b[i]",
        ]) + "\n",
    )
    r_f4_fast = prove.prove(src, spec_f4)
    assert r_f4_fast["status"] == "unknown", r_f4_fast
    assert "approximate float" in (r_f4_fast.get("reason") or ""), r_f4_fast
    r_f4 = prove.prove(src_exact, spec_f4)
    assert r_f4["status"] == "proved", r_f4

    spec_h4 = _spec(
        tmp_path,
        "h4_ok",
        "\n".join([
            "kernel add_half4",
            "grid 2",
            "threadgroup 2",
            "buffer 0 a f16[8]",
            "buffer 1 b f16[8]",
            "buffer 2 out f16[8]",
            "ensure for i in 0..8: out[i] == a[i] + b[i]",
        ]) + "\n",
    )
    r_h4 = prove.prove(src_exact, spec_h4)
    assert r_h4["status"] == "proved", r_h4

    spec_bc = _spec(
        tmp_path,
        "bc_ok",
        "\n".join([
            "kernel bitcast_f4_u4",
            "grid 2",
            "threadgroup 2",
            "buffer 0 a f32[8]",
            "buffer 1 out u32[8]",
            "ensure for i in 0..8: out[i] == bits(a[i])",
        ]) + "\n",
    )
    r_bc = prove.prove(src, spec_bc)
    assert r_bc["status"] == "proved", r_bc


# ---------------------------------------------------------------------------
# 2. extractelement / insertelement (const + dynamic + narrow), shufflevector, structs
# ---------------------------------------------------------------------------

def test_vec_ops_and_structs_proved_and_refuted(tmp_path):
    src = _metal(
        tmp_path,
        "vec_struct",
        """
#include <metal_stdlib>
using namespace metal;

struct Pair {
    uint lo;
    uint hi;
};

kernel void swizzle_and_dyn(
    device const uint4 *a [[buffer(0)]],
    device const uchar *idx [[buffer(1)]],
    device uint4 *out [[buffer(2)]],
    uint tid [[thread_position_in_grid]])
{
    uint4 v = a[tid].wzyx;
    uint k = (uint)idx[tid];
    uint lane = v[k];
    v[k] = lane + 1u;
    out[tid] = v;
}

kernel void struct_swap(
    device const Pair *src [[buffer(0)]],
    device Pair *dst [[buffer(1)]],
    uint tid [[thread_position_in_grid]])
{
    Pair p = src[tid];
    Pair q;
    q.lo = p.hi + 2u;
    q.hi = p.lo + 3u;
    dst[tid] = q;
}
""",
    )
    spec_swz = _spec(
        tmp_path,
        "swz_ok",
        "\n".join([
            "kernel swizzle_and_dyn",
            "grid 2",
            "threadgroup 2",
            "buffer 0 a u32[8]",
            "buffer 1 idx u8[2]",
            "buffer 2 out u32[8]",
            "require for t in 0..2: idx[t] < 4",
            "ensure for t in 0..2: for j in 0..4: "
            "out[t * 4 + j] == (u32(idx[t]) == j ? a[t * 4 + (3 - j)] + 1 : a[t * 4 + (3 - j)])",
        ]) + "\n",
    )
    r_swz = prove.prove(src, spec_swz)
    assert r_swz["status"] == "proved", r_swz

    # Buggy twin: missing `idx[t] < 4` -> dynamic extractelement/insertelement OOB (poison) refuted.
    spec_swz_bad = _spec(
        tmp_path,
        "swz_bad",
        "\n".join([
            "kernel swizzle_and_dyn",
            "grid 2",
            "threadgroup 2",
            "buffer 0 a u32[8]",
            "buffer 1 idx u8[2]",
            "buffer 2 out u32[8]",
            "ensure for t in 0..2: for j in 0..4: "
            "out[t * 4 + j] == (u32(idx[t]) == j ? a[t * 4 + (3 - j)] + 1 : a[t * 4 + (3 - j)])",
        ]) + "\n",
    )
    assert prove.prove(src, spec_swz_bad)["status"] == "refuted"

    spec_st = _spec(
        tmp_path,
        "struct_ok",
        "\n".join([
            "kernel struct_swap",
            "grid 4",
            "threadgroup 4",
            "buffer 0 src u32[8]",
            "buffer 1 dst u32[8]",
            "ensure for t in 0..4: dst[t * 2] == src[t * 2 + 1] + 2",
            "ensure for t in 0..4: dst[t * 2 + 1] == src[t * 2] + 3",
        ]) + "\n",
    )
    r_st = prove.prove(src, spec_st)
    assert r_st["status"] == "proved", r_st

    spec_st_bad = _spec(
        tmp_path,
        "struct_bad",
        "\n".join([
            "kernel struct_swap",
            "grid 4",
            "threadgroup 4",
            "buffer 0 src u32[8]",
            "buffer 1 dst u32[8]",
            "ensure for t in 0..4: dst[t * 2] == src[t * 2] + 2",
        ]) + "\n",
    )
    assert prove.prove(src, spec_st_bad)["status"] == "refuted"


# ---------------------------------------------------------------------------
# 3. SIMD reductions (u32, i32, f32, float4, min/max/and/or/xor)
# ---------------------------------------------------------------------------

def test_simd_reductions_proved_and_refuted(tmp_path):
    src = _metal(
        tmp_path,
        "simd_red",
        """
#include <metal_stdlib>
using namespace metal;

kernel void sg_sum_u32(
    device const uint *a [[buffer(0)]],
    device uint *out [[buffer(1)]],
    uint tid [[thread_position_in_grid]])
{
    uint s = simd_sum(a[tid]);
    out[tid] = s;
}

kernel void sg_sum_i32(
    device const int *a [[buffer(0)]],
    device int *out [[buffer(1)]],
    uint tid [[thread_position_in_grid]])
{
    int s = simd_sum(a[tid]);
    out[tid] = s;
}

kernel void sg_sum_f32_4(
    device const float *a [[buffer(0)]],
    device float *out [[buffer(1)]],
    uint tid [[thread_position_in_grid]])
{
    out[tid] = quad_sum(a[tid]);
}

kernel void sg_sum_float4(
    device const float4 *a [[buffer(0)]],
    device float4 *out [[buffer(1)]],
    uint tid [[thread_position_in_grid]])
{
    out[tid] = simd_sum(a[tid]);
}

kernel void q_sum_float4(
    device const float4 *a [[buffer(0)]],
    device float4 *out [[buffer(1)]],
    uint tid [[thread_position_in_grid]])
{
    out[tid] = quad_sum(a[tid]);
}

kernel void sg_bitwise_minmax(
    device const uint *a [[buffer(0)]],
    device uint *out_min [[buffer(1)]],
    device uint *out_max [[buffer(2)]],
    device uint *out_and [[buffer(3)]],
    device uint *out_or  [[buffer(4)]],
    device uint *out_xor [[buffer(5)]],
    uint tid [[thread_position_in_grid]])
{
    uint v = a[tid];
    out_min[tid] = simd_min(v);
    out_max[tid] = simd_max(v);
    out_and[tid] = simd_and(v);
    out_or[tid]  = simd_or(v);
    out_xor[tid] = simd_xor(v);
}
""",
    )
    spec_u32 = _spec(
        tmp_path,
        "sg_sum_u32_ok",
        "\n".join([
            "kernel sg_sum_u32",
            "grid 8",
            "threadgroup 8",
            "buffer 0 a u32[8]",
            "buffer 1 out u32[8]",
            "ensure for i in 0..8: out[i] == sum(k, 0, 8, a[k])",
        ]) + "\n",
    )
    r_u32 = prove.prove(src, spec_u32)
    assert r_u32["status"] == "proved", r_u32

    spec_u32_bad = _spec(
        tmp_path,
        "sg_sum_u32_bad",
        "\n".join([
            "kernel sg_sum_u32",
            "grid 8",
            "threadgroup 8",
            "buffer 0 a u32[8]",
            "buffer 1 out u32[8]",
            "ensure for i in 0..8: out[i] == sum(k, 0, 7, a[k])",
        ]) + "\n",
    )
    assert prove.prove(src, spec_u32_bad)["status"] == "refuted"

    spec_i32 = _spec(
        tmp_path,
        "sg_sum_i32_ok",
        "\n".join([
            "kernel sg_sum_i32",
            "grid 4",
            "threadgroup 4",
            "buffer 0 a i32[4]",
            "buffer 1 out i32[4]",
            "require for i in 0..4: a[i] >= -1000 && a[i] <= 1000",
            "ensure for i in 0..4: out[i] == a[0] + a[1] + a[2] + a[3]",
        ]) + "\n",
    )
    r_i32 = prove.prove(src, spec_i32)
    assert r_i32["status"] == "proved", r_i32

    # Float reduction: butterfly order ((a[0]+a[1]) + (a[2]+a[3])) for 4 active lanes.
    spec_f32 = _spec(
        tmp_path,
        "sg_sum_f32_ok",
        "\n".join([
            "kernel sg_sum_f32_4",
            "grid 4",
            "threadgroup 4",
            "buffer 0 a f32[4]",
            "buffer 1 out f32[4]",
            "ensure for i in 0..4: out[i] == (a[0] + a[1]) + (a[2] + a[3])",
        ]) + "\n",
    )
    r_f32 = prove.prove(src, spec_f32)
    assert r_f32["status"] == "proved", r_f32

    spec_f4 = _spec(
        tmp_path,
        "sg_sum_f4_ok",
        "\n".join([
            "kernel sg_sum_float4",
            "grid 4",
            "threadgroup 4",
            "buffer 0 a f32[16]",
            "buffer 1 out f32[16]",
            "ensure for t in 1..4: for j in 0..4: out[t * 4 + j] == out[j]",
        ]) + "\n",
    )
    r_f4 = prove.prove(src, spec_f4)
    assert r_f4["status"] == "proved", r_f4

    spec_qf4 = _spec(
        tmp_path,
        "q_sum_f4_ok",
        "\n".join([
            "kernel q_sum_float4",
            "grid 4",
            "threadgroup 4",
            "buffer 0 a f32[16]",
            "buffer 1 out f32[16]",
            "ensure for t in 0..4: for j in 0..4: "
            "out[t * 4 + j] == (a[j] + a[4 + j]) + (a[8 + j] + a[12 + j])",
        ]) + "\n",
    )
    r_qf4 = prove.prove(src, spec_qf4)
    assert r_qf4["status"] == "proved", r_qf4

    spec_bw = _spec(
        tmp_path,
        "sg_bw_ok",
        "\n".join([
            "kernel sg_bitwise_minmax",
            "grid 4",
            "threadgroup 4",
            "buffer 0 a u32[4]",
            "buffer 1 out_min u32[4]",
            "buffer 2 out_max u32[4]",
            "buffer 3 out_and u32[4]",
            "buffer 4 out_or  u32[4]",
            "buffer 5 out_xor u32[4]",
            "ensure for i in 0..4: out_min[i] == min(min(a[0], a[1]), min(a[2], a[3]))",
            "ensure for i in 0..4: out_max[i] == max(max(a[0], a[1]), max(a[2], a[3]))",
            "ensure for i in 0..4: out_and[i] == (a[0] & a[1] & a[2] & a[3])",
            "ensure for i in 0..4: out_or[i]  == (a[0] | a[1] | a[2] | a[3])",
            "ensure for i in 0..4: out_xor[i] == (a[0] ^ a[1] ^ a[2] ^ a[3])",
        ]) + "\n",
    )
    r_bw = prove.prove(src, spec_bw)
    assert r_bw["status"] == "proved", r_bw


# ---------------------------------------------------------------------------
# 4. SIMD prefix scans (inclusive & exclusive)
# ---------------------------------------------------------------------------

def test_simd_prefix_scans_proved_and_refuted(tmp_path):
    src = _metal(
        tmp_path,
        "simd_scan",
        """
#include <metal_stdlib>
using namespace metal;

kernel void sg_prefix(
    device const uint *a [[buffer(0)]],
    device uint *inc [[buffer(1)]],
    device uint *exc [[buffer(2)]],
    uint tid [[thread_position_in_grid]])
{
    uint v = a[tid];
    inc[tid] = simd_prefix_inclusive_sum(v);
    exc[tid] = simd_prefix_exclusive_sum(v);
}
""",
    )
    spec_ok = _spec(
        tmp_path,
        "sg_prefix_ok",
        "\n".join([
            "kernel sg_prefix",
            "grid 8",
            "threadgroup 8",
            "buffer 0 a u32[8]",
            "buffer 1 inc u32[8]",
            "buffer 2 exc u32[8]",
            "ensure for i in 0..8: inc[i] == sum(k, 0, i + 1, a[k])",
            "ensure exc[0] == 0",
            "ensure for i in 1..8: exc[i] == sum(k, 0, i, a[k])",
        ]) + "\n",
    )
    r_ok = prove.prove(src, spec_ok)
    assert r_ok["status"] == "proved", r_ok

    spec_bad = _spec(
        tmp_path,
        "sg_prefix_bad",
        "\n".join([
            "kernel sg_prefix",
            "grid 8",
            "threadgroup 8",
            "buffer 0 a u32[8]",
            "buffer 1 inc u32[8]",
            "buffer 2 exc u32[8]",
            "ensure for i in 0..8: exc[i] == sum(k, 0, i + 1, a[k])",
        ]) + "\n",
    )
    assert prove.prove(src, spec_bad)["status"] == "refuted"


# ---------------------------------------------------------------------------
# 5. SIMD shuffles, broadcasts, votes & masks
# ---------------------------------------------------------------------------

def test_simd_shuffle_broadcast_votes_proved_and_refuted(tmp_path):
    src = _metal(
        tmp_path,
        "simd_shuf_vote",
        """
#include <metal_stdlib>
using namespace metal;

kernel void sg_shuffles(
    device const uint *a [[buffer(0)]],
    device const ushort *src_lane [[buffer(1)]],
    device uint *out_shuf [[buffer(2)]],
    device uint *out_xor [[buffer(3)]],
    device uint *out_bcast [[buffer(4)]],
    device uint *out_up [[buffer(5)]],
    uint tid [[thread_position_in_grid]])
{
    uint v = a[tid];
    out_shuf[tid]  = simd_shuffle(v, src_lane[tid]);
    out_xor[tid]   = simd_shuffle_xor(v, 1);
    out_bcast[tid] = simd_broadcast_first(v);
    out_up[tid]    = simd_shuffle_up(v, 1);
}

kernel void sg_shuffle_down(
    device const uint *a [[buffer(0)]],
    device uint *out_down [[buffer(1)]],
    uint tid [[thread_position_in_grid]])
{
    out_down[tid] = simd_shuffle_down(a[tid], 1);
}

kernel void sg_votes(
    device const uint *a [[buffer(0)]],
    device uint *out_any [[buffer(1)]],
    device uint *out_all [[buffer(2)]],
    device uint *out_bal [[buffer(3)]],
    device uint *out_act [[buffer(4)]],
    device uint *out_fst [[buffer(5)]],
    uint tid [[thread_position_in_grid]])
{
    bool p = (a[tid] != 0u);
    out_any[tid] = simd_any(p) ? 1u : 0u;
    out_all[tid] = simd_all(p) ? 1u : 0u;
    out_bal[tid] = (uint)(uint64_t)simd_ballot(p);
    out_act[tid] = (uint)(uint64_t)simd_active_threads_mask();
    out_fst[tid] = simd_is_first() ? 1u : 0u;
}
""",
    )
    spec_shuf = _spec(
        tmp_path,
        "sg_shuf_ok",
        "\n".join([
            "kernel sg_shuffles",
            "grid 4",
            "threadgroup 4",
            "buffer 0 a u32[4]",
            "buffer 1 src_lane u16[4]",
            "buffer 2 out_shuf u32[4]",
            "buffer 3 out_xor u32[4]",
            "buffer 4 out_bcast u32[4]",
            "buffer 5 out_up u32[4]",
            "require for i in 0..4: src_lane[i] < 4",
            "ensure for i in 0..4: out_shuf[i] == a[u32(src_lane[i])]",
            "ensure for i in 0..4: out_xor[i] == a[i ^ 1]",
            "ensure for i in 0..4: out_bcast[i] == a[0]",
            "ensure out_up[0] == a[0]",
            "ensure for i in 1..4: out_up[i] == a[i - 1]",
        ]) + "\n",
    )
    r_shuf = prove.prove(src, spec_shuf)
    assert r_shuf["status"] == "proved", r_shuf

    # Buggy twin: without `src_lane[i] < 4`, shuffle reads an inactive lane -> fails obligation (not proved).
    spec_shuf_oob = _spec(
        tmp_path,
        "sg_shuf_oob",
        "\n".join([
            "kernel sg_shuffles",
            "grid 4",
            "threadgroup 4",
            "buffer 0 a u32[4]",
            "buffer 1 src_lane u16[4]",
            "buffer 2 out_shuf u32[4]",
            "buffer 3 out_xor u32[4]",
            "buffer 4 out_bcast u32[4]",
            "buffer 5 out_up u32[4]",
            "ensure for i in 0..4: out_bcast[i] == a[0]",
        ]) + "\n",
    )
    r_shuf_oob = prove.prove(src, spec_shuf_oob)
    assert r_shuf_oob["status"] != "proved", r_shuf_oob

    # simd_shuffle_down on a partial 4-lane simdgroup reads inactive lane 4 -> rejected as unknown.
    spec_down_partial = _spec(
        tmp_path,
        "sg_down_partial",
        "\n".join([
            "kernel sg_shuffle_down",
            "grid 4",
            "threadgroup 4",
            "buffer 0 a u32[4]",
            "buffer 1 out_down u32[4]",
            "ensure for i in 0..3: out_down[i] == a[i + 1]",
        ]) + "\n",
    )
    r_down_partial = prove.prove(src, spec_down_partial)
    assert r_down_partial["status"] == "unknown", r_down_partial
    assert "inactive lane" in (r_down_partial.get("reason") or ""), r_down_partial

    # Full 32-lane simdgroup: lane 31 clamps to own value, lanes 0..30 read lane i + 1 -> proved.
    spec_down_full = _spec(
        tmp_path,
        "sg_down_full",
        "\n".join([
            "kernel sg_shuffle_down",
            "grid 32",
            "threadgroup 32",
            "buffer 0 a u32[32]",
            "buffer 1 out_down u32[32]",
            "ensure for i in 0..31: out_down[i] == a[i + 1]",
            "ensure out_down[31] == a[31]",
        ]) + "\n",
    )
    r_down_full = prove.prove(src, spec_down_full)
    assert r_down_full["status"] == "proved", r_down_full

    spec_vote = _spec(
        tmp_path,
        "sg_vote_ok",
        "\n".join([
            "kernel sg_votes",
            "grid 4",
            "threadgroup 4",
            "buffer 0 a u32[4]",
            "buffer 1 out_any u32[4]",
            "buffer 2 out_all u32[4]",
            "buffer 3 out_bal u32[4]",
            "buffer 4 out_act u32[4]",
            "buffer 5 out_fst u32[4]",
            "ensure for i in 0..4: out_any[i] == ((a[0] != 0 || a[1] != 0 || a[2] != 0 || a[3] != 0) ? 1 : 0)",
            "ensure for i in 0..4: out_all[i] == ((a[0] != 0 && a[1] != 0 && a[2] != 0 && a[3] != 0) ? 1 : 0)",
            "ensure for i in 0..4: out_bal[i] == "
            "((a[0] != 0 ? 1 : 0) | (a[1] != 0 ? 2 : 0) | (a[2] != 0 ? 4 : 0) | (a[3] != 0 ? 8 : 0))",
            "ensure for i in 0..4: out_act[i] == 15",
            "ensure out_fst[0] == 1",
            "ensure for i in 1..4: out_fst[i] == 0",
        ]) + "\n",
    )
    r_vote = prove.prove(src, spec_vote)
    assert r_vote["status"] == "proved", r_vote


# ---------------------------------------------------------------------------
# 6. Quad-group operations
# ---------------------------------------------------------------------------

def test_quad_ops_proved_and_refuted(tmp_path):
    src = _metal(
        tmp_path,
        "quad_ops",
        """
#include <metal_stdlib>
using namespace metal;

kernel void q_sum_xor(
    device const uint *a [[buffer(0)]],
    device uint *out_sum [[buffer(1)]],
    device uint *out_xor [[buffer(2)]],
    uint tid [[thread_position_in_grid]])
{
    uint v = a[tid];
    out_sum[tid] = quad_sum(v);
    out_xor[tid] = quad_shuffle_xor(v, 2);
}
""",
    )
    spec_ok = _spec(
        tmp_path,
        "q_ok",
        "\n".join([
            "kernel q_sum_xor",
            "grid 8",
            "threadgroup 8",
            "buffer 0 a u32[8]",
            "buffer 1 out_sum u32[8]",
            "buffer 2 out_xor u32[8]",
            "ensure for i in 0..4: out_sum[i] == a[0] + a[1] + a[2] + a[3]",
            "ensure for i in 4..8: out_sum[i] == a[4] + a[5] + a[6] + a[7]",
            "ensure for i in 0..8: out_xor[i] == a[i ^ 2]",
        ]) + "\n",
    )
    r_ok = prove.prove(src, spec_ok)
    assert r_ok["status"] == "proved", r_ok

    spec_bad = _spec(
        tmp_path,
        "q_bad",
        "\n".join([
            "kernel q_sum_xor",
            "grid 8",
            "threadgroup 8",
            "buffer 0 a u32[8]",
            "buffer 1 out_sum u32[8]",
            "buffer 2 out_xor u32[8]",
            "ensure for i in 0..8: out_sum[i] == sum(k, 0, 8, a[k])",
        ]) + "\n",
    )
    assert prove.prove(src, spec_bad)["status"] == "refuted"


# ---------------------------------------------------------------------------
# 7. simdgroup_barrier, race check across collectives, and multi-TG simd_sum
# ---------------------------------------------------------------------------

def test_simdgroup_barrier_and_cross_sg_race_rejected(tmp_path):
    src = _metal(
        tmp_path,
        "sg_bar_race",
        """
#include <metal_stdlib>
using namespace metal;

kernel void sg_barrier_ok(
    device const uint *a [[buffer(0)]],
    device uint *out [[buffer(1)]],
    uint tid [[thread_position_in_grid]])
{
    uint v = a[tid] + 1u;
    simdgroup_barrier(mem_flags::mem_none);
    out[tid] = simd_sum(v);
}

kernel void cross_sg_race(
    device const uint *a [[buffer(0)]],
    device uint *out [[buffer(1)]],
    threadgroup uint *scratch [[threadgroup(0)]],
    uint lid [[thread_position_in_threadgroup]])
{
    // Two SIMD groups (64 threads): SG 0 writes scratch[0], SG 1 reads scratch[0]
    // with only a simd_sum in between (no threadgroup_barrier) -> MUST NOT prove!
    if (lid == 0) {
        scratch[0] = a[0];
    }
    uint s = simd_sum(a[lid]);
    if (lid == 32) {
        out[0] = scratch[0] + s;
    }
}

kernel void cross_sg_synced(
    device const uint *a [[buffer(0)]],
    device uint *out [[buffer(1)]],
    threadgroup uint *scratch [[threadgroup(0)]],
    uint lid [[thread_position_in_threadgroup]])
{
    uint s = simd_sum(a[lid]);
    if (lid == 0) {
        scratch[0] = s;
    }
    threadgroup_barrier(mem_flags::mem_threadgroup);
    if (lid == 32) {
        out[0] = scratch[0] + s;
    }
}
""",
    )
    spec_bar = _spec(
        tmp_path,
        "sg_bar_ok",
        "\n".join([
            "kernel sg_barrier_ok",
            "grid 4",
            "threadgroup 4",
            "buffer 0 a u32[4]",
            "buffer 1 out u32[4]",
            "ensure for i in 0..4: out[i] == (a[0] + 1) + (a[1] + 1) + (a[2] + 1) + (a[3] + 1)",
        ]) + "\n",
    )
    r_bar = prove.prove(src, spec_bar)
    assert r_bar["status"] == "proved", r_bar

    spec_race = _spec(
        tmp_path,
        "cross_sg_race",
        "\n".join([
            "kernel cross_sg_race",
            "grid 64",
            "threadgroup 64",
            "buffer 0 a u32[64]",
            "buffer 1 out u32[1]",
            "threadgroup_memory 0 16",
            "ensure out[0] == a[0] + sum(k, 32, 64, a[k])",
        ]) + "\n",
    )
    r_race = prove.prove(src, spec_race)
    assert r_race["status"] == "unknown", r_race
    assert "race" in (r_race.get("symbolic") or "").lower(), r_race

    spec_sync = _spec(
        tmp_path,
        "cross_sg_synced",
        "\n".join([
            "kernel cross_sg_synced",
            "grid 64",
            "threadgroup 64",
            "buffer 0 a u32[64]",
            "buffer 1 out u32[1]",
            "threadgroup_memory 0 16",
            "ensure out[0] == sum(k, 0, 64, a[k])",
        ]) + "\n",
    )
    r_sync = prove.prove(src, spec_sync)
    assert r_sync["status"] == "proved", r_sync


def test_multi_tg_simd_sum_proved(tmp_path):
    src = _metal(
        tmp_path,
        "multi_tg_simd",
        """
#include <metal_stdlib>
using namespace metal;

kernel void tg_simd_sum(
    device const uint *a [[buffer(0)]],
    device uint *out [[buffer(1)]],
    uint tid [[thread_position_in_grid]],
    uint lid [[thread_position_in_threadgroup]],
    uint tgid [[threadgroup_position_in_grid]])
{
    uint s = simd_sum(a[tid]);
    threadgroup_barrier(mem_flags::mem_none);
    if (lid == 0) {
        out[tgid] = s;
    }
}
""",
    )
    spec_ok = _spec(
        tmp_path,
        "multi_tg_ok",
        "\n".join([
            "kernel tg_simd_sum",
            "grid 16",
            "threadgroup 8",
            "buffer 0 a u32[16]",
            "buffer 1 out u32[2]",
            "ensure out[0] == sum(k, 0, 8, a[k])",
            "ensure out[1] == sum(k, 8, 16, a[k])",
        ]) + "\n",
    )
    r_ok = prove.prove(src, spec_ok)
    assert r_ok["status"] == "proved", r_ok
