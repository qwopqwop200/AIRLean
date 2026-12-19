"""M4 Pro hardware probes for unverified REGISTRY facts and core intrinsics (G12):
- DOT_FMA_CHAIN: dot() of float2/3/4 and half2/3/4 as forward FMA chain with fp32 FTZ
- NEXTAFTER_BITS: nextafter() bit-step, no denormal flush, NaN payload & tie rules
- madsat(0): back-end anomaly for constant-zero multiplicand in 16/32-bit mad_sat
- int / 0: non-trapping signed/unsigned division and remainder by zero
- simdgroup_matrix: 8x8 MAC forward FMA chain and signed origin addressing
- simdgroup_barrier: intra-SIMD-group threadgroup/device memory visibility & exited-lane safety
"""
from __future__ import annotations

import ctypes
import ctypes.util
import struct

import numpy as np

from eval.research.harness import gpu

INTR_SRC = r"""
#include <metal_stdlib>
using namespace metal;

kernel void dot_f32_4(device const float4* a [[buffer(0)]],
                      device const float4* b [[buffer(1)]],
                      device uint* out [[buffer(2)]],
                      uint i [[thread_position_in_grid]]) {
  out[i] = as_type<uint>(dot(a[i], b[i]));
}

kernel void dot_f32_2(device const float2* a [[buffer(0)]],
                      device const float2* b [[buffer(1)]],
                      device uint* out [[buffer(2)]],
                      uint i [[thread_position_in_grid]]) {
  out[i] = as_type<uint>(dot(a[i], b[i]));
}

kernel void dot_f16_4(device const half4* a [[buffer(0)]],
                      device const half4* b [[buffer(1)]],
                      device ushort* out [[buffer(2)]],
                      uint i [[thread_position_in_grid]]) {
  out[i] = as_type<ushort>(dot(a[i], b[i]));
}

kernel void nextafter_f32(device const uint* x [[buffer(0)]],
                          device const uint* y [[buffer(1)]],
                          device uint* out [[buffer(2)]],
                          uint i [[thread_position_in_grid]]) {
  out[i] = as_type<uint>(nextafter(as_type<float>(x[i]), as_type<float>(y[i])));
}

kernel void nextafter_f16(device const ushort* x [[buffer(0)]],
                          device const ushort* y [[buffer(1)]],
                          device ushort* out [[buffer(2)]],
                          uint i [[thread_position_in_grid]]) {
  out[i] = as_type<ushort>(nextafter(as_type<half>(x[i]), as_type<half>(y[i])));
}

kernel void madsat_probe(device const uint* in_u [[buffer(0)]],
                         device uint* out_u [[buffer(1)]],
                         device const ushort* in_s [[buffer(2)]],
                         device ushort* out_s [[buffer(3)]],
                         device const ulong* in_l [[buffer(4)]],
                         device ulong* out_l [[buffer(5)]],
                         uint i [[thread_position_in_grid]]) {
  if (i == 0) {
    uint z = in_u[0];    // runtime 0 loaded from buffer
    uint x = in_u[1];    // 7
    uint c = in_u[2];    // 5
    out_u[0] = madsat(0u, x, c);                      // literal 0 -> anomaly (0)
    out_u[1] = madsat(x, (x - x), c);                 // folded 0 -> anomaly (0)
    out_u[2] = madsat(z, x, c);                       // runtime loaded 0 -> ok (c)
    out_u[3] = as_type<uint>(madsat(0, int(x), int(c))); // signed int literal 0 -> anomaly (0)
    out_s[0] = madsat(ushort(0), in_s[1], in_s[2]);   // ushort literal 0 -> anomaly (0)
    out_s[1] = madsat(in_s[0], in_s[1], in_s[2]);     // ushort runtime 0 -> ok (c)
    out_l[0] = madsat(0ul, in_l[1], in_l[2]);         // ulong literal 0 -> ok (c)
  }
}

kernel void int_div_zero(device const int* si [[buffer(0)]],
                         device const int* sd [[buffer(1)]],
                         device int* sq [[buffer(2)]],
                         device int* sr [[buffer(3)]],
                         device const uint* ui [[buffer(4)]],
                         device const uint* ud [[buffer(5)]],
                         device uint* uq [[buffer(6)]],
                         device uint* ur [[buffer(7)]],
                         uint i [[thread_position_in_grid]]) {
  sq[i] = si[i] / sd[i];
  sr[i] = si[i] % sd[i];
  uq[i] = ui[i] / ud[i];
  ur[i] = ui[i] % ud[i];
}

kernel void sg_mat_mac_f32(device const float* a [[buffer(0)]],
                           device const float* b [[buffer(1)]],
                           device const float* c [[buffer(2)]],
                           device float* d [[buffer(3)]]) {
  simdgroup_float8x8 ma, mb, mc, md;
  simdgroup_load(ma, a, 8);
  simdgroup_load(mb, b, 8);
  simdgroup_load(mc, c, 8);
  simdgroup_multiply_accumulate(md, ma, mb, mc);
  simdgroup_store(md, d, 8);
}

kernel void sg_mat_neg_origin(device const float* base [[buffer(0)]],
                              device float* out [[buffer(1)]]) {
  simdgroup_float8x8 m;
  // Pointer starts at base + 16; origin (-2, 0) addresses base + 14..
  simdgroup_load(m, base + 16, 8, ulong2(ulong(-2L), 0ul));
  simdgroup_store(m, out, 8);
}

kernel void sg_barrier_probe(device uint* dev_scratch [[buffer(0)]],
                             device uint* results [[buffer(1)]],
                             uint lane [[thread_index_in_simdgroup]],
                             uint tid [[thread_position_in_grid]]) {
  threadgroup uint tg[32];
  uint ok_tg = 1u;
  uint ok_dev = 1u;
  for (uint iter = 0; iter < 64; iter++) {
    uint v = iter * 32u + lane + 1u;
    tg[lane] = v;
    simdgroup_barrier(mem_flags::mem_threadgroup);
    uint peer = (lane + 17u) & 31u;
    if (tg[peer] != iter * 32u + peer + 1u) ok_tg = 0u;
    simdgroup_barrier(mem_flags::mem_threadgroup);

    dev_scratch[lane] = v;
    simdgroup_barrier(mem_flags::mem_device);
    if (dev_scratch[peer] != iter * 32u + peer + 1u) ok_dev = 0u;
    simdgroup_barrier(mem_flags::mem_device);
  }
  // Exited-lane test: odd lanes return early, even lanes hit simdgroup_barrier (must not hang)
  if ((lane & 1u) == 1u) {
    results[lane] = (ok_tg << 1) | ok_dev;
    return;
  }
  tg[lane] = 0xCAFE0000u | lane;
  simdgroup_barrier(mem_flags::mem_threadgroup);
  uint even_peer = (lane + 2u) & 31u;
  uint ok_exit = (tg[even_peer] == (0xCAFE0000u | even_peer)) ? 1u : 0u;
  results[lane] = (ok_exit << 2) | (ok_tg << 1) | ok_dev;
}
"""


def _libm():
    libm = ctypes.CDLL(ctypes.util.find_library("m"))
    libm.fmaf.argtypes = [ctypes.c_float, ctypes.c_float, ctypes.c_float]
    libm.fmaf.restype = ctypes.c_float
    return libm


def _f32_ftz(x: float) -> float:
    f = float(np.float32(x))
    if f != 0.0 and abs(f) < 2.0 ** -126:
        return -0.0 if np.signbit(np.float32(f)) else 0.0
    return f


def _f32_bits(x: float) -> int:
    return struct.unpack("<I", struct.pack("<f", np.float32(x)))[0]


def dot_fma_chain() -> dict:
    """Measure dot(float4, float4), dot(float2, float2) FTZ, and dot(half4, half4)."""
    g = gpu()
    libm = _libm()
    rng = np.random.default_rng(19)
    n = 1024
    a = (rng.standard_normal((n, 4)) * np.exp2(rng.integers(-6, 6, (n, 4)))).astype(np.float32)
    b = (rng.standard_normal((n, 4)) * np.exp2(rng.integers(-6, 6, (n, 4)))).astype(np.float32)
    # Asymmetric cancellation: forward cancels 1e4 + (-1e4) early leaving small lanes intact;
    # reverse adds small lanes into 1e4 first and loses precision.
    a[:, 0], b[:, 0] = 1e4, 1.0
    a[:, 1], b[:, 1] = -1e4, 1.0
    a[:, 2], b[:, 2] = 1e-4, 1.0
    a[:, 3], b[:, 3] = 1e-4, 1.0

    ref_fwd = np.zeros(n, dtype=np.uint32)
    ref_rev = np.zeros(n, dtype=np.uint32)
    for i in range(n):
        acc = _f32_ftz(float(np.float32(a[i, 0]) * np.float32(b[i, 0])))
        for k in (1, 2, 3):
            acc = _f32_ftz(libm.fmaf(float(a[i, k]), float(b[i, k]), acc))
        ref_fwd[i] = _f32_bits(acc)
        acc_r = _f32_ftz(float(np.float32(a[i, 3]) * np.float32(b[i, 3])))
        for k in (2, 1, 0):
            acc_r = _f32_ftz(libm.fmaf(float(a[i, k]), float(b[i, k]), acc_r))
        ref_rev[i] = _f32_bits(acc_r)

    r_safe = g.run(INTR_SRC, "dot_f32_4", (n,), (64,), [a, b, np.zeros(n, np.uint32)], fast=False)
    r_fast = g.run(INTR_SRC, "dot_f32_4", (n,), (64,), [a, b, np.zeros(n, np.uint32)], fast=True)
    # FTZ between steps: dot((2^-70, 2^-63), (2^-60, 2^-63)) == 2^-126
    a2 = np.array([[2.0 ** -70, 2.0 ** -63]], dtype=np.float32)
    b2 = np.array([[2.0 ** -60, 2.0 ** -63]], dtype=np.float32)
    r_ftz = g.run(INTR_SRC, "dot_f32_2", (1,), (1,), [a2, b2, np.zeros(1, np.uint32)], fast=False)

    # Half4 dot product: forward FMA chain in half
    ah = rng.standard_normal((n, 4)).astype(np.float16)
    bh = rng.standard_normal((n, 4)).astype(np.float16)
    r_h = g.run(INTR_SRC, "dot_f16_4", (n,), (64,), [ah, bh, np.zeros(n, np.uint16)], fast=False)
    ref_h = np.zeros(n, dtype=np.uint16)
    for i in range(n):
        acc_h = np.float16(float(ah[i, 0]) * float(bh[i, 0]))
        for k in (1, 2, 3):
            acc_h = np.float16(float(ah[i, k]) * float(bh[i, k]) + float(acc_h))
        ref_h[i] = acc_h.view(np.uint16)

    return {
        "f32_safe_matches_forward_fma_chain": bool(r_safe.ok and np.array_equal(r_safe.bufs[2], ref_fwd)),
        "f32_fast_matches_forward_fma_chain": bool(r_fast.ok and np.array_equal(r_fast.bufs[2], ref_fwd)),
        "f32_reverse_chain_differs": bool(r_safe.ok and not np.array_equal(r_safe.bufs[2], ref_rev)),
        "f32_step_ftz_exact_2m126": bool(r_ftz.ok and int(r_ftz.bufs[2][0]) == _f32_bits(2.0 ** -126)),
        "f16_matches_forward_fma_chain": bool(r_h.ok and np.array_equal(r_h.bufs[2], ref_h)),
    }


def nextafter_bits() -> dict:
    """Measure nextafter() bit-stepping, no FTZ flush, tie and NaN payload rules (fp32 & half)."""
    g = gpu()
    # (name, x_bits, y_bits, expected_bits)
    f32_cases = [
        ("pos0_to_1", 0x00000000, 0x3F800000, 0x00000001),       # smallest denormal, no flush
        ("neg0_to_pos0", 0x80000000, 0x00000000, 0x00000000),    # x == y -> y
        ("pos0_to_neg0", 0x00000000, 0x80000000, 0x80000000),    # x == y -> y
        ("min_denorm_to_0", 0x00000001, 0x00000000, 0x00000000),
        ("nan_y_kept", 0x3F800000, 0x7FC01234, 0x7FC01234),      # NaN y payload kept
        ("nan_x_kept", 0x7FC05678, 0x3F800000, 0x7FC05678),      # NaN x payload kept
        ("both_nan_y_wins", 0x7FC05678, 0x7FC01234, 0x7FC01234), # y wins over x
    ]
    xs = np.array([c[1] for c in f32_cases], dtype=np.uint32)
    ys = np.array([c[2] for c in f32_cases], dtype=np.uint32)
    r32 = g.run(INTR_SRC, "nextafter_f32", (len(f32_cases),), (len(f32_cases),),
                [xs, ys, np.zeros(len(f32_cases), np.uint32)])
    f32_out = {c[0]: (int(r32.bufs[2][i]) == c[3]) for i, c in enumerate(f32_cases)}

    f16_cases = [
        ("pos0_to_1", 0x0000, 0x3C00, 0x0001),
        ("neg0_to_pos0", 0x8000, 0x0000, 0x0000),
        ("pos0_to_neg0", 0x0000, 0x8000, 0x8000),
        ("nan_y_kept", 0x3C00, 0x7E12, 0x7E12),
        ("nan_x_kept", 0x7E34, 0x3C00, 0x7E34),
        ("both_nan_y_wins", 0x7E34, 0x7E12, 0x7E12),
    ]
    xh = np.array([c[1] for c in f16_cases], dtype=np.uint16)
    yh = np.array([c[2] for c in f16_cases], dtype=np.uint16)
    r16 = g.run(INTR_SRC, "nextafter_f16", (len(f16_cases),), (len(f16_cases),),
                [xh, yh, np.zeros(len(f16_cases), np.uint16)])
    f16_out = {c[0]: (int(r16.bufs[2][i]) == c[3]) for i, c in enumerate(f16_cases)}
    return {
        "f32_all_exact": all(f32_out.values()),
        "f16_all_exact": all(f16_out.values()),
        "f32_cases": f32_out,
        "f16_cases": f16_out,
    }


def madsat_zero() -> dict:
    """Measure the constant-zero multiplicand mad_sat back-end anomaly (docs/apple-gpu.md 4.15)."""
    g = gpu()
    r = g.run(INTR_SRC, "madsat_probe", (1,), (1,), [
        np.array([0, 7, 5], dtype=np.uint32), np.zeros(4, np.uint32),
        np.array([0, 7, 5], dtype=np.uint16), np.zeros(2, np.uint16),
        np.array([0, 7, 5], dtype=np.uint64), np.zeros(1, np.uint64),
    ])
    ou = [int(x) for x in r.bufs[1]]
    os_ = [int(x) for x in r.bufs[3]]
    ol = [int(x) for x in r.bufs[5]]
    return {
        "uint_literal_0_returns": ou[0],
        "uint_folded_0_returns": ou[1],
        "uint_runtime_0_returns": ou[2],
        "int_literal_0_returns": ou[3],
        "ushort_literal_0_returns": os_[0],
        "ushort_runtime_0_returns": os_[1],
        "ulong_literal_0_returns": ol[0],
        "reproduced": ou[0] == 0 and ou[1] == 0 and ou[2] == 5 and os_[0] == 0 and ol[0] == 5,
    }


def int_div_zero() -> dict:
    """Measure non-trapping integer division and remainder by zero (docs/apple-gpu.md 4.16)."""
    g = gpu()
    si = np.array([7, 0, -7, -2147483648], dtype=np.int32)
    sd = np.zeros(4, dtype=np.int32)
    ui = np.array([7, 0, 1, 0xFFFFFFFF], dtype=np.uint32)
    ud = np.zeros(4, dtype=np.uint32)
    r = g.run(INTR_SRC, "int_div_zero", (4,), (4,), [
        si, sd, np.zeros(4, np.int32), np.zeros(4, np.int32),
        ui, ud, np.zeros(4, np.uint32), np.zeros(4, np.uint32),
    ])
    sq = [int(x) for x in r.bufs[2]]
    sr = [int(x) for x in r.bufs[3]]
    uq = [int(x) for x in r.bufs[6]]
    ur = [int(x) for x in r.bufs[7]]
    return {
        "status": r.status,
        "sdiv_pos_0_neg_min": sq,
        "srem_equals_dividend": sr == [int(x) for x in si],
        "udiv_pos_0_1_max": [hex(x) for x in uq],
        "urem_equals_dividend": ur == [int(x) for x in ui],
        "matches_documented": (
            sq == [-1, 0, 1, 1]
            and sr == [int(x) for x in si]
            and uq == [0xFFFFFFFF, 0, 0xFFFFFFFF, 0xFFFFFFFF]
            and ur == [int(x) for x in ui]
        ),
    }


def simdgroup_matrix() -> dict:
    """Measure simdgroup_multiply_accumulate forward FMA chain and signed origin addressing (4.17)."""
    g = gpu()
    libm = _libm()
    rng = np.random.default_rng(23)
    A = (rng.standard_normal((8, 8)) * np.exp2(rng.integers(-4, 4, (8, 8)))).astype(np.float32)
    B = (rng.standard_normal((8, 8)) * np.exp2(rng.integers(-4, 4, (8, 8)))).astype(np.float32)
    C = rng.standard_normal((8, 8)).astype(np.float32)
    A[:, 0], B[0, :] = 1e3, 1.0
    A[:, 7], B[7, :] = -1e3, 1.0

    r = g.run(INTR_SRC, "sg_mat_mac_f32", (1,), (32,),
              [A, B, C, np.zeros((8, 8), np.float32)], kind="threadgroups")
    got = r.bufs[3].reshape(8, 8)
    fwd = np.zeros((8, 8), dtype=np.float32)
    rev = np.zeros((8, 8), dtype=np.float32)
    for i in range(8):
        for j in range(8):
            acc = _f32_ftz(float(C[i, j]))
            for k in range(8):
                acc = _f32_ftz(libm.fmaf(float(A[i, k]), float(B[k, j]), acc))
            fwd[i, j] = np.float32(acc)
            acc_r = _f32_ftz(float(C[i, j]))
            for k in range(7, -1, -1):
                acc_r = _f32_ftz(libm.fmaf(float(A[i, k]), float(B[k, j]), acc_r))
            rev[i, j] = np.float32(acc_r)

    base = np.arange(128, dtype=np.float32)
    r_neg = g.run(INTR_SRC, "sg_mat_neg_origin", (1,), (32,),
                  [base, np.zeros(64, np.float32)], kind="threadgroups")
    got_neg = r_neg.bufs[1].reshape(8, 8)
    want_neg = np.array([[float(16 + row * 8 + col - 2) for col in range(8)] for row in range(8)], dtype=np.float32)
    return {
        "mac_f32_matches_forward_fma_chain": bool(r.ok and np.array_equal(got.view(np.uint32), fwd.view(np.uint32))),
        "mac_f32_reverse_differs": bool(r.ok and not np.array_equal(got.view(np.uint32), rev.view(np.uint32))),
        "negative_origin_signed_exact": bool(r_neg.ok and np.array_equal(got_neg, want_neg)),
    }


def simdgroup_barrier() -> dict:
    """Measure simdgroup_barrier(mem_threadgroup/mem_device) visibility & exited-lane safety (1.4)."""
    g = gpu()
    r = g.run(INTR_SRC, "sg_barrier_probe", (32,), (32,),
              [np.zeros(32, np.uint32), np.zeros(32, np.uint32)])
    if not r.ok:
        return {"status": r.status, "error": r.error[:400]}
    res = [int(x) for x in r.bufs[1]]
    ok_dev = all((v & 1) == 1 for v in res)
    ok_tg = all(((v >> 1) & 1) == 1 for v in res)
    ok_exit = all(((v >> 2) & 1) == 1 for i, v in enumerate(res) if i % 2 == 0)
    return {
        "status": "ok",
        "mem_threadgroup_visible": ok_tg,
        "mem_device_visible": ok_dev,
        "exited_lanes_do_not_block": ok_exit,
    }


def run_all() -> dict:
    return {
        "dot_fma_chain": dot_fma_chain(),
        "nextafter_bits": nextafter_bits(),
        "madsat_zero": madsat_zero(),
        "int_div_zero": int_div_zero(),
        "simdgroup_matrix": simdgroup_matrix(),
        "simdgroup_barrier": simdgroup_barrier(),
    }
