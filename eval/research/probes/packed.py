"""Metal 4.1 / Apple9 packed numeric probes (G11):
- Exhaustive FP8 E4M3FN, FP8 E5M2, FP4 E2M1 pack/unpack rounding, saturation, and NaN rules
- Exhaustive UE8M0 block scale decoding (0..255)
- Microscaling (MX) matmul2d blockwise scale application, accumulation precision, and NaN propagation.
"""
from __future__ import annotations

import struct

import numpy as np

from eval.research.harness import gpu

PACKED_SRC = r"""
#include <metal_stdlib>
#include <metal_packed_numeric>
#include <metal_tensor>
#include <MetalPerformancePrimitives/MetalPerformancePrimitives.h>
using namespace metal;
using namespace mpp::tensor_ops;

kernel void unpack_e4m3(device const uchar4* in [[buffer(0)]],
                        device uint4* out [[buffer(1)]],
                        uint i [[thread_position_in_grid]]) {
  packed_metal_fp8_e4m3<4> p(in[i]);
  float4 v = unpack<float>(p);
  out[i] = as_type<uint4>(v);
}

kernel void unpack_e5m2(device const uchar4* in [[buffer(0)]],
                        device uint4* out [[buffer(1)]],
                        uint i [[thread_position_in_grid]]) {
  packed_metal_fp8_e5m2<4> p(in[i]);
  float4 v = unpack<float>(p);
  out[i] = as_type<uint4>(v);
}

kernel void unpack_e2m1(device const uchar4* in [[buffer(0)]],
                        device uint* out [[buffer(1)]],
                        uint i [[thread_position_in_grid]]) {
  packed_metal_fp4_e2m1<8> p(in[i]);
  auto v = unpack<float>(p);
  for (uint j = 0; j < 8; j++) out[i * 8 + j] = as_type<uint>(v[j]);
}

kernel void pack_e4m3_rne(device const uint4* in [[buffer(0)]],
                          device uchar4* out [[buffer(1)]],
                          uint i [[thread_position_in_grid]]) {
  float4 v = as_type<float4>(in[i]);
  out[i] = pack<metal_fp8_e4m3_format, rounding_mode::to_nearest_even, saturation_mode::saturate>(v).as_storage_type();
}

kernel void pack_e5m2_nosat(device const uint4* in [[buffer(0)]],
                            device uchar4* out [[buffer(1)]],
                            uint i [[thread_position_in_grid]]) {
  float4 v = as_type<float4>(in[i]);
  out[i] = pack<metal_fp8_e5m2_format, rounding_mode::to_nearest_even, saturation_mode::none>(v).as_storage_type();
}

kernel void pack_e5m2_sat(device const uint4* in [[buffer(0)]],
                          device uchar4* out [[buffer(1)]],
                          uint i [[thread_position_in_grid]]) {
  float4 v = as_type<float4>(in[i]);
  out[i] = pack<metal_fp8_e5m2_format, rounding_mode::to_nearest_even, saturation_mode::saturate>(v).as_storage_type();
}

kernel void pack_e2m1_rne(device const uint* in [[buffer(0)]],
                          device uchar4* out [[buffer(1)]],
                          uint i [[thread_position_in_grid]]) {
  vec<float, 8> v;
  for (uint j = 0; j < 8; j++) v[j] = as_type<float>(in[i * 8 + j]);
  out[i] = pack<metal_fp4_e2m1_format, rounding_mode::to_nearest_even, saturation_mode::saturate>(v).as_storage_type();
}

kernel void ue8m0_probe(device uchar* a [[buffer(0)]],
                        device uchar* sa [[buffer(1)]],
                        device uchar* b [[buffer(2)]],
                        device uchar* sb [[buffer(3)]],
                        device uint* c [[buffer(4)]]) {
  using SB = tensor_blockwise<tensor_plane_scales, device metal_fp8_ue8m0_format, 32, 1>;
  using TA = tensor<device metal_fp8_e4m3_format, dextents<int32_t, 2>, tensor_inline, SB>;
  using TB = tensor<device metal_fp8_e4m3_format, dextents<int32_t, 2>, tensor_inline, SB>;
  TA A(a, dextents<int32_t, 2>(32, 16), SB(sa));
  TB B(b, dextents<int32_t, 2>(32, 16), SB(sb));
  auto C = tensor<device float, dextents<int32_t, 2>, tensor_inline>(reinterpret_cast<device float*>(c),
                                                                     dextents<int32_t, 2>(16, 16));
  constexpr auto desc = matmul2d_descriptor(16, 16, 32, false, true, false);
  matmul2d<desc, execution_simdgroups<1>> op;
  auto cT = op.template get_destination_cooperative_tensor<TA, TB, float>();
  for (uint16_t i = 0; i < cT.get_capacity(); ++i) if (cT.is_valid_element(i)) cT[i] = 0;
  op.run(A, B, cT);
  cT.store(C);
}

template <typename FA, typename FB, int K>
void run_mx(device uchar* a, device uchar* sa, device uchar* b, device uchar* sb, device float* c) {
  using SB = tensor_blockwise<tensor_plane_scales, device metal_fp8_ue8m0_format, 32, 1>;
  using TA = tensor<device FA, dextents<int32_t, 2>, tensor_inline, SB>;
  using TB = tensor<device FB, dextents<int32_t, 2>, tensor_inline, SB>;
  TA A(a, dextents<int32_t, 2>(K, 16), SB(sa));
  TB B(b, dextents<int32_t, 2>(K, 16), SB(sb));
  auto C = tensor<device float, dextents<int32_t, 2>, tensor_inline>(c, dextents<int32_t, 2>(16, 16));
  constexpr auto desc = matmul2d_descriptor(16, 16, K, false, true, false);
  matmul2d<desc, execution_simdgroups<1>> op;
  auto cT = op.template get_destination_cooperative_tensor<TA, TB, float>();
  for (uint16_t i = 0; i < cT.get_capacity(); ++i) if (cT.is_valid_element(i)) cT[i] = 0;
  op.run(A, B, cT);
  cT.store(C);
}

kernel void mx_e4m3_k64(device uchar* a [[buffer(0)]], device uchar* sa [[buffer(1)]],
                        device uchar* b [[buffer(2)]], device uchar* sb [[buffer(3)]],
                        device float* c [[buffer(4)]]) {
  run_mx<metal_fp8_e4m3_format, metal_fp8_e4m3_format, 64>(a, sa, b, sb, c);
}

kernel void mx_e5m2_k64(device uchar* a [[buffer(0)]], device uchar* sa [[buffer(1)]],
                        device uchar* b [[buffer(2)]], device uchar* sb [[buffer(3)]],
                        device float* c [[buffer(4)]]) {
  run_mx<metal_fp8_e5m2_format, metal_fp8_e5m2_format, 64>(a, sa, b, sb, c);
}

kernel void mx_e2m1_k64(device uchar* a [[buffer(0)]], device uchar* sa [[buffer(1)]],
                        device uchar* b [[buffer(2)]], device uchar* sb [[buffer(3)]],
                        device float* c [[buffer(4)]]) {
  run_mx<metal_fp4_e2m1_format, metal_fp4_e2m1_format, 64>(a, sa, b, sb, c);
}

kernel void mx_half_e4m3_k64(device half* a [[buffer(0)]],
                             device uchar* b [[buffer(1)]], device uchar* sb [[buffer(2)]],
                             device float* c [[buffer(3)]]) {
  using SB = tensor_blockwise<tensor_plane_scales, device metal_fp8_ue8m0_format, 32, 1>;
  auto A = tensor<device half, dextents<int32_t, 2>, tensor_inline>(a, dextents<int32_t, 2>(64, 16));
  using TB = tensor<device metal_fp8_e4m3_format, dextents<int32_t, 2>, tensor_inline, SB>;
  TB B(b, dextents<int32_t, 2>(64, 16), SB(sb));
  auto C = tensor<device float, dextents<int32_t, 2>, tensor_inline>(c, dextents<int32_t, 2>(16, 16));
  constexpr auto desc = matmul2d_descriptor(16, 16, 64, false, true, false);
  matmul2d<desc, execution_simdgroups<1>> op;
  auto cT = op.template get_destination_cooperative_tensor<decltype(A), TB, float>();
  for (uint16_t i = 0; i < cT.get_capacity(); ++i) if (cT.is_valid_element(i)) cT[i] = 0;
  op.run(A, B, cT);
  cT.store(C);
}
"""

QNAN32 = 0x7FC00000


def _ref_e4m3_bits(b: int) -> int:
    sign = (b >> 7) << 31
    exp = (b >> 3) & 0xF
    mant = b & 0x7
    if exp == 0xF and mant == 0x7:
        return QNAN32
    if exp == 0:
        if mant == 0:
            return sign
        shift = (0 if mant >= 4 else 1 if mant >= 2 else 2) + 1
        norm_exp = 127 - 9 + (3 - shift)
        norm_mant = (mant << shift) & 0x7
        return sign | (norm_exp << 23) | (norm_mant << 20)
    return sign | ((exp + 120) << 23) | (mant << 20)


def _ref_e5m2_bits(b: int) -> int:
    sign = (b >> 7) << 31
    exp = (b >> 2) & 0x1F
    mant = b & 0x3
    if exp == 0x1F:
        return (sign | 0x7F800000) if mant == 0 else QNAN32
    if exp == 0:
        if mant == 0:
            return sign
        shift = 1 if mant >= 2 else 2
        norm_exp = 127 - 16 + (2 - shift)
        norm_mant = (mant << shift) & 0x3
        return sign | (norm_exp << 23) | (norm_mant << 21)
    return sign | ((exp + 112) << 23) | (mant << 21)


_E2M1_MAG = (0x00000000, 0x3F000000, 0x3F800000, 0x3FC00000,
             0x40000000, 0x40400000, 0x40800000, 0x40C00000)


def _ref_e2m1_bits(nib: int) -> int:
    return ((nib >> 3) << 31) | _E2M1_MAG[nib & 0x7]


def _f32_bits(x: float) -> int:
    return struct.unpack("<I", struct.pack("<f", x))[0]


def _bits_to_f32(u: int) -> float:
    return struct.unpack("<f", struct.pack("<I", u & 0xFFFFFFFF))[0]


def _ref_ue8m0_bits(e: int) -> int:
    if e == 0xFF:
        return QNAN32
    if e == 0:
        return 0x00400000  # 2^-127 subnormal f32 (flushes to 0 under FTZ if multiplied)
    return e << 23


def numerics() -> dict:
    """Measure FP8 E4M3FN, FP8 E5M2, FP4 E2M1, and UE8M0 conversions on Apple GPU (Metal 4.1)."""
    g = gpu()
    out: dict = {}

    # 1) Exhaustive E4M3FN unpack (all 256 byte values)
    r = g.run(PACKED_SRC, "unpack_e4m3", (64,), (64,),
              [np.arange(256, dtype=np.uint8), np.zeros(256, np.uint32)], std="4.1")
    if not r.ok:
        return {"status": r.status, "error": r.error[:1000]}
    got_e4 = [int(x) for x in r.bufs[1]]
    ref_e4 = [_ref_e4m3_bits(i) for i in range(256)]
    e4_mism = [(i, hex(got_e4[i]), hex(ref_e4[i])) for i in range(256) if got_e4[i] != ref_e4[i]]

    # E4M3FN pack: round-trip all 254 finite values + special cases (Inf, overflow, NaN, ties)
    r_rt = g.run(PACKED_SRC, "pack_e4m3_rne", (64,), (64,),
                 [np.array(ref_e4, dtype=np.uint32), np.zeros(256, np.uint8)], std="4.1")
    rt_e4 = [int(x) for x in r_rt.bufs[1]]
    e4_rt_mism = [(i, hex(rt_e4[i])) for i in range(256)
                  if i not in (0x7F, 0xFF) and rt_e4[i] != i]
    e4_cases_bits = np.array([
        0x7F800000, 0xFF800000,          # +Inf, -Inf
        _f32_bits(500.0), _f32_bits(-500.0),  # finite overflow
        0x7FC00000, 0xFFC00001,          # +qNaN, -qNaN with payload
        _f32_bits(1.0625), _f32_bits(1.1875),  # RNE ties: 1.0 (even), 1.25 (even)
        _f32_bits(0.0), 0x80000000,      # +0.0, -0.0
        _f32_bits(2.0 ** -10), _f32_bits(2.0 ** -9),  # subnormal tie-to-even (0) vs min subnormal (1)
    ], dtype=np.uint32)
    r_sp = g.run(PACKED_SRC, "pack_e4m3_rne", (3,), (3,),
                 [e4_cases_bits, np.zeros(12, np.uint8)], std="4.1")
    sp4 = [int(x) for x in r_sp.bufs[1]]
    out["e4m3fn"] = {
        "unpack_all_256_exact": len(e4_mism) == 0,
        "unpack_mismatches": e4_mism[:8],
        "pack_roundtrip_254_exact": len(e4_rt_mism) == 0,
        "pack_roundtrip_mismatches": e4_rt_mism[:8],
        "pack_pos_inf": hex(sp4[0]),
        "pack_neg_inf": hex(sp4[1]),
        "pack_overflow_pos": hex(sp4[2]),
        "pack_overflow_neg": hex(sp4[3]),
        "pack_pos_nan": hex(sp4[4]),
        "pack_neg_nan_payload": hex(sp4[5]),
        "pack_rne_tie_even_down": hex(sp4[6]),
        "pack_rne_tie_even_up": hex(sp4[7]),
        "pack_pos_zero": hex(sp4[8]),
        "pack_neg_zero": hex(sp4[9]),
        "pack_half_min_subnormal": hex(sp4[10]),
        "pack_min_subnormal": hex(sp4[11]),
    }

    # 2) Exhaustive E5M2 unpack + pack (nosat & sat)
    r = g.run(PACKED_SRC, "unpack_e5m2", (64,), (64,),
              [np.arange(256, dtype=np.uint8), np.zeros(256, np.uint32)], std="4.1")
    got_e5 = [int(x) for x in r.bufs[1]]
    ref_e5 = [_ref_e5m2_bits(i) for i in range(256)]
    e5_mism = [(i, hex(got_e5[i]), hex(ref_e5[i])) for i in range(256) if got_e5[i] != ref_e5[i]]
    r_rt5 = g.run(PACKED_SRC, "pack_e5m2_nosat", (64,), (64,),
                  [np.array(ref_e5, dtype=np.uint32), np.zeros(256, np.uint8)], std="4.1")
    rt_e5 = [int(x) for x in r_rt5.bufs[1]]
    e5_rt_mism = [(i, hex(rt_e5[i])) for i in range(256)
                  if (i & 0x7F) <= 0x7C and rt_e5[i] != i]
    e5_cases = np.array([
        0x7F800000, 0xFF800000,
        _f32_bits(100000.0), _f32_bits(-100000.0),
        0x7FC00000, 0xFFC00001,
        _f32_bits(1.125), _f32_bits(1.375),  # RNE ties: 1.0 (even), 1.5 (even)
    ], dtype=np.uint32)
    r_e5_ns = g.run(PACKED_SRC, "pack_e5m2_nosat", (2,), (2,), [e5_cases, np.zeros(8, np.uint8)], std="4.1")
    r_e5_st = g.run(PACKED_SRC, "pack_e5m2_sat", (2,), (2,), [e5_cases, np.zeros(8, np.uint8)], std="4.1")
    ns5 = [int(x) for x in r_e5_ns.bufs[1]]
    st5 = [int(x) for x in r_e5_st.bufs[1]]
    out["e5m2"] = {
        "unpack_all_256_exact": len(e5_mism) == 0,
        "unpack_mismatches": e5_mism[:8],
        "pack_nosat_roundtrip_exact": len(e5_rt_mism) == 0,
        "pack_nosat_roundtrip_mismatches": e5_rt_mism[:8],
        "pack_nosat_pos_inf": hex(ns5[0]),
        "pack_nosat_neg_inf": hex(ns5[1]),
        "pack_nosat_overflow_pos": hex(ns5[2]),
        "pack_nosat_overflow_neg": hex(ns5[3]),
        "pack_sat_pos_inf": hex(st5[0]),
        "pack_sat_neg_inf": hex(st5[1]),
        "pack_sat_overflow_pos": hex(st5[2]),
        "pack_sat_overflow_neg": hex(st5[3]),
        "pack_pos_nan": hex(ns5[4]),
        "pack_neg_nan_payload": hex(ns5[5]),
        "pack_rne_tie_even_down": hex(ns5[6]),
        "pack_rne_tie_even_up": hex(ns5[7]),
    }

    # 3) Exhaustive FP4 E2M1 unpack & pack (all 16 nibbles, even & odd lane order)
    packed_nibs = np.array([(2 * j) | ((2 * j + 1) << 4) for j in range(8)], dtype=np.uint8)
    r_u4 = g.run(PACKED_SRC, "unpack_e2m1", (2,), (2,),
                 [packed_nibs, np.zeros(16, np.uint32)], std="4.1")
    got_e2 = [int(x) for x in r_u4.bufs[1]]
    ref_e2 = [_ref_e2m1_bits(i) for i in range(16)]
    e2_mism = [(i, hex(got_e2[i]), hex(ref_e2[i])) for i in range(16) if got_e2[i] != ref_e2[i]]
    r_p4 = g.run(PACKED_SRC, "pack_e2m1_rne", (2,), (2,),
                 [np.array(ref_e2, dtype=np.uint32), np.zeros(8, np.uint8)], std="4.1")
    e2_rt_ok = bool(np.array_equal(r_p4.bufs[1], packed_nibs))
    e2_sp_in = np.array([
        0x7F800000, 0xFF800000, _f32_bits(10.0), _f32_bits(-10.0),
        0x7FC00000, _f32_bits(0.25), _f32_bits(0.75), _f32_bits(2.5),
    ], dtype=np.uint32)
    r_p4_sp = g.run(PACKED_SRC, "pack_e2m1_rne", (1,), (1,),
                    [e2_sp_in, np.zeros(4, np.uint8)], std="4.1")
    sp2_raw = [int(x) for x in r_p4_sp.bufs[1]]
    sp2 = [(sp2_raw[j // 2] >> (4 * (j % 2))) & 0xF for j in range(8)]
    out["fp4_e2m1"] = {
        "unpack_all_16_exact": len(e2_mism) == 0,
        "unpack_mismatches": e2_mism,
        "low_nibble_is_even_lane": e2_rt_ok and len(e2_mism) == 0,
        "pack_roundtrip_16_exact": e2_rt_ok,
        "pack_pos_inf": hex(sp2[0]),
        "pack_neg_inf": hex(sp2[1]),
        "pack_overflow_pos": hex(sp2[2]),
        "pack_overflow_neg": hex(sp2[3]),
        "pack_nan": hex(sp2[4]),
        "pack_rne_0p25": hex(sp2[5]),
        "pack_rne_0p75": hex(sp2[6]),
        "pack_rne_2p5": hex(sp2[7]),
    }

    # 4) Exhaustive UE8M0 scale decoding (0..255) via MX matmul2d (A[row,0]=1, B[0,0]=1, sa[row]=e, sb[0]=127)
    a_u = np.zeros((16, 32), dtype=np.uint8)
    b_u = np.zeros((16, 32), dtype=np.uint8)
    a_u[:, 0] = 0x38  # 1.0 in E4M3
    b_u[0, 0] = 0x38  # 1.0 in E4M3
    sb_u = np.full(16, 127, dtype=np.uint8)  # 2^0 = 1.0
    ue_mism = []
    ue_zero_bits = None
    ue_ff_bits = None
    for base in range(0, 256, 16):
        sa_u = np.arange(base, base + 16, dtype=np.uint8)
        r_ue = g.run(PACKED_SRC, "ue8m0_probe", (1,), (32,),
                     [a_u, sa_u, b_u, sb_u, np.zeros(256, np.uint32)], kind="threadgroups", std="4.1")
        if not r_ue.ok:
            out["ue8m0"] = {"status": r_ue.status, "error": r_ue.error[:500]}
            break
        col0 = r_ue.bufs[4].reshape(16, 16)[:, 0]
        for j in range(16):
            e = base + j
            got_b = int(col0[j])
            if e == 0:
                ue_zero_bits = hex(got_b)
            elif e == 255:
                ue_ff_bits = hex(got_b)
            else:
                want = _ref_ue8m0_bits(e)
                if got_b != want:
                    ue_mism.append((e, hex(got_b), hex(want)))
    if "ue8m0" not in out:
        # Also verify 0.0 * scale(0xFF) -> qNaN (0x7fc00000) vs 1.0 * scale(0xFF) -> +Inf (0x7f800000)
        a_z = np.zeros((16, 32), dtype=np.uint8)
        b_z = np.zeros((16, 32), dtype=np.uint8)
        b_z[0, 0] = 0x38
        r_z = g.run(PACKED_SRC, "ue8m0_probe", (1,), (32,),
                    [a_z, np.full(16, 255, dtype=np.uint8), b_z, sb_u, np.zeros(256, np.uint32)],
                    kind="threadgroups", std="4.1")
        ue_ff_zero_bits = hex(int(r_z.bufs[4].reshape(16, 16)[0, 0])) if r_z.ok else None
        out["ue8m0"] = {
            "normal_1_to_254_bit_exact": len(ue_mism) == 0,
            "normal_mismatches": ue_mism[:8],
            "scale_0_result_bits": ue_zero_bits,
            "scale_255_nonzero_dot_bits": ue_ff_bits,
            "scale_255_zero_dot_bits": ue_ff_zero_bits,
        }
    return out


def mx_matmul2d() -> dict:
    """Measure MX matmul2d (K=64, 2 scale blocks of 32) precision, determinism, and NaN scale behavior."""
    g = gpu()
    rng = np.random.default_rng(7)
    M, N, K = 16, 16, 64
    nblk = K // 32

    def _run_case(kern: str, fa: str, fb: str) -> dict:
        if fa == "e2m1":
            a_raw = rng.integers(0, 256, (M, K // 2), dtype=np.uint8)
            a_vals = np.zeros((M, K), dtype=np.float64)
            for k in range(K):
                nib = (a_raw[:, k // 2] >> (4 * (k % 2))) & 0xF
                a_vals[:, k] = [_bits_to_f32(_ref_e2m1_bits(int(x))) for x in nib]
        elif fa == "e4m3":
            # Finite non-NaN E4M3 codes (exclude 0x7f, 0xff)
            pool = np.array([i for i in range(256) if (i & 0x7F) != 0x7F], dtype=np.uint8)
            a_raw = rng.choice(pool, size=(M, K))
            a_vals = np.vectorize(lambda x: _bits_to_f32(_ref_e4m3_bits(int(x))))(a_raw).astype(np.float64)
        else:
            pool = np.array([i for i in range(256) if (i & 0x7F) < 0x7C], dtype=np.uint8)
            a_raw = rng.choice(pool, size=(M, K))
            a_vals = np.vectorize(lambda x: _bits_to_f32(_ref_e5m2_bits(int(x))))(a_raw).astype(np.float64)

        if fb == "e2m1":
            b_raw = rng.integers(0, 256, (N, K // 2), dtype=np.uint8)
            b_vals = np.zeros((N, K), dtype=np.float64)
            for k in range(K):
                nib = (b_raw[:, k // 2] >> (4 * (k % 2))) & 0xF
                b_vals[:, k] = [_bits_to_f32(_ref_e2m1_bits(int(x))) for x in nib]
        elif fb == "e4m3":
            pool = np.array([i for i in range(256) if (i & 0x7F) != 0x7F], dtype=np.uint8)
            b_raw = rng.choice(pool, size=(N, K))
            b_vals = np.vectorize(lambda x: _bits_to_f32(_ref_e4m3_bits(int(x))))(b_raw).astype(np.float64)
        else:
            pool = np.array([i for i in range(256) if (i & 0x7F) < 0x7C], dtype=np.uint8)
            b_raw = rng.choice(pool, size=(N, K))
            b_vals = np.vectorize(lambda x: _bits_to_f32(_ref_e5m2_bits(int(x))))(b_raw).astype(np.float64)

        # Distinct UE8M0 scales per 32-element block around 2^-3 .. 2^3
        sa = rng.integers(124, 131, (M, nblk), dtype=np.uint8)
        sb = rng.integers(124, 131, (N, nblk), dtype=np.uint8)
        r1 = g.run(PACKED_SRC, kern, (1,), (32,),
                   [a_raw, sa, b_raw, sb, np.zeros((M, N), np.float32)], kind="threadgroups", std="4.1")
        if not r1.ok:
            return {"status": r1.status, "error": r1.error[:500]}
        r2 = g.run(PACKED_SRC, kern, (1,), (32,),
                   [a_raw, sa, b_raw, sb, np.zeros((M, N), np.float32)], kind="threadgroups", std="4.1")
        got = r1.bufs[4].reshape(M, N)
        got2 = r2.bufs[4].reshape(M, N)

        # Reference: exact float64 per-block scaled matmul
        sa_f = np.exp2(sa.astype(np.int32) - 127).astype(np.float64)
        sb_f = np.exp2(sb.astype(np.int32) - 127).astype(np.float64)
        exact = np.zeros((M, N), dtype=np.float64)
        blk_f32 = np.zeros((M, N), dtype=np.float32)
        for blk in range(nblk):
            k0, k1 = blk * 32, (blk + 1) * 32
            dot = a_vals[:, k0:k1] @ b_vals[:, k0:k1].T
            scale = sa_f[:, blk:blk + 1] * sb_f[:, blk:blk + 1].T
            exact += dot * scale
            blk_f32 = np.float32(blk_f32 + np.float32(dot.astype(np.float32) * scale.astype(np.float32)))
        ref_f32 = exact.astype(np.float32)
        ulp_diff = np.abs(got.view(np.int32) - ref_f32.view(np.int32))
        max_rel = float(np.max(np.abs(got.astype(np.float64) - exact) / np.maximum(np.abs(exact), 1e-30)))

        # NaN scale propagation: set sa[0, 1] = 0xFF and check row 0 is all NaN while rows 1..15 stay finite
        sa_nan = sa.copy()
        sa_nan[0, 1] = 0xFF
        r_nan = g.run(PACKED_SRC, kern, (1,), (32,),
                      [a_raw, sa_nan, b_raw, sb, np.zeros((M, N), np.float32)], kind="threadgroups", std="4.1")
        c_nan = r_nan.bufs[4].reshape(M, N) if r_nan.ok else None
        return {
            "status": "ok",
            "deterministic": bool(np.array_equal(got.view(np.uint32), got2.view(np.uint32))),
            "eq_exact_f32_fraction": float((got == ref_f32).mean()),
            "eq_block_f32_fraction": float((got == blk_f32).mean()),
            "max_ulp_vs_exact": int(ulp_diff.max()),
            "max_rel_err_vs_exact": round(max_rel, 12),
            "scale_255_row0_all_nonfinite": bool(c_nan is not None and (~np.isfinite(c_nan[0])).all()),
            "scale_255_other_rows_finite": bool(c_nan is not None and np.isfinite(c_nan[1:]).all()),
        }

    def _run_half_e4m3() -> dict:
        a_h = (rng.standard_normal((M, K)) * 2.0).astype(np.float16)
        a_vals = a_h.astype(np.float64)
        pool = np.array([i for i in range(256) if (i & 0x7F) != 0x7F], dtype=np.uint8)
        b_raw = rng.choice(pool, size=(N, K))
        b_vals = np.vectorize(lambda x: _bits_to_f32(_ref_e4m3_bits(int(x))))(b_raw).astype(np.float64)
        sb = rng.integers(124, 131, (N, nblk), dtype=np.uint8)
        r1 = g.run(PACKED_SRC, "mx_half_e4m3_k64", (1,), (32,),
                   [a_h, b_raw, sb, np.zeros((M, N), np.float32)], kind="threadgroups", std="4.1")
        if not r1.ok:
            return {"status": r1.status, "error": r1.error[:500]}
        r2 = g.run(PACKED_SRC, "mx_half_e4m3_k64", (1,), (32,),
                   [a_h, b_raw, sb, np.zeros((M, N), np.float32)], kind="threadgroups", std="4.1")
        got = r1.bufs[3].reshape(M, N)
        got2 = r2.bufs[3].reshape(M, N)
        sb_f = np.exp2(sb.astype(np.int32) - 127).astype(np.float64)
        exact = np.zeros((M, N), dtype=np.float64)
        blk_f32 = np.zeros((M, N), dtype=np.float32)
        for blk in range(nblk):
            k0, k1 = blk * 32, (blk + 1) * 32
            dot = a_vals[:, k0:k1] @ b_vals[:, k0:k1].T
            scale = sb_f[:, blk:blk + 1].T
            exact += dot * scale
            blk_f32 = np.float32(blk_f32 + np.float32(dot.astype(np.float32) * scale.astype(np.float32)))
        ref_f32 = exact.astype(np.float32)
        ulp_diff = np.abs(got.view(np.int32) - ref_f32.view(np.int32))
        max_rel = float(np.max(np.abs(got.astype(np.float64) - exact) / np.maximum(np.abs(exact), 1e-30)))
        sb_nan = sb.copy()
        sb_nan[0, 1] = 0xFF
        r_nan = g.run(PACKED_SRC, "mx_half_e4m3_k64", (1,), (32,),
                      [a_h, b_raw, sb_nan, np.zeros((M, N), np.float32)], kind="threadgroups", std="4.1")
        c_nan = r_nan.bufs[3].reshape(M, N) if r_nan.ok else None
        return {
            "status": "ok",
            "deterministic": bool(np.array_equal(got.view(np.uint32), got2.view(np.uint32))),
            "eq_exact_f32_fraction": float((got == ref_f32).mean()),
            "eq_block_f32_fraction": float((got == blk_f32).mean()),
            "max_ulp_vs_exact": int(ulp_diff.max()),
            "max_rel_err_vs_exact": round(max_rel, 12),
            "scale_255_col0_all_nonfinite": bool(c_nan is not None and (~np.isfinite(c_nan[:, 0])).all()),
            "scale_255_other_cols_finite": bool(c_nan is not None and np.isfinite(c_nan[:, 1:]).all()),
        }

    return {
        "e4m3_x_e4m3_k64": _run_case("mx_e4m3_k64", "e4m3", "e4m3"),
        "e5m2_x_e5m2_k64": _run_case("mx_e5m2_k64", "e5m2", "e5m2"),
        "e2m1_x_e2m1_k64": _run_case("mx_e2m1_k64", "e2m1", "e2m1"),
        "half_x_e4m3_k64": _run_half_e4m3(),
    }


def run_all() -> dict:
    return {"numerics": numerics(), "mx_matmul2d": mx_matmul2d()}
