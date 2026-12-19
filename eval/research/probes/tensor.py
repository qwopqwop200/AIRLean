"""Q7 Metal 4 tensor ops: cooperative_tensor fragment layout of matmul2d destinations (per
lane: capacity, valid mask, multidimensional index) and the numerics of matmul2d (accumulation
precision / order), on one SIMD-group."""
from __future__ import annotations

import numpy as np

from eval.research.harness import gpu

SRC = r"""
#include <metal_stdlib>
#include <metal_tensor>
#include <MetalPerformancePrimitives/MetalPerformancePrimitives.h>
using namespace metal;
using namespace mpp::tensor_ops;

template <typename TA, typename TB, typename TC, int M, int N, int K, int NSG>
void layout_dump(device TA* a, device TB* b, device float* dump, device TC* c, uint tid, uint cap_slots) {
  auto A = tensor<device TA, dextents<int32_t, 2>, tensor_inline>(a, dextents<int32_t, 2>(K, M));
  auto B = tensor<device TB, dextents<int32_t, 2>, tensor_inline>(b, dextents<int32_t, 2>(N, K));
  auto C = tensor<device TC, dextents<int32_t, 2>, tensor_inline>(c, dextents<int32_t, 2>(N, M));
  constexpr auto desc = matmul2d_descriptor(M, N, K, false, false, false);
  matmul2d<desc, execution_simdgroups<NSG>> op;
  auto cT = op.template get_destination_cooperative_tensor<decltype(A), decltype(B), TC>();
  for (uint16_t i = 0; i < cT.get_capacity(); ++i) if (cT.is_valid_element(i)) cT[i] = 0;
  op.run(A, B, cT);
  uint cap = cT.get_capacity();
  for (uint16_t i = 0; i < cap && i < cap_slots; ++i) {
    device float* r = dump + (tid * cap_slots + i) * 5;
    bool v = cT.is_valid_element(i);
    auto idx = cT.get_multidimensional_index(i);
    r[0] = v ? 1.0f : 0.0f; r[1] = float(idx[0]); r[2] = float(idx[1]); r[3] = v ? float(cT[i]) : -1.0f;
    r[4] = float(cap);
  }
  cT.store(C);
}
kernel void lay_f16(device half* a [[buffer(0)]], device half* b [[buffer(1)]], device float* dump [[buffer(2)]],
                    device float* c [[buffer(3)]], uint tid [[thread_index_in_threadgroup]]) {
  layout_dump<half, half, float, 16, 32, 16, 1>(a, b, dump, c, tid, 64);
}
kernel void lay_f16_4sg(device half* a [[buffer(0)]], device half* b [[buffer(1)]], device float* dump [[buffer(2)]],
                    device float* c [[buffer(3)]], uint tid [[thread_index_in_threadgroup]]) {
  layout_dump<half, half, float, 64, 32, 16, 4>(a, b, dump, c, tid, 64);
}
kernel void num_f32(device float* a [[buffer(0)]], device float* b [[buffer(1)]], device float* dump [[buffer(2)]],
                    device float* c [[buffer(3)]], uint tid [[thread_index_in_threadgroup]]) {
  layout_dump<float, float, float, 16, 16, 64, 1>(a, b, dump, c, tid, 64);
}
kernel void num_f16h(device half* a [[buffer(0)]], device half* b [[buffer(1)]], device float* dump [[buffer(2)]],
                    device half* c [[buffer(3)]], uint tid [[thread_index_in_threadgroup]]) {
  layout_dump<half, half, half, 16, 16, 64, 1>(a, b, dump, c, tid, 64);
}
"""


def _layout(g, kern, M, N, K, nsg):
    np.random.default_rng(9)
    # A = identity-like rows so C[m, n] = B[m, n] (K >= M): exposes C coordinates directly
    A = np.zeros((M, K), np.float16)
    for m in range(M):
        A[m, m % K] = 1
    B = np.zeros((K, N), np.float16)
    for k in range(K):
        for n in range(N):
            B[k, n] = (k * N + n) % 2048
    nthreads = 32 * nsg
    r = g.run(SRC, kern, (1,), (nthreads,), [A, B, np.zeros(nthreads * 64 * 5, np.float32),
                                             np.zeros(M * N, np.float32)], kind="threadgroups", std="4.0")
    if not r.ok:
        return {"status": r.status, "error": r.error[:1500]}
    d = r.bufs[2].reshape(nthreads, 64, 5)
    cap = int(d[0, 0, 4])
    lanes = {}
    ok_values = True
    cover = np.zeros((M, N), int)
    for t in range(nthreads):
        ent = []
        for i in range(cap):
            v, i0, i1, val, _ = d[t, i]
            if v:
                # idx = (column n, row m) in tensor extent order (innermost first)
                n_, m_ = int(i0), int(i1)
                ent.append((m_, n_))
                cover[m_, n_] += 1
                if val != float(A[m_].astype(np.float32) @ B[:, n_].astype(np.float32)):
                    ok_values = False
        lanes[t] = ent
    C = r.bufs[3].reshape(M, N)
    ref = A.astype(np.float32) @ B.astype(np.float32)
    return {"status": "ok", "capacity_per_thread": cap, "each_element_owned_once": bool((cover == 1).all()),
            "values_match_index": ok_values, "store_matches_reference": bool((C == ref).all()),
            "lane_to_(row,col)": {str(t): lanes[t] for t in (0, 1, 2, 3, 4, 5, 8, 16, 31, 32, 64, 96) if t in lanes},
            "formula_check": _formula(lanes, M, N, nsg)}


def _formula(lanes, M, N, nsg):
    """Test the hypothesis: per 8x8 block (bm, bn), lane l owns (row, col) and (row, col+1) with
    the simdgroup_matrix (MLX mma.h) fragment mapping qid = l/4, row = (qid & 4) + (l/2) % 4,
    col = (qid & 2) * 2 + (l % 2) * 2; blocks enumerated row-major over the tile."""
    hits = total = 0
    for t, ent in lanes.items():
        l = t % 32
        qid = l // 4
        row = (qid & 4) + (l // 2) % 4
        col = (qid & 2) * 2 + (l % 2) * 2
        set(ent)
        for (m, n) in ent:
            total += 1
            hits += ((m % 8) == row and (n % 8) in (col, col + 1))
    return {"simdgroup_matrix_mapping_fraction": hits / max(total, 1)}


def layout():
    g = gpu()
    return {"half_half_float_16x32x16_1sg": _layout(g, "lay_f16", 16, 32, 16, 1),
            "half_half_float_64x32x16_4sg": _layout(g, "lay_f16_4sg", 64, 32, 16, 4)}


def numerics():
    """C = A @ B with K = 64 where each row of A times B has a large cancellation: compare with
    several reference orders (fp32 sequential FMA, fp32 sequential mul+add, pairwise, exact)."""
    g = gpu()
    rng = np.random.default_rng(11)
    M = N = 16
    K = 64
    A = (rng.standard_normal((M, K)) * np.exp2(rng.integers(-8, 8, (M, K)))).astype(np.float32)
    B = (rng.standard_normal((K, N)) * np.exp2(rng.integers(-8, 8, (K, N)))).astype(np.float32)
    r = g.run(SRC, "num_f32", (1,), (32,), [A, B, np.zeros(32 * 64 * 5, np.float32), np.zeros(M * N, np.float32)],
              kind="threadgroups", std="4.0")
    if not r.ok:
        return {"status": r.status, "error": r.error[:1500]}
    C = r.bufs[3].reshape(M, N)
    exact = (A.astype(np.float64) @ B.astype(np.float64))
    from sem_ref import fp as mfp
    seq_fma = np.zeros((M, N), np.float32)
    seq_mul_add = np.zeros((M, N), np.float32)
    for m in range(M):
        for n in range(N):
            acc = 0.0
            acc2 = np.float32(0)
            for k in range(K):
                acc = mfp.fma_round(float(A[m, k]), float(B[k, n]), acc, mfp.r32)
                acc2 = np.float32(acc2 + np.float32(A[m, k] * B[k, n]))
            seq_fma[m, n] = acc
            seq_mul_add[m, n] = acc2
    res = {"status": "ok",
           "eq_exact_rounded": float((C == exact.astype(np.float32)).mean()),
           "eq_sequential_fma": float((C == seq_fma).mean()),
           "eq_sequential_mul_add": float((C == seq_mul_add).mean()),
           "max_rel_err_vs_exact": float(np.max(np.abs(C - exact) / (np.abs(A) @ np.abs(B)).astype(np.float64)))}
    # blocked-K hypothesis: chunks of kc summed with FMA in order, chunk partials added
    for kc in (4, 8, 16, 32):
        ref = np.zeros((M, N), np.float32)
        for m in range(M):
            for n in range(N):
                tot = 0.0
                for k0 in range(0, K, kc):
                    acc = 0.0
                    for k in range(k0, k0 + kc):
                        acc = mfp.fma_round(float(A[m, k]), float(B[k, n]), acc, mfp.r32)
                    tot = mfp.r32(tot + acc)
                ref[m, n] = tot
        res[f"eq_chunked_fma_kc{kc}"] = float((C == ref).mean())
    # run-to-run determinism
    r2 = g.run(SRC, "num_f32", (1,), (32,), [A, B, np.zeros(32 * 64 * 5, np.float32), np.zeros(M * N, np.float32)],
               kind="threadgroups", std="4.0")
    res["deterministic"] = bool((r2.bufs[3] == r.bufs[3]).all())
    # half x half -> half destination: is the accumulator half or float?
    Ah = (rng.standard_normal((M, K))).astype(np.float16)
    Bh = (rng.standard_normal((K, N))).astype(np.float16)
    r = g.run(SRC, "num_f16h", (1,), (32,), [Ah, Bh, np.zeros(32 * 64 * 5, np.float32), np.zeros(M * N, np.float16)],
              kind="threadgroups", std="4.0")
    if r.ok:
        Ch = r.bufs[3].reshape(M, N)
        ex = Ah.astype(np.float64) @ Bh.astype(np.float64)
        acc_h = np.zeros((M, N), np.float16)
        for k in range(K):
            acc_h = (acc_h.astype(np.float64) + Ah[:, k:k + 1].astype(np.float64) * Bh[k:k + 1, :].astype(np.float64)).astype(np.float16)
        res["half_dest_eq_fp32acc_then_round"] = float((Ch == ex.astype(np.float32).astype(np.float16)).mean())
        res["half_dest_eq_half_sequential_fma"] = float((Ch == acc_h).mean())
        res["half_dest_max_abs_err_vs_exact"] = float(np.abs(Ch.astype(np.float64) - ex).max())
    else:
        res["half_dest"] = r.status + r.error[:300]
    return res


def exact_types_probe():
    """Verify bit-exact sequential FMA / exact-int32 accumulation for all `Tensor.exactTypes` triples."""
    import ctypes
    import ctypes.util

    libm = ctypes.CDLL(ctypes.util.find_library("m"))
    libm.fmaf.argtypes = [ctypes.c_float, ctypes.c_float, ctypes.c_float]
    libm.fmaf.restype = ctypes.c_float

    def f32_to_bf16(a: np.ndarray) -> np.ndarray:
        u = np.asarray(a, np.float32).view(np.uint32)
        return ((u + 0x7FFF + ((u >> 16) & 1)) >> 16).astype(np.uint16)

    def bf16_to_f32(u: np.ndarray) -> np.ndarray:
        return (np.asarray(u, np.uint16).astype(np.uint32) << 16).view(np.float32)

    g = gpu()
    rng = np.random.default_rng(42)
    M, N, K = 16, 16, 32
    triples = [
        ("f32", "f32", "f32", "float", "float", "float"),
        ("f16", "f16", "f32", "half", "half", "float"),
        ("f16", "f16", "f16", "half", "half", "half"),
        ("bf16", "bf16", "f32", "bfloat", "bfloat", "float"),
        ("bf16", "bf16", "bf16", "bfloat", "bfloat", "bfloat"),
        ("f32", "f16", "f32", "float", "half", "float"),
        ("f16", "f32", "f32", "half", "float", "float"),
        ("f32", "bf16", "f32", "float", "bfloat", "float"),
        ("bf16", "f32", "f32", "bfloat", "float", "float"),
        ("f16", "bf16", "f32", "half", "bfloat", "float"),
        ("bf16", "f16", "f32", "bfloat", "half", "float"),
        ("i8", "i8", "i32", "int8_t", "int8_t", "int32_t"),
        ("u8", "u8", "i32", "uint8_t", "uint8_t", "int32_t"),
    ]
    results = {}
    for lt, rt, dt, ta, tb, tc in triples:
        src = (
            "#include <metal_stdlib>\n#include <metal_tensor>\n"
            "#include <MetalPerformancePrimitives/MetalPerformancePrimitives.h>\n"
            "using namespace metal; using namespace mpp::tensor_ops;\n"
            f"kernel void k(device {ta}* a [[buffer(0)]], device {tb}* b [[buffer(1)]], "
            f"device {tc}* c [[buffer(2)]]) {{\n"
            f"  auto A = tensor<device {ta}, dextents<int32_t, 2>, tensor_inline>(a, dextents<int32_t, 2>({K}, {M}));\n"
            f"  auto B = tensor<device {tb}, dextents<int32_t, 2>, tensor_inline>(b, dextents<int32_t, 2>({N}, {K}));\n"
            f"  auto C = tensor<device {tc}, dextents<int32_t, 2>, tensor_inline>(c, dextents<int32_t, 2>({N}, {M}));\n"
            f"  constexpr auto desc = matmul2d_descriptor({M}, {N}, {K}, false, false, false);\n"
            "  matmul2d<desc, execution_simdgroups<1>> op;\n"
            f"  auto cT = op.template get_destination_cooperative_tensor<decltype(A), decltype(B), {tc}>();\n"
            "  for (uint16_t i = 0; i < cT.get_capacity(); ++i) if (cT.is_valid_element(i)) cT[i] = 0;\n"
            "  op.run(A, B, cT); cT.store(C);\n}\n"
        )
        key = f"{lt}x{rt}->{dt}"
        if dt == "i32":
            buf_a = rng.integers(-128, 128, (M, K), dtype=np.int8) if lt == "i8" else rng.integers(0, 256, (M, K), dtype=np.uint8)
            buf_b = rng.integers(-128, 128, (K, N), dtype=np.int8) if rt == "i8" else rng.integers(0, 256, (K, N), dtype=np.uint8)
            r = g.run(src, "k", (1,), (32,), [buf_a, buf_b, np.zeros((M, N), np.int32)], kind="threadgroups", std="4.0")
            ref = (buf_a.astype(np.int64) @ buf_b.astype(np.int64)).astype(np.int32)
            results[key] = {"ok": r.ok, "bit_exact": bool(r.ok and np.array_equal(r.bufs[2].reshape(M, N), ref))}
        else:
            raw_a = rng.standard_normal((M, K)).astype(np.float32) * 3.0
            raw_b = rng.standard_normal((K, N)).astype(np.float32) * 3.0
            raw_a[:, 0], raw_b[0, :] = 1e3, 1.0
            raw_a[:, K - 1], raw_b[K - 1, :] = -1e3, 1.0

            def _enc(arr, t):
                if t == "f32":
                    return arr.astype(np.float32), arr.astype(np.float32)
                if t == "f16":
                    x = arr.astype(np.float16)
                    return x, x.astype(np.float32)
                u = f32_to_bf16(arr)
                return u, bf16_to_f32(u)

            buf_a, ref_a = _enc(raw_a, lt)
            buf_b, ref_b = _enc(raw_b, rt)
            out_dt = np.float32 if dt == "f32" else (np.float16 if dt == "f16" else np.uint16)
            r = g.run(src, "k", (1,), (32,), [buf_a, buf_b, np.zeros((M, N), out_dt)], kind="threadgroups", std="4.0")
            ref32 = np.zeros((M, N), np.float32)
            for rr in range(M):
                for cc in range(N):
                    acc = 0.0
                    for kk in range(K):
                        acc = libm.fmaf(float(ref_a[rr, kk]), float(ref_b[kk, cc]), acc)
                    ref32[rr, cc] = np.float32(acc)
            if not r.ok:
                results[key] = {"ok": False, "bit_exact": False}
            else:
                got = r.bufs[2].reshape(M, N)
                if dt == "f32":
                    eq = np.array_equal(got.view(np.uint32), ref32.view(np.uint32))
                elif dt == "f16":
                    eq = np.array_equal(got.view(np.uint16), ref32.astype(np.float16).view(np.uint16))
                else:
                    eq = np.array_equal(got.view(np.uint16), f32_to_bf16(ref32))
                results[key] = {"ok": True, "bit_exact": bool(eq)}
    return results


def run_all():
    return {"layout": layout(), "numerics": numerics(), "exact_types": exact_types_probe()}


if __name__ == "__main__":
    import json
    print(json.dumps(run_all(), indent=1))
