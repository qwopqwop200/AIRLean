"""Metal 4 tensor ops: cooperative_tensor fragment layout of matmul2d destinations (per
lane: capacity, valid mask, multidimensional index), convolution2d cooperative destinations,
numerics of matmul2d (accumulation precision / order), and portable NAX (Apple10/Apple11)
layout dump & verification probes."""
from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parents[3]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from eval.research.harness import gpu  # noqa: E402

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


def _f32_to_bf16(a: np.ndarray) -> np.ndarray:
    u = np.asarray(a, np.float32).view(np.uint32)
    return ((u + 0x7FFF + ((u >> 16) & 1)) >> 16).astype(np.uint16)


def _bf16_to_f32(u: np.ndarray) -> np.ndarray:
    return (np.asarray(u, np.uint16).astype(np.uint32) << 16).view(np.float32)


def exact_types_probe():
    """Verify bit-exact sequential FMA / exact-int32 accumulation for all `Tensor.exactTypes` triples."""
    import ctypes
    import ctypes.util

    libm = ctypes.CDLL(ctypes.util.find_library("m"))
    libm.fmaf.argtypes = [ctypes.c_float, ctypes.c_float, ctypes.c_float]
    libm.fmaf.restype = ctypes.c_float

    f32_to_bf16 = _f32_to_bf16
    bf16_to_f32 = _bf16_to_f32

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


# ---------------------------------------------------------------------------
# Portable NAX (Apple10/Apple11, M5/M6) cooperative_tensor & convolution2d probes
# ---------------------------------------------------------------------------

_DTYPE_SPECS: dict[str, tuple[str, str, str]] = {
    "f16xf16->f32": ("half", "half", "float"),
    "f32xf32->f32": ("float", "float", "float"),
    "bf16xbf16->f32": ("bfloat", "bfloat", "float"),
}

# (R, C, K, nsg, dtype_spec): covers square & rectangular tiles across nsg in {1, 2, 4, 8}.
# Every case satisfies (R // 16) * (C // 16) >= nsg so it runs on both 8x8 Apple9 and 16x16 NAX.
NAX_MATMUL_CASES: tuple[tuple[int, int, int, int, str], ...] = (
    # nsg = 1 (base 16x16 tile & single-SIMD-group block walk)
    (16, 16, 16, 1, "f16xf16->f32"),
    (16, 32, 16, 1, "f16xf16->f32"),
    (32, 16, 16, 1, "f16xf16->f32"),
    (32, 32, 16, 1, "f16xf16->f32"),
    (32, 64, 16, 1, "f16xf16->f32"),
    (64, 32, 16, 1, "f16xf16->f32"),
    (64, 64, 16, 1, "f16xf16->f32"),
    # nsg = 2
    (16, 32, 16, 2, "f16xf16->f32"),
    (32, 16, 16, 2, "f16xf16->f32"),
    (32, 32, 16, 2, "f16xf16->f32"),
    (32, 64, 16, 2, "f16xf16->f32"),
    (64, 32, 16, 2, "f16xf16->f32"),
    (64, 64, 16, 2, "f16xf16->f32"),
    # nsg = 4
    (16, 64, 16, 4, "f16xf16->f32"),
    (64, 16, 16, 4, "f16xf16->f32"),
    (32, 32, 16, 4, "f16xf16->f32"),
    (32, 64, 16, 4, "f16xf16->f32"),
    (64, 32, 16, 4, "f16xf16->f32"),
    (64, 64, 16, 4, "f16xf16->f32"),
    # nsg = 8
    (32, 64, 16, 8, "f16xf16->f32"),
    (64, 32, 16, 8, "f16xf16->f32"),
    (64, 64, 16, 8, "f16xf16->f32"),
    (64, 128, 16, 8, "f16xf16->f32"),
    (128, 64, 16, 8, "f16xf16->f32"),
    # dtype cross-checks (verify whether f32 / bf16 share the NAX 16x16 layout)
    (16, 16, 16, 1, "f32xf32->f32"),
    (32, 32, 16, 4, "f32xf32->f32"),
    (16, 16, 16, 1, "bf16xbf16->f32"),
)

# (O, W, H, N, nsg, dtype_spec): covers aligned, ragged, multi-batch, and nsg in {1, 2, 4, 8}.
NAX_CONV2D_CASES: tuple[tuple[int, int, int, int, int, str], ...] = (
    (16, 4, 4, 1, 1, "f16xf16->f32"),
    (16, 8, 4, 1, 2, "f16xf16->f32"),
    (32, 8, 8, 1, 2, "f16xf16->f32"),
    (16, 8, 8, 1, 4, "f16xf16->f32"),
    (32, 8, 8, 1, 4, "f16xf16->f32"),
    (16, 4, 4, 2, 2, "f16xf16->f32"),
    (8, 5, 3, 1, 1, "f16xf16->f32"),
    (32, 16, 8, 1, 8, "f16xf16->f32"),
    (16, 4, 4, 1, 1, "f32xf32->f32"),
    (16, 4, 4, 1, 1, "bf16xbf16->f32"),
)


def detect_nax_host() -> dict:
    """Detect local Apple Silicon GPU family, macOS build, and NAX capability without crashing."""
    info: dict = {
        "chip": "",
        "family": "",
        "family_number": None,
        "macos": "",
        "os_build": "",
        "is_nax": False,
        "metal_available": False,
    }
    try:
        from airlean.hw.registry import is_nax_build, norm_family
        from airlean.tools import doctor

        fam, mac, bld, chip = doctor.current_build()
        info["chip"] = chip
        info["family"] = norm_family(fam) if fam else ""
        info["macos"] = mac
        info["os_build"] = bld
        if info["family"].startswith("Apple") and info["family"][5:].isdigit():
            info["family_number"] = int(info["family"][5:])
        info["metal_available"] = bool(chip and info["family"])
        info["is_nax"] = bool(info["metal_available"] and is_nax_build((fam, mac, bld, chip)))
        return info
    except Exception as exc:  # noqa: BLE001 - stay portable on non-Metal / minimal hosts
        info["error"] = f"{type(exc).__name__}: {exc}"
        return info


def _encode_input(arr_f32: np.ndarray, msl_ty: str) -> tuple[np.ndarray, np.ndarray]:
    if msl_ty == "float":
        x = arr_f32.astype(np.float32)
        return x, x
    if msl_ty == "half":
        x = arr_f32.astype(np.float16)
        return x, x.astype(np.float32)
    if msl_ty == "bfloat":
        u = _f32_to_bf16(arr_f32)
        return u, _bf16_to_f32(u)
    raise ValueError(f"unsupported MSL type: {msl_ty}")


def _matmul_dump_src(ta: str, tb: str, tc: str, m: int, n: int, k: int, nsg: int, cap_slots: int) -> str:
    return (
        "#include <metal_stdlib>\n"
        "#include <metal_tensor>\n"
        "#include <MetalPerformancePrimitives/MetalPerformancePrimitives.h>\n"
        "using namespace metal;\n"
        "using namespace mpp::tensor_ops;\n"
        f"kernel void nax_mm_dump(device {ta}* a [[buffer(0)]], device {tb}* b [[buffer(1)]], "
        f"device float* dump [[buffer(2)]], device {tc}* c [[buffer(3)]], "
        "uint tid [[thread_index_in_threadgroup]]) {\n"
        f"  auto A = tensor<device {ta}, dextents<int32_t, 2>, tensor_inline>(a, dextents<int32_t, 2>({k}, {m}));\n"
        f"  auto B = tensor<device {tb}, dextents<int32_t, 2>, tensor_inline>(b, dextents<int32_t, 2>({n}, {k}));\n"
        f"  auto C = tensor<device {tc}, dextents<int32_t, 2>, tensor_inline>(c, dextents<int32_t, 2>({n}, {m}));\n"
        f"  constexpr auto desc = matmul2d_descriptor({m}, {n}, {k}, false, false, false);\n"
        f"  matmul2d<desc, execution_simdgroups<{nsg}>> op;\n"
        f"  auto cT = op.template get_destination_cooperative_tensor<decltype(A), decltype(B), {tc}>();\n"
        "  uint cap = cT.get_capacity();\n"
        "  for (uint16_t i = 0; i < cap; ++i) if (cT.is_valid_element(i)) cT[i] = 0;\n"
        "  op.run(A, B, cT);\n"
        f"  for (uint16_t i = 0; i < cap && i < {cap_slots}; ++i) {{\n"
        f"    device float* r = dump + (tid * {cap_slots} + i) * 5;\n"
        "    bool v = cT.is_valid_element(i);\n"
        "    auto idx = cT.get_multidimensional_index(i);\n"
        "    r[0] = v ? 1.0f : 0.0f;\n"
        "    r[1] = float(idx[0]);\n"
        "    r[2] = float(idx[1]);\n"
        "    r[3] = v ? float(cT[i]) : -1.0f;\n"
        "    r[4] = float(cap);\n"
        "  }\n"
        "  cT.store(C);\n"
        "}\n"
    )


def _conv2d_dump_src(
    ta: str, tw: str, td: str, out_c: int, w: int, h: int, batch: int, in_c: int, nsg: int, cap_slots: int
) -> str:
    return (
        "#include <metal_stdlib>\n"
        "#include <metal_tensor>\n"
        "#include <MetalPerformancePrimitives/MetalPerformancePrimitives.h>\n"
        "using namespace metal;\n"
        "using namespace mpp::tensor_ops;\n"
        "using ext4 = dextents<int32_t, 4>;\n"
        "using str4 = array<int, 4>;\n"
        f"kernel void nax_conv_dump(device {ta}* a [[buffer(0)]], device {tw}* wbuf [[buffer(1)]], "
        f"device {td}* c [[buffer(2)]], device int* dump_i [[buffer(3)]], "
        "device float* dump_f [[buffer(4)]], uint tid [[thread_index_in_threadgroup]]) {\n"
        f"  auto A = tensor<device {ta}, ext4, tensor_inline>(a, ext4({in_c}, {w}, {h}, {batch}), "
        f"str4{{1, {in_c}, {in_c * w}, {in_c * w * h}}});\n"
        f"  auto W = tensor<device {tw}, ext4, tensor_inline>(wbuf, ext4({out_c}, {in_c}, 1, 1), "
        f"str4{{1, {out_c}, {out_c * in_c}, {out_c * in_c}}});\n"
        f"  auto D = tensor<device {td}, ext4, tensor_inline>(c, ext4({out_c}, {w}, {h}, {batch}), "
        f"str4{{1, {out_c}, {out_c * w}, {out_c * w * h}}});\n"
        f"  constexpr auto desc = convolution2d_descriptor(int4({out_c}, {w}, {h}, {batch}), "
        f"int4({in_c}, {w}, {h}, {batch}), int2(1, 1), "
        "convolution2d_activation_layout::nhwc, convolution2d_weights_layout::hwio, "
        "int2(1, 1), int2(1, 1), 1, false, convolution2d_descriptor::mode::multiply);\n"
        f"  convolution2d<desc, execution_simdgroups<{nsg}>> op;\n"
        "  op.set_offsets(int2(0, 0));\n"
        f"  auto cT = op.template get_destination_cooperative_tensor<decltype(A), decltype(W), {td}>();\n"
        "  uint cap = cT.get_capacity();\n"
        "  op.run(A, W, cT);\n"
        "  cT.store(D);\n"
        f"  for (uint16_t i = 0; i < cap && i < {cap_slots}; ++i) {{\n"
        f"    uint slot = tid * {cap_slots} + i;\n"
        "    bool v = cT.is_valid_element(i);\n"
        "    auto idx = cT.get_multidimensional_index(i);\n"
        "    dump_i[slot * 6 + 0] = v ? 1 : 0;\n"
        "    dump_i[slot * 6 + 1] = int(idx[0]);\n"
        "    dump_i[slot * 6 + 2] = int(idx[1]);\n"
        "    dump_i[slot * 6 + 3] = int(idx[2]);\n"
        "    dump_i[slot * 6 + 4] = int(idx[3]);\n"
        "    dump_i[slot * 6 + 5] = int(cap);\n"
        "    dump_f[slot] = v ? float(cT[i]) : -1.0f;\n"
        "  }\n"
        "}\n"
    )


def _deduce_block_grid(lanes: dict[int, list[list[int]]], r_dim: int, c_dim: int, nsg: int, tile: int) -> dict:
    """Summarize which (tile x tile) blocks each SIMD-group owns and infer (gr, gc) if regular."""
    sg_blocks: dict[str, list[list[int]]] = {}
    sg_bboxes: dict[str, list[int]] = {}
    for sg in range(nsg):
        seen: list[list[int]] = []
        seen_set: set[tuple[int, int]] = set()
        r_min, r_max, c_min, c_max = r_dim, -1, c_dim, -1
        for lane in range(32):
            for row, col in lanes.get(sg * 32 + lane, ()):
                r_min = min(r_min, row)
                r_max = max(r_max, row)
                c_min = min(c_min, col)
                c_max = max(c_max, col)
                blk = (row // tile, col // tile)
                if blk not in seen_set:
                    seen_set.add(blk)
                    seen.append([blk[0], blk[1]])
        sg_blocks[str(sg)] = seen
        sg_bboxes[str(sg)] = [r_min, r_max, c_min, c_max] if r_max >= 0 else []

    inferred_grid: list[int] | None = None
    grid_pattern: str | None = None
    nb_r, nb_c = r_dim // tile, c_dim // tile
    if r_dim % tile == 0 and c_dim % tile == 0 and nb_r > 0 and nb_c > 0:
        for gr in range(1, nsg + 1):
            if nsg % gr != 0:
                continue
            gc = nsg // gr
            if nb_r % gr != 0 or nb_c % gc != 0:
                continue
            # Check round-robin modulo grid: sg = sr * gc + sc owns blocks (br % gr == sr, bc % gc == sc)
            rr_ok = True
            cont_ok = True
            for sg in range(nsg):
                sr, sc = divmod(sg, gc)
                blks = {(b[0], b[1]) for b in sg_blocks[str(sg)]}
                want_rr = {(br, bc) for br in range(sr, nb_r, gr) for bc in range(sc, nb_c, gc)}
                want_cont = {
                    (br, bc)
                    for br in range(sr * (nb_r // gr), (sr + 1) * (nb_r // gr))
                    for bc in range(sc * (nb_c // gc), (sc + 1) * (nb_c // gc))
                }
                if blks != want_rr:
                    rr_ok = False
                if blks != want_cont:
                    cont_ok = False
            if rr_ok:
                inferred_grid = [gr, gc]
                grid_pattern = "round_robin"
                break
            if cont_ok:
                inferred_grid = [gr, gc]
                grid_pattern = "contiguous"
                break

    return {
        "tile_size": tile,
        "inferred_grid": inferred_grid,
        "grid_pattern": grid_pattern,
        "sg_bboxes": sg_bboxes,
        "sg_blocks": sg_blocks,
    }


def _apple9_conv_layout(out_c: int, w: int, h: int, batch: int, nsg: int, tid: int) -> list[list[int]] | None:
    """Reference Apple9 `convLayout` (mirrors `lean/AIRLean/Sem/Tensor.lean::convLayout`)."""
    if nsg == 0 or (nsg & (nsg - 1)) != 0 or tid >= nsg * 32 or w == 0:
        return None
    pw = 1 << (min(w, 8).bit_length() - 1)
    ph = 8 // pw
    bx = (w + pw - 1) // pw
    by = (h + ph - 1) // ph
    gx = min(nsg, bx)
    gy = min(nsg // gx, by)
    if gy == 0:
        return None
    gx = (nsg + gy - 1) // gy
    sx, sy = (tid // 32) // gy, (tid // 32) % gy
    cx, cy = (bx + gx - 1) // gx, (by + gy - 1) // gy
    tx, ty = (2, min(2, by)) if cx >= 2 else (1, min(4, cy))
    if tx == 0 or ty == 0:
        return None
    nxt = ((bx + tx - 1) // tx + gx - 1) // gx
    nyt = ((by + ty - 1) // ty + gy - 1) // gy
    lane = tid % 32
    q = lane >> 2
    fr = (q & 4) + ((lane >> 1) % 4)
    fc = (q & 2) * 2 + (lane & 1) * 2
    oc_pad = ((out_c + 7) // 8) * 8
    out: list[list[int]] = []
    for n_i in range(batch):
        for ky in range(nyt):
            for kx in range(nxt):
                for yy in range(ty):
                    for xx in range(tx):
                        x = ((kx * gx + sx) * tx + xx) * pw + (fr % pw)
                        y = ((ky * gy + sy) * ty + yy) * ph + (fr // pw)
                        for o in range(fc, oc_pad, 8):
                            for j in range(2):
                                v = 1 if (x < w and y < h and (o + j) < out_c) else 0
                                out.append([o + j, x, y, n_i, v])
    return out


def _probe_matmul_case(
    g,
    r_dim: int,
    c_dim: int,
    k_dim: int,
    nsg: int,
    dtype_spec: str,
    *,
    full_dump: bool = False,
) -> dict:
    ta, tb, tc = _DTYPE_SPECS[dtype_spec]
    nthreads = 32 * nsg
    cap_slots = max(64, ((r_dim * c_dim) // nthreads) * 2)
    src = _matmul_dump_src(ta, tb, tc, r_dim, c_dim, k_dim, nsg, cap_slots)

    # Construct exact integer inputs with only 2 nonzero K terms:
    # C[m, n] = m * 256 + n (exact in fp16/bf16/fp32 inputs and fp32 accumulator, unique per (m, n)).
    a_f32 = np.zeros((r_dim, k_dim), np.float32)
    b_f32 = np.zeros((k_dim, c_dim), np.float32)
    for m in range(r_dim):
        a_f32[m, 0] = float(m)
        a_f32[m, 1] = 1.0
    for n in range(c_dim):
        b_f32[0, n] = 256.0
        b_f32[1, n] = float(n)
    a_buf, a_ref = _encode_input(a_f32, ta)
    b_buf, b_ref = _encode_input(b_f32, tb)
    ref = a_ref @ b_ref

    dump_buf = np.zeros(nthreads * cap_slots * 5, np.float32)
    c_buf = np.zeros(r_dim * c_dim, np.float32)
    res = g.run(src, "nax_mm_dump", (1,), (nthreads,), [a_buf, b_buf, dump_buf, c_buf], kind="threadgroups", std="4.0")
    if not res.ok:
        return {
            "shape": [r_dim, c_dim],
            "k": k_dim,
            "nsg": nsg,
            "dtype": dtype_spec,
            "status": res.status,
            "error": res.error[:1500],
        }

    d = res.bufs[2].reshape(nthreads, cap_slots, 5)
    caps = {int(d[t, 0, 4]) for t in range(nthreads)}
    cap = int(d[0, 0, 4])
    truncated = cap > cap_slots
    n_read = min(cap, cap_slots)

    lanes: dict[int, list[list[int]]] = {}
    cover = np.zeros((r_dim, c_dim), int)
    ok_values = True
    all_valid = True
    oob_valid = False
    for t in range(nthreads):
        ent: list[list[int]] = []
        for i in range(n_read):
            v, i0, i1, val, _ = d[t, i]
            if v:
                n_, m_ = int(i0), int(i1)
                ent.append([m_, n_])
                if 0 <= m_ < r_dim and 0 <= n_ < c_dim:
                    cover[m_, n_] += 1
                    if val != float(ref[m_, n_]):
                        ok_values = False
                else:
                    oob_valid = True
                    ok_values = False
            else:
                all_valid = False
        lanes[t] = ent

    c_out = res.bufs[3].reshape(r_dim, c_dim)
    store_ok = bool(np.array_equal(c_out, ref))
    each_once = bool(not oob_valid and (cover == 1).all())
    uniform_cap = len(caps) == 1
    invariants_ok = bool(not truncated and uniform_cap and each_once and ok_values and store_ok)

    apple9_frac = _formula({t: [(rc[0], rc[1]) for rc in ent] for t, ent in lanes.items()}, r_dim, c_dim, nsg)[
        "simdgroup_matrix_mapping_fraction"
    ]
    out: dict = {
        "shape": [r_dim, c_dim],
        "k": k_dim,
        "nsg": nsg,
        "dtype": dtype_spec,
        "status": "ok",
        "capacity_per_thread": cap,
        "truncated": truncated,
        "uniform_capacity": uniform_cap,
        "all_elements_valid": all_valid,
        "each_element_owned_once": each_once,
        "values_match_index": ok_values,
        "store_matches_reference": store_ok,
        "invariants_ok": invariants_ok,
        "simdgroup_matrix_mapping_fraction": apple9_frac,
        "grid_16x16": _deduce_block_grid(lanes, r_dim, c_dim, nsg, 16),
        "grid_8x8": _deduce_block_grid(lanes, r_dim, c_dim, nsg, 8),
        "sg0_lane_map": {str(lane): lanes[lane] for lane in range(min(32, nthreads))},
        "sg_first_lane_map": {str(sg): lanes[sg * 32] for sg in range(nsg)},
    }
    if full_dump:
        out["all_threads_lane_map"] = {str(t): lanes[t] for t in range(nthreads)}
    return out


def _probe_conv2d_case(
    g,
    out_c: int,
    w: int,
    h: int,
    batch: int,
    nsg: int,
    dtype_spec: str,
    *,
    full_dump: bool = False,
) -> dict:
    ta, tw, td = _DTYPE_SPECS[dtype_spec]
    in_c = 8
    nthreads = 32 * nsg
    cap_slots = max(64, ((max(out_c, 16) * max(w * h, 16) * batch) // nthreads) * 4)
    src = _conv2d_dump_src(ta, tw, td, out_c, w, h, batch, in_c, nsg, cap_slots)

    # Exact integer 1x1 conv2d: D[n, y, x, o] = (o + 1) + 128*x + 4096*y + 32768*n.
    # For bfloat (8-bit mantissa), keep factors small enough to avoid rounding in inputs.
    a_f32 = np.zeros((batch, h, w, in_c), np.float32)
    w_f32 = np.zeros((1, 1, in_c, out_c), np.float32)
    for n_i in range(batch):
        for y in range(h):
            for x in range(w):
                a_f32[n_i, y, x, 0] = 1.0
                a_f32[n_i, y, x, 1] = float(x)
                a_f32[n_i, y, x, 2] = float(y)
                a_f32[n_i, y, x, 3] = float(n_i)
    for o in range(out_c):
        w_f32[0, 0, 0, o] = float(o + 1)
        w_f32[0, 0, 1, o] = 64.0
        w_f32[0, 0, 2, o] = 1024.0
        w_f32[0, 0, 3, o] = 16384.0
    a_buf, a_ref = _encode_input(a_f32, ta)
    w_buf, w_ref = _encode_input(w_f32, tw)
    ref = np.einsum("nyxc,co->nyxo", a_ref, w_ref[0, 0]).astype(np.float32)

    c_buf = np.zeros((batch, h, w, out_c), np.float32)
    dump_i = np.zeros(nthreads * cap_slots * 6, np.int32)
    dump_f = np.zeros(nthreads * cap_slots, np.float32)
    res = g.run(
        src,
        "nax_conv_dump",
        (1,),
        (nthreads,),
        [a_buf, w_buf, c_buf, dump_i, dump_f],
        kind="threadgroups",
        std="4.0",
    )
    if not res.ok:
        return {
            "dst_shape_owhn": [out_c, w, h, batch],
            "nsg": nsg,
            "dtype": dtype_spec,
            "status": res.status,
            "error": res.error[:1500],
        }

    di = res.bufs[3].reshape(nthreads, cap_slots, 6)
    df = res.bufs[4].reshape(nthreads, cap_slots)
    caps = {int(di[t, 0, 5]) for t in range(nthreads)}
    cap = int(di[0, 0, 5])
    truncated = cap > cap_slots
    n_read = min(cap, cap_slots)

    lanes: dict[int, list[list[int]]] = {}
    cover = np.zeros((out_c, w, h, batch), int)
    ok_values = True
    oob_valid = False
    invalid_all_oob = True
    valid_count = 0
    invalid_count = 0
    apple9_hits = 0
    apple9_total = 0

    for t in range(nthreads):
        ent: list[list[int]] = []
        a9 = _apple9_conv_layout(out_c, w, h, batch, nsg, t)
        for i in range(n_read):
            v, o_i, x_i, y_i, n_i, _ = (int(x) for x in di[t, i])
            ent.append([o_i, x_i, y_i, n_i, v])
            if a9 is not None and i < len(a9):
                apple9_total += 1
                if [o_i, x_i, y_i, n_i, v] == a9[i]:
                    apple9_hits += 1
            in_bounds = 0 <= o_i < out_c and 0 <= x_i < w and 0 <= y_i < h and 0 <= n_i < batch
            if v:
                valid_count += 1
                if in_bounds:
                    cover[o_i, x_i, y_i, n_i] += 1
                    if float(df[t, i]) != float(ref[n_i, y_i, x_i, o_i]):
                        ok_values = False
                else:
                    oob_valid = True
                    ok_values = False
            else:
                invalid_count += 1
                if in_bounds:
                    invalid_all_oob = False
        lanes[t] = ent

    c_out = res.bufs[2].reshape(batch, h, w, out_c)
    store_ok = bool(np.array_equal(c_out, ref))
    each_once = bool(not oob_valid and (cover == 1).all())
    uniform_cap = len(caps) == 1
    invariants_ok = bool(not truncated and uniform_cap and each_once and ok_values and store_ok)
    a9_frac = (apple9_hits / apple9_total) if apple9_total > 0 else None

    out: dict = {
        "dst_shape_owhn": [out_c, w, h, batch],
        "nsg": nsg,
        "dtype": dtype_spec,
        "status": "ok",
        "capacity_per_thread": cap,
        "truncated": truncated,
        "uniform_capacity": uniform_cap,
        "valid_count": valid_count,
        "invalid_count": invalid_count,
        "each_valid_element_owned_once": each_once,
        "invalid_elements_out_of_bounds": invalid_all_oob,
        "values_match_index": ok_values,
        "store_matches_reference": store_ok,
        "invariants_ok": invariants_ok,
        "apple9_conv_layout_match_fraction": a9_frac,
        "sg0_lane_map": {str(lane): lanes[lane] for lane in range(min(32, nthreads))},
        "sg_first_lane_map": {str(sg): lanes[sg * 32] for sg in range(nsg)},
    }
    if full_dump:
        out["all_threads_lane_map"] = {str(t): lanes[t] for t in range(nthreads)}
    return out


def nax_coop_tensor_probe(
    g=None,
    *,
    cases: tuple[tuple[int, int, int, int, str], ...] = NAX_MATMUL_CASES,
    full_dump: bool = False,
) -> dict:
    """Dump & verify `matmul2d` cooperative_tensor `(R, C, nsg, lane, elem_idx) -> (row, col)` tables."""
    g = g or gpu()
    results: dict[str, dict] = {}
    for r_dim, c_dim, k_dim, nsg, dtype_spec in cases:
        key = f"{r_dim}x{c_dim}_{nsg}sg_{dtype_spec}"
        results[key] = _probe_matmul_case(g, r_dim, c_dim, k_dim, nsg, dtype_spec, full_dump=full_dump)

    base_key = "16x16_1sg_f16xf16->f32"
    base_tile = (
        results.get(base_key, {}).get("sg0_lane_map")
        if results.get(base_key, {}).get("status") == "ok"
        else None
    )
    tile_periodic: bool | None = None
    if isinstance(base_tile, dict):
        base_sets = {int(ln): {(rc[0], rc[1]) for rc in coords} for ln, coords in base_tile.items()}
        periodic_ok = True
        for ent in results.values():
            if ent.get("status") != "ok" or ent.get("dtype") != "f16xf16->f32":
                continue
            for ln_s, coords in ent.get("sg0_lane_map", {}).items():
                want = base_sets.get(int(ln_s), set())
                by_blk: dict[tuple[int, int], set[tuple[int, int]]] = {}
                for row, col in coords:
                    by_blk.setdefault((row // 16, col // 16), set()).add((row % 16, col % 16))
                if not by_blk or any(local != want for local in by_blk.values()):
                    periodic_ok = False
                    break
            if not periodic_ok:
                break
        tile_periodic = periodic_ok

    deduced_grids_16: dict[str, list[int] | None] = {}
    deduced_grids_8: dict[str, list[int] | None] = {}
    for ent in results.values():
        if ent.get("status") == "ok" and ent.get("dtype") == "f16xf16->f32":
            r_d, c_d = ent["shape"]
            nsg_d = ent["nsg"]
            k_grid = f"{r_d}x{c_d}x{nsg_d}"
            deduced_grids_16[k_grid] = ent["grid_16x16"]["inferred_grid"]
            deduced_grids_8[k_grid] = ent["grid_8x8"]["inferred_grid"]

    ok_cases = sum(1 for ent in results.values() if ent.get("status") == "ok")
    all_inv = ok_cases == len(results) and all(ent.get("invariants_ok") is True for ent in results.values())
    f16_base_frac = results.get(base_key, {}).get("simdgroup_matrix_mapping_fraction")

    return {
        "cases": results,
        "summary": {
            "total_cases": len(results),
            "ok_cases": ok_cases,
            "all_invariants_ok": all_inv,
            "tile_16x16_periodic_all_f16": tile_periodic,
            "base_tile_16x16_f16": base_tile,
            "deduced_sg_grids_16x16": deduced_grids_16,
            "deduced_sg_grids_8x8": deduced_grids_8,
            "simdgroup_matrix_mapping_fraction_f16_16x16": f16_base_frac,
            "lean_table_ready": bool(all_inv and tile_periodic is True),
        },
    }


def nax_conv2d_probe(
    g=None,
    *,
    cases: tuple[tuple[int, int, int, int, int, str], ...] = NAX_CONV2D_CASES,
    full_dump: bool = False,
) -> dict:
    """Dump & verify `convolution2d` cooperative destination `(o, x, y, n, valid)` tables."""
    g = g or gpu()
    results: dict[str, dict] = {}
    for out_c, w, h, batch, nsg, dtype_spec in cases:
        key = f"{out_c}x{w}x{h}x{batch}_{nsg}sg_{dtype_spec}"
        results[key] = _probe_conv2d_case(g, out_c, w, h, batch, nsg, dtype_spec, full_dump=full_dump)

    ok_cases = sum(1 for ent in results.values() if ent.get("status") == "ok")
    all_inv = ok_cases == len(results) and all(ent.get("invariants_ok") is True for ent in results.values())
    a9_fracs = [
        ent["apple9_conv_layout_match_fraction"]
        for ent in results.values()
        if isinstance(ent.get("apple9_conv_layout_match_fraction"), (int, float))
    ]
    return {
        "cases": results,
        "summary": {
            "total_cases": len(results),
            "ok_cases": ok_cases,
            "all_invariants_ok": all_inv,
            "apple9_conv_layout_match_min": min(a9_fracs) if a9_fracs else None,
            "lean_table_ready": bool(all_inv),
        },
    }


def nax_probe(
    *,
    require_nax: bool = True,
    dry_run: bool = False,
    only: str | None = None,
    full_dump: bool = False,
    host: dict | None = None,
) -> dict:
    """Portable NAX (Apple10/Apple11) cooperative_tensor & convolution2d layout probe.

    On non-NAX Macs (Apple7/8/9, M1-M4) with `require_nax=True`, returns a clean
    `status="skipped_non_nax"` report without failing or assuming unmeasured layouts.
    Pass `require_nax=False` (`--force`) to execute the shaders on a non-NAX Metal 4 GPU for
    baseline cross-checking, or `dry_run=True` to inspect the probe matrix offline.
    """
    host_info = host if host is not None else detect_nax_host()
    base_rec = {
        "tensor_nax": bool(host_info.get("is_nax")),
        "nax_coop_tensor_layout_verified": False,
        "nax_conv2d_layout_verified": False,
        "note": (
            "Keep nax_coop_tensor_layout_verified and nax_conv2d_layout_verified false until the "
            "dumped NAX layout tables are encoded in lean/AIRLean/Sem/Tensor.lean and verified "
            "bit-exact against NAX hardware (see docs/apple-gpu.md section 7)."
        ),
    }

    if dry_run:
        return {
            "schema_version": 1,
            "probe": "nax_tensor_layout",
            "status": "dry_run",
            "host": host_info,
            "planned_matmul_cases": [
                {"shape": [r, c], "k": k, "nsg": nsg, "dtype": dt} for r, c, k, nsg, dt in NAX_MATMUL_CASES
            ],
            "planned_conv2d_cases": [
                {"dst_shape_owhn": [o, w, h, b], "nsg": nsg, "dtype": dt} for o, w, h, b, nsg, dt in NAX_CONV2D_CASES
            ],
            "profile_hooks_recommendation": base_rec,
        }

    if not host_info.get("metal_available"):
        return {
            "schema_version": 1,
            "probe": "nax_tensor_layout",
            "status": "skipped_no_metal",
            "host": host_info,
            "reason": "No Apple Silicon Metal device detected; run on an Apple10/Apple11 (M5/M6) Mac.",
            "profile_hooks_recommendation": base_rec,
        }

    if require_nax and not host_info.get("is_nax"):
        return {
            "schema_version": 1,
            "probe": "nax_tensor_layout",
            "status": "skipped_non_nax",
            "host": host_info,
            "reason": (
                f"{host_info.get('chip') or 'This host'} ({host_info.get('family') or 'unknown'}) "
                "is not a NAX GPU (Apple10/Apple11 required for 16x16 NAX layout measurement; "
                "pass --force to run a baseline Metal 4 dump on this GPU)."
            ),
            "profile_hooks_recommendation": base_rec,
        }

    g = gpu()
    out: dict = {
        "schema_version": 1,
        "probe": "nax_tensor_layout",
        "status": "ok",
        "host": host_info,
        "forced": bool(not host_info.get("is_nax")),
        "profile_hooks_recommendation": base_rec,
    }
    if only in (None, "coop"):
        out["cooperative_tensor"] = nax_coop_tensor_probe(g, full_dump=full_dump)
    if only in (None, "conv2d"):
        out["convolution2d"] = nax_conv2d_probe(g, full_dump=full_dump)
    return out


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(
        description=(
            "Metal 4 tensor probes: run legacy layout/numerics/exact_types probes by default, "
            "or pass --nax to run the portable Apple10/Apple11 NAX cooperative_tensor & convolution2d probe."
        )
    )
    ap.add_argument(
        "--nax",
        action="store_true",
        help="Run the portable NAX (Apple10/Apple11) cooperative_tensor & convolution2d layout probe.",
    )
    ap.add_argument(
        "--force",
        action="store_true",
        help="With --nax, run GPU shaders even on non-NAX Macs (Apple7/8/9) for baseline cross-checking.",
    )
    ap.add_argument(
        "--dry-run",
        action="store_true",
        help="With --nax, print detected host info and the planned probe matrix without dispatching GPU work.",
    )
    ap.add_argument(
        "--only",
        choices=("coop", "conv2d"),
        default=None,
        help="With --nax, run only the cooperative_tensor (matmul2d) or convolution2d probe subset.",
    )
    ap.add_argument(
        "--full-dump",
        action="store_true",
        help="With --nax, include full per-thread coordinate maps for all threads (larger JSON).",
    )
    ap.add_argument(
        "-o",
        "--out",
        type=Path,
        default=None,
        help="Write JSON output to FILE instead of stdout.",
    )
    args = ap.parse_args(argv)

    result = (
        nax_probe(
            require_nax=not args.force,
            dry_run=args.dry_run,
            only=args.only,
            full_dump=args.full_dump,
        )
        if args.nax
        else run_all()
    )
    text = json.dumps(result, indent=2) + "\n"
    if args.out is not None:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_text(text, encoding="utf-8")
        print(f"tensor probe: wrote {args.out} (status={result.get('status', 'ok')})", file=sys.stderr)
    else:
        print(text, end="")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
