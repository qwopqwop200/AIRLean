"""Q5 atomics: float atomic add (rounding, order nondeterminism, denormals), 64-bit atomics,
misaligned atomic and plain accesses."""
from __future__ import annotations

import numpy as np

from research.harness import gpu

HDR = "#include <metal_stdlib>\nusing namespace metal;\n"

SRC = HDR + r"""
kernel void fadd_all(device atomic_float* acc [[buffer(0)]], device const float* x [[buffer(1)]],
                     uint i [[thread_position_in_grid]]) {
  atomic_fetch_add_explicit(acc, x[i], memory_order_relaxed);
}
// one thread adds sequentially: is each atomic add a correctly rounded fp32 add (with FTZ)?
kernel void fadd_seq(device atomic_float* acc [[buffer(0)]], device const float* x [[buffer(1)]],
                     constant uint& n [[buffer(2)]], device float* olds [[buffer(3)]]) {
  for (uint i = 0; i < n; ++i) olds[i] = atomic_fetch_add_explicit(acc, x[i], memory_order_relaxed);
}
// misaligned 4-byte atomic: address = base + off bytes
kernel void mis_atomic(device uchar* base [[buffer(0)]], constant uint& off [[buffer(2)]]) {
  device atomic_uint* p = (device atomic_uint*)(base + off);
  atomic_fetch_add_explicit(p, 0x01010101u, memory_order_relaxed);
}
kernel void mis_load(device uchar* base [[buffer(0)]], device uint* o [[buffer(1)]], constant uint& off [[buffer(2)]]) {
  o[0] = *(device uint*)(base + off);
  o[1] = as_type<uint>(((device float4*)(base + off))->y);
  o[2] = (uint)*(device ushort*)(base + off + 1);
}
kernel void mis_store(device uchar* base [[buffer(0)]], constant uint& off [[buffer(2)]]) {
  *(device uint*)(base + off) = 0xAABBCCDDu;
}
"""

SRC64 = HDR + r"""
kernel void u64(device atomic_ulong* a [[buffer(0)]], device const ulong* x [[buffer(1)]], uint i [[thread_position_in_grid]]) {
  atomic_max_explicit(&a[0], x[i], memory_order_relaxed);
  atomic_min_explicit(&a[1], x[i], memory_order_relaxed);
}
"""
SRC64_ADD = HDR + r"""
kernel void u64add(device atomic_ulong* a [[buffer(0)]], device const ulong* x [[buffer(1)]], uint i [[thread_position_in_grid]]) {
  atomic_fetch_add_explicit(&a[0], x[i], memory_order_relaxed);
}
"""


def float_add(n=1 << 18, reps=8):
    g = gpu()
    rng = np.random.default_rng(5)
    x = (rng.standard_normal(n) * np.exp2(rng.integers(-10, 10, n))).astype(np.float32)
    sums = set()
    for _ in range(reps):
        r = g.run(SRC, "fadd_all", (n,), (256,), [np.zeros(1, np.float32), x])
        sums.add(float(r.bufs[0][0]))
    out = {"device_float_atomic_add_distinct_results_over_runs": len(sums), "runs": reps,
           "spread": float(max(sums) - min(sums)), "exact_sum": float(np.sum(x.astype(np.float64)))}
    # sequential single thread: compare each step with fp32 RNE (+FTZ)
    m = 4096
    xs = x[:m].copy()
    xs[:16] = np.ldexp(1.0, -140)       # denormal addends
    r = g.run(SRC, "fadd_seq", (1,), (1,), [np.zeros(1, np.float32), xs, np.array([m], np.uint32),
                                           np.zeros(m, np.float32)])
    acc = np.float32(0)
    olds = r.bufs[3]
    ref = np.zeros(m, np.float32)
    for i in range(m):
        ref[i] = acc
        acc = np.float32(acc + xs[i])
    ref_ftz = np.zeros(m, np.float32)
    acc = np.float32(0)
    for i in range(m):
        ref_ftz[i] = acc
        v = xs[i] if abs(xs[i]) >= 1.1754944e-38 else np.float32(0)
        acc = np.float32(acc + v)
        if abs(acc) < 1.1754944e-38:
            acc = np.float32(0)
    out["sequential_atomic_add_eq_rne"] = float((olds == ref).mean())
    out["sequential_atomic_add_eq_rne_ftz"] = float((olds == ref_ftz).mean())
    out["denormal_addend_result_after_16"] = float(olds[16])
    try:
        g.lib(HDR + "kernel void t(device float* o){ threadgroup atomic_float a; atomic_fetch_add_explicit(&a, 1.0f, memory_order_relaxed); o[0]=1; }")
        out["threadgroup_atomic_float_compiles"] = True
    except Exception:
        out["threadgroup_atomic_float_compiles"] = False
    return out


def atomics64():
    g = gpu()
    rng = np.random.default_rng(6)
    x = rng.integers(0, 1 << 63, 4096, dtype=np.uint64) * 2
    r = g.run(SRC64, "u64", (4096,), (256,), [np.array([0, 0xFFFFFFFFFFFFFFFF], np.uint64), x])
    out = {"ulong_min_max": {"status": r.status, "error": r.error[:300]}}
    if r.ok:
        out["ulong_min_max"]["max_ok"] = bool(r.bufs[0][0] == x.max())
        out["ulong_min_max"]["min_ok"] = bool(r.bufs[0][1] == x.min())
    r = g.run(SRC64_ADD, "u64add", (4096,), (256,), [np.zeros(1, np.uint64), x])
    out["ulong_fetch_add"] = {"status": r.status, "error": r.error[:400]}
    print_dev = g.dev
    out["supports_family_apple8"] = bool(print_dev.supportsFamily_(1008))
    out["supports_family_apple9"] = bool(print_dev.supportsFamily_(1009))
    return out


def misaligned():
    g = gpu()
    out = {}
    for off in (0, 1, 2, 3, 6):
        base = np.zeros(64, np.uint8)
        r = g.run(SRC, "mis_atomic", (1,), (1,), [base, None, np.array([off], np.uint32)])
        b = r.bufs[0] if r.bufs else None
        out[f"atomic_add_offset_{off}"] = {"status": r.status,
                                           "bytes_changed": [int(i) for i in np.nonzero(b)[0]] if b is not None else None}
    pat = np.arange(64, dtype=np.uint8)
    for off in (1, 2, 4, 6):
        r = g.run(SRC, "mis_load", (1,), (1,), [pat, np.zeros(3, np.uint32), np.array([off], np.uint32)])
        o = r.bufs[1]
        out[f"plain_load_offset_{off}"] = {"uint": hex(int(o[0])), "float4.y": hex(int(o[1])),
                                           "ushort_at_off+1": hex(int(o[2])),
                                           "unaligned_expected_uint": hex(int(pat[off:off + 4].view(np.uint32)[0])),
                                           "aligned_down_uint": hex(int(pat[off & ~3:(off & ~3) + 4].view(np.uint32)[0]))}
    for off in (1, 2):
        base = np.zeros(16, np.uint8)
        r = g.run(SRC, "mis_store", (1,), (1,), [base, None, np.array([off], np.uint32)])
        out[f"plain_store_offset_{off}"] = [hex(int(v)) for v in r.bufs[0][:8]]
    return out


def run_all():
    return {"float_add": float_add(), "atomics64": atomics64(), "misaligned": misaligned()}


if __name__ == "__main__":
    import json
    print(json.dumps(run_all(), indent=1))
