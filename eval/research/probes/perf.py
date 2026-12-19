"""Calibration of the performance channel's access counts (docs/apple-gpu.md section 11):
GPU time against the lane stride of device loads (64-byte segments per SIMD access) and of
threadgroup loads (words mod 32). Medians of 5 runs after a warm-up; a shared machine makes the
times approximate, so the probe reports ratios to stride 1 as well."""
from __future__ import annotations

import statistics

import numpy as np

from eval.research.harness import gpu

HDR = "#include <metal_stdlib>\nusing namespace metal;\n"

DEVICE = HDR + r"""
kernel void dev_stride(device const float* x [[buffer(0)]], device float* y [[buffer(1)]],
                       constant uint& s [[buffer(2)]], uint i [[thread_position_in_grid]]) {
  y[i] = x[i * s];        // one load per thread, every byte at most once: no cache reuse
}
"""

THREADGROUP = HDR + r"""
kernel void tg_stride(device float* y [[buffer(0)]], constant uint& s [[buffer(1)]],
                      uint l [[thread_position_in_threadgroup]], uint i [[thread_position_in_grid]]) {
  threadgroup float t[8192];                                                  // 32 KiB
  for (uint j = 0; j < 8; ++j) t[l * 8u + j] = float(l + j);
  threadgroup_barrier(mem_flags::mem_threadgroup);
  float acc = 0.0f;
  for (uint k = 0; k < 4096; ++k) acc += t[(l * s + k) & 8191u];
  y[i] = acc;
}
"""

STRIDES = (1, 2, 3, 4, 8, 16, 17, 32, 33, 64)


def _median_ms(src, kernel, grid, tg, bufs, s, runs=5):
    g = gpu()
    sb = {len(bufs): np.uint32(s).tobytes()}
    g.run(src, kernel, grid, tg, bufs, setbytes=sb)            # warm-up
    ts = []
    for _ in range(runs):
        r = g.run(src, kernel, grid, tg, bufs, setbytes=sb)
        if not r.ok:
            return None
        ts.append(r.gpu_s * 1e3)
    return statistics.median(ts)


def _table(ms: dict, extra) -> dict:
    base = ms[1]
    return {str(s): {"ms": round(t, 4), "vs_stride_1": round(t / base, 2), **extra(s)}
            for s, t in ms.items() if t is not None}


def device_stride():
    """One float load per thread, lanes `s` floats apart, over a 64 MiB source (16M / s
    threads, so no byte is loaded twice). The 64-byte segments of one SIMD access (counted by the
    performance channel) are 2, 4, 8, 16, then 32; time is reported per SIMD access."""
    x = np.ones(1 << 24, np.float32)
    out = {}
    for s in STRIDES:
        n = (1 << 24) // s
        t = _median_ms(DEVICE, "dev_stride", (n,), (256,), [x, np.zeros(n, np.float32)], s)
        out[s] = None if t is None else t * 1e6 / (n // 32)
    base = out[1]
    return {str(s): {"ns_per_simd_access": round(t, 3), "vs_stride_1": round(t / base, 2),
                     "segments_per_simd_access": len({lane * s * 4 // 64 for lane in range(32)})}
            for s, t in out.items() if t is not None}


def tg_stride():
    """160 threadgroups of 1024 threads, 4096 threadgroup loads each, lanes `s` words apart:
    distinct words per SIMD access on one word mod 32 when s is a multiple of 32."""
    n = 160 * 1024
    y = np.zeros(n, np.float32)
    ms = {s: _median_ms(THREADGROUP, "tg_stride", (n,), (1024,), [y], s) for s in STRIDES}
    return _table(ms, lambda s: {"same_word_mod_32": len({lane * s % 32 for lane in range(32)}) == 1})
