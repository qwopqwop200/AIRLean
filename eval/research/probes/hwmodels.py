"""Bit-exact models of operations the Metal spec leaves open (docs/apple-gpu.md 4.4, 4.6, 10).

* ties: which operand `clamp` with constant bounds, `fmedian3`, `simd_max` / `simd_min` and
  `quad_max` / `quad_min` return on +0 / -0 and denormal ties (fp32 and half).
* simd_sums: summation order of float `simd_sum`, `simd_prefix_*_sum`, `quad_sum`, and
  `simd_product` (fp32 and half).
* math16: exhaustive half inputs for exp2, log2, exp, log, sin, cos, rsqrt, sqrt, 1/x, x/y:
  is the GPU result the correctly rounded one?
* math32: sampled fp32 inputs for the hardware exp2 / log2 / rsqrt / rcp (fast division):
  rates of agreement with the correctly rounded result and with simple candidate models.

Each function returns the raw GPU outputs (as hex strings or counts) together with the match
rates of the candidate rules it tests, so that a model is adopted only on a 100% match.
"""
from __future__ import annotations

import itertools

import numpy as np

from eval.research.harness import gpu

HDR = "#include <metal_stdlib>\nusing namespace metal;\n"
rng = np.random.default_rng(4321)

D1 = float(np.ldexp(3.0, -140))      # fp32 denormals
D2 = float(np.ldexp(1.0, -140))
V32 = [-1.0, -D1, -D2, -0.0, 0.0, D2, D1, 1.0, 2.5, float("nan")]
H1 = 3 * 2.0 ** -24                  # half denormals
H2 = 2.0 ** -24
V16 = [-1.0, -H1, -H2, -0.0, 0.0, H2, H1, 1.0, 2.5, float("nan")]


def _hex(a):
    return [hex(int(v)) for v in np.asarray(a).ravel()]


# ----------------------------------------------------------------------------- ties
TIES = HDR + r"""
template <typename T>
void clamps(device const T* a, device const T* b, device T* o, uint i) {
  T x = a[i], y = b[i];
  o[i * 8 + 0] = clamp(x, T(0), T(1));
  o[i * 8 + 1] = clamp(x, T(-0.0), T(1));
  o[i * 8 + 2] = clamp(x, T(-1), T(0));
  o[i * 8 + 3] = clamp(x, T(-1), T(-0.0));
  o[i * 8 + 4] = clamp(x, y, T(1));
  o[i * 8 + 5] = clamp(x, T(-1), y);
  o[i * 8 + 6] = clamp(x, T(-0.0), T(0));
  o[i * 8 + 7] = clamp(x, -y, y);
}
kernel void clamp32(device const float* a [[buffer(0)]], device const float* b [[buffer(1)]],
                    device float* o [[buffer(2)]], uint i [[thread_position_in_grid]]) { clamps(a, b, o, i); }
kernel void clamp16(device const half* a [[buffer(0)]], device const half* b [[buffer(1)]],
                    device half* o [[buffer(2)]], uint i [[thread_position_in_grid]]) { clamps(a, b, o, i); }

template <typename T>
void med(device const T* a, device T* o, uint i) {
  T x = a[3 * i], y = a[3 * i + 1], z = a[3 * i + 2];
  o[i * 4 + 0] = fmedian3(x, y, z);
  o[i * 4 + 1] = fmax3(x, y, z);
  o[i * 4 + 2] = fmin3(x, y, z);
  o[i * 4 + 3] = fmedian3(x, T(0), z);
}
kernel void med32(device const float* a [[buffer(0)]], device float* o [[buffer(1)]],
                  uint i [[thread_position_in_grid]]) { med(a, o, i); }
kernel void med16(device const half* a [[buffer(0)]], device half* o [[buffer(1)]],
                  uint i [[thread_position_in_grid]]) { med(a, o, i); }

template <typename T>
void red(device const T* a, device T* o, uint i) {
  T x = a[i];
  o[i * 4 + 0] = simd_max(x);
  o[i * 4 + 1] = simd_min(x);
  o[i * 4 + 2] = quad_max(x);
  o[i * 4 + 3] = quad_min(x);
}
kernel void red32(device const float* a [[buffer(0)]], device float* o [[buffer(1)]],
                  uint i [[thread_position_in_grid]]) { red(a, o, i); }
kernel void red16(device const half* a [[buffer(0)]], device half* o [[buffer(1)]],
                  uint i [[thread_position_in_grid]]) { red(a, o, i); }
"""


def ties():
    g = gpu()
    out = {}
    for dt, V, tag in ((np.float32, V32, "32"), (np.float16, V16, "16")):
        it = np.uint32 if dt == np.float32 else np.uint16
        a, b = (np.array(v, dt) for v in zip(*itertools.product(V, V)))
        n = len(a)
        r = g.run(TIES, f"clamp{tag}", (n,), (64,), [a, b, np.zeros(n * 8, dt)])
        out[f"clamp{tag}"] = {"a": _hex(a.view(it)), "b": _hex(b.view(it)),
                              "o": _hex(r.bufs[2].view(it))}
        t = np.array(list(itertools.product(V, V, V)), dt)
        n3 = len(t)
        r = g.run(TIES, f"med{tag}", (n3,), (64,), [t.ravel(), np.zeros(n3 * 4, dt)])
        out[f"med{tag}"] = {"in": _hex(t.view(it)), "o": _hex(r.bufs[1].view(it))}
        # reductions: random lanes from V (plus two-value cases), 4096 SIMD-groups
        ng = 4096
        lanes = np.array(V, dt)[rng.integers(0, len(V), ng * 32)]
        # one SIMD-group in four holds only zeros / denormals of both signs (the tie cases)
        small = np.array(V[1:7], dt)
        sel = (np.arange(ng * 32) // 32) % 4 == 0
        lanes[sel] = small[rng.integers(0, len(small), int(sel.sum()))]
        r = g.run(TIES, f"red{tag}", (ng * 32,), (32,), [lanes, np.zeros(ng * 32 * 4, dt)])
        out[f"red{tag}"] = {"in": _hex(lanes.view(it)), "o": _hex(r.bufs[1].view(it))}
    return out


# ----------------------------------------------------------------------------- sums
SUMS = HDR + r"""
template <typename T>
void sums(device const T* a, device T* o, uint i) {
  T x = a[i];
  o[i * 6 + 0] = simd_sum(x);
  o[i * 6 + 1] = simd_prefix_inclusive_sum(x);
  o[i * 6 + 2] = simd_prefix_exclusive_sum(x);
  o[i * 6 + 3] = quad_sum(x);
  o[i * 6 + 4] = simd_product(x);
  o[i * 6 + 5] = quad_prefix_inclusive_sum(x);
}
kernel void sums32(device const float* a [[buffer(0)]], device float* o [[buffer(1)]],
                   uint i [[thread_position_in_grid]]) { sums(a, o, i); }
kernel void sums16(device const half* a [[buffer(0)]], device half* o [[buffer(1)]],
                   uint i [[thread_position_in_grid]]) { sums(a, o, i); }
"""


def simd_sums(ng=4096, grid_extra=0):
    """grid_extra > 0 leaves the last SIMD-group partial (grid not a multiple of 32)."""
    g = gpu()
    out = {}
    for dt, tag in ((np.float32, "32"), (np.float16, "16")):
        it = np.uint32 if dt == np.float32 else np.uint16
        n = ng * 32
        # wide dynamic range so that the summation order changes the rounding
        if dt == np.float32:
            x = (rng.standard_normal(n) * np.exp2(rng.integers(-20, 20, n))).astype(dt)
        else:
            x = (rng.standard_normal(n) * np.exp2(rng.integers(-6, 6, n))).astype(dt)
        # products: keep magnitudes near 1
        r = g.run(SUMS, f"sums{tag}", (n - grid_extra,), (32,), [x, np.zeros(n * 6, dt)])
        out[f"sums{tag}"] = {"in": _hex(x.view(it)), "o": _hex(r.bufs[1].view(it)),
                             "grid": n - grid_extra}
        y = (1 + rng.standard_normal(n) * 0.3).astype(dt)
        r = g.run(SUMS, f"sums{tag}", (n - grid_extra,), (32,), [y, np.zeros(n * 6, dt)])
        out[f"prod{tag}"] = {"in": _hex(y.view(it)), "o": _hex(r.bufs[1].view(it)),
                             "grid": n - grid_extra}
    return out


# ----------------------------------------------------------------------------- math
MATH = HDR + r"""
#define H1(name, expr) kernel void h_##name(device const half* x [[buffer(0)]], device half* o [[buffer(1)]], uint i [[thread_position_in_grid]]) { half v = x[i]; o[i] = expr; }
H1(exp2, exp2(v)) H1(log2, log2(v)) H1(exp, exp(v)) H1(log, log(v)) H1(sin, sin(v)) H1(cos, cos(v))
H1(rsqrt, rsqrt(v)) H1(sqrt, sqrt(v)) H1(rcp, 1.0h / v) H1(tanh, tanh(v)) H1(exp10, exp10(v))
H1(log10, log10(v))
kernel void h_div(device const half* x [[buffer(0)]], device half* o [[buffer(1)]],
                  device const half* y [[buffer(2)]], uint i [[thread_position_in_grid]]) { o[i] = x[i] / y[i]; }
#define F1(name, expr) kernel void f_##name(device const float* x [[buffer(0)]], device float* o [[buffer(1)]], uint i [[thread_position_in_grid]]) { float v = x[i]; o[i] = expr; }
F1(exp2, precise::exp2(v)) F1(fexp2, fast::exp2(v)) F1(log2, precise::log2(v)) F1(flog2, fast::log2(v))
F1(rsqrt, precise::rsqrt(v)) F1(frsqrt, fast::rsqrt(v)) F1(rcp, 1.0f / v)
F1(sin, precise::sin(v)) F1(cos, precise::cos(v)) F1(sqrt, precise::sqrt(v)) F1(fsqrt, fast::sqrt(v))
"""


def _all_half():
    return np.arange(1 << 16, dtype=np.uint32).astype(np.uint16).view(np.float16)


def math16():
    """Exhaustive half inputs (safe and fast math). Returns the GPU bits per function."""
    g = gpu()
    x = _all_half()
    out = {"x": "all 65536 half bit patterns, index = bits"}
    for fast in (False, True):
        for nm in ("exp2", "log2", "exp", "log", "sin", "cos", "rsqrt", "sqrt", "rcp", "tanh",
                   "exp10", "log10"):
            r = g.run(MATH, f"h_{nm}", (1 << 16,), (256,), [x, np.zeros(1 << 16, np.float16)],
                      fast=fast)
            out[f"{nm}_{'fast' if fast else 'safe'}"] = r.bufs[1].view(np.uint16).tobytes().hex()
    return out


def half_div(n=1 << 22, fast=False):
    """Sampled half division x / y (all bit patterns of x and y drawn uniformly)."""
    g = gpu()
    xb = rng.integers(0, 1 << 16, n).astype(np.uint16)
    yb = rng.integers(0, 1 << 16, n).astype(np.uint16)
    r = g.run(MATH, "h_div", (n,), (256,), [xb.view(np.float16), np.zeros(n, np.float16),
                                            yb.view(np.float16)], fast=fast)
    return {"x": xb.tobytes().hex(), "y": yb.tobytes().hex(),
            "o": r.bufs[1].view(np.uint16).tobytes().hex()}


def math32(n=1 << 22, fast=False):
    """Sampled fp32 inputs: one random bit pattern per thread (all exponents)."""
    g = gpu()
    xb = rng.integers(0, 1 << 32, n, dtype=np.uint64).astype(np.uint32)
    out = {"x": xb.tobytes().hex()}
    for nm in ("exp2", "fexp2", "log2", "flog2", "rsqrt", "frsqrt", "rcp", "sqrt", "fsqrt",
               "sin", "cos"):
        r = g.run(MATH, f"f_{nm}", (n,), (256,), [xb.view(np.float32), np.zeros(n, np.float32)],
                  fast=fast)
        out[nm] = r.bufs[1].view(np.uint32).tobytes().hex()
    return out


# ----------------------------------------------------------------------------- rcp table
RCP = HDR + r"""
kernel void rcp(device const float* x [[buffer(0)]], device float* o [[buffer(1)]],
                uint i [[thread_position_in_grid]]) { o[i] = 1.0f / x[i]; }
kernel void dv(device const float* x [[buffer(0)]], device const float* y [[buffer(1)]],
               device float* o [[buffer(2)]], uint i [[thread_position_in_grid]]) { o[i] = x[i] / y[i]; }
"""
FMIN32 = 2.0 ** -126


def _ftz(v):
    return np.where(np.abs(v) < FMIN32, np.copysign(0.0, v), v)


def rcp_table():
    """Fast-math 1/x of every mantissa at exponent 0, as an offset in ulps from the correctly
    rounded result (values -1, 0, +1)."""
    m = np.arange(1 << 23, dtype=np.uint32)
    x = (m | np.uint32(127 << 23)).view(np.float32)
    r = gpu().run(RCP, "rcp", (1 << 23,), (256,), [x, np.zeros(1 << 23, np.float32)], fast=True)
    cr = (1.0 / x.astype(np.float64)).astype(np.float32)
    return (r.bufs[1].view(np.int32).astype(np.int64) - cr.view(np.int32).astype(np.int64)).astype(np.int8)


def rcp_model(b32, table):
    """rcp(x) = rcp(mantissa) scaled by the exponent (FTZ on input and output)."""
    with np.errstate(all="ignore"):
        b = _ftz(b32.astype(np.float64))
        bits = b.astype(np.float32).view(np.uint32)
        m = (bits & 0x7FFFFF).astype(np.int64)
        e = ((bits >> 23) & 0xFF).astype(np.int64)
        x1 = (m.astype(np.uint32) | np.uint32(127 << 23)).view(np.float32).astype(np.float64)
        r1 = ((1.0 / x1).astype(np.float32).view(np.int32).astype(np.int64) + table[m])
        r = np.ldexp(r1.astype(np.int32).view(np.float32).astype(np.float64), (127 - e).astype(np.int32))
        r = np.copysign(r, b)
        r = np.where(b == 0, np.copysign(np.inf, b), r)
        r = np.where(np.isinf(b), np.copysign(0.0, b), r)
        r = np.where(np.isnan(b), np.nan, r)
        return _ftz(r.astype(np.float32).astype(np.float64)).astype(np.float32)


def rcp_fit(n=1 << 22):
    """Fit the table model to fast 1/x and to fast x/y = fl(x * rcp(y)) on random bit patterns
    (all exponents) and on moderate exponents of both signs."""
    table = rcp_table()
    g = gpu()
    out = {"table_offsets": {str(k): int(v) for k, v in zip(*np.unique(table, return_counts=True))}}
    for name in ("all_bits", "moderate"):
        if name == "all_bits":
            xb = rng.integers(0, 1 << 32, n, dtype=np.uint64).astype(np.uint32)
            yb = rng.integers(0, 1 << 32, n, dtype=np.uint64).astype(np.uint32)
        else:
            def mk():
                return (rng.integers(0, 1 << 23, n).astype(np.uint32)
                        | (rng.integers(100, 156, n).astype(np.uint32) << 23)
                        | (rng.integers(0, 2, n).astype(np.uint32) << 31))
            xb, yb = mk(), mk()
        x, y = xb.view(np.float32), yb.view(np.float32)
        o = g.run(RCP, "rcp", (n,), (256,), [y, np.zeros(n, np.float32)], fast=True).bufs[1]
        pm = rcp_model(y, table)
        ok_r = (o.view(np.uint32) == pm.view(np.uint32)) | (np.isnan(o) & np.isnan(pm))
        q = g.run(RCP, "dv", (n,), (256,), [x, y, np.zeros(n, np.float32)], fast=True).bufs[2]
        with np.errstate(all="ignore"):
            qm = _ftz((_ftz(x.astype(np.float64)) * pm.astype(np.float64))
                      .astype(np.float32).astype(np.float64)).astype(np.float32)
        ok_d = (q.view(np.uint32) == qm.view(np.uint32)) | (np.isnan(q) & np.isnan(qm))
        out[name] = {"n": n, "rcp_match": int(ok_r.sum()), "div_match": int(ok_d.sum())}
    return out


def math16_summary():
    """Exhaustive half math: how many of the 65,536 inputs give the correctly rounded result."""
    from sem_ref import fp
    ref = {"exp2": fp._exp2, "log2": fp.MATH1["log2"], "exp": fp._exp, "log": fp.MATH1["log"],
           "sin": fp.MATH1["sin"], "cos": fp.MATH1["cos"], "rsqrt": fp._rsqrt,
           "sqrt": fp.fsqrt64, "rcp": lambda v: fp.fdiv64(1.0, v), "tanh": fp._tanh,
           "exp10": fp._exp10, "log10": fp.MATH1["log10"]}
    d = math16()
    xs = _all_half().astype(np.float64)
    out = {}
    for key, hx in d.items():
        if key == "x":
            continue
        f = ref[key.rsplit("_", 1)[0]]
        gb = np.frombuffer(bytes.fromhex(hx), np.uint16)
        rb = np.array([fp.r16(f(float(v))) for v in xs], np.float16).view(np.uint16)
        same = (gb == rb) | (np.isnan(gb.view(np.float16)) & np.isnan(rb.view(np.float16)))
        out[key] = {"cr": int(same.sum()), "of": len(same)}
    return out
