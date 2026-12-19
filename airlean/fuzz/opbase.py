"""Helpers shared by the op catalog modules: call-from-code, standard checks and bounds."""
from __future__ import annotations

import math

import numpy as np

from . import bounds_gen as bg
from . import dtypes as D
from .core import Case, OpSpec
from .tolerance import Mismatch, cmp_exact, cmp_float, flush_slack

REGISTRY: dict = {}


def register(spec: OpSpec):
    key = (spec.lib, spec.name)
    if key in REGISTRY:
        raise ValueError(f"op {key} registered twice")
    REGISTRY[key] = spec
    return spec


def env(lib, L, p, dev):
    if lib == "mlx":
        import mlx.nn as nn
        return {"mx": L, "p": p, "nn": nn, "math": math, "np": np, "dev": dev}
    import torch.nn.functional as F
    return {"torch": L, "F": F, "p": p, "dev": dev, "math": math, "np": np}


def mkcall(lib, code, code_out=None):
    cc = compile(code, f"<{lib}:{code}>", "eval")
    co = compile(code_out, f"<{lib}:{code_out}>", "eval") if code_out else None

    def call(L, a, p, dev, out=None):
        g = env(lib, L, p, dev)
        loc = dict(a)
        if out is not None and co is not None:
            loc["out"] = out
            return eval(co, g, loc)
        return eval(cc, g, loc)
    return call


# ----------------------------------------------------------------------------- checks

def float_check(bound_fn, out_dtype=None, loose_fn=None):
    """bound_fn(x, ref_i, case, i) -> bound array for output i.
    loose_fn(x, case, i) -> mask of elements whose value depends on legitimate intermediate overflow."""
    def check(got, variants, case: Case):
        ms = []
        for i, g in enumerate(got):
            r0 = variants[0][1][i]
            if np.asarray(r0).dtype.kind in "iub":     # integer results: exact, no float bound
                ms += cmp_exact(g, r0, out=i, d=case.dtype)
                continue
            refs = [(v[1][i], bound_fn(v[0], v[1][i], case, i)) for v in variants]
            lo = loose_fn(variants[0][0], case, i) if loose_fn else None
            ms += cmp_float(g, r0, refs[0][1], out_dtype or case.dtype, alts=refs[1:], out=i, loose=lo)
        return ms
    return check


def exact_check(kind="exact", nan_eq=True, signed_zero=False):
    def check(got, variants, case):
        ms = []
        for i, g in enumerate(got):
            r = variants[0][1][i]
            m = cmp_exact(g, r, out=i, kind=kind, nan_eq=nan_eq, signed_zero=signed_zero, d=case.dtype)
            if m and len(variants) > 1:
                m2 = cmp_exact(g, variants[1][1][i], out=i, kind=kind, nan_eq=nan_eq, signed_zero=signed_zero, d=case.dtype)
                if not m2 or m2[0].n_bad < m[0].n_bad:
                    m = m2
            ms += m
        return ms
    return check



def exact_any(got, variants, case):
    """Exact, with complex values compared as (real, imag) pairs and NaN == NaN. The result
    passes if it matches the reference of any input variant (the second one has float32 /
    bfloat16 subnormal inputs flushed to zero, as Apple GPUs do in arithmetic)."""
    best = None
    for v in variants:
        ms = _exact_one(got, v, case)
        if best is None or sum(m.n_bad for m in ms) < sum(m.n_bad for m in best):
            best = ms
        if not ms:
            break
    return best


def _exact_one(got, variant, case):
    ms = []
    for i, g in enumerate(got):
        r = np.asarray(variant[1][i])
        g = np.asarray(g)
        if np.iscomplexobj(r) or np.iscomplexobj(g):
            if g.shape != r.shape:
                return [Mismatch("shape", note=f"got shape {g.shape} expected {r.shape}", out=i)]
            ms += cmp_exact(np.stack([g.real, g.imag], -1).astype(np.float64),
                            np.stack([r.real, r.imag], -1).astype(np.float64), out=i, d="float32")
        else:
            ms += cmp_exact(g, r, out=i, d=case.dtype if case.dtype in D.FLOATS else None)
    return ms

def float_p(dtypes=D.FLOATS):
    """Choice weights over dtypes: float32 three times as likely as each other dtype."""
    w = np.array([3.0 if d == "float32" else 1.0 for d in dtypes])
    return w / w.sum()


def bcast_shape(ctx, shape):
    """A shape broadcastable to `shape` (some dims 1, maybe fewer leading dims)."""
    s = [1 if (n > 1 and ctx.coin(0.4)) else n for n in shape]
    if len(s) > 1 and ctx.coin(0.3):
        s = s[int(ctx.rng.integers(1, len(s))):]
    return tuple(s)


def np_scalar(v, d):
    """A Python scalar parameter as the NumPy value the library compares it as."""
    if d == "bool":
        return np.bool_(v)
    if d in D.FLOATS:
        return np.float64(v)
    return np.array(v, dtype=np.dtype(d))


def ulp_bound(k):
    def b(x, r, case, i):
        return k * D.ulp(r, case.dtype)
    return b


def acc_u(d):
    """Unit roundoff assumed for accumulation: the input dtype (any accumulator at least as wide)."""
    return D.u(d) if d in D.FLOATS else D.u("float32")


def sum_overflows(n, s, d, w=0.0):
    """Rows where a partial sum (of n terms, sum|terms| = s, leaf relative error w) may overflow
    in some order: (1 + (n - 1) u)(1 + w) s >= max finite (`bounds_gen.ovf_bound`)."""
    return bg.ovf_bound(n, acc_u(d), w, s) >= D.max_finite(d)


# Flush to zero (Apple GPUs flush float32 / bfloat16 subnormal results). A signed sum never forms
# a subnormal partial when every nonzero term is at least 2^-102 in magnitude (all partials are
# then multiples of 2^-125), and a dot product never does when every nonzero factor is at least
# 2^-40 (exact products, fma included, are multiples of 2^-126). The rows these masks mark are
# not checked; float16 keeps subnormals (and a float32 accumulator of float16 data never sees
# one), so it needs no mask.
FLUSH_SUM = 2.0 ** -102
FLUSH_DOT = 2.0 ** -40


def tiny_terms(a, lo, d, axis=None, keepdims=False):
    """Rows (reducing `axis`) holding a nonzero |a| < lo, for dtypes that flush."""
    t = (a != 0) & (np.abs(a) < lo) if d in ("float32", "bfloat16") else np.zeros(np.shape(a), bool)
    return np.any(t, axis=axis, keepdims=keepdims)


# Rescaled exponential sums (softmax, logsumexp; lean/AIRLean/Bounds/KernelBounds.lean `Rs`). Error
# model of one exponential step (an exponential of a computed argument t >= 0, or a rescaling by
# exp(m_old - m_new) and its multiplication, or a rounding to the output type): a relative factor
# within (1 + 8u)(1 + u) exp(5 u t). 8u is 4 ulp (Metal's precise exp; fast::exp's 3 + 2|t| ulp
# is 6u + 4u t), 5 u t covers fast::exp's 4u t and the argument's rounding (exp(u t)). Measured on
# the GPU: fast::exp is within 0.24 of this bound in float32 and half, exp(0) = 1 exactly, and a
# result below the smallest normal is off by at most that normal.
def rescales(n):
    """Rescalings above one term in MLX's looped softmax / logsumexp kernels: one per later loop
    iteration (each covers at least 4 values x 32 threads), the SIMD group and the threadgroup.
    The single-row kernels (n <= 4096) and two-pass implementations have none."""
    return 0 if n <= 4096 else -(-n // 128) + 1


def exp_factor(t, k, u):
    """Bound on the relative factor of k + 1 exponential steps whose arguments sum to t (inf when
    it overflows)."""
    with np.errstate(over="ignore"):
        return np.power((1 + 8 * u) * (1 + u), k + 1.0) * np.exp(5 * u * t)


def rescaled_sum(a, axis, d):
    """For S = sum exp(x - m) along `axis` (m the row maximum): m, t = m - x, e = exp(-t), S, G
    and n, all with keepdims. G bounds the computed sum through `bounds_gen.rescaled_beta`
    (|S_computed - S| <= beta S, `KernelBounds.rescaled_bound`) and `bounds_gen.rescaled_max`
    (smax >= S_computed, `KernelBounds.rescaled_range`). S_computed >= 1: the maximum's term is
    exp(0) = 1 and every rescaling on its path is exp(0) = 1 (both exact, measured), and a rounded
    sum of nonnegative terms is at least each of them (`KernelBounds.add_ge`).
    G multiplies each term by exp_factor over its path. A term below the smallest normal mn may
    be flushed or subnormal (off by flush_slack: measured), or sit in a subtree whose rescaling
    factor is below mn (which holds only such terms; the tree takes that subtree as one leaf, with
    its own rounding errors, 1 + (n - 1) u): it may be off by kappa flush_slack, and the other
    factors on its path are at least mn (arguments at most -log mn each)."""
    u, mn = acc_u(d), D.min_normal(d)
    n = int(np.prod([a.shape[k] for k in (axis if isinstance(axis, tuple) else (axis,))])) \
        if axis is not None else a.size
    R, Tmn = rescales(n), -math.log(mn)
    # a collapsed subtree: at most 1 + (n - 1) u per term in its own frame (each term <= 1),
    # times a computed factor <= (exact < mn) exp_factor + mn, times one rounding
    kappa = 2 * (1 + max(n - 1, 0) * u) * ((1 + 9 * u) * (1 + u)) ** 2 * math.exp(5 * u * Tmn)
    with np.errstate(all="ignore"):
        fin = np.isfinite(a)
        m = np.max(np.where(fin, a, -np.inf), axis=axis, keepdims=True, initial=-np.inf)
        t = np.where(fin, m - a, np.inf)
        e = np.exp(-t)
        tiny = fin & (e < mn)
        tc = np.where(tiny, np.minimum(t, (R + 1) * Tmn), np.where(fin, t, 0.0))
        g = exp_factor(tc, R, u) * np.where(tiny, (1 + max(n - 1, 0) * u) * (e + kappa * flush_slack(d)), e)
        S = np.sum(e, axis=axis, keepdims=True)
        G = np.sum(g, axis=axis, keepdims=True)
    return m, t, e, S, G, n
