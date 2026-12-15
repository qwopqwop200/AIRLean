"""Case generators: sizes around tile/threadgroup boundaries, layouts, special values."""
from __future__ import annotations

import math

import numpy as np

from . import dtypes as D

# sizes around SIMD (32), threadgroup (256/1024), tile (8/16/32/64/128) and 2^k boundaries
BOUNDARY = [1, 2, 3, 4, 5, 7, 8, 9, 15, 16, 17, 31, 32, 33, 63, 64, 65, 127, 128, 129, 255, 256, 257,
            511, 512, 513, 1023, 1024, 1025, 2047, 2048, 2049, 4095, 4096, 4097, 8191, 8192, 8193]
SMALL = [1, 2, 3, 4, 5, 7, 8, 9, 15, 16, 17, 31, 32, 33]
MED = [1, 2, 3, 7, 8, 31, 32, 33, 63, 64, 65, 127, 128, 129, 255, 256, 257]
REDUCE_N = BOUNDARY + [16383, 16384, 16385, 32767, 32769, 65535, 65537, 131073, 262145, 1048577]

MAX_ELEMS = 1 << 22         # regular case cap (elements of the largest tensor)


class Ctx:
    """Per-case random context."""

    def __init__(self, rng: np.random.Generator, lib: str):
        self.rng = rng
        self.lib = lib

    def choice(self, seq, p=None):
        i = self.rng.choice(len(seq), p=p)
        return seq[i]

    def coin(self, p=0.5) -> bool:
        return bool(self.rng.random() < p)

    def size(self, pool=None, small_bias=0.5):
        pool = pool or BOUNDARY
        if self.coin(small_bias):
            pool = [s for s in pool if s <= 257] or pool
        return int(self.choice(pool))

    def shape(self, ndim=None, pool=None, cap=MAX_ELEMS, allow_zero=False):
        if ndim is None:
            ndim = int(self.choice([1, 1, 2, 2, 2, 3, 3, 4]))
        for _ in range(50):
            sh = [self.size(pool) for _ in range(ndim)]
            # higher dims are mostly small batch dims
            for i in range(max(0, ndim - 2)):
                if self.coin(0.7):
                    sh[i] = int(self.choice([1, 2, 3, 5, 7, 8, 9]))
            if allow_zero and self.coin(0.04):
                sh[int(self.rng.integers(ndim))] = 0
            if math.prod(sh) <= cap:
                return tuple(sh)
        return tuple([1] * ndim)


# ----------------------------------------------------------------------------- values

def specials(d: str):
    if d in D.FLOATS:
        mf = D.max_finite(d)
        mn = D.min_normal(d)
        return [np.nan, np.inf, -np.inf, 0.0, -0.0, mn, -mn, mn * 0.5, D.min_subnormal(d), mf, -mf,
                1.0, -1.0, 0.5, 2.0, 1e-30, 88.7, 89.0, -103.0, 710.0, 11.09, -17.3]
    if d == "bool":
        return [True, False]
    info = np.iinfo(np.dtype(d))
    return [0, 1, -1 if info.min < 0 else 2, info.max, info.min, info.max - 1, info.min + 1,
            info.max // 2, info.max // 2 + 1]


def float_values(ctx: Ctx, n: int, d: str, dist: str = None, lo=None, hi=None, p_special=None) -> np.ndarray:
    """float64 values to be rounded to d."""
    rng = ctx.rng
    if dist is None:
        dist = ctx.choice(["normal", "normal", "uniform", "wide", "ints", "mixed"])
    if dist == "normal":
        v = rng.standard_normal(n) * float(ctx.choice([1.0, 1.0, 3.0, 0.1, 10.0]))
    elif dist == "uniform":
        a = -1.0 if lo is None else lo
        b = 1.0 if hi is None else hi
        v = rng.uniform(a, b, n)
    elif dist == "wide":
        emax = math.log2(D.max_finite(d)) - 1
        emin = math.log2(D.min_normal(d)) + 1
        e = rng.uniform(emin, emax, n)
        v = np.exp2(e) * rng.choice([-1.0, 1.0], n)
    elif dist == "ints":
        v = rng.integers(-4, 5, n).astype(np.float64)
    elif dist == "const":
        v = np.full(n, float(rng.standard_normal()))
    else:  # mixed scales
        v = rng.standard_normal(n) * np.exp2(rng.integers(-20, 20, n))
    if lo is not None or hi is not None:
        v = np.clip(v, -np.inf if lo is None else lo, np.inf if hi is None else hi)
    if p_special is None:
        p_special = ctx.choice([0.0, 0.0, 0.01, 0.1])
    if p_special > 0 and n > 0:
        m = rng.random(n) < p_special
        sp = np.array(specials(d), dtype=np.float64)
        v[m] = rng.choice(sp, int(m.sum()))
    return v


def int_values(ctx: Ctx, n: int, d: str, lo=None, hi=None, p_special=0.05) -> np.ndarray:
    rng = ctx.rng
    if d == "bool":
        return rng.random(n) < ctx.choice([0.5, 0.01, 0.99])
    info = np.iinfo(np.dtype(d))
    a = info.min if lo is None else max(info.min, lo)
    b = info.max if hi is None else min(info.max, hi)
    mode = ctx.choice(["full", "small", "full"]) if lo is None and hi is None else "range"
    if mode == "small":
        a2, b2 = max(a, -100), min(b, 100)
        v = rng.integers(a2, b2 + 1, n, dtype=np.int64) if b2 >= a2 else np.zeros(n, np.int64)
        v = v.astype(np.dtype(d))
    else:
        if np.dtype(d) == np.uint64:
            v = rng.integers(0, np.iinfo(np.uint64).max, n, dtype=np.uint64, endpoint=True)
            v = np.clip(v, a, b).astype(np.uint64)
        else:
            v = rng.integers(a, b, n, dtype=np.int64, endpoint=True).astype(np.dtype(d))
    if p_special and n and lo is None and hi is None:
        m = rng.random(n) < p_special
        v[m] = rng.choice(np.array(specials(d), dtype=object), int(m.sum())).astype(np.dtype(d))
    return v


def values(ctx: Ctx, shape, d: str, **kw) -> np.ndarray:
    n = int(math.prod(shape))
    if d in D.FLOATS:
        v = float_values(ctx, n, d, **kw)
        return D.round_to(v, d).reshape(shape)
    kw.pop("dist", None)
    kw.pop("p_special", None)
    return int_values(ctx, n, d, **{k: v for k, v in kw.items() if k in ("lo", "hi")}).reshape(shape)


# ----------------------------------------------------------------------------- layouts

def layout_for(ctx: Ctx, shape, allow=("contig", "transpose", "slice", "flip", "broadcast")):
    """Choose a base shape and view ops such that the logical tensor has `shape`.
    Returns (base_shape, ops)."""
    shape = tuple(shape)
    nd = len(shape)
    opts = [a for a in allow if a != "flip" or ctx.lib == "mlx"]
    kind = ctx.choice(["contig"] * 3 + opts) if nd > 0 else "contig"
    if kind == "transpose" and nd >= 2:
        perm = list(range(nd))
        if ctx.coin(0.6):
            perm[-1], perm[-2] = perm[-2], perm[-1]
        else:
            ctx.rng.shuffle(perm)
        inv = list(np.argsort(perm))
        base = tuple(shape[p] for p in inv)
        # base transposed by perm' gives shape: base[perm'[i]] == shape[i] -> perm' = argsort(inv)
        permp = [int(v) for v in np.argsort(inv)]
        return base, [("transpose", permp)]
    if kind == "slice" and nd >= 1:
        ax = int(ctx.rng.integers(nd))
        step = int(ctx.choice([2, 3, 2]))
        start = int(ctx.choice([0, 1]))
        base = list(shape)
        base[ax] = start + (shape[ax] - 1) * step + 1 + int(ctx.choice([0, 1])) if shape[ax] > 0 else 0
        sl = [[None, None, None] for _ in range(nd)]
        sl[ax] = [start, start + (shape[ax] - 1) * step + 1 if shape[ax] > 0 else start, step]
        return tuple(base), [("slice", sl)]
    if kind == "flip" and nd >= 1:
        return shape, [("flip", int(ctx.rng.integers(nd)))]
    if kind == "broadcast" and nd >= 1:
        cand = [i for i in range(nd) if shape[i] > 1]
        if cand:
            base = list(shape)
            for i in cand:
                if ctx.coin(0.5):
                    base[i] = 1
            if tuple(base) != shape:
                return tuple(base), [("broadcast", list(shape))]
    return shape, []


def make_input(ctx: Ctx, shape, d: str, layout=True, allow=None, **kw):
    """Return (base_array, view_ops) whose logical view has `shape`."""
    if layout:
        base_shape, ops = layout_for(ctx, shape, allow) if allow else layout_for(ctx, shape)
    else:
        base_shape, ops = tuple(shape), []
    return values(ctx, base_shape, d, **kw), ops


# ----------------------------------------------------------------------------- special-value placement

# families whose bugs depend on where a special value sits: reductions,
# arg-reductions, scans, sort / topk, softmax / attention, pooling, norms
PLACE_FAMILIES = ("reduce", "scan", "sort", "order", "stats", "softmax", "sdpa", "sdpa_ext", "attention", "pool",
                  "norm", "norm_w", "norm2", "xent", "loss")
# positions along the op's axis: first, last, SIMD / tile / threadgroup boundaries, the middle
PLACE_AT = (0, -1, 31, 32, 63, 64, 255, 256, 1023, 1024, "mid")


def place_special(case, rng):
    """`case` with one NaN, +-inf, -0 or float32-subnormal-sized value written into its largest
    float input, at a structural position along the op's axis (PLACE_AT; the other coordinates
    random). That input becomes contiguous. None if the case has no float input."""
    from dataclasses import replace
    fl = [n for n in case.inputs if case.dt(n) in D.FLOATS and case.logical(n).size]
    if not fl:
        return None
    n = max(fl, key=lambda k: case.logical(k).size)
    a = np.array(case.logical(n), dtype=np.float64)
    ax = case.params.get("axis", case.params.get("dim", -1))
    ax = ax % a.ndim if isinstance(ax, (int, np.integer)) and a.ndim else max(a.ndim - 1, 0)
    idx = [int(rng.integers(s)) for s in a.shape]
    if a.ndim:
        size = a.shape[ax]
        at = [p for p in PLACE_AT if p == "mid" or -size <= p < size]
        p = at[int(rng.integers(len(at)))]
        idx[ax] = size // 2 if p == "mid" else p % size
    d = case.dt(n)
    v = [np.nan, np.inf, -np.inf, -0.0, D.min_normal(d) * 0.5][int(rng.integers(5))]
    a[tuple(idx)] = v
    store = D.round_to(a, d).astype(case.inputs[n].dtype)
    views = {k: w for k, w in case.views.items() if k != n}
    return replace(case, inputs=dict(case.inputs, **{n: store}), views=views, tag=case.tag + "+sv")
