"""MLX families added to close kernel-coverage holes (docs/benchmark.md): kernels that no other
generator in the catalog reaches. GPU stream; references in NumPy (exact unless stated).

Families:

  cmp        mx.equal / not_equal / less / less_equal / greater / greater_equal,
             logical_and / logical_or / logical_not and mx.divmod (integers) on all 13 dtypes
             (bool, int8..int64, uint8..uint64, float16 / bfloat16 / float32, complex64 for the
             equality and logical ops), with broadcasting, 1-5-D views (transposed, sliced,
             negative-stride, broadcast: the binary_* ss / sv / vs / vv / g1..gn kernels) and
             Python-scalar operands. Values are tie-heavy (half of the pairs equal) with the
             dtype's extremes, +-0, NaN, +-inf and subnormals (float32 / bfloat16 subnormals
             compare as 0 on the GPU: both outcomes accepted). NaN compares unequal (IEEE).
  select     mx.where(c, x, y) on all dtypes with broadcast / strided condition and operands.
  index_dt   the run-time compiled gather / scatter kernels (jit:gather, gather_front,
             gather_axis, scatter, scatter_axis) on all value dtypes (gathers incl. bool, uint64,
             complex64; scatters without the 8-byte types the GPU rejects, see SCATTER_NO_GPU)
             and all integer index dtypes (one per case), with 1-3 index arrays (also separated by
             a full slice), negative indices, and non-contiguous indices / updates:
             x[i, j], mx.take, mx.take_along_axis, x[idx] = v, x.at[idx].add / subtract /
             multiply / maximum / minimum, mx.put_along_axis. Exact: float add / subtract /
             multiply and plain assignment use unique positions (one write per element, so
             the order of the atomic updates does not matter), integer data may repeat
             positions (wraparound arithmetic is order free), maximum / minimum are order free.
  gated_delta  mx.fast.gated_delta_update (the fused seq / chunk Metal kernels: Dk = Dv = 128,
             (Hk, Hv) in the supported set) with scalar or per-Dk gates, optional initial
             state, T from 1 to 70 (chunked above 8). Reference: the documented recurrence in
             float64 (mlx/fast.cpp fallback). Inputs follow the model's use: L2-normalised
             keys, gates and betas in (0, 1], so the state update is a contraction. Bound:
             32 (T + Dk + 8) u32 |S|_max |q|_2 + 2 u(d) |o| + 2 ulp(o) in the output dtype d:
             any summation order or chunking in float32 is far inside it; the final state
             32 (T + Dk + 8) u32 |S|_max + 2 ulp.
"""
from __future__ import annotations

import math

import numpy as np

from . import dtypes as D
from . import gen as G
from .core import OpSpec
from .opbase import bcast_shape, exact_any, mkcall, np_scalar, register
from .ops_mlx_extra import _case
from .tolerance import cmp_exact, cmp_float

LIB = "mlx"
FL = D.FLOATS
ALL_DT = ("bool", "uint8", "uint16", "uint32", "uint64", "int8", "int16", "int32", "int64",
          "float16", "bfloat16", "float32", "complex64")
ORD_DT = tuple(d for d in ALL_DT if d != "complex64")
SC_DT = tuple(d for d in ALL_DT if d not in ("int64", "uint64", "complex64"))
INT_DT = tuple(d for d in ALL_DT if d in D.INTS)
# GPU scatter / scatter_axis reject 8-byte outputs with an explicit error (mlx/ops.cpp
# "GPU scatter does not yet support ...", backend/metal/indexing.cpp Scatter::eval_gpu /
# ScatterAxis::eval_gpu), except complex64 with a sum (x.at[i].add): not generated.
SCATTER_NO_GPU = ("int64", "uint64", "complex64")
IDX_DT = ("int8", "int16", "int32", "int64", "uint8", "uint16", "uint32", "uint64")


# ----------------------------------------------------------------------------- values

def vals(ctx, n, d, ties=True):
    """Tie-heavy values of dtype d (host storage representation)."""
    rng = ctx.rng
    if d == "bool":
        return rng.random(n) < 0.5
    if d == "complex64":
        re = np.where(rng.random(n) < 0.5, rng.choice([0.0, -0.0, 1.0, -1.0, 2.5, np.nan, np.inf], n),
                      rng.standard_normal(n))
        im = np.where(rng.random(n) < 0.5, rng.choice([0.0, 1.0, -1.0, 0.5], n), rng.standard_normal(n))
        return (re + 1j * im).astype(np.complex64)
    if d in FL:
        pool = [0.0, -0.0, 1.0, -1.0, 0.5, 2.0, -3.0, D.max_finite(d), -D.max_finite(d), D.min_normal(d),
                np.nan, np.inf, -np.inf, D.min_subnormal(d)]
        v = np.where(rng.random(n) < (0.6 if ties else 0.05), rng.choice(pool, n), rng.standard_normal(n) * 3)
        return D.round_to(v, d)
    info = np.iinfo(np.dtype(d))
    v = G.int_values(ctx, n, d)
    if ties and n:
        pool = np.array([info.min, info.max, 0, 1, info.max - 1, info.min + 1 if info.min < 0 else 2, 3],
                        dtype=np.dtype(d))
        m = rng.random(n) < 0.5
        v[m] = rng.choice(pool, int(m.sum()))
    return v


ALLOW = ("contig", "transpose", "slice", "flip", "broadcast")


def _inp(ctx, shape, d, ties=True):
    b, o = G.layout_for(ctx, tuple(shape), ALLOW)
    return np.asarray(vals(ctx, int(math.prod(b)), d, ties)).reshape(b), o


def _ftz(a, d):
    """float32 / bfloat16 subnormals as 0 (Apple GPUs flush them before comparing)."""
    if d in ("float32", "bfloat16") and np.asarray(a).dtype.kind == "f":
        with np.errstate(invalid="ignore"):
            a = np.asarray(a, np.float64)
            return np.where(np.abs(a) < D.min_normal(d), 0.0 * a, a)
    return a


# ----------------------------------------------------------------------------- comparisons

CMP = {
    "m_equal": ("mx.equal", np.equal, ALL_DT),
    "m_not_equal": ("mx.not_equal", np.not_equal, ALL_DT),
    "m_less": ("mx.less", np.less, ORD_DT),
    "m_less_equal": ("mx.less_equal", np.less_equal, ORD_DT),
    "m_greater": ("mx.greater", np.greater, ORD_DT),
    "m_greater_equal": ("mx.greater_equal", np.greater_equal, ORD_DT),
    "m_logical_and": ("mx.logical_and", np.logical_and, ALL_DT),
    "m_logical_or": ("mx.logical_or", np.logical_or, ALL_DT),
    "m_divmod": ("mx.divmod", None, INT_DT),
}


def cmp_gen(name):
    _, _, dts = CMP[name]

    def g(ctx):
        d = ctx.choice(list(dts))
        nd = int(ctx.choice([1, 1, 2, 2, 3, 4, 5]))
        shape = ctx.shape(nd, cap=1 << 18, allow_zero=True)
        x, xo = _inp(ctx, shape, d)
        ins, views, p = {"x": x}, {"x": xo}, {"s": None}
        if ctx.coin(0.25) and d != "complex64" and name != "m_divmod":
            sv = np.asarray(vals(ctx, 1, d)).reshape(-1)[0]
            p["s"] = bool(sv) if d == "bool" else (float(sv) if d in FL else int(sv))
            if d in ("float32", "bfloat16") and 0 < abs(p["s"]) < D.min_normal(d):
                p["s"] = math.copysign(D.min_normal(d), p["s"])     # no flushed variant for params
            if d == "uint64":
                p["s"] = min(p["s"], (1 << 63) - 1)     # a Python int above int64 is rejected
        else:
            ys = shape if ctx.coin(0.5) else bcast_shape(ctx, shape)
            y, yo = _inp(ctx, ys, d)
            if name == "m_divmod":
                y = np.where(y == 0, np.ones_like(y), y)
                if d in D.SINTS:
                    y = np.where(y == -1, np.full_like(y, 3), y)
            elif not xo and not yo and y.shape == x.shape and x.size:
                m = ctx.rng.random(x.shape) < 0.5
                y = np.where(m, x, y).astype(x.dtype)
            ins["y"], views["y"] = y, yo
        return _case(name, d, ins, views, params=p, tag="cmp")
    return g


def cmp_ref(name):
    _, f, _ = CMP[name]

    def r(x, p, case):
        d = case.dtype
        a = x["x"]
        b = x["y"] if p.get("s") is None else np_scalar(p["s"], d)
        if name == "m_divmod":
            ao = np.asarray(a).astype(object)
            bo = np.asarray(b).astype(object)
            q = np.asarray(ao // bo, dtype=object)
            return [D.int_wrap(q, d), D.int_wrap(np.asarray(ao - q * bo, dtype=object), d)]
        if name.startswith("m_logical"):
            return [f(np.asarray(a) != 0, np.asarray(b) != 0)]
        return [f(_ftz(a, d), _ftz(b, d))]
    return r


def cmp_check(name):
    def check(got, variants, case):
        x, refs = variants[0]
        ms = []
        for i, g in enumerate(got):
            m = cmp_exact(np.asarray(g), np.asarray(refs[i]), out=i)
            if m and case.dtype in ("float32", "bfloat16") and not name.startswith("m_logical"):
                # subnormal inputs: also accept the IEEE (unflushed) comparison
                a = x["x"]
                b = x["y"] if case.params.get("s") is None else np_scalar(case.params["s"], case.dtype)
                alt = CMP[name][1](np.asarray(a, np.float64), np.asarray(b, np.float64))
                g_ = np.asarray(g)
                if g_.shape == np.shape(alt):
                    ok = (g_ == alt) | (g_ == np.asarray(refs[i]))
                    m = [] if ok.all() else cmp_exact(np.where(ok, np.asarray(refs[i]), g_), np.asarray(refs[i]), out=i)
            ms += m
        return ms
    return check


def lnot_gen(ctx):
    d = ctx.choice(list(ALL_DT))
    shape = ctx.shape(int(ctx.choice([1, 2, 3, 4])), cap=1 << 18, allow_zero=True)
    x, xo = _inp(ctx, shape, d)
    return _case("m_logical_not", d, {"x": x}, {"x": xo}, tag="cmp")


# ----------------------------------------------------------------------------- where

def where_gen(ctx):
    d = ctx.choice(list(ALL_DT))
    nd = int(ctx.choice([1, 2, 3, 4, 5]))
    shape = ctx.shape(nd, cap=1 << 18, allow_zero=True)
    ins, views = {}, {}
    for n in ("c", "x", "y"):
        s = shape if ctx.coin(0.5) else bcast_shape(ctx, shape)
        if n == "c":
            b, o = G.layout_for(ctx, s, ALLOW)
            ins[n] = ctx.rng.random(b) < float(ctx.choice([0.5, 0.0, 1.0, 0.1]))
        else:
            ins[n], o = _inp(ctx, s, d, ties=False)
        views[n] = o
    p = {"sx": None}
    if ctx.coin(0.2) and d not in ("complex64", "uint64"):
        v = np.asarray(vals(ctx, 1, d, False)).reshape(-1)[0]
        p["sx"] = bool(v) if d == "bool" else (float(v) if d in FL else int(v))
    return _case("m_where", d, ins, views, dtypes={"c": "bool"}, params=p, tag="where")


def where_ref(x, p, case):
    y = x["x"] if p.get("sx") is None else np_scalar(p["sx"], case.dtype)
    return [np.where(x["c"], y, x["y"])]


# ----------------------------------------------------------------------------- gather / scatter

SEL = "tuple(map(([i0, i1, i2, slice(None)]).__getitem__, p['sel']))"


def _idx_arr(ctx, vals_, n, t=None):
    """Index array of a random integer dtype (or `t`) holding vals_ (in [0, n)), some negative."""
    if t is None or np.iinfo(np.dtype(t)).max < n - 1:
        signed = [u for u in IDX_DT if u in D.SINTS and np.iinfo(np.dtype(u)).max >= n - 1]
        unsigned = [u for u in IDX_DT if u in D.UINTS and np.iinfo(np.dtype(u)).max >= n - 1]
        t = ctx.choice(signed + unsigned)
    v = np.asarray(vals_, np.int64)
    if t in D.SINTS and ctx.coin(0.4) and n > 0:
        neg = ctx.rng.random(v.shape) < 0.5
        v = np.where(neg, v - n, v)
        if np.iinfo(np.dtype(t)).min > -n:
            v = np.asarray(vals_, np.int64)
    return v.astype(np.dtype(t)), t


def _positions(ctx, dims, bshape, unique):
    """Per-axis index arrays of shape bshape into dims (unique position tuples if `unique`)."""
    m = int(math.prod(bshape))
    total = int(math.prod(dims))
    if unique:
        m = min(m, total)
        flat = ctx.rng.choice(total, m, replace=False) if total else np.zeros(0, np.int64)
        if m < int(math.prod(bshape)):
            bshape = (m,)
    else:
        flat = ctx.rng.integers(0, total, m) if total else np.zeros(m, np.int64)
        if ctx.coin(0.3) and total:
            flat = ctx.rng.integers(0, min(total, 3), m)        # heavy duplicates
    coords = np.unravel_index(flat, dims) if total else [np.zeros(m, np.int64) for _ in dims]
    return [np.asarray(c).reshape(bshape) for c in coords], bshape


def index_gen(name):
    def g(ctx):
        op = None
        if name == "m_scatter_op":
            op = str(ctx.choice(["add", "subtract", "multiply", "maximum", "minimum"]))
        dts = list(ALL_DT)
        if op in ("add", "subtract"):
            dts = [t for t in ALL_DT if t != "bool"]
        if op == "multiply":
            dts = [t for t in ALL_DT if t not in ("bool", "complex64")]   # complex product rounding: FMA dependent
        if op in ("maximum", "minimum"):
            dts = [t for t in ORD_DT]
        if name != "m_gather":
            dts = [t for t in dts if t not in SCATTER_NO_GPU or (t == "complex64" and op == "add")]
        d = ctx.choice(dts)
        nd = int(ctx.choice([1, 2, 2, 3, 3, 4]))
        shape = list(ctx.shape(nd, pool=G.MED, cap=1 << 16))
        k = int(ctx.choice([1, 1, 2, 2, 3])) if nd >= 2 else 1
        k = min(k, nd)
        # which axes the index arrays address: a prefix, or separated by one full slice
        sel = list(range(k))
        if nd > k and ctx.coin(0.3) and k >= 2:
            sel = [0, 3] + list(range(1, k))      # i0, :, i1[, i2]
        axes = [j for j, s in enumerate(sel) if s != 3]
        dims = [shape[a] for a in axes]
        if 0 in dims:
            shape = [max(1, s) for s in shape]
            dims = [shape[a] for a in axes]
        unique = (name in ("m_scatter_set",) or (name == "m_scatter_op" and op in ("add", "subtract", "multiply")
                                                 and d not in D.INTS))
        bsh = tuple(int(ctx.choice([1, 2, 3, 7, 33, 100])) for _ in range(int(ctx.choice([1, 1, 2]))))
        pos, bsh = _positions(ctx, dims, bsh, unique)
        ins, dtypes, views = {}, {}, {}
        # one index dtype for all index arrays (MLX promotes mixed index dtypes: uint64 with a
        # signed type gives float32, which indexing rejects); wide enough for every axis
        it = ctx.choice([u for u in IDX_DT if np.iinfo(np.dtype(u)).max >= max(dims) - 1])
        for j in range(3):
            if j < k:
                a, t = _idx_arr(ctx, pos[j], dims[j], it)
                if not unique:
                    ctx.coin(0.3)       # an unused draw, kept so that seeds reproduce their cases
                ins[f"i{j}"] = a
                dtypes[f"i{j}"] = t
            else:
                ins[f"i{j}"] = np.zeros(1, np.dtype(it))
                dtypes[f"i{j}"] = it
        # a strided / transposed view of the first index array (non-contiguous indices)
        if ctx.coin(0.3) and ins["i0"].ndim >= 1 and ins["i0"].size > 1:
            a = ins["i0"]
            if a.ndim >= 2 and ctx.coin(0.5):
                ins["i0"] = np.ascontiguousarray(np.swapaxes(a, -1, -2))
                views["i0"] = [("transpose", list(range(a.ndim - 2)) + [a.ndim - 1, a.ndim - 2])]
            else:
                big = np.zeros((a.shape[0] * 2,) + a.shape[1:], a.dtype)
                big[::2] = a
                ins["i0"] = big
                views["i0"] = [("slice", [[0, a.shape[0] * 2, 2]] + [[None, None, None]] * (a.ndim - 1))]
        x, xo = _inp(ctx, shape, d, ties=False)
        if d in FL and op in ("maximum", "minimum"):
            # NaN propagation of an atomic max / min is not specified: no NaN data
            x = D.round_to(np.nan_to_num(np.asarray(x, np.float64), nan=0.5), d)
        if d in FL and op in ("multiply",):
            x = D.round_to(np.where(np.isfinite(np.asarray(x, np.float64)), x, 1.0), d)
        ins["x"], views["x"] = x, xo
        p = {"sel": sel, "k": k}
        if name in ("m_scatter_set", "m_scatter_op"):
            # numpy decides the shape of x[idx]
            pp = [np.asarray(pos[j]) if j < k else None for j in range(3)] + [slice(None)]
            tgt = np.empty(tuple(shape), np.int8)[tuple(pp[j] for j in sel)]
            ush = tuple(tgt.shape)
            if ctx.coin(0.3) and ush:
                ush = bcast_shape(ctx, ush)
            v, vo = _inp(ctx, ush, d, ties=False)
            if op == "multiply" and d in FL:
                # exact power-of-two-ish factors, in the base buffer (the view is kept)
                v = D.round_to(np.asarray(ctx.rng.choice([0.5, 2.0, -1.0, 1.0, 3.0], int(np.asarray(v).size)),
                                          np.float64).reshape(np.asarray(v).shape), d)
            if op in ("maximum", "minimum") and d in FL:
                v = D.round_to(np.nan_to_num(np.asarray(v, np.float64), nan=-0.5), d)
            if op in ("add", "subtract") and d in FL:
                v = D.round_to(np.nan_to_num(np.asarray(v, np.float64), nan=1.0, posinf=2.0, neginf=-2.0), d)
            ins["v"], views["v"] = v, vo
            p["op"] = op
        return _case(name, d, ins, views, dtypes=dtypes, params=p, tag=name + (":" + op if op else ""))
    return g


def _np_index(x, p):
    ii = [np.asarray(x[f"i{j}"]).astype(np.int64) for j in range(3)]
    return tuple(map(([ii[0], ii[1], ii[2], slice(None)]).__getitem__, p["sel"]))


def gather_ref(x, p, case):
    return [np.asarray(x["x"])[_np_index(x, p)]]


_UFUNC = {"add": np.add, "subtract": np.subtract, "multiply": np.multiply, "maximum": np.maximum, "minimum": np.minimum}


def scatter_ref(x, p, case):
    d = case.dtype
    a = np.array(x["x"], copy=True)
    idx = _np_index(x, p)
    v = np.asarray(x["v"])
    tgt_shape = a[idx].shape
    v = np.broadcast_to(v, tgt_shape)
    if case.op == "m_scatter_set":
        a[idx] = v
        return [a]
    op = p["op"]
    if d in D.INTS:
        ao = a.astype(object)
        vo = v.astype(object)
        fn = {"add": lambda s, t: s + t, "subtract": lambda s, t: s - t, "multiply": lambda s, t: s * t,
              "maximum": max, "minimum": min}[op]
        # apply each update in order (position tuples may repeat)
        flat_idx = np.broadcast_to(np.arange(a.size).reshape(a.shape), a.shape)[idx]
        fi, fv = flat_idx.reshape(-1), vo.reshape(-1)
        af = ao.reshape(-1)
        for j, val in zip(fi, fv):
            af[j] = fn(af[j], val)
        return [D.int_wrap(af.reshape(a.shape), d)]
    _UFUNC[op].at(a, idx, v)
    if d in FL:
        a = D.round_to(np.asarray(a, np.float64), d)     # one rounding per element (unique positions)
    return [a]


def _inexact_add_slack(got, variants, case):
    """Float add / subtract: the float64 sum of two values of dtype d is exact unless their
    exponents are far apart; then rounding the float64 result to d may round twice. Accept one
    ulp at the elements whose float64 sum was inexact."""
    x, refs = variants[0]
    p = case.params
    a = np.asarray(x["x"], np.float64)
    idx = _np_index(x, p)
    v = np.broadcast_to(np.asarray(x["v"], np.float64), a[idx].shape)
    s = a[idx] + v if p["op"] == "add" else a[idx] - v
    b = v if p["op"] == "add" else -v
    big = np.where(np.abs(a[idx]) >= np.abs(b), a[idx], b)
    small = np.where(np.abs(a[idx]) >= np.abs(b), b, a[idx])
    with np.errstate(all="ignore"):
        inexact = np.isfinite(s) & ((s - big) != small)
    mask = np.zeros(a.shape, bool)
    mask[idx] = inexact
    g = np.asarray(got[0], np.float64)
    r = np.asarray(refs[0], np.float64)
    ok = (g == r) | (np.isnan(g) & np.isnan(r)) | (mask & (np.abs(g - r) <= D.ulp(r, case.dtype)))
    return bool(ok.all())


def scatter_check(got, variants, case):
    ms = exact_any(got, variants, case)
    if ms and case.params.get("op") in ("add", "subtract") and case.dtype in FL and _inexact_add_slack(got, variants, case):
        return []
    if ms and case.params.get("op") in ("maximum", "minimum") and case.dtype in ("float32", "bfloat16"):
        # max / min of +-0 and of flushed subnormals: either operand is a correct answer
        x, refs = variants[0]
        g = np.asarray(got[0], np.float64)
        r = np.asarray(refs[0], np.float64)
        ok = (_ftz(g, case.dtype) == _ftz(r, case.dtype)) | (np.isnan(g) & np.isnan(r))
        if ok.all():
            return []
    return ms


def along_gen(name):
    def g(ctx):
        d = ctx.choice([t for t in ALL_DT if name == "m_take_along" or t not in SCATTER_NO_GPU])
        nd = int(ctx.choice([1, 2, 2, 3, 4]))
        shape = list(ctx.shape(nd, pool=G.MED, cap=1 << 16))
        shape = [max(1, s) for s in shape]
        ax = int(ctx.rng.integers(nd))
        ish = list(shape)
        ish[ax] = int(ctx.choice([1, 2, 3, 8, 33, shape[ax]]))
        if ctx.coin(0.3):
            j = int(ctx.rng.integers(nd))
            if j != ax:
                ish[j] = 1          # broadcast index along another axis
        n = shape[ax]
        if name == "m_put_along":
            # unique positions along the axis per line: indices are a prefix of a permutation
            ish[ax] = min(ish[ax], n)
            perm = np.argsort(ctx.rng.random(tuple(ish[:ax]) + (n,) + tuple(ish[ax + 1:])), axis=ax)
            iv = np.take(perm, np.arange(ish[ax]), axis=ax)
            # a broadcast index along another axis would write several values to one position
            ish2 = list(shape)
            ish2[ax] = ish[ax]
            iv = np.broadcast_to(iv, ish2) if all(a in (1, b) for a, b in zip(iv.shape, ish2)) else iv
            iv = np.ascontiguousarray(iv)
            ish = list(iv.shape)
        else:
            iv = ctx.rng.integers(0, n, tuple(ish))
        a, t = _idx_arr(ctx, iv, n)
        ins = {"i": a}
        views = {}
        if ctx.coin(0.3) and a.ndim >= 2:
            perm = list(range(a.ndim))
            perm[-1], perm[-2] = perm[-2], perm[-1]
            ins["i"] = np.ascontiguousarray(np.transpose(a, perm))
            views["i"] = [("transpose", perm)]
        x, xo = _inp(ctx, shape, d, ties=False)
        ins["x"], views["x"] = x, xo
        if name == "m_put_along":
            v, vo = _inp(ctx, bcast_shape(ctx, tuple(ish)) if ctx.coin(0.3) else tuple(ish), d, ties=False)
            ins["v"], views["v"] = v, vo
        return _case(name, d, ins, views, dtypes={"i": t}, params={"axis": ax if ctx.coin(0.6) else ax - nd})
    return g


def along_ref(x, p, case):
    i = np.asarray(x["i"]).astype(np.int64)
    a = np.asarray(x["x"])
    if case.op == "m_take_along":
        return [np.take_along_axis(a, i, axis=p["axis"])]
    out = np.array(a, copy=True)
    v = np.broadcast_to(np.asarray(x["v"]), i.shape)
    np.put_along_axis(out, i, v, axis=p["axis"])
    return [out]


def take_gen(ctx):
    d = ctx.choice(list(ALL_DT))
    nd = int(ctx.choice([1, 2, 3]))
    shape = [max(1, s) for s in ctx.shape(nd, pool=G.MED, cap=1 << 16)]
    ax = int(ctx.rng.integers(nd)) if ctx.coin(0.8) else None
    n = shape[ax] if ax is not None else int(math.prod(shape))
    ish = tuple(int(ctx.choice([1, 2, 5, 33, 257])) for _ in range(int(ctx.choice([1, 1, 2]))))
    iv = ctx.rng.integers(0, n, ish)
    a, t = _idx_arr(ctx, np.asarray(iv).reshape(ish), n)
    x, xo = _inp(ctx, shape, d, ties=False)
    return _case("m_take", d, {"x": x, "i": a}, {"x": xo}, dtypes={"i": t}, params={"axis": ax})


def take_ref(x, p, case):
    return [np.take(np.asarray(x["x"]), np.asarray(x["i"]).astype(np.int64), axis=p["axis"])]


# ----------------------------------------------------------------------------- gated delta

GD_HEADS = ((16, 16), (16, 32), (16, 48), (16, 64), (24, 24), (32, 32))


def gd_gen(ctx):
    d = ctx.choice(["float32", "float16", "bfloat16"], p=[0.5, 0.25, 0.25])
    Hk, Hv = GD_HEADS[int(ctx.rng.integers(len(GD_HEADS)))]
    Dk = Dv = 128
    B = int(ctx.choice([1, 1, 2]))
    T = int(ctx.choice([1, 2, 3, 7, 8, 9, 15, 16, 17, 31, 33, 64, 70]))
    while B * T * Hv > 2048 and T > 1:
        T = max(1, T // 2)
    rng = ctx.rng

    def l2(a):
        return a / np.maximum(np.linalg.norm(a, axis=-1, keepdims=True), 1e-6)
    q = D.round_to(l2(rng.standard_normal((B, T, Hk, Dk))) * float(ctx.choice([1.0, 0.5, 2.0])), d)
    k = D.round_to(l2(rng.standard_normal((B, T, Hk, Dk))), d)
    v = D.round_to(rng.standard_normal((B, T, Hv, Dv)) * float(ctx.choice([1.0, 0.1, 3.0])), d)
    vec = ctx.coin(0.3)
    gshape = (B, T, Hv, Dk) if vec else (B, T, Hv)
    gl = rng.uniform(float(ctx.choice([0.5, 0.9, 0.99])), 1.0, gshape)
    g = D.round_to(gl, d)
    beta = D.round_to(rng.uniform(0.0, 1.0, (B, T, Hv)), d)
    ins = {"q": q, "k": k, "v": v, "g": g, "b": beta}
    p = {"h0": bool(ctx.coin(0.5)), "vec": vec, "mask": bool(ctx.coin(0.2))}
    dts = {}
    if p["mask"]:
        # masked steps keep the state and output 0 (the GPU then runs the composed fallback)
        ins["m"] = rng.random((B, T)) < 0.7
        dts["m"] = "bool"
    if p["h0"]:
        ins["h"] = (rng.standard_normal((B, Hv, Dv, Dk)) * float(ctx.choice([0.1, 1.0]))).astype(np.float32)
        dts["h"] = "float32"
    return _case("gated_delta", d, ins, dtypes=dts, params=p, tag="gated_delta" + ("_vec" if vec else ""))


def gd_forward(x, p):
    """float64 recurrence of mlx/fast.cpp gated_delta_update (fallback). Returns (o, S, Smax)."""
    q, k, v, g, b = (np.asarray(x[n], np.float64) for n in ("q", "k", "v", "g", "b"))
    B, T, Hk, Dk = q.shape
    Hv, Dv = v.shape[2], v.shape[3]
    rep = Hv // Hk
    q = np.repeat(q, rep, axis=2)
    k = np.repeat(k, rep, axis=2)
    S = np.asarray(x["h"], np.float64).copy() if p.get("h0") else np.zeros((B, Hv, Dv, Dk))
    out = np.zeros((B, T, Hv, Dv))
    smax = np.abs(S).max(axis=(2, 3)) if S.size else np.zeros((B, Hv))
    smax = np.broadcast_to(smax, (B, Hv)).copy()
    qn = np.zeros((B, T, Hv))
    mk = np.asarray(x["m"], bool) if p.get("mask") else np.ones((B, T), bool)
    for t in range(T):
        qn[:, t] = np.linalg.norm(q[:, t], axis=-1)
        gt = g[:, t]
        dec = gt[:, :, None, None] if gt.ndim == 2 else gt[:, :, None, :]
        Sn = S * dec
        kv = np.einsum("bhvk,bhk->bhv", Sn, k[:, t])
        delta = (v[:, t] - kv) * b[:, t][:, :, None]
        Sn = Sn + delta[:, :, :, None] * k[:, t][:, :, None, :]
        keep = mk[:, t][:, None, None, None]
        S = np.where(keep, Sn, S)
        out[:, t] = np.where(mk[:, t][:, None, None], np.einsum("bhvk,bhk->bhv", S, q[:, t]), 0.0)
        smax = np.maximum(smax, np.abs(Sn).max(axis=(2, 3)))
    return out, S, smax, qn


def gd_ref(x, p, case):
    o, S, _, _ = gd_forward(x, p)
    return [o, S]


def gd_check(got, variants, case):
    o, S, smax, qn = gd_forward(variants[0][0], case.params)
    T = o.shape[1]
    Dk = S.shape[-1]
    k = 16 * (T + Dk + 8) * D.u("float32")
    d = case.dtype
    bo = k * smax[:, None, :, None] * qn[:, :, :, None] * 2 + 2 * D.ulp(o, d) + 2 * D.u(d) * np.abs(o)
    ms = cmp_float(np.asarray(got[0]), o, np.broadcast_to(bo, o.shape), d, out=0)
    bs = np.broadcast_to(k * smax[:, :, None, None] * 2, S.shape) + 2 * D.ulp(S, "float32")
    return ms + cmp_float(np.asarray(got[1]), S, bs, "float32", out=1)


# ----------------------------------------------------------------------------- build

def build():
    for nm, (fn, _f, dts) in CMP.items():
        code = f"{fn}(x, y) if p['s'] is None else {fn}(x, p['s'])"
        register(OpSpec(nm, LIB, "cmp", cmp_gen(nm), mkcall(LIB, code), cmp_ref(nm), cmp_check(nm), code=code,
                        dtypes=dts, weight=0.4, category="incorrect algorithm"))
    register(OpSpec("m_logical_not", LIB, "cmp", lnot_gen, mkcall(LIB, "mx.logical_not(x)"),
                    lambda x, p, c: [np.asarray(x["x"]) == 0], exact_any, code="mx.logical_not(x)", dtypes=ALL_DT,
                    weight=0.3))
    code = "mx.where(c, x if p['sx'] is None else p['sx'], y)"
    register(OpSpec("m_where", LIB, "select", where_gen, mkcall(LIB, code), where_ref, exact_any, code=code,
                    dtypes=ALL_DT, weight=0.6))
    code = f"x[{SEL}]"
    register(OpSpec("m_gather", LIB, "index_dt", index_gen("m_gather"), mkcall(LIB, code), gather_ref, exact_any,
                    code=code, dtypes=ALL_DT, weight=1.0))
    code = f"(lambda a, idx, v: (a.__setitem__(idx, v), a)[1])(x, {SEL}, v)"
    register(OpSpec("m_scatter_set", LIB, "index_dt", index_gen("m_scatter_set"), mkcall(LIB, code), scatter_ref,
                    exact_any, code=code, dtypes=SC_DT, weight=1.0))
    code = f"getattr(x.at[{SEL}], p['op'])(v)"
    register(OpSpec("m_scatter_op", LIB, "index_dt", index_gen("m_scatter_op"), mkcall(LIB, code), scatter_ref,
                    scatter_check, code=code, dtypes=SC_DT + ("complex64",), weight=1.5))
    code = "mx.take_along_axis(x, i, axis=p['axis'])"
    register(OpSpec("m_take_along", LIB, "index_dt", along_gen("m_take_along"), mkcall(LIB, code), along_ref,
                    exact_any, code=code, dtypes=ALL_DT, weight=0.6))
    code = "mx.put_along_axis(x, i, v, axis=p['axis'])"
    register(OpSpec("m_put_along", LIB, "index_dt", along_gen("m_put_along"), mkcall(LIB, code), along_ref,
                    exact_any, code=code, dtypes=SC_DT, weight=0.6))
    code = "mx.take(x, i, axis=p['axis'])"
    register(OpSpec("m_take", LIB, "index_dt", take_gen, mkcall(LIB, code), take_ref, exact_any, code=code,
                    dtypes=ALL_DT, weight=0.6))
    code = ("mx.fast.gated_delta_update(q, k, v, g, b, initial_state=(h if p['h0'] else None), "
            "mask=(m if p['mask'] else None))")
    register(OpSpec("gated_delta", LIB, "gated_delta", gd_gen, mkcall(LIB, code), gd_ref, gd_check, code=code,
                    dtypes=FL, weight=1.0, note="outputs: o, final state (float32)"))
