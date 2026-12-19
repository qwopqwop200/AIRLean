"""Reductions and scans: sum, mean, prod, max/min, argmax/argmin, logsumexp, cumsum/cumprod/
cummax, logcumsumexp, var/std, norm, any/all.

Error models (u = unit roundoff of the *input* dtype, valid for any summation order and any
accumulator at least as wide as the input; lean/AIRLean/Bounds/ErrorBounds.lean, FormatBounds.lean;
the formulas are evaluated by airlean/fuzz/bounds_gen.py, generated from lean/AIRLean/Bounds):
  sum/cumsum:      |err| <= (n+2) u sum|x|, output rounding included (`sum_python`); n = number
                   of elements summed (for a scan: in the prefix)
  mean:            |err| <= ((n+2) u + (n-1) u^2) sum|x| / n  (`mean_bound` + `round_out`)
  overflow:        no partial sum overflows unless (1 + (n-1) u) sum|x| > max finite
                   (`add_operand_mag`); such rows are 'loose' (not checked)
  prod/cumprod:    |err| <= (2n+4) u |ref|, rows where some partial product could leave the
                   dtype range in *some* order are 'loose' (not checked).
  logsumexp:       S = sum exp(x - m) computed with rescalings (KernelBounds.rescaled_bound,
                   opbase.rescaled_sum) within beta S; then log, + m and the output rounding
  flush to zero:   rows (sum/mean/cumsum) with a nonzero |x| < 2^-102 (float32/bfloat16) may form
                   subnormal partial sums and are 'loose' (opbase.tiny_terms)
  var:             the larger of the proved two-pass bound (`varBound`) and the unproved bound for
                   updating (Welford) algorithms 4(n+4) u kappa S2/(n-ddof) + n*delta^2/(n-ddof),
                   kappa = sqrt(1 + n mean^2/S2), delta = n u max|x| (`varUpdating`).
                   The naive E[x^2]-E[x]^2 formula has error ~kappa^2 u and is flagged when
                   kappa >> n.
  std:             min(B_var/std, sqrt(B_var)) + 4 ulp
"""
from __future__ import annotations

import math

import numpy as np

from . import bounds_gen as bg
from . import dtypes as D
from . import gen as G
from . import refmath as sp
from .core import Case, OpSpec
from .opbase import FLUSH_SUM, acc_u, exact_check, mkcall, register, rescaled_sum, sum_overflows, tiny_terms
from .tolerance import Mismatch, cmp_exact, cmp_float, ftz


def red_gen(name, lib, dtypes, multi_axis=False, allow_none=True, vals=None, scan=False):
    def g(ctx: G.Ctx) -> Case:
        d = ctx.choice(dtypes)
        nd = int(ctx.choice([1, 2, 2, 3, 4]))
        ax = int(ctx.rng.integers(nd))
        shape = []
        for i in range(nd):
            shape.append(int(ctx.choice(G.REDUCE_N)) if i == ax else int(ctx.choice(G.MED if nd <= 2 else G.SMALL)))
        while math.prod(shape) > (1 << 22):
            j = int(np.argmax(shape))
            shape[j] = max(1, shape[j] // 4 + 1)
        if ctx.coin(0.03):
            shape[int(ctx.rng.integers(nd))] = 0
        shape = tuple(shape)
        axis = ax - nd if ctx.coin(0.3) else ax
        if not scan:
            if allow_none and ctx.coin(0.12):
                axis = None
            elif multi_axis and nd >= 2 and ctx.coin(0.25):
                axs = sorted(set([ax, int(ctx.rng.integers(nd))]))
                axis = axs if len(axs) > 1 else ax
        base_shape, ops = G.layout_for(ctx, shape)
        n = int(np.prod(base_shape))
        if d in D.FLOATS:
            v = vals(ctx, n, d) if vals else G.float_values(ctx, n, d)
            x = D.round_to(v, d).reshape(base_shape)
        else:
            x = G.int_values(ctx, n, d, **({"lo": -3, "hi": 3} if name in ("prod", "cumprod") else {})).reshape(base_shape)
        params = {"axis": axis, "keepdims": bool(ctx.coin(0.3)) if not scan else False}
        if scan and lib == "mlx":
            params["reverse"] = bool(ctx.coin(0.3))
            params["inclusive"] = bool(ctx.coin(0.7))
        return Case(name, lib, d, {"x": x}, views={"x": ops} if ops else {}, params=params, tag="reduce")
    return g


def _ax(p):
    a = p["axis"]
    return tuple(a) if isinstance(a, list) else a


def _n(x, p):
    a = _ax(p)
    if a is None:
        return x.size
    if isinstance(a, tuple):
        return int(np.prod([x.shape[i] for i in a]))
    return x.shape[a]


def int_wrap_check(got, variants, case):
    ms = []
    for i, g in enumerate(got):
        e = variants[0][1][i]
        if np.asarray(e).dtype == object:
            if g.dtype == np.bool_:
                e = np.asarray(e).astype(bool)
            else:
                e = D.int_wrap(e, g.dtype.name)
        ms += cmp_exact(g, np.asarray(e), out=i)
    return ms


# ----------------------------------------------------------------------------- sum / mean

def sum_ref(x, p, c):
    a = x["x"]
    if a.dtype.kind in "iub":
        s = np.sum(a.astype(object), axis=_ax(p), keepdims=p["keepdims"])
        return [np.asarray(s, dtype=object)]
    return [np.sum(a, axis=_ax(p), keepdims=p["keepdims"])]


def sum_bound(mean=False):
    def b(x, r, c, i):
        a = x["x"]
        d = c.dtype
        n = _n(a, p=c.params)
        fin = np.where(np.isfinite(a), np.abs(a), 0.0)
        s = np.sum(fin, axis=_ax(c.params), keepdims=c.params["keepdims"])
        u = acc_u(d)
        return (bg.mean_bound if mean else bg.sum_bound)(n, u, s)
    return b


def loose_sum(x, c):
    a = x["x"]
    fin = np.where(np.isfinite(a), np.abs(a), 0.0)
    s = np.sum(fin, axis=_ax(c.params), keepdims=c.params["keepdims"])
    return sum_overflows(_n(a, c.params), s, c.dtype) | tiny_terms(a, FLUSH_SUM, c.dtype, _ax(c.params),
                                                                  c.params["keepdims"])


def float_red_check(bound_fn, loose_fn=None):
    def check(got, variants, case):
        if case.dtype not in D.FLOATS:
            return int_wrap_check(got, variants, case)
        ms = []
        for i, g in enumerate(got):
            refs = [(v[1][i], bound_fn(v[0], v[1][i], case, i)) for v in variants]
            loose = loose_fn(variants[0][0], case) if loose_fn else None
            ms += cmp_float(g, refs[0][0], refs[0][1], case.dtype, alts=refs[1:], out=i, loose=loose)
        return ms
    return check


# ----------------------------------------------------------------------------- prod

def prod_ref(x, p, c):
    a = x["x"]
    if a.dtype.kind in "iub":
        f = np.prod(a.astype(object), axis=_ax(p), keepdims=p["keepdims"])
        return [np.asarray(f, dtype=object)]
    return [np.prod(a, axis=_ax(p), keepdims=p["keepdims"])]


def prod_vals(ctx, n, d):
    v = ctx.rng.uniform(0.5, 2.0, n) * ctx.rng.choice([-1.0, 1.0], n)
    m = ctx.rng.random(n) < ctx.choice([0.0, 0.001, 0.02])
    v[m] = ctx.rng.choice(np.array([0.0, -0.0, np.nan, np.inf, -np.inf, 1e-30, 1e30]), int(m.sum()))
    return v


def _prod_loose(x, c, axis, keepdims=True):
    a = np.abs(x["x"])
    d = c.dtype
    with np.errstate(all="ignore"):
        la = np.where((a > 0) & np.isfinite(a), np.log2(np.where(a > 0, a, 1.0)), 0.0)
        hi = np.sum(np.maximum(la, 0), axis=axis, keepdims=keepdims)
        lo = np.sum(np.minimum(la, 0), axis=axis, keepdims=keepdims)
    lim_hi = math.log2(D.max_finite(d)) - 1
    lim_lo = math.log2(D.min_normal(d)) + 1
    # zero times inf (any order) -> NaN or 0/inf ambiguity
    z = np.any(a == 0, axis=axis, keepdims=keepdims) & np.any(np.isinf(a), axis=axis, keepdims=keepdims)
    return (hi > lim_hi) | (lo < lim_lo) | z


def prod_bound(x, r, c, i):
    n = _n(x["x"], c.params)
    return (2 * n + 4) * D.u(c.dtype) * np.abs(r) + 2 * D.ulp(r, c.dtype)


# ----------------------------------------------------------------------------- max/min/argmax

def maxmin_ref(fn):
    def r(x, p, c):
        # numpy refuses an empty reduced extent (no identity); an empty tensor reduced over a
        # non-empty axis has an empty result
        return [fn(x["x"], axis=_ax(p), keepdims=p["keepdims"])]
    return r


def arg_ref(kind):
    def r(x, p, c):
        a = x["x"]
        if c.lib == "mlx" and a.size == 0:
            raise ValueError("MLX refuses argmax / argmin of a zero-size array")
        f = np.argmax if kind == "max" else np.argmin
        ax = p["axis"]
        res = f(a, axis=ax, keepdims=p["keepdims"]) if ax is not None else np.asarray(f(a))
        if ax is None and p["keepdims"]:
            res = res.reshape((1,) * a.ndim)
        return [res.astype(np.int64)]
    return r


def arg_check(kind):
    def check(got, variants, case):
        x = ftz(variants[0][0]["x"], case.dtype) if case.dtype in D.FLOATS else variants[0][0]["x"]
        ref = variants[0][1][0]
        g = np.asarray(got[0]).astype(np.int64)
        if g.shape != ref.shape:
            return [Mismatch("shape", note=f"{g.shape} vs {ref.shape}")]
        ax = case.params["axis"]
        if ax is None:
            xf = x.reshape(-1)
            gv = xf[np.clip(g.reshape(-1), 0, xf.size - 1)]
            rv = xf[ref.reshape(-1)]
            oob = (g.reshape(-1) < 0) | (g.reshape(-1) >= xf.size)
        else:
            axn = ax % x.ndim
            n = x.shape[axn]
            gk = g if case.params["keepdims"] else np.expand_dims(g, axn)
            rk = ref if case.params["keepdims"] else np.expand_dims(ref, axn)
            oob = ((gk < 0) | (gk >= n)).reshape(-1)
            gv = np.take_along_axis(x, np.clip(gk, 0, n - 1), axn).reshape(-1)
            rv = np.take_along_axis(x, rk, axn).reshape(-1)
        same = ((gv == rv) | (np.isnan(gv) & np.isnan(rv))) & ~oob
        exact = g.reshape(-1) == ref.reshape(-1)
        if len(variants) > 1:
            # values are compared after the GPU flush (ftz above), so the first occurrence must be
            # taken in the flushed input too: distinct subnormals that flush to 0 are a genuine tie
            # for the GPU (e.g. bf16 argmax over [9.2e-41, 5.9e-39] -> 0, both flushed).
            exact |= g.reshape(-1) == np.asarray(variants[1][1][0]).reshape(-1)
        bad = ~same
        ties = same & ~exact
        if bad.any():
            i = int(np.flatnonzero(bad)[0])
            wi = [int(t) for t in np.unravel_index(i, g.shape)] if g.ndim else []
            return [Mismatch("index", n_bad=int(bad.sum()), n_total=int(bad.size), where=wi, got=int(g.reshape(-1)[i]),
                             exp=int(ref.reshape(-1)[i]), note=f"value at returned index {gv[i]!r} vs {kind} {rv[i]!r}"
                             + (" (index out of range)" if oob[i] else ""))]
        if ties.any():
            i = int(np.flatnonzero(ties)[0])
            wi = [int(t) for t in np.unravel_index(i, g.shape)] if g.ndim else []
            return [Mismatch("tie", n_bad=int(ties.sum()), n_total=int(ties.size), where=wi, got=int(g.reshape(-1)[i]),
                             exp=int(ref.reshape(-1)[i]), note="tied value; returned index is not the first occurrence")]
        return []
    return check


def tie_vals(ctx, n, d):
    k = ctx.choice(["ints", "normal", "const", "special"])
    if k == "ints":
        return ctx.rng.integers(-3, 4, n).astype(float)
    if k == "const":
        return np.full(n, float(ctx.choice([0.0, -0.0, 1.0, -np.inf, np.inf])))
    if k == "special":
        return G.float_values(ctx, n, d, p_special=0.2)
    return G.float_values(ctx, n, d)


# ----------------------------------------------------------------------------- logsumexp

def lse_ref(x, p, c):
    a = x["x"]
    ax = _ax(p)
    with np.errstate(all="ignore"):
        r = sp.logsumexp(a, axis=ax, keepdims=p["keepdims"])
        hasnan = np.any(np.isnan(a), axis=ax, keepdims=p["keepdims"])
        r = np.where(hasnan, np.nan, r)
        # +inf and -inf only (no NaN): +inf
    return [r]


def _lse_nan_inf_rows(x, c):
    """MLX only: reduced rows that hold NaN *and* +-inf. MLX's running max never selects NaN, so
    `isinf(max) ? max : ...` returns +-inf there; the CPU backend drops NaN for some orders too
    ([inf, nan] -> inf, [-inf, nan] -> -inf). Undocumented, library-wide convention: accept any of
    {nan, +inf, -inf}. Rows with NaN and no inf stay strict (NaN expected)."""
    if c.lib != "mlx":
        return None
    a = x["x"]
    ax = _ax(c.params)
    kd = c.params["keepdims"]
    return np.any(np.isnan(a), axis=ax, keepdims=kd) & np.any(np.isinf(a), axis=ax, keepdims=kd)


def _lse_sum_overflows(x, c):
    """Rows where a partial sum of exp(x - max) may overflow: (1 + (n - 1) u) G reaches the
    largest finite value (`KernelBounds.rescaled_range`, opbase.rescaled_sum's smax; each partial
    sum is the sum of a subset). An accumulator as wide as the input (float16) may then be inf
    (MLX's composite logsumexp over several axes; AIRLean-bugs/mlx-logsumexp-f16-multiaxis)."""
    a = np.asarray(x["x"], np.float64)
    ax = _ax(c.params)
    G, n = rescaled_sum(a, ax, c.dtype)[4:]
    smax = bg.rescaled_max(n, acc_u(c.dtype), G)
    if not c.params["keepdims"]:
        smax = np.squeeze(smax, axis=ax)
    return smax >= D.max_finite(c.dtype)


def lse_check(got, variants, case):
    amb = _lse_nan_inf_rows(variants[0][0], case)
    ovf = _lse_sum_overflows(variants[0][0], case)
    loose = ovf if amb is None else (ovf | amb)
    ms = float_red_check(lse_bound, loose_fn=lambda x, c: loose)(got, variants, case)
    if amb is not None and np.any(amb):
        g = np.asarray(got[0], dtype=np.float64)
        if g.shape == np.shape(amb):
            bad = amb & np.isfinite(g)
            if bad.any():
                j = np.unravel_index(int(np.flatnonzero(bad.reshape(-1))[0]), bad.shape)
                ms.append(Mismatch("special", n_bad=int(bad.sum()), n_total=int(bad.size), where=[int(t) for t in j],
                                   got=g[j], exp=float("nan"),
                                   sample=[(j, g[j], {"any_of": [float("nan"), float("inf"), float("-inf")], "rtol": 0.0}, None)],
                                   note="row with NaN and +-inf produced a finite value (expected NaN, +inf or -inf)"))
    return ms


def lse_parts(x, axis, d):
    """logsumexp's normaliser, with keepdims: (m, n, G, S, L = log S, lsm >= log smax) for
    `bounds_gen.lse_err`: |log S' - log S| <= beta / (1 - beta) when |S' - S| <= beta S
    (|log(1 + z)| <= |z| / (1 - |z|)), then log (4 ulp <= 8u) and a rounding to the output type
    (u). Without that (beta >= 1), 1 <= S' <= smax and 1 <= S <= n still bound |log S' - log S|."""
    m, _, _, S, G, n = rescaled_sum(x, axis, d)
    with np.errstate(all="ignore"):
        lsm = np.nextafter(np.log(bg.rescaled_max(n, acc_u(d), G)), np.inf)
        return m, n, G, S, np.log(S), lsm


def lse_bound(x, r, c, i):
    """`KernelBounds.rescaled_bound` (MLX's looped kernel: a running maximum, the partial sum
    rescaled by fast::exp(m_old - m_new) when it grows), then log, the addition of m and the
    output rounding (`bounds_gen.lse_bound`)."""
    ax = _ax(c.params)
    _, n, G, S, L, lsm = lse_parts(np.asarray(x["x"], np.float64), ax, c.dtype)
    if not c.params["keepdims"]:
        G, S, L, lsm = (np.squeeze(v, axis=ax) for v in (G, S, L, lsm))
    return bg.lse_bound(n, acc_u(c.dtype), G, S, L, lsm, np.abs(np.asarray(r, np.float64)))


# ----------------------------------------------------------------------------- scans

def _scan(a, axis, op, reverse=False, inclusive=True):
    if a.shape[axis] == 0:
        return np.zeros(a.shape, dtype=np.float64 if a.dtype.kind == "f" or op == "abs" else a.dtype)
    if reverse:
        a = np.flip(a, axis)
    if op == "sum":
        r = np.cumsum(a, axis=axis)
    elif op == "prod":
        r = np.cumprod(a, axis=axis)
    elif op == "max":
        r = np.maximum.accumulate(a, axis=axis) if a.dtype.kind != "f" else _nan_accum(a, axis, np.fmax)
    elif op == "min":
        r = np.minimum.accumulate(a, axis=axis) if a.dtype.kind != "f" else _nan_accum(a, axis, np.fmin)
    elif op == "lse":
        r = np.logaddexp.accumulate(a, axis=axis)
        nanseen = np.logical_or.accumulate(np.isnan(a), axis=axis)
        r = np.where(nanseen, np.nan, r)
    elif op == "abs":
        r = np.cumsum(np.where(np.isfinite(a), np.abs(a), 0.0), axis=axis)
    if not inclusive:
        ident = {"sum": 0, "prod": 1, "max": -np.inf, "min": np.inf, "lse": -np.inf, "abs": 0}[op]
        if a.dtype.kind in "iub" and op in ("max", "min"):
            info = np.iinfo(a.dtype)
            ident = info.min if op == "max" else info.max
        r = np.moveaxis(r, axis, -1)
        pad = np.full(r.shape[:-1] + (1,), ident, dtype=r.dtype)
        r = np.concatenate([pad, r[..., :-1]], axis=-1)
        r = np.moveaxis(r, -1, axis)
    if reverse:
        r = np.flip(r, axis)
    return r


def _nan_accum(a, axis, f):
    """Running max / min (f = np.fmax / np.fmin) that is NaN from the first NaN on."""
    r = f.accumulate(a, axis=axis)
    nanseen = np.logical_or.accumulate(np.isnan(a), axis=axis)
    return np.where(nanseen, np.nan, r)


def scan_ref(op):
    def r(x, p, c):
        a = x["x"]
        ax = p["axis"]
        if a.dtype.kind in "iub" and op in ("sum", "prod"):
            if a.shape[ax] == 0:
                return [np.zeros(a.shape, dtype=object)]
            a = a.astype(object)
            fn = (lambda v, axis: np.cumsum(v, axis=axis)) if op == "sum" else (lambda v, axis: np.cumprod(v, axis=axis))
            rev, inc = p.get("reverse", False), p.get("inclusive", True)
            if rev:
                a = np.flip(a, ax)
            res = fn(a, ax)
            if not inc:
                res = np.moveaxis(res, ax, -1)
                pad = np.full(res.shape[:-1] + (1,), 0 if op == "sum" else 1, dtype=object)
                res = np.moveaxis(np.concatenate([pad, res[..., :-1]], axis=-1), -1, ax)
            if rev:
                res = np.flip(res, ax)
            return [np.asarray(res, dtype=object)]
        return [_scan(a, ax, op, p.get("reverse", False), p.get("inclusive", True))]
    return r


def _prefix(a, p):
    """Per scan output: the number of elements it combines and their sum|x| (every scan
    algorithm computes an output as a summation tree over its own prefix)."""
    rv, inc = p.get("reverse", False), p.get("inclusive", True)
    return (_scan(np.ones(a.shape), p["axis"], "sum", rv, inc), _scan(a, p["axis"], "abs", rv, inc))


def cumsum_bound(x, r, c, i):
    n, s = _prefix(x["x"], c.params)
    return bg.sum_bound(n, acc_u(c.dtype), s)


def cumsum_loose(x, c):
    a, ax = x["x"], c.params["axis"]
    return sum_overflows(*_prefix(a, c.params), c.dtype) | tiny_terms(a, FLUSH_SUM, c.dtype, ax, True)


def cumprod_bound(x, r, c, i):
    n = x["x"].shape[c.params["axis"]]
    return (2 * n + 4) * D.u(c.dtype) * np.abs(r) + 2 * D.ulp(r, c.dtype)


def cumprod_loose(x, c):
    return np.broadcast_to(_prod_loose(x, c, c.params["axis"], True), x["x"].shape)


def lcse_bound(x, r, c, i):
    """logcumsumexp: (n+16) u + 2u max|x_j| over the elements combined so far (the inclusive
    prefix, a suffix for reverse scans; an exclusive scan combines a subset) + 16 ulp(ref)."""
    a, p = x["x"], c.params
    m = _scan(np.where(np.isfinite(a), np.abs(a), 0), p["axis"], "max", p.get("reverse", False))
    return (a.shape[p["axis"]] + 16) * acc_u(c.dtype) + 2 * acc_u(c.dtype) * m + 16 * D.ulp(r, c.dtype)


def cummax_torch_ref(op):
    def r(x, p, c):
        a = x["x"]
        v = _scan(a, p["axis"], op)
        return [v, np.zeros(v.shape, np.int64)]   # indices validated separately
    return r


def cummax_torch_check(op):
    def check(got, variants, case):
        x = variants[0][0]["x"]
        v = variants[0][1][0]
        ms = cmp_exact(got[0], v, out=0, d=case.dtype)
        if ms and len(variants) > 1:
            ms2 = cmp_exact(got[0], variants[1][1][0], out=0, d=case.dtype)
            if not ms2:
                ms, x, v = ms2, variants[1][0]["x"], variants[1][1][0]
        if ms:
            return ms
        idx = np.asarray(got[1]).astype(np.int64)
        ax = case.params["axis"] % x.ndim
        n = x.shape[ax]
        pos = np.arange(n).reshape([-1 if i == ax else 1 for i in range(x.ndim)])
        oob = (idx < 0) | (idx > pos)
        val = np.take_along_axis(x, np.clip(idx, 0, max(n - 1, 0)), ax) if x.size else x
        if case.dtype in D.FLOATS:
            val, v = ftz(val, case.dtype), ftz(v, case.dtype)
        ok = ((val == v) | (np.isnan(val) & np.isnan(v))) & ~oob
        if not ok.all():
            j = np.unravel_index(int(np.flatnonzero(~ok.reshape(-1))[0]), ok.shape)
            return [Mismatch("index", n_bad=int((~ok).sum()), n_total=int(ok.size), where=[int(t) for t in j],
                             got=int(idx[j]), exp=None, out=1, note="cummax index does not point at the running max")]
        return []
    return check


# ----------------------------------------------------------------------------- var / std / norm


def var_ref(std):
    def r(x, p, c):
        a = x["x"]
        ax = _ax(p)
        with np.errstate(all="ignore"):
            v = np.var(a, axis=ax, ddof=p["ddof"], keepdims=p["keepdims"])
            if std:
                v = np.sqrt(v)
        return [v]
    return r


def var_bound(std):
    def b(x, r, c, i):
        a = x["x"]
        p = c.params
        ax = _ax(p)
        d = c.dtype
        u = acc_u(d)
        n = _n(a, p)
        with np.errstate(all="ignore"):
            af = np.where(np.isfinite(a), a, 0.0)
            mean = np.mean(af, axis=ax, keepdims=True)
            s2 = np.sum((af - mean) ** 2, axis=ax, keepdims=True)
            kappa = np.sqrt(1 + n * mean ** 2 / np.where(s2 > 0, s2, np.inf))
            kappa = np.where(s2 > 0, kappa, 1.0)
            mx_ = np.max(np.abs(af), axis=ax, keepdims=True) if af.size else 0
            A = np.sum(np.abs(af), axis=ax, keepdims=True)
            N = n - p["ddof"]
            bv = np.maximum(bg.var_bound(n, u, A, s2, N, s2 / max(N, 1)), bg.var_updating(n, u, kappa, s2, mx_, N))
            if not p["keepdims"]:
                bv = np.squeeze(bv, axis=ax) if ax is not None else bv.reshape(())
            if std:
                sd = np.asarray(r)
                bb = np.minimum(np.where(sd > 0, bv / np.where(sd > 0, sd, 1), np.inf), np.sqrt(bv))
                return bb + 4 * D.ulp(r, d) + math.sqrt(D.min_normal(d))
            return bv + 4 * D.ulp(r, d)
    return b


def var_loose(x, c):
    """Rows where a partial sum of either pass may overflow in some order (`bounds_gen.var_ovf`)."""
    a = x["x"]
    p = c.params
    ax = _ax(p)
    af = np.where(np.isfinite(a), np.abs(a), 0.0)
    mx_ = np.max(af, axis=ax, keepdims=p["keepdims"]) if af.size else 0
    n = _n(a, p)
    return sum_overflows(n, np.sum(af, axis=ax, keepdims=p["keepdims"]), c.dtype) | (
        bg.var_ovf(n, acc_u(c.dtype), mx_) >= D.max_finite(c.dtype))


def var_vals(ctx, n, d):
    k = ctx.choice(["generic", "offset", "offset", "tiny"])
    if k == "offset":   # small variance around a large mean: exposes E[x^2]-E[x]^2
        m = float(ctx.choice([10.0, 100.0, 1000.0, -300.0, 1e4]))
        s = m * float(ctx.choice([1e-2, 1e-3, 1e-4]))
        return m + s * ctx.rng.standard_normal(n)
    if k == "tiny":
        return ctx.rng.standard_normal(n) * 1e-3
    return G.float_values(ctx, n, d)


def norm_ref(x, p, c):
    a = x["x"]
    o = p["ord"]
    with np.errstate(all="ignore"):
        if o == 2:
            r = np.sqrt(np.sum(a * a, axis=_ax(p), keepdims=p["keepdims"]))
        elif o == 1:
            r = np.sum(np.abs(a), axis=_ax(p), keepdims=p["keepdims"])
        else:
            r = np.max(np.abs(a), axis=_ax(p), keepdims=p["keepdims"])
    return [r]


def norm_bound(x, r, c, i):
    """ord inf: exact. ord 1: a sum of |x| (`sum_python`). ord 2 (`bounds_gen.norm2_bound`): the
    sum of squares, (x / scale)^2 when the implementation rescales (relative error (1 + u)^3 - 1),
    is within c = (n - 1) u (1 + w) + w, its square root within t = c / (2 - c) (c <= 1) or c,
    then sqrt (4 ulp), the rescaling multiply and the output rounding. 2 sqrt(n min_normal)
    allows flushed squares."""
    a = x["x"]
    n = _n(a, c.params)
    d = c.dtype
    u = acc_u(d)
    o = c.params["ord"]
    if o == 1:
        return bg.sum_bound(n, u, np.abs(r))
    if o != 2:
        return 0.0
    return bg.norm2_bound(n, u, np.abs(r)) + math.sqrt(n * D.min_normal(d)) * 2


def norm_loose(x, c):
    """Rows whose sum of squares (ord 2) or of |x| (ord 1) may overflow in some order
    (`add_operand_mag`); max |x| (ord inf) cannot."""
    a = x["x"]
    p = c.params
    if p["ord"] not in (1, 2):
        return None
    af = np.where(np.isfinite(a), np.abs(a), 0.0)
    if p["ord"] == 2:
        af = af * af
    s = np.sum(af, axis=_ax(p), keepdims=p["keepdims"])
    return sum_overflows(_n(a, p), s, c.dtype, w=bg.sq_w(acc_u(c.dtype)) if p["ord"] == 2 else 0.0)


# ----------------------------------------------------------------------------- any / all

def anyall_ref(kind):
    def r(x, p, c):
        a = x["x"]
        nz = a != 0
        f = np.any if kind == "any" else np.all
        return [f(nz, axis=_ax(p), keepdims=p["keepdims"])]
    return r


# ----------------------------------------------------------------------------- build

FL = D.FLOATS
MLX_INT = ("int8", "uint8", "int16", "int32", "uint32", "int64")
T_INT = ("int8", "uint8", "int16", "int32", "int64")


def build():
    t_ax = "(p['axis'] if not isinstance(p['axis'], list) else tuple(p['axis']))"
    for lib in ("mlx", "torch"):
        ints = MLX_INT if lib == "mlx" else T_INT
        if lib == "mlx":
            S = lambda f: f"mx.{f}(x, axis=p['axis'] if not isinstance(p['axis'], list) else tuple(p['axis']), keepdims=p['keepdims'])"
        else:
            S = lambda f: f"torch.{f}(x, dim=(tuple(range(x.ndim)) if p['axis'] is None else {t_ax}), keepdim=p['keepdims'])"
        reg = lambda *a, **k: register(OpSpec(*a, **k))
        # sum / mean
        code = S("sum")
        reg("sum", lib, "reduce", red_gen("sum", lib, FL + ints, multi_axis=True), mkcall(lib, code), sum_ref,
            float_red_check(sum_bound(), loose_sum), code=code, weight=2.0)
        code = S("mean")
        reg("mean", lib, "reduce", red_gen("mean", lib, FL, multi_axis=True), mkcall(lib, code),
            lambda x, p, c: [np.mean(x["x"], axis=_ax(p), keepdims=p["keepdims"])],
            float_red_check(sum_bound(mean=True), loose_sum), code=code, weight=1.0)
        # prod
        code = S("prod") if lib == "mlx" else "(torch.prod(x, dim=p['axis'], keepdim=p['keepdims']) if p['axis'] is not None else torch.prod(x).reshape([1]*x.ndim if p['keepdims'] else []))"
        reg("prod", lib, "reduce", red_gen("prod", lib, FL + ints, multi_axis=lib == "mlx", vals=prod_vals),
            mkcall(lib, code), prod_ref,
            float_red_check(prod_bound, lambda x, c: _prod_loose(x, c, _ax(c.params), c.params["keepdims"])), code=code, weight=1.0)
        # max / min
        for f, nf in (("max", np.max), ("min", np.min)):
            code = S(f) if lib == "mlx" else S("amax" if f == "max" else "amin")
            reg(f, lib, "reduce", red_gen(f, lib, FL + ints, multi_axis=True, vals=tie_vals), mkcall(lib, code),
                maxmin_ref(nf), exact_check(), code=code, weight=1.0, category="incorrect algorithm")
        # argmax / argmin
        for f in ("max", "min"):
            if lib == "mlx":
                code = f"mx.arg{f}(x, axis=p['axis'], keepdims=p['keepdims'])"
            else:
                code = f"torch.arg{f}(x, dim=p['axis'], keepdim=p['keepdims'])"
            reg(f"arg{f}", lib, "reduce", red_gen(f"arg{f}", lib, FL + ints, vals=tie_vals), mkcall(lib, code), arg_ref(f),
                arg_check(f), code=code, weight=1.5, tie_documented=(lib == "torch"), category="incorrect algorithm")
        # logsumexp
        code = S("logsumexp")
        reg("logsumexp", lib, "reduce", red_gen("logsumexp", lib, FL, multi_axis=lib == "mlx",
                                                vals=lambda c, n, d: G.float_values(c, n, d) if not c.coin(0.2) else np.full(n, -np.inf)),
            mkcall(lib, code), lse_ref, lse_check, code=code, weight=1.5)
        # scans
        for op, nm in (("sum", "cumsum"), ("prod", "cumprod"), ("max", "cummax"), ("min", "cummin"), ("lse", "logcumsumexp")):
            if lib == "mlx":
                code = f"mx.{nm}(x, axis=p['axis'], reverse=p['reverse'], inclusive=p['inclusive'])"
                if op in ("sum", "prod"):
                    chk = float_red_check(cumsum_bound if op == "sum" else cumprod_bound,
                                          cumsum_loose if op == "sum" else cumprod_loose)
                elif op == "lse":
                    chk = float_red_check(lcse_bound)
                else:
                    chk = exact_check()
                dts = FL if op == "lse" else FL + ints
                reg(nm, lib, "scan", red_gen(nm, lib, dts, scan=True, vals=prod_vals if op == "prod" else (tie_vals if op in ("max", "min") else None)),
                    mkcall(lib, code), scan_ref(op), chk, code=code, weight=1.5)
            else:
                if op in ("sum", "prod"):
                    code = f"torch.{nm}(x, dim=p['axis'])"
                    chk = float_red_check(cumsum_bound if op == "sum" else cumprod_bound, cumsum_loose if op == "sum" else cumprod_loose)
                    reg(nm, lib, "scan", red_gen(nm, lib, FL + ints, scan=True, vals=prod_vals if op == "prod" else None),
                        mkcall(lib, code), scan_ref(op), chk, code=code, weight=1.5)
                elif op == "lse":
                    code = "torch.logcumsumexp(x, dim=p['axis'])"
                    reg(nm, lib, "scan", red_gen(nm, lib, FL, scan=True), mkcall(lib, code), scan_ref(op),
                        float_red_check(lcse_bound),
                        code=code, weight=1.0)
                else:
                    code = f"tuple(torch.{nm}(x, dim=p['axis']))"
                    reg(nm, lib, "scan", red_gen(nm, lib, FL + ints, scan=True, vals=tie_vals), mkcall(lib, code),
                        cummax_torch_ref(op), cummax_torch_check(op), code=code, weight=1.0, category="incorrect algorithm")
        # var / std
        for f in ("var", "std"):
            if lib == "mlx":
                code = f"mx.{f}(x, axis=p['axis'] if not isinstance(p['axis'], list) else tuple(p['axis']), keepdims=p['keepdims'], ddof=p['ddof'])"
            else:
                code = f"torch.{f}(x, dim=(tuple(range(x.ndim)) if p['axis'] is None else {t_ax}), keepdim=p['keepdims'], correction=p['ddof'])"
            g0 = red_gen(f, lib, FL, multi_axis=True, vals=var_vals)

            def gv(ctx, g0=g0):
                c = g0(ctx)
                c.params["ddof"] = int(ctx.choice([0, 1]))
                return c
            reg(f, lib, "reduce", gv, mkcall(lib, code), var_ref(f == "std"), float_red_check(var_bound(f == "std"), var_loose),
                code=code, weight=1.5)
        # norm
        if lib == "mlx":
            code = "mx.linalg.norm(x, ord=p['ord'], axis=p['axis'], keepdims=p['keepdims'])"
        else:
            code = "torch.linalg.vector_norm(x, ord=p['ord'], dim=p['axis'], keepdim=p['keepdims'])"
        g1 = red_gen("norm", lib, FL, allow_none=lib == "torch")

        def gn(ctx, g1=g1, lib=lib):
            c = g1(ctx)
            c.params["ord"] = ctx.choice([2, 2, 1, float("inf")])
            if lib == "mlx" and c.params["axis"] is None:
                c.params["axis"] = -1
            return c
        reg("norm", lib, "reduce", gn, mkcall(lib, code), norm_ref, float_red_check(norm_bound, norm_loose), code=code, weight=1.0)
        # any / all
        for f in ("any", "all"):
            code = S(f) if lib == "mlx" else f"(torch.{f}(x, dim=p['axis'], keepdim=p['keepdims']) if p['axis'] is not None else torch.{f}(x).reshape([1]*x.ndim if p['keepdims'] else []))"

            def vals_any(c, n, d):
                v = np.zeros(n)
                m = c.rng.random(n) < c.choice([0.0, 0.001, 0.5, 1.0])
                v[m] = c.rng.choice([1.0, -1.0, np.nan, 0.5], int(m.sum()))
                return v

            def gany(ctx, f=f, lib=lib):
                c = red_gen(f, lib, ("float32", "float16") + (MLX_INT if lib == "mlx" else T_INT) + ("bool",), multi_axis=lib == "mlx", vals=vals_any)(ctx)
                if c.dtype in D.INTS or c.dtype == "bool":
                    x = c.inputs["x"]
                    n = x.size
                    m = ctx.rng.random(n) < ctx.choice([0.0, 0.001, 0.5, 1.0])
                    v = np.zeros(n, dtype=x.dtype)
                    v[m] = 1 if c.dtype == "bool" else ctx.rng.integers(1, 100, int(m.sum())).astype(x.dtype) * (1 if c.dtype.startswith("u") else ctx.rng.choice([1, -1], int(m.sum())).astype(x.dtype))
                    if c.dtype == "uint8" and m.any():
                        v[m] = np.where(ctx.rng.random(int(m.sum())) < 0.5, 128, 1).astype(np.uint8)
                    c.inputs["x"] = v.reshape(x.shape)
                return c
            reg(f, lib, "reduce", gany, mkcall(lib, code), anyall_ref(f), exact_check(), code=code, weight=0.8,
                category="incorrect algorithm")
