"""sort/argsort/topk/argpartition, gather/take/scatter/index ops, searchsorted/bucketize/histc/unique.

All exact: values compared exactly (subnormals == 0 for float32/bfloat16, -0 == +0, NaN == NaN);
index outputs are validated (in range, distinct, value at index) rather than compared, so any
valid tie order passes unless the API promises stability.  Float scatter-add / index_add / MLX
x.at[i].add with duplicate indices: (cnt + 2) u sum|terms| + 2 ulp per position.
"""
from __future__ import annotations

import math

import numpy as np

from . import bounds_gen as bg
from . import dtypes as D
from . import gen as G
from .core import Case, OpSpec
from .opbase import FLUSH_SUM, acc_u, exact_check, mkcall, register, sum_overflows
from .tolerance import Mismatch, cmp_exact, cmp_float, ftz

FL = D.FLOATS


def _dt(ctx, lib, ints=True):
    opts = list(FL) + (["int32", "int8", "uint8", "int64", "int16"] if ints else [])
    if lib == "mlx" and ints:
        opts += ["uint32", "uint16"]
    w = np.array([4.0 if d == "float32" else 1.0 for d in opts])
    return ctx.choice(opts, p=w / w.sum())


def _vals(ctx, shape, d):
    n = int(np.prod(shape))
    if d in FL:
        k = ctx.choice(["generic", "ties", "special"])
        if k == "ties":
            v = ctx.rng.integers(-3, 4, n).astype(float)
        elif k == "special":
            v = G.float_values(ctx, n, d, p_special=0.1)
        else:
            v = G.float_values(ctx, n, d, p_special=0.0)
        return D.round_to(v, d).reshape(shape)
    return G.int_values(ctx, n, d).reshape(shape)


def sort_gen(name, lib):
    def g(ctx: G.Ctx) -> Case:
        d = _dt(ctx, lib)
        nd = int(ctx.choice([1, 2, 2, 3]))
        ax = int(ctx.rng.integers(nd))
        shape = [int(ctx.choice(G.MED if nd <= 2 else G.SMALL)) for _ in range(nd)]
        shape[ax] = int(ctx.choice(G.BOUNDARY + [16385, 32769, 65537, 131073]))
        while math.prod(shape) > (1 << 21):
            j = int(np.argmax([s if i != ax else 0 for i, s in enumerate(shape)]))
            shape[j] = max(1, shape[j] // 4)
            if all(s == 1 for i, s in enumerate(shape) if i != ax):
                break
        base, ops = G.layout_for(ctx, tuple(shape))
        x = _vals(ctx, base, d)
        p = {"axis": ax if ctx.coin(0.6) else ax - nd}
        if lib == "torch":
            p["descending"] = bool(ctx.coin(0.3))
            p["stable"] = bool(ctx.coin(0.3))
        if name in ("topk", "argpartition"):
            n = shape[ax]
            p["k"] = int(ctx.choice([1, 2, max(1, n // 2), n, min(n, 32), min(n, 33)]))
            p["k"] = max(1, min(n, p["k"]))
            if lib == "torch":
                p["largest"] = bool(ctx.coin(0.7))
        return Case(name, lib, d, {"x": x}, views={"x": ops} if ops else {}, params=p, tag=name)
    return g


def _sort_key(a):
    """Comparison keys: floats with NaN largest; integers as they are (exact for int64)."""
    if a.dtype.kind == "f":
        return np.where(np.isnan(a), np.inf, a)
    return a


def stable_order(x, axis, descending, d, flush=True):
    """Stable argsort with NaN as the largest value and -0 == +0 (one key).
    flush=True: float32/bfloat16 subnormals compare as 0 (Apple GPU flush); flush=False: IEEE
    order (what a CPU backend does)."""
    a = np.moveaxis(x, axis, -1)
    if a.dtype.kind == "f":
        k = ftz(a, d) if flush else np.asarray(a, dtype=np.float64)
        nan = np.isnan(k)
        k = np.where(nan, 0.0, k)
        prim = (~nan).astype(np.int8) if descending else nan.astype(np.int8)
        sec = -k if descending else k
        sec = sec + 0.0     # -0 -> +0
    else:
        prim = np.zeros(a.shape, np.int8)
        sec = -a.astype(np.float64) if descending else a.astype(np.float64)
        if a.dtype in (np.int64, np.uint64):
            sec = (-a.astype(object) if descending else a.astype(object))
    out = np.empty(a.shape, np.int64)
    for i in np.ndindex(*a.shape[:-1]):
        out[i] = np.lexsort((sec[i], prim[i]))
    return np.moveaxis(out, -1, axis)


def sorted_values(a, axis, descending=False):
    """Sorted along axis, NaN the largest value (last, or first when descending)."""
    s = np.sort(a, axis=axis)
    return np.flip(s, axis) if descending else s


def sort_ref(x, p, c):
    a = x["x"]
    v = sorted_values(a, p["axis"], p.get("descending", False))
    return [v] if c.op == "sort" and c.lib == "mlx" else [v, np.zeros(v.shape, np.int64)]


def _check_perm_indices(idx, x, axis, expected_vals, d, stable_ref=None, out=1):
    idx = np.asarray(idx).astype(np.int64)
    n = x.shape[axis]
    if idx.shape != expected_vals.shape:
        return [Mismatch("shape", note=f"indices {idx.shape} vs {expected_vals.shape}", out=out)]
    oob = (idx < 0) | (idx >= n)
    if oob.any():
        j = np.unravel_index(int(np.flatnonzero(oob.reshape(-1))[0]), oob.shape)
        return [Mismatch("index", n_bad=int(oob.sum()), n_total=int(oob.size), where=[int(t) for t in j],
                         got=int(idx[j]), note="index out of range", out=out)]
    vals = np.take_along_axis(x, idx, axis)
    xf = ftz(vals, d) if x.dtype.kind == "f" else vals
    ef = ftz(expected_vals, d) if x.dtype.kind == "f" else expected_vals
    eq = (xf == ef) | ((np.isnan(xf) & np.isnan(ef)) if x.dtype.kind == "f" else False)
    if not np.all(eq):
        j = np.unravel_index(int(np.flatnonzero(~eq.reshape(-1))[0]), eq.shape)
        return [Mismatch("index", n_bad=int((~eq).sum()), n_total=int(eq.size), where=[int(t) for t in j],
                         got=int(idx[j]), exp=None, note=f"x[index]={vals[j]!r} but sorted value is {expected_vals[j]!r}", out=out)]
    srt = np.sort(np.moveaxis(idx, axis, -1), axis=-1)
    if np.any(srt[..., 1:] == srt[..., :-1]):
        # in range, as many as the values and distinct: a permutation (sort) or a selection (topk)
        return [Mismatch("index", note="duplicate indices", out=out)]
    if stable_ref is not None:
        refs = list(stable_ref) if isinstance(stable_ref, (tuple, list)) else [stable_ref]
        # a row (1-D slice along `axis`) passes if it equals ANY accepted stable order (flushed
        # or IEEE subnormal order); report the first accepted order on the failing rows
        im = np.moveaxis(idx, axis, -1)
        row_ok = np.zeros(im.shape[:-1], bool)
        for r in refs:
            row_ok |= np.all(im == np.moveaxis(np.asarray(r), axis, -1), axis=-1)
        if row_ok.all():
            return []
        bad_rows = np.broadcast_to(np.expand_dims(~row_ok, -1), im.shape)
        r0 = np.moveaxis(np.asarray(refs[0]), axis, -1)
        ms = cmp_exact(np.where(bad_rows, im, r0), r0, out=out)
        if ms:
            rm = [np.moveaxis(np.asarray(r), axis, -1) for r in refs]
            samp = []
            for s in ms[0].sample:
                alts = sorted({int(r[tuple(s[0])]) for r in rm})
                # several accepted orders: the expected index is any of them (the standalone repro
                # must not call the CPU's IEEE order wrong)
                e = s[2] if len(alts) == 1 else {"any_of": alts, "rtol": 0.0}
                samp.append((tuple(_unmove(list(s[0]), axis, idx.ndim)), s[1], e))
            # indices back in the caller's layout
            ms[0].where = _unmove(ms[0].where, axis, idx.ndim)
            ms[0].sample = samp
            ms[0].note = "stable sort order violated"
        return ms
    return []


def _unmove(where, axis, nd):
    """Map an index of np.moveaxis(a, axis, -1) back to an index of a."""
    if where is None:
        return where
    w = list(where)
    last = w.pop()
    w.insert(axis % nd, last)
    return [int(t) for t in w]


def sort_check(got, variants, case):
    x = variants[0][0]["x"]
    p = case.params
    d = case.dtype
    ref = variants[0][1][0]
    ms = cmp_exact(got[0], ref, d=d) if case.op == "sort" else []
    if ms:
        return ms
    if len(got) > 1 or case.op == "argsort":
        idx = got[1] if case.op == "sort" else got[0]
        st = None
        if p.get("stable"):
            # GPU (flushes float32/bf16 subnormals) and CPU (IEEE) orders are both correct
            st = (stable_order(x, p["axis"], p.get("descending", False), d, flush=True),)
            if x.dtype.kind == "f" and d in ("float32", "bfloat16"):
                st += (stable_order(x, p["axis"], p.get("descending", False), d, flush=False),)
        return _check_perm_indices(idx, x, p["axis"], ref, d, st, out=1 if case.op == "sort" else 0)
    return []


def argsort_ref(x, p, c):
    return [sorted_values(x["x"], p["axis"], p.get("descending", False))]


def topk_ref(x, p, c):
    a = x["x"]
    ax = p["axis"]
    largest = p.get("largest", True)
    s = sorted_values(a, ax, descending=largest)
    s = np.take(s, np.arange(p["k"]), axis=ax)
    if c.lib == "torch":
        return [s, np.zeros(s.shape, np.int64)]
    return [s]


def topk_check(got, variants, case):
    x = variants[0][0]["x"]
    p = case.params
    d = case.dtype
    ref = variants[0][1][0]
    g = np.asarray(got[0])
    if g.shape != ref.shape:
        return [Mismatch("shape", note=f"{g.shape} vs {ref.shape}")]
    if case.lib == "mlx":   # unsorted output
        gs = sorted_values(g, p["axis"], True)
        return cmp_exact(gs, ref, d=d)
    ms = cmp_exact(g, ref, d=d)
    if ms:
        return ms
    return _check_perm_indices(got[1], x, p["axis"], ref, d, None, out=1)


def argpart_check(got, variants, case):
    x = variants[0][0]["x"]
    p = case.params
    ax = p["axis"] % x.ndim
    idx = np.asarray(got[0]).astype(np.int64)
    if idx.shape != x.shape:
        return [Mismatch("shape", note=f"{idx.shape} vs {x.shape}")]
    n = x.shape[ax]
    if ((idx < 0) | (idx >= n)).any():
        return [Mismatch("index", note="index out of range")]
    srt = np.sort(np.moveaxis(idx, ax, -1), axis=-1)
    if not np.all(srt == np.arange(n)):
        return [Mismatch("index", note="indices are not a permutation")]
    v = np.take_along_axis(x, idx, ax)
    k = p["k"] - 1
    key = _sort_key(ftz(v, case.dtype) if x.dtype.kind == "f" else v)
    kth = np.take(key, [k], axis=ax)
    ref_sorted = _sort_key(ftz(np.sort(x, axis=ax), case.dtype) if x.dtype.kind == "f" else np.sort(x, axis=ax))
    if not np.array_equal(kth, np.take(ref_sorted, [k], axis=ax)):
        return [Mismatch("index", note="kth element is not the kth smallest")]
    before = np.take(key, np.arange(k), axis=ax)
    after = np.take(key, np.arange(k + 1, n), axis=ax)
    if (before > kth).any() or (after < kth).any():
        return [Mismatch("index", note="partition property violated")]
    return []


# ----------------------------------------------------------------------------- gather / scatter

def _idx(ctx, n, shape, neg=False):
    m = int(np.prod(shape))
    if n == 0:
        return np.zeros(shape, np.int64)
    v = ctx.rng.integers(0, n, m)
    if neg:
        flip = ctx.rng.random(m) < 0.5
        v = np.where(flip, v - n, v)
    return v.reshape(shape)


def gather_gen(name, lib):
    def g(ctx: G.Ctx) -> Case:
        d = _dt(ctx, lib)
        nd = int(ctx.choice([1, 2, 2, 3]))
        shape = [int(ctx.choice(G.MED if nd <= 2 else G.SMALL)) for _ in range(nd)]
        ax = int(ctx.rng.integers(nd))
        if ctx.coin(0.3):
            shape[ax] = int(ctx.choice([65537, 100000, 1 << 18]))
        while math.prod(shape) > (1 << 21):
            j = int(np.argmax([s if i != ax else 0 for i, s in enumerate(shape)]))
            shape[j] = max(1, shape[j] // 4)
            if all(s == 1 for i, s in enumerate(shape) if i != ax):
                break
        base, ops = G.layout_for(ctx, tuple(shape), allow=("contig", "transpose", "slice", "flip"))
        x = _vals(ctx, base, d)
        n = shape[ax]
        p = {"axis": ax}
        idt = ctx.choice(["int32", "int64", "uint32"]) if lib == "mlx" else "int64"
        neg = lib == "mlx" and idt != "uint32" and ctx.coin(0.4)
        inputs = {"x": x}
        dts = {}
        if name in ("take", "index_select"):
            k = int(ctx.choice([1, 2, 3, 31, 32, 33, 255, 257, 1000, 4097]))
            ishape = (k,) if name == "index_select" or ctx.coin(0.6) else (int(ctx.choice([2, 3])), k)
            inputs["i"] = _idx(ctx, n, ishape, neg).astype(np.dtype(idt))
        elif name in ("take_along_axis", "gather"):
            ish = list(shape)
            ish[ax] = int(ctx.choice([1, 2, 3, 7, 32, 33, n, n + 1]))
            inputs["i"] = _idx(ctx, n, tuple(ish), neg and name == "take_along_axis").astype(np.dtype(idt))
        elif name == "take_flat":
            k = int(ctx.choice([1, 7, 32, 33, 1000, 4097]))
            inputs["i"] = _idx(ctx, int(np.prod(shape)), (k,), neg).astype(np.dtype(idt))
        elif name in ("put_along_axis", "scatter"):
            # unique indices along the axis (no write conflicts)
            ish = list(shape)
            kk = int(ctx.choice([1, 2, 3, max(1, n // 2), n]))
            ish[ax] = min(kk, n)
            perm = np.argsort(ctx.rng.random(tuple(shape)), axis=ax)
            idx = np.take(perm, np.arange(ish[ax]), axis=ax)
            if neg:
                idx = np.where(ctx.rng.random(idx.shape) < 0.5, idx - n, idx)
            inputs["i"] = idx.astype(np.dtype(idt))
            inputs["v"] = _vals(ctx, tuple(ish), d)
        elif name in ("scatter_add", "index_add"):
            k = int(ctx.choice([1, 2, 31, 33, 257, 1000, 5000]))
            if name == "index_add":
                inputs["i"] = _idx(ctx, n, (k,), False)
                vs = list(shape)
                vs[ax] = k
                inputs["v"] = _vals(ctx, tuple(vs), d)
            else:   # torch scatter_add along dim
                ish = list(shape)
                ish[ax] = int(ctx.choice([1, 2, 7, 33, max(1, n), 2 * n + 1]))
                inputs["i"] = _idx(ctx, n, tuple(ish), False)
                inputs["v"] = _vals(ctx, tuple(ish), d)
            if d in FL:
                inputs["v"] = np.nan_to_num(inputs["v"], nan=0.0, posinf=1.0, neginf=-1.0)
                inputs["x"] = np.nan_to_num(inputs["x"], nan=0.0, posinf=1.0, neginf=-1.0)
        dts["i"] = idt if lib == "mlx" or name != "index_select" else "int64"
        if lib == "torch":
            dts["i"] = "int64"
            inputs["i"] = inputs["i"].astype(np.int64)
        return Case(name, lib, d, inputs, dtypes=dts, views={"x": ops} if ops else {}, params=p, tag=name)
    return g


def _norm_idx(i, n):
    i = i.astype(np.int64)
    return np.where(i < 0, i + n, i)


def gather_ref(x, p, c):
    a = x["x"]
    ax = p["axis"]
    i = x["i"]
    n = a.shape[ax]
    op = c.op
    if op in ("take", "index_select"):
        return [np.take(a, _norm_idx(i, n), axis=ax)]
    if op in ("take_along_axis", "gather"):
        ii = _norm_idx(i, n)
        if op == "gather":   # torch.gather: index may be smaller than input in non-dim axes
            sl = tuple(slice(0, s) for s in ii.shape)
            sub = a[tuple(slice(None) if k == ax else sl[k] for k in range(a.ndim))]
            return [np.take_along_axis(sub, ii, axis=ax)]
        return [np.take_along_axis(a, np.broadcast_to(ii, np.broadcast_shapes(ii.shape, tuple(s if k != ax else ii.shape[ax] for k, s in enumerate(a.shape)))), axis=ax)]
    if op == "take_flat":
        return [np.take(a.reshape(-1), _norm_idx(i, a.size))]
    if op in ("put_along_axis", "scatter"):
        out = a.copy()
        ii = _norm_idx(i, n)
        if op == "scatter":
            # torch.scatter: index/src may be smaller in other dims; positions given by index
            for pos in np.ndindex(*ii.shape):
                tgt = list(pos)
                tgt[ax] = ii[pos]
                out[tuple(tgt)] = x["v"][pos]
            return [out]
        np.put_along_axis(out, ii, x["v"], axis=ax)
        return [out]
    if op in ("index_add", "at_add"):   # at_add: x.at[i].add(v), an index_add along axis 0
        out = a.astype(object) if a.dtype.kind in "iub" else a.copy()
        ii = _norm_idx(i, n)
        v = x["v"].astype(object) if a.dtype.kind in "iub" else x["v"]
        for j, t in enumerate(ii):
            sl_o = [slice(None)] * a.ndim
            sl_o[ax] = int(t)
            sl_v = [slice(None)] * a.ndim
            sl_v[ax] = j
            out[tuple(sl_o)] = out[tuple(sl_o)] + v[tuple(sl_v)]
        return [out]
    if op == "scatter_add":
        out = a.astype(object) if a.dtype.kind in "iub" else a.copy()
        ii = _norm_idx(i, n)
        v = x["v"].astype(object) if a.dtype.kind in "iub" else x["v"]
        for pos in np.ndindex(*ii.shape):
            tgt = list(pos)
            tgt[ax] = ii[pos]
            out[tuple(tgt)] = out[tuple(tgt)] + v[pos]
        return [out]
    raise ValueError(op)


def _scatter_add_abs(x, c):
    """(sum of |x| and of the |v| accumulated into each output position, number of terms)."""
    a = x["x"]
    ax = c.params["axis"]
    ii = _norm_idx(x["i"], a.shape[ax])
    absacc = np.abs(a).copy()
    cnt = np.ones(a.shape)
    v = np.abs(x["v"])
    if c.op in ("index_add", "at_add"):
        for j, t in enumerate(ii):
            so = [slice(None)] * a.ndim
            so[ax] = int(t)
            sv = [slice(None)] * a.ndim
            sv[ax] = j
            absacc[tuple(so)] += v[tuple(sv)]
            cnt[tuple(so)] += 1
    else:
        for pos in np.ndindex(*ii.shape):
            tgt = list(pos)
            tgt[ax] = ii[pos]
            absacc[tuple(tgt)] += v[pos]
            cnt[tuple(tgt)] += 1
    return absacc, cnt


def scatter_add_check(got, variants, case):
    """Floats: (cnt + 2) u sum|terms| + 2 ulp per position (`bounds_gen.sum_bound`), against the
    reference from the inputs as given or from flushed subnormal inputs; positions where a partial
    sum may overflow in some order (opbase.sum_overflows) or holds a term below FLUSH_SUM are
    loose. Integers: exact (wraparound)."""
    ref = variants[0][1][0]
    if ref.dtype == object:
        return cmp_exact(got[0], D.int_wrap(ref, case.dtype), d=case.dtype)
    if case.dtype not in FL:
        return cmp_exact(got[0], ref, d=case.dtype)
    refs, loose = [], None
    for x, rv in variants:
        absacc, cnt = _scatter_add_abs(x, case)
        refs.append((rv[0], bg.sum_bound(cnt, acc_u(case.dtype), absacc) + 2 * D.ulp(rv[0], case.dtype)))
        if loose is None:
            # a nonzero term below FLUSH_SUM may make a partial sum subnormal (flushed: tiny_terms)
            tiny = {k: (v != 0) & (np.abs(v) < FLUSH_SUM) for k, v in x.items() if k in ("x", "v")}
            has_tiny = case.dtype in ("float32", "bfloat16") and _scatter_add_abs(dict(x, **tiny), case)[0] > 0
            loose = sum_overflows(cnt, absacc, case.dtype) | has_tiny
    return cmp_float(got[0], refs[0][0], refs[0][1], case.dtype, alts=refs[1:], loose=loose)


# ----------------------------------------------------------------------------- search / histc / unique

def search_gen(name, lib):
    def g(ctx: G.Ctx) -> Case:
        d = ctx.choice(["float32", "float16", "int32", "int64"] if lib == "torch" else ["float32", "float16", "bfloat16", "int32", "uint32"])
        n = int(ctx.choice(G.BOUNDARY[:30]))
        k = int(ctx.choice([1, 7, 32, 33, 1000, 4097, 65537]))
        if d in FL:
            s = np.sort(D.round_to(G.float_values(ctx, n, d, ctx.choice(["normal", "ints"]), p_special=0.0), d))
            v = D.round_to(G.float_values(ctx, k, d, ctx.choice(["normal", "ints"]), p_special=ctx.choice([0.0, 0.05])), d)
            v = np.where(np.isnan(v.astype(np.float64)), 0.0, v).astype(v.dtype) if ctx.coin(0.7) else v
        else:
            s = np.sort(G.int_values(ctx, n, d, lo=-50, hi=50))
            v = G.int_values(ctx, k, d, lo=-60, hi=60)
        p = {"right": bool(ctx.coin(0.5))}
        if name == "searchsorted_batched":
            # row b searches s + b: a kernel that reads another row's sequence gives other indices
            B = int(ctx.choice([2, 3, 5]))
            s = np.stack([s + b for b in range(B)]).astype(s.dtype)
            s = np.sort(D.round_to(s, d) if d in FL else s, axis=-1)
            v = np.stack([v] * B)
        return Case(name, lib, d, {"s": s, "v": v}, params=p, tag=name)
    return g


def search_ref(x, p, c):
    s, v = x["s"], x["v"]
    side = "right" if p["right"] else "left"
    if s.ndim == 1:
        return [np.searchsorted(s, v, side=side).astype(np.int64)]
    return [np.stack([np.searchsorted(s[b], v[b], side=side) for b in range(s.shape[0])]).astype(np.int64)]


def int_result_check(got, variants, case):
    """Exact; an element passes if it matches the reference computed from the original OR the
    subnormal-flushed inputs (Apple GPUs flush float32/bfloat16 subnormals)."""
    g = np.asarray(got[0]).astype(np.int64)
    r0 = np.asarray(variants[0][1][0]).astype(np.int64)
    if g.shape != r0.shape:
        return cmp_exact(g, r0)
    ok = g == r0
    for v in variants[1:]:
        ok |= g == np.asarray(v[1][0]).astype(np.int64)
    if ok.all():
        return []
    return cmp_exact(np.where(ok, r0, g), r0)


def histc_gen(ctx):
    d = "float32"
    n = int(ctx.choice(G.BOUNDARY + [65537, 1 << 20]))
    bins = int(ctx.choice([1, 2, 7, 10, 100, 255, 256, 257, 1000, 4097]))
    lo, hi = float(ctx.choice([-1.0, 0.0, -3.0])), float(ctx.choice([1.0, 2.0, 3.0]))
    v = ctx.rng.uniform(lo - 0.5, hi + 0.5, n)
    # keep values away from bin edges (edge assignment is rounding-dependent)
    w = (hi - lo) / bins
    pos = (v - lo) / w
    frac = pos - np.floor(pos)
    v = np.where((frac < 0.02) | (frac > 0.98), lo + (np.floor(pos) + 0.5) * w, v)
    v = D.round_to(v, d)
    pos = (v.astype(np.float64) - lo) / w
    frac = pos - np.floor(pos)
    keep = (frac > 0.01) & (frac < 0.99)
    v = v[keep]
    return Case("histc", "torch", d, {"x": v}, params={"bins": bins, "min": lo, "max": hi}, tag="histc")


def histc_ref(x, p, c):
    a = x["x"]
    h, _ = np.histogram(a, bins=p["bins"], range=(p["min"], p["max"]))
    return [h.astype(np.float64)]


def unique_gen(ctx):
    d = ctx.choice(["float32", "int32", "int64", "uint8", "float16"])
    n = int(ctx.choice(G.BOUNDARY + [65537]))
    if d in FL:
        v = D.round_to(ctx.rng.integers(-50, 50, n).astype(float) * float(ctx.choice([1.0, 0.5, 1e-3])), d)
    else:
        v = G.int_values(ctx, n, d, lo=-40 if d != "uint8" else 0, hi=40)
    shape = (n,) if ctx.coin(0.7) else (int(ctx.choice([1, 2, 3])), n)
    v = np.broadcast_to(v, shape).copy() if len(shape) == 2 else v
    if len(shape) == 2:
        v = v + np.arange(shape[0]).reshape(-1, 1).astype(v.dtype)
    return Case("unique", "torch", d, {"x": v}, params={}, tag="unique")


def unique_ref(x, p, c):
    a = x["x"]
    u, inv, cnt = np.unique(a.reshape(-1), return_inverse=True, return_counts=True)
    return [u, inv.reshape(a.shape).astype(np.int64), cnt.astype(np.int64)]


# ----------------------------------------------------------------------------- build

def build():
    for lib in ("mlx", "torch"):
        if lib == "mlx":
            srt = "mx.sort(x, axis=p['axis'])"
            asrt = "mx.argsort(x, axis=p['axis'])"
            tk = "mx.topk(x, p['k'], axis=p['axis'])"
        else:
            srt = "tuple(torch.sort(x, dim=p['axis'], descending=p['descending'], stable=p['stable']))"
            asrt = "torch.argsort(x, dim=p['axis'], descending=p['descending'], stable=p['stable'])"
            tk = "tuple(torch.topk(x, p['k'], dim=p['axis'], largest=p['largest'], sorted=True))"
        register(OpSpec("sort", lib, "sort", sort_gen("sort", lib), mkcall(lib, srt), sort_ref, sort_check, code=srt,
                        weight=2.0, category="incorrect algorithm"))
        register(OpSpec("argsort", lib, "sort", sort_gen("argsort", lib), mkcall(lib, asrt), argsort_ref, sort_check, code=asrt,
                        weight=1.5, category="incorrect algorithm"))
        register(OpSpec("topk", lib, "sort", sort_gen("topk", lib), mkcall(lib, tk), topk_ref, topk_check, code=tk,
                        weight=1.5, category="incorrect algorithm"))
        if lib == "mlx":
            ap = "mx.argpartition(x, p['k'] - 1, axis=p['axis'])"
            register(OpSpec("argpartition", lib, "sort", sort_gen("argpartition", lib), mkcall(lib, ap),
                            lambda x, p, c: [np.zeros(x["x"].shape, np.int64)], argpart_check, code=ap, weight=1.0,
                            category="incorrect algorithm"))
        G_OPS = {
            "mlx": {
                "take": "mx.take(x, i, axis=p['axis'])",
                "take_along_axis": "mx.take_along_axis(x, i, axis=p['axis'])",
                "take_flat": "mx.take(x, i)",
                "put_along_axis": "mx.put_along_axis(x, i, v, axis=p['axis'])",
            },
            "torch": {
                "index_select": "torch.index_select(x, p['axis'], i)",
                "gather": "torch.gather(x, p['axis'], i)",
                "scatter": "x.scatter(p['axis'], i, v)",
                "scatter_add": "x.scatter_add(p['axis'], i, v)",
                "index_add": "x.index_add(p['axis'], i, v)",
            },
        }
        for nm, code in G_OPS[lib].items():
            chk = scatter_add_check if nm in ("scatter_add", "index_add") else exact_check()
            register(OpSpec(nm, lib, "gather", gather_gen(nm, lib), mkcall(lib, code), gather_ref, chk, code=code,
                            weight=1.5, category="incorrect algorithm"))
        sr = ("getattr(x.at[i], {'amax': 'maximum', 'amin': 'minimum', 'prod': 'multiply'}[p['reduce']])(v)"
              if lib == "mlx" else
              "x.scatter_reduce(p['axis'], i, v, p['reduce'], include_self=p['include_self'])")
        register(OpSpec("scatter_reduce", lib, "gather", scatter_reduce_gen(lib), mkcall(lib, sr), scatter_reduce_ref,
                        exact_check(), code=sr, weight=1.5, category="incorrect algorithm"))
        # MLX scatter-add via .at[].add along axis 0 with duplicate indices
        if lib == "mlx":
            register(OpSpec("at_add", lib, "gather", _at_add_gen, mkcall(lib, "x.at[i].add(v)"), gather_ref, scatter_add_check,
                            code="x.at[i].add(v)", weight=1.5, category="incorrect algorithm"))
        # searchsorted / bucketize
        if lib == "mlx":
            ss = "mx.searchsorted(s, v, side=('right' if p['right'] else 'left'))"
            register(OpSpec("searchsorted", lib, "search", search_gen("searchsorted", lib), mkcall(lib, ss), search_ref,
                            int_result_check, code=ss, weight=1.0, category="incorrect algorithm"))
        else:
            ss = "torch.searchsorted(s, v, right=p['right'])"
            register(OpSpec("searchsorted", lib, "search", search_gen("searchsorted", lib), mkcall(lib, ss), search_ref,
                            int_result_check, code=ss, weight=1.0, category="incorrect algorithm"))
            register(OpSpec("searchsorted_batched", lib, "search", search_gen("searchsorted_batched", lib), mkcall(lib, ss),
                            search_ref, int_result_check, code=ss, weight=0.5, category="incorrect algorithm"))
            bk = "torch.bucketize(v, s, right=p['right'])"
            register(OpSpec("bucketize", lib, "search", search_gen("bucketize", lib), mkcall(lib, bk), search_ref,
                            int_result_check, code=bk, weight=0.7, category="incorrect algorithm"))
            hc = "torch.histc(x, bins=p['bins'], min=p['min'], max=p['max'])"
            register(OpSpec("histc", lib, "search", histc_gen, mkcall(lib, hc), histc_ref, exact_check(), code=hc,
                            weight=0.7, category="incorrect algorithm"))
            uq = "tuple(torch.unique(x, sorted=True, return_inverse=True, return_counts=True))"
            register(OpSpec("unique", lib, "search", unique_gen, mkcall(lib, uq), unique_ref, exact_check(), code=uq,
                            weight=0.7, category="incorrect algorithm"))


# ----------------------------------------------------------------------------- scatter-reduce
# torch scatter_reduce(amax/amin/prod) and MLX x.at[i].maximum/minimum/multiply: atomic
# read-modify-write kernels with duplicate indices. Values are chosen so every order of
# accumulation gives the same result exactly: max/min are order-free; for prod, floats are
# drawn from {+-1, +-2} (|partial products| only grow, so overflow to inf happens in any
# order or in none) and integers wrap modulo 2^bits.

_RED = {"amax": (np.maximum, -np.inf), "amin": (np.minimum, np.inf), "prod": (np.multiply, 1)}


def scatter_reduce_gen(lib):
    def g(ctx: G.Ctx) -> Case:
        d = _dt(ctx, lib)
        red = ctx.choice(["amax", "amin", "prod"])
        if lib == "mlx":
            nd = int(ctx.choice([1, 1, 2, 3]))
            ax = 0
        else:
            nd = int(ctx.choice([1, 2, 2, 3]))
            ax = int(ctx.rng.integers(nd))
        shape = [int(ctx.choice(G.SMALL if nd == 3 else G.MED)) for _ in range(nd)]
        if ctx.coin(0.2):
            shape[ax] = int(ctx.choice([1, 2, 3, 33, 4097]))
        while math.prod(shape) > (1 << 18):
            j = int(np.argmax(shape))
            shape[j] = max(1, shape[j] // 4)
        n = shape[ax]
        k = int(ctx.choice([1, 2, 7, 33, 257, 1000]))
        if lib == "mlx":
            ish = (k,)
            vsh = (k,) + tuple(shape[1:])
        else:
            ish = list(shape)
            ish[ax] = k
            # index may be smaller than self in the other dims
            ish = tuple(max(1, s // 2) if (i != ax and ctx.coin(0.2)) else s for i, s in enumerate(ish))
            vsh = ish
        while math.prod(vsh) > (1 << 16):
            k = max(1, k // 4)
            ish = (k,) if lib == "mlx" else tuple(k if i == ax else s for i, s in enumerate(ish))
            vsh = ((k,) + tuple(shape[1:])) if lib == "mlx" else ish
        if ctx.coin(0.3):
            idx = np.full(ish, int(ctx.rng.integers(n)), np.int64)          # every update collides
        else:
            idx = ctx.rng.integers(0, int(ctx.choice([1, 2, n])) if n > 0 else 1, ish).astype(np.int64)
            idx = np.minimum(idx, max(n - 1, 0))       # n = 1: the 2 of the choice is out of range
        def vals(sh):
            if red == "prod" and d in FL:
                return D.round_to(np.array([-2.0, -1.0, 1.0, 2.0])[ctx.rng.integers(0, 4, sh)], d)
            if red == "prod":
                return G.int_values(ctx, int(np.prod(sh)), d).reshape(sh)
            v = _vals(ctx, sh, d)
            if d in FL:
                v = D.round_to(np.nan_to_num(np.asarray(v, np.float64), nan=0.0), d)
            return v
        x, v = vals(tuple(shape)), vals(vsh)
        p = {"axis": ax, "reduce": red, "include_self": bool(lib == "mlx" or ctx.coin(0.7))}
        dts = {"i": "int64"}
        if lib == "mlx":
            idt = ctx.choice(["int32", "int64", "uint32"])
            dts = {"i": idt}
            idx = idx.astype(np.dtype(idt))
        return Case("scatter_reduce", lib, d, {"x": x, "i": idx, "v": v}, dtypes=dts, params=p, tag=red)
    return g


def scatter_reduce_ref(x, p, c):
    a = x["x"]
    ax = p["axis"]
    ufunc, ident = _RED[p["reduce"]]
    obj = a.dtype.kind in "iub"
    av = a.astype(object) if obj else a.astype(np.float64)
    vv = x["v"].astype(object) if obj else x["v"].astype(np.float64)
    ii = _norm_idx(x["i"], a.shape[ax])
    acc = np.full(a.shape, 0 if obj else ident, dtype=object if obj else np.float64)
    touched = np.zeros(a.shape, bool)

    def put(tgt, val):
        # the first update starts the reduction: a float identity (np.minimum(inf, int) is a
        # float64) would round int64 values above 2^53
        acc[tgt] = ufunc(acc[tgt], val) if touched[tgt] else val
        touched[tgt] = True
    if c.lib == "mlx":            # x.at[i]: rows of axis 0
        for j, t in enumerate(ii):
            t = int(t)
            if acc.ndim == 1:
                put(t, vv[j])
            else:                 # a row: element-wise, rows touched together
                acc[t] = ufunc(acc[t], vv[j]) if touched[t].any() else vv[j]
                touched[t] = True
    else:
        for pos in np.ndindex(*ii.shape):
            tgt = list(pos)
            tgt[ax] = int(ii[pos])
            put(tuple(tgt), vv[pos])
    if p["include_self"]:
        acc = np.where(touched, ufunc(acc, av), av)
    else:
        acc = np.where(touched, acc, av)
    if obj:
        return [D.int_wrap(acc, c.dtype)]
    return [D.round_to(acc, c.dtype)]


def _at_add_gen(ctx):
    d = _dt(ctx, "mlx")
    n = int(ctx.choice([1, 2, 3, 7, 32, 33, 257, 1025, 65537]))
    rest = tuple(int(ctx.choice([1, 2, 3, 8, 33])) for _ in range(int(ctx.choice([0, 1, 2]))))
    x = _vals(ctx, (n,) + rest, d)
    k = int(ctx.choice([1, 2, 7, 33, 1000, 5000]))
    i = ctx.rng.integers(-n, n, k) if ctx.coin(0.3) else ctx.rng.integers(0, n, k)
    if ctx.coin(0.3):
        i[:] = i[0]   # all duplicates
    idt = ctx.choice(["int32", "int64", "uint32"])
    if idt == "uint32":
        i = np.where(i < 0, i + n, i)
    v = _vals(ctx, (k,) + rest, d)
    if d in FL:
        x = np.nan_to_num(x, nan=0.0, posinf=1.0, neginf=-1.0).astype(x.dtype)
        v = np.nan_to_num(v, nan=0.0, posinf=1.0, neginf=-1.0).astype(v.dtype)
    return Case("at_add", "mlx", d, {"x": x, "i": i.astype(np.dtype(idt)), "v": v}, dtypes={"i": idt}, params={"axis": 0})


