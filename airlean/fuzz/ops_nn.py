"""softmax / log_softmax, layer_norm / rms_norm, rope (MLX), scaled_dot_product_attention.

Error models (u = unit roundoff of the input dtype, n = reduction length; the formulas are
evaluated by airlean/fuzz/bounds_gen.py, generated from lean/AIRLean/Bounds):
  softmax:      (alpha_i + beta) y_i / (1 - beta) (`KernelBounds.softmax_rescaled`): beta from
                the rescaled sum of exponentials (opbase.rescaled_sum), alpha_i the numerator's
  log_softmax:  logsumexp's bound (ops_reduce.lse_parts) and the roundings of the subtractions
  layer_norm:   two passes; the mean (`mean_bound`), d = x - m', the variance (a positive sum of
                rounded squares, `rescaled_bound`, `sq_dev_shift`), + eps, 1 / sqrt (`rsqrt_rel`),
                d r' (`mul_err`), the cast, w z and + b (`round_out`): _ln_parts, ln_bound
  rms_norm:     sum x^2 (`rescaled_bound`), mean, + eps, 1 / sqrt (`rsqrt_rel`), x r', the cast
                and w (`rel_step`): rms_bound
  rope:         (|x_a| + |x_b|) (8 u_d + 16 u_f32 |theta|) + 4 ulp   (angles in float32)
  sdpa:         (2 expm1(eps_row) + (Tkv+16) u) (P|V|)_id + 4 ulp,
                eps_row = 2 max_j ((D+2) u (|Q||K|^T)_ij scale + 2u |s_ij|)
Fully masked rows (softmax over all -inf / attention rows with no admissible key) have no
universally agreed result. Accepted: NaN, 0, 1/n, -inf or -log n (softmax / log_softmax);
NaN, 0, mean(V) or the unmasked row (attention). A NaN / non-NaN difference from the
reference is 'semantics' (never CONFIRMED); any other value is a hard 'special' mismatch.
"""
from __future__ import annotations

import math

import numpy as np

from . import bounds_gen as bg
from . import dtypes as D
from . import gen as G
from .core import Case, OpSpec
from .opbase import FLUSH_SUM, acc_u, exp_factor, float_p, mkcall, register, rescaled_sum, sum_overflows, tiny_terms
from .tolerance import Mismatch, cmp_float, flush_slack

FL = D.FLOATS


# ----------------------------------------------------------------------------- softmax

def softmax_gen(name, lib):
    def g(ctx: G.Ctx) -> Case:
        d = ctx.choice(FL, p=float_p())
        nd = int(ctx.choice([1, 2, 2, 3, 4]))
        shape = [int(ctx.choice(G.SMALL if nd > 2 else G.MED)) for _ in range(nd)]
        shape[-1] = int(ctx.choice(G.REDUCE_N[:-3]))
        while math.prod(shape) > (1 << 21):
            j = int(np.argmax(shape[:-1])) if nd > 1 else 0
            shape[j] = max(1, shape[j] // 4)
            if nd == 1:
                break
        axis = -1 if ctx.coin(0.75) else int(ctx.rng.integers(nd))
        base, ops = G.layout_for(ctx, tuple(shape))
        n = int(np.prod(base))
        kind = ctx.choice(["normal", "big", "masked", "special", "wide"])
        if kind == "normal":
            v = G.float_values(ctx, n, d, p_special=0.0)
        elif kind == "big":
            v = ctx.rng.standard_normal(n) * float(ctx.choice([30.0, 100.0, 1e4]))
        elif kind == "masked":
            v = ctx.rng.standard_normal(n)
            v[ctx.rng.random(n) < ctx.choice([0.5, 0.9, 1.0])] = -np.inf
        elif kind == "wide":
            v = G.float_values(ctx, n, d, "wide", p_special=0.0)
        else:
            v = G.float_values(ctx, n, d, p_special=0.05)
        x = D.round_to(v, d).reshape(base)
        p = {"axis": axis}
        if lib == "mlx":
            p["precise"] = bool(ctx.coin(0.3))
        return Case(name, lib, d, {"x": x}, views={"x": ops} if ops else {}, params=p, tag="softmax:" + kind)
    return g


def softmax_ref(log=False):
    def r(x, p, c):
        a = x["x"]
        ax = p["axis"]
        with np.errstate(all="ignore"):
            m = np.max(a, axis=ax, keepdims=True)
            e = np.exp(a - m)
            s = np.sum(e, axis=ax, keepdims=True)
            if log:
                return [a - m - np.log(s)]
            return [e / s]
    return r


def softmax_bound(x, y, ax, d):
    """`bounds_gen.softmax_bound` (`KernelBounds.softmax_rescaled`): y' S' = e' with the numerator's
    exponential (exp_factor of one step) and three roundings (reciprocal, product, output) in
    alpha, beta from opbase.rescaled_sum's G; a numerator below the smallest normal may be off by
    flush_slack, and the product and the cast below it too. Whatever beta, 1 <= S' <= smax
    bounds y'."""
    u, mn, tau = acc_u(d), D.min_normal(d), flush_slack(d)
    _, t, e, S, G, n = rescaled_sum(x, ax, d)
    with np.errstate(all="ignore"):
        tiny = np.isfinite(t) & (e < mn)
        alpha = np.nextafter(exp_factor(np.where(tiny | ~np.isfinite(t), 0.0, t), 0, u) * (1 + u) ** 3 - 1, np.inf)
        y = np.abs(np.nan_to_num(y))
        return bg.softmax_bound(n, u, G, S, alpha, y, np.where(tiny, 4 * tau, 0.0), e, tau)


def log_softmax_bound(x, y, ax, d):
    """x - m - log S as x - logsumexp(x) (MLX), fl(x - m) - log S or x - fl(m + log S): the
    computed log S (ops_reduce.lse_parts), the roundings of x - m and of m + log S, then the
    final rounding (`bounds_gen.log_softmax_bound`)."""
    from .ops_reduce import lse_parts
    m, n, G, S, L, lsm = lse_parts(x, ax, d)
    with np.errstate(all="ignore"):
        return bg.log_softmax_bound(n, acc_u(d), G, S, L, lsm, np.abs(m + L),
                                   np.abs(np.nan_to_num(x - m, posinf=0, neginf=0)),
                                   np.abs(np.nan_to_num(y, posinf=0, neginf=0)))


def _masked_rows(a, ax):
    return np.all(a == -np.inf, axis=ax, keepdims=True)


def softmax_check(log=False):
    def check(got, variants, case):
        x, ref = variants[0][0]["x"], variants[0][1][0]
        p = case.params
        ax = p["axis"]
        d = case.dtype
        n = x.shape[ax]
        g = np.asarray(got[0])
        if g.shape != ref.shape:
            return [Mismatch("shape", note=f"{g.shape} vs {ref.shape}")]
        b = (log_softmax_bound if log else softmax_bound)(np.asarray(x, np.float64), ref, ax, d)
        masked = np.broadcast_to(_masked_rows(x, ax), x.shape)
        ms = cmp_float(g, ref, b, d, loose=masked)
        if masked.any():
            gm = g[masked].astype(np.float64)
            ok_vals = np.isnan(gm) | (gm == 0) | (np.abs(gm - 1.0 / max(n, 1)) <= 1e-2 / max(n, 1)) | (gm == -np.inf) \
                | (np.abs(gm + math.log(max(n, 1))) < 1e-2)
            if not ok_vals.all():
                ms.append(Mismatch("special", n_bad=int((~ok_vals).sum()), n_total=int(gm.size), got=gm[~ok_vals][0],
                                   note="fully masked (-inf) row produced a value that is neither NaN, 0, -inf, 1/n nor -log n"))
            else:
                rm = ref[masked]
                if not np.array_equal(np.isnan(gm), np.isnan(rm)):
                    ms.append(Mismatch("semantics", n_bad=int(gm.size), n_total=int(g.size), got=gm[0], exp=rm[0],
                                       note="fully masked row convention differs from the reference (NaN)"))
        return ms
    return check


# ----------------------------------------------------------------------------- norms

def norm_gen(name, lib):
    def g(ctx: G.Ctx) -> Case:
        d = ctx.choice(FL, p=float_p())
        nd = int(ctx.choice([1, 2, 2, 3]))
        shape = [int(ctx.choice(G.SMALL if nd > 2 else G.MED)) for _ in range(nd)]
        shape[-1] = int(ctx.choice(G.BOUNDARY + [16383, 16385, 32769]))
        while math.prod(shape) > (1 << 21) and nd > 1:
            j = int(np.argmax(shape[:-1]))
            shape[j] = max(1, shape[j] // 4)
        base, ops = G.layout_for(ctx, tuple(shape))
        n = int(np.prod(base))
        kind = ctx.choice(["normal", "offset", "offset", "special", "zero", "big"])
        if kind == "offset":
            m = float(ctx.choice([10.0, 100.0, 1000.0, -300.0]))
            v = m + m * float(ctx.choice([1e-2, 1e-3, 1e-4])) * ctx.rng.standard_normal(n)
        elif kind == "special":
            v = G.float_values(ctx, n, d, p_special=0.02)
        elif kind == "zero":
            v = np.zeros(n)
            v[ctx.rng.random(n) < 0.01] = 1.0
        elif kind == "big":
            v = ctx.rng.standard_normal(n) * float(ctx.choice([1e3, 1e5, 1e15]))
        else:
            v = G.float_values(ctx, n, d, p_special=0.0)
        x = D.round_to(v, d).reshape(base)
        D_ = shape[-1]
        inputs = {"x": x}
        p = {"eps": float(ctx.choice([1e-5, 1e-6, 1e-12, 0.0 if name == "layer_norm" else 1e-6]))}
        p["has_w"] = bool(ctx.coin(0.7))
        p["has_b"] = bool(ctx.coin(0.6)) if name == "layer_norm" else False
        if p["has_w"]:
            inputs["w"] = D.round_to(ctx.rng.standard_normal(D_) * 0.5 + 1, d)
        if p["has_b"]:
            inputs["b"] = D.round_to(ctx.rng.standard_normal(D_) * 0.5, d)
        return Case(name, lib, d, inputs, views={"x": ops} if ops else {}, params=p, tag="norm:" + kind)
    return g


def ln_ref(x, p, c):
    a = x["x"]
    with np.errstate(all="ignore"):
        mean = np.mean(a, axis=-1, keepdims=True)
        var = np.mean((a - mean) ** 2, axis=-1, keepdims=True)
        y = (a - mean) / np.sqrt(var + p["eps"])
        if p["has_w"]:
            y = y * x["w"]
        if p["has_b"]:
            y = y + x["b"]
    return [y]


def _norm_u(c):
    """(accumulator u, output-type u): MLX's rms_norm / layer_norm kernels accumulate, divide and
    take rsqrt in float32 (rms_norm.metal, layer_norm.metal); other libraries: the input type."""
    u = acc_u(c.dtype)
    return (min(u, D.u("float32")) if c.lib == "mlx" else u), u


def _ln_parts(x, c):
    """Layer norm (two passes): per row n, A = sum|x|, d = x - m (m the exact mean), S2 = sum d^2,
    phi (the flush term of the squares) and g, the relative error of the computed var + eps
    (`bounds_gen.ln_g`: `mean_bound`, `round_out`, the second pass a positive sum of rounded
    squares, `rescaled_bound` with `sq_dev_shift`, its division and the addition of eps). A
    square or rounding below the smallest normal may be off by flush_slack."""
    d = c.dtype
    (u, _), tau, mn = _norm_u(c), flush_slack(d), D.min_normal(d)
    a = np.where(np.isfinite(x["x"]), x["x"], 0.0).astype(np.float64)
    n = a.shape[-1]
    eps = c.params["eps"]
    with np.errstate(all="ignore"):
        A = np.sum(np.abs(a), -1, keepdims=True)
        m = np.mean(a, -1, keepdims=True)
        dd = a - m
        S2 = np.sum(dd * dd, -1, keepdims=True)
        delta = bg.mean_err(n, u, A) + tau
        phi = 2 * tau * np.sum(np.maximum(np.abs(dd) - delta, 0) ** 2 < 4 * mn, -1, keepdims=True)
        return n, A, dd, S2, phi, bg.ln_g(n, u, A, S2, phi, eps, tau)


def ln_bound(x, r, c, i):
    """d' r' (`mul_err`), the product's and the cast's roundings, w z' and + b (`round_out`):
    `bounds_gen.ln_bound`, for g < 1."""
    d = c.dtype
    p = c.params
    (ua, u), tau = _norm_u(c), flush_slack(d)
    n, A, dd, S2, phi, g = _ln_parts(x, c)
    with np.errstate(all="ignore"):
        rs = 1 / np.sqrt(S2 / max(n, 1) + p["eps"])
        w = np.abs(x["w"]) if p["has_w"] else 1.0
        e = bg.ln_bound(n, ua, u, A, S2, phi, p["eps"], tau, np.abs(dd), rs, w, np.abs(np.nan_to_num(r)))
        return np.where(g < 1, e, np.inf)


def rms_ref(x, p, c):
    a = x["x"]
    with np.errstate(all="ignore"):
        ms = np.mean(a * a, axis=-1, keepdims=True)
        y = a / np.sqrt(ms + p["eps"])
        if p["has_w"]:
            y = y * x["w"]
    return [y]


def rms_bound(x, r, c, i):
    """sum x^2: a positive sum of rounded squares (`rescaled_bound`, squares below the smallest
    normal off by flush_slack); the mean, + eps and a rounding to the input type give g (`round_out`);
    1 / sqrt (`rsqrt_rel`), then x r', the cast and w (`rel_step`). Accumulator u from _norm_u."""
    d = c.dtype
    (u, uo), tau, mn = _norm_u(c), flush_slack(d), D.min_normal(d)
    a = np.where(np.isfinite(x["x"]), x["x"], 0.0).astype(np.float64)
    n = a.shape[-1]
    eps = c.params["eps"]
    with np.errstate(all="ignore"):
        sq = a * a
        S = np.sum(sq, -1, keepdims=True)
        cnt = np.sum(sq < 2 * mn, -1, keepdims=True)
        b = bg.rms_bound(n, u, uo, S, cnt, eps, tau, np.abs(np.nan_to_num(r)))
        return np.where(bg.rms_g(n, u, S, cnt, eps, tau) < 1, b, np.inf)


def norm_loose(x, c, i):
    a = x["x"]
    d = c.dtype
    af = np.where(np.isfinite(a), np.abs(a), 0.0)
    n = a.shape[-1]
    rms = c.op.startswith("rms_norm")      # also rms_norm_wview
    u = acc_u(d)
    # overflow of a partial sum in some order (`add_operand_mag`): the squares (relative error u),
    # and both passes of layer norm (`bounds_gen.var_ovf`)
    loose = sum_overflows(n, np.sum(af * af, -1, keepdims=True), d, u) if rms else (
        sum_overflows(n, np.sum(af, -1, keepdims=True), d)
        | (bg.var_ovf(n, u, np.max(af, -1, keepdims=True, initial=0.0)) >= D.max_finite(d))
        | tiny_terms(a, FLUSH_SUM, d, -1, True))
    # Ill-posed rows: the exact result is 0/0 (layer_norm of a constant row with eps = 0, rms_norm
    # of an all-zero row with eps = 0). Any float evaluation (NaN, +-inf, +-w from a mean rounded
    # one ulp off) is a valid answer there. Only fully finite rows qualify: a row with inf/NaN
    # has a well-defined NaN result and stays strict.
    # The exact variance is 0 iff the row is constant (and mean(x^2) is 0 iff the row is all
    # zeros); test that exactly rather than through a float64 variance that can round to a tiny
    # positive value.
    fin_row = np.all(np.isfinite(a), axis=-1, keepdims=True)
    if a.shape[-1] == 0 or c.params.get("eps", 0.0) > 0:
        ill = np.zeros(fin_row.shape, bool)
    elif rms:
        ill = np.all(a == 0, axis=-1, keepdims=True)
    else:
        ill = np.max(a, axis=-1, keepdims=True) == np.min(a, axis=-1, keepdims=True)
    if not rms and c.params.get("eps", 0.0) == 0 and a.shape[-1]:
        # eps = 0 and no proved bound (g >= 1): the computed variance may be 0, so NaN and inf
        # are possible results
        ill = ill | ~(_ln_parts(x, c)[5] < 1)
    loose = loose | (fin_row & ill)
    return np.broadcast_to(loose, a.shape)


# ----------------------------------------------------------------------------- rope (MLX)

def rope_gen(ctx: G.Ctx) -> Case:
    d = ctx.choice(FL, p=float_p())
    B = int(ctx.choice([1, 1, 2, 3]))
    H = int(ctx.choice([1, 2, 3, 8]))
    T = int(ctx.choice([1, 2, 3, 7, 8, 31, 32, 33, 64, 65, 127, 129, 257, 1025]))
    Dh = int(ctx.choice([2, 6, 32, 64, 80, 96, 128, 256]))
    dims = Dh if ctx.coin(0.7) else int(ctx.choice([k for k in (2, 4, 8, 16, 32, 64) if k <= Dh]))
    four_d = ctx.coin(0.7)
    shape = (B, H, T, Dh) if four_d else (B, T, Dh)
    base, ops = G.layout_for(ctx, shape, allow=("contig", "transpose", "slice"))
    if ops and ops[0][0] == "transpose" and four_d and ctx.coin(0.5):
        base, ops = (B, T, H, Dh), [("transpose", [0, 2, 1, 3])]
    x = D.round_to(ctx.rng.standard_normal(int(np.prod(base))), d).reshape(base)
    p = {"dims": dims, "traditional": bool(ctx.coin(0.5)), "base": float(ctx.choice([10000.0, 500000.0, 10.0])),
         "scale": float(ctx.choice([1.0, 1.0, 0.5, 1 / 8])),
         "offset": int(ctx.choice([0, 0, 1, 7, 1000, 32767, 100000]))}
    inputs = {"x": x}
    if ctx.coin(0.2):
        p["array_offset"] = True
        inputs["off"] = np.array(ctx.rng.integers(0, 5000, B), dtype=np.int32)
    if ctx.coin(0.15):
        p["freqs"] = True
        p["base"] = None
        inputs["fr"] = D.round_to(np.exp(ctx.rng.uniform(-8, 0, dims // 2)), "float32").astype(np.float32)
    return Case("rope", "mlx", d, inputs, dtypes={"off": "int32", "fr": "float32"}, views={"x": ops} if ops else {},
                params=p, tag="rope")


def rope_ref(x, p, c):
    a = x["x"]
    T = a.shape[-2]
    dims = p["dims"]
    half = dims // 2
    if p.get("freqs"):
        inv = 1.0 / x["fr"].astype(np.float64)
    else:
        inv = p["base"] ** (-np.arange(half, dtype=np.float64) * 2.0 / dims)
    tpos = np.arange(T, dtype=np.float64)
    if p.get("array_offset"):
        P = x["off"].astype(np.float64).reshape((a.shape[0],) + (1,) * (a.ndim - 3) + (1, 1)) + tpos.reshape((T, 1))
    else:
        P = (tpos + float(p["offset"])).reshape((1,) * (a.ndim - 2) + (T, 1))
    theta = P * p["scale"] * inv                          # (..., T, half)
    cos, sin = np.cos(theta), np.sin(theta)
    out = a.copy()
    if p["traditional"]:
        x1 = a[..., 0:dims:2]
        x2 = a[..., 1:dims:2]
        out[..., 0:dims:2] = x1 * cos - x2 * sin
        out[..., 1:dims:2] = x1 * sin + x2 * cos
    else:
        x1 = a[..., :half]
        x2 = a[..., half:dims]
        out[..., :half] = x1 * cos - x2 * sin
        out[..., half:dims] = x1 * sin + x2 * cos
    return [out], theta


def rope_ref_only(x, p, c):
    return rope_ref(x, p, c)[0]


def rope_bound(x, r, c, i):
    a = x["x"]
    p = c.params
    d = c.dtype
    _, theta = rope_ref(x, p, c)
    dims = p["dims"]
    half = dims // 2
    b = 4 * D.ulp(r, d)
    th = np.abs(theta)
    if p["traditional"]:
        s = np.abs(a[..., 0:dims:2]) + np.abs(a[..., 1:dims:2])
        e = s * (8 * D.u(d) + 16 * D.u("float32") * th)
        b[..., 0:dims:2] += e
        b[..., 1:dims:2] += e
    else:
        s = np.abs(a[..., :half]) + np.abs(a[..., half:dims])
        e = s * (8 * D.u(d) + 16 * D.u("float32") * th)
        b[..., :half] += e
        b[..., half:dims] += e
    return b


# ----------------------------------------------------------------------------- SDPA

def sdpa_gen(lib):
    def g(ctx: G.Ctx) -> Case:
        d = ctx.choice(FL, p=float_p())
        B = int(ctx.choice([1, 1, 2, 3]))
        Nkv = int(ctx.choice([1, 1, 2, 4]))
        rep = int(ctx.choice([1, 1, 2, 4, 8]))
        Nq = Nkv * rep
        Tq = int(ctx.choice([1, 1, 2, 3, 7, 8, 9, 16, 31, 32, 33, 64, 65, 127, 129, 255]))
        Tkv = int(ctx.choice([1, 2, 7, 8, 31, 32, 33, 63, 64, 65, 127, 128, 129, 255, 257, 511, 1023, 1025, 2049, 4097]))
        if ctx.coin(0.3):
            Tkv = max(Tkv, Tq)
        Dh = int(ctx.choice([64, 64, 128, 128, 80, 96, 32, 256, 72, 16, 8]))
        if lib == "torch" and rep > 1 and ctx.coin(0.5):
            rep = 1
            Nq = Nkv
        while B * Nq * Tq * Tkv > (1 << 22):
            Tkv = max(1, Tkv // 2)
        scale = 1.0 / math.sqrt(Dh) if ctx.coin(0.8) else float(ctx.choice([1.0, 0.01, 2.0]))
        mag = float(ctx.choice([1.0, 1.0, 3.0, 0.1]))

        def mk(shape):
            perm = ctx.coin(0.3)
            if perm:   # (B, T, N, D) storage, permuted to (B, N, T, D): non-contiguous heads
                bs = (shape[0], shape[2], shape[1], shape[3])
                arr = D.round_to(ctx.rng.standard_normal(int(np.prod(bs))) * mag, d).reshape(bs)
                return arr, [("transpose", [0, 2, 1, 3])]
            arr = D.round_to(ctx.rng.standard_normal(int(np.prod(shape))) * mag, d).reshape(shape)
            return arr, []
        q, qo = mk((B, Nq, Tq, Dh))
        k, ko = mk((B, Nkv, Tkv, Dh))
        v, vo = mk((B, Nkv, Tkv, Dh))
        inputs = {"q": q, "k": k, "v": v}
        views = {n: o for n, o in (("q", qo), ("k", ko), ("v", vo)) if o}
        mk_kind = ctx.choice(["none", "causal", "bool", "bool", "additive", "bool_fullmask"])
        p = {"scale": scale, "mask": mk_kind}
        dtypes = {}
        if mk_kind in ("bool", "additive", "bool_fullmask"):
            mshape = ctx.choice([(Tq, Tkv), (B, 1, Tq, Tkv), (1, Nq, Tq, Tkv), (B, Nq, Tq, Tkv), (1, 1, Tq, Tkv)])
            if mk_kind == "additive":
                m = ctx.rng.standard_normal(int(np.prod(mshape))) * 2
                m[ctx.rng.random(m.size) < float(ctx.choice([0.0, 0.3, 0.9]))] = -np.inf if ctx.coin(0.5) else -1e9
                if d != "float32":
                    m = np.maximum(m, -D.max_finite(d)) if not np.any(np.isinf(m)) else m
                inputs["m"] = D.round_to(m, d).reshape(mshape)
            else:
                keep = ctx.rng.random(int(np.prod(mshape))) < float(ctx.choice([0.5, 0.9, 0.1]))
                keep = keep.reshape(mshape)
                if mk_kind == "bool_fullmask" and Tq > 0:
                    keep[..., int(ctx.rng.integers(Tq)), :] = False
                inputs["m"] = keep
                dtypes["m"] = "bool"
        name = "sdpa"
        return Case(name, lib, d, inputs, dtypes=dtypes, views=views, params=p, tag="sdpa:" + mk_kind)
    return g


def _expand_kv(a, Nq):
    Nkv = a.shape[1]
    return np.repeat(a, Nq // Nkv, axis=1)


def sdpa_ref(x, p, c):
    q, k, v = x["q"], x["k"], x["v"]
    Nq = q.shape[1]
    k, v = _expand_kv(k, Nq), _expand_kv(v, Nq)
    Tq, Tkv = q.shape[2], k.shape[2]
    s = np.einsum("bhqd,bhkd->bhqk", q, k) * p["scale"]
    allowed = np.ones(s.shape, bool)
    if p["mask"] == "causal":
        qi = np.arange(Tq).reshape(Tq, 1)
        kj = np.arange(Tkv).reshape(1, Tkv)
        off = (Tkv - Tq) if c.lib == "mlx" else 0     # MLX: lower-right aligned; torch: upper-left
        allowed = np.broadcast_to(kj <= qi + off, s.shape)
    elif p["mask"] in ("bool", "bool_fullmask"):
        allowed = np.broadcast_to(x["m"].astype(bool), s.shape)
    elif p["mask"] == "additive":
        s = s + x["m"]
    with np.errstate(all="ignore"):
        s = np.where(allowed, s, -np.inf)
        m = np.max(s, axis=-1, keepdims=True)
        e = np.exp(s - m)
        P = e / np.sum(e, axis=-1, keepdims=True)
        o = np.einsum("bhqk,bhkd->bhqd", P, v)
    return [o]


def sdpa_check(got, variants, case):
    x, ref = variants[0][0], variants[0][1][0]
    p = case.params
    d = case.dtype
    u = acc_u(d)
    q, k, v = x["q"], x["k"], x["v"]
    Nq = q.shape[1]
    k, v = _expand_kv(k, Nq), _expand_kv(v, Nq)
    Tq, Tkv, Dh = q.shape[2], k.shape[2], q.shape[3]
    with np.errstate(all="ignore"):
        A = np.einsum("bhqd,bhkd->bhqk", np.abs(q), np.abs(k)) * abs(p["scale"])
        s = np.einsum("bhqd,bhkd->bhqk", q, k) * p["scale"]
        allowed = np.ones(s.shape, bool)
        if p["mask"] == "causal":
            off = (Tkv - Tq) if case.lib == "mlx" else 0
            allowed = np.broadcast_to(np.arange(Tkv).reshape(1, Tkv) <= np.arange(Tq).reshape(Tq, 1) + off, s.shape)
        elif p["mask"] in ("bool", "bool_fullmask"):
            allowed = np.broadcast_to(x["m"].astype(bool), s.shape)
        elif p["mask"] == "additive":
            s = s + x["m"]
            allowed = np.broadcast_to(np.isfinite(x["m"]) | (x["m"] > 0), s.shape)
        am = np.abs(np.where(np.isfinite(x["m"]), x["m"], 0)) if p["mask"] == "additive" else 0.0
        ds = bg.sdpa_ds(Dh, u, A, np.abs(np.where(np.isfinite(s), s, 0)), am)
        ds = np.where(allowed, ds, 0)
        if p["mask"] == "additive":
            dot_abs = np.einsum("bhqd,bhkd->bhqk", np.abs(q), np.abs(k))
            mb = np.broadcast_to(x["m"], s.shape)
            mn = D.min_normal(d)
            m_fin = np.where(allowed, mb, np.nan)
            m_min = np.nanmin(m_fin, axis=-1, keepdims=True)
            m_max = np.nanmax(m_fin, axis=-1, keepdims=True)
            exact_row = (np.all((dot_abs == 0) | ~allowed, axis=-1, keepdims=True)
                         & np.isfinite(m_min) & (m_min == m_max)
                         & ((m_min == 0) | (np.abs(m_min) >= mn)))
            ds = np.where(exact_row, 0.0, ds)
        eps_row = 2 * np.max(ds, axis=-1, keepdims=True) if Tkv else 0
        ss = np.where(allowed, s, -np.inf)
        m = np.max(ss, axis=-1, keepdims=True)
        e = np.exp(ss - m)
        P = e / np.sum(e, axis=-1, keepdims=True)
        Pv = np.einsum("bhqk,bhkd->bhqd", np.nan_to_num(P), np.abs(v))
        bound = bg.sdpa_bound(np.expm1(np.minimum(eps_row, 700)), Tkv, u, Pv, D.ulp(ref, d))
        # rows where every key is masked
        dead = ~np.any(allowed & np.isfinite(ss), axis=-1, keepdims=True)
    deadb = np.broadcast_to(dead, ref.shape)
    g = np.asarray(got[0])
    ms = cmp_float(g, ref, bound, d, loose=deadb)
    if deadb.any() and g.shape == ref.shape:
        gm = g[deadb].astype(np.float64)
        ok = np.isnan(gm) | (gm == 0)
        # some kernels return the mean of V over the (all -inf -> uniform) row
        vmean = np.broadcast_to(np.mean(v, axis=2, keepdims=True), ref.shape)[deadb]
        ok |= np.abs(gm - vmean) <= 1e-2 * (np.abs(vmean) + 1e-2)
        # some kernels implement masking as a large finite negative bias: a fully masked row then
        # degenerates to the *unmasked* attention row
        s0 = np.einsum("bhqd,bhkd->bhqk", q, k) * p["scale"]
        if p["mask"] == "additive":
            s0 = s0 + np.where(np.isfinite(x["m"]), x["m"], 0.0)
        e0 = np.exp(s0 - np.max(s0, axis=-1, keepdims=True))
        o0 = np.einsum("bhqk,bhkd->bhqd", e0 / np.sum(e0, axis=-1, keepdims=True), v)[deadb]
        ok |= np.abs(gm - o0) <= 2e-2 * (np.abs(o0) + 2e-2)
        if not ok.all():
            idxs = np.argwhere(deadb)
            bad_pos = np.flatnonzero(~ok)[:5]
            samp = []
            for bp in bad_pos:
                ix = tuple(int(t) for t in idxs[bp])
                samp.append((ix, gm[bp], {"any_of": [float("nan"), 0.0, float(vmean[bp]), float(o0[bp])], "rtol": 2e-2}, None))
            ms.append(Mismatch("special", n_bad=int((~ok).sum()), n_total=int(gm.size), got=gm[~ok][0],
                               where=list(samp[0][0]), sample=samp,
                               note="fully masked attention row produced a value that is neither NaN, 0, mean(V) nor the unmasked row"))
        elif not np.array_equal(np.isnan(gm), np.isnan(ref[deadb])):
            ms.append(Mismatch("semantics", n_bad=int(gm.size), got=gm[0], exp=ref[deadb][0],
                               note="fully masked attention row convention (NaN vs 0) differs"))
    return ms


# ----------------------------------------------------------------------------- build

def build():
    from .opbase import float_check
    for lib in ("mlx", "torch"):
        if lib == "mlx":
            sm = "mx.softmax(x, axis=p['axis'], precise=p['precise'])"
            lsm = "nn.log_softmax(x, axis=p['axis'])"
        else:
            sm = "torch.softmax(x, dim=p['axis'])"
            lsm = "torch.log_softmax(x, dim=p['axis'])"
        register(OpSpec("softmax", lib, "softmax", softmax_gen("softmax", lib), mkcall(lib, sm), softmax_ref(False),
                        softmax_check(False), code=sm, weight=2.0))
        register(OpSpec("log_softmax", lib, "softmax", softmax_gen("log_softmax", lib), mkcall(lib, lsm), softmax_ref(True),
                        softmax_check(True), code=lsm, weight=1.5))
        if lib == "mlx":
            ln = "mx.fast.layer_norm(x, w if p['has_w'] else None, b if p['has_b'] else None, p['eps'])"
            rn = "mx.fast.rms_norm(x, w if p['has_w'] else None, p['eps'])"
        else:
            ln = "F.layer_norm(x, (x.shape[-1],), w if p['has_w'] else None, b if p['has_b'] else None, p['eps'])"
            rn = "F.rms_norm(x, (x.shape[-1],), w if p['has_w'] else None, p['eps'])"
        register(OpSpec("layer_norm", lib, "norm", norm_gen("layer_norm", lib), mkcall(lib, ln), ln_ref,
                        float_check(ln_bound, loose_fn=norm_loose), code=ln, weight=2.0))
        register(OpSpec("rms_norm", lib, "norm", norm_gen("rms_norm", lib), mkcall(lib, rn), rms_ref,
                        float_check(rms_bound, loose_fn=norm_loose), code=rn, weight=2.0))
        if lib == "mlx":
            sd = ("mx.fast.scaled_dot_product_attention(q, k, v, scale=p['scale'], "
                  "mask=('causal' if p['mask'] == 'causal' else (m if p['mask'] != 'none' else None)))")
        else:
            sd = ("F.scaled_dot_product_attention(q, k, v, attn_mask=(m if p['mask'] not in ('none', 'causal') else None), "
                  "is_causal=(p['mask'] == 'causal'), scale=p['scale'], enable_gqa=(q.shape[1] != k.shape[1]))")
        register(OpSpec("sdpa", lib, "sdpa", sdpa_gen(lib), mkcall(lib, sd), sdpa_ref, sdpa_check, code=sd, weight=3.0))
    rp = ("mx.fast.rope(x, p['dims'], traditional=p['traditional'], base=p['base'], scale=p['scale'], "
          "offset=(off if p.get('array_offset') else p['offset']), freqs=(fr if p.get('freqs') else None))")
    register(OpSpec("rope", "mlx", "rope", rope_gen, mkcall("mlx", rp), rope_ref_only, float_check(rope_bound),
                    code=rp, weight=2.0))
