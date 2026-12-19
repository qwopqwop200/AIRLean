"""More MLX-only op families (GPU stream): attention options and gradients, normalisation
weight layouts, dtype conversion and complex64 transcendental functions.

Families and references (float64 NumPy unless stated):
  sdpa_ext       mx.fast.scaled_dot_product_attention with window_size, attention sinks,
                 force_fused, asymmetric query/value head dims (96/64, 192/128) and head dims
                 192 / 512, combined with causal / boolean / additive masks and GQA. Reference:
                 softmax over [sinks, allowed scores] (sink column dropped from P), window =
                 |i - j| < w with the lower-right aligned query index. Bound as the `sdpa`
                 family (ops_nn) plus the sink logit. Rows with no allowed key and no sink are
                 not checked (no documented convention). force_fused falls back to the unfused call
                 when MLX raises its documented "no fused kernel is available" ValueError; the
                 CPU stream always runs unfused.
  sdpa_vjp       gradients d/d(q, k, v) of sum(sdpa(q, k, v) * c) through mx.grad (the fused
                 VJP kernels on the GPU), with causal / boolean / additive masks, windows and
                 non-differentiated sinks. Reference: the analytic gradient
                 dS = P (dO V^T - rowsum(dO O)), dQ = s dS K, dK = s dS^T Q, dV = P^T dO (GQA
                 heads summed). Bound: first-order propagation of the forward bound
                 (eps_row relative error in P) and of the accumulation errors of each product,
                 x4, plus 4 ulp; probabilities below 2^-100 get an absolute error of 2^-100
                 (underflow). Every query row keeps at least one allowed key.
  norm_w         mx.fast.rms_norm / layer_norm with weight and bias views (reversed, strided,
                 broadcast from one element); references and bounds of the `norm` family.
  cast           astype between all 12 non-complex dtypes, any input layout (exact). Float to
                 integer only for in-range values (truncation), float to unsigned only for
                 non-negative values; integer to float accepts the correctly rounded value or
                 the value rounded through float32 / float64 first (<= 1 ulp, double rounding).
                 Subnormal results may be flushed to zero.
  complex_unary  complex64 sqrt, rsqrt, exp, log, log1p, log2, log10, sin, cos, tan, sinh, cosh,
                 tanh, arcsin, arccos, arctan, arcsinh, arccosh, arctanh on z = re + 1j im
                 (both parts non-zero, |part| in [5e-5, 150], clipped to 60 for exp-like ops).
                 Bound 64 u (|f(z)| + |z f'(z)|) (+ 4 u for arctan / arctanh, whose small-|z|
                 absolute error is shared by the CPU) + 4 ulp per component.
  complex_reduce argmax / argmin of complex64 z = re + 1j im over one axis or all elements
                 (exact: lexicographic order, real part first, as NumPy and the MLX CPU backend).
"""
from __future__ import annotations

import math

import numpy as np

from . import bounds_gen as bg
from . import dtypes as D
from . import gen as G
from .core import Case, OpSpec
from .opbase import acc_u, exact_check, float_check, mkcall, register
from .ops_mlx_extra import _case, _fdt
from .ops_nn import ln_bound, ln_ref, norm_gen, norm_loose, rms_bound, rms_ref
from .tolerance import cmp_exact

FL = D.FLOATS
LIB = "mlx"
# Attention probabilities below this may come out of an underflowing exp (or be flushed to zero
# with their products): their absolute error is not covered by a relative bound.
P_TINY = 2.0 ** -100


# ----------------------------------------------------------------------------- SDPA (forward + VJP)

SDPA_DIMS = [(64, 64), (64, 64), (128, 128), (128, 128), (80, 80), (96, 96), (72, 72), (32, 32), (192, 192),
             (256, 256), (96, 64), (192, 128), (512, 512)]
VJP_DIMS = [(64, 64), (64, 64), (128, 128), (80, 80), (96, 96), (72, 72), (32, 32), (16, 16), (192, 192),
            (256, 256), (96, 64), (192, 128)]


def sdpa_gen(vjp: bool):
    def g(ctx: G.Ctx) -> Case:
        d = _fdt(ctx, 0.4)
        B = int(ctx.choice([1, 1, 2]))
        Hk = int(ctx.choice([1, 2, 4]))
        Hq = Hk * int(ctx.choice([1, 1, 2, 4, 8]))
        L = int(ctx.choice([1, 1, 2, 3, 4, 5, 7, 8, 9, 16, 31, 32, 33, 64, 65, 100, 129]))
        S = int(ctx.choice([1, 2, 7, 8, 9, 31, 32, 33, 63, 64, 65, 100, 127, 128, 129, 255, 257, 513, 1025, 2049]))
        if vjp or ctx.coin(0.6):
            S = max(S, L)        # VJP: every row keeps its diagonal key
        Dq, Dv = (VJP_DIMS if vjp else SDPA_DIMS)[int(ctx.rng.integers(len(VJP_DIMS if vjp else SDPA_DIMS)))]
        cap = (1 << 19) if vjp else (1 << 21)
        while B * Hq * L * S > cap and S > L:
            S = max(L, S // 2)
        while B * Hq * L * S > cap and Hq > Hk:
            Hq //= 2
        mask = ctx.choice(["none", "none", "causal", "causal", "bool", "add"])
        window = int(ctx.choice([-1, -1, -1, 1, 2, 3, 8, 16, 33, 100])) if ctx.coin(0.4) else -1
        p = {"scale": 1.0 / math.sqrt(Dq) if ctx.coin(0.8) else float(ctx.choice([1.0, 0.3])),
             "mask": mask, "window": window, "sinks": bool(ctx.coin(0.3)), "ff": bool(ctx.coin(0.5)) and not vjp}
        mag = float(ctx.choice([1.0, 1.0, 0.3, 3.0]))

        def mk(shape, scale=mag):
            if ctx.coin(0.25):    # (B, T, H, D) storage viewed as (B, H, T, D)
                bs = (shape[0], shape[2], shape[1], shape[3])
                return D.round_to(ctx.rng.standard_normal(bs) * scale, d), [("transpose", [0, 2, 1, 3])]
            return D.round_to(ctx.rng.standard_normal(shape) * scale, d), []
        q, qo = mk((B, Hq, L, Dq))
        k, ko = mk((B, Hk, S, Dq))
        v, vo = mk((B, Hk, S, Dv), 1.0)
        ins = {"q": q, "k": k, "v": v, "sk": D.round_to(ctx.rng.standard_normal(Hq) * 2, d)}
        dtypes = {}
        mshape = ctx.choice([(L, S), (B, 1, L, S), (1, Hq, L, S), (B, Hq, L, S)])
        diag = np.zeros((L, S), bool)
        if S >= L:
            diag[np.arange(L), np.arange(L) + S - L] = True
        if mask == "bool":
            m = ctx.rng.random(mshape) < float(ctx.choice([0.9, 0.5, 0.1]))
            if vjp:
                m |= np.broadcast_to(diag, mshape)
            ins["m"] = m
            dtypes["m"] = "bool"
        elif mask == "add":
            m = ctx.rng.standard_normal(mshape) * 2
            m[ctx.rng.random(mshape) < float(ctx.choice([0.0, 0.3]))] = -np.inf
            if vjp:
                m = np.where(np.broadcast_to(diag, mshape), np.where(np.isfinite(m), m, 0.0), m)
            ins["m"] = D.round_to(m, d)
        else:
            ins["m"] = np.zeros((1, 1), bool)     # unused placeholder (keeps the call expression simple)
            dtypes["m"] = "bool"
        if vjp:
            ins["c"] = D.round_to(ctx.rng.standard_normal((B, Hq, L, Dv)), "float32")
            dtypes["c"] = "float32"
        views = {"q": qo, "k": ko, "v": vo}
        tag = f"{'sdpa_vjp' if vjp else 'sdpa_ext'}:{'vec' if L <= 8 else 'full'}:{mask}" + \
              (":win" if window > 0 else "") + (":sinks" if p["sinks"] else "") + (":ff" if p["ff"] else "")
        return _case("sdpa_vjp" if vjp else "sdpa_ext", d, ins, views=views, dtypes=dtypes, params=p, tag=tag)
    return g


_MASK = "mask=('causal' if p['mask'] == 'causal' else (m if p['mask'] in ('bool', 'add') else None))"
SDPA_EXT_CODE = ("mx.fast.scaled_dot_product_attention(q, k, v, scale=p['scale'], " + _MASK +
                 ", sinks=(sk if p['sinks'] else None), window_size=p['window'], force_fused=(p['ff'] and dev == 'gpu'))")
SDPA_VJP_CODE = ("(lambda q, k, v, m, sk, c: mx.grad(lambda q, k, v: (mx.fast.scaled_dot_product_attention(q, k, v, "
                 "scale=p['scale'], " + _MASK + ", sinks=(sk if p['sinks'] else None), window_size=p['window'])"
                 ".astype(mx.float32) * c).sum(), argnums=(0, 1, 2))(q, k, v))(q, k, v, m, sk, c)")
_sdpa_ext_eval = mkcall(LIB, SDPA_EXT_CODE)


def sdpa_ext_call(L, a, p, dev, out=None):
    if dev == "cpu" or not p.get("ff"):
        return _sdpa_ext_eval(L, a, dict(p, ff=False), dev)
    try:
        return _sdpa_ext_eval(L, a, p, dev)
    except ValueError as e:     # documented: force_fused raises when no fused kernel applies
        if "no fused kernel is available" not in str(e):
            raise
        return _sdpa_ext_eval(L, a, dict(p, ff=False), dev)


def _sdpa_parts(x, p):
    """Logits s, their error bound ds (both (B, H, L, S + 1) with the sink logit in column 0,
    -inf / 0 when absent or not allowed), P (real keys), expanded K and V."""
    q, k, v = x["q"], x["k"], x["v"]
    B, Hq, L, Dq = q.shape
    Hk, S = k.shape[1], k.shape[2]
    K, V = np.repeat(k, Hq // Hk, 1), np.repeat(v, Hq // Hk, 1)
    sc = p["scale"]
    u = acc_u(p["_d"])
    s = np.einsum("bhqd,bhkd->bhqk", q, K) * sc
    A = np.einsum("bhqd,bhkd->bhqk", np.abs(q), np.abs(K)) * abs(sc)
    ds = (Dq + 2) * u * A + 2 * u * np.abs(s)
    allowed = np.ones((L, S), bool)
    qi = np.arange(L)[:, None] + (S - L)
    kj = np.arange(S)[None]
    if p["window"] > 0:
        allowed &= np.abs(qi - kj) < p["window"]
    if p["mask"] == "causal":
        allowed &= kj <= qi
    allowed = np.broadcast_to(allowed, s.shape)
    if p["mask"] == "bool":
        allowed = allowed & np.broadcast_to(x["m"].astype(bool), s.shape)
    elif p["mask"] == "add":
        mm = np.broadcast_to(x["m"], s.shape)
        allowed = allowed & np.isfinite(mm)
        s = s + np.where(np.isfinite(mm), mm, 0.0)
        ds = ds + 2 * u * np.abs(np.where(np.isfinite(mm), mm, 0.0))
    s = np.where(allowed, s, -np.inf)
    ds = np.where(allowed, ds, 0.0)
    if p["sinks"]:
        sk = np.broadcast_to(x["sk"][None, :, None, None], s.shape[:-1] + (1,))
        s0, d0 = sk, 2 * u * np.abs(sk)
    else:
        s0, d0 = np.full(s.shape[:-1] + (1,), -np.inf), np.zeros(s.shape[:-1] + (1,))
    s = np.concatenate([s0, s], -1)
    ds = np.concatenate([d0, ds], -1)
    m = np.max(s, -1, keepdims=True)
    dead = ~np.isfinite(m)
    e = np.exp(s - np.where(dead, 0.0, m))
    P = (e / np.where(dead, 1.0, np.sum(e, -1, keepdims=True)))[..., 1:]
    eps_row = 2 * np.max(ds, -1, keepdims=True)
    rel = np.expm1(np.minimum(eps_row, 700)) * 2 + (S + 16) * u
    return P, rel, K, V, dead


def sdpa_ext_ref(x, p, c):
    P, _, _, V, _ = _sdpa_parts(x, dict(p, _d=c.dtype))
    return [np.einsum("bhqk,bhkd->bhqd", P, V)]


def sdpa_ext_bound(x, r, c, i):
    P, rel, _, V, _ = _sdpa_parts(x, dict(c.params, _d=c.dtype))
    PV = np.einsum("bhqk,bhkd->bhqd", P + P_TINY, np.abs(V))
    return rel * PV + P_TINY * np.sum(np.abs(V), -2, keepdims=True) + 4 * D.ulp(r, c.dtype)


def sdpa_ext_loose(x, c, i):
    _, _, _, _, dead = _sdpa_parts(x, dict(c.params, _d=c.dtype))
    return np.broadcast_to(dead, dead.shape[:-1] + (x["v"].shape[-1],))


def _vjp_all(x, p, d):
    """(dQ, dK, dV) and their bounds."""
    P, rel, K, V, _ = _sdpa_parts(x, dict(p, _d=d))
    q, C = x["q"], x["c"]
    B, Hq, L, Dq = q.shape
    Hk, S, Dv = x["k"].shape[1], x["k"].shape[2], V.shape[-1]
    r = Hq // Hk
    u = acc_u(d)
    sc = p["scale"]
    aC = np.abs(C)
    O = P @ V
    PV = P @ np.abs(V)
    dP = C @ np.swapaxes(V, -1, -2)
    Dt = np.sum(C * O, -1, keepdims=True)
    G_ = dP - Dt
    dS = P * G_
    dQ = sc * dS @ K
    dK = (sc * np.swapaxes(dS, -1, -2) @ q).reshape(B, Hk, r, S, Dq).sum(2)
    dV = (np.swapaxes(P, -1, -2) @ C).reshape(B, Hk, r, S, Dv).sum(2)
    # error propagation
    EP = rel * P + P_TINY
    EO = rel * PV + u * np.abs(O) + P_TINY * np.sum(np.abs(V), -2, keepdims=True)
    AdP = aC @ np.abs(np.swapaxes(V, -1, -2))
    EdP = (Dv + 3) * u * AdP
    AD = np.sum(aC * PV, -1, keepdims=True)
    ED = np.sum(aC * EO, -1, keepdims=True) + (max(Dv, S) + 3) * u * AD
    EdS = EP * np.abs(G_) + P * (EdP + ED) + 2 * u * np.abs(dS) + P_TINY
    aK, aQ = np.abs(K), np.abs(q)
    EdQ = abs(sc) * (EdS @ aK + (S + 2) * u * np.abs(dS) @ aK)
    EdK = (abs(sc) * (np.swapaxes(EdS, -1, -2) @ aQ + (L * r + 2) * u * np.swapaxes(np.abs(dS), -1, -2) @ aQ))
    EdK = EdK.reshape(B, Hk, r, S, Dq).sum(2)
    PT = np.swapaxes(P, -1, -2)
    EdV = (np.swapaxes(EP, -1, -2) @ aC + (L * r + 3) * u * PT @ aC).reshape(B, Hk, r, S, Dv).sum(2)
    return [dQ, dK, dV], [EdQ, EdK, EdV]


def sdpa_vjp_ref(x, p, c):
    return _vjp_all(x, p, c.dtype)[0]


def sdpa_vjp_bound(x, r, c, i):
    return 4 * _vjp_all(x, c.params, c.dtype)[1][i] + 4 * D.ulp(r, c.dtype)


# ----------------------------------------------------------------------------- norm weight layouts

def norm_w_gen(name):
    base_gen = norm_gen(name, LIB)

    def g(ctx: G.Ctx) -> Case:
        c = base_gen(ctx)
        n = c.logical("x").shape[-1]
        d = c.dtype
        p = dict(c.params, has_w=True)
        if name == "layer_norm":
            p["has_b"] = bool(ctx.coin(0.6))
        ins, views = dict(c.inputs), dict(c.views)
        for nm, on in (("w", True), ("b", p.get("has_b", False))):
            if not on:
                ins.pop(nm, None)
                continue
            ops = []
            while not ops:
                base, ops = G.layout_for(ctx, (n,), allow=("flip", "slice", "broadcast"))
                if n == 1 and not ops:
                    break
            mu = 1.0 if nm == "w" else 0.0
            ins[nm] = D.round_to(ctx.rng.standard_normal(base) * 0.5 + mu, d)
            views[nm] = ops
        kinds = "+".join(f"{nm}:{views[nm][0][0]}" for nm in ("w", "b") if views.get(nm))
        return Case(name + "_wview", LIB, d, ins, views={k: v for k, v in views.items() if v}, params=p,
                    tag=f"norm_w:{kinds}")
    return g


# ----------------------------------------------------------------------------- astype

CAST_DT = ("bool",) + D.INTS + FL


def _bits(d):
    return np.dtype(d).itemsize * 8


def cast_gen(ctx: G.Ctx) -> Case:
    src, dst = ctx.choice(list(CAST_DT)), ctx.choice(list(CAST_DT))
    nd = int(ctx.choice([1, 1, 2, 3]))
    shape = tuple(int(ctx.choice([1, 2, 3, 7, 8, 31, 32, 33, 64, 65, 255, 257, 1025, 4097])) for _ in range(nd))
    while math.prod(shape) > (1 << 18):
        shape = tuple(max(1, s // 2) for s in shape)
    base, ops = G.layout_for(ctx, shape)
    n = int(math.prod(base))
    if src in FL:
        if dst in D.INTS:
            # in-range values only (float -> int outside the range is undefined); unsigned: >= 0
            signed = dst in D.SINTS
            top = min(_bits(dst) - (1 if signed else 0), 120)
            mag = np.exp2(ctx.rng.uniform(-3, top, n)) * ctx.rng.uniform(0.5, 1.0, n)
            v = np.where(ctx.rng.random(n) < 0.3, ctx.rng.integers(0, 130, n).astype(float), mag)
            if signed:
                v = v * ctx.rng.choice([-1.0, 1.0], n)
            with np.errstate(all="ignore"):
                v = np.asarray(D.round_to(v, src), np.float64)
            lim = 2.0 ** (_bits(dst) - 1) if signed else 2.0 ** _bits(dst)
            ok = np.isfinite(v) & (np.trunc(v) < lim) & (np.trunc(v) >= (-lim if signed else 0))
            v = np.where(ok, v, 0.0)
        else:
            v = D.round_to(G.float_values(ctx, n, src), src)
        x = v.reshape(base)
    else:
        x = G.values(ctx, base, src)
    return _case("astype", dst, {"x": x}, views={"x": ops}, dtypes={"x": src}, params={"dst": dst, "src": src},
                 tag=f"astype:{src}->{dst}")


def _int_to_float_rne(xs, dst):
    """Exact integers -> dst, correctly rounded (round half to even), overflow to inf."""
    prec = {"float32": 24, "float16": 11, "bfloat16": 8}[dst]
    mf = D.max_finite(dst)

    def one(n):
        n = int(n)
        s, a = (-1 if n < 0 else 1), abs(n)
        b = a.bit_length()
        if b > prec:
            sh = b - prec
            qv, rem = a >> sh, a & ((1 << sh) - 1)
            half = 1 << (sh - 1)
            if rem > half or (rem == half and qv & 1):
                qv += 1
            a = qv << sh
        f = float(a)
        return s * (math.inf if f > mf else f)
    return np.vectorize(one, otypes=[np.float64])(np.asarray(xs, dtype=object)) if np.size(xs) else \
        np.zeros(np.shape(xs))


def _cast_refs(xv, src, dst):
    if dst == "bool":
        return [xv != 0]
    if dst in D.INTS:
        if src in FL:
            return [np.trunc(xv).astype(np.dtype(dst))]
        return [np.asarray(xv).astype(np.dtype(dst))]
    if src in FL or src == "bool":
        return [D.round_to(np.asarray(xv, np.float64), dst).astype(np.float64)]
    refs = [_int_to_float_rne(xv, dst)]
    refs.append(D.round_to(np.asarray(xv).astype(np.float64), dst).astype(np.float64))
    refs.append(D.round_to(np.asarray(xv).astype(np.float32).astype(np.float64), dst).astype(np.float64))
    return refs


def cast_ref(x, p, c):
    return [_cast_refs(x["x"], p["src"], p["dst"])[0]]


def cast_check(got, variants, case):
    p = case.params
    g = np.asarray(got[0])
    r0 = variants[0][1][0]
    if p["dst"] not in FL:
        return cmp_exact(g, r0, d=None)
    g = g.astype(np.float64)
    ok = np.zeros(g.shape, bool)
    mn = D.min_normal(p["dst"])
    for xv, _ in variants:
        for r in _cast_refs(xv["x"], p["src"], p["dst"]):
            ok |= (g == r) | (np.isnan(g) & np.isnan(r))
            # flush-to-zero of a subnormal result or input
            ok |= (g == 0) & (np.abs(r) < mn)
        if p["src"] in FL:
            ok |= (g == 0) & (np.abs(np.asarray(xv["x"], np.float64)) < D.min_normal(p["src"]))
    if ok.all():
        return []
    return cmp_exact(np.where(ok, r0, g), r0, d=None)


# ----------------------------------------------------------------------------- complex64 unary

CU = {
    "sqrt": (np.sqrt, lambda z: 0.5 / np.sqrt(z), False),
    "rsqrt": (lambda z: 1 / np.sqrt(z), lambda z: -0.5 * z ** -1.5, False),
    "exp": (np.exp, np.exp, True),
    "log": (np.log, lambda z: 1 / z, False),
    "log1p": (np.log1p, lambda z: 1 / (1 + z), False),
    "log2": (np.log2, lambda z: 1 / (z * np.log(2)), False),
    "log10": (np.log10, lambda z: 1 / (z * np.log(10)), False),
    "sin": (np.sin, np.cos, True),
    "cos": (np.cos, lambda z: -np.sin(z), True),
    "tan": (np.tan, lambda z: 1 / np.cos(z) ** 2, True),
    "sinh": (np.sinh, np.cosh, True),
    "cosh": (np.cosh, np.sinh, True),
    "tanh": (np.tanh, lambda z: 1 / np.cosh(z) ** 2, True),
    "arcsin": (np.arcsin, lambda z: 1 / np.sqrt(1 - z * z), False),
    "arccos": (np.arccos, lambda z: -1 / np.sqrt(1 - z * z), False),
    "arctan": (np.arctan, lambda z: 1 / (1 + z * z), False),
    "arcsinh": (np.arcsinh, lambda z: 1 / np.sqrt(1 + z * z), False),
    "arccosh": (np.arccosh, lambda z: 1 / np.sqrt((z - 1) * (z + 1)), False),
    "arctanh": (np.arctanh, lambda z: 1 / (1 - z * z), False),
}


def cu_gen(name):
    clip = CU[name][2]

    def g(ctx: G.Ctx) -> Case:
        nd = int(ctx.choice([1, 1, 2, 3]))
        shape = [int(ctx.choice([1, 2, 3, 7, 8, 31, 32, 33, 64, 65, 257, 1025, 4097])) for _ in range(nd)]
        while math.prod(shape) > (1 << 16):
            shape[int(np.argmax(shape))] //= 2
        ins, views = {}, {}
        dist = ctx.choice(["log", "log", "unit"])
        for nm in ("re", "im"):
            base, ops = G.layout_for(ctx, tuple(shape), allow=("contig", "transpose", "slice", "flip"))
            n = int(math.prod(base))
            if dist == "log":
                v = np.exp(ctx.rng.uniform(-10, 5, n))
            else:
                v = np.maximum(ctx.rng.uniform(0, 2, n), 1e-3)
            v = v * ctx.rng.choice([-1.0, 1.0], n)
            if clip:
                v = np.clip(v, -60, 60)
            ins[nm] = D.round_to(v, "float32").reshape(base)
            views[nm] = ops
        return _case("cu_" + name, "float32", ins, views=views, tag=f"cu_{name}:{dist}")
    return g


def _cz(x):
    return x["re"] + 1j * x["im"]


def cu_ref(name):
    f = CU[name][0]

    def r(x, p, c):
        with np.errstate(all="ignore"):
            v = f(_cz(x))
        return [v.real, v.imag]
    return r


def cu_bound(name):
    f, df, _ = CU[name]

    def b(x, r, c, i):
        z = _cz(x)
        u = D.u("float32")
        with np.errstate(all="ignore"):
            B = bg.cu_bound(u, np.abs(f(z)), np.abs(z * df(z)), 4 * u if name in ("arctan", "arctanh") else 0.0,
                            D.ulp(r, "float32"))
        return np.where(np.isnan(B), np.inf, B)
    return b


def cu_loose(name):
    f = CU[name][0]

    def lo(x, c, i):
        with np.errstate(all="ignore"):
            v = f(_cz(x))
        return ~np.isfinite(v) | (np.abs(v) > 1e30)
    return lo


# ----------------------------------------------------------------------------- complex64 argmax / argmin

def cu_arg_gen(name):
    def g(ctx: G.Ctx) -> Case:
        nd = int(ctx.choice([1, 1, 2, 3]))
        shape = [int(ctx.choice([1, 2, 3, 7, 8, 31, 33, 64, 257, 1025])) for _ in range(nd)]
        while math.prod(shape) > (1 << 16):
            shape[int(np.argmax(shape))] //= 2
        ins, views = {}, {}
        tie_re = ctx.coin(0.2)          # few distinct real parts: the imaginary part decides
        for nm in ("re", "im"):
            base, ops = G.layout_for(ctx, tuple(shape), allow=("contig", "transpose", "slice", "flip"))
            n = int(math.prod(base))
            if nm == "re" and tie_re:
                v = ctx.rng.integers(-2, 3, n).astype(np.float64)
            else:
                v = ctx.rng.standard_normal(n) * float(ctx.choice([1.0, 1e3, 1e-3]))
            ins[nm] = D.round_to(v, "float32").reshape(base)
            views[nm] = ops
        axis = None if (nd == 1 and ctx.coin(0.3)) or ctx.coin(0.2) else int(ctx.rng.integers(-nd, nd))
        p = {"axis": axis, "keepdims": bool(ctx.coin(0.3))}
        return _case("cu_" + name, "float32", ins, views=views, params=p, tag=f"cu_{name}")
    return g


def cu_arg_ref(fn):
    def r(x, p, c):
        z = _cz(x)
        if p["axis"] is None:
            out = np.asarray(fn(z))
            if p["keepdims"]:
                out = out.reshape((1,) * z.ndim)
            return [out.astype(np.int64)]
        return [np.asarray(fn(z, axis=p["axis"], keepdims=p["keepdims"])).astype(np.int64)]
    return r


# ----------------------------------------------------------------------------- registration

def _reg(name, family, gen, code, ref, check, weight=1.0, dtypes=FL, call=None):
    register(OpSpec(name, LIB, family, gen, call or mkcall(LIB, code), ref, check, code=code, weight=weight,
                    dtypes=dtypes))


def build():
    _reg("sdpa_ext", "sdpa_ext", sdpa_gen(False), SDPA_EXT_CODE, sdpa_ext_ref,
         float_check(sdpa_ext_bound, loose_fn=sdpa_ext_loose), weight=2.0, call=sdpa_ext_call)
    _reg("sdpa_vjp", "sdpa_vjp", sdpa_gen(True), SDPA_VJP_CODE, sdpa_vjp_ref, float_check(sdpa_vjp_bound),
         weight=2.0)
    rn = "mx.fast.rms_norm(x, w if p['has_w'] else None, p['eps'])"
    ln = "mx.fast.layer_norm(x, w if p['has_w'] else None, b if p['has_b'] else None, p['eps'])"
    _reg("rms_norm_wview", "norm_w", norm_w_gen("rms_norm"), rn, rms_ref,
         float_check(rms_bound, loose_fn=norm_loose), weight=0.7)
    _reg("layer_norm_wview", "norm_w", norm_w_gen("layer_norm"), ln, ln_ref,
         float_check(ln_bound, loose_fn=norm_loose), weight=0.7)
    _reg("astype", "cast", cast_gen, "x.astype(mx.bool_ if p['dst'] == 'bool' else getattr(mx, p['dst']))",
         cast_ref, cast_check, weight=1.0, dtypes=CAST_DT)
    for nm in CU:
        code = f"(lambda o: (mx.real(o), mx.imag(o)))(mx.{nm}(re + 1j * im))"
        _reg("cu_" + nm, "complex_unary", cu_gen(nm), code, cu_ref(nm),
             float_check(cu_bound(nm), loose_fn=cu_loose(nm)), weight=0.3, dtypes=("float32",))
    for nm, fn in (("argmax", np.argmax), ("argmin", np.argmin)):
        code = f"mx.{nm}(re + 1j * im, axis=p['axis'], keepdims=p['keepdims'])"
        _reg("cu_" + nm, "complex_reduce", cu_arg_gen(nm), code, cu_arg_ref(fn), exact_check(),
             weight=0.2, dtypes=("float32",))
