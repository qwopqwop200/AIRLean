"""MLX transformation families (GPU stream): gradients through FFTs, scans, fused normalisation and
RoPE kernels, the forward irfft of a spectrum with a complex DC bin, and vmap over non-leading
axes. Every reference is an analytic float64 gradient (or a float64 loop for vmap); all ops run in
float32. The loss is sum(f(x) * c) with a random cotangent c, or plain sum(f(x)) (a broadcast
cotangent, the layout a training loop produces) where marked.

Families and bounds (u = 2^-24):
  fft_vjp        d/dx of sum(Re F(x) c1 + Im F(x) c2) for F = rfft (real x), fft (x = a + ib) and
                 d/d(a, b) of sum(irfft(a + ib) c), any axis, n = None / padded / truncated /
                 Bluestein lengths (prime factors whose p - 1 is not 13-smooth). Reference:
                 Re / Im of A^H c computed with float64 NumPy FFTs (irfft: the imaginary parts of
                 the DC and Nyquist inputs do not contribute). Bound (40 (log2 n + 2) + 4 n) u
                 times the largest row norm of the gradient scale (two real lines may share one
                 complex FFT, as in the forward `fft` family).
  irfft_cdc      forward irfft of a half spectrum whose DC (and Nyquist) bin has a non-zero
                 imaginary part: the spectrum after a complex filter, as in Fourier layers.
                 NumPy / PyTorch / MLX CPU ignore those imaginary parts. Bound as above.
  scan_vjp       d/dx of cumsum / cumprod / logcumsumexp / cummax (reverse, exclusive except
                 cummax, any axis, strided input views) with a dense or a broadcast (plain sum)
                 cotangent. Reference: suffix sums of the cotangent weighted by the analytic partials
                 (cumprod on [0.5, 2], cummax on distinct values: no ties). Bound
                 8 (L + 8) u sum_j |partial_j c_j|.
  norm_vjp       d/d(x, w, b) of fast.rms_norm / fast.layer_norm with a dense, transposed or
                 broadcast cotangent and strided x. Reference: the analytic VJP. Bound
                 (8 n + 64) u (dw, db: (8 n + 4 R + 64) u, R rows summed) times the sum of the
                 magnitudes of every term; for layer_norm the normalised values carry the
                 variance condition number
                 sqrt(1 + n mean^2 / sum (x - mean)^2) and an absolute error mean|x| / sigma.
  rope_vjp       d/dx of fast.rope (traditional or not, partial dims, scale, base, offset) with a
                 dense or transposed cotangent. Reference: the cotangent rotated by -theta.
                 Bound 64 u (1 + |theta|) (|c1| + |c2|).
  vmap_axes      mx.vmap of matmul / softmax / cumsum / logsumexp / sort / rms_norm with batch
                 axes at any position for both inputs and the output. Reference: float64 loop
                 over the batch. Bounds of the plain ops.
"""
from __future__ import annotations

import math

import numpy as np

from . import bounds_gen as bg
from . import gen as G
from .core import Case, OpSpec
from .opbase import float_check, mkcall, register

LIB = "mlx"
U = 2.0 ** -24
# Lengths whose GPU FFT uses Bluestein's algorithm in the kernel (prime factor p > 13 with p - 1
# not 13-smooth), Rader lengths and smooth lengths.
FFT_LENS = [2, 3, 7, 8, 16, 46, 47, 59, 64, 83, 94, 100, 101, 103, 107, 118, 128, 137, 139, 141, 255, 256,
            257, 263, 500, 509, 1000, 1024, 1031, 2043, 2048, 4096, 4099]


def _case(name, inputs, params, tag, views=None, dtypes=None):
    return Case(name, LIB, "float32", inputs, dtypes=dtypes or {}, views={k: v for k, v in (views or {}).items() if v},
                params=params, tag=tag)


def _f32(a):
    return np.asarray(a, np.float64).astype(np.float32)


def _rows(n_axis, ctx, cap=1 << 15):
    """Batch shape for an axis of length n_axis."""
    b = int(ctx.choice([1, 1, 2, 3, 5]))
    while b * n_axis > cap and b > 1:
        b -= 1
    return b


# ----------------------------------------------------------------------------- FFT gradients

def fft_gen(kind):
    def g(ctx: G.Ctx) -> Case:
        L = int(ctx.choice(FFT_LENS))
        B = _rows(L, ctx)
        nd = int(ctx.choice([1, 2, 2, 3]))
        shape = [B] * nd if nd > 1 else []
        if nd == 3:
            shape = [B, int(ctx.choice([1, 2])), 1]
        axis = int(ctx.rng.integers(nd)) if nd > 1 and ctx.coin(0.4) else nd - 1
        if nd == 1:
            shape = [L]
        else:
            shape[axis] = L
        r = ctx.coin(0.35)
        n = None
        if r:
            n = int(ctx.choice([max(1, L - 1), L + 1, L + 3, 2 * L, int(ctx.choice(FFT_LENS))]))
        p = {"axis": axis, "n": n}
        ins = {}
        views = {}
        if kind == "irfft_vjp" or kind == "irfft_cdc":
            m = L // 2 + 1                    # input half-spectrum length
            sh = list(shape)
            sh[axis] = m
            base, ops = G.layout_for(ctx, tuple(sh), allow=("contig", "transpose", "slice"))
            ins["a"] = _f32(ctx.rng.standard_normal(base))
            ins["b"] = _f32(ctx.rng.standard_normal(base))
            views = {"a": ops, "b": ops}
            nout = n if n is not None else 2 * (m - 1)
            if kind == "irfft_vjp":
                osh = list(sh)
                osh[axis] = nout
                ins["c"] = _f32(ctx.rng.standard_normal(osh))
            tag = f"{kind}:m{m}:n{nout}"
        else:
            base, ops = G.layout_for(ctx, tuple(shape), allow=("contig", "transpose", "slice", "flip"))
            nn_ = n if n is not None else L
            osh = list(shape)
            osh[axis] = nn_ // 2 + 1 if kind == "rfft_vjp" else nn_
            if kind == "rfft_vjp":
                ins["x"] = _f32(ctx.rng.standard_normal(base))
                views = {"x": ops}
            else:
                ins["a"] = _f32(ctx.rng.standard_normal(base))
                ins["b"] = _f32(ctx.rng.standard_normal(base))
                views = {"a": ops, "b": ops}
            ins["c1"] = _f32(ctx.rng.standard_normal(osh))
            ins["c2"] = _f32(ctx.rng.standard_normal(osh))
            tag = f"{kind}:L{L}:n{nn_}"
        return _case(kind, ins, p, tag, views=views)
    return g


def _move(a, axis):
    return np.moveaxis(np.asarray(a), axis, -1)


def _fit(v, L):
    """Truncate or zero-pad the last axis of v to length L."""
    n = v.shape[-1]
    if n >= L:
        return v[..., :L]
    return np.concatenate([v, np.zeros(v.shape[:-1] + (L - n,), v.dtype)], -1)


def _ah_c(c, n):
    """sum_k c_k exp(+2 pi i j k / n) for j < n (c holds the first len(c) <= n frequencies)."""
    full = np.zeros(c.shape[:-1] + (n,), np.complex128)
    full[..., : c.shape[-1]] = c
    return np.fft.ifft(full, axis=-1) * n


def fft_vjp_ref(kind):
    def ref(x, p, case):
        ax = p["axis"]
        if kind == "irfft_cdc":
            z = x["a"] + 1j * x["b"]
            return [np.fft.irfft(z, n=p["n"], axis=ax)]
        if kind == "irfft_vjp":
            a = _move(x["a"], ax)
            m = a.shape[-1]
            c = _move(x["c"], ax)
            n = c.shape[-1]
            F = np.fft.fft(c, axis=-1)                     # sum_j c_j exp(-2 pi i j k / n)
            k = np.arange(m)
            keep = k <= n // 2
            w = np.where((k == 0) | ((n % 2 == 0) & (k == n // 2)), 1.0, 2.0) / n
            Fm = _fit(F, m)
            ga = np.where(keep, w * Fm.real, 0.0)
            gb = np.where(keep & (k != 0) & ~((n % 2 == 0) & (k == n // 2)), w * Fm.imag, 0.0)
            return [np.moveaxis(ga, -1, ax), np.moveaxis(gb, -1, ax)]
        c = _move(x["c1"], ax) + 1j * _move(x["c2"], ax)
        L = _move(x["x"] if kind == "rfft_vjp" else x["a"], ax).shape[-1]
        n = p["n"] if p["n"] is not None else L
        v = _fit(_ah_c(c, n), L)
        if kind == "rfft_vjp":
            return [np.moveaxis(v.real, -1, ax)]
        return [np.moveaxis(v.real, -1, ax), np.moveaxis(v.imag, -1, ax)]
    return ref


def fft_vjp_bound(kind):
    def b(x, r, case, i):
        p = case.params
        ax = p["axis"]
        if kind == "irfft_cdc":
            ref = _move(r, ax)
            n = ref.shape[-1]
            m = _move(x["a"], ax).shape[-1]
            # scale: ||y||_2 <= sqrt(2/n) ||z||_2 per row
            nrm = np.sqrt(2.0 / n * np.sum(x["a"] ** 2 + x["b"] ** 2, axis=ax, keepdims=True))
            N = max(n, m)
        elif kind == "irfft_vjp":
            c = _move(x["c"], ax)
            n = c.shape[-1]
            nrm = np.sqrt(np.sum(x["c"] ** 2, axis=ax, keepdims=True) * 4.0 / n)
            N = max(n, _move(x["a"], ax).shape[-1])
        else:
            c1, c2 = x["c1"], x["c2"]
            L = _move(x["x"] if kind == "rfft_vjp" else x["a"], ax).shape[-1]
            n = p["n"] if p["n"] is not None else L
            nrm = np.sqrt(2.0 * n * np.sum(c1 ** 2 + c2 ** 2, axis=ax, keepdims=True))
            N = max(n, L)
        nrm = np.max(nrm) * np.ones_like(nrm) if nrm.size else nrm
        bound = bg.fft_bound(math.log2(max(N, 2)), N, U, nrm)
        return np.broadcast_to(bound, np.shape(r)) + 1e-30
    return b


FFT_CODE = {
    "rfft_vjp": "(lambda x, c1, c2: mx.grad(lambda x: (lambda o: (mx.real(o) * c1).sum() + (mx.imag(o) * c2).sum())"
                "(mx.fft.rfft(x, n=p['n'], axis=p['axis'])))(x))(x, c1, c2)",
    "fft_vjp": "(lambda a, b, c1, c2: mx.grad(lambda a, b: (lambda o: (mx.real(o) * c1).sum() + (mx.imag(o) * c2).sum())"
               "(mx.fft.fft(a + 1j * b, n=p['n'], axis=p['axis'])), argnums=(0, 1))(a, b))(a, b, c1, c2)",
    "irfft_vjp": "(lambda a, b, c: mx.grad(lambda a, b: (mx.fft.irfft(a + 1j * b, n=p['n'], axis=p['axis']) * c).sum(),"
                 " argnums=(0, 1))(a, b))(a, b, c)",
    "irfft_cdc": "mx.fft.irfft(a + 1j * b, n=p['n'], axis=p['axis'])",
}


# ----------------------------------------------------------------------------- scan gradients

SCAN = ("cumsum", "cumprod", "logcumsumexp", "cummax")


def scan_gen(name):
    def g(ctx: G.Ctx) -> Case:
        L = int(ctx.choice([1, 2, 3, 7, 31, 32, 33, 255, 256, 1023, 1025, 4096, 4097, 9000]))
        nd = int(ctx.choice([1, 2, 2, 3]))
        shape = [int(ctx.choice([1, 2, 3, 5, 17])) for _ in range(nd)]
        axis = int(ctx.rng.integers(nd))
        shape[axis] = L
        while math.prod(shape) > (1 << 17):
            j = int(np.argmax([s if k != axis else 0 for k, s in enumerate(shape)]))
            shape[j] = max(1, shape[j] // 2)
        base, ops = G.layout_for(ctx, tuple(shape), allow=("contig", "transpose", "slice", "flip"))
        n = int(np.prod(base))
        if name == "cumprod":
            v = np.exp(ctx.rng.uniform(np.log(0.5), np.log(2.0), n) / max(1.0, math.log2(L + 1)))
        elif name == "cummax":
            v = ctx.rng.permutation(n).astype(np.float64) + ctx.rng.uniform(0.0, 0.5, n)
        else:
            v = ctx.rng.standard_normal(n) * float(ctx.choice([1.0, 1.0, 3.0]))
        x = _f32(v.reshape(base))
        p = {"axis": axis, "rev": bool(ctx.coin(0.5)), "inc": bool(name == "cummax" or ctx.coin(0.6)),
             "cot": ctx.choice(["dense", "dense", "ones"])}
        c = _f32(ctx.rng.standard_normal(shape))
        return _case(name + "_vjp", {"x": x, "c": c}, p, f"scan_vjp:{name}:{p['cot']}:{'inc' if p['inc'] else 'exc'}",
                     views={"x": ops})
    return g


def _suffix(a, inc):
    s = np.cumsum(a[..., ::-1], -1)[..., ::-1]
    if inc:
        return s
    return np.concatenate([s[..., 1:], np.zeros(a.shape[:-1] + (1,))], -1)


def _scan_parts(name, x, p):
    """Returns (grad, scale) on the scan axis moved last and forward-ordered."""
    ax = p["axis"]
    a = _move(x["x"], ax)
    c = _move(x["c"], ax) if p["cot"] == "dense" else np.ones(a.shape)
    if p["rev"]:
        a, c = a[..., ::-1], c[..., ::-1]
    L = a.shape[-1]
    inc = p["inc"]
    if name == "cumsum":
        gr = _suffix(c, inc)
        sc = _suffix(np.abs(c), True)
    elif name == "cumprod":
        y = np.cumprod(a, -1)
        if not inc:
            y = np.concatenate([np.ones(a.shape[:-1] + (1,)), y[..., :-1]], -1)
        gr = _suffix(c * y, inc) / a
        sc = _suffix(np.abs(c * y), True) / a
    elif name == "logcumsumexp":
        y = np.logaddexp.accumulate(a, -1)
        if not inc:
            y = np.concatenate([np.full(a.shape[:-1] + (1,), -np.inf), y[..., :-1]], -1)
        # dx_i = sum_{j >= i (or > i)} c_j exp(x_i - y_j)
        e = np.exp(a[..., :, None] - y[..., None, :])        # [i, j]
        i = np.arange(L)[:, None]
        j = np.arange(L)[None, :]
        msk = (j >= i) if inc else (j > i)
        with np.errstate(invalid="ignore"):
            t = np.where(msk, e * c[..., None, :], 0.0)
            gr = t.sum(-1)
            mag = np.where(msk, e * np.abs(c[..., None, :]) * (1 + np.abs(a[..., :, None]) +
                                                                np.where(np.isfinite(y), np.abs(y), 0)[..., None, :]), 0.0)
        sc = mag.sum(-1)
    else:  # cummax, distinct values
        arg = np.zeros(a.shape, np.int64)
        best = np.full(a.shape[:-1], -np.inf)
        bi = np.zeros(a.shape[:-1], np.int64)
        for k in range(L):
            upd = a[..., k] > best
            best = np.where(upd, a[..., k], best)
            bi = np.where(upd, k, bi)
            arg[..., k] = bi
        gr = np.zeros(a.shape)
        flat_g = gr.reshape(-1, L)
        flat_a = arg.reshape(-1, L)
        flat_c = c.reshape(-1, L)
        for r in range(flat_g.shape[0]):
            np.add.at(flat_g[r], flat_a[r], flat_c[r])
        gr = flat_g.reshape(a.shape)
        sc = _suffix(np.abs(c), True)
    if p["rev"]:
        gr, sc = gr[..., ::-1], sc[..., ::-1]
    return np.moveaxis(gr, -1, ax), np.moveaxis(sc, -1, ax), L


def scan_ref(name):
    def ref(x, p, case):
        if name == "logcumsumexp" and not _lcse_small(x, p):
            # the O(L^2) reference is too large: suffix sums in float64
            return [_lcse_grad_fast(x, p)]
        return [_scan_parts(name, x, p)[0]]
    return ref


def _lcse_small(x, p):
    a = x["x"]
    L = a.shape[p["axis"]]
    return a.size * L <= (1 << 22)


def _lcse_grad_fast(x, p):
    ax = p["axis"]
    a = _move(x["x"], ax)
    c = _move(x["c"], ax) if p["cot"] == "dense" else np.ones(a.shape)
    if p["rev"]:
        a, c = a[..., ::-1], c[..., ::-1]
    y = np.logaddexp.accumulate(a, -1)
    if not p["inc"]:
        y = np.concatenate([np.full(a.shape[:-1] + (1,), -np.inf), y[..., :-1]], -1)
    # dx_i = exp(x_i) * sum_{j >= i} c_j exp(-y_j): suffix sums in a shifted exponent range
    w = np.where(np.isfinite(y), c * np.exp(-(y - np.max(np.where(np.isfinite(y), y, -np.inf), -1, keepdims=True))), 0.0)
    s = _suffix(w, p["inc"])
    top = np.max(np.where(np.isfinite(y), y, -np.inf), -1, keepdims=True)
    gr = s * np.exp(a - top)
    if p["rev"]:
        gr = gr[..., ::-1]
    return np.moveaxis(gr, -1, ax)


def scan_bound(name):
    def b(x, r, case, i):
        p = case.params
        ax = p["axis"]
        L = _move(x["x"], ax).shape[-1]
        if name == "logcumsumexp" and not _lcse_small(x, p):
            a = _move(x["x"], ax)
            c = np.abs(_move(x["c"], ax)) if p["cot"] == "dense" else np.ones(a.shape)
            # |dx_i| <= sum_{j >= i} |c_j| exp(x_i - y_j) <= sum_{j >= i} |c_j|
            sc = np.moveaxis(np.cumsum(c[..., ::-1], -1)[..., ::-1] if not p["rev"] else np.cumsum(c, -1), -1, ax)
            sc = sc * (1 + 2 * np.max(np.abs(a)) + math.log(L + 1))
        else:
            sc = _scan_parts(name, x, p)[1]
        return 8 * (L + 8) * U * sc + 1e-30
    return b


SCAN_CODE = ("(lambda x, c: mx.grad(lambda x: (lambda y: y.sum() if p['cot'] == 'ones' else (y * c).sum())"
             "(mx.{f}(x, axis=p['axis'], reverse=p['rev'], inclusive=p['inc'])))(x))(x, c)")


# ----------------------------------------------------------------------------- fused norm gradients

def norm_vjp_gen(name):
    def g(ctx: G.Ctx) -> Case:
        n = int(ctx.choice([2, 3, 7, 32, 33, 64, 127, 256, 1023, 1024, 1025, 2048, 4096, 4097, 8192, 8193, 16384]))
        rows = int(ctx.choice([1, 2, 3, 7, 16, 33]))
        while rows * n > (1 << 17) and rows > 1:
            rows //= 2
        shape = (rows, n) if ctx.coin(0.7) else (max(1, rows // 2), 2, n)
        base, ops = G.layout_for(ctx, shape, allow=("contig", "transpose", "slice", "flip"))
        sc = float(ctx.choice([1.0, 1.0, 0.1, 10.0]))
        off = float(ctx.choice([0.0, 0.0, 1.0, 3.0])) * sc if name == "layer_norm" else 0.0
        x = _f32(ctx.rng.standard_normal(base) * sc + off)
        w = _f32(1 + 0.5 * ctx.rng.standard_normal(n))
        b = _f32(ctx.rng.standard_normal(n))
        cot = ctx.choice(["dense", "dense", "T", "ones"])
        cshape = shape[:-2] + (shape[-1], shape[-2]) if cot == "T" else shape
        c = _f32(ctx.rng.standard_normal(cshape))
        p = {"eps": float(ctx.choice([1e-5, 1e-6])), "cot": cot, "has_w": bool(ctx.coin(0.8)),
             "has_b": bool(name == "layer_norm" and ctx.coin(0.6))}
        ins = {"x": x, "w": w, "c": c}
        if name == "layer_norm":
            ins["b"] = b
        return _case(name + "_vjp", ins, p, f"norm_vjp:{name}:{cot}", views={"x": ops})
    return g


def _norm_g(x, p):
    c = x["c"]
    if p["cot"] == "ones":
        return np.ones(x["x"].shape)
    if p["cot"] == "T":
        return np.swapaxes(c, -1, -2)
    return c


def _norm_parts(name, x, p):
    a = x["x"]
    n = a.shape[-1]
    g = _norm_g(x, p)
    w = x["w"] if p["has_w"] else np.ones(n)
    lead = tuple(range(a.ndim - 1))
    gw = g * w
    if name == "rms_norm":
        r = 1 / np.sqrt(np.mean(a * a, -1, keepdims=True) + p["eps"])
        s = np.sum(gw * a, -1, keepdims=True)
        dx = r * gw - (r ** 3 / n) * a * s
        Ex = 4 * (r * np.abs(gw) + (r ** 3 / n) * np.abs(a) * np.sum(np.abs(gw * a), -1, keepdims=True))
        outs, errs = [dx], [Ex]
        if p["has_w"]:
            dw = np.sum(g * a * r, lead)
            outs.append(dw)
            errs.append(np.sum(np.abs(g * a * r), lead) * 4)
        return outs, errs, 1.0
    mu = np.mean(a, -1, keepdims=True)
    s2 = np.sum((a - mu) ** 2, -1, keepdims=True)
    sg = 1 / np.sqrt(s2 / n + p["eps"])
    xh = (a - mu) * sg
    dx = sg * (gw - np.mean(gw, -1, keepdims=True) - xh * np.mean(gw * xh, -1, keepdims=True))
    kappa = np.sqrt(1 + n * mu ** 2 / np.maximum(s2, 1e-300))
    # x - mean carries an absolute error ~ n u mean|x|: an element close to the mean has a large
    # relative error in xhat (the k u factor of the bound multiplies dxh)
    dxh = sg * np.mean(np.abs(a), -1, keepdims=True)
    axh = np.abs(xh) * kappa + dxh
    Ex = 4 * sg * (np.abs(gw) * kappa + np.mean(np.abs(gw), -1, keepdims=True) +
                   axh * np.mean(np.abs(gw) * axh, -1, keepdims=True))
    outs, errs = [dx], [Ex]
    if p["has_w"]:
        outs.append(np.sum(g * xh, lead))
        errs.append(np.sum(np.abs(g) * axh, lead) * 4)
    if p["has_b"]:
        outs.append(np.sum(g, lead))
        errs.append(np.sum(np.abs(g), lead))
    return outs, errs, kappa


def norm_vjp_ref(name):
    def ref(x, p, case):
        return _norm_parts(name, x, p)[0]
    return ref


def norm_vjp_bound(name):
    def b(x, r, case, i):
        a = x["x"]
        n = a.shape[-1]
        R = int(np.prod(a.shape[:-1]))
        e = _norm_parts(name, x, case.params)[1][i]
        k = 8 * n + 64 if i == 0 else 8 * n + 4 * R + 64
        return k * U * e + 1e-30
    return b


NORM_CODE = {
    "rms_norm": "(lambda x, w, c: mx.grad(lambda x, w: (lambda y: y.sum() if p['cot'] == 'ones' else "
                "((mx.swapaxes(y, -1, -2) if p['cot'] == 'T' else y) * c).sum())"
                "(mx.fast.rms_norm(x, w if p['has_w'] else None, p['eps'])), argnums=(0, 1) if p['has_w'] else 0)(x, w))(x, w, c)",
    "layer_norm": "(lambda x, w, b, c: mx.grad(lambda x, w, b: (lambda y: y.sum() if p['cot'] == 'ones' else "
                  "((mx.swapaxes(y, -1, -2) if p['cot'] == 'T' else y) * c).sum())"
                  "(mx.fast.layer_norm(x, w if p['has_w'] else None, b if p['has_b'] else None, p['eps'])), "
                  "argnums=tuple([0] + ([1] if p['has_w'] else []) + ([2] if p['has_b'] else [])))(x, w, b))(x, w, b, c)",
}


# ----------------------------------------------------------------------------- RoPE gradient

def rope_vjp_gen(ctx: G.Ctx) -> Case:
    D_ = int(ctx.choice([8, 16, 32, 64, 80, 96, 128, 256]))
    dims = int(ctx.choice([D_, D_, D_ // 2]))
    B, H = int(ctx.choice([1, 2])), int(ctx.choice([1, 2, 4]))
    L = int(ctx.choice([1, 2, 7, 33, 64, 129, 500]))
    while B * H * L * D_ > (1 << 17):
        L = max(1, L // 2)
    shape = (B, H, L, D_)
    base, ops = G.layout_for(ctx, shape, allow=("contig", "transpose", "slice"))
    x = _f32(ctx.rng.standard_normal(base))
    cot = ctx.choice(["dense", "dense", "T"])
    c = _f32(ctx.rng.standard_normal((B, H, D_, L) if cot == "T" else shape))
    p = {"dims": dims, "trad": bool(ctx.coin(0.5)), "base": float(ctx.choice([10000.0, 500000.0, 100.0])),
         "scale": float(ctx.choice([1.0, 1.0, 0.25, 2.0])), "offset": int(ctx.choice([0, 0, 1, 7, 1000])), "cot": cot}
    return _case("rope_vjp", {"x": x, "c": c}, p, f"rope_vjp:{'trad' if p['trad'] else 'half'}:{cot}",
                 views={"x": ops})


def _rope_parts(x, p):
    a = x["x"]
    c = np.swapaxes(x["c"], -1, -2) if p["cot"] == "T" else x["c"]
    L = a.shape[-2]
    dims = p["dims"]
    half = dims // 2
    inv = p["base"] ** (-np.arange(half) * 2.0 / dims)
    th = (np.arange(L)[:, None] + p["offset"]) * p["scale"] * inv[None, :]     # (L, half)
    if p["trad"]:
        i1, i2 = np.arange(half) * 2, np.arange(half) * 2 + 1
    else:
        i1, i2 = np.arange(half), np.arange(half) + half
    g = c.copy()
    c1, c2 = c[..., i1], c[..., i2]
    co, si = np.cos(th), np.sin(th)
    g[..., i1] = c1 * co + c2 * si
    g[..., i2] = -c1 * si + c2 * co
    e = np.abs(c) * 4.0
    m = (1 + np.abs(th)) * (np.abs(c1) + np.abs(c2))
    e[..., i1] = m
    e[..., i2] = m
    return g, e


def rope_vjp_ref(x, p, case):
    return [_rope_parts(x, p)[0]]


def rope_vjp_bound(x, r, case, i):
    return 64 * U * _rope_parts(x, case.params)[1] + 1e-30


ROPE_CODE = ("(lambda x, c: mx.grad(lambda x: ((lambda y: mx.swapaxes(y, -1, -2) if p['cot'] == 'T' else y)"
             "(mx.fast.rope(x, p['dims'], traditional=p['trad'], base=p['base'], scale=p['scale'], offset=p['offset']))"
             " * c).sum())(x))(x, c)")


# ----------------------------------------------------------------------------- vmap over any axes

VMAP_F = ("matmul", "softmax", "cumsum", "logsumexp", "sort", "rms_norm")


def vmap_gen(ctx: G.Ctx) -> Case:
    f = ctx.choice(list(VMAP_F))
    nb = int(ctx.choice([1, 2, 3, 5]))
    M, K, N = (int(ctx.choice([1, 2, 7, 16, 33, 64])) for _ in range(3))
    ia = int(ctx.choice([0, 1, 2]))
    ib = ctx.choice([0, 1, 2, None]) if f in ("matmul", "rms_norm") else ctx.choice([0, 1, 2])
    oa = int(ctx.choice([0, 1, 2] if f not in ("logsumexp",) else [0, 1]))
    a = np.moveaxis(ctx.rng.standard_normal((nb, M, K)), 0, ia)
    bsh = (K, N)
    b = ctx.rng.standard_normal(bsh) if ib is None else np.moveaxis(ctx.rng.standard_normal((nb,) + bsh), 0, int(ib))
    p = {"f": f, "ia": ia, "ib": None if ib is None else int(ib), "oa": oa}
    return _case("vmap_axes", {"a": _f32(a), "b": _f32(b)}, p, f"vmap:{f}:in{ia},{ib}:out{oa}")


def _vmap_one(f, a, b):
    if f == "matmul":
        return a @ b
    if f == "softmax":
        e = np.exp(a - a.max(-1, keepdims=True))
        return e / e.sum(-1, keepdims=True)
    if f == "cumsum":
        return np.cumsum(a, 0)
    if f == "logsumexp":
        m = a.max(0)
        return m + np.log(np.exp(a - m).sum(0))
    if f == "sort":
        return np.sort(a, -1)
    w = b[:, 0]
    return a / np.sqrt(np.mean(a * a, -1, keepdims=True) + 1e-5) * w


def _vmap_mag(f, a, b):
    if f == "matmul":
        return np.abs(a) @ np.abs(b) * (a.shape[-1] + 2)
    if f == "softmax":
        return np.abs(_vmap_one(f, a, b)) * (a.shape[-1] + 8) * 4
    if f == "cumsum":
        return np.cumsum(np.abs(a), 0) * (a.shape[0] + 2)
    if f == "logsumexp":
        return (np.abs(_vmap_one(f, a, b)) + 1) * (a.shape[0] + 8) * 4
    if f == "sort":
        return np.zeros(a.shape)
    return np.abs(_vmap_one(f, a, b)) * (a.shape[-1] + 8)


def _vmap_parts(x, p, mag=False):
    f, ia, ib, oa = p["f"], p["ia"], p["ib"], p["oa"]
    A = np.moveaxis(x["a"], ia, 0)
    Bm = x["b"] if ib is None else np.moveaxis(x["b"], ib, 0)
    outs = []
    for k in range(A.shape[0]):
        bk = Bm if ib is None else Bm[k]
        outs.append((_vmap_mag if mag else _vmap_one)(f, A[k], bk))
    return np.moveaxis(np.stack(outs, 0), 0, oa)


def vmap_ref(x, p, case):
    return [_vmap_parts(x, p)]


def vmap_bound(x, r, case, i):
    return 4 * U * _vmap_parts(x, case.params, mag=True) + 1e-30


VMAP_CODE = ("mx.vmap({'matmul': lambda a, b: a @ b, 'softmax': lambda a, b: mx.softmax(a, axis=-1), "
             "'cumsum': lambda a, b: mx.cumsum(a, axis=0), 'logsumexp': lambda a, b: mx.logsumexp(a, axis=0), "
             "'sort': lambda a, b: mx.sort(a, axis=-1), 'rms_norm': lambda a, b: mx.fast.rms_norm(a, b[:, 0], 1e-5)}"
             "[p['f']], in_axes=(p['ia'], p['ib']), out_axes=p['oa'])(a, b)")


# ----------------------------------------------------------------------------- softmax / matmul VJP

# ----------------------------------------------------------------------------- softmax / matmul VJP

def _softmax_vjp_gen(name):
    def g(ctx: G.Ctx) -> Case:
        nd = int(ctx.choice([1, 2, 3]))
        shape = tuple(int(ctx.choice([1, 2, 4, 7, 16, 33, 64])) for _ in range(nd))
        ax = int(ctx.rng.integers(-nd, nd))
        x = _f32(ctx.rng.standard_normal(shape) * 2.0)
        c = _f32(ctx.rng.standard_normal(shape))
        return _case(name, {"x": x, "c": c}, {"axis": ax}, f"{name}:ax{ax}")
    return g


def _softmax_vjp_ref(is_log: bool):
    def r(x, p, case):
        a = x["x"].astype(np.float64)
        c = x["c"].astype(np.float64)
        ax = p["axis"]
        m = np.max(a, axis=ax, keepdims=True)
        e = np.exp(a - m)
        s = e / np.sum(e, axis=ax, keepdims=True)
        if is_log:
            dx = c - s * np.sum(c, axis=ax, keepdims=True)
        else:
            dx = s * (c - np.sum(c * s, axis=ax, keepdims=True))
        return [dx]
    return r


def _softmax_vjp_bound(is_log: bool):
    def b(x, r, case, i):
        a = x["x"].astype(np.float64)
        c = np.abs(x["c"].astype(np.float64))
        ax = case.params["axis"]
        n = a.shape[ax]
        return 16 * (n + 8) * U * (c + np.max(c, axis=ax, keepdims=True) + np.abs(r)) + 1e-30
    return b


def _matmul_vjp_gen(ctx: G.Ctx) -> Case:
    M = int(ctx.choice([1, 3, 8, 17, 32]))
    K = int(ctx.choice([1, 4, 9, 16, 33]))
    N = int(ctx.choice([1, 3, 8, 17, 32]))
    a = _f32(ctx.rng.standard_normal((M, K)))
    b = _f32(ctx.rng.standard_normal((K, N)))
    c = _f32(ctx.rng.standard_normal((M, N)))
    return _case("matmul_vjp", {"a": a, "b": b, "c": c}, {}, f"matmul_vjp:{M}x{K}x{N}")


def _matmul_vjp_ref(x, p, case):
    a, b, c = x["a"].astype(np.float64), x["b"].astype(np.float64), x["c"].astype(np.float64)
    return [c @ b.T, a.T @ c]


def _matmul_vjp_bound(x, r, case, i):
    a, b, c = np.abs(x["a"].astype(np.float64)), np.abs(x["b"].astype(np.float64)), np.abs(x["c"].astype(np.float64))
    if i == 0:
        return 4 * (b.shape[1] + 4) * U * (c @ b.T) + 1e-30
    return 4 * (a.shape[0] + 4) * U * (a.T @ c) + 1e-30


# ----------------------------------------------------------------------------- registration

def _reg(name, family, gen, code, ref, bound, weight=1.0):
    register(OpSpec(name, LIB, family, gen, mkcall(LIB, code), ref, float_check(bound), code=code, weight=weight,
                    dtypes=("float32",)))


def build():
    for k in ("rfft_vjp", "fft_vjp", "irfft_vjp"):
        _reg(k, "fft_vjp", fft_gen(k), FFT_CODE[k], fft_vjp_ref(k), fft_vjp_bound(k), weight=0.7)
    _reg("irfft_cdc", "irfft_cdc", fft_gen("irfft_cdc"), FFT_CODE["irfft_cdc"], fft_vjp_ref("irfft_cdc"),
         fft_vjp_bound("irfft_cdc"), weight=0.7)
    for nm in SCAN:
        _reg(nm + "_vjp", "scan_vjp", scan_gen(nm), SCAN_CODE.format(f=nm), scan_ref(nm), scan_bound(nm), weight=0.5)
    for nm in ("rms_norm", "layer_norm"):
        _reg(nm + "_vjp", "norm_vjp", norm_vjp_gen(nm), NORM_CODE[nm], norm_vjp_ref(nm), norm_vjp_bound(nm), weight=0.7)
    _reg("rope_vjp", "rope_vjp", rope_vjp_gen, ROPE_CODE, rope_vjp_ref, rope_vjp_bound, weight=0.7)
    _reg("vmap_axes", "vmap_axes", vmap_gen, VMAP_CODE, vmap_ref, vmap_bound, weight=1.0)
    _reg("softmax_vjp", "nn_vjp", _softmax_vjp_gen("softmax_vjp"),
         "mx.grad(lambda x: (mx.softmax(x, axis=p['axis']) * c).sum())(x)",
         _softmax_vjp_ref(False), _softmax_vjp_bound(False), weight=0.8)
    _reg("log_softmax_vjp", "nn_vjp", _softmax_vjp_gen("log_softmax_vjp"),
         "mx.grad(lambda x: ((x - mx.logsumexp(x, axis=p['axis'], keepdims=True)) * c).sum())(x)",
         _softmax_vjp_ref(True), _softmax_vjp_bound(True), weight=0.8)
    _reg("matmul_vjp", "linalg_vjp", _matmul_vjp_gen,
         "mx.grad(lambda a, b: ((a @ b) * c).sum(), argnums=(0, 1))(a, b)",
         _matmul_vjp_ref, _matmul_vjp_bound, weight=0.8)
