"""matmul / addmm / gemv (transposed, batched, broadcast batch) and conv1d/conv2d.

Error model: any dot-product order, accumulator at least as wide as the input dtype
(lean/AIRLean/Bounds/FormatBounds.lean `dot_any`, output rounding included):
    |err_ij| <= ((K+2) u + (K-1) u^2) (|A||B|)_ij
addmm: `KernelBounds.addmm_bound` (addmm_bound). A partial sum may overflow only if
(1 + (K-1) u)(1 + u) (|A||B|)_ij > max finite (`add_operand_mag`); those elements are loose, as
are addmm elements whose epilogue products could overflow and outputs whose row of a or column
of b holds a nonzero |v| < 2^-40 (float32 / bfloat16 flush, opbase.FLUSH_DOT). The formulas are
evaluated by airlean/fuzz/bounds_gen.py, generated from lean/AIRLean/Bounds.
conv: the dot product with K = Cin/groups * prod(kernel) (+1 for the bias) and |x| (*) |w| in place
of |A||B|, + 4 ulp(ref) for Winograd-style algorithms outside the model.
"""
from __future__ import annotations

import math

import numpy as np

from . import bounds_gen as bg
from . import dtypes as D
from . import gen as G
from .core import Case, OpSpec
from .opbase import FLUSH_DOT, acc_u, float_check, float_p, mkcall, register, sum_overflows, tiny_terms
from .tolerance import flush_slack

FL = D.FLOATS
MM = [1, 2, 3, 7, 8, 9, 15, 16, 17, 31, 32, 33, 63, 64, 65, 127, 128, 129, 255, 256, 257, 511, 513, 1023, 1025, 2049, 4097]


def _vals(ctx, n, d):
    k = ctx.choice(["normal", "normal", "ints", "special", "mixed"])
    if k == "ints":
        return ctx.rng.integers(-3, 4, n).astype(float)
    if k == "special":
        return G.float_values(ctx, n, d, p_special=0.001)
    if k == "mixed":
        return G.float_values(ctx, n, d, "mixed", p_special=0.0)
    return ctx.rng.standard_normal(n)


def _mat(ctx, shape, d, transposable=True):
    """Return (base, ops) for a logical matrix/batched matrix of `shape`."""
    shape = tuple(shape)
    kind = ctx.choice(["c", "c", "T", "slice", "bcast"]) if transposable else "c"
    if kind == "T" and len(shape) >= 2:
        base = shape[:-2] + (shape[-1], shape[-2])
        perm = list(range(len(shape) - 2)) + [len(shape) - 1, len(shape) - 2]
        return D.round_to(_vals(ctx, int(np.prod(base)), d), d).reshape(base), [("transpose", perm)]
    if kind == "slice" and len(shape) >= 1:
        base, ops = G.layout_for(ctx, shape, allow=("slice",))
        return D.round_to(_vals(ctx, int(np.prod(base)), d), d).reshape(base), ops
    if kind == "bcast" and len(shape) >= 3 and shape[0] > 1:
        base = (1,) + shape[1:]
        return D.round_to(_vals(ctx, int(np.prod(base)), d), d).reshape(base), [("broadcast", list(shape))]
    return D.round_to(_vals(ctx, int(np.prod(shape)), d), d).reshape(shape), []


def mm_gen(name, lib):
    def g(ctx: G.Ctx) -> Case:
        d = ctx.choice(FL, p=float_p())
        M, N, K = (int(ctx.choice(MM)) for _ in range(3))
        if ctx.coin(0.2):
            M = 1           # gemv
        elif ctx.coin(0.1):
            N = 1
        while M * N * K > (1 << 26):
            j = int(np.argmax([M, N, K]))
            if j == 0:
                M = max(1, M // 2)
            elif j == 1:
                N = max(1, N // 2)
            else:
                K = max(1, K // 2)
        batch = ()
        bkind = ctx.choice(["none", "none", "b", "bb", "bcast"]) if not (lib == "torch" and name == "addmm") else "none"
        if bkind != "none":
            batch = (int(ctx.choice([1, 2, 3, 5, 8])),) if bkind == "b" else (int(ctx.choice([2, 3])), int(ctx.choice([1, 2, 4])))
            while math.prod(batch) * M * N * K > (1 << 26):
                M, N = max(1, M // 2), max(1, N // 2)
        ash = batch + (M, K)
        bsh = batch + (K, N)
        if bkind == "bcast" and batch:
            if ctx.coin(0.5):
                bsh = (K, N)          # broadcast b over the batch
            else:
                ash = (1,) * len(batch) + (M, K) if ctx.coin(0.5) else (M, K)
        a, ao = _mat(ctx, ash, d)
        b, bo = _mat(ctx, bsh, d)
        inputs = {"a": a, "b": b}
        views = {k: v for k, v in (("a", ao), ("b", bo)) if v}
        p = {}
        if name == "addmm":
            outsh = np.broadcast_shapes(ash[:-2], bsh[:-2]) + (M, N)
            csh = ctx.choice([outsh, (N,), (M, N), (1, N), (M, 1)]) if lib == "mlx" or not batch else outsh
            if lib == "torch" and not batch:
                csh = ctx.choice([(M, N), (N,), (1, N), (M, 1)])
            c, co = _mat(ctx, tuple(csh), d, transposable=len(csh) >= 2)
            inputs["c"] = c
            if co:
                views["c"] = co
            p["alpha"] = float(ctx.choice([1.0, 1.0, 0.5, -2.0, 1e-3]))
            p["beta"] = float(ctx.choice([1.0, 1.0, 0.0, 2.0, -0.5]))
        return Case(name, lib, d, inputs, views=views, params=p, tag=f"mm:{bkind}")
    return g


def mm_ref(x, p, c):
    with np.errstate(all="ignore"):
        r = np.matmul(x["a"], x["b"])
        if c.op == "addmm":
            # beta = 0: c is not read, so NaN / inf in c do not propagate (BLAS convention,
            # documented by torch; MLX's gemv kernels and CPU stream do the same, its GEMM
            # kernels give NaN there: see addmm_check)
            r = p["alpha"] * r + (p["beta"] * x["c"] if p["beta"] != 0 else 0.0)
    return [r]


def mm_bound(x, r, c, i):
    d = c.dtype
    u = acc_u(d)
    a, b = x["a"], x["b"]
    K = a.shape[-1]
    with np.errstate(all="ignore"):
        A = np.matmul(np.abs(np.nan_to_num(a, posinf=0, neginf=0)), np.abs(np.nan_to_num(b, posinf=0, neginf=0)))
        if c.op != "addmm":
            return bg.dot_bound(K, u, A)
        return addmm_bound(A, K, np.abs(np.nan_to_num(x["c"], posinf=0, neginf=0)), r, c.params, d)


def addmm_bound(A, K, cc, r, p, d):
    """`bounds_gen.addmm_bound` (`KernelBounds.addmm_bound`): the dot product before any rounding
    to the output type (`dot_bound`: (K u + (K - 1) u^2) A), alpha and beta each with up to three
    relative roundings (the scalar, the product, a rounding of A B to the output type), the sum
    and the output rounding (`round_out` twice, each with a flush allowance)."""
    return bg.addmm_bound(K, acc_u(d), A, cc, abs(p["alpha"]), abs(p["beta"]),
                         np.abs(np.asarray(r, np.float64)), flush_slack(d))


def mm_loose(x, c, i):
    # inf*0 or inf-inf inside a dot product depends on the order of operations only through NaN;
    # finite-overflow of partial sums is order-dependent
    a, b = x["a"], x["b"]
    with np.errstate(all="ignore"):
        A = np.matmul(np.abs(np.nan_to_num(a, posinf=0, neginf=0)), np.abs(np.nan_to_num(b, posinf=0, neginf=0)))
    d = c.dtype
    lo = sum_overflows(a.shape[-1], A, d, w=acc_u(d))
    lo = lo | tiny_terms(a, FLUSH_DOT, d, -1, True) | tiny_terms(b, FLUSH_DOT, d, -2, True)
    if c.op == "addmm":     # the epilogue's products alpha (A B) and beta C stay finite
        p = c.params
        cc = np.abs(np.nan_to_num(x["c"], posinf=0, neginf=0))
        lo = lo | (bg.addmm_ovf(a.shape[-1], acc_u(d), A, cc, abs(p["alpha"]), abs(p["beta"])) >= D.max_finite(d))
    return lo


# ----------------------------------------------------------------------------- conv

def conv_ref_cl(x, w, stride, pad_lo, pad_hi, kdil, idil, groups, flip=False):
    """Channels-last N-d cross-correlation. x: (N, *sp, Cin), w: (Cout, *k, Cin/g)."""
    nd = x.ndim - 2
    if any(v > 1 for v in idil):
        sp = x.shape[1:-1]
        nsp = tuple((s - 1) * di + 1 if s > 0 else 0 for s, di in zip(sp, idil))
        xd = np.zeros((x.shape[0],) + nsp + (x.shape[-1],), x.dtype)
        xd[(slice(None),) + tuple(slice(None, None, di) for di in idil) + (slice(None),)] = x
        x = xd
    # padding (negative = crop)
    pads = [(0, 0)] + [(max(lo, 0), max(hi, 0)) for lo, hi in zip(pad_lo, pad_hi)] + [(0, 0)]
    x = np.pad(x, pads)
    crop = (slice(None),) + tuple(slice(-lo if lo < 0 else 0, x.shape[1 + i] + hi if hi < 0 else None)
                                  for i, (lo, hi) in enumerate(zip(pad_lo, pad_hi))) + (slice(None),)
    x = x[crop]
    if flip:
        w = np.flip(w, axis=tuple(range(1, 1 + nd)))
    ks = w.shape[1:-1]
    sp = x.shape[1:-1]
    osp = tuple((s - (k - 1) * kd - 1) // st + 1 for s, k, kd, st in zip(sp, ks, kdil, stride))
    if any(o <= 0 for o in osp):
        return np.zeros((x.shape[0],) + tuple(max(o, 0) for o in osp) + (w.shape[0],))
    N, Cin = x.shape[0], x.shape[-1]
    Cout = w.shape[0]
    cg, og = Cin // groups, Cout // groups
    out = np.zeros((N,) + osp + (Cout,))
    for kpos in np.ndindex(*ks):
        sl = (slice(None),) + tuple(slice(kp * kd, kp * kd + (o - 1) * st + 1, st)
                                    for kp, kd, o, st in zip(kpos, kdil, osp, stride)) + (slice(None),)
        xs = x[sl]                                   # (N, *osp, Cin)
        wk = w[(slice(None),) + kpos + (slice(None),)]  # (Cout, Cin/g)
        for gi in range(groups):
            out[..., gi * og:(gi + 1) * og] += xs[..., gi * cg:(gi + 1) * cg] @ wk[gi * og:(gi + 1) * og].T
    return out


def conv_gen(name, lib):
    nd = 1 if name == "conv1d" else 2

    def g(ctx: G.Ctx) -> Case:
        d = ctx.choice(FL, p=float_p())
        N = int(ctx.choice([1, 1, 2, 3]))
        groups = int(ctx.choice([1, 1, 1, 2, 4, 0]))   # 0 -> depthwise
        cin_g = int(ctx.choice([1, 2, 3, 4, 8, 16, 32, 33, 64]))
        cout_g = int(ctx.choice([1, 2, 3, 4, 8, 16, 32, 33, 64]))
        if groups == 0:
            groups = int(ctx.choice([3, 8, 32, 64]))
            cin_g, cout_g = 1, int(ctx.choice([1, 1, 2]))
        Cin, Cout = cin_g * groups, cout_g * groups
        big_k = ctx.coin(0.12)
        if nd == 1:
            k = (int(ctx.choice([1, 2, 3, 5, 7, 16, 31])) if not big_k else int(ctx.choice([128, 255, 256, 257, 300])),)
            sp = (int(ctx.choice([1, 3, 7, 16, 31, 32, 33, 64, 127, 255, 1000])) + (k[0] if big_k else 0),)
        else:
            if big_k:
                k = (int(ctx.choice([1, 3])), int(ctx.choice([255, 256, 257, 300])))
                sp = (int(ctx.choice([3, 8, 17])), k[1] + int(ctx.choice([0, 5, 33])))
            else:
                k = (int(ctx.choice([1, 2, 3, 3, 3, 5, 7])), int(ctx.choice([1, 2, 3, 3, 3, 5, 7])))
                sp = (int(ctx.choice([1, 3, 7, 8, 15, 16, 17, 32, 33, 64])), int(ctx.choice([1, 3, 7, 8, 15, 16, 17, 32, 33, 64])))
        stride = tuple(int(ctx.choice([1, 1, 1, 2, 3])) for _ in range(nd))
        kdil = tuple(int(ctx.choice([1, 1, 1, 2, 3])) for _ in range(nd)) if not big_k else (1,) * nd
        idil = (1,) * nd
        asym = lib == "mlx" and ctx.coin(0.3)
        pad_lo = tuple(int(ctx.choice([0, 0, 1, 2, 3])) for _ in range(nd))
        pad_hi = tuple(int(ctx.choice([0, 0, 1, 2, 3])) for _ in range(nd)) if asym else pad_lo
        if lib == "mlx" and ctx.coin(0.1):
            idil = tuple(int(ctx.choice([1, 2])) for _ in range(nd))
        # ensure positive output size
        for i in range(nd):
            need = (k[i] - 1) * kdil[i] + 1
            eff = (sp[i] - 1) * idil[i] + 1 + pad_lo[i] + pad_hi[i]
            if eff < need:
                sp = tuple(s if j != i else s + (need - eff + idil[i] - 1) // idil[i] for j, s in enumerate(sp))
        while N * Cin * math.prod(sp) * Cout * math.prod(k) // groups > (1 << 27):
            N = 1
            sp = tuple(max(1, s // 2) if s > k[i] * kdil[i] + 2 else s for i, s in enumerate(sp))
            if N * Cin * math.prod(sp) * Cout * math.prod(k) // groups > (1 << 27):
                Cout = max(groups, (Cout // groups // 2) * groups)
                if Cout == groups:
                    break
        if lib == "mlx":
            xs = (N,) + sp + (Cin,)
            ws = (Cout,) + k + (Cin // groups,)
        else:
            xs = (N, Cin) + sp
            ws = (Cout, Cin // groups) + k
        xb, xo = G.layout_for(ctx, xs, allow=("contig", "transpose", "slice"))
        # no inf/NaN for conv: Winograd/FFT-style algorithms legitimately spread non-finite values
        # and magnitudes well below overflow: transform-based algorithms add/subtract inputs
        lim = D.max_finite(d) * 2.0 ** -20
        cv = lambda n, l: np.clip(np.nan_to_num(_vals(ctx, n, d), nan=0.0, posinf=1.0, neginf=-1.0), -l, l)
        x = D.round_to(cv(int(np.prod(xb)), lim), d).reshape(xb)
        # Bound the *products* x*w (and their sums over the K taps), not only each factor:
        # clipping both factors to 2^-20 max_finite still allows single products far beyond
        # max_finite (3.2e32 * 1.6e6 in float32), where any intermediate legitimately overflows.
        K = (Cin // groups) * math.prod(k)
        mx_x = float(np.max(np.abs(x))) if x.size else 0.0
        lim_w = lim if mx_x == 0 else min(lim, lim / (mx_x * K))
        w = D.round_to(cv(int(np.prod(ws)), lim_w), d).reshape(ws)
        p = {"stride": list(stride), "pad_lo": list(pad_lo), "pad_hi": list(pad_hi), "kdil": list(kdil),
             "idil": list(idil), "groups": groups, "asym": asym or any(v > 1 for v in idil)}
        inputs = {"x": x, "w": w}
        if lib == "torch" and ctx.coin(0.5):
            inputs["bias"] = D.round_to(ctx.rng.standard_normal(Cout), d)
            p["bias"] = True
        return Case(name, lib, d, inputs, views={"x": xo} if xo else {}, params=p, tag=f"{name}:k{k}")
    return g


def _conv_cl(x, p, c, absval=False):
    X, W = x["x"], x["w"]
    if absval:
        X, W = np.abs(np.nan_to_num(X, posinf=0, neginf=0)), np.abs(np.nan_to_num(W, posinf=0, neginf=0))
    if c.lib == "torch":
        X = np.moveaxis(X, 1, -1)
        W = np.moveaxis(W, 1, -1)
    with np.errstate(all="ignore"):
        o = conv_ref_cl(X, W, p["stride"], p["pad_lo"], p["pad_hi"], p["kdil"], p["idil"], p["groups"])
    if c.lib == "torch":
        o = np.moveaxis(o, -1, 1)
        if p.get("bias"):
            b = x["bias"] if not absval else np.abs(x["bias"])
            o = o + b.reshape((1, -1) + (1,) * (o.ndim - 2))
    return o


def conv_ref(x, p, c):
    return [_conv_cl(x, p, c)]


def conv_bound(x, r, c, i):
    d = c.dtype
    W = x["w"]
    K = int(np.prod(W.shape[1:])) + 1     # the bias is one more term
    A = _conv_cl(x, c.params, c, absval=True)
    b = bg.dot_bound(K, acc_u(d), A) + 4 * D.ulp(r, d)
    if c.lib == "torch" and W.ndim == 4:
        # MPS picks Winograd-style algorithms for 2-D convs: the input transform adds/subtracts
        # inputs of a whole tile (up to +-4 positions away) before they meet *any* tap, so a huge
        # tap that the exact sum multiplies only by zero padding / tiny inputs leaves a
        # cancellation error of order u * |w| * (largest |x| in the tile). Element-wise
        # sum|x*w| does not cover that (triage: torch 2.15 conv2d ba56d80d / 658e1e08, max error
        # 2.3 u * this bound). Real wrong-tap bugs give errors of order A itself.
        b = b + 16 * acc_u(d) * _tile_bound(x, c.params)
    return b


def _tile_bound(x, p, r=4):
    """sum_ci max(|x| over the receptive field widened by r) * sum_taps |w| (torch NCHW/OIHW)."""
    X = np.abs(np.nan_to_num(x["x"], posinf=0, neginf=0))
    Wt = np.abs(np.nan_to_num(x["w"], posinf=0, neginf=0))
    N, Cin, H, Wd = X.shape
    Cout, cg, kh, kw = Wt.shape
    (sh, sw), (ph, pw), (dh, dw) = p["stride"], p["pad_lo"], p["kdil"]
    eh, ew = (kh - 1) * dh + 1, (kw - 1) * dw + 1
    oh, ow = (H + 2 * ph - eh) // sh + 1, (Wd + 2 * pw - ew) // sw + 1
    if oh <= 0 or ow <= 0:
        return 0.0
    P = np.pad(X, [(0, 0), (0, 0), (ph + r, ph + r), (pw + r, pw + r)])
    v = np.lib.stride_tricks.sliding_window_view(P, (eh + 2 * r, ew + 2 * r), axis=(2, 3))
    M = v.max(axis=(-2, -1))[:, :, ::sh, ::sw][:, :, :oh, :ow]       # (N, Cin, oh, ow)
    S = Wt.sum(axis=(2, 3))                                           # (Cout, cg)
    g = Cin // cg
    og = Cout // g
    out = np.zeros((N, Cout, oh, ow))
    for gi in range(g):
        out[:, gi * og:(gi + 1) * og] = np.einsum("nchw,oc->nohw", M[:, gi * cg:(gi + 1) * cg], S[gi * og:(gi + 1) * og])
    return out


def conv_loose(x, c, i):
    A = _conv_cl(x, c.params, c, absval=True)
    thr = D.max_finite(c.dtype) * 2.0 ** -10
    # Transform-based algorithms (Winograd-style tiles, FFT) combine several inputs and taps
    # before multiplying, so an intermediate overflow in one output spreads to tile-mates whose
    # own sum|x*w| is small. Once any sum of |products| is near overflow, the whole tensor is
    # order-dependent.
    if A.size and float(np.max(A)) >= thr:
        return np.ones(A.shape, bool)
    return A >= thr


def addmm_check(check):
    """MLX documents addmm as alpha * (a @ b) + beta * c and does not say that beta = 0 skips c:
    its GEMM kernels give NaN (0 * inf, 0 * NaN) where c is not finite, its gemv kernels and CPU
    stream skip c. With beta = 0 both are accepted at those elements (NaN only)."""
    def run(got, variants, case: Case):
        if case.lib == "mlx" and case.params.get("beta") == 0 and got:
            x, r = variants[0][0], variants[0][1][0]
            g = np.asarray(got[0])
            if g.shape == np.shape(r):
                odd = np.broadcast_to(~np.isfinite(np.asarray(x["c"], np.float64)), g.shape) & np.isnan(g)
                if odd.any():
                    with np.errstate(over="ignore"):
                        got = [np.where(odd, np.asarray(r).astype(g.dtype), g)] + list(got[1:])
        return check(got, variants, case)
    return run


def build():
    for lib in ("mlx", "torch"):
        if lib == "mlx":
            mm = "mx.matmul(a, b)"
            am = "mx.addmm(c, a, b, alpha=p['alpha'], beta=p['beta'])"
        else:
            mm = "torch.matmul(a, b)"
            am = "(torch.addmm(c, a, b, beta=p['beta'], alpha=p['alpha']) if a.ndim == 2 else torch.baddbmm(c, a, b, beta=p['beta'], alpha=p['alpha']))"
        register(OpSpec("matmul", lib, "matmul", mm_gen("matmul", lib), mkcall(lib, mm), mm_ref,
                        float_check(mm_bound, loose_fn=mm_loose), code=mm, weight=3.0))
        g_add = mm_gen("addmm", lib)
        register(OpSpec("addmm", lib, "matmul", g_add, mkcall(lib, am), mm_ref,
                        addmm_check(float_check(mm_bound, loose_fn=mm_loose)), code=am, weight=1.5))
        for nm in ("conv1d", "conv2d"):
            if lib == "mlx":
                code = ("mx.conv_general(x, w, stride=p['stride'], padding=(p['pad_lo'], p['pad_hi']), kernel_dilation=p['kdil'], "
                        "input_dilation=p['idil'], groups=p['groups']) if p['asym'] else "
                        f"mx.{nm}(x, w, stride=p['stride']{'[0]' if nm == 'conv1d' else ''}, padding=p['pad_lo']{'[0]' if nm == 'conv1d' else ''}, "
                        f"dilation=p['kdil']{'[0]' if nm == 'conv1d' else ''}, groups=p['groups'])")
            else:
                code = (f"F.{nm}(x, w, bias if p.get('bias') else None, stride=p['stride'], padding=p['pad_lo'], "
                        "dilation=p['kdil'], groups=p['groups'])")
            register(OpSpec(nm, lib, "conv", conv_gen(nm, lib), mkcall(lib, code), conv_ref, float_check(conv_bound, loose_fn=conv_loose),
                            code=code, weight=2.0))
