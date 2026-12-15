"""PyTorch MPS families added to close kernel-coverage holes (docs/coverage.md): kernels that no
other generator in the catalog reaches.

Families (reference: torch's CPU backend on float64 copies of the inputs unless stated; error
models as in ops_torch_extra / ops_torch_grad):

  grad_act2   input gradient of 21 activations (tanh, sigmoid, gelu, gelu-tanh, silu, mish,
              log_sigmoid, softplus, logit, elu, celu, selu, leaky_relu, relu, hardswish,
              hardsigmoid, hardshrink, softshrink, threshold, glu, prelu). Piecewise
              activations draw their inputs from the kink points (exactly representable:
              0, +-3, +-lambda, the threshold) mixed with ordinary values, and are compared
              with a tight linear bound (mode 'lin', K = 1): the CPU convention at the kink
              (e.g. leaky_relu' (0) = slope, hardsigmoid' (+-3) = 0, hardswish' (-3) = -1/2,
              shrink' (+-lambda) = 0, elu' (0) = alpha) is part of the reference, as for
              grad_hardtanh (BUGS.md N56). Smooth activations use the perturbation bound
              ('pert'). prelu also returns the weight gradient (a sum over N and the spatial
              dims: 'lin' with K = that count).
  grad_misc   backward of F.pad (reflect / replicate / circular, 1-3 spatial dims), of
              F.grid_sample (2-D bilinear / nearest / bicubic, 3-D bilinear / nearest, every
              padding mode; input and grid gradients), of Tensor.unfold (unfold_backward), the
              per_sample_weights gradient of F.embedding_bag. grid_sample grids keep every unnormalised source coordinate at
              least 2^-6 away from an integer or half-integer, so the piecewise derivative
              (bilinear grid gradient, nearest rounding, reflection / border kinks) is the
              same on every backend whatever the rounding of the coordinate.
  unpool      F.max_unpool1d/2d/3d (forward, exact; distinct indices per plane).
  sort        sort_dt / argsort_dt / topk_dt: torch.sort / argsort / topk on float32, float16,
              bfloat16, int8, int16, int32, int64, uint8 and bool keys (ops_torch_big covers
              the unsigned dtypes) with rows around the radix /
              merge-sort thresholds (2048 .. 65537 elements) and tie-heavy values. Exact
              (ops_index.sort_check / topk_check).
  cmp         eq / ne / lt / le / gt / ge, logical_and / or / xor on 13 dtypes (bool, all
              signed and unsigned ints, float16 / bfloat16 / float32, complex64 for eq / ne
              / logical) with broadcasting, views and Python-scalar operands; gcd / lcm on
              int8..int64 and uint8; torch.cat on every dtype with mixed-layout pieces.
              Reference: NumPy on the same values (exact).
  ternary     addcmul / addcdiv (float dtypes; addcmul also on ints, exact wraparound).
"""
from __future__ import annotations

import dataclasses
import math

import numpy as np

from . import dtypes as D
from . import gen as G
from .core import Case, OpSpec
from .opbase import bcast_shape, exact_any, exact_check, mkcall, np_scalar, register
from .ops_index import argsort_ref, sort_check, sort_ref, topk_check, topk_ref
from .ops_torch_extra import FL, U32, _case, _cl, _fdt, _uacc, cpu_eval, make_check, tspec
from .ops_torch_grad import _gin, _v, gspec

ALL_DT = ("bool", "uint8", "int8", "int16", "int32", "int64", "uint16", "uint32", "uint64",
          "float16", "bfloat16", "float32", "complex64")
ORD_DT = tuple(d for d in ALL_DT if d != "complex64")


# ----------------------------------------------------------------------------- activation grads

def _x_from_pool(ctx, shape, d, pool, lo, hi):
    """Values of `shape`: kink points from `pool` mixed with uniform values in [lo, hi]."""
    n = int(math.prod(shape))
    pool = np.asarray(pool, np.float64)
    x = np.where(ctx.rng.random(n) < float(ctx.choice([0.25, 0.5, 0.8])), ctx.rng.choice(pool, n),
                 ctx.rng.uniform(lo, hi, n))
    return D.round_to(x, d).reshape(shape)


def _act_input(ctx, shape, d, pool, lo, hi):
    """(base, view ops) whose logical view is boundary-heavy."""
    base, ops = G.layout_for(ctx, tuple(shape), ("contig", "transpose", "slice"))
    xb = _x_from_pool(ctx, base, d, pool, lo, hi)
    return xb, ops


# name: (forward expression of X, params(ctx) -> dict, kink pool(p) -> list, (lo, hi), mode)
ACTS = {
    "tanh": ("torch.tanh(X)", None, None, (-6, 6), "pert"),
    "sigmoid": ("torch.sigmoid(X)", None, None, (-12, 12), "pert"),
    "gelu": ("F.gelu(X)", None, None, (-6, 6), "pert"),
    "gelu_tanh": ("F.gelu(X, approximate='tanh')", None, None, (-6, 6), "pert"),
    "silu": ("F.silu(X)", None, None, (-10, 10), "pert"),
    "mish": ("F.mish(X)", None, None, (-10, 10), "pert"),
    "log_sigmoid": ("F.logsigmoid(X)", None, None, (-12, 12), "pert"),
    "softplus": ("F.softplus(X, p['beta'], p['th'])",
                 lambda c: {"beta": float(c.choice([1.0, 2.0, 0.5])), "th": float(c.choice([20.0, 1.0, 4.0]))},
                 None, (-8, 8), "pert"),
    "logit": ("torch.logit(X, p['eps'])", lambda c: {"eps": c.choice([None, 0.25, 1e-3])}, None, (0.02, 0.98), "pert"),
    "elu": ("F.elu(X, p['alpha'])", lambda c: {"alpha": float(c.choice([1.0, 0.5, 2.0]))},
            lambda p: [0.0, -0.0, -1.0, 1.0], (-4, 4), "lin"),
    "celu": ("F.celu(X, p['alpha'])", lambda c: {"alpha": float(c.choice([1.0, 0.5, 2.0]))},
             lambda p: [0.0, -0.0, -1.0, 1.0], (-4, 4), "lin"),
    "selu": ("F.selu(X)", None, lambda p: [0.0, -0.0, -1.0, 1.0], (-4, 4), "lin"),
    "leaky_relu": ("F.leaky_relu(X, p['slope'])", lambda c: {"slope": float(c.choice([0.01, 0.25, 2.0, -0.5]))},
                   lambda p: [0.0, -0.0, 1.0, -1.0], (-3, 3), "lin"),
    "relu": ("F.relu(X)", None, lambda p: [0.0, -0.0, 1.0, -1.0], (-3, 3), "lin"),
    "hardswish": ("F.hardswish(X)", None, lambda p: [-3.0, 3.0, 0.0, -1.5, 1.5, -2.75, 2.75], (-5, 5), "lin"),
    "hardsigmoid": ("F.hardsigmoid(X)", None, lambda p: [-3.0, 3.0, 0.0, -2.75, 2.75], (-5, 5), "lin"),
    "hardshrink": ("F.hardshrink(X, p['l'])", lambda c: {"l": float(c.choice([0.5, 0.25, 1.0, 0.0]))},
                   lambda p: [p["l"], -p["l"], 0.0, 2 * p["l"] + 0.5], (-3, 3), "lin"),
    "softshrink": ("F.softshrink(X, p['l'])", lambda c: {"l": float(c.choice([0.5, 0.25, 1.0, 0.0]))},
                   lambda p: [p["l"], -p["l"], 0.0, 2 * p["l"] + 0.5], (-3, 3), "lin"),
    "threshold": ("F.threshold(X, p['th'], p['v'])",
                  lambda c: {"th": float(c.choice([0.0, 0.5, -1.0, 2.0])), "v": float(c.choice([0.0, -2.0, 7.0]))},
                  lambda p: [p["th"], -p["th"], 0.0, p["th"] + 0.5, p["th"] - 0.5], (-3, 3), "lin"),
}


def _phi(x):
    return np.exp(-0.5 * x * x) / math.sqrt(2 * math.pi)


# Smooth activations: the backward formulas are evaluated in the working precision from the
# forward output or from intermediate terms that cancel (1 - y^2, Phi(x) + x phi(x),
# 0.5 (1 + tanh(z)), ...). Absolute error floor: 32 u(dtype) |g| M(x), M the magnitude of the
# largest term of the formula (the perturbation bound alone misses this cancellation).
TERMS = {
    "tanh": lambda x, p: 2.0 + 0 * x,
    "sigmoid": lambda x, p: 2.0 + 0 * x,
    "gelu": lambda x, p: 1.0 + np.abs(x),
    "gelu_tanh": lambda x, p: 1.0 + np.abs(x) * (1.0 + 0.2 * x * x),
    "silu": lambda x, p: 1.0 + 2.0 * np.abs(x),
    "mish": lambda x, p: 2.0 + 3.0 * np.abs(x),
    "log_sigmoid": lambda x, p: 1.0 + 0 * x,
    "softplus": lambda x, p: 1.0 + 0 * x,
    "logit": lambda x, p: 1.0 / np.maximum(np.abs(x * (1 - x)), 1e-6),
}


def _act_extra(name):
    f = TERMS.get(name)
    if f is None:
        return None

    def extra(xv, r, case, i, d):
        x = np.nan_to_num(np.asarray(xv["x"], np.float64))
        g = np.abs(np.nan_to_num(np.asarray(xv["g"], np.float64)))
        return 32 * D.u(d) * g * f(x, case.params)
    return extra


def _glu_extra(xv, r, case, i, d):
    x = np.abs(np.nan_to_num(np.asarray(xv["x"], np.float64)))
    g = np.abs(np.nan_to_num(np.asarray(xv["g"], np.float64)))
    return 32 * D.u(d) * float(g.max(initial=0.0)) * (1.0 + float(x.max(initial=0.0)))


def act_gen(name):
    expr, pgen, kinks, (lo, hi), mode = ACTS[name]

    def g(ctx):
        d = _fdt(ctx)
        shape = ctx.shape(int(ctx.choice([1, 2, 3, 4])), pool=G.MED, cap=1 << 17, allow_zero=True)
        p = pgen(ctx) if pgen else {}
        if kinks is not None:
            x, ops = _act_input(ctx, shape, d, kinks(p), lo, hi)
        else:
            x, ops = G.layout_for(ctx, tuple(shape), ("contig", "transpose", "slice"))
            x = D.round_to(ctx.rng.uniform(lo, hi, int(math.prod(x))), d).reshape(x)
            if name == "logit" and p.get("eps") is not None:
                # eps clamps the input: values on both sides of eps / 1 - eps (and exactly on them)
                e = p["eps"]
                xx = np.where(ctx.rng.random(x.size) < 0.3, ctx.rng.choice([e, 1 - e, e / 2, 1 - e / 2], x.size),
                              x.reshape(-1))
                x = D.round_to(xx, d).reshape(x.shape)
        gv, gops = _gin(ctx, shape, d)
        return _case("grad_" + name, d, {"x": x, "g": gv}, p, {"x": ops, "g": gops}, tag="grad_" + name)
    return g


def glu_gen(ctx):
    d = _fdt(ctx)
    nd = int(ctx.choice([1, 2, 3]))
    shape = list(ctx.shape(nd, pool=G.MED, cap=1 << 16))
    dim = int(ctx.rng.integers(-nd, nd))
    shape[dim] = 2 * max(1, shape[dim] // 2)
    base, ops = G.layout_for(ctx, tuple(shape), ("contig", "transpose", "slice"))
    x = _v(ctx, base, d, kind="normal")
    out = list(shape)
    out[dim] //= 2
    gv, gops = _gin(ctx, out, d)
    return _case("grad_glu", d, {"x": x, "g": gv}, {"dim": dim}, {"x": ops, "g": gops})


def prelu_gen(ctx):
    d = _fdt(ctx)
    N = int(ctx.choice([1, 2, 3]))
    C = int(ctx.choice([1, 2, 3, 8, 17]))
    sp = [int(ctx.choice([1, 2, 5, 8, 16, 33])) for _ in range(int(ctx.choice([0, 1, 2])))]
    shape = [N, C] + sp
    x, ops = _act_input(ctx, shape, d, [0.0, -0.0, 1.0, -1.0], -3, 3)
    nw = C if ctx.coin(0.6) else 1
    w = D.round_to(ctx.rng.choice([0.25, -0.5, 0.01, 2.0], nw), d)
    gv, gops = _gin(ctx, shape, d)
    return _case("grad_prelu", d, {"x": x, "w": w, "g": gv}, {}, {"x": ops, "g": gops})


def _prelu_extra(xv, r, case, i, d):
    """dw is a sum of x * g over the negative x only: the |inputs| evaluation of 'lin' sees no
    negative x, so bound the sum by sum |x g| per channel."""
    if i != 1:
        return 0.0
    x = np.abs(np.asarray(xv["x"], np.float64))
    g = np.abs(np.asarray(xv["g"], np.float64))
    xg = x * g
    if np.size(r) == 1:
        s = xg.sum()
    else:
        s = xg.sum(axis=tuple(a for a in range(xg.ndim) if a != 1))
    k = xg.size // max(1, np.size(r))
    return 2 * (k + 8) * _uacc(d) * s


# ----------------------------------------------------------------------------- pad / unfold / unpool

def pad_bwd_gen(ctx):
    d = _fdt(ctx)
    nsp = int(ctx.choice([1, 2, 3]))
    mode = str(ctx.choice(["reflect", "replicate", "circular"]))
    sp = [int(ctx.choice([1, 2, 3, 4, 5, 7, 8, 16, 17, 33])) for _ in range(nsp)]
    if nsp == 3:
        sp = [min(s, 9) for s in sp]
    if mode == "reflect":
        sp = [max(2, s) for s in sp]
    batched = ctx.coin(0.8)
    shape = ([int(ctx.choice([1, 2, 3]))] if batched else []) + [int(ctx.choice([1, 2, 3, 8]))] + sp
    pads = []
    for s in reversed(sp):
        for _ in range(2):
            if mode == "reflect":
                pads.append(int(ctx.rng.integers(0, s)))
            elif mode == "circular":
                pads.append(int(ctx.rng.integers(0, s + 1)))
            else:
                pads.append(int(ctx.choice([0, 1, 2, 3, 5, 9])))
    base, ops = _cl(ctx, shape) if len(shape) >= 3 else G.layout_for(ctx, tuple(shape), ("contig", "transpose", "slice"))
    x = _v(ctx, base, d, kind="normal")
    out = list(shape)
    for j in range(nsp):
        out[len(shape) - 1 - j] += pads[2 * j] + pads[2 * j + 1]
    gv, gops = _gin(ctx, out, d)
    return _case("grad_pad", d, {"x": x, "g": gv}, {"pad": pads, "mode": mode}, {"x": ops, "g": gops})


def _pad_K(case):
    pads = case.params["pad"]
    k = 1
    for j in range(len(pads) // 2):
        k *= 2 + max(pads[2 * j], pads[2 * j + 1])
    return k


def unfold_bwd_gen(ctx):
    d = _fdt(ctx)
    nd = int(ctx.choice([1, 2, 3]))
    shape = list(ctx.shape(nd, pool=G.MED, cap=1 << 15))
    dim = int(ctx.rng.integers(nd))
    size = int(ctx.rng.integers(1, shape[dim] + 1)) if ctx.coin(0.7) else min(shape[dim], int(ctx.choice([1, 2, 3])))
    step = int(ctx.choice([1, 1, 2, 3, size, size + 1]))
    base, ops = G.layout_for(ctx, tuple(shape), ("contig", "transpose", "slice"))
    x = _v(ctx, base, d, kind="normal")
    nwin = (shape[dim] - size) // step + 1
    out = list(shape)
    out[dim] = nwin
    out.append(size)
    gv, gops = _gin(ctx, out, d)
    return _case("grad_unfold", d, {"x": x, "g": gv}, {"dim": dim, "size": size, "step": step}, {"x": ops, "g": gops})


def unpool_gen(nsp):
    def g(ctx):
        d = _fdt(ctx)          # the CPU reference has no integer max_unpool
        N, C = int(ctx.choice([1, 2, 3])), int(ctx.choice([1, 2, 3, 8, 16]))
        k = [int(ctx.choice([1, 2, 3])) for _ in range(nsp)]
        st = [int(ctx.choice([1, 2, 3])) if ctx.coin(0.5) else k[i] for i in range(nsp)]
        pad = [int(ctx.rng.integers(0, k[i] // 2 + 1)) for i in range(nsp)]
        osp = [int(ctx.choice([1, 2, 3, 4, 5, 7, 8, 16, 17])) if nsp < 3 else int(ctx.choice([1, 2, 3, 5])) for _ in range(nsp)]
        # every output plane must have room for one distinct position per input element (duplicate
        # indices make the surviving write unspecified)
        for i in range(nsp):
            if (osp[i] - 1) * st[i] - 2 * pad[i] + k[i] < osp[i]:
                pad[i] = 0
        full = [(o - 1) * s - 2 * pp + kk for o, s, pp, kk in zip(osp, st, pad, k)]
        os_ = None
        if ctx.coin(0.3):
            # an explicit output size within the accepted range [default, default + stride)
            os_ = [f + int(ctx.rng.integers(0, s)) for f, s in zip(full, st)]
            full = os_
        plane = int(math.prod(full))
        nidx = int(math.prod(osp))
        shape = [N, C] + osp
        idx = np.empty((N, C, nidx), np.int64)
        for a in range(N):
            for b in range(C):
                idx[a, b] = ctx.rng.choice(plane, nidx, replace=False)
        unique = True
        idx = idx.reshape(shape)
        v = _v(ctx, shape, d, kind="normal")
        base, ops = G.layout_for(ctx, tuple(shape), ("contig", "transpose", "slice"))
        if ops:
            vb = np.zeros(base, dtype=v.dtype)
            from .backends import np_view
            np_view(vb, ops)[...] = v        # writes through the view into the base buffer
            v = vb
        p = {"k": k, "st": st, "pad": pad, "os": os_, "unique": unique}
        return _case(f"max_unpool{nsp}d", d, {"v": v, "i": idx}, p, {"v": ops}, dtypes={"i": "int64"})
    return g


# ----------------------------------------------------------------------------- grid_sample backward

def _safe_coords(ctx, n, size, d, ac):
    """Normalised grid values in about [-1.2, 1.2] whose unnormalised source coordinate (after
    rounding to d) is at least 2^-6 away from every integer and half-integer."""
    out = np.empty(n)
    for i in range(n):
        for _ in range(64):
            v = float(D.round_to(np.array([ctx.rng.uniform(-1.2, 1.2)]), d)[0])
            c = ((v + 1) / 2) * (size - 1) if ac else ((v + 1) * size - 1) / 2
            fr = (c * 2) - math.floor(c * 2)
            if min(fr, 1 - fr) * 0.5 >= 2.0 ** -6:
                break
        out[i] = v
    return out


def grid_bwd_gen(ctx):
    d = _fdt(ctx)
    three = ctx.coin(0.3)
    nsp = 3 if three else 2
    mode = str(ctx.choice(["bilinear", "nearest"] + ([] if three else ["bicubic"])))
    pad = str(ctx.choice(["zeros", "border", "reflection"]))
    ac = bool(ctx.coin(0.5))
    N, C = int(ctx.choice([1, 2])), int(ctx.choice([1, 2, 3, 5]))
    sp = [int(ctx.choice([2, 3, 4, 5, 8, 13] if not three else [2, 3, 4, 5])) for _ in range(nsp)]
    osp = [int(ctx.choice([1, 2, 3, 5, 8] if not three else [1, 2, 3])) for _ in range(nsp)]
    base, ops = _cl(ctx, [N, C] + sp)
    x = _v(ctx, base, d, kind="normal")
    gshape = [N] + osp + [nsp]
    gr = np.empty(gshape)
    for j in range(nsp):
        # grid[..., 0] indexes the last spatial dim (W), grid[..., 1] H, grid[..., 2] D
        size = sp[nsp - 1 - j]
        gr[..., j] = _safe_coords(ctx, int(math.prod(gshape[:-1])), size, d, ac).reshape(gshape[:-1])
    gv, gops = _gin(ctx, [N, C] + osp, d)
    p = {"mode": mode, "pad": pad, "ac": ac}
    return _case("grad_grid_sample", d, {"x": x, "gr": D.round_to(gr, d), "g": gv}, p, {"x": ops, "g": gops})


def _grid_extra(holder):
    def extra(xv, r, case, i, d):
        x = np.abs(np.nan_to_num(np.asarray(xv["x"], np.float64)))
        g = np.abs(np.nan_to_num(np.asarray(xv["g"], np.float64)))
        sp = x.shape[2:]
        S = max(sp)
        taps = (16 if case.params["mode"] == "bicubic" else 2 ** len(sp))
        u = _uacc(d)
        if i == 0:
            # dx: sum of g * weight over the output points mapping to each input point; the weights
            # come from float32 coordinates (error ~ 8 u32 S per weight)
            xa = dict(xv)
            xa["g"] = g
            try:
                A = np.abs(cpu_eval(holder["spec"].call, xa, case.params, case)[0])
            except Exception:
                A = np.full(np.shape(r), float(g.sum()))
            if case.params["mode"] == "bicubic":
                A = A * 4 + 2 * float(g.max(initial=0.0))
            n_out = int(np.prod(g.shape[2:])) if g.ndim > 2 else 1
            return (64 * (taps + 8) * u + 64 * U32 * S) * A + 16 * U32 * S * taps * n_out * float(g.max(initial=0.0))
        # dgrid: sum over C of g * (difference of x at the taps) * size / 2
        gm = g.sum(axis=1).max(initial=0.0) if g.ndim > 1 else float(g.max(initial=0.0))
        return (64 * (taps + 8) * u + 64 * U32 * S) * 4 * float(gm) * float(x.max(initial=0.0)) * S * \
            (4 if case.params["mode"] == "bicubic" else 1)
    return extra


# ----------------------------------------------------------------------------- embedding_bag psw

def ebag_psw_gen(ctx):
    d = _fdt(ctx)
    V = int(ctx.choice([2, 5, 17, 300]))
    D_ = int(ctx.choice([1, 3, 8, 65, 257]))
    n = int(ctx.choice([1, 4, 9, 40, 300]))
    nb = int(ctx.choice([1, 2, 3, 7]))
    idx = ctx.rng.integers(0, V, n).astype(np.int64)
    offs = np.concatenate([[0], np.sort(ctx.rng.integers(0, n + 1, nb - 1))]).astype(np.int64)
    ilo = bool(ctx.coin(0.3))
    if ilo:
        offs = np.concatenate([offs, [n]]).astype(np.int64)
    w = _v(ctx, (V, D_), d, kind="normal")
    s = _v(ctx, (n,), d, kind="normal")
    gv, gops = _gin(ctx, [nb, D_], d)
    pad = None if ctx.coin(0.7) else int(ctx.choice([0, V - 1]))
    return _case("grad_embedding_bag_psw", d, {"i": idx, "o": offs, "w": w, "s": s, "g": gv},
                 {"ilo": ilo, "pad": pad}, {"g": gops}, dtypes={"i": "int64", "o": "int64"})


# ----------------------------------------------------------------------------- sort on other dtypes

SORT_DT = ("float16", "bfloat16", "int8", "int16", "int32", "int64", "uint8", "bool", "float32")
SORT_N = [1, 2, 3, 31, 32, 33, 1023, 1024, 1025, 2047, 2048, 2049, 4095, 4096, 4097, 8192, 8193, 16385, 32769, 65537]


def _sort_vals(ctx, n, d):
    k = ctx.choice(["generic", "ties", "ties", "special"])
    if d == "bool":
        return ctx.rng.random(n) < float(ctx.choice([0.5, 0.05, 0.95]))
    if d in FL:
        if k == "ties":
            v = ctx.rng.integers(-3, 4, n).astype(float)
            v[ctx.rng.random(n) < 0.2] = -0.0 if ctx.coin(0.5) else 0.0
        elif k == "special":
            v = G.float_values(ctx, n, d, p_special=0.1)
        else:
            v = G.float_values(ctx, n, d, p_special=0.0)
        return D.round_to(v, d)
    if k == "ties":
        info = np.iinfo(np.dtype(d))
        pool = np.array([info.min, info.max, 0, 1, -1 if info.min < 0 else 2, 7], dtype=np.dtype(d))
        return ctx.rng.choice(pool, n)
    return G.int_values(ctx, n, d)


def sort_dt_gen(name):
    def g(ctx):
        d = ctx.choice([t for t in SORT_DT if not (name == "topk_dt" and t == "bool")])   # CPU topk: no bool
        nd = int(ctx.choice([1, 1, 2, 2, 3]))
        ax = int(ctx.rng.integers(nd))
        shape = [int(ctx.choice([1, 2, 3, 5, 8, 33])) for _ in range(nd)]
        shape[ax] = int(ctx.choice(SORT_N))
        while math.prod(shape) > (1 << 20):
            j = int(np.argmax([s if i != ax else 0 for i, s in enumerate(shape)]))
            if shape[j] == 1:
                break
            shape[j] = max(1, shape[j] // 2)
        base, ops = G.layout_for(ctx, tuple(shape), ("contig", "transpose", "slice"))
        x = np.asarray(_sort_vals(ctx, int(math.prod(base)), d)).reshape(base)
        p = {"axis": ax if ctx.coin(0.6) else ax - nd, "descending": bool(ctx.coin(0.4)),
             "stable": bool(ctx.coin(0.6))}
        if name == "topk_dt":
            n = shape[ax]
            p["k"] = max(1, min(n, int(ctx.choice([1, 2, n // 2, n, 16, 17, 1024, 2049]))))
            p["largest"] = bool(ctx.coin(0.7))
        return Case(name, "torch", d, {"x": x}, views={"x": ops} if ops else {}, params=p, tag=name)
    return g


def _as_op(check, op):
    def c(got, variants, case):
        return check(got, variants, dataclasses.replace(case, op=op))
    return c


def _ref_as_op(ref, op):
    def r(x, p, case):
        return ref(x, p, dataclasses.replace(case, op=op))
    return r


# ----------------------------------------------------------------------------- comparisons / logical

CMP = {
    "eq": ("torch.eq", np.equal, ALL_DT),
    "ne": ("torch.ne", np.not_equal, ALL_DT),
    "lt": ("torch.lt", np.less, ORD_DT),
    "le": ("torch.le", np.less_equal, ORD_DT),
    "gt": ("torch.gt", np.greater, ORD_DT),
    "ge": ("torch.ge", np.greater_equal, ORD_DT),
    "logical_and": ("torch.logical_and", None, ALL_DT),
    "logical_or": ("torch.logical_or", None, ALL_DT),
    "logical_xor": ("torch.logical_xor", None, ALL_DT),
    "gcd": ("torch.gcd", None, ("int8", "int16", "int32", "int64", "uint8")),
    "lcm": ("torch.lcm", None, ("int8", "int16", "int32", "int64", "uint8")),
}


def _pool_vals(ctx, n, d, op):
    """Tie-heavy values (half of the pairs compare equal) with the dtype's extremes and specials."""
    if d == "bool":
        return ctx.rng.random(n) < 0.5
    if d == "complex64":
        re = ctx.rng.choice([0.0, -0.0, 1.0, -1.0, 2.5, np.nan, np.inf], n)
        im = ctx.rng.choice([0.0, 1.0, -1.0, 0.5], n)
        return (re + 1j * im).astype(np.complex64)
    if d in FL:
        pool = [0.0, -0.0, 1.0, -1.0, 0.5, 2.0, -3.0, D.max_finite(d), -D.max_finite(d), D.min_normal(d),
                np.nan, np.inf, -np.inf, D.min_subnormal(d)]
        v = np.where(ctx.rng.random(n) < 0.6, ctx.rng.choice(pool, n), ctx.rng.standard_normal(n))
        return D.round_to(v, d)
    info = np.iinfo(np.dtype(d))
    if op in ("gcd", "lcm"):
        bits = np.dtype(d).itemsize * 8
        lim = (1 << (bits // 2 - 1)) - 1 if op == "lcm" else min(info.max, 1 << 20)
        lo = 0 if info.min == 0 else -lim
        v = ctx.rng.integers(lo, lim + 1, n)
        v[ctx.rng.random(n) < 0.15] = 0
        return v.astype(np.dtype(d))
    pool = np.array([info.min, info.max, 0, 1, info.max - 1, info.min + 1 if info.min < 0 else 2, 3],
                    dtype=np.dtype(d))
    v = G.int_values(ctx, n, d)
    m = ctx.rng.random(n) < 0.5
    v[m] = ctx.rng.choice(pool, int(m.sum()))
    return v


def cmp_gen(name):
    _, _, dts = CMP[name]

    def g(ctx):
        d = ctx.choice(list(dts))
        shape = ctx.shape(int(ctx.choice([0, 1, 2, 2, 3, 4, 5])) or 1, cap=1 << 18, allow_zero=True)
        xb, xo = G.layout_for(ctx, shape, ("contig", "transpose", "slice", "broadcast"))
        x = _pool_vals(ctx, int(math.prod(xb)), d, name).reshape(xb)
        p = {"s": None}
        ins = {"x": x}
        views = {"x": xo}
        if ctx.coin(0.25) and d not in ("complex64",) and name in ("eq", "ne", "lt", "le", "gt", "ge"):
            # tensor-scalar: a value of the tensor's dtype (exactly representable, in range)
            sv = np.asarray(_pool_vals(ctx, 1, d, name)).reshape(-1)[0]
            if d in FL:
                sv = float(sv)
                if math.isnan(sv) and ctx.coin(0.5):
                    sv = 0.5
                if d in ("float32", "bfloat16") and 0 < abs(sv) < D.min_normal(d):
                    # a subnormal Python scalar is flushed to 0 by the GPU (no flushed-input
                    # variant exists for params): use the smallest normal instead
                    sv = math.copysign(D.min_normal(d), sv)
            elif d == "bool":
                sv = bool(sv)
            else:
                sv = int(sv)
                if d == "uint64":
                    sv = min(sv, (1 << 63) - 1)
            p["s"] = sv
        else:
            ys = shape if ctx.coin(0.5) else bcast_shape(ctx, shape)
            yb, yo = G.layout_for(ctx, ys, ("contig", "transpose", "slice"))
            y = _pool_vals(ctx, int(math.prod(yb)), d, name).reshape(yb)
            # copy part of x into y so that many pairs are equal
            if not xo and not yo and y.shape == x.shape and x.size:
                m = ctx.rng.random(x.shape) < 0.5
                y = np.where(m, x, y).astype(x.dtype)
            ins["y"] = y
            views["y"] = yo
        return Case(name, "torch", d, ins, views={k: v for k, v in views.items() if v}, params=p, tag="cmp")
    return g


def cmp_ref(name):
    _, f, _ = CMP[name]

    def r(x, p, case):
        a = x["x"]
        d = case.dtype
        b = x["y"] if p.get("s") is None else np_scalar(p["s"], d)
        if name.startswith("logical_"):
            fa, fb = a != 0, np.asarray(b) != 0
            op = {"logical_and": np.logical_and, "logical_or": np.logical_or, "logical_xor": np.logical_xor}[name]
            return [op(fa, fb)]
        if name in ("gcd", "lcm"):
            ao = np.asarray(a).astype(object)
            bo = np.broadcast_to(np.asarray(b), np.broadcast_shapes(np.shape(a), np.shape(b))).astype(object)
            ao = np.broadcast_to(ao, bo.shape)
            g_ = np.vectorize(math.gcd, otypes=[object])(ao, bo) if ao.size else np.zeros(bo.shape, object)
            if name == "gcd":
                res = g_
            else:
                res = np.where(g_ == 0, 0, np.abs(ao * bo) // np.where(g_ == 0, 1, g_)) if ao.size else g_
            return [D.int_wrap(np.asarray(res, dtype=object), d)]
        return [f(a, b)]
    return r


def cat_gen(ctx):
    d = ctx.choice(list(ALL_DT))
    nd = int(ctx.choice([1, 2, 3, 4]))
    shape = list(ctx.shape(nd, pool=G.MED, cap=1 << 16))
    dim = int(ctx.rng.integers(nd))
    k = 3
    ins, views = {}, {}
    stack = ctx.coin(0.25)
    for j in range(k):
        s = list(shape)
        if not stack:
            s[dim] = int(ctx.choice([0, 1, 2, 3, 17, 64])) if ctx.coin(0.6) else shape[dim]
        b, o = G.layout_for(ctx, tuple(s), ("contig", "transpose", "slice", "broadcast"))
        ins[f"t{j}"] = np.asarray(_pool_vals(ctx, int(math.prod(b)), d, "eq")).reshape(b)
        views[f"t{j}"] = o
    p = {"dim": dim if ctx.coin(0.6) else dim - nd, "k": k, "stack": stack}
    return Case("cat", "torch", d, ins, views={a: v for a, v in views.items() if v}, params=p, tag="cat")


def cat_ref(x, p, case):
    ts = [x[f"t{j}"] for j in range(p["k"])]
    if p["stack"]:
        return [np.stack(ts, axis=p["dim"])]
    return [np.concatenate(ts, axis=p["dim"])]


# ----------------------------------------------------------------------------- addcmul / addcdiv

def addc_gen(name):
    def g(ctx):
        ints = name == "addcmul" and ctx.coin(0.3)
        d = ctx.choice(["int32", "int64", "int16", "uint8", "int8"]) if ints else _fdt(ctx)
        shape = ctx.shape(int(ctx.choice([1, 2, 3, 4])), cap=1 << 18)
        ins, views = {}, {}
        for n in ("x", "y", "z"):
            s = shape if (n == "x" or ctx.coin(0.6)) else bcast_shape(ctx, shape)
            b, o = G.layout_for(ctx, s, ("contig", "transpose", "slice", "broadcast"))
            if ints:
                ins[n] = G.int_values(ctx, int(math.prod(b)), d).reshape(b)
            else:
                v = _v(ctx, b, d, kind="normal")
                if n == "z" and name == "addcdiv":
                    v = D.round_to(np.where(np.abs(v) < 0.25, 0.25 + np.abs(v), v), d)
                ins[n] = v
            views[n] = o
        val = int(ctx.choice([1, 2, -3, 0])) if ints else float(ctx.choice([1.0, 0.5, -2.0, 0.1, 3.0]))
        return Case(name, "torch", d, ins, views={k: v for k, v in views.items() if v}, params={"v": val}, tag=name)
    return g


def _addc_extra(xv, r, case, i, d):
    """'lin' evaluates on |inputs| but keeps the scalar `value` (which may be negative): bound
    with |x| + |value| |y z| (or |y / z|) instead."""
    x, y, z = (np.abs(np.nan_to_num(np.asarray(xv[n], np.float64))) for n in ("x", "y", "z"))
    t = y * z if case.op == "addcmul" else y / np.maximum(z, 1e-30)
    return 2 * 11 * _uacc(d) * (x + abs(case.params["v"]) * t)


def addcmul_int_ref(x, p, case):
    a, b, c = (np.asarray(x[n]).astype(object) for n in ("x", "y", "z"))
    return [D.int_wrap(np.asarray(a + p["v"] * b * c, dtype=object), case.dtype)]


# ----------------------------------------------------------------------------- build

def build():
    for nm, (expr, _pg, kinks, _rng, mode) in ACTS.items():
        code = f"torch.autograd.grad({expr.replace('X', '(xg := x.detach().requires_grad_())')}, xg, g)[0]"
        if mode == "lin":
            gspec("grad_" + nm, "grad_act2", act_gen(nm), code, mode="lin", K=1, c=2.0, weight=0.5,
                  note="inputs on the kinks: the CPU convention for the derivative there is the reference")
        else:
            gspec("grad_" + nm, "grad_act2", act_gen(nm), code, mode="pert", weight=0.5, extra=_act_extra(nm))
    gspec("grad_glu", "grad_act2", glu_gen,
          "torch.autograd.grad(F.glu((xg := x.detach().requires_grad_()), p['dim']), xg, g)[0]", mode="pert", weight=0.4,
          extra=_glu_extra)
    gspec("grad_prelu", "grad_act2", prelu_gen,
          "(lambda xg, wg, g: torch.autograd.grad(F.prelu(xg, wg), (xg, wg), g))"
          "(x.detach().requires_grad_(), w.detach().requires_grad_(), g)",
          # dx is one product per element; dw sums x g over every element of its channel
          mode="lin", K=lambda c: (1, int(np.prod(c.logical("x").shape)) // max(1, c.logical("x").shape[1]) + 1), c=2.0,
          extra=_prelu_extra, weight=0.5, note="outputs: dx, dw")

    gspec("grad_pad", "grad_misc", pad_bwd_gen,
          "torch.autograd.grad(F.pad((xg := x.detach().requires_grad_()), p['pad'], mode=p['mode']), xg, g)[0]",
          K=_pad_K, weight=1.0)
    gspec("grad_unfold", "grad_misc", unfold_bwd_gen,
          "torch.autograd.grad((xg := x.detach().requires_grad_()).unfold(p['dim'], p['size'], p['step']), xg, g)[0]",
          K=lambda c: c.params["size"] // max(1, c.params["step"]) + 2, weight=0.7)
    gspec("grad_embedding_bag_psw", "grad_misc", ebag_psw_gen,
          "torch.autograd.grad(F.embedding_bag(i, w, o, mode='sum', per_sample_weights=(sg := s.detach().requires_grad_()), "
          "include_last_offset=p['ilo'], padding_idx=p['pad']), sg, g)[0]",
          K=lambda c: c.logical("w").shape[1], c=2.0, weight=0.5)
    holder = {}
    code = ("(lambda xg, gg, g, p: torch.autograd.grad(F.grid_sample(xg, gg, mode=p['mode'], padding_mode=p['pad'], "
            "align_corners=p['ac']), (xg, gg), g))(x.detach().requires_grad_(), gr.detach().requires_grad_(), g, p)")
    s = gspec("grad_grid_sample", "grad_misc", grid_bwd_gen, code, K=1, extra=_grid_extra(holder), weight=1.2,
              note="outputs: dx, dgrid")
    holder["spec"] = s

    for nsp in (1, 2, 3):
        tspec(f"max_unpool{nsp}d", "unpool", unpool_gen(nsp),
              f"F.max_unpool{nsp}d(v, i, p['k'], p['st'], p['pad'], output_size=p['os'])", mode="exact",
              dtypes=FL, weight=0.5)

    for nm, ref, chk, op in (("sort_dt", sort_ref, sort_check, "sort"), ("argsort_dt", argsort_ref, sort_check, "argsort"),
                             ("topk_dt", topk_ref, topk_check, "topk")):
        code = {"sort_dt": "tuple(torch.sort(x, dim=p['axis'], descending=p['descending'], stable=p['stable']))",
                "argsort_dt": "torch.argsort(x, dim=p['axis'], descending=p['descending'], stable=p['stable'])",
                "topk_dt": "tuple(torch.topk(x, p['k'], dim=p['axis'], largest=p['largest'], sorted=True))"}[nm]
        register(OpSpec(nm, "torch", "sort", sort_dt_gen(nm), mkcall("torch", code), _ref_as_op(ref, op),
                        _as_op(chk, op), code=code, dtypes=SORT_DT, weight=1.0, category="incorrect algorithm",
                        tie_documented=True))

    for nm, (fn, _f, dts) in CMP.items():
        code = f"{fn}(x, y) if p['s'] is None else {fn}(x, p['s'])"
        register(OpSpec("t_" + nm, "torch", "cmp", cmp_gen(nm), mkcall("torch", code), cmp_ref(nm),
                        exact_check(), code=code, dtypes=dts, weight=0.4, category="incorrect algorithm"))
    code = "(torch.stack if p['stack'] else torch.cat)([t0, t1, t2], p['dim'])"
    register(OpSpec("cat", "torch", "cmp", cat_gen, mkcall("torch", code), cat_ref, exact_any, code=code,
                    dtypes=ALL_DT, weight=0.6, category="incorrect algorithm"))

    for nm in ("addcmul", "addcdiv"):
        code = f"torch.{nm}(x, y, z, value=p['v'])"
        holder = {}
        call = mkcall("torch", code)
        fcheck = make_check(holder, "lin", K=3, c=2.0, extra=_addc_extra)
        exact = exact_check()

        def chk(got, variants, case, fcheck=fcheck, exact=exact):
            return fcheck(got, variants, case) if case.dtype in FL else exact(got, variants, case)

        def ref(x, p, case, call=call):
            if case.dtype in FL:
                return cpu_eval(call, x, p, case)
            return addcmul_int_ref(x, p, case)
        s = OpSpec(nm, "torch", "ternary", addc_gen(nm), call, ref, chk, code=code, weight=0.4,
                   dtypes=FL + (("int32", "int64", "int16", "uint8", "int8") if nm == "addcmul" else ()))
        holder["spec"] = s
        register(s)

