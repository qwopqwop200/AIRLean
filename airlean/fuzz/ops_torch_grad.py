"""PyTorch MPS backward (autograd) families.

Each op runs a forward expression and `torch.autograd.grad` inside one repro expression, with
the incoming gradient `g` as an ordinary (possibly non-contiguous / broadcast) input. Outputs
are input gradients and, where useful, forward outputs read *after* the backward. A forward
output that changes during the backward is then visible (see
AIRLean-bugs/torch-max_pool2d-backward-restrides-saved-indices).

Reference: the same expression on torch's CPU backend with float64 copies of the inputs, with
gradients enabled. Accepted alternatives, as in ops_torch_extra: the reference with flushed
subnormal inputs, and the CPU backend in the input dtype. Error models (u = unit roundoff of the
accumulation dtype):

  lin   input gradients that are sums of K products (pooling, embedding, conv):
        B = c (K+8) u L + 8 ulp(ref), L = the same gradient evaluated on |inputs|. Max-pooling
        and embedding_bag 'max' inputs are distinct positive values, so |x| = x keeps the
        argmax and there are no ties; max-pooling geometries with an all-padding window
        (output -inf, unspecified index) are not generated.
  interp  upsampling backward with signed weights computed from float32 coordinates: lin plus
        2 (32 u + 8 u32 (n_in + n_out)) K max|g|.
  ctc   perturbation bound of ops_torch_extra ('pert') plus 32 (T + 2S + 8) u32 for the
        float32 log-space alpha / beta recursions.

Index outputs (max-pool indices) are compared exactly: the values are distinct, so the argmax is
unique.
"""
from __future__ import annotations

import math

import numpy as np

from . import dtypes as D
from . import gen as G
from .core import OpSpec
from .opbase import mkcall, register
from .ops_torch_extra import FL, U32, _case, _cl, _fdt, _pool_geom, _ref, _uacc, _vals, make_check

MAX_DISTINCT = 12000


def gspec(name, family, gen, code, mode="lin", K=None, c=1.0, extra=None, dtypes=FL, weight=1.0, note=""):
    """tspec for gradient expressions: the call runs with autograd enabled (the CPU reference
    helpers of ops_torch_extra run under torch.no_grad)."""
    holder = {}
    base = mkcall("torch", code)

    def call(L, a, p, dev, out=None):
        with L.enable_grad():
            return base(L, a, p, dev)
    spec = OpSpec(name, "torch", family, gen, call, _ref(call), make_check(holder, mode, K, c, extra=extra),
                  code=code, dtypes=dtypes, weight=weight, note=note)
    holder["spec"] = spec
    register(spec)
    return spec


# ----------------------------------------------------------------------------- value helpers

def _distinct_pos(ctx, n, d):
    """n distinct positive normal values exactly representable in d (float64 array)."""
    rng = ctx.rng
    if d == "float16":
        lo, hi = 0x1400, 0x6400                     # 2^-10 .. 2^10
        bits = rng.choice(np.arange(lo, hi, dtype=np.uint16), n, replace=False)
        return bits.view(np.float16).astype(np.float64)
    if d == "bfloat16":
        lo, hi = 0x2180, 0x5d80                     # 2^-60 .. 2^60
        bits = rng.choice(np.arange(lo, hi, dtype=np.uint32), n, replace=False)
        return (bits << 16).astype(np.uint32).view(np.float32).astype(np.float64)
    lo, hi = 0x3a800000, 0x44800000                 # 2^-10 .. 2^10
    out = np.unique(rng.integers(lo, hi, 2 * n + 16, dtype=np.uint32))
    while out.size < n:
        out = np.unique(np.concatenate([out, rng.integers(lo, hi, n, dtype=np.uint32)]))
    out = rng.permutation(out)[:n]
    return out.astype(np.uint32).view(np.float32).astype(np.float64)


def _gin(ctx, shape, d, allow=("contig", "transpose", "slice", "broadcast"), **kw):
    """Incoming gradient: normal values in any layout."""
    base, ops = G.layout_for(ctx, tuple(shape), allow)
    return _v(ctx, base, d, kind=kw.pop("kind", "normal"), **kw), ops


def _v(ctx, shape, d, kind="normal", **kw):
    """Finite values only: inf / NaN inputs make gradients order-dependent (inf - inf, 0 * inf)."""
    kw.setdefault("p_special", 0.0)
    return _vals(ctx, shape, d, kind=kind, **kw)


def _out_len(n, k, st, pad, dil, ceil):
    eff = dil * (k - 1) + 1
    o = (n + 2 * pad - eff + ((st - 1) if ceil else 0)) // st + 1
    if ceil and (o - 1) * st >= n + pad:
        o -= 1
    return o


def _empty_window(sp, p):
    """Some window has no in-bounds tap (output -inf, index and gradient target unspecified)."""
    for n, k, st, pad, dil, o in zip(sp, p["k"], p["st"], p["pad"], p.get("dil", [1] * len(sp)), _pool_out(sp, p)):
        for j in range(o):
            if all(not (0 <= j * st - pad + t * dil < n) for t in range(k)):
                return True
    return False


def _pool_out(sp, p):
    return [_out_len(n, k, s, pd, dl, p["ceil"]) for n, k, s, pd, dl in
            zip(sp, p["k"], p["st"], p["pad"], p.get("dil", [1] * len(sp)))]


# ----------------------------------------------------------------------------- pooling

def max_pool_gen(name, nsp):
    def g(ctx):
        d = _fdt(ctx)
        for _ in range(50):
            N, C = int(ctx.choice([1, 2, 3])), int(ctx.choice([1, 2, 3, 4, 8, 16]))
            sp, k, st, dil, pad = _pool_geom(ctx, nsp, "max")
            p = {"k": k, "st": st, "pad": pad, "dil": dil, "ceil": bool(ctx.coin(0.4))}
            if N * C * math.prod(sp) * 3 <= MAX_DISTINCT and not _empty_window(sp, p):
                break
        else:
            N, C, sp = 1, 2, [5] * nsp
            p = {"k": [2] * nsp, "st": [2] * nsp, "pad": [0] * nsp, "dil": [1] * nsp, "ceil": False}
        shape = [N, C] + sp
        base, ops = _cl(ctx, shape)
        x = _distinct_pos(ctx, int(math.prod(base)), d).reshape(base)
        out = [N, C] + _pool_out(sp, p)
        gv, gops = _gin(ctx, out, d)
        return _case(name, d, {"x": x, "g": gv}, p, {"x": ops, "g": gops})
    return g


def avg_pool_gen(name, nsp, adaptive=False):
    def g(ctx):
        d = _fdt(ctx)
        N, C = int(ctx.choice([1, 2, 3])), int(ctx.choice([1, 2, 3, 4, 8, 17]))
        if adaptive:
            sp = [int(ctx.choice([1, 2, 3, 4, 6, 8, 12, 16, 17])) for _ in range(nsp)]
            osz = []
            for s in sp:
                # 2.15 supports only output sizes dividing the input (no mixed up/down sampling)
                divs = [v for v in range(1, s + 1) if s % v == 0]
                osz.append(int(ctx.choice(divs)))
            p = {"o": osz}
            out = [N, C] + osz
        else:
            sp, k, st, dil, pad = _pool_geom(ctx, nsp, "avg")
            sp = [max(s, kk) for s, kk in zip(sp, k)]          # avg_pool3d needs input >= kernel
            p = {"k": k, "st": st, "pad": pad, "ceil": bool(ctx.coin(0.4)), "cip": bool(ctx.coin(0.5)),
                 "div": int(ctx.choice([1, 3, 7])) if (nsp > 1 and ctx.coin(0.2)) else None}
            out = [N, C] + _pool_out(sp, p)
        # channels-last / transposed inputs: pytorch/pytorch#175190 (wrong values, and an
        # MPSNDArray assertion that aborts the process in some configurations) -> not generated
        base, ops = G.layout_for(ctx, tuple([N, C] + sp), ("contig", "slice"))
        x = _v(ctx, base, d, kind="normal")
        gv, gops = _gin(ctx, out, d)
        return _case(name, d, {"x": x, "g": gv}, p, {"x": ops, "g": gops})
    return g


# ----------------------------------------------------------------------------- upsampling

INTERP_MODES = {1: ("nearest", "nearest-exact", "linear", "area"),
                2: ("nearest", "nearest-exact", "bilinear", "bicubic", "area"),
                3: ("nearest", "nearest-exact", "trilinear")}


def interp_gen(ctx):
    d = _fdt(ctx)
    nsp = int(ctx.choice([1, 2, 2, 3]))
    mode = str(ctx.choice(list(INTERP_MODES[nsp])))
    N, C = int(ctx.choice([1, 2])), int(ctx.choice([1, 2, 3, 5, 16]))
    sp, osz = [], []
    for _ in range(nsp):
        s = int(ctx.choice([1, 2, 3, 4, 5, 7, 8, 13, 16] if nsp < 3 else [1, 2, 3, 4, 5, 8]))
        if mode in ("nearest", "nearest-exact"):
            # power-of-two ratios: the float32 source coordinate is exact on every backend
            kf = int(ctx.choice([1, 2, 4]))
            o = s * kf if (ctx.coin(0.6) or s % kf) else s // kf
        elif mode == "area":
            divs = [v for v in range(1, s + 1) if s % v == 0]
            o = int(ctx.choice(divs))
        else:
            o = int(ctx.choice([1, 2, 3, 5, 7, 9, 16, 2 * s, 2 * s + 1, max(1, s - 1), s]))
        sp.append(s)
        osz.append(max(1, o))
    aa = bool(mode in ("bilinear", "bicubic") and ctx.coin(0.3))
    ac = bool(ctx.coin(0.5)) if mode in ("linear", "bilinear", "bicubic", "trilinear") else None
    shape = [N, C] + sp
    if mode == "area":
        base, ops = G.layout_for(ctx, tuple(shape), ("contig", "slice"))   # area = adaptive_avg_pool: #175190
    else:
        base, ops = _cl(ctx, shape)
    x = _v(ctx, base, d, kind="normal")
    gv, gops = _gin(ctx, [N, C] + osz, d)
    return _case("grad_interpolate", d, {"x": x, "g": gv}, {"size": osz, "mode": mode, "ac": ac, "aa": aa},
                 {"x": ops, "g": gops})


def _interp_K(case):
    p = case.params
    sp = case.logical("x").shape[2:]
    supp = {"nearest": 1, "nearest-exact": 1, "area": 1, "linear": 2, "bilinear": 2, "trilinear": 2, "bicubic": 4}[p["mode"]]
    K = 1
    for n_in, n_out in zip(sp, p["size"]):
        kd = (math.ceil(n_out / n_in) + 2) * supp
        if p.get("aa") or p["mode"] == "area":
            kd *= math.ceil(n_in / n_out) + 1
        K *= kd
    return K


def _interp_extra(xv, r, case, i, d):
    gmax = float(np.max(np.abs(np.nan_to_num(np.asarray(xv["g"], np.float64))), initial=0.0))
    sp = case.logical("x").shape[2:]
    rel = 32 * _uacc(d) + 8 * U32 * (sum(sp) + sum(case.params["size"]))
    return 2.0 * rel * _interp_K(case) * gmax


# ----------------------------------------------------------------------------- embedding

def embedding_gen(ctx):
    d = _fdt(ctx)
    V = int(ctx.choice([1, 2, 5, 17, 64, 1000]))
    D_ = int(ctx.choice([1, 2, 3, 8, 64, 129]))
    ishape = [int(ctx.choice([1, 3, 7, 64, 600]))] if ctx.coin(0.6) else [int(ctx.choice([2, 3])), int(ctx.choice([1, 5, 33]))]
    hi = V if ctx.coin(0.6) else min(V, int(ctx.choice([1, 2, 3])))      # heavy duplicates
    ib, iops = G.layout_for(ctx, tuple(ishape), ("contig", "transpose", "slice"))
    idx = ctx.rng.integers(0, hi, int(math.prod(ib))).reshape(ib).astype(np.int64)
    w = _v(ctx, (V, D_), d, kind="normal")
    gv, gops = _gin(ctx, ishape + [D_], d)
    pad = None if ctx.coin(0.6) else int(ctx.choice([0, V - 1, -1]))
    p = {"pad": pad, "sgf": bool(ctx.coin(0.4))}
    return _case("grad_embedding", d, {"i": idx, "w": w, "g": gv}, p, {"i": iops, "g": gops}, dtypes={"i": "int64"})


def embedding_bag_gen(ctx):
    d = _fdt(ctx)
    mode = str(ctx.choice(["sum", "mean", "max"]))
    V = int(ctx.choice([2, 5, 17, 300]))
    D_ = int(ctx.choice([1, 3, 8, 65]))
    if mode == "max":
        D_ = min(D_, MAX_DISTINCT // V)          # distinct values available in bfloat16
    n = int(ctx.choice([1, 4, 9, 40, 300]))
    nb = int(ctx.choice([1, 2, 3, 7]))
    idx = ctx.rng.integers(0, V if ctx.coin(0.7) else min(V, 3), n).astype(np.int64)
    offs = np.concatenate([[0], np.sort(ctx.rng.integers(0, n + 1, nb - 1))]).astype(np.int64)
    ilo = bool(ctx.coin(0.3))
    if ilo:
        offs = np.concatenate([offs, [n]]).astype(np.int64)
    w = (_distinct_pos(ctx, V * D_, d) if mode == "max" else _v(ctx, (V * D_,), d, kind="normal")).reshape(V, D_)
    psw = mode == "sum" and ctx.coin(0.4)
    s = _v(ctx, (n,), d, kind="normal")
    gv, gops = _gin(ctx, [nb, D_], d)
    pad = None if ctx.coin(0.7) else int(ctx.choice([0, V - 1]))
    p = {"mode": mode, "psw": psw, "ilo": ilo, "pad": pad}
    return _case("grad_embedding_bag", d, {"i": idx, "o": offs, "w": w, "s": s, "g": gv}, p, {"g": gops},
                 dtypes={"i": "int64", "o": "int64"})


def _max_count(name="i"):
    def K(case):
        a = np.asarray(case.logical(name)).reshape(-1)
        return int(np.bincount(a - a.min()).max()) if a.size else 1
    return K


# ----------------------------------------------------------------------------- conv

def conv_gen(nsp):
    def g(ctx):
        big = nsp == 1 and ctx.coin(0.1)
        d = "float32" if big else _fdt(ctx)
        if big:
            # batch >= 2^16 (pytorch/pytorch#193577); positive data so that the bound is
            # relative to the value (no cancellation)
            N, G_, cin, cout = 65536 + int(ctx.choice([1, 4000, 40000])), 1, 1, int(ctx.choice([1, 2]))
            sp, k, st, pad, dil = [int(ctx.choice([3, 5, 8]))], [3], [1], [0], [1]
        else:
            N, G_ = int(ctx.choice([1, 2, 3])), int(ctx.choice([1, 1, 2, 4]))
            cin, cout = G_ * int(ctx.choice([1, 2, 3])), G_ * int(ctx.choice([1, 2, 5]))
            sp = [int(ctx.choice([1, 3, 5, 8, 13])) for _ in range(nsp)]
            k = [int(ctx.choice([1, 2, 3])) for _ in range(nsp)]
            st = [int(ctx.choice([1, 1, 2, 3])) for _ in range(nsp)]
            dil = [int(ctx.choice([1, 1, 2])) for _ in range(nsp)]
            pad = [int(ctx.choice([0, 0, 1, 2])) for _ in range(nsp)]
            for i in range(nsp):
                eff = dil[i] * (k[i] - 1) + 1
                if sp[i] + 2 * pad[i] < eff:
                    sp[i] = eff
        p = {"G": G_, "st": st, "pad": pad, "dil": dil}
        osz = [(s + 2 * pd - dl * (kk - 1) - 1) // ss + 1 for s, kk, ss, pd, dl in zip(sp, k, st, pad, dil)]
        kind = {"kind": "uniform", "lo": 0.5, "hi": 1.0} if big else {"kind": "normal"}
        if big:
            xb, xops = (N, cin) + tuple(sp), []
        else:
            xb, xops = _cl(ctx, [N, cin] + sp)
        x = _v(ctx, xb, d, **kind)
        w = _v(ctx, (cout, cin // G_) + tuple(k), d, kind="normal")
        b = _v(ctx, (cout,), d, kind="normal")
        if big:
            gv, gops = _v(ctx, (N, cout) + tuple(osz), d, **kind), []
        else:
            gv, gops = _gin(ctx, [N, cout] + osz, d)
        return _case(f"grad_conv{nsp}d", d, {"x": x, "w": w, "b": b, "g": gv}, p, {"x": xops, "g": gops},
                     tag=f"grad_conv{nsp}d" + ("_bigN" if big else ""))
    return g


def _conv_K(case):
    gsh = case.logical("g").shape
    wsh = case.logical("w").shape
    return max(gsh[0] * int(math.prod(gsh[2:])), (wsh[0] // case.params["G"]) * int(math.prod(wsh[2:])))


# ----------------------------------------------------------------------------- ctc

def ctc_gen(ctx):
    d = "float32"
    long = ctx.coin(0.15)
    if long:
        N, C = int(ctx.choice([1, 2])), int(ctx.choice([5, 8]))
        S = int(ctx.choice([300, 520, 700]))
    else:
        N, C = int(ctx.choice([1, 2, 3, 5])), int(ctx.choice([2, 3, 6, 20]))
        S = int(ctx.choice([1, 2, 4, 9, 30]))
    tgt = ctx.rng.integers(1, C, (N, S)).astype(np.int64)
    tl = ctx.rng.integers(max(0, S - 3), S + 1, N).astype(np.int64) if ctx.coin(0.6) else \
        ctx.rng.integers(0, S + 1, N).astype(np.int64)
    need = [int(l + np.sum(tgt[i, 1:l] == tgt[i, :max(l - 1, 0)])) for i, l in enumerate(tl)]
    T = max(need + [1]) + int(ctx.choice([0, 1, 5, 40]))
    il = np.array([int(ctx.rng.integers(nd, T + 1)) if nd > 0 else int(ctx.rng.integers(1, T + 1)) for nd in need], np.int64)
    il[int(ctx.rng.integers(N))] = T
    raw = ctx.rng.standard_normal((T, N, C)) * float(ctx.choice([1.0, 3.0]))
    lp = raw - np.log(np.exp(raw - raw.max(-1, keepdims=True)).sum(-1, keepdims=True)) - raw.max(-1, keepdims=True)
    base, ops = G.layout_for(ctx, (T, N, C), ("contig", "transpose", "slice"))
    if ops and ops[0][0] == "transpose":
        lp = np.transpose(lp, np.argsort(ops[0][1]))
    elif ops:
        lpb = ctx.rng.standard_normal(base) - 3.0
        lpb[tuple(slice(*s) for s in ops[0][1])] = lp
        lp = lpb
    lp = D.round_to(np.ascontiguousarray(lp), d)
    red = str(ctx.choice(["none", "sum", "mean"]))
    gv = _v(ctx, (N,) if red == "none" else (1,), d, kind="normal")
    p = {"red": red, "zi": bool(ctx.coin(0.3))}
    return _case("grad_ctc_loss", d, {"lp": lp, "t": tgt, "il": il, "tl": tl, "g": gv}, p, {"lp": ops},
                 dtypes={"t": "int64", "il": "int64", "tl": "int64"}, tag="grad_ctc_loss" + ("_long" if long else ""))


def _ctc_extra(xv, r, case, i, d):
    T = case.logical("lp").shape[0]
    S = case.logical("t").shape[-1]
    gmax = float(np.max(np.abs(np.asarray(xv["g"], np.float64)), initial=0.0))
    k = 32 * (T + 2 * S + 8) * U32
    if i == 0:
        return k * gmax
    return k * (1.0 + np.abs(np.nan_to_num(np.asarray(r, np.float64), posinf=0, neginf=0)))


# ----------------------------------------------------------------------------- softmax / norm / sdpa / matmul grad

def _softmax_grad_gen(name):
    def g(ctx):
        d = _fdt(ctx)
        nd = int(ctx.choice([1, 2, 3]))
        shape = tuple(int(ctx.choice([1, 2, 4, 7, 16, 33, 64])) for _ in range(nd))
        ax = int(ctx.rng.integers(-nd, nd))
        xb, xo = G.layout_for(ctx, shape, ("contig", "transpose", "slice"))
        x = _v(ctx, xb, d) * 2.0
        gv, go = _gin(ctx, shape, d)
        return _case(name, d, {"x": x, "g": gv}, {"axis": ax}, {"x": xo, "g": go}, tag=f"{name}:ax{ax}")
    return g


def _ln_grad_gen(ctx):
    d = _fdt(ctx)
    B = int(ctx.choice([1, 2, 4, 8]))
    C = int(ctx.choice([2, 4, 8, 16, 33, 64]))
    shape = (B, C)
    xb, xo = G.layout_for(ctx, shape, ("contig", "transpose", "slice"))
    x = _v(ctx, xb, d)
    w = _v(ctx, (C,), d)
    b = _v(ctx, (C,), d)
    gv, go = _gin(ctx, shape, d)
    return _case("grad_layer_norm", d, {"x": x, "w": w, "b": b, "g": gv},
                 {"shape": [C], "eps": float(ctx.choice([1e-5, 1e-3]))},
                 {"x": xo, "g": go}, tag=f"grad_layer_norm:C{C}")


def _sdpa_grad_gen(ctx):
    d = _fdt(ctx)
    B = int(ctx.choice([1, 2]))
    H = int(ctx.choice([1, 2, 4]))
    L = int(ctx.choice([2, 4, 8, 17]))
    S = int(ctx.choice([2, 4, 8, 17]))
    D_ = int(ctx.choice([8, 16, 32]))
    q = _v(ctx, (B, H, L, D_), d) * 0.5
    k = _v(ctx, (B, H, S, D_), d) * 0.5
    v = _v(ctx, (B, H, S, D_), d) * 0.5
    gv, go = _gin(ctx, (B, H, L, D_), d)
    causal = bool(ctx.coin(0.4)) and S >= L
    return _case("grad_sdpa", d, {"q": q, "k": k, "v": v, "g": gv},
                 {"causal": causal}, {"g": go}, tag="grad_sdpa" + ("_causal" if causal else ""))


def _matmul_grad_gen(ctx):
    d = _fdt(ctx)
    M = int(ctx.choice([1, 3, 8, 17, 32]))
    K = int(ctx.choice([1, 4, 9, 16, 33]))
    N = int(ctx.choice([1, 3, 8, 17, 32]))
    ab, ao = G.layout_for(ctx, (M, K), ("contig", "transpose", "slice"))
    bb, bo = G.layout_for(ctx, (K, N), ("contig", "transpose", "slice"))
    a = _v(ctx, ab, d)
    b = _v(ctx, bb, d)
    gv, go = _gin(ctx, (M, N), d)
    return _case("grad_matmul", d, {"a": a, "b": b, "g": gv}, {}, {"a": ao, "b": bo, "g": go},
                 tag=f"grad_matmul:{M}x{K}x{N}")


# ----------------------------------------------------------------------------- build

def build():
    for nsp in (1, 2, 3):
        gspec(f"grad_max_pool{nsp}d", "grad_pool", max_pool_gen(f"grad_max_pool{nsp}d", nsp),
              "(lambda y, i, xg, g: (torch.autograd.grad(y, xg, g)[0], i))"
              f"(*F.max_pool{nsp}d((xg := x.detach().requires_grad_()), p['k'], p['st'], p['pad'], p['dil'], "
              "ceil_mode=p['ceil'], return_indices=True), xg, g)",
              K=lambda c: int(np.prod(c.params["k"])), weight=1.0,
              note="outputs: dx, and the forward's indices read after the backward")
        if nsp == 1:
            ap = "F.avg_pool1d((xg := x.detach().requires_grad_()), p['k'], p['st'], p['pad'], ceil_mode=p['ceil'], count_include_pad=p['cip'])"
        else:
            ap = (f"F.avg_pool{nsp}d((xg := x.detach().requires_grad_()), p['k'], p['st'], p['pad'], ceil_mode=p['ceil'], "
                  "count_include_pad=p['cip'], divisor_override=p['div'])")
        gspec(f"grad_avg_pool{nsp}d", "grad_pool", avg_pool_gen(f"grad_avg_pool{nsp}d", nsp),
              f"torch.autograd.grad({ap}, xg, g)[0]", K=lambda c: int(np.prod(c.params["k"])), weight=0.7)
    for nsp in (1, 2):
        gspec(f"grad_adaptive_avg_pool{nsp}d", "grad_pool", avg_pool_gen(f"grad_adaptive_avg_pool{nsp}d", nsp, adaptive=True),
              f"torch.autograd.grad(F.adaptive_avg_pool{nsp}d((xg := x.detach().requires_grad_()), p['o']), xg, g)[0]",
              K=lambda c: int(np.prod([s // o + 2 for s, o in zip(c.logical("x").shape[2:], c.params["o"])])), weight=0.5)
    gspec("grad_interpolate", "grad_upsample", interp_gen,
          "torch.autograd.grad(F.interpolate((xg := x.detach().requires_grad_()), size=p['size'], mode=p['mode'], "
          "align_corners=p['ac'], antialias=p['aa']), xg, g)[0]",
          K=_interp_K, extra=_interp_extra, weight=1.5)
    gspec("grad_embedding", "grad_embedding", embedding_gen,
          "torch.autograd.grad(F.embedding(i, (wg := w.detach().requires_grad_()), padding_idx=p['pad'], "
          "scale_grad_by_freq=p['sgf']), wg, g)[0]",
          K=_max_count("i"), c=2.0)
    gspec("grad_embedding_bag", "grad_embedding", embedding_bag_gen,
          "torch.autograd.grad(F.embedding_bag(i, (wg := w.detach().requires_grad_()), o, mode=p['mode'], "
          "per_sample_weights=(s if p['psw'] else None), include_last_offset=p['ilo'], padding_idx=p['pad']), wg, g)[0]",
          K=_max_count("i"), c=2.0)
    for nsp in (1, 2):
        gspec(f"grad_conv{nsp}d", "grad_conv", conv_gen(nsp),
              "(lambda xg, wg, bg, g: torch.autograd.grad("
              f"F.conv{nsp}d(xg, wg, bg, p['st'], p['pad'], p['dil'], p['G']), (xg, wg, bg), g))"
              "(x.detach().requires_grad_(), w.detach().requires_grad_(), b.detach().requires_grad_(), g)",
              K=_conv_K, weight=1.0, note="outputs: dx, dw, db")
    gspec("grad_ctc_loss", "grad_loss", ctc_gen,
          "(lambda lg, l, g: (torch.autograd.grad(l, lg, g.reshape(l.shape))[0], l.detach()))"
          "((lg := lp.detach().requires_grad_()), F.ctc_loss(lg, t, il, tl, blank=0, reduction=p['red'], "
          "zero_infinity=p['zi']), g)",
          mode="pert", extra=_ctc_extra, dtypes=("float32",), weight=0.7,
          note="outputs: d log_probs, loss")
    gspec("grad_softmax", "grad_nn", _softmax_grad_gen("grad_softmax"),
          "torch.autograd.grad(F.softmax((xg := x.detach().requires_grad_()), dim=p['axis']), xg, g)[0]",
          mode="pert", weight=1.0)
    gspec("grad_log_softmax", "grad_nn", _softmax_grad_gen("grad_log_softmax"),
          "torch.autograd.grad(F.log_softmax((xg := x.detach().requires_grad_()), dim=p['axis']), xg, g)[0]",
          mode="pert", weight=1.0)
    gspec("grad_layer_norm", "grad_nn", _ln_grad_gen,
          "(lambda xg, wg, bg, g: torch.autograd.grad("
          "F.layer_norm(xg, p['shape'], wg, bg, p['eps']), (xg, wg, bg), g))"
          "(x.detach().requires_grad_(), w.detach().requires_grad_(), b.detach().requires_grad_(), g)",
          mode="pert", weight=1.0, note="outputs: dx, dw, db")
    gspec("grad_sdpa", "grad_nn", _sdpa_grad_gen,
          "(lambda qg, kg, vg, g: torch.autograd.grad("
          "F.scaled_dot_product_attention(qg, kg, vg, is_causal=p['causal']), (qg, kg, vg), g))"
          "(q.detach().requires_grad_(), k.detach().requires_grad_(), v.detach().requires_grad_(), g)",
          mode="pert", weight=1.0, note="outputs: dQ, dK, dV")
    gspec("grad_matmul", "grad_linalg", _matmul_grad_gen,
          "(lambda ag, bg, g: torch.autograd.grad(torch.matmul(ag, bg), (ag, bg), g))"
          "(a.detach().requires_grad_(), b.detach().requires_grad_(), g)",
          K=lambda c: max(c.logical("a").shape + c.logical("b").shape), weight=1.0, note="outputs: dA, dB")
