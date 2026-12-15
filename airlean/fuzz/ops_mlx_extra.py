"""MLX-only op families not covered by the other catalog modules (all on the GPU stream).

Families and references (float64 NumPy unless stated):
  masked_mm   block_masked_mm: blocks of the masks expanded to elements,
              out = ((a * ML) @ (b * MR)) * MO; bound masked_coef (|a ML| |b MR|) |MO|
              (bounds_gen.masked_bound).
  segmented   segmented_mm with packed (S, 2) segments and with "boundaries" views built by
              mx.as_strided over an offsets vector (2-D and batched 3-D); per-segment matmul bound.
  gather_mm   gather_mm with lhs/rhs indices (sorted MoE layout, broadcast indices, M == 1
              gather_mv); one batch dim and non-negative strides only (multi-dim and negative batch
              strides are mlx#5060, fixed on main after 0.32.5).
  conv_t      conv_transpose1d/2d/3d (stride, padding, dilation, output_padding, groups) through
              the documented equivalence with conv_general(input_dilation=stride, flip=True), and
              conv_general in 3-D with flip / input dilation / asymmetric padding.
  fp_quant    dequantize of mxfp4 / nvfp4 / mxfp8 packed weights against a NumPy decoder of the
              documented formats (exact), the quantize -> dequantize round trip against a bound of
              one quantisation step, and quantized_matmul / gather_qmm with fp modes against
              x @ decode(w) (nvfp4 K and N include odd multiples of 16; gather_qmm also with
              lhs_indices omitted and x broadcast against sorted rhs_indices).
  hadamard    hadamard_transform (n = m 2^k, m in 1, 12, 20, 28) against H @ x with H read from the
              CPU stream's transform of the identity (entries +-1, exact).
  xent        mx.fast.cross_entropy against logsumexp(x) - x[t] (fp32 accumulation documented).
  stats       median (2 ulp of the mean of the middle pair) / minmax / count_nonzero (exact).
  shape       tril, triu, diagonal, roll, repeat, tile, pad (constant/edge), kron, outer, flip,
              where (broadcast), clip, nan_to_num, slice_update, as_strided (exact).
  complex     complex64 multiply / divide / abs / sum / cumsum / matmul, inputs built as re + 1j im.
  compiled    mx.compile of fused elementwise graphs over broadcast / non-contiguous inputs, made
              of correctly rounded operations only (no transcendental functions: their compiled
              accuracy is not documented).
"""
from __future__ import annotations

import math

import numpy as np

from . import bounds_gen as bg
from . import dtypes as D
from . import gen as G
from .core import Case, OpSpec
from .opbase import acc_u, exact_check, float_check, mkcall, register
from .ops_misc import qmm_coef_max
from .ops_reduce import _ax
from .tolerance import cmp_float

FL = D.FLOATS
LIB = "mlx"


def _fdt(ctx, p32):
    return ctx.choice(list(FL), p=[p32, (1 - p32) / 2, (1 - p32) / 2])


def _vals(ctx, shape, d, scale=1.0):
    n = int(math.prod(shape))
    if ctx.coin(0.2):
        v = ctx.rng.integers(-3, 4, n).astype(float)
    else:
        v = ctx.rng.standard_normal(n) * scale
    return D.round_to(v, d).reshape(shape)


def _mat(ctx, shape, d, scale=1.0):
    """(base, views) for a matrix (batch...) whose last two axes may be transposed in memory."""
    shape = tuple(shape)
    if len(shape) >= 2 and ctx.coin(0.3):
        base = shape[:-2] + (shape[-1], shape[-2])
        perm = list(range(len(shape) - 2)) + [len(shape) - 1, len(shape) - 2]
        return _vals(ctx, base, d, scale), [("transpose", perm)]
    return _vals(ctx, shape, d, scale), []




def _case(name, d, inputs, views=None, dtypes=None, params=None, tag=""):
    return Case(name, LIB, d, inputs, dtypes=dtypes or {}, views={k: v for k, v in (views or {}).items() if v},
                params=params or {}, tag=tag or name)


# ----------------------------------------------------------------------------- block_masked_mm

MSZ = [1, 2, 3, 4, 5, 31, 32, 33, 63, 64, 65, 66, 67, 96, 97, 100, 127, 128, 129, 130]


def bmm_gen(ctx: G.Ctx) -> Case:
    d = _fdt(ctx, 0.8)
    bs = int(ctx.choice([32, 64]))
    M, N, K = (int(ctx.choice(MSZ)) for _ in range(3))
    r = ctx.rng.random()
    if r < 0.25:
        M = 1
    elif r < 0.5:
        N = 1
    batch = ctx.choice([(), (), (1,), (2,), (3,), (2, 2)])
    a, ao = _mat(ctx, batch + (M, K), d)
    b, bo = _mat(ctx, batch + (K, N), d)
    cm = lambda n: (n + bs - 1) // bs
    fmask = ctx.coin(0.3)

    def mk(rr, cc):
        if fmask:
            return D.round_to(ctx.rng.choice([0.0, 0.5, 1.0, 2.0, -1.0], batch + (rr, cc)), d)
        return ctx.rng.random(batch + (rr, cc)) < float(ctx.choice([0.3, 0.7, 0.9]))
    p = {"bs": bs}
    while True:
        p.update(mo=bool(ctx.coin(0.6)), mops=bool(ctx.coin(0.5)))
        if p["mo"] or p["mops"]:
            break
    mdt = d if fmask else "bool"
    ins = {"a": a, "b": b, "mo": mk(cm(M), cm(N)), "ml": mk(cm(M), cm(K)), "mr": mk(cm(K), cm(N))}
    return _case("block_masked_mm", d, ins, views={"a": ao, "b": bo}, dtypes={"mo": mdt, "ml": mdt, "mr": mdt},
                 params=p, tag=f"bmm:{'gemv' if min(M, N) == 1 else 'gemm'}")


def _expand(m, bs, r, c):
    return np.repeat(np.repeat(np.asarray(m, np.float64), bs, -2), bs, -1)[..., :r, :c]


def _bmm_parts(x, p):
    a, b = x["a"], x["b"]
    M, K, N = a.shape[-2], a.shape[-1], b.shape[-1]
    bs = p["bs"]
    ML = _expand(x["ml"], bs, M, K) if p["mops"] else 1.0
    MR = _expand(x["mr"], bs, K, N) if p["mops"] else 1.0
    MO = _expand(x["mo"], bs, M, N) if p["mo"] else 1.0
    return a * ML, b * MR, MO


def bmm_ref(x, p, c):
    with np.errstate(all="ignore"):
        A, B, MO = _bmm_parts(x, p)
        return [np.matmul(A, B) * MO]


def bmm_bound(x, r, c, i):
    with np.errstate(all="ignore"):
        A, B, MO = _bmm_parts(x, c.params)
        Aabs = np.matmul(np.abs(A), np.abs(B)) * np.abs(MO)
    # masked products fl(fl(a ml) fl(b mr)) carry w = (1 + u)^3 - 1 (`total`); the output mask's
    # product and the output rounding are two `round_out` steps (`bounds_gen.masked_coef`)
    return bg.masked_bound(x["a"].shape[-1], acc_u(c.dtype), Aabs)


# ----------------------------------------------------------------------------- segmented_mm

def seg_gen(ctx: G.Ctx) -> Case:
    d = _fdt(ctx, 0.7)
    M, N = int(ctx.choice([1, 2, 8, 16, 33, 64, 65])), int(ctx.choice([1, 2, 8, 16, 33, 64, 65]))
    K = int(ctx.choice([1, 2, 8, 16, 31, 33, 64, 100, 256, 513]))
    a, ao = _mat(ctx, (M, K), d)
    b, bo = _mat(ctx, (K, N), d)
    mode = ctx.choice(["pairs", "bounds2", "bounds3"])
    S = int(ctx.choice([1, 2, 3, 5, 8]))
    if mode == "pairs":
        lo = ctx.rng.integers(0, K + 1, S)
        hi = np.minimum(K, lo + ctx.rng.integers(0, K + 1, S))
        seg = np.stack([lo, hi], -1).astype(np.uint32)
        bounds = np.zeros(1, np.uint32)
        p = {"mode": mode}
    else:
        if mode == "bounds2":
            shape, strides = (S, 2), (1, 1)
        else:
            B = int(ctx.choice([2, 3]))
            s0 = int(ctx.choice([S, S, B, S + 1, max(1, S - 1)]))
            shape, strides = (B, S, 2), (s0, 1, 1)
        need = sum((n - 1) * s for n, s in zip(shape, strides)) + 1
        L = need + int(ctx.choice([0, 0, 1, 3]))
        bounds = np.sort(ctx.rng.integers(0, K + 1, L)).astype(np.uint32)
        seg = np.zeros((1, 2), np.uint32)
        p = {"mode": mode, "shape": list(shape), "strides": list(strides)}
    return _case("segmented_mm", d, {"a": a, "b": b, "seg": seg, "bounds": bounds}, views={"a": ao, "b": bo},
                 dtypes={"seg": "uint32", "bounds": "uint32"}, params=p, tag=f"seg:{mode}")


def _segments(x, p):
    if p["mode"] == "pairs":
        return np.asarray(x["seg"], np.int64)
    bnd = np.ascontiguousarray(np.asarray(x["bounds"], np.int64))
    return np.lib.stride_tricks.as_strided(bnd, tuple(p["shape"]), tuple(s * 8 for s in p["strides"]))


def _seg_eval(x, p, absval=False):
    a, b = x["a"], x["b"]
    if absval:
        a, b = np.abs(a), np.abs(b)
    seg = _segments(x, p)
    out = np.zeros(seg.shape[:-1] + (a.shape[0], b.shape[1]))
    ks = np.zeros(seg.shape[:-1])
    for idx in np.ndindex(*seg.shape[:-1]):
        s, e = int(seg[idx][0]), int(seg[idx][1])
        if e > s:
            out[idx] = a[:, s:e] @ b[s:e]
        ks[idx] = max(e - s, 0)
    return out, ks


def seg_ref(x, p, c):
    with np.errstate(all="ignore"):
        return [_seg_eval(x, p)[0]]


def seg_bound(x, r, c, i):
    with np.errstate(all="ignore"):
        A, ks = _seg_eval(x, c.params, absval=True)
    return bg.dot_bound(ks[..., None, None], acc_u(c.dtype), A)


SEG_CODE = ("mx.segmented_mm(a, b, seg if p['mode'] == 'pairs' else "
            "mx.as_strided(bounds, p['shape'], p['strides']))")


# ----------------------------------------------------------------------------- gather_mm

def gmm_gen(ctx: G.Ctx) -> Case:
    d = _fdt(ctx, 0.6)
    kind = ctx.choice(["both", "rhs_sorted", "mv", "lhs_none"])
    E = int(ctx.choice([1, 2, 3, 4, 8, 16]))
    M = 1 if kind == "mv" else int(ctx.choice([1, 2, 3, 8, 16, 32, 33, 64, 65]))
    K = int(ctx.choice([1, 8, 16, 32, 33, 64, 128, 257]))
    N = int(ctx.choice([1, 2, 8, 16, 32, 33, 64, 128, 129]))
    p = {"kind": kind}
    if kind == "rhs_sorted":
        T = int(ctx.choice([1, 2, 7, 16, 33, 64]))
        a, ao = _mat(ctx, (T, M, K), d)
        li = np.arange(T, dtype=np.uint32)
        ri = np.sort(ctx.rng.integers(0, E, T)).astype(np.uint32)
    else:
        Ba = int(ctx.choice([1, 2, 3, 5])) if kind != "lhs_none" else 0
        ishape = ctx.choice([(1,), (3,), (8,), (2, 3), (16,), (33,)])
        a, ao = _mat(ctx, ((Ba,) if Ba else ()) + (M, K), d)
        li = ctx.rng.integers(0, max(Ba, 1), ishape).astype(np.uint32)
        ri = ctx.rng.integers(0, E, ishape if ctx.coin(0.7) else ishape[-1:]).astype(np.uint32)
    b, bo = _mat(ctx, (E, K, N), d)
    return _case("gather_mm", d, {"a": a, "b": b, "li": li, "ri": ri}, views={"a": ao, "b": bo},
                 dtypes={"li": "uint32", "ri": "uint32"}, params=p, tag=f"gmm:{kind}")


GMM_CODE = ("mx.gather_mm(a, b, None if p['kind'] == 'lhs_none' else li, ri, "
            "sorted_indices=p['kind'] == 'rhs_sorted')")


def _gmm_eval(x, p, absval=False):
    a, b = x["a"], x["b"]
    if absval:
        a, b = np.abs(a), np.abs(b)
    ri = np.asarray(x["ri"], np.int64)
    if p["kind"] == "lhs_none":
        A = np.broadcast_to(a, ri.shape + a.shape)
        return np.matmul(A, b[ri])
    li = np.asarray(x["li"], np.int64)
    li, ri = np.broadcast_arrays(li, ri)
    return np.matmul(a[li], b[ri])


def gmm_ref(x, p, c):
    with np.errstate(all="ignore"):
        return [_gmm_eval(x, p)]


def gmm_bound(x, r, c, i):
    with np.errstate(all="ignore"):
        A = _gmm_eval(x, c.params, absval=True)
    return bg.dot_bound(x["a"].shape[-1], acc_u(c.dtype), A)


# ----------------------------------------------------------------------------- conv_transpose / conv3d

def convt_gen(nd, general=False):
    name = f"conv_general{nd}d" if general else f"conv_transpose{nd}d"

    def g(ctx: G.Ctx) -> Case:
        d = _fdt(ctx, 0.6)
        N = int(ctx.choice([1, 1, 2]))
        groups = int(ctx.choice([1, 1, 1, 2, 4]))
        cin_g = int(ctx.choice([1, 2, 3, 4, 8, 16, 32]))
        cout_g = int(ctx.choice([1, 2, 3, 4, 8, 16, 33]))
        if ctx.coin(0.15):          # depthwise
            groups = int(ctx.choice([3, 8, 16]))
            cin_g, cout_g = 1, 1
        if nd == 3:     # MLX supports groups != 1 only in 1-D and 2-D convolutions
            groups = 1
        Cin, Cout = cin_g * groups, cout_g * groups
        kpool = [1, 2, 3, 3, 4, 5] if nd < 3 else [1, 2, 3, 3]
        k = tuple(int(ctx.choice(kpool)) for _ in range(nd))
        spool = [1, 2, 3, 5, 7, 8, 9, 16, 17, 32, 33] if nd < 3 else [1, 2, 3, 4, 5, 7, 8, 9]
        sp = tuple(int(ctx.choice(spool)) for _ in range(nd))
        stride = tuple(int(ctx.choice([1, 1, 2, 3])) for _ in range(nd))
        dil = tuple(int(ctx.choice([1, 1, 1, 2])) for _ in range(nd))
        p = {"groups": groups}
        if general:
            pad_lo = [int(ctx.choice([0, 0, 1, 2])) for _ in range(nd)]
            pad_hi = list(pad_lo) if ctx.coin(0.5) else [int(ctx.choice([0, 0, 1, 2, 3])) for _ in range(nd)]
            idil = [int(ctx.choice([1, 1, 1, 2])) for _ in range(nd)]
            p.update(stride=list(stride), kdil=list(dil), idil=idil, pad_lo=pad_lo, pad_hi=pad_hi,
                     flip=bool(ctx.coin(0.3)))
        else:
            pad = [int(ctx.choice([0, 0, 1, 2])) for _ in range(nd)]
            op = [int(ctx.choice([0, 0, 1])) for _ in range(nd)]
            op = [o if o < max(s, dl) else 0 for o, s, dl in zip(op, stride, dil)]
            if nd == 3 and ctx.coin(0.15):   # stride-two 2x2x2 transpose fast path
                k, stride, dil, pad, op = (2, 2, 2), (2, 2, 2), (1, 1, 1), [0, 0, 0], [0, 0, 0]
            p.update(stride=list(stride), dil=list(dil), pad=pad, opad=op)
        while N * Cin * math.prod(sp) * Cout * math.prod(k) * math.prod(stride) // groups > (1 << 25):
            sp = tuple(max(1, s // 2) for s in sp)
            if all(s == 1 for s in sp):
                break
        # Positive output size, after the size cap (halving sp can undo it). MLX computes the
        # output size with C++ truncating division, so a padded input shorter than the dilated
        # kernel by less than the stride is not rejected and gives an output of size 1 whose
        # value is undefined (frontend issue noted in ml-explore/mlx PR #4688): never generate it.
        if general:
            for i in range(nd):
                need = (k[i] - 1) * dil[i] + 1
                eff = (sp[i] - 1) * p["idil"][i] + 1 + p["pad_lo"][i] + p["pad_hi"][i]
                if eff < need:
                    sp = tuple(s if j != i else s + (need - eff + p["idil"][i] - 1) // p["idil"][i]
                               for j, s in enumerate(sp))
        else:
            for i in range(nd):
                o = (sp[i] - 1) * stride[i] - 2 * p["pad"][i] + dil[i] * (k[i] - 1) + p["opad"][i] + 1
                if o <= 0:
                    p["pad"][i] = 0
        xs = (N,) + sp + (Cin,)
        ws = (Cout,) + k + (Cin // groups,)
        xb, xo = G.layout_for(ctx, xs, allow=("contig", "transpose", "slice"))
        x = _vals(ctx, xb, d)
        w = _vals(ctx, ws, d, scale=1.0 / math.sqrt(max(1, cin_g * math.prod(k))))
        return _case(name, d, {"x": x, "w": w}, views={"x": xo}, params=p, tag=f"{name}:k{k}")
    return g


def _convt_params(p, w):
    nd = w.ndim - 2
    k = w.shape[1:-1]
    if "pad" in p:   # conv_transpose == conv_general(input_dilation=stride, flip=True)
        lo = [p["dil"][i] * (k[i] - 1) - p["pad"][i] for i in range(nd)]
        hi = [lo[i] + p["opad"][i] for i in range(nd)]
        return [1] * nd, lo, hi, p["dil"], p["stride"], True
    return p["stride"], p["pad_lo"], p["pad_hi"], p["kdil"], p["idil"], p["flip"]


def _convt_eval(x, p, absval=False):
    from .ops_linalg import conv_ref_cl
    X, W = x["x"], x["w"]
    if absval:
        X, W = np.abs(X), np.abs(W)
    st, lo, hi, kd, idl, flip = _convt_params(p, W)
    return conv_ref_cl(X, W, st, lo, hi, kd, idl, p["groups"], flip=flip)


def convt_ref(x, p, c):
    with np.errstate(all="ignore"):
        return [_convt_eval(x, p)]


def convt_bound(x, r, c, i):
    with np.errstate(all="ignore"):
        A = _convt_eval(x, c.params, absval=True)
    K = int(np.prod(x["w"].shape[1:]))
    return bg.dot_bound(K + 1, acc_u(c.dtype), A) + 4 * D.ulp(r, c.dtype)


def convt_code(nd, general=False):
    if general:
        return ("mx.conv_general(x, w, stride=p['stride'], padding=(p['pad_lo'], p['pad_hi']), "
                "kernel_dilation=p['kdil'], input_dilation=p['idil'], groups=p['groups'], flip=p['flip'])")
    sq = "[0]" if nd == 1 else ""
    return (f"mx.conv_transpose{nd}d(x, w, stride=p['stride']{sq}, padding=p['pad']{sq}, dilation=p['dil']{sq}, "
            f"output_padding=p['opad']{sq}, groups=p['groups'])")


# ----------------------------------------------------------------------------- fp quantization

FP4 = np.array([0.0, 0.5, 1.0, 1.5, 2.0, 3.0, 4.0, 6.0, -0.0, -0.5, -1.0, -1.5, -2.0, -3.0, -4.0, -6.0])
FPMODE = {"mxfp4": (4, 32), "nvfp4": (4, 16), "mxfp8": (8, 32)}


def e4m3(b):
    b = np.asarray(b, np.int64)
    s = np.where(b & 0x80, -1.0, 1.0)
    e = (b >> 3) & 0xF
    m = b & 0x7
    v = np.where(e == 0, m / 8.0 * 2.0 ** -6, (1 + m / 8.0) * np.exp2(e - 7.0))
    v = np.where((e == 0xF) & (m == 0x7), np.nan, v)
    return s * v


def fp_decode(wq, sc, mode):
    """Decode packed (..., n/(32/bits)) uint32 weights and (..., n/gs) uint8 scales to float64."""
    bits, gs = FPMODE[mode]
    wq = np.ascontiguousarray(np.asarray(wq, np.uint32))
    by = wq.view(np.uint8).reshape(wq.shape[:-1] + (-1,))
    if bits == 4:
        nib = np.stack([by & 0xF, by >> 4], -1).reshape(by.shape[:-1] + (-1,))
        vals = FP4[nib]
    else:
        vals = e4m3(by)
    sc = np.asarray(sc, np.int64)
    scale = np.exp2(sc - 127.0) if mode != "nvfp4" else e4m3(sc)
    if mode != "nvfp4":
        scale = np.where(sc == 0xFF, np.nan, scale)
    return vals * np.repeat(scale, gs, axis=-1)


def _fp_pack(ctx, shape, d, mode):
    """Random weights quantised on the CPU stream: (w, wq, sc)."""
    import mlx.core as mx
    bits, gs = FPMODE[mode]
    kind = ctx.choice(["normal", "wide", "small", "zeros"])
    n = int(math.prod(shape))
    if kind == "wide":
        v = ctx.rng.standard_normal(n) * np.exp2(ctx.rng.integers(-12, 12, n))
    elif kind == "small":
        v = ctx.rng.standard_normal(n) * 1e-3
    elif kind == "zeros":
        v = ctx.rng.standard_normal(n) * (ctx.rng.random(n) < 0.2)
    else:
        v = ctx.rng.standard_normal(n)
    w = D.round_to(v, d).reshape(shape)
    # the rows twice: MLX's CPU quantize packs 32 codes at a time and raises when rows * K is not
    # a multiple of 32 (nvfp4 K % 32 == 16, triage/mlx-nvfp4-cpu-quantize-odd-word-count)
    rows = w.reshape(-1, shape[-1]).astype(np.float32)
    with mx.stream(mx.cpu):
        wm = mx.array(np.concatenate([rows, rows])).astype(getattr(mx, d))
        wq, sc = mx.quantize(wm, group_size=gs, bits=bits, mode=mode)[:2]
        mx.eval(wq, sc)
    n = len(rows)
    return w, np.array(wq)[:n].reshape(shape[:-1] + (-1,)), np.array(sc)[:n].reshape(shape[:-1] + (-1,))


def fpdeq_gen(ctx: G.Ctx) -> Case:
    d = _fdt(ctx, 0.4)
    mode = ctx.choice(list(FPMODE))
    shape = (int(ctx.choice([1, 2, 3, 8, 33, 64])), 32 * int(ctx.choice([1, 2, 3, 4, 8, 33])))
    if ctx.coin(0.2):
        shape = (int(ctx.choice([2, 3])),) + shape
    w, wq, sc = _fp_pack(ctx, shape, d, mode)
    return _case("fp_dequantize", d, {"wq": wq, "sc": sc}, dtypes={"wq": "uint32", "sc": "uint8"},
                 params={"mode": mode, "dt": d}, tag=f"fpdeq:{mode}")


def fpdeq_ref(x, p, c):
    v = fp_decode(c.inputs["wq"], c.inputs["sc"], p["mode"])
    return [D.round_to(v, c.dtype).astype(np.float64)]


def fprt_gen(ctx: G.Ctx) -> Case:
    d = _fdt(ctx, 0.4)
    mode = ctx.choice(list(FPMODE))
    shape = (int(ctx.choice([1, 2, 3, 8, 33, 64])), 32 * int(ctx.choice([1, 2, 3, 4, 8, 33])))
    w = _fp_pack(ctx, shape, d, mode)[0]
    return _case("fp_quantize", d, {"w": w}, params={"mode": mode}, tag=f"fpq:{mode}")


def fprt_ref(x, p, c):
    return [x["w"]]


def fprt_bound(x, r, c, i):
    # one quantisation step of the block's grid: fp4 (e2m1) steps are at most 1/3 of the block
    # maximum (4 -> 6 near the top), fp8 (e4m3) steps 1/8 of the value; the scale may be rounded
    # by a factor 2 either way, and nvfp4 scales are e4m3-rounded. Generous on purpose: catches
    # wrong groups, signs, scales and unwritten values, not rounding-mode differences.
    w = x["w"]
    mode = c.params["mode"]
    gs = FPMODE[mode][1]
    g = np.abs(w).reshape(w.shape[:-1] + (-1, gs)).max(-1, keepdims=True)
    frac = 0.75 if FPMODE[mode][0] == 4 else 0.3
    b = np.broadcast_to(g * frac, w.shape[:-1] + (w.shape[-1] // gs, gs)).reshape(w.shape)
    return b + 2 * D.ulp(w, c.dtype)


FPRT_CODE = "mx.dequantize(*mx.quantize(w, mode=p['mode'])[:2], mode=p['mode'], dtype=w.dtype)"
FPDEQ_CODE = "mx.dequantize(wq, sc, mode=p['mode'], dtype=getattr(mx, p['dt']))"


def fpqmm_gen(gather):
    name = "fp_gather_qmm" if gather else "fp_quantized_matmul"

    def g(ctx: G.Ctx) -> Case:
        d = _fdt(ctx, 0.4)
        mode = ctx.choice(list(FPMODE))
        gs = FPMODE[mode][1]    # nvfp4: K or N an odd multiple of 16 gives partial 32-wide tiles
        K = gs * int(ctx.choice([1, 2, 3, 4, 5, 8, 16]))
        N = int(ctx.choice([8, 16, 32, 33, 64, 96, 128, 257, 512]))
        M = int(ctx.choice([1, 1, 2, 3, 5, 8, 16, 17, 33, 64]))
        transpose = bool(ctx.coin(0.75)) if not gather else True
        if not transpose:
            N = gs * int(ctx.choice([1, 2, 3, 4]))
        E = int(ctx.choice([1, 2, 4, 8])) if gather else 0
        wshape = ((E,) if gather else ()) + ((N, K) if transpose else (K, N))
        W, wq, sc = _fp_pack(ctx, wshape, d, mode)
        p = {"mode": mode, "transpose": transpose, "dt": d}
        ins = {"wq": wq, "sc": sc}
        if gather:
            kind = ctx.choice(["sorted", "sorted", "bcast", "general", "general", "general"])
            sort = kind != "general"
            T = int(ctx.choice([1, 2, 4, 8, 16, 64]))
            if kind == "bcast":
                # lhs_indices omitted: x's batch (T,) broadcasts against rhs_indices (T, 1), so
                # the output is (T, T, 1, N), out[i, j] = x[j] @ w[ri[i]] (the sorted kernel path)
                T = int(ctx.choice([4, 8, 16]))
                x = _vals(ctx, (T, 1, K), d)
                li = np.arange(T, dtype=np.uint32)
                ri = np.sort(ctx.rng.integers(0, E, (T, 1)), axis=0).astype(np.uint32)
            elif sort:
                x = _vals(ctx, (T, 1, K), d)
                li = np.arange(T, dtype=np.uint32)
                ri = np.sort(ctx.rng.integers(0, E, T)).astype(np.uint32)
            else:
                B = int(ctx.choice([1, 2, 4]))
                x = _vals(ctx, (B, M, K), d)
                li = ctx.rng.integers(0, B, T).astype(np.uint32)
                ri = ctx.rng.integers(0, E, T).astype(np.uint32)
            ins.update(x=x, li=li, ri=ri)
            p["sorted"] = sort
            p["bcast"] = kind == "bcast"
        else:
            batch = ctx.choice([(), (), (2,), (1, 3)])
            ins["x"] = _vals(ctx, batch + (M, K), d)
        return _case(name, d, ins, dtypes={"wq": "uint32", "sc": "uint8", "li": "uint32", "ri": "uint32"},
                     params=p, tag=f"{name}:{mode}")
    return g


def _fpqmm_eval(x, p, c, absval=False):
    W = fp_decode(c.inputs["wq"], c.inputs["sc"], p["mode"])
    W = D.round_to(W, c.dtype).astype(np.float64)     # dequantised in the input dtype
    X = x["x"]
    if absval:
        W, X = np.abs(W), np.abs(X)
    Wt = np.swapaxes(W, -1, -2) if p["transpose"] else W
    if c.op == "fp_gather_qmm":
        li, ri = np.broadcast_arrays(np.asarray(x["li"], np.int64), np.asarray(x["ri"], np.int64))
        return np.matmul(X[li], Wt[ri])
    return np.matmul(X, Wt)


def fpqmm_ref(x, p, c):
    with np.errstate(all="ignore"):
        return [_fpqmm_eval(x, p, c)]


def fpqmm_bound(x, r, c, i):
    with np.errstate(all="ignore"):
        A = _fpqmm_eval(x, c.params, c, absval=True)
    K, gs = x["x"].shape[-1], FPMODE[c.params["mode"]][1]
    return bg.scaled(qmm_coef_max(K, gs if c.params["transpose"] else 1, acc_u(c.dtype)), A)


FPQMM_CODE = "mx.quantized_matmul(x, wq, sc, transpose=p['transpose'], mode=p['mode'])"
FPGQMM_CODE = ("mx.gather_qmm(x, wq, sc, None, None if p.get('bcast') else li, ri, transpose=True, "
               "mode=p['mode'], sorted_indices=p['sorted'])")


# ----------------------------------------------------------------------------- hadamard

_HCACHE: dict = {}


def hadamard_matrix(n):
    """+-1 Hadamard matrix MLX uses for size n (the CPU stream's transform of the identity)."""
    if n not in _HCACHE:
        import mlx.core as mx
        with mx.stream(mx.cpu):
            h = mx.hadamard_transform(mx.eye(n, dtype=mx.float32), scale=1.0)
            mx.eval(h)
        H = np.array(h).astype(np.float64).T
        if not np.all(np.abs(H) == 1.0):
            raise ValueError("CPU Hadamard matrix is not +-1")
        _HCACHE[n] = H
    return _HCACHE[n]


def had_gen(ctx: G.Ctx) -> Case:
    d = _fdt(ctx, 0.5)
    m = int(ctx.choice([1, 1, 1, 12, 20, 28]))
    kmax = 13 if d == "float32" else 14
    k = int(ctx.rng.integers(0, kmax + 1))
    if m > 1:
        k = min(k, 9)
    n = m * 2 ** k
    rows = int(ctx.choice([1, 2, 3, 7, 33]))
    while rows * n > (1 << 20) and rows > 1:
        rows //= 2
    base, ops = G.layout_for(ctx, (rows, n), allow=("contig", "transpose", "slice"))
    x = _vals(ctx, base, d)
    scale = ctx.choice([None, 1.0, 0.5, 0.125])
    return _case("hadamard_transform", d, {"x": x}, views={"x": ops}, params={"scale": scale, "n": n},
                 tag=f"had:m{m}")


def had_ref(x, p, c):
    n = p["n"]
    s = p["scale"] if p["scale"] is not None else 1.0 / math.sqrt(n)
    return [x["x"] @ hadamard_matrix(n).T * s]


def had_bound(x, r, c, i):
    n = c.params["n"]
    s = c.params["scale"] if c.params["scale"] is not None else 1.0 / math.sqrt(n)
    A = np.abs(x["x"]).sum(-1, keepdims=True) * abs(s)
    m = n
    while m % 2 == 0:
        m //= 2
    stages = math.log2(n) + m + 2
    return stages * D.u(c.dtype) * A + 4 * D.ulp(r, c.dtype)


# ----------------------------------------------------------------------------- cross entropy

def xent_gen(ctx: G.Ctx) -> Case:
    d = _fdt(ctx, 0.5)
    V = int(ctx.choice([1, 2, 31, 32, 33, 255, 1000, 1024, 1025, 4095, 4097, 32000, 50257]))
    B = ctx.choice([(1,), (3,), (2, 5), (17,), (64,)])
    while math.prod(B) * V > (1 << 22):
        B = (max(1, B[0] // 2),) + tuple(B[1:])
    sc = float(ctx.choice([1.0, 5.0, 30.0]))
    base, ops = G.layout_for(ctx, B + (V,), allow=("contig", "transpose", "slice"))
    x = _vals(ctx, base, d, scale=sc)
    t = ctx.rng.integers(0, V, B).astype(np.int32)
    return _case("cross_entropy", d, {"x": x, "t": t}, views={"x": ops}, dtypes={"t": "int32"}, tag="xent")


def xent_ref(x, p, c):
    lg = x["x"]
    m = lg.max(-1, keepdims=True)
    lse = (m + np.log(np.exp(lg - m).sum(-1, keepdims=True)))[..., 0]
    tv = np.take_along_axis(lg, np.asarray(x["t"], np.int64)[..., None], -1)[..., 0]
    return [lse - tv]


def xent_bound(x, r, c, i):
    lg = x["x"]
    V = lg.shape[-1]
    u = D.u("float32")
    return (V + 16) * u * (1 + np.abs(lg).max(-1)) + 4 * D.ulp(r, "float32")


# ----------------------------------------------------------------------------- median / minmax

def stats_gen(name):
    def g(ctx: G.Ctx) -> Case:
        d = ctx.choice(list(FL) + ["int32", "uint8", "int8", "int16"], p=[0.4, 0.15, 0.15, 0.1, 0.1, 0.05, 0.05])
        nd = int(ctx.choice([1, 2, 3]))
        shape = [int(ctx.choice([1, 2, 3, 7, 32, 33, 255, 256, 1025, 4097])) for _ in range(nd)]
        while math.prod(shape) > (1 << 20):
            shape[int(np.argmax(shape))] //= 2
        base, ops = G.layout_for(ctx, tuple(shape), allow=("contig", "transpose", "slice", "flip", "broadcast"))
        if d in FL:
            x = G.values(ctx, base, d, p_special=0.0 if name == "median" else None)
        else:
            x = G.values(ctx, base, d)
        ax = ctx.choice([None, 0, -1, "two"])
        if ax == "two":
            ax = [0, nd - 1] if nd > 1 else 0
        return _case(name, d, {"x": x}, views={"x": ops}, params={"axis": ax, "keepdims": bool(ctx.coin(0.3))},
                     tag=name)
    return g


def median_ref(x, p, c):
    a = x["x"]
    if a.size == 0:
        raise ValueError("empty")
    return [np.median(a.astype(np.float64), axis=_ax(p), keepdims=p["keepdims"])]


def median_check(got, variants, case):
    """The mean of the two middle elements is computed in the input dtype (float32 for integers):
    2 ulp. MLX converts integers to float32 before averaging, so for integer inputs the median of
    the inputs rounded to float32 is accepted too (int32 values above 2^24 round)."""
    d = case.dtype if case.dtype in FL else "float32"
    if d != case.dtype:
        x32 = {"x": D.round_to(np.asarray(variants[0][0]["x"], np.float64), "float32")}
        variants = list(variants) + [(x32, median_ref(x32, case.params, case))]
    ms = []
    for i, g in enumerate(got):
        refs = [(v[1][i], 2 * D.ulp(v[1][i], d)) for v in variants]
        ms += cmp_float(g, refs[0][0], refs[0][1], d, alts=refs[1:], out=i)
    return ms


def minmax_ref(x, p, c):
    a = x["x"]
    ax = _ax(p)
    return [np.min(a, axis=ax, keepdims=p["keepdims"]), np.max(a, axis=ax, keepdims=p["keepdims"])]


def cnz_ref(x, p, c):
    a = x["x"]
    return [np.asarray(np.count_nonzero(a, axis=_ax(p), keepdims=p["keepdims"])).astype(np.int32)]


# ----------------------------------------------------------------------------- shape ops (exact)

SHAPE_OPS = {
    # name: (mlx code, numpy reference(x, p), needs ndim >= 2)
    "tril": ("mx.tril(x, p['k'])", lambda a, p: np.tril(a, p["k"]), True),
    "triu": ("mx.triu(x, p['k'])", lambda a, p: np.triu(a, p["k"]), True),
    "diagonal": ("mx.diagonal(x, p['k'], 0, -1)", lambda a, p: np.diagonal(a, p["k"], 0, -1), True),
    "roll": ("mx.roll(x, p['shift'], axis=p['ax'])", lambda a, p: np.roll(a, p["shift"], axis=p["ax"]), False),
    "repeat": ("mx.repeat(x, p['rep'], axis=p['ax'])", lambda a, p: np.repeat(a, p["rep"], axis=p["ax"]), False),
    "tile": ("mx.tile(x, p['reps'])", lambda a, p: np.tile(a, p["reps"]), False),
    "pad": ("mx.pad(x, p['pw'], mode=p['mode'], constant_values=p['cv'])",
            lambda a, p: np.pad(a, p["pw"], mode=p["mode"], **({"constant_values": p["cv"]} if p["mode"] == "constant" else {})),
            False),
    "flip_slice": ("x[::-2]", lambda a, p: a[::-2], False),
    "where_bcast": ("mx.where(x > 0, x, x[..., :1])", lambda a, p: np.where(a > 0, a, a[..., :1]), False),
    "clip": ("mx.clip(x, p['lo'], p['hi'])", lambda a, p: np.clip(a, p["lo"], p["hi"]), False),
    "nan_to_num": ("mx.nan_to_num(x, nan=1.5, posinf=7.0, neginf=-7.0)",
                   lambda a, p: np.nan_to_num(a, nan=1.5, posinf=7.0, neginf=-7.0) if a.dtype.kind == "f" else a, False),
    "slice_update": ("mx.slice_update(x, x[:p['h']] * 2, mx.array([p['st']]), axes=(0,))",
                     lambda a, p: _slice_update_np(a, p), False),
    "as_strided": ("mx.as_strided(x, p['ash'], p['ast'])",
                   lambda a, p: np.lib.stride_tricks.as_strided(np.ascontiguousarray(a), tuple(p["ash"]),
                                                                tuple(s * np.ascontiguousarray(a).itemsize for s in p["ast"])),
                   False),
    "kron": ("mx.kron(x, x[:2])", lambda a, p: np.kron(a, a[:2]), False),
    "outer": ("mx.outer(x, x[..., :3])", lambda a, p: np.outer(a, a[..., :3]), False),
}


def _slice_update_np(a, p):
    a = a.copy()
    upd = a[:p["h"]] * 2
    st = p["st"]
    a[st:st + upd.shape[0]] = upd
    return a


def shape_gen(name):
    need2 = SHAPE_OPS[name][2]

    def g(ctx: G.Ctx) -> Case:
        d = ctx.choice(list(FL) + ["int32", "uint8", "int64", "bool", "int16", "uint32"],
                       p=[0.3, 0.1, 0.1, 0.15, 0.1, 0.05, 0.08, 0.06, 0.06])
        if name in ("kron", "outer", "slice_update") and d == "bool":
            d = "int32"
        nd = int(ctx.choice([2, 2, 3])) if need2 else int(ctx.choice([1, 2, 2, 3]))
        if name in ("kron",):
            nd = int(ctx.choice([1, 2]))
        shape = [int(ctx.choice([1, 2, 3, 5, 8, 31, 32, 33, 64, 65, 129])) for _ in range(nd)]
        if ctx.coin(0.05) and name not in ("kron",):
            shape[int(ctx.rng.integers(nd))] = 0
        if name == "outer":
            shape = shape[:1]
        while math.prod(shape) > (1 << 18):
            shape[int(np.argmax(shape))] //= 2
        if name == "kron":
            shape = [min(s, 33) for s in shape]
        allow = ("contig", "transpose", "slice", "flip", "broadcast") if name != "as_strided" else ("contig",)
        base, ops = G.layout_for(ctx, tuple(shape), allow=allow)
        if d in FL:
            x = G.values(ctx, base, d, p_special=float(ctx.choice([0.0, 0.05])))
        else:
            x = G.values(ctx, base, d)
        p = {}
        n0 = shape[0]
        if name in ("tril", "triu", "diagonal"):
            p["k"] = int(ctx.choice([-40, -3, -1, 0, 1, 2, 5, 40]))
        if name in ("roll", "repeat"):
            p["ax"] = ctx.choice([None, 0, -1])
            p["shift"] = int(ctx.choice([-70, -7, -1, 0, 1, 3, 100]))
            p["rep"] = int(ctx.choice([1, 2, 3]))
        if name == "tile":
            p["reps"] = [int(ctx.choice([1, 2, 3])) for _ in range(int(ctx.choice([1, 2, 3])))]
        if name == "pad":
            p["pw"] = [[int(ctx.choice([0, 1, 2, 5])), int(ctx.choice([0, 1, 3]))] for _ in range(nd)]
            p["mode"] = ctx.choice(["constant", "edge"])
            p["cv"] = int(ctx.choice([0, 1]))
            if p["mode"] == "edge" and 0 in shape:
                p["mode"] = "constant"
        if name == "clip":
            p["lo"], p["hi"] = (int(ctx.choice([0, 1])), int(ctx.choice([2, 50]))) if d not in FL else \
                (float(ctx.choice([-1.0, 0.0])), float(ctx.choice([0.5, 1.0, 2.0])))
            if d == "bool":
                d = "int32"
                x = x.astype(np.int32)
        if name == "slice_update":
            if n0 == 0:
                shape[0] = n0 = 1
                base, ops = tuple(shape), []
                x = G.values(ctx, base, d) if d not in FL else G.values(ctx, base, d, p_special=0.0)
            p["h"] = max(1, n0 // 2)
            p["st"] = int(ctx.rng.integers(0, n0 - p["h"] + 1))
        if name == "as_strided":
            size = int(np.prod(shape))
            if size == 0:
                shape, x = [4], G.values(ctx, (4,), d) if d not in FL else G.values(ctx, (4,), d, p_special=0.0)
                size = 4
            r = min(int(ctx.choice([1, 2, 3])), size)   # never view past the end of x
            p["ash"] = [max(1, (size - r) // 2), r]
            p["ast"] = [int(ctx.choice([1, 2])), 1]
            while (p["ash"][0] - 1) * p["ast"][0] + (p["ash"][1] - 1) >= size:
                p["ash"][0] -= 1
            p["ash"][0] = max(1, p["ash"][0])
        if name == "where_bcast" and d == "bool":
            d = "int8"
            x = x.astype(np.int8)
        return _case(name, d, {"x": x}, views={"x": ops}, params=p, tag=name)
    return g


def shape_ref(name):
    fn = SHAPE_OPS[name][1]

    def r(x, p, c):
        a = x["x"]
        if name in ("kron", "outer") and c.dtype in FL:
            return [D.round_to(fn(a, p), c.dtype).astype(np.float64)]
        if name == "kron" and c.dtype not in FL:
            return [D.int_wrap(fn(a.astype(object), p), c.dtype)]
        if name == "outer" and c.dtype not in FL:
            return [D.int_wrap(np.multiply.outer(a.astype(object).reshape(-1), a[..., :3].astype(object).reshape(-1)), c.dtype)]
        if name == "slice_update" and c.dtype not in FL:
            a2 = a.copy()
            upd = D.int_wrap(a[:p["h"]].astype(object) * 2, c.dtype)
            a2[p["st"]:p["st"] + upd.shape[0]] = upd
            return [a2]
        if name == "slice_update":
            return [D.round_to(fn(a, p), c.dtype).astype(np.float64)]
        if name == "nan_to_num" and c.dtype in ("float16", "bfloat16"):
            return [D.round_to(fn(a, p), c.dtype).astype(np.float64)]
        return [fn(a, p)]
    return r


# ----------------------------------------------------------------------------- complex64

CPLX = {
    "c_multiply": ("z * mx.conj(z2)", lambda z, z2: z * np.conj(z2), "prod"),
    "c_divide": ("z / z2", lambda z, z2: z / z2, "div"),
    "c_abs": ("mx.abs(z)", lambda z, z2: np.abs(z), "abs"),
    "c_sum": ("mx.sum(z, axis=-1)", lambda z, z2: z.sum(-1), "sum"),
    "c_cumsum": ("mx.cumsum(z, axis=-1)", lambda z, z2: np.cumsum(z, -1), "cumsum"),
    "c_matmul": ("z @ mx.swapaxes(z2, -1, -2)", lambda z, z2: z @ np.swapaxes(z2, -1, -2), "mm"),
}


def cplx_gen(name):
    kind = CPLX[name][2]

    def g(ctx: G.Ctx) -> Case:
        nd = int(ctx.choice([1, 2, 2, 3]))
        shape = [int(ctx.choice([1, 2, 3, 7, 8, 31, 32, 33, 64, 65, 257, 1025])) for _ in range(nd)]
        while math.prod(shape) > (1 << 18):
            shape[int(np.argmax(shape))] //= 2
        if kind == "mm":
            shape = shape[-2:] if nd >= 2 else [3] + shape
            shape = [min(s, 129) for s in shape]
        ins, views = {}, {}
        for n in ("re", "im", "re2", "im2"):
            base, ops = G.layout_for(ctx, tuple(shape), allow=("contig", "transpose", "slice", "flip"))
            ins[n] = D.round_to(ctx.rng.standard_normal(int(math.prod(base))) * float(ctx.choice([1.0, 100.0, 1e-3])),
                                "float32").reshape(base)
            views[n] = ops
        if kind == "div":
            ins["re2"] = np.where(np.abs(ins["re2"]) < 1e-3, 1.0, ins["re2"]).astype(np.float32)
        return _case(name, "float32", ins, views=views, tag=name)
    return g


def _z(x):
    return x["re"] + 1j * x["im"], x["re2"] + 1j * x["im2"]


def cplx_ref(name):
    fn = CPLX[name][1]

    def r(x, p, c):
        z, z2 = _z(x)
        v = fn(z, z2)
        v = np.asarray(v)
        if np.iscomplexobj(v):
            return [v.real, v.imag]
        return [v, np.zeros_like(v)]
    return r


def cplx_bound(name):
    kind = CPLX[name][2]

    def b(x, r, c, i):
        z, z2 = _z(x)
        u = D.u("float32")
        az, az2 = np.abs(z), np.abs(z2)
        if kind == "prod":
            B = 4 * u * az * az2
        elif kind == "div":
            B = 16 * u * az / np.maximum(az2, 1e-30)
        elif kind == "abs":
            B = 4 * u * az
        elif kind == "sum":
            B = (z.shape[-1] + 2) * u * az.sum(-1)
        elif kind == "cumsum":
            B = (z.shape[-1] + 2) * u * np.cumsum(az, -1)
        else:
            B = (z.shape[-1] + 4) * u * (az @ np.swapaxes(az2, -1, -2))
        return B + 4 * D.ulp(r, "float32")
    return b


# ----------------------------------------------------------------------------- compiled graphs

COMPILED = {
    # code of f(a, b, c), numpy reference with the same per-op rounding is not reproducible
    # (fusion may keep wider intermediates), so the bound covers any intermediate precision.
    "cg_fma_where": ("mx.where(a > b, a * b - c, mx.maximum(a, c) + mx.abs(b))",
                     lambda a, b, c: np.where(a > b, a * b - c, np.maximum(a, c) + np.abs(b)),
                     lambda a, b, c: 3 * (np.abs(a * b) + np.abs(c) + np.abs(a) + np.abs(b))),
    "cg_poly": ("(a * a + b) * c - a", lambda a, b, c: (a * a + b) * c - a,
                lambda a, b, c: 4 * ((a * a + np.abs(b)) * np.abs(c) + np.abs(a))),
    "cg_minmax": ("mx.minimum(mx.maximum(a, b), c) * 2 - mx.negative(b)",
                  lambda a, b, c: np.minimum(np.maximum(a, b), c) * 2 + b,
                  lambda a, b, c: 2 * (2 * np.abs(np.minimum(np.maximum(a, b), c)) + np.abs(b))),
    "cg_cast": ("(a.astype(mx.float32) * b.astype(mx.float32) + c).astype(a.dtype)",
                lambda a, b, c: a * b + c, lambda a, b, c: 2 * (np.abs(a * b) + np.abs(c))),
    "cg_square_div": ("mx.square(a - b) / (mx.abs(c) + 1)", lambda a, b, c: (a - b) ** 2 / (np.abs(c) + 1),
                      lambda a, b, c: 6 * (np.abs(a) + np.abs(b)) ** 2 / (np.abs(c) + 1)),
}


def comp_gen(name):
    def g(ctx: G.Ctx) -> Case:
        d = _fdt(ctx, 0.5)
        nd = int(ctx.choice([1, 2, 3, 4]))
        shape = [int(ctx.choice([1, 2, 3, 5, 8, 31, 32, 33, 64, 65, 255, 257])) for _ in range(nd)]
        while math.prod(shape) > (1 << 20):
            shape[int(np.argmax(shape))] //= 2
        ins, views = {}, {}
        for n in ("a", "b", "c"):
            sh = list(shape)
            if ctx.coin(0.4):          # broadcast operand of lower rank / size-1 dims
                for j in range(nd):
                    if ctx.coin(0.5):
                        sh[j] = 1
                if ctx.coin(0.3):
                    sh = sh[int(ctx.rng.integers(0, nd)):]
            base, ops = G.layout_for(ctx, tuple(sh), allow=("contig", "transpose", "slice", "flip", "broadcast"))
            ins[n] = D.round_to(ctx.rng.standard_normal(int(math.prod(base))) * float(ctx.choice([1.0, 10.0])), d).reshape(base)
            views[n] = ops
        return _case(name, d, ins, views=views, tag=name)
    return g


def comp_ref(name):
    fn = COMPILED[name][1]

    def r(x, p, c):
        return [fn(x["a"], x["b"], x["c"])]
    return r


def comp_bound(name):
    mag = COMPILED[name][2]

    def b(x, r, c, i):
        with np.errstate(all="ignore"):
            return D.u(c.dtype) * mag(x["a"], x["b"], x["c"]) + 4 * D.ulp(r, c.dtype)
    return b


# ----------------------------------------------------------------------------- registration

def _reg(name, family, gen, code, ref, check, weight=1.0, dtypes=FL):
    register(OpSpec(name, LIB, family, gen, mkcall(LIB, code), ref, check, code=code, weight=weight, dtypes=dtypes))


def build():
    _reg("block_masked_mm", "masked_mm", bmm_gen,
         "mx.block_masked_mm(a, b, p['bs'], mo if p['mo'] else None, ml if p['mops'] else None, mr if p['mops'] else None)",
         bmm_ref, float_check(bmm_bound), weight=2.0)
    _reg("segmented_mm", "segmented", seg_gen, SEG_CODE, seg_ref, float_check(seg_bound), weight=1.5)
    _reg("gather_mm", "gather_mm", gmm_gen, GMM_CODE, gmm_ref, float_check(gmm_bound), weight=1.5)
    for nd in (1, 2, 3):
        _reg(f"conv_transpose{nd}d", "conv_t", convt_gen(nd), convt_code(nd), convt_ref, float_check(convt_bound),
             weight=1.0)
    _reg("conv_general3d", "conv_t", convt_gen(3, general=True), convt_code(3, general=True), convt_ref,
         float_check(convt_bound), weight=1.0)
    _reg("fp_dequantize", "fp_quant", fpdeq_gen, FPDEQ_CODE, fpdeq_ref, exact_check(), weight=0.7)
    _reg("fp_quantize", "fp_quant", fprt_gen, FPRT_CODE, fprt_ref, float_check(fprt_bound), weight=0.7)
    _reg("fp_quantized_matmul", "fp_quant", fpqmm_gen(False), FPQMM_CODE, fpqmm_ref, float_check(fpqmm_bound), weight=1.0)
    _reg("fp_gather_qmm", "fp_quant", fpqmm_gen(True), FPGQMM_CODE, fpqmm_ref, float_check(fpqmm_bound), weight=1.0)
    _reg("hadamard_transform", "hadamard", had_gen, "mx.hadamard_transform(x, scale=p['scale'])", had_ref,
         float_check(had_bound), weight=1.0)
    _reg("cross_entropy", "xent", xent_gen, "mx.fast.cross_entropy(x, t)", xent_ref,
         float_check(xent_bound, out_dtype="float32"), weight=1.0)
    _reg("median", "stats", stats_gen("median"), "mx.median(x, axis=p['axis'], keepdims=p['keepdims'])",
         median_ref, median_check, weight=0.7)
    _reg("minmax", "stats", stats_gen("minmax"), "mx.minmax(x, axis=p['axis'], keepdims=p['keepdims'])",
         minmax_ref, exact_check(), weight=0.7)
    _reg("count_nonzero", "stats", stats_gen("count_nonzero"),
         "mx.count_nonzero(x, axis=p['axis'], keepdims=p['keepdims'])", cnz_ref, exact_check(), weight=0.5)
    for nm, (code, _, _) in SHAPE_OPS.items():
        # kron/outer multiply: one correctly rounded product per element (bound 0, plus
        # cmp_float's flush slack for float32 / bfloat16 subnormal products flushed by the GPU)
        chk = float_check(lambda x, r, c, i: 0.0) if nm in ("kron", "outer") else exact_check()
        _reg(nm, "shape", shape_gen(nm), code, shape_ref(nm), chk, weight=0.3)
    for nm, (code, _, _) in CPLX.items():
        full = f"(lambda z, z2: (lambda o: (mx.real(o), mx.imag(o)))({code}))(re + 1j * im, re2 + 1j * im2)"
        _reg(nm, "complex", cplx_gen(nm), full, cplx_ref(nm), float_check(cplx_bound(nm)), weight=0.4,
             dtypes=("float32",))
    for nm, (code, _, _) in COMPILED.items():
        full = f"mx.compile(lambda a, b, c: {code})(a, b, c)"
        _reg(nm, "compiled", comp_gen(nm), full, comp_ref(nm), float_check(comp_bound(nm)), weight=0.4)
