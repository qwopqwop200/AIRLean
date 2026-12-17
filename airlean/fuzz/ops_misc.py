"""FFT (MLX mx.fft.*, torch.fft.* on MPS) and MLX affine quantization.

FFT error model, per transformed line y (reference output restricted to the transformed axes):
    |err_k| <= ||err||_2 <= (40 (log2 N + 2) + 4 N) u ||y||_2      (u = float32 roundoff)
The 4 N u term covers Bluestein/chirp-z implementations whose chirp angles carry O(N u)
error for non-power-of-two sizes.  This is loose on purpose: it targets wrong/garbage
outputs (partial threadgroups, aliasing, wrong axes), not last-bit accuracy.

Quantization (affine, documented): s = (max - min)/(2^b - 1) per group, w ~ q s + bias.
    |dequantize(quantize(w)) - w| <= s + 2^(b+1) u_d s + 4 u_d (|min| + |w|) + 2 ulp(w)
(one full step, which also admits implementations that shift the bias to make 0 exact).
quantized_matmul and gather_qmm are checked against x @ W_deq^T computed in float64, where W_deq
comes from the CPU-backend dequantize of the same packed weights (a documented, elementwise formula).
Their bound (`FormatBounds.affine_chunk`, `tree_abs`) scales with A' = sum_k |x_k| (|s| q_k + |b|),
not sum_k |x_k w_k|: MLX computes s * sum(x q) + b * sum(x) per chunk of a group, so s q and b
cancel after rounding when w = s q + b is small.
"""
from __future__ import annotations

import functools
import math

import numpy as np

from . import bounds_gen as bg
from . import dtypes as D
from . import gen as G
from .core import Case, OpSpec
from .opbase import acc_u, float_check, mkcall, register
from .tolerance import Mismatch, cmp_float

FFT_N = [1, 2, 3, 4, 5, 7, 8, 9, 15, 16, 17, 31, 32, 33, 63, 64, 65, 127, 128, 129, 255, 256, 257, 511, 512, 513,
         1023, 1024, 1025, 2047, 2048, 2049, 4095, 4096, 4097, 8192, 8193, 16384, 65536, 1021, 4093, 3 * 1024, 5 * 512, 7 * 256]


def fft_gen(name, lib):
    def g(ctx: G.Ctx) -> Case:
        nd = int(ctx.choice([1, 1, 2, 2, 3])) if name.endswith("n") or name.endswith("2") else int(ctx.choice([1, 2, 2, 3]))
        if name.endswith("2"):
            nd = max(nd, 2)
        shape = [int(ctx.choice([1, 2, 3, 4, 7, 8, 16, 33])) for _ in range(nd)]
        if name.endswith("n") or name.endswith("2"):
            k = 2 if name.endswith("2") else int(ctx.rng.integers(1, nd + 1))
            axes = sorted(ctx.rng.choice(nd, k, replace=False).tolist()) if not name.endswith("2") else [nd - 2, nd - 1]
            for a in axes:
                shape[a] = int(ctx.choice(FFT_N[:30]))
        else:
            axes = [int(ctx.rng.integers(nd)) if ctx.coin(0.3) else nd - 1]
            shape[axes[0]] = int(ctx.choice(FFT_N))
        while math.prod(shape) > (1 << 20):
            j = int(np.argmax(shape))
            shape[j] = max(1, shape[j] // 2)
        shape = tuple(shape)
        real_in = name.startswith("rfft") or name == "ihfft"
        herm_in = name.startswith("irfft") or name == "hfft"
        n_param = None
        if not (name.endswith("n") or name.endswith("2")) and ctx.coin(0.2):
            n_param = int(ctx.choice(FFT_N[:34]))
        if herm_in:
            # input = rfft of a real signal of logical length L (consistent Hermitian half-spectrum)
            L = list(shape)
            if n_param is not None:
                L[axes[-1]] = n_param
            sig = ctx.rng.standard_normal(tuple(L))
            spec = np.fft.rfftn(sig, axes=axes) if len(axes) > 1 else np.fft.rfft(sig, axis=axes[0])
            x = np.conj(spec).astype(np.complex64) if name == "hfft" else spec.astype(np.complex64)
            n_out = L[axes[-1]]
            base, ops = x.shape, []
            d_in = "complex64"
            p = {"axes": axes, "n": n_out}
        else:
            base, ops = G.layout_for(ctx, shape, allow=("contig", "transpose", "slice", "flip"))
            v = ctx.rng.standard_normal(int(np.prod(base)))
            if ctx.coin(0.1):
                v[ctx.rng.random(v.size) < 0.05] = float(ctx.choice([1e30, -1e30, 1e-30]))
            if real_in:
                x = D.round_to(v, "float32").reshape(base)
                d_in = "float32"
            else:
                vi = ctx.rng.standard_normal(int(np.prod(base)))
                x = (v + 1j * vi).astype(np.complex64).reshape(base)
                d_in = "complex64"
            p = {"axes": axes, "n": n_param}
        return Case(name, lib, "float32", {"x": x}, dtypes={"x": d_in}, views={"x": ops} if ops else {}, params=p,
                    tag=f"fft:{name}")
    return g


def fft_ref(x, p, c):
    a = np.asarray(x["x"])
    a = a.astype(np.complex128) if np.iscomplexobj(a) else a.astype(np.float64)
    nm = c.op
    axes = p["axes"]
    n = p.get("n")
    if nm in ("fft", "ifft", "rfft", "irfft", "hfft", "ihfft"):
        f = getattr(np.fft, nm)
        return [f(a, n=n, axis=axes[0])]
    if nm in ("fft2", "ifft2", "fftn", "ifftn", "rfft2", "rfftn"):
        f = getattr(np.fft, nm.replace("2", "n"))
        return [f(a, axes=axes)]
    if nm in ("irfft2", "irfftn"):
        s = [a.shape[ax] for ax in axes]
        s[-1] = n
        return [np.fft.irfftn(a, s=s, axes=axes)]
    raise ValueError(nm)


def fft_check(got, variants, case):
    ref = variants[0][1][0]
    g = np.asarray(got[0])
    if g.shape != ref.shape:
        return [Mismatch("shape", note=f"{g.shape} vs {ref.shape}")]
    axes = [a % ref.ndim for a in case.params["axes"]]
    N = int(np.prod([ref.shape[a] for a in axes])) if axes else 1
    if case.op.startswith("rfft"):
        N *= 2      # the output keeps n // 2 + 1 of the n points transformed along the last axis
    u = D.u("float32")
    with np.errstate(all="ignore"):
        fin = np.where(np.isfinite(ref), ref, 0)
        nrm = np.sqrt(np.sum(np.abs(fin) ** 2, axis=tuple(axes), keepdims=True))
        if case.op.startswith("rfft") or case.op.startswith("irfft"):
            # real transforms may pack two real lines into one complex FFT ("two-for-one"), which
            # couples the rounding error of a line to its partner's magnitude: use the max line norm
            nrm = np.max(nrm) * np.ones_like(nrm) if nrm.size else nrm
        Nin = max(N, int(np.prod([variants[0][0]["x"].shape[a] for a in axes])) if axes else 1)
        bound = (40 * (math.log2(max(Nin, 2)) + 2) + 4 * Nin) * u * nrm * (2.0 if case.op.startswith("rfft") else 1.0)
        bound = np.broadcast_to(bound, ref.shape) + 1e-30
    loose = None
    big = np.max(np.abs(variants[0][0]["x"])) if variants[0][0]["x"].size else 0
    if big > 1e20:   # overflow of intermediate sums is order dependent
        loose = np.ones(ref.shape, bool) * (np.max(np.abs(fin)) * 8 >= D.max_finite("float32"))
    return cmp_float(g, ref, bound, "float32", loose=loose)


# ----------------------------------------------------------------------------- quantization (MLX)

QB = [2, 3, 4, 5, 6, 8]


def _group_vals(ctx, rows, cols, gs, d):
    n = rows * cols
    kind = ctx.choice(["normal", "negative", "positive", "offset", "const", "mixed", "special"])
    if kind == "normal":
        v = ctx.rng.standard_normal(n)
    elif kind == "negative":
        v = -np.abs(ctx.rng.standard_normal(n)) - float(ctx.choice([0.0, 1.0, 100.0]))
    elif kind == "positive":
        v = np.abs(ctx.rng.standard_normal(n)) + float(ctx.choice([0.0, 1.0, 100.0]))
    elif kind == "offset":
        v = float(ctx.choice([-1000.0, -10.0, 10.0, 1000.0])) + ctx.rng.standard_normal(n)
    elif kind == "const":
        v = np.repeat(ctx.rng.standard_normal(n // gs), gs)
    elif kind == "mixed":   # every group gets its own sign/offset pattern
        g = n // gs
        off = ctx.rng.choice([-50.0, -1.0, 0.0, 1.0, 50.0], g)
        v = np.repeat(off, gs) + ctx.rng.standard_normal(n) * np.repeat(ctx.rng.choice([1e-3, 1.0, 10.0], g), gs)
    else:
        v = ctx.rng.standard_normal(n) * np.exp2(ctx.rng.integers(-10, 10, n))
    return D.round_to(v, d).reshape(rows, cols)


def quant_gen(ctx: G.Ctx) -> Case:
    d = ctx.choice(["float32", "float16", "bfloat16"], p=[0.5, 0.25, 0.25])
    gs = int(ctx.choice([32, 64, 128]))
    bits = int(ctx.choice(QB))
    rows = int(ctx.choice([1, 2, 3, 7, 8, 33, 64, 257]))
    cols = gs * int(ctx.choice([1, 2, 3, 5, 8, 16, 33]))
    w = _group_vals(ctx, rows, cols, gs, d)
    lead = ()
    if ctx.coin(0.2):
        lead = (int(ctx.choice([2, 3])),)
        w = np.stack([w] * lead[0]) + D.round_to(ctx.rng.standard_normal((lead[0], 1, 1)), d)
        w = D.round_to(w.astype(np.float64), d)
    return Case("quantize", "mlx", d, {"w": w}, params={"group_size": gs, "bits": bits}, tag="quant")


def quant_ref(x, p, c):
    return [x["w"]]


def quant_bound(x, r, c, i):
    w = x["w"]
    gs, b = c.params["group_size"], c.params["bits"]
    d = c.dtype
    sh = w.shape
    g = w.reshape(sh[:-1] + (sh[-1] // gs, gs))
    mx_, mn = g.max(axis=-1, keepdims=True), g.min(axis=-1, keepdims=True)
    s = (mx_ - mn) / (2 ** b - 1)
    u = D.u(d)
    bound = s * (1.0 + 2 ** (b + 1) * u) + 4 * u * (np.abs(mn) + np.abs(g)) + 2 * D.ulp(g, d)
    return bound.reshape(sh)


def qmm_gen(ctx: G.Ctx) -> Case:
    import mlx.core as mx
    d = ctx.choice(["float32", "float16", "bfloat16"], p=[0.5, 0.25, 0.25])
    gs = int(ctx.choice([32, 64, 128]))
    bits = int(ctx.choice([2, 3, 4, 5, 6, 8]))
    K = gs * int(ctx.choice([1, 2, 3, 4, 8, 16, 33]))
    N = int(ctx.choice([1, 7, 8, 16, 32, 33, 64, 65, 128, 129, 512, 4097]))
    M = int(ctx.choice([1, 1, 2, 3, 6, 8, 9, 16, 17, 33, 64, 129]))
    while M * N * K > (1 << 25):
        N = max(1, N // 2)
    transpose = bool(ctx.coin(0.75))
    wshape = (N, K) if transpose else (K, N)
    if not transpose and (N % gs != 0):
        N = gs * max(1, N // gs)
        wshape = (K, N)
    W = _group_vals(ctx, wshape[0], wshape[1], gs, d)
    with mx.stream(mx.cpu):
        Wm = mx.array(W.astype(np.float32)).astype(getattr(mx, d))
        wq, sc, bi = mx.quantize(Wm, group_size=gs, bits=bits)
        deq = mx.dequantize(wq, sc, bi, group_size=gs, bits=bits)
        mx.eval(wq, sc, bi, deq)
        tof = lambda a: np.array(a.astype(mx.float32)) if a.dtype == mx.bfloat16 else np.array(a)
        wq_np, sc_np, bi_np, deq_np = np.array(wq), tof(sc), tof(bi), tof(deq.astype(mx.float32))
    batch = () if ctx.coin(0.7) else (int(ctx.choice([2, 3])),)
    x = D.round_to(ctx.rng.standard_normal(batch + (M, K)), d)
    p = {"group_size": gs, "bits": bits, "transpose": transpose}
    c = Case("quantized_matmul", "mlx", d, {"x": x, "wq": wq_np, "sc": sc_np, "bi": bi_np},
             dtypes={"wq": "uint32", "sc": d, "bi": d}, params=p, tag="qmm")
    c._deq = deq_np.astype(np.float64)
    return c


def gqmm_gen(ctx: G.Ctx) -> Case:
    """gather_qmm in affine mode: w (E, N, K) or (E, K, N) with general lhs/rhs indices
    (x (B, M, K)), sorted rhs indices (x (T, 1, K), the MoE layout), or lhs_indices omitted and
    x (T, 1, K) broadcast against sorted rhs_indices (T, 1): out[i, j] = x[j] @ w[ri[i]]."""
    import mlx.core as mx
    d = ctx.choice(["float32", "float16", "bfloat16"], p=[0.5, 0.25, 0.25])
    gs = int(ctx.choice([32, 64, 128]))
    bits = int(ctx.choice([2, 3, 4, 5, 6, 8]))
    K = gs * int(ctx.choice([1, 2, 3, 4, 8]))
    E = int(ctx.choice([1, 2, 4, 8]))
    transpose = bool(ctx.coin(0.6))
    N = int(ctx.choice([8, 16, 32, 33, 64, 65, 128, 257])) if transpose else gs * int(ctx.choice([1, 2, 3]))
    rows, cols = (N, K) if transpose else (K, N)
    W = np.stack([_group_vals(ctx, rows, cols, gs, d) for _ in range(E)])
    with mx.stream(mx.cpu):
        wq, sc, bi = mx.quantize(mx.array(W.astype(np.float32)).astype(getattr(mx, d)), group_size=gs, bits=bits)
        mx.eval(wq, sc, bi)
        tof = lambda a: np.array(a.astype(mx.float32)) if a.dtype == mx.bfloat16 else np.array(a)
        wq_np, sc_np, bi_np = np.array(wq), tof(sc), tof(bi)
    kind = ctx.choice(["general", "general", "sorted", "bcast"])
    if kind == "general":
        B, M, T = int(ctx.choice([1, 2, 4])), int(ctx.choice([1, 2, 3, 8, 33])), int(ctx.choice([1, 2, 5, 16]))
        x = D.round_to(ctx.rng.standard_normal((B, M, K)), d)
        li, ri = ctx.rng.integers(0, B, T), ctx.rng.integers(0, E, T)
    else:
        T = int(ctx.choice([4, 8, 16, 64] if kind == "sorted" else [4, 8, 16]))
        x = D.round_to(ctx.rng.standard_normal((T, 1, K)), d)
        li = np.arange(T)
        ri = np.sort(ctx.rng.integers(0, E, T))
        if kind == "bcast":
            ri = ri.reshape(T, 1)
    p = {"group_size": gs, "bits": bits, "transpose": transpose, "kind": kind, "sorted": kind != "general"}
    return Case("gather_qmm", "mlx", d, {"x": x, "wq": wq_np, "sc": sc_np, "bi": bi_np,
                                        "li": li.astype(np.uint32), "ri": ri.astype(np.uint32)},
                dtypes={"wq": "uint32", "sc": d, "bi": d, "li": "uint32", "ri": "uint32"}, params=p, tag=f"gqmm:{kind}")


def _qmm_eval(x, p, c, W=None):
    """x @ W (W_deq by default); with W given, |x| @ W."""
    X = x["x"]
    if W is None:
        W = _deq(c)
    else:
        X = np.abs(X)
    Wt = np.swapaxes(W, -1, -2) if p["transpose"] else W
    if c.op == "gather_qmm":
        li, ri = np.broadcast_arrays(np.asarray(x["li"], np.int64), np.asarray(x["ri"], np.int64))
        return np.matmul(X[li], Wt[ri])
    return np.matmul(X, Wt)


def qmm_ref(x, p, c):
    return [_qmm_eval(x, p, c)]


def _deq(c):
    deq = getattr(c, "_deq", None)
    if deq is None:   # recompute (e.g. after JSON round trip / minimisation)
        import mlx.core as mx
        p = c.params
        with mx.stream(mx.cpu):
            sc = mx.array(c.inputs["sc"]).astype(getattr(mx, c.dtype))
            bi = mx.array(c.inputs["bi"]).astype(getattr(mx, c.dtype))
            r = mx.dequantize(mx.array(c.inputs["wq"]), sc, bi, group_size=p["group_size"], bits=p["bits"]).astype(mx.float32)
            deq = np.array(r).astype(np.float64)
        c._deq = deq
    return deq


def unpack_q(wq, bits):
    """The integers q of MLX's packed weights (an LSB-first bit stream in little-endian uint32)."""
    b = np.unpackbits(np.ascontiguousarray(wq, dtype="<u4").view(np.uint8), axis=-1, bitorder="little")
    b = b.reshape(wq.shape[:-1] + (-1, bits))
    return b @ (1 << np.arange(bits))


@functools.lru_cache(maxsize=256)
def qmm_coef_max(K, m_max, u):
    """`bounds_gen.qmm_coef` (`affine_chunk` + `tree_abs` + `round_out`: the result is within this
    times A' when chunks of at most m terms share a scale) over every chunk length m <= m_max
    (the group size along K, or 1)."""
    return max(float(bg.qmm_coef(K, m, u)) for m in range(1, max(min(m_max, K), 1) + 1))


def qmm_bound(x, r, c, i):
    p = c.params
    K, gs = x["x"].shape[-1], p["group_size"]
    q = unpack_q(x["wq"], p["bits"])
    W = np.abs(np.repeat(x["sc"], gs, axis=-1)) * q + np.abs(np.repeat(x["bi"], gs, axis=-1))
    A = _qmm_eval(x, p, c, W=W)
    u = acc_u(c.dtype)
    # groups run along K only for transposed weights; otherwise every term has its own scale
    return bg.scaled(qmm_coef_max(K, gs if p["transpose"] else 1, u), A)


def dequant_gen(ctx: G.Ctx) -> Case:
    d = ctx.choice(["float16", "bfloat16", "float32"])
    gs = int(ctx.choice([32, 64, 128]))
    bits = int(ctx.choice([2, 3, 4, 8]))
    rows = int(ctx.choice([1, 2, 4, 16, 33]))
    K = gs * int(ctx.choice([1, 2, 4]))
    ng = K // gs
    w_per = 32 // math.gcd(32, bits)
    nwords = (K * bits + 31) // 32
    wq = ctx.rng.integers(0, 1 << 32, (rows, nwords), dtype=np.uint32)
    sc = D.round_to(ctx.rng.uniform(0.01, 2.0, (rows, ng)), d)
    bi = D.round_to(ctx.rng.uniform(-2.0, 2.0, (rows, ng)), d)
    _ = w_per
    return Case("dequantize", "mlx", d, {"wq": wq, "sc": sc, "bi": bi},
                dtypes={"wq": "uint32", "sc": d, "bi": d},
                params={"group_size": gs, "bits": bits}, tag=f"deq:b{bits}g{gs}")


def dequant_ref(x, p, c):
    gs = p["group_size"]
    q = unpack_q(c.inputs["wq"], p["bits"])
    sc = np.repeat(np.asarray(x["sc"], np.float64), gs, axis=-1)
    bi = np.repeat(np.asarray(x["bi"], np.float64), gs, axis=-1)
    return [sc * q + bi]


def dequant_bound(x, r, c, i):
    gs = c.params["group_size"]
    q = unpack_q(c.inputs["wq"], c.params["bits"])
    sc = np.repeat(np.abs(np.asarray(x["sc"], np.float64)), gs, axis=-1)
    bi = np.repeat(np.abs(np.asarray(x["bi"], np.float64)), gs, axis=-1)
    return 4 * acc_u(c.dtype) * (sc * q + bi) + 2 * D.ulp(r, c.dtype)


def build():
    mlx_names = ["fft", "ifft", "rfft", "irfft", "fft2", "ifft2", "rfft2", "irfft2", "fftn", "ifftn", "rfftn", "irfftn"]
    torch_names = mlx_names + ["hfft", "ihfft"]
    for lib, names in (("mlx", mlx_names), ("torch", torch_names)):
        for nm in names:
            if lib == "mlx":
                if nm in ("fft", "ifft", "rfft", "irfft"):
                    code = f"mx.fft.{nm}(x, n=p['n'], axis=p['axes'][0])"
                elif nm in ("irfft2", "irfftn"):
                    code = f"mx.fft.{nm}(x, s=[x.shape[a] for a in p['axes'][:-1]] + [p['n']], axes=p['axes'])"
                else:
                    code = f"mx.fft.{nm}(x, axes=p['axes'])"
            else:
                if nm in ("fft", "ifft", "rfft", "irfft", "hfft", "ihfft"):
                    code = f"torch.fft.{nm}(x, n=p['n'], dim=p['axes'][0])"
                elif nm in ("irfft2", "irfftn"):
                    code = f"torch.fft.{nm}(x, s=[x.shape[a] for a in p['axes'][:-1]] + [p['n']], dim=p['axes'])"
                else:
                    code = f"torch.fft.{nm}(x, dim=p['axes'])"
            register(OpSpec(nm, lib, "fft", fft_gen(nm, lib), mkcall(lib, code), fft_ref, fft_check, code=code,
                            weight=0.8, category="incorrect algorithm"))
    q = "mx.dequantize(*mx.quantize(w, group_size=p['group_size'], bits=p['bits']), group_size=p['group_size'], bits=p['bits'])"
    register(OpSpec("quantize", "mlx", "quant", quant_gen, mkcall("mlx", q), quant_ref, float_check(quant_bound),
                    code=q, weight=2.0))
    dq = "mx.dequantize(wq, sc, bi, group_size=p['group_size'], bits=p['bits'])"
    register(OpSpec("dequantize", "mlx", "quant", dequant_gen, mkcall("mlx", dq), dequant_ref, float_check(dequant_bound),
                    code=dq, weight=1.5))
    qm = ("mx.quantized_matmul(x, wq, sc, bi, transpose=p['transpose'], group_size=p['group_size'], bits=p['bits'])")
    register(OpSpec("quantized_matmul", "mlx", "quant", qmm_gen, mkcall("mlx", qm), qmm_ref, float_check(qmm_bound),
                    code=qm, weight=2.0))
    gq = ("mx.gather_qmm(x, wq, sc, bi, None if p['kind'] == 'bcast' else li, ri, transpose=p['transpose'], "
          "group_size=p['group_size'], bits=p['bits'], sorted_indices=p['sorted'])")
    register(OpSpec("gather_qmm", "mlx", "quant", gqmm_gen, mkcall("mlx", gq), qmm_ref, float_check(qmm_bound),
                    code=gq, weight=1.0))
