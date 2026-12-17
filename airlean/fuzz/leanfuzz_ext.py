"""Extended element extractors for `lake exe fuzzcheck` (`lean/AIRLean/Fuzz/OpsExt.lean`).

Covers exact/unary/activation float ops, binary/ternary float ops, mixed-dtype `promote_*` ops,
reductions (`prod`, `cumprod`, `var`, `std`, `norm`), MLX compiled graphs (`cg_*`), shape/cast/
quant/pooling/conv-transpose/embedding ops, and MLX & PyTorch complex ops (`c_*`, `cu_*`,
`polar`, `complex_abs`).
"""
from __future__ import annotations

import math

import numpy as np

from . import dtypes as D
from .leanfuzz import _bcast_pick, _row, hx, hxs, vals
from .leanfuzz_move import _eff_odt, _enc1


# ----------------------------------------------------------------------------- unary / binary / ternary

def _unary(case, x, i, w, out):
    xv = np.broadcast_to(np.asarray(x["x"]), out.shape)[w]
    f = {"x": hx(xv)}
    p = case.params or {}
    if case.op == "threshold":
        f["t"] = hx(p["t"])
        f["v"] = hx(p["v"])
    elif case.op == "logit" and p.get("eps") is not None:
        f["eps"] = hx(p["eps"])
    return f


def _binary(case, x, i, w, out):
    a, b = _bcast_pick([x["x"], x["y"]], out.shape, w)
    if case.op == "ldexp":
        return {"x": hx(a), "y": str(int(b))}
    if case.op == "true_divide_int":
        odt = _eff_odt(case, out) or "float32"
        return {"x": str(int(a)), "y": str(int(b)), "odt": odt}
    return {"x": hx(a), "y": hx(b)}


def _glu(case, x, i, w, out):
    arr = np.asarray(x["x"])
    half = arr.shape[-1] // 2
    wa = w[:-1] + (w[-1],)
    wb = w[:-1] + (w[-1] + half,)
    return {"x": hx(arr[wa]), "y": hx(arr[wb])}


def _lerp(case, x, i, w, out):
    a, b, wt = _bcast_pick([x["x"], x["y"], x["w"]], out.shape, w)
    return {"x": hx(a), "y": hx(b), "w": hx(wt)}


def _addc(case, x, i, w, out):
    a, t1, t2 = _bcast_pick([x["x"], x["y"], x["z"]], out.shape, w)
    return {"x": hx(a), "t1": hx(t1), "t2": hx(t2), "val": hx(case.params["v"])}


# ----------------------------------------------------------------------------- promote_*

def _cast_elem(v, out_dt: str):
    if out_dt == "bool":
        return bool(v)
    if out_dt in D.INTS:
        return int(D.int_wrap(np.array([int(v)], dtype=object), out_dt)[0])
    return float(D.round_to(np.array([float(v)], dtype=np.float64), out_dt)[0])


def _enc_dt(v, dt: str) -> str:
    if dt == "bool":
        return "1" if bool(v) else "0"
    if dt in D.INTS:
        return str(int(v))
    return hx(v)


def _promote(case, x, i, w, out):
    out_dt = case.dtype
    p = case.params or {}
    if case.op == "promote_where":
        c, a, b = _bcast_pick([x["cond"], x["x"], x["y"]], out.shape, w)
        return {
            "c": "1" if bool(c) else "0",
            "x": _enc_dt(_cast_elem(a, out_dt), out_dt),
            "y": _enc_dt(_cast_elem(b, out_dt), out_dt),
        }
    if p.get("mode") == "scalar":
        xv = np.broadcast_to(np.asarray(x["x"]), out.shape)[w]
        sv = p["scalar"]
        a, b = (sv, xv) if p.get("lhs_scalar") else (xv, sv)
    else:
        a, b = _bcast_pick([x["x"], x["y"]], out.shape, w)
    return {
        "x": _enc_dt(_cast_elem(a, out_dt), out_dt),
        "y": _enc_dt(_cast_elem(b, out_dt), out_dt),
    }


# ----------------------------------------------------------------------------- reductions / scans

def _prod(case, x, i, w, out):
    p = case.params
    row = _row(x["x"], p["axis"], p["keepdims"], w)
    return {"x": vals(row, case.dtype)}


def _cumprod(case, x, i, w, out):
    a, p = x["x"], case.params
    ax = p["axis"] % a.ndim
    sel = tuple(slice(None) if d == ax else w[d] for d in range(a.ndim))
    line = a[sel]
    j = w[ax]
    rev = p.get("reverse", False)
    inc = p.get("inclusive", True)
    seg = line[j if inc else j + 1:] if rev else line[:j + 1 if inc else j]
    return {"x": vals(seg, case.dtype)}


def _var_std(case, x, i, w, out):
    p = case.params
    row = _row(x["x"], p["axis"], p["keepdims"], w)
    return {"x": hxs(row), "ddof": str(int(p["ddof"]))}


def _norm(case, x, i, w, out):
    p = case.params
    row = _row(x["x"], p["axis"], p["keepdims"], w)
    o = p["ord"]
    ord_s = "inf" if (isinstance(o, float) and math.isinf(o) and o > 0) else str(int(o))
    if ord_s not in ("1", "2", "inf"):
        return None
    return {"x": hxs(row), "ord": ord_s}


# ----------------------------------------------------------------------------- compiled / shape / cast / quant

def _compiled(case, x, i, w, out):
    a, b, c = _bcast_pick([x["a"], x["b"], x["c"]], out.shape, w)
    return {"a": hx(a), "b": hx(b), "c": hx(c)}


def _kron(case, x, i, w, out):
    a = np.asarray(x["x"])
    b = a[:2]
    if b.size == 0 or a.size == 0:
        return None
    ia = tuple(w[d] // b.shape[d] for d in range(a.ndim))
    ib = tuple(w[d] % b.shape[d] for d in range(a.ndim))
    return {"x": _enc_dt(a[ia], case.dtype), "y": _enc_dt(b[ib], case.dtype)}


def _outer(case, x, i, w, out):
    a = np.asarray(x["x"])
    b = a[..., :3]
    if a.size == 0 or b.size == 0:
        return None
    af, bf = a.reshape(-1), b.reshape(-1)
    return {"x": _enc_dt(af[w[0]], case.dtype), "y": _enc_dt(bf[w[1]], case.dtype)}


def _slice_update(case, x, i, w, out):
    a = np.asarray(x["x"])
    p = case.params
    st, h = int(p["st"]), int(p["h"])
    h_eff = min(h, a.shape[0])
    if st <= w[0] < st + h_eff:
        src = a[(w[0] - st,) + w[1:]]
        if case.dtype in D.INTS:
            upd = int(D.int_wrap(np.array([int(src) * 2], dtype=object), case.dtype)[0])
        else:
            upd = float(D.round_to(np.array([float(src) * 2.0], dtype=np.float64), case.dtype)[0])
        return {"self": _enc_dt(a[w], case.dtype), "w": "0", "ti": "0", "v": _enc_dt(upd, case.dtype)}
    return {"self": _enc_dt(a[w], case.dtype), "w": "0", "ti": "", "v": ""}


def _astype(case, x, i, w, out):
    p = case.params
    src, dst = p["src"], p["dst"]
    v = np.asarray(x["x"])[w]
    return {"dt": src, "odt": dst, "x": _enc_dt(v, src)}


def _fp_dequantize(case, x, i, w, out):
    from .ops_mlx_extra import fp_decode
    v = fp_decode(case.inputs["wq"], case.inputs["sc"], case.params["mode"])[w]
    return {"x": hx(v)}


def _embedding(case, x, i, w, out):
    odt = _eff_odt(case, out)
    if odt is None:
        return None
    idx = int(np.asarray(x["i"])[w[:-1]])
    W = np.asarray(x["w"])
    if not (0 <= idx < W.shape[0]):
        return None
    v = W[idx, w[-1]]
    return {"odt": odt, "x": _enc1(v, odt)}


# ----------------------------------------------------------------------------- pooling / conv_transpose

def _avg_pool(case, x, i, w, out):
    X, p = np.asarray(x["x"]), case.params
    nd = len(p["k"])
    sp_in = X.shape[-nd:]
    o = w[-nd:]
    prefix = w[:-nd]
    vals_in = []
    full_k = 1
    for d in range(nd):
        full_k *= p["k"][d]
    # Collect in-bounds taps and count padded taps within [0 - pad, sp_in + pad)
    in_bounds = []
    eff_k = 1
    ranges = []
    for d in range(nd):
        start = o[d] * p["st"][d] - p["pad"][d]
        end = min(start + p["k"][d], sp_in[d] + p["pad"][d])
        pool_size = end - start
        start_clamped = max(start, 0)
        end_clamped = min(end, sp_in[d])
        ranges.append((start_clamped, end_clamped, pool_size))
        eff_k *= pool_size
    for pos in np.ndindex(*[max(0, e - s) for s, e, _ in ranges]):
        coords = tuple(s + idx for (s, _, _), idx in zip(ranges, pos))
        in_bounds.append(X[prefix + coords])
    if p.get("div") is not None:
        denom = float(p["div"])
    elif p.get("cip"):
        denom = float(eff_k)
    else:
        denom = float(len(in_bounds))
    if denom <= 0 or not in_bounds:
        return None
    vals_in = np.asarray(in_bounds, dtype=np.float64)
    return {"x": hxs(vals_in), "denom": hx(denom)}


def _adaptive_window(in_sz: int, out_sz: int, idx: int) -> tuple[int, int]:
    start = (idx * in_sz) // out_sz
    end = ((idx + 1) * in_sz + out_sz - 1) // out_sz
    return start, end


def _adaptive_pool(case, x, i, w, out):
    X, p = np.asarray(x["x"]), case.params
    o_sizes = p["o"]
    nd = len(o_sizes)
    sp_in = X.shape[-nd:]
    prefix = w[:-nd]
    o = w[-nd:]
    sl = tuple(slice(*_adaptive_window(sp_in[d], o_sizes[d], o[d])) for d in range(nd))
    win = X[prefix + sl].reshape(-1)
    if win.size == 0:
        return None
    if case.op.startswith("adaptive_max"):
        return {"x": hxs(win)}
    return {"x": hxs(win), "denom": hx(float(win.size))}


def _conv_t(case, x, i, w, out):
    X, W, p = np.asarray(x["x"]), np.asarray(x["w"]), case.params
    if case.lib == "mlx":
        from .ops_mlx_extra import _convt_params
        st, pad_lo, _pad_hi, kdil, idil, flip = _convt_params(p, W)
        groups = p["groups"]
        nd = X.ndim - 2
        n, o, co = w[0], w[1:-1], w[-1]
        ks, cg = W.shape[1:-1], W.shape[-1]
        og = W.shape[0] // groups
        g = co // og
        xs, ws = [], []
        for kp in np.ndindex(*ks):
            pos = []
            for d in range(nd):
                q = o[d] * st[d] + kp[d] * kdil[d] - pad_lo[d]
                ok = q >= 0 and q % idil[d] == 0 and q // idil[d] < X.shape[1 + d]
                pos.append(q // idil[d] if ok else None)
            if all(t is not None for t in pos):
                wkp = tuple(ks[d] - 1 - kp[d] for d in range(nd)) if flip else kp
                xs.append(X[(n,) + tuple(pos)][g * cg:(g + 1) * cg])
                ws.append(W[(co,) + wkp])
        a = np.concatenate(xs) if xs else np.zeros(1)
        b = np.concatenate(ws) if ws else np.zeros(1)
        return {"a": hxs(a), "b": hxs(b)}
    # PyTorch conv_transpose{1,2,3}d: X (N, Cin, *sp), W (Cin, Cout/g, *k)
    nd = X.ndim - 2
    groups = p["g"]
    n, co, o = w[0], w[1], w[2:]
    ks = W.shape[2:]
    cin_g = W.shape[0] // groups
    cout_g = W.shape[1]
    g = co // cout_g
    co_in_g = co % cout_g
    xs, ws = [], []
    for kp in np.ndindex(*ks):
        pos = []
        for d in range(nd):
            q = o[d] + p["pad"][d] - kp[d] * p["dil"][d]
            ok = q >= 0 and q % p["st"][d] == 0 and q // p["st"][d] < X.shape[2 + d]
            pos.append(q // p["st"][d] if ok else None)
        if all(t is not None for t in pos):
            xs.append(X[(n, slice(g * cin_g, (g + 1) * cin_g)) + tuple(pos)])
            ws.append(W[(slice(g * cin_g, (g + 1) * cin_g), co_in_g) + kp])
    a = np.concatenate(xs) if xs else np.zeros(0)
    b = np.concatenate(ws) if ws else np.zeros(0)
    if p.get("bias"):
        a = np.append(a, 1.0)
        b = np.append(b, x["b"][co])
    if a.size == 0:
        a, b = np.zeros(1), np.zeros(1)
    return {"a": hxs(a), "b": hxs(b)}


# ----------------------------------------------------------------------------- complex ops

def _cu_mlx(case, x, i, w, out):
    return {"re": hx(x["re"][w]), "im": hx(x["im"][w]), "part": str(i)}


def _cplx_mlx(case, x, i, w, out):
    op = case.op
    if op == "c_abs":
        return {"re": hx(x["re"][w]), "im": hx(x["im"][w])}
    if op in ("c_multiply", "c_divide"):
        return {
            "re": hx(x["re"][w]), "im": hx(x["im"][w]),
            "re2": hx(x["re2"][w]), "im2": hx(x["im2"][w]),
            "part": str(i),
        }
    if op == "c_sum":
        return {"re": hxs(x["re"][w]), "im": hxs(x["im"][w]), "part": str(i)}
    if op == "c_cumsum":
        j = w[-1]
        pre = w[:-1]
        return {"re": hxs(x["re"][pre][:j + 1]), "im": hxs(x["im"][pre][:j + 1]), "part": str(i)}
    if op == "c_matmul":
        r_, c_ = w[-2], w[-1]
        return {
            "re": hxs(x["re"][r_, :]), "im": hxs(x["im"][r_, :]),
            "re2": hxs(x["re2"][c_, :]), "im2": hxs(x["im2"][c_, :]),
            "part": str(i),
        }
    return None


def _cplx_torch(case, x, i, w, out):
    op = case.op
    if op in ("polar", "complex_abs"):
        a, b = _bcast_pick([x["x"], x["y"]], out.shape, w)
        return {"a": hx(a), "b": hx(b)}
    if op in ("c_mul", "c_conj_mul", "c_div"):
        return {"a": hx(x["a"][w]), "b": hx(x["b"][w]), "c": hx(x["c"][w]), "e": hx(x["e"][w])}
    if op in ("c_sum", "c_mean", "c_prod"):
        return {"a": hxs(x["a"][w]), "b": hxs(x["b"][w])}
    if op == "c_cumsum":
        j = w[-1]
        pre = w[:-1]
        return {"a": hxs(x["a"][pre][:j + 1]), "b": hxs(x["b"][pre][:j + 1])}
    if op == "c_matmul":
        r_, c_ = w[-2], w[-1]
        return {"a": hxs(x["a"][r_, :]), "b": hxs(x["b"][r_, :]), "c": hxs(x["c"][:, c_]), "e": hxs(x["e"][:, c_])}
    return {"a": hx(x["a"][w]), "b": hx(x["b"][w])}


def _cplx_dispatch(case, x, i, w, out):
    if case.lib == "mlx":
        return _cplx_mlx(case, x, i, w, out)
    return _cplx_torch(case, x, i, w, out)


# ----------------------------------------------------------------------------- registry table

EXT_EXTRACT = {
    # Exact unary
    "ceil": _unary, "floor": _unary, "round": _unary, "trunc": _unary,
    "sign": _unary, "sgn": _unary, "frac": _unary, "isfinite": _unary, "signbit": _unary,
    # Unary & activation float ops
    "relu": _unary, "relu6": _unary, "hardtanh": _unary, "hardshrink": _unary,
    "softshrink": _unary, "leaky_relu": _unary, "hardsigmoid": _unary, "hardswish": _unary,
    "sin": _unary, "cos": _unary, "sinh": _unary, "cosh": _unary, "tanh": _unary,
    "sigmoid": _unary, "expit": _unary, "silu": _unary, "elu": _unary, "celu": _unary,
    "selu": _unary, "softplus": _unary, "log_sigmoid": _unary, "mish": _unary,
    "gelu_tanh": _unary, "log1p": _unary, "log2": _unary, "log10": _unary, "exp2": _unary,
    "arctan": _unary, "arcsin": _unary, "arccos": _unary, "arcsinh": _unary,
    "arccosh": _unary, "arctanh": _unary, "tanhshrink": _unary, "softsign": _unary,
    "threshold": _unary, "rrelu_eval": _unary, "prelu": _unary, "rad2deg": _unary,
    "logit": _unary, "entr": _unary, "sinc": _unary,
    # Binary & ternary float ops
    "floor_divide": _binary, "fmod": _binary, "hypot": _binary, "arctan2": _binary,
    "atan2": _binary, "power": _binary, "float_power": _binary, "lerp": _lerp,
    "addcmul": _addc, "addcdiv": _addc, "copysign": _binary, "fmax": _binary,
    "fmin": _binary, "heaviside": _binary, "isclose": _binary, "ldexp": _binary,
    "true_divide_int": _binary, "xlogy": _binary, "xlog1py": _binary, "glu": _glu,
    # Mixed-dtype promotion ops
    "promote_add": _promote, "promote_sub": _promote, "promote_mul": _promote,
    "promote_maximum": _promote, "promote_minimum": _promote, "promote_where": _promote,
    # Reductions & scans
    "prod": _prod, "cumprod": _cumprod, "var": _var_std, "std": _var_std, "norm": _norm,
    # Compiled graphs
    "cg_fma_where": _compiled, "cg_poly": _compiled, "cg_minmax": _compiled,
    "cg_cast": _compiled, "cg_square_div": _compiled,
    # Shape, cast, quant, pooling, conv transpose, embedding
    "kron": _kron, "outer": _outer, "slice_update": _slice_update, "astype": _astype,
    "fp_dequantize": _fp_dequantize, "embedding": _embedding,
    "avg_pool1d": _avg_pool, "avg_pool2d": _avg_pool, "avg_pool3d": _avg_pool,
    "adaptive_avg_pool1d": _adaptive_pool, "adaptive_avg_pool2d": _adaptive_pool,
    "adaptive_avg_pool3d": _adaptive_pool,
    "adaptive_max_pool1d": _adaptive_pool, "adaptive_max_pool2d": _adaptive_pool,
    "adaptive_max_pool3d": _adaptive_pool,
    "conv_general3d": _conv_t, "conv_transpose1d": _conv_t,
    "conv_transpose2d": _conv_t, "conv_transpose3d": _conv_t,
    # Complex ops (MLX + PyTorch)
    "cu_exp": _cu_mlx, "cu_sin": _cu_mlx, "cu_cos": _cu_mlx, "cu_sinh": _cu_mlx,
    "cu_cosh": _cu_mlx, "cu_tan": _cu_mlx, "cu_tanh": _cu_mlx, "cu_log": _cu_mlx,
    "cu_log2": _cu_mlx, "cu_log10": _cu_mlx, "cu_log1p": _cu_mlx, "cu_rsqrt": _cu_mlx,
    "c_multiply": _cplx_mlx, "c_divide": _cplx_mlx,
    "c_abs": _cplx_dispatch, "c_sum": _cplx_dispatch,
    "c_cumsum": _cplx_dispatch, "c_matmul": _cplx_dispatch,
    "complex_abs": _cplx_torch, "polar": _cplx_torch, "c_angle": _cplx_torch,
    "c_mul": _cplx_torch, "c_conj_mul": _cplx_torch, "c_div": _cplx_torch,
    "c_reciprocal": _cplx_torch, "c_square": _cplx_torch, "c_pow2": _cplx_torch,
    "c_sgn": _cplx_torch, "c_sqrt": _cplx_torch, "c_rsqrt": _cplx_torch,
    "c_exp": _cplx_torch, "c_expm1": _cplx_torch, "c_log": _cplx_torch,
    "c_log1p": _cplx_torch, "c_log2": _cplx_torch, "c_sin": _cplx_torch,
    "c_cos": _cplx_torch, "c_tanh": _cplx_torch, "c_sigmoid": _cplx_torch,
    "c_mean": _cplx_torch, "c_prod": _cplx_torch,
}
