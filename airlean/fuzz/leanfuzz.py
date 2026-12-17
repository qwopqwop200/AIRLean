"""Lean decides fuzz CONFIRMED findings (docs/lean.md "Fuzz CONFIRMED decided by Lean").

A finding that triage would make CONFIRMED goes to `lake exe fuzzcheck`
(lean/AIRLean/Fuzz/Check.lean) first. For a few failing output elements (the worst one and the
mismatch's samples) this module sends the op name, the input values that element depends on
(binary64 bit patterns of the exact inputs), the GPU value and the float64 reference. Lean
recomputes the exact value (rationals; intervals for exp, log, sqrt) and the op's proved error
bound, and answers `confirmed`, `within` or `unchecked`; with the CPU backend's value of the
element (`cpu=`) it judges that value too. The fuzz gate (lean/AIRLean/Verdict/FuzzGate.lean)
keeps a finding CONFIRMED only if Lean confirms an element whose CPU value it finds within;
otherwise it is SUSPECT with `details.lean`.

The selection of the elements an output depends on (`EXTRACT`) is untrusted: Lean refuses
(`unchecked`) an element whose float64 reference is farther than B/16 from its exact value.
Ops without an extractor, or whose kind Lean does not model, give `unchecked`. A missing or
stale fuzzcheck, a crash, a timeout or an answer it cannot parse is a tool failure (ToolError,
exit 4).
"""
from __future__ import annotations

import struct

import numpy as np

from .. import leanexe
from ..errors import ToolError
from . import dtypes as D
from .core import logical_inputs

MAX_ELEMS = 6          # failing elements checked per finding
MAX_VALUES = 1 << 18   # input values per element (larger elements are not checked)


def hx(v) -> str:
    return struct.pack(">d", float(v)).hex()


def hxs(a) -> str:
    return ",".join(hx(v) for v in np.asarray(a, np.float64).reshape(-1))


def ints(a) -> str:
    return ",".join(str(int(v)) for v in np.asarray(a).reshape(-1))


def vals(a, d) -> str:
    """Values of an input of dtype d: integers as they are, floats as binary64 bits."""
    return ints(a) if d in D.INTS or d == "bool" else hxs(a)


# ----------------------------------------------------------------------------- extractors
# Each takes (case, x: logical inputs, i: output index, w: element index tuple, out: GPU output
# array) and returns the op's fields (strings), or None when the element is not extractable.

def _bcast_pick(arrs, shape, w):
    return [np.broadcast_to(a, shape)[w] for a in arrs]


def _mm(case, x, i, w, out):
    a, b = x["a"], x["b"]
    if a.ndim < 2 or b.ndim < 2:
        return None
    bs = np.broadcast_shapes(a.shape[:-2], b.shape[:-2])
    A = np.broadcast_to(a, bs + a.shape[-2:])[w[:-2]][w[-2], :]
    B = np.broadcast_to(b, bs + b.shape[-2:])[w[:-2]][:, w[-1]]
    f = {"a": hxs(A), "b": hxs(B)}
    if case.op == "addmm":
        f.update(c=hx(np.broadcast_to(x["c"], out.shape)[w]), alpha=hx(case.params["alpha"]),
                 beta=hx(case.params["beta"]))
    return f


def _gather_mm(case, x, i, w, out):
    a, b, ri = x["a"], x["b"], np.asarray(x["ri"], np.int64)
    ib, r, c = w[:-2], w[-2], w[-1]
    if case.params["kind"] == "lhs_none":
        A = a[..., r, :] if a.ndim == 2 else None
        e = int(ri[ib])
    else:
        li, ri2 = np.broadcast_arrays(np.asarray(x["li"], np.int64), ri)
        A = a[int(li[ib])][r, :]
        e = int(ri2[ib])
    return None if A is None else {"a": hxs(A), "b": hxs(b[e][:, c])}


def _segmented_mm(case, x, i, w, out):
    from .ops_mlx_extra import _segments
    seg = _segments(x, case.params)
    s, e = (int(v) for v in seg[w[:-2]])
    e = max(e, s)
    return {"a": hxs(x["a"][w[-2], s:e]), "b": hxs(x["b"][s:e, w[-1]])}


def _block_masked_mm(case, x, i, w, out):
    from .ops_mlx_extra import _expand
    a, b, p = x["a"], x["b"], case.params
    M, K, N = a.shape[-2], a.shape[-1], b.shape[-1]
    bs = np.broadcast_shapes(a.shape[:-2], b.shape[:-2])
    one = np.ones(bs + (1, 1))
    ML = _expand(x["ml"], p["bs"], M, K) if p["mops"] else one
    MR = _expand(x["mr"], p["bs"], K, N) if p["mops"] else one
    MO = _expand(x["mo"], p["bs"], M, N) if p["mo"] else one
    pick = lambda t, shp: np.broadcast_to(t, bs + shp)[w[:-2]]
    return {"a": hxs(pick(a, (M, K))[w[-2], :]), "b": hxs(pick(b, (K, N))[:, w[-1]]),
            "ml": hxs(pick(ML, (M, K))[w[-2], :]), "mr": hxs(pick(MR, (K, N))[:, w[-1]]),
            "mo": hx(pick(MO, (M, N))[w[-2], w[-1]])}


def _conv(case, x, i, w, out):
    """The receptive field of an output of ops_linalg.conv_ref_cl (padding as 0): pairs (x, w)
    over every tap and input channel of the group, plus (1, bias) for a torch bias."""
    p = case.params
    X, W = x["x"], x["w"]
    torch = case.lib == "torch"
    if torch:                       # to channels-last: x (N, *sp, C), w (Cout, *k, Cin/g)
        X, W = np.moveaxis(X, 1, -1), np.moveaxis(W, 1, -1)
        w = (w[0],) + tuple(w[2:]) + (w[1],)
    nd = X.ndim - 2
    n, o, co = w[0], w[1:-1], w[-1]
    ks, cg = W.shape[1:-1], W.shape[-1]
    og = W.shape[0] // p["groups"]
    g = co // og
    xs, ws = [], []
    for kp in np.ndindex(*ks):
        pos = []
        for d in range(nd):
            q = o[d] * p["stride"][d] + kp[d] * p["kdil"][d] - p["pad_lo"][d]
            ok = q >= 0 and q % p["idil"][d] == 0 and q // p["idil"][d] < X.shape[1 + d]
            pos.append(q // p["idil"][d] if ok else None)
        v = (X[(n,) + tuple(pos)][g * cg:(g + 1) * cg] if all(t is not None for t in pos)
             else np.zeros(cg))
        xs.append(v)
        ws.append(W[(co,) + kp])
    a, b = np.concatenate(xs), np.concatenate(ws)
    if torch and p.get("bias"):
        a, b = np.append(a, 1.0), np.append(b, x["bias"][co])
    f = {"a": hxs(a), "b": hxs(b)}
    if torch and nd == 2:
        # the tile window of ops_linalg._tile_bound: the receptive field widened by 4
        r = 4
        lo = [o[d] * p["stride"][d] - p["pad_lo"][d] - r for d in range(2)]
        hi = [o[d] * p["stride"][d] - p["pad_lo"][d] + (ks[d] - 1) * p["kdil"][d] + r for d in range(2)]
        sl = tuple(slice(max(lo[d], 0), max(min(hi[d] + 1, X.shape[1 + d]), 0)) for d in range(2))
        field = X[(n,) + sl + (slice(g * cg, (g + 1) * cg),)]
        f["xf"] = hxs(field) if field.size else hx(0.0)
    return f


def _grad_conv(case, x, i, w, out):
    """dw (output 1) and db (output 2) of a torch convolution as dot products: pairs (g, x) over
    the batch and every output position whose tap reads inside the input, and (g, 1) for db.
    dx (output 0) is not modelled."""
    p = case.params
    X, Gr = x["x"], x["g"]
    co = w[0]
    if i == 2:
        a = Gr[:, co].reshape(-1)
        return {"a": hxs(a), "b": hxs(np.ones(a.size))}
    if i != 1:
        return None
    ci = co // (Gr.shape[1] // p["G"]) * (X.shape[1] // p["G"]) + w[1]
    kp = w[2:]
    gs, xs = [], []
    for o in np.ndindex(*Gr.shape[2:]):
        q = tuple(o[d] * p["st"][d] + kp[d] * p["dil"][d] - p["pad"][d] for d in range(len(kp)))
        if all(0 <= q[d] < X.shape[2 + d] for d in range(len(kp))):
            gs.append(Gr[(slice(None), co) + o])
            xs.append(X[(slice(None), ci) + q])
    if not gs:
        return None
    return {"a": hxs(np.concatenate(gs)), "b": hxs(np.concatenate(xs))}


def _qmm_rows(case, x, w):
    """(the x row of output w, the expert index (gather ops) or None, the output column)."""
    X = x["x"]
    bi, r, c = w[:-2], w[-2], w[-1]
    if case.op in ("gather_qmm", "fp_gather_qmm"):
        li, ri = np.broadcast_arrays(np.asarray(x["li"], np.int64), np.asarray(x["ri"], np.int64))
        return X[int(li[bi])][r, :], int(ri[bi]), c
    bs = X.shape[:-2]
    return np.broadcast_to(X, bs + X.shape[-2:])[bi][r, :], None, c


def _qmm(case, x, i, w, out):
    from .ops_misc import unpack_q
    p = case.params
    xr, e, c = _qmm_rows(case, x, w)
    q = unpack_q(x["wq"], p["bits"])
    sc, bi_ = np.asarray(x["sc"], np.float64), np.asarray(x["bi"], np.float64)
    if e is not None:
        q, sc, bi_ = q[e], sc[e], bi_[e]
    gs = p["group_size"]
    if p["transpose"]:      # w (N, K), groups along K
        qq, ss, zz = q[c, :], np.repeat(sc[c, :], gs), np.repeat(bi_[c, :], gs)
    else:                   # w (K, N), groups along N
        qq, ss, zz = q[:, c], sc[:, c // gs], bi_[:, c // gs]
    return {"x": hxs(xr), "s": hxs(ss), "q": ints(qq), "z": hxs(zz)}


def _fp_qmm(case, x, i, w, out):
    from .ops_mlx_extra import fp_decode
    p = case.params
    xr, e, c = _qmm_rows(case, x, w)
    W = D.round_to(fp_decode(x["wq"], x["sc"], p["mode"]), case.dtype).astype(np.float64)
    if e is not None:
        W = W[e]
    col = W[c, :] if p["transpose"] else W[:, c]
    K = len(col)
    return {"x": hxs(xr), "s": hxs(col), "q": ints(np.ones(K, np.int64)), "z": hxs(np.zeros(K))}


def _int8mm(case, x, i, w, out):
    return {"a": hxs(x["x"][w[0], :]), "b": hxs(x["w"][w[1], :].astype(np.float64) * x["s"][w[1]])}


def _row(a, axis, keepdims, w):
    """The reduced values of output element w (numpy reduction semantics)."""
    if axis is None:
        return a.reshape(-1)
    axes = tuple(sorted(t % a.ndim for t in (axis if isinstance(axis, (tuple, list)) else (axis,))))
    keep = [d for d in range(a.ndim) if d not in axes]
    idx = list(w) if keepdims else None
    if not keepdims:
        it = iter(w)
        idx = [next(it) if d in keep else 0 for d in range(a.ndim)]
    sel = tuple(slice(None) if d in axes else idx[d] for d in range(a.ndim))
    return a[sel].reshape(-1)


def _axis(p):
    return p.get("axis", p.get("dim"))


def _reduce(case, x, i, w, out):
    p = case.params
    return {"x": vals(_row(x["x"], _axis(p), p.get("keepdims", p.get("kd", False)), w), case.dtype)}


def _scan(case, x, i, w, out):
    """The elements a scan output combines: its prefix (a suffix for reverse; exclusive scans
    leave out the element itself)."""
    p = case.params
    a = x["x"]
    ax = _axis(p) % a.ndim
    line = a[tuple(slice(None) if d == ax else w[d] for d in range(a.ndim))]
    j = w[ax]
    inc = p.get("inclusive", True)
    if p.get("reverse", False):
        seg = line[j:] if inc else line[j + 1:]
    else:
        seg = line[:j + 1] if inc else line[:j]
    return {"x": vals(seg, case.dtype)}


def _window(p, X, w):
    """The in-bounds positions (tuples) of the max_pool window of output w (torch semantics)."""
    nsp = len(p["k"])
    o = w[-nsp:]
    ranges = []
    for d in range(nsp):
        size = X.shape[X.ndim - nsp + d]
        st = o[d] * p["st"][d] - p["pad"][d]
        ranges.append([q for q in (st + j * p["dil"][d] for j in range(p["k"][d])) if 0 <= q < size])
    if not all(ranges):
        return []
    return [tuple(int(v) for v in t) for t in np.array(np.meshgrid(*ranges, indexing="ij")).reshape(nsp, -1).T]


def _pool(case, x, i, w, out):
    """max_pool window of output w (positions in the padding are left out)."""
    X = x["x"]
    lead = tuple(w[:-len(case.params["k"])])
    win = [X[lead + t] for t in _window(case.params, X, w)]
    return {"x": vals(np.array(win, np.float64), case.dtype)}


def _pool_idx(case, x, i, w, out):
    """The forward indices of grad_max_pool (output 1): the window and its flat positions."""
    if i != 1:
        return None
    X = x["x"]
    nsp = len(case.params["k"])
    lead = tuple(w[:-nsp])
    win = _window(case.params, X, w)
    return {"x": hxs([X[lead + t] for t in win]),
            "pos": ints([np.ravel_multi_index(t, X.shape[-nsp:]) for t in win])}


def _sort(case, x, i, w, out):
    p = case.params
    a = x["x"]
    ax = _axis(p) % a.ndim
    line = a[tuple(slice(None) if d == ax else w[d] for d in range(a.ndim))]
    index_out = case.op.startswith("argsort") or i == 1
    stable = p.get("stable", case.op == "u_sort")     # u_sort: torch.sort(stable=True)
    return {"x": vals(line, case.dtype), "j": str(w[ax]), "desc": "1" if p.get("descending", p.get("desc")) else "0",
            "stable": "1" if stable else "0", "what": "index" if index_out else "value"}


def _softmax(case, x, i, w, out):
    a = x["x"]
    ax = case.params["axis"] % a.ndim
    line = a[tuple(slice(None) if d == ax else w[d] for d in range(a.ndim))]
    return {"x": hxs(line), "j": str(w[ax])}


def _grad_act(case, x, i, w, out):
    xv, gv = _bcast_pick([x["x"], x["g"]], out.shape, w)
    return {"x": hx(xv), "g": hx(gv), "lo": hx(case.params["lo"]), "hi": hx(case.params["hi"])}


def _scatter_reduce(case, x, i, w, out):
    """Element w of scatter_reduce: its value, and the index and value lines that can reach it
    (MLX x.at[i]: the whole index vector; torch: the line of the index tensor along the axis)."""
    p, d = case.params, case.dtype
    a, ii, v = x["x"], np.asarray(x["i"]), x["v"]
    ax = p["axis"]
    if case.lib == "mlx":
        il, vl = ii.reshape(-1), v[(slice(None),) + tuple(w[1:])]
    elif any(w[t] >= ii.shape[t] for t in range(a.ndim) if t != ax):
        il, vl = ii[:0].reshape(-1), v[:0].reshape(-1)
    else:
        sel = tuple(slice(None) if t == ax else w[t] for t in range(a.ndim))
        il, vl = ii[sel], v[sel]
    return {"self": vals(np.asarray([a[w]]), d), "t": str(w[ax]), "n": str(a.shape[ax]), "i": ints(il),
            "v": vals(vl, d), "red": p["reduce"], "inc": "1" if p["include_self"] else "0"}


def _scatter_set(case, x, i, w, out):
    """x[idx] = v: the element (flat index w), the flat targets of the updates and their values."""
    from .ops_cov_mlx import _np_index
    a = np.asarray(x["x"])
    flat = np.arange(a.size).reshape(a.shape)[_np_index(x, case.params)]
    v = np.broadcast_to(np.asarray(x["v"]), flat.shape)
    return {"self": vals(np.asarray([a[w]]), case.dtype), "w": str(int(np.ravel_multi_index(w, a.shape))),
            "ti": ints(flat), "v": vals(v, case.dtype)}


def _group_norm(case, x, i, w, out):
    """The group of output w (channels of the group, then space) and the element's place in it."""
    p = case.params
    X = x["x"]
    cpg = X.shape[1] // p["G"]
    g = w[1] // cpg
    grp = X[w[0], g * cpg:(g + 1) * cpg]
    j = int(np.ravel_multi_index((w[1] - g * cpg,) + tuple(w[2:]), grp.shape))
    f = {"x": hxs(grp), "j": str(j), "eps": hx(p["eps"])}
    if p["aff"]:
        f.update(w=hx(x["w"][w[1]]), b=hx(x["b"][w[1]]))
    return f


def _irfft(case, x, i, w, out):
    """The input row of output w, its position, and the largest squared norm over the rows (the
    fuzzer's bound takes that maximum; Lean only widens its bound with it)."""
    ax = case.params["axis"]
    a, b = np.moveaxis(x["a"], ax, -1), np.moveaxis(x["b"], ax, -1)
    wl = list(w)
    j = wl.pop(ax)
    # as ops_mlx_grad.fft_vjp_bound computes it (in the input dtype)
    nrm2 = float(np.max(np.sum(x["a"] ** 2 + x["b"] ** 2, axis=ax)))
    return {"a": hxs(a[tuple(wl)]), "b": hxs(b[tuple(wl)]), "n": str(out.shape[ax]), "j": str(j), "nrm2": hx(nrm2)}


def _cu(case, x, i, w, out):
    re, im = _bcast_pick([x["re"], x["im"]], out.shape, w)
    return {"re": hx(re), "im": hx(im), "part": str(i)}


def _complex(case, x, i, w, out):
    a, b = _bcast_pick([x["a"], x["b"]], out.shape, w)
    return {"a": hx(a), "b": hx(b)}


def _sdpa(case, x, i, w, out):
    """Output (b, h, i, d) of attention: the query row, the keys and the value column of its kv
    head, and the mask row (`keep` 0/1, or the additive `am`)."""
    p = case.params
    q, k, v = x["q"], x["k"], x["v"]
    B, Nq, Tq, _ = q.shape
    Tkv = k.shape[2]
    bi, h, qi, d = w
    hk = h // (Nq // k.shape[1])
    f = {"q": hxs(q[bi, h, qi]), "k": hxs(k[bi, hk]), "v": hxs(v[bi, hk, :, d]), "scale": hx(p["scale"])}
    if p["mask"] == "causal":
        off = (Tkv - Tq) if case.lib == "mlx" else 0
        f["keep"] = ints(np.arange(Tkv) <= qi + off)
    elif p["mask"] in ("bool", "bool_fullmask"):
        f["keep"] = ints(np.broadcast_to(x["m"].astype(bool), (B, Nq, Tq, Tkv))[bi, h, qi])
    elif p["mask"] == "additive":
        f["am"] = hxs(np.broadcast_to(x["m"], (B, Nq, Tq, Tkv))[bi, h, qi])
    return f


def _quant(case, x, i, w, out):
    """dequantize(quantize(w)) at element w: its group (the `group_size` values of the last axis
    that share a scale) and the element's place in it."""
    gs = case.params["group_size"]
    W = x["w"]
    g0 = w[-1] // gs * gs
    return {"x": hxs(W[tuple(w[:-1])][g0:g0 + gs]), "j": str(w[-1] - g0), "bits": str(case.params["bits"])}


def _norm(case, x, i, w, out):
    """rms_norm / layer_norm over the last axis: the row of output w, its position, eps, and the
    weight and bias of the position."""
    p = case.params
    f = {"x": hxs(x["x"][tuple(w[:-1])]), "j": str(w[-1]), "eps": hx(p["eps"])}
    for k in ("w", "b"):
        if p.get(f"has_{k}"):
            f[k] = hx(np.broadcast_to(x[k], out.shape[-1:])[w[-1]])
    return f


def _scan_vjp(case, x, i, w, out):
    """The gradient of sum(cumsum(x) * c) at w: the cotangent line along the axis (ones for
    cot=ones), the position, inclusive and reverse."""
    p = case.params
    ax = p["axis"] % len(w)
    sel = tuple(slice(None) if d == ax else w[d] for d in range(len(w)))
    c = x["c"][sel] if p["cot"] == "dense" else np.ones(out.shape[ax])
    return {"c": hxs(c), "j": str(w[ax]), "inc": "1" if p["inc"] else "0", "rev": "1" if p["rev"] else "0"}


def _elem(case, x, i, w, out):
    names = [n for n in ("x", "y") if n in x]
    picks = _bcast_pick([x[n] for n in names], out.shape, w)
    return {n: vals(np.asarray([v]), case.dtype) for n, v in zip(names, picks)}


EXTRACT = {
    "matmul": _mm, "addmm": _mm, "gather_mm": _gather_mm, "segmented_mm": _segmented_mm,
    "block_masked_mm": _block_masked_mm, "conv1d": _conv, "conv2d": _conv, "grad_conv1d": _grad_conv,
    "quantized_matmul": _qmm, "gather_qmm": _qmm, "fp_quantized_matmul": _fp_qmm,
    "fp_gather_qmm": _fp_qmm, "weight_int8pack_mm": _int8mm,
    "sum": _reduce, "mean": _reduce, "max": _reduce, "min": _reduce, "argmax": _reduce,
    "argmin": _reduce, "u_sum": _reduce, "logsumexp": _reduce,
    "softmax": _softmax, "log_softmax": _softmax,
    "cumsum": _scan, "u_cumsum": _scan, "cummax": _scan, "cummin": _scan,
    "max_pool1d": _pool, "max_pool2d": _pool, "max_pool3d": _pool,
    "sort": _sort, "argsort": _sort, "sort_dt": _sort, "argsort_dt": _sort, "u_sort": _sort,
    "sdpa": _sdpa, "scatter_reduce": _scatter_reduce, "m_scatter_set": _scatter_set,
    "grad_hardtanh": _grad_act, "grad_relu6": _grad_act, "grad_max_pool1d": _pool_idx,
    "grad_max_pool2d": _pool_idx, "grad_max_pool3d": _pool_idx, "group_norm": _group_norm,
    "irfft_cdc": _irfft, "cu_sqrt": _cu, "c_sinh": _complex, "gammainc": _elem, "polygamma2": _elem,
    "any": _reduce, "all": _reduce, "quantize": _quant, "rms_norm": _norm, "layer_norm": _norm,
    "rms_norm_wview": _norm, "layer_norm_wview": _norm, "cumsum_vjp": _scan_vjp,
}
from .leanfuzz_move import MOVE_EXTRACT  # noqa: E402
from .leanfuzz_ext import EXT_EXTRACT  # noqa: E402

EXTRACT.update(MOVE_EXTRACT)
EXTRACT.update(EXT_EXTRACT)

ELEM = ("add", "subtract", "multiply", "divide", "square", "maximum", "minimum", "abs", "negative",
        "reciprocal", "sqrt", "rsqrt", "exp", "expm1", "log", "logaddexp", "remainder", "int_add",
        "int_sub", "int_mul", "int_floor_divide", "int_remainder", "int_maximum", "int_abs",
        "int_negative", "left_shift", "right_shift", "bitwise_and", "bitwise_xor")
# outputs the check does not model (indices of torch max_pool / adaptive_max_pool / cummax / cummin,
# dummy second output of MLX c_abs)
SKIP_OUT = {
    ("max_pool1d", 1), ("max_pool2d", 1), ("max_pool3d", 1),
    ("adaptive_max_pool1d", 1), ("adaptive_max_pool2d", 1), ("adaptive_max_pool3d", 1),
    ("cummax", 1), ("cummin", 1), ("c_abs", 1),
}


def _value(v, d) -> str:
    if np.asarray(v).dtype.kind in "iub":
        return str(int(v))
    return hx(v)


def _cpu_tok(cpu, i, w, shape, d) -> dict:
    """The CPU backend's value of element w of output i (`cpu`, `cpu_im`), {} without one."""
    if cpu is None or i >= len(cpu) or cpu[i] is None:
        return {}
    c = np.asarray(cpu[i])
    if c.shape != shape or c.dtype == object:
        return {}
    if np.iscomplexobj(c):
        return {"cpu": hx(c[w].real), "cpu_im": hx(c[w].imag)}
    return {"cpu": _value(c[w], d)}


def requests(spec, case, outputs, refs, m, cpu=None) -> list:
    """Request lines for the failing elements of mismatch m (output m.out of the GPU outputs);
    with `cpu` (the CPU backend's outputs of the same case) each also asks about the CPU's value
    of the element."""
    f = EXTRACT.get(case.op) or (_elem if case.op in ELEM else None)
    if f is None or (case.op, m.out) in SKIP_OUT or outputs is None or m.out >= len(outputs):
        return []
    out = np.asarray(outputs[m.out])
    ref = np.asarray(refs[m.out]) if refs is not None and m.out < len(refs) else None
    where = [tuple(m.where)] if m.where is not None else []
    where += [tuple(s[0]) for s in m.sample]
    x = logical_inputs(case)
    lines = []
    for w in dict.fromkeys(where):
        if len(lines) >= MAX_ELEMS:
            break
        if len(w) != out.ndim or any(not 0 <= t < n for t, n in zip(w, out.shape)):
            continue
        try:
            fields = f(case, x, m.out, w, out)
        except (IndexError, KeyError, ValueError, TypeError):
            fields = None
        if fields is None or sum(v.count(",") + 1 for v in fields.values()) > MAX_VALUES:
            continue
        tok = {"id": str(len(lines)), "op": f"{case.lib}.{case.op}", "dt": case.dtype, "odt": out.dtype.name}
        cplx = np.iscomplexobj(out)
        if cplx:        # a complex output: real and imaginary parts
            tok.update(gpu=hx(out[w].real), gpu_im=hx(out[w].imag))
        else:
            tok["gpu"] = _value(out[w], case.dtype)
        index_out = fields.get("what") == "index"     # the reference holds sorted values
        if cplx:
            if ref is not None and ref.shape == out.shape:
                r = complex(ref[w])
                tok.update(ref=hx(r.real), ref_im=hx(r.imag))
        elif ref is not None and ref.shape == out.shape and ref.dtype != object and not index_out:
            tok["ref"] = _value(ref[w], case.dtype)
        elif ref is not None and ref.dtype == object and not index_out:
            tok["ref"] = str(int(D.int_wrap(np.asarray([ref[w]], object), out.dtype.name)[0]))
        tok.update(_cpu_tok(cpu, m.out, w, out.shape, case.dtype))
        tok.update(fields)
        lines.append(" ".join(f"{k}={v}" for k, v in tok.items()))
    return lines


def run(lines: list) -> list:
    """Answers of fuzzcheck to the request lines: dicts (verdict, why, lo, hi, bound, and cpu,
    the verdict on the CPU's value, when the request has one)."""
    if not lines:
        return []
    out = []
    try:
        for line in leanexe.run("fuzzcheck", lines, timeout=600):
            head, _, why = line.partition(" why=")
            t = head.split()
            if t[1] not in ("confirmed", "within", "unchecked"):
                raise ValueError(f"answer {line[:200]!r}")
            d = {"verdict": t[1], "why": why}
            for kv in t[2:]:
                k, _, v = kv.partition("=")
                if k == "cpu":
                    if v not in ("confirmed", "within", "unchecked"):
                        raise ValueError(f"answer {line[:200]!r}")
                    d[k] = v
                else:
                    d[k] = struct.unpack(">d", bytes.fromhex(v))[0]
            out.append(d)
    except (OSError, leanexe.LeanError, ValueError, IndexError, struct.error) as e:
        raise ToolError(f"fuzzcheck failed ({type(e).__name__}: {e})") from None
    return out


def decide(spec, case, outputs, refs, m, cpu=None) -> tuple:
    """(confirmed, details.lean text, per-element answers); `cpu`: the CPU backend's outputs,
    judged too (each answer's `cpu`)."""
    lines = requests(spec, case, outputs, refs, m, cpu)
    if not lines:
        return False, f"unchecked: no Lean reference for {case.lib}.{case.op} output {m.out}", []
    leanexe.require("fuzzcheck", "fuzz CONFIRMED")
    ans = run(lines)
    conf = [a for a in ans if a["verdict"] == "confirmed"]
    if conf:
        return True, f"verified: {conf[0]['why']} ({len(conf)}/{len(ans)} elements)", ans
    within = [a for a in ans if a["verdict"] == "within"]
    if within:
        return False, f"refuted: {within[0]['why']} ({len(within)}/{len(ans)} elements)", ans
    return False, f"unchecked: {ans[0]['why']}", ans
