"""Extractors for value-movement, indexing, shape, comparison, uint, in-place, search, and order
ops (`lean/AIRLean/Fuzz/ValueMove.lean`, `lean/AIRLean/Fuzz/More.lean`).

Every extractor computes the exact input elements needed by Lean's `fuzzcheck` directly from the
case's logical inputs `x` and `case.params` (never from `ref`), so Lean independently verifies
both the fuzzer's reference and the GPU/CPU outputs.
"""
from __future__ import annotations

import numpy as np

from . import dtypes as D
from .leanfuzz import hx, hxs, ints, vals

_SUPPORTED_DTS = set(D.INTS) | {"bool", "float16", "bfloat16", "float32"}
_LOOKUP_LINE_MAX = 4096


def _eff_dt(dt: str) -> str | None:
    return dt if dt in _SUPPORTED_DTS else None


def _eff_odt(case, out) -> str | None:
    if out.dtype.kind == "b":
        return "bool"
    if out.dtype.kind in "iu":
        return out.dtype.name if out.dtype.name in _SUPPORTED_DTS else None
    if out.dtype.kind == "f":
        if case.dtype in ("float16", "bfloat16", "float32"):
            return case.dtype
        return "float32"
    return None


def _enc1(v, ty: str) -> str:
    if ty in D.INTS or ty == "bool":
        return str(int(v))
    return hx(v)


def _enc_arr(a, ty: str) -> str:
    return ints(a) if (ty in D.INTS or ty == "bool") else hxs(a)


def _bcast2(a, b, shape, w):
    return np.broadcast_to(a, shape)[w], np.broadcast_to(b, shape)[w]


# ----------------------------------------------------------------------------- lookup (gather / take)

def _lookup_line(line, idx: int, odt: str) -> dict | None:
    arr = np.asarray(line).reshape(-1)
    n = arr.size
    if n == 0:
        return None
    k = idx + n if idx < 0 else idx
    if not (0 <= k < n):
        return None
    if n <= _LOOKUP_LINE_MAX:
        return {"odt": odt, "line": _enc_arr(arr, odt), "idx": str(int(idx))}
    return {"odt": odt, "x": _enc1(arr[k], odt)}


def _lookup(case, x, i, w, out):
    odt = _eff_odt(case, out)
    if odt is None:
        return None
    op = case.op
    p = case.params
    a = np.asarray(x["x"])

    if op in ("take_flat",) or (op == "take" and case.lib == "torch"):
        idx = int(np.asarray(x["i"], np.int64)[w])
        return _lookup_line(a.reshape(-1), idx, odt)

    if op in ("take", "m_take"):
        ax = p.get("axis")
        ii = np.asarray(x["i"], np.int64)
        if ax is None:
            return _lookup_line(a.reshape(-1), int(ii[w]), odt)
        ax = ax % a.ndim
        idx_nd = ii.ndim
        wi = w[ax:ax + idx_nd]
        idx = int(ii[wi])
        sel = tuple(w[d] if d < ax else (slice(None) if d == ax else w[d + idx_nd - 1])
                    for d in range(a.ndim))
        return _lookup_line(a[sel], idx, odt)

    if op == "index_select":
        ax = p["axis"] % a.ndim
        idx = int(np.asarray(x["i"], np.int64)[w[ax]])
        sel = tuple(slice(None) if d == ax else w[d] for d in range(a.ndim))
        return _lookup_line(a[sel], idx, odt)

    if op in ("gather", "u_gather", "take_along_axis", "m_take_along"):
        ax = (p.get("axis") if "axis" in p else p["dim"]) % a.ndim
        ii = np.asarray(x["i"], np.int64)
        idx = int(np.broadcast_to(ii, out.shape)[w]) if ii.shape != out.shape else int(ii[w])
        sel = tuple(slice(None) if d == ax else w[d] for d in range(a.ndim))
        return _lookup_line(a[sel], idx, odt)

    if op == "m_gather":
        from .ops_cov_mlx import _np_index
        idx_t = _np_index(x, p)
        flat = np.arange(a.size).reshape(a.shape)[idx_t]
        src_flat = int(flat[w])
        return {"odt": odt, "x": _enc1(a.reshape(-1)[src_flat], odt)}

    return None


# ----------------------------------------------------------------------------- scatter set / add / reduce

def _scatter_axis_set(case, x, i, w, out):
    dt = _eff_dt(case.dtype)
    if dt is None:
        return None
    p = case.params
    a = np.asarray(x["x"])
    ax = (p.get("axis") if "axis" in p else p["dim"]) % a.ndim
    ii = np.asarray(x["i"], np.int64)
    v = np.asarray(x["v"] if "v" in x else x["s"])
    if v.shape != ii.shape:
        v = np.broadcast_to(v, ii.shape)
    if any(w[d] >= ii.shape[d] for d in range(a.ndim) if d != ax):
        ti, vl = np.array([], np.int64), np.array([], a.dtype)
    else:
        sel = tuple(slice(None) if d == ax else w[d] for d in range(a.ndim))
        n = a.shape[ax]
        raw_i = ii[sel].reshape(-1)
        ti = np.where(raw_i < 0, raw_i + n, raw_i)
        vl = v[sel].reshape(-1)
    return {"self": _enc1(a[w], dt), "w": str(int(w[ax])), "ti": ints(ti), "v": _enc_arr(vl, dt)}


def _scatter_add_hits(case, x, w):
    p = case.params
    a = np.asarray(x["x"])
    op = case.op
    if op == "put":
        ii = np.asarray(x["i"], np.int64).reshape(-1)
        v = np.asarray(x["v"]).reshape(-1)
        n = a.size
        flat_w = int(np.ravel_multi_index(w, a.shape))
        norm = np.where(ii < 0, ii + n, ii)
        return a[w], v[norm == flat_w]
    if op in ("index_put_acc", "at_add"):
        ii = np.asarray(x["i"], np.int64).reshape(-1)
        v = np.asarray(x["v"])
        n = a.shape[0]
        norm = np.where(ii < 0, ii + n, ii)
        hits = [v[(k,) + tuple(w[1:])] for k in range(len(norm)) if int(norm[k]) == w[0]]
        return a[w], np.asarray(hits, dtype=a.dtype)
    ax = (p.get("axis") if "axis" in p else p["dim"]) % a.ndim
    ii = np.asarray(x["i"], np.int64)
    v = np.asarray(x["v"] if "v" in x else x["s"])
    n = a.shape[ax]
    if op in ("index_add", "index_add_", "u_index_add"):
        raw_i = ii.reshape(-1)
        norm = np.where(raw_i < 0, raw_i + n, raw_i)
        hits = [v[tuple(k if d == ax else w[d] for d in range(a.ndim))]
                for k in range(len(norm)) if int(norm[k]) == w[ax]]
        return a[w], np.asarray(hits, dtype=a.dtype)
    # scatter_add / u_scatter_add
    if any(w[d] >= ii.shape[d] for d in range(a.ndim) if d != ax):
        return a[w], np.array([], dtype=a.dtype)
    sel = tuple(slice(None) if d == ax else w[d] for d in range(a.ndim))
    raw_i = ii[sel].reshape(-1)
    norm = np.where(raw_i < 0, raw_i + n, raw_i)
    vl = v[sel].reshape(-1)
    return a[w], vl[norm == w[ax]]


def _scatter_add(case, x, i, w, out):
    dt = _eff_dt(case.dtype)
    odt = _eff_odt(case, out)
    if dt is None or odt is None:
        return None
    if case.op == "put" and not case.params.get("acc", False):
        a = np.asarray(x["x"])
        ii = np.asarray(x["i"], np.int64).reshape(-1)
        n = a.size
        ti = np.where(ii < 0, ii + n, ii)
        flat_w = int(np.ravel_multi_index(w, a.shape))
        v = np.asarray(x["v"]).reshape(-1)
        return {"self": _enc1(a[w], dt), "w": str(flat_w), "ti": ints(ti), "v": _enc_arr(v, dt)}
    self_v, hits = _scatter_add_hits(case, x, w)
    if dt in D.INTS or dt == "bool":
        return {"odt": odt, "self": _enc1(self_v, dt), "hits": ints(hits)}
    # Float scatter_add: reuse Lean's proved sum bound (`kSum`) on [self, *hits]
    arr = np.concatenate([[float(self_v)], np.asarray(hits, np.float64).reshape(-1)])
    return {"odt": odt, "x": hxs(arr)}


def _m_scatter_op(case, x, i, w, out):
    dt = _eff_dt(case.dtype)
    odt = _eff_odt(case, out)
    if dt is None or odt is None:
        return None
    from .ops_cov_mlx import _np_index
    a = np.asarray(x["x"])
    flat = np.arange(a.size).reshape(a.shape)[_np_index(x, case.params)]
    v = np.broadcast_to(np.asarray(x["v"]), flat.shape)
    flat_w = int(np.ravel_multi_index(w, a.shape))
    op_name = case.params["op"]
    if op_name in ("maximum", "minimum", "multiply"):
        red = {"maximum": "amax", "minimum": "amin", "multiply": "prod"}[op_name]
        return {"self": _enc1(a[w], dt), "t": str(flat_w), "n": str(a.size),
                "i": ints(flat), "v": _enc_arr(v, dt), "red": red, "inc": "1"}
    if op_name == "add":
        hits = v.reshape(-1)[flat.reshape(-1) == flat_w]
        if dt in D.INTS or dt == "bool":
            return {"odt": odt, "self": _enc1(a[w], dt), "hits": ints(hits)}
        arr = np.concatenate([[float(a[w])], np.asarray(hits, np.float64).reshape(-1)])
        return {"odt": odt, "x": hxs(arr)}
    return None


def _index_copy_or_fill(case, x, i, w, out):
    dt = _eff_dt(case.dtype)
    if dt is None:
        return None
    a = np.asarray(x["x"])
    p = case.params
    ax = p["dim"] % a.ndim
    ii = np.asarray(x["i"], np.int64).reshape(-1)
    n = a.shape[ax]
    ti = np.where(ii < 0, ii + n, ii)
    if case.op == "index_fill_":
        vl = np.full(len(ti), p["val"], dtype=a.dtype)
    else:
        v = np.asarray(x["v"])
        vl = np.asarray([v[tuple(k if d == ax else w[d] for d in range(a.ndim))] for k in range(len(ti))],
                        dtype=a.dtype)
    return {"self": _enc1(a[w], dt), "w": str(int(w[ax])), "ti": ints(ti), "v": _enc_arr(vl, dt)}


def _index_reduce_inplace(case, x, i, w, out):
    dt = _eff_dt(case.dtype)
    if dt is None:
        return None
    a = np.asarray(x["x"])
    p = case.params
    ax = p["dim"] % a.ndim
    red = p["reduce"]
    if red not in ("amax", "amin", "prod"):
        return None
    ii = np.asarray(x["i"], np.int64).reshape(-1)
    v = np.asarray(x["v"])
    vl = np.asarray([v[tuple(k if d == ax else w[d] for d in range(a.ndim))] for k in range(len(ii))],
                    dtype=a.dtype)
    return {"self": _enc1(a[w], dt), "t": str(int(w[ax])), "n": str(a.shape[ax]),
            "i": ints(ii), "v": _enc_arr(vl, dt), "red": red, "inc": "1"}


def _index_put_or_masked_scatter(case, x, i, w, out):
    dt = _eff_dt(case.dtype)
    if dt is None:
        return None
    a = np.asarray(x["x"])
    if case.op == "index_put":
        ii = np.asarray(x["i"], np.int64).reshape(-1)
        v = np.asarray(x["v"])
        n = a.shape[0]
        ti = np.where(ii < 0, ii + n, ii)
        vl = np.asarray([v[(k,) + tuple(w[1:])] for k in range(len(ti))], dtype=a.dtype)
        return {"self": _enc1(a[w], dt), "w": str(int(w[0])), "ti": ints(ti), "v": _enc_arr(vl, dt)}
    if case.op == "masked_scatter":
        m = np.broadcast_to(np.asarray(x["m"], bool), a.shape)
        if not bool(m[w]):
            return {"self": _enc1(a[w], dt), "w": "0", "ti": "", "v": ""}
        flat_w = int(np.ravel_multi_index(w, a.shape))
        pos = int(np.count_nonzero(m.reshape(-1)[:flat_w]))
        s = np.asarray(x["s"]).reshape(-1)
        if pos >= s.size:
            return None
        return {"self": _enc1(a[w], dt), "w": "0", "ti": "0", "v": _enc1(s[pos], dt)}
    return None


# ----------------------------------------------------------------------------- select / tri / clamp / nan_to_num

def _select(case, x, i, w, out):
    odt = _eff_odt(case, out)
    if odt is None:
        return None
    op = case.op
    if op == "where_bcast":
        a = np.asarray(x["x"])
        xv = a[w]
        yv = np.broadcast_to(a[..., :1], out.shape)[w]
        if a.dtype.kind == "f" and np.isnan(xv):
            return None
        c = 1 if (xv > 0) else 0
        return {"odt": odt, "c": str(c), "x": _enc1(xv, odt), "y": _enc1(yv, odt)}
    if op in ("masked_fill", "masked_fill_"):
        m = np.broadcast_to(np.asarray(x["m"], bool), out.shape)[w]
        xv = np.broadcast_to(np.asarray(x["x"]), out.shape)[w]
        fv = case.params["val" if op == "masked_fill_" else "v"]
        return {"odt": odt, "c": "1" if bool(m) else "0", "x": _enc1(fv, odt), "y": _enc1(xv, odt)}
    # where / where_promote / m_where
    ckey = "c" if "c" in x else "m"
    cm = np.broadcast_to(np.asarray(x[ckey], bool), out.shape)[w]
    if "x" in x:
        xv = np.broadcast_to(np.asarray(x["x"]), out.shape)[w]
    else:
        xv = case.params["sx"]
    if "y" in x:
        yv = np.broadcast_to(np.asarray(x["y"]), out.shape)[w]
    else:
        yv = case.params["sy"]
    return {"odt": odt, "c": "1" if bool(cm) else "0", "x": _enc1(xv, odt), "y": _enc1(yv, odt)}


def _tri(case, x, i, w, out):
    odt = _eff_odt(case, out)
    if odt is None or len(w) < 2:
        return None
    a = np.asarray(x["x"])
    return {
        "odt": odt,
        "row": str(int(w[-2])),
        "col": str(int(w[-1])),
        "k": str(int(case.params["k"])),
        "upper": "1" if case.op == "triu" else "0",
        "x": _enc1(a[w], odt),
    }


def _clamp(case, x, i, w, out):
    odt = _eff_odt(case, out)
    if odt is None:
        return None
    a = np.asarray(x["x"])
    f = {"odt": odt, "x": _enc1(np.broadcast_to(a, out.shape)[w], odt)}
    if case.op == "clip":
        if case.params.get("lo") is not None:
            f["lo"] = _enc1(case.params["lo"], odt)
        if case.params.get("hi") is not None:
            f["hi"] = _enc1(case.params["hi"], odt)
    else:
        if "lo" in x:
            f["lo"] = _enc1(np.broadcast_to(np.asarray(x["lo"]), out.shape)[w], odt)
        if "hi" in x:
            f["hi"] = _enc1(np.broadcast_to(np.asarray(x["hi"]), out.shape)[w], odt)
    return f


def _nan_to_num(case, x, i, w, out):
    odt = _eff_odt(case, out)
    if odt is None:
        return None
    a = np.asarray(x["x"])
    if odt in D.INTS or odt == "bool":
        v = _enc1(a[w], odt)
        return {"odt": odt, "x": v, "nan": v, "posinf": v, "neginf": v}
    # ops_mlx_extra.SHAPE_OPS["nan_to_num"]: nan=1.5, posinf=7.0, neginf=-7.0
    return {
        "odt": odt,
        "x": _enc1(a[w], odt),
        "nan": _enc1(D.round_to(np.asarray(1.5), odt), odt),
        "posinf": _enc1(D.round_to(np.asarray(7.0), odt), odt),
        "neginf": _enc1(D.round_to(np.asarray(-7.0), odt), odt),
    }


# ----------------------------------------------------------------------------- shape / pure value movement

def _pad_index(idx: int, n: int, mode: str) -> int | None:
    if 0 <= idx < n:
        return idx
    if mode == "constant":
        return None
    if mode in ("edge", "replicate"):
        return 0 if idx < 0 else n - 1
    if mode == "circular":
        return idx % n
    if mode == "reflect":
        if n <= 1:
            return 0
        period = 2 * (n - 1)
        r = idx % period
        return r if r < n else period - r
    return None


def _shape_move(case, x, i, w, out):
    odt = _eff_odt(case, out)
    if odt is None:
        return None
    op = case.op
    p = case.params

    if op == "copy_":
        y = np.broadcast_to(np.asarray(x["y"]), out.shape)
        return {"odt": odt, "x": _enc1(y[w], odt)}

    if op == "cat":
        ts = [np.asarray(x[f"t{j}"]) for j in range(p["k"])]
        dim = p["dim"] % out.ndim
        if p.get("stack"):
            src = ts[w[dim]]
            sw = w[:dim] + w[dim + 1:]
            return {"odt": odt, "x": _enc1(src[sw], odt)}
        pos = w[dim]
        for t in ts:
            if pos < t.shape[dim]:
                sw = w[:dim] + (pos,) + w[dim + 1:]
                return {"odt": odt, "x": _enc1(t[sw], odt)}
            pos -= t.shape[dim]
        return None

    if op == "triu_indices":
        r, c, off = p["r"], p["c"], p["off"]
        coords = ([(rr, cc) for rr in range(r) for cc in range(c) if cc - rr >= off] if i == 0
                  else [(rr, cc) for rr in range(r) for cc in range(c) if cc - rr <= off])
        if len(w) != 2 or w[0] not in (0, 1) or w[1] >= len(coords):
            return None
        return {"odt": "int64", "x": str(int(coords[w[1]][w[0]]))}

    a = np.asarray(x["x"])

    if op in ("nonzero", "argwhere"):
        if a.dtype.kind == "f" and np.isnan(a).any():
            return None
        coords = np.argwhere(a != 0)
        if len(w) != 2 or w[0] >= coords.shape[0] or w[1] >= coords.shape[1]:
            return None
        return {"odt": "int64", "x": str(int(coords[w[0], w[1]]))}

    if op == "masked_select":
        m = np.broadcast_to(np.asarray(x["m"], bool), a.shape)
        sel = a[m]
        if len(w) != 1 or w[0] >= sel.size:
            return None
        return {"odt": odt, "x": _enc1(sel[w[0]], odt)}

    if op == "flip_slice":
        src = a[::-2]
        return {"odt": odt, "x": _enc1(src[w], odt)}

    if op == "flip":
        dims = {d % a.ndim for d in p["dims"]}
        sw = tuple((a.shape[d] - 1 - w[d]) if d in dims else w[d] for d in range(a.ndim))
        return {"odt": odt, "x": _enc1(a[sw], odt)}

    if op == "roll":
        if case.lib == "mlx":
            ax = p["ax"]
            sh = p["shift"]
            if ax is None:
                flat = (int(np.ravel_multi_index(w, a.shape)) - sh) % a.size
                return {"odt": odt, "x": _enc1(a.reshape(-1)[flat], odt)}
            ax = ax % a.ndim
            sw = tuple((w[d] - sh) % a.shape[d] if d == ax else w[d] for d in range(a.ndim))
            return {"odt": odt, "x": _enc1(a[sw], odt)}
        dims = p["dims"]
        shifts = p["shifts"]
        if dims is None:
            flat = (int(np.ravel_multi_index(w, a.shape)) - shifts) % a.size
            return {"odt": odt, "x": _enc1(a.reshape(-1)[flat], odt)}
        sw = list(w)
        for d, sh in zip(dims, shifts):
            dd = d % a.ndim
            sw[dd] = (sw[dd] - sh) % a.shape[dd]
        return {"odt": odt, "x": _enc1(a[tuple(sw)], odt)}

    if op == "repeat":
        ax = p["ax"]
        rep = p["rep"]
        if ax is None:
            flat = int(np.ravel_multi_index(w, out.shape)) // rep
            return {"odt": odt, "x": _enc1(a.reshape(-1)[flat], odt)}
        ax = ax % a.ndim
        sw = tuple(w[d] // rep if d == ax else w[d] for d in range(a.ndim))
        return {"odt": odt, "x": _enc1(a[sw], odt)}

    if op == "repeat_interleave":
        dim = p["dim"]
        if p.get("has_r"):
            reps = np.asarray(x["r"], np.int64).reshape(-1)
            if dim is None:
                idx = int(np.searchsorted(np.cumsum(reps), w[0], side="right"))
                return {"odt": odt, "x": _enc1(a.reshape(-1)[idx], odt)}
            d = dim % a.ndim
            idx = int(np.searchsorted(np.cumsum(reps), w[d], side="right"))
            sw = tuple(idx if t == d else w[t] for t in range(a.ndim))
            return {"odt": odt, "x": _enc1(a[sw], odt)}
        rep = p["rs"]
        if dim is None:
            return {"odt": odt, "x": _enc1(a.reshape(-1)[w[0] // rep], odt)}
        d = dim % a.ndim
        sw = tuple(w[t] // rep if t == d else w[t] for t in range(a.ndim))
        return {"odt": odt, "x": _enc1(a[sw], odt)}

    if op == "tile":
        reps = p["reps"]
        nd = max(a.ndim, len(reps))
        ash = (1,) * (nd - a.ndim) + a.shape
        sw = tuple(w[d] % ash[d] for d in range(nd))[nd - a.ndim:]
        return {"odt": odt, "x": _enc1(a[sw], odt)}

    if op == "as_strided":
        flat = sum(wi * st for wi, st in zip(w, p["ast"]))
        return {"odt": odt, "x": _enc1(np.ascontiguousarray(a).reshape(-1)[flat], odt)}

    if op == "diagonal":
        if case.lib == "mlx":
            src = np.diagonal(a, p["k"], 0, -1)
        else:
            src = np.diagonal(a, p["off"], p["d1"], p["d2"])
        return {"odt": odt, "x": _enc1(src[w], odt)}

    if op == "diag_embed":
        off = p["off"]
        nd = out.ndim
        d1, d2 = p["d1"] % nd, p["d2"] % nd
        i1, i2 = w[d1], w[d2]
        if i2 - i1 != off:
            return {"odt": odt, "x": _enc1(0, odt)}
        diag_i = i1 if off >= 0 else i2
        sw = tuple(w[t] for t in range(nd) if t not in (d1, d2)) + (diag_i,)
        return {"odt": odt, "x": _enc1(a[sw], odt)}

    if op == "pad":
        mode = p["mode"]
        if case.lib == "mlx":
            pw = p["pw"]
            cv = p["cv"]
            sw = []
            for d in range(a.ndim):
                q = _pad_index(w[d] - pw[d][0], a.shape[d], mode)
                if q is None:
                    return {"odt": odt, "x": _enc1(cv, odt)}
                sw.append(q)
            return {"odt": odt, "x": _enc1(a[tuple(sw)], odt)}
        pad = p["pad"]
        cv = p.get("value", 0)
        n_pad = len(pad) // 2
        sw = list(w)
        for j in range(n_pad):
            d = a.ndim - 1 - j
            q = _pad_index(w[d] - pad[2 * j], a.shape[d], mode)
            if q is None:
                return {"odt": odt, "x": _enc1(cv, odt)}
            sw[d] = q
        return {"odt": odt, "x": _enc1(a[tuple(sw)], odt)}

    if op == "channel_shuffle":
        g = p["r"]
        n, c, h, ww = w
        cpg = a.shape[1] // g
        src_c = (c % g) * cpg + (c // g)
        return {"odt": odt, "x": _enc1(a[n, src_c, h, ww], odt)}

    if op == "pixel_shuffle":
        r = p["r"]
        n, c, h, ww = w
        src_c = c * r * r + (h % r) * r + (ww % r)
        return {"odt": odt, "x": _enc1(a[n, src_c, h // r, ww // r], odt)}

    if op == "pixel_unshuffle":
        r = p["r"]
        n, c, h, ww = w
        src_c = c // (r * r)
        rem = c % (r * r)
        return {"odt": odt, "x": _enc1(a[n, src_c, h * r + rem // r, ww * r + rem % r], odt)}

    if op == "unfold":
        dim = p["dim"] % a.ndim
        step = p["step"]
        sw = list(w[:-1])
        sw[dim] = w[dim] * step + w[-1]
        return {"odt": odt, "x": _enc1(a[tuple(sw)], odt)}

    if op == "unfold2d":
        kh, kw = p["k"]
        sh, sw_ = p["st"]
        dh, dw = p["dil"]
        ph, pw_ = p["pad"]
        H, W = a.shape[2], a.shape[3]
        oh = (H + 2 * ph - dh * (kh - 1) - 1) // sh + 1
        ow = (W + 2 * pw_ - dw * (kw - 1) - 1) // sw_ + 1
        n, ck, l = w
        c = ck // (kh * kw)
        kr = ck % (kh * kw)
        ki, kj = kr // kw, kr % kw
        oi, oj = l // ow, l % ow
        ih = oi * sh - ph + ki * dh
        iw = oj * sw_ - pw_ + kj * dw
        if not (0 <= ih < H and 0 <= iw < W):
            return {"odt": odt, "x": _enc1(0, odt)}
        return {"odt": odt, "x": _enc1(a[n, c, ih, iw], odt)}

    return None


# ----------------------------------------------------------------------------- cmp / logic / uint / int_ext

_CMP_TAG = {
    "m_equal": "eq", "m_not_equal": "ne", "m_less": "lt", "m_less_equal": "le",
    "m_greater": "gt", "m_greater_equal": "ge",
    "t_eq": "eq", "t_ne": "ne", "t_lt": "lt", "t_le": "le", "t_gt": "gt", "t_ge": "ge",
    "eq": "eq", "ne": "ne", "lt": "lt", "le": "le", "gt": "gt", "ge": "ge",
    "u_eq": "eq", "u_ne": "ne",
}


def _bin_xy(case, x, w, out, dt):
    a = np.asarray(x["x"])
    xv = np.broadcast_to(a, out.shape)[w]
    if "y" in x:
        yv = np.broadcast_to(np.asarray(x["y"]), out.shape)[w]
    else:
        yv = case.params["s"]
    return _enc1(xv, dt), _enc1(yv, dt)


def _cmp(case, x, i, w, out):
    dt = _eff_dt(case.dtype)
    if dt is None:
        return None
    xv, yv = _bin_xy(case, x, w, out, dt)
    return {"x": xv, "y": yv, "cmp": _CMP_TAG[case.op]}


_LOGIC_TAG = {
    "m_logical_and": "and", "m_logical_or": "or", "m_logical_not": "not",
    "t_logical_and": "and", "t_logical_or": "or", "t_logical_xor": "xor",
    "logical_and": "and", "logical_or": "or", "logical_xor": "xor", "logical_not": "not",
}


def _logic(case, x, i, w, out):
    dt = _eff_dt(case.dtype)
    if dt is None:
        return None
    lop = _LOGIC_TAG[case.op]
    if lop == "not":
        xv = np.broadcast_to(np.asarray(x["x"]), out.shape)[w]
        return {"x": _enc1(xv, dt), "lop": "not"}
    xv, yv = _bin_xy(case, x, w, out, dt)
    return {"x": xv, "y": yv, "lop": lop}


def _int_bin(case, x, i, w, out):
    dt = _eff_dt(case.dtype)
    odt = _eff_odt(case, out)
    if dt is None or odt is None or (dt not in D.INTS and dt != "bool"):
        return None
    xv, yv = _bin_xy(case, x, w, out, dt)
    f = {"odt": odt, "x": xv, "y": yv}
    if case.op == "m_divmod":
        f["part"] = str(i)
    return f


def _int_unary(case, x, i, w, out):
    dt = _eff_dt(case.dtype)
    odt = _eff_odt(case, out)
    if dt is None or odt is None or (dt not in D.INTS and dt != "bool"):
        return None
    xv = np.broadcast_to(np.asarray(x["x"]), out.shape)[w]
    return {"odt": odt, "x": _enc1(xv, dt)}


def _row_axis(a, axis, keepdims, w):
    if axis is None:
        return a.reshape(-1)
    axes = tuple(sorted(t % a.ndim for t in (axis if isinstance(axis, (tuple, list)) else (axis,))))
    keep = [d for d in range(a.ndim) if d not in axes]
    if keepdims and len(w) == a.ndim:
        idx = list(w)
    else:
        it = iter(w)
        idx = [next(it) if d in keep else 0 for d in range(a.ndim)]
    sel = tuple(slice(None) if d in axes else idx[d] for d in range(a.ndim))
    return a[sel].reshape(-1)


def _count_nonzero(case, x, i, w, out):
    dt = _eff_dt(case.dtype)
    if dt is None:
        return None
    p = case.params
    a = np.asarray(x["x"])
    if case.op == "count_nonzero" and case.lib == "torch":
        ax = -1 if a.ndim > 1 else None
        kd = False
    else:
        ax = p.get("axis", p.get("dim"))
        kd = p.get("keepdims", p.get("kd", False))
    row = _row_axis(a, ax, kd, w)
    return {"x": vals(row, dt)}


def _u_reduce(case, x, i, w, out):
    dt = _eff_dt(case.dtype)
    if dt is None:
        return None
    p = case.params
    a = np.asarray(x["x"])
    ax = p.get("axis", p.get("dim"))
    kd = p.get("keepdims", p.get("kd", False))
    return {"x": ints(_row_axis(a, ax, kd, w))}


def _u_prod(case, x, i, w, out):
    dt = _eff_dt(case.dtype)
    odt = _eff_odt(case, out)
    if dt is None or odt is None:
        return None
    a = np.asarray(x["x"])
    p = case.params
    if case.op == "u_cumprod":
        ax = p["dim"] % a.ndim
        line = a[tuple(slice(None) if d == ax else w[d] for d in range(a.ndim))]
        return {"odt": odt, "x": ints(line[:w[ax] + 1])}
    ax = p.get("dim")
    kd = p.get("kd", False)
    return {"odt": odt, "x": ints(_row_axis(a, ax, kd, w))}


# ----------------------------------------------------------------------------- search & unique

def _search(case, x, i, w, out):
    dt = _eff_dt(case.dtype)
    if dt is None:
        return None
    s = np.asarray(x["s"])
    v = np.asarray(x["v"])
    if s.ndim == 1:
        seq = s
    else:
        seq = s[w[:-1]]
    return {
        "s": _enc_arr(seq, dt),
        "v": _enc1(v[w], dt),
        "right": "1" if case.params.get("right", False) else "0",
    }


def _unique(case, x, i, w, out):
    dt = _eff_dt(case.dtype)
    if dt is None:
        return None
    a = np.asarray(x["x"])
    flat = a.reshape(-1)
    if i == 0:
        return {"x": _enc_arr(flat, dt), "j": str(int(w[0])), "what": "val"}
    if i == 1:
        return {"x": _enc_arr(flat, dt), "what": "inv", "wval": _enc1(a[w], dt)}
    if i == 2:
        return {"x": _enc_arr(flat, dt), "j": str(int(w[0])), "what": "cnt"}
    return None


# ----------------------------------------------------------------------------- order / topk / argpartition / minmax

def _topk_torch(case, x, i, w, out):
    dt = _eff_dt(case.dtype)
    if dt is None:
        return None
    p = case.params
    a = np.asarray(x["x"])
    ax = p["axis"] % a.ndim
    line = a[tuple(slice(None) if d == ax else w[d] for d in range(a.ndim))]
    return {
        "x": vals(line, dt),
        "j": str(int(w[ax])),
        "desc": "1" if p.get("largest", True) else "0",
        "stable": "0",
        "what": "index" if i == 1 else "value",
    }


def _topk_mlx(case, x, i, w, out):
    dt = _eff_dt(case.dtype)
    if dt is None:
        return None
    p = case.params
    a = np.asarray(x["x"])
    ax = p["axis"] % a.ndim
    line = a[tuple(slice(None) if d == ax else w[d] for d in range(a.ndim))]
    return {"x": vals(line, dt), "k": str(int(p["k"]))}


def _argpartition(case, x, i, w, out):
    dt = _eff_dt(case.dtype)
    if dt is None:
        return None
    p = case.params
    a = np.asarray(x["x"])
    ax = p["axis"] % a.ndim
    line = a[tuple(slice(None) if d == ax else w[d] for d in range(a.ndim))]
    return {"x": vals(line, dt), "k": str(int(p["k"])), "j": str(int(w[ax])), "what": "index"}


def _order(case, x, i, w, out):
    dt = _eff_dt(case.dtype)
    if dt is None:
        return None
    p = case.params
    a = np.asarray(x["x"])
    op = case.op
    if op == "median" and case.lib == "torch":
        return {"x": vals(a.reshape(-1), dt), "what": "value"}
    if op == "median" and case.lib == "mlx":
        ax = p.get("axis")
        kd = p.get("keepdims", False)
        return {"x": vals(_row_axis(a, ax, kd, w), dt), "what": "value"}
    ax = p["axis"]
    kd = p.get("keepdim", p.get("keepdims", False))
    line = _row_axis(a, ax, kd, w)
    f = {"x": vals(line, dt), "what": "index" if i == 1 else "value"}
    if op == "kthvalue":
        f["k"] = str(int(p["k"]))
    return f


def _minmax(case, x, i, w, out):
    dt = _eff_dt(case.dtype)
    if dt is None:
        return None
    p = case.params
    a = np.asarray(x["x"])
    row = _row_axis(a, p.get("axis"), p.get("keepdims", False), w)
    return {"x": vals(row, dt), "part": str(i)}


# ----------------------------------------------------------------------------- registry

MOVE_EXTRACT = {
    # gather / take / index_dt
    "take": _lookup, "take_along_axis": _lookup, "take_flat": _lookup,
    "gather": _lookup, "index_select": _lookup,
    "m_take": _lookup, "m_take_along": _lookup, "m_gather": _lookup, "u_gather": _lookup,
    "put_along_axis": _scatter_axis_set, "m_put_along": _scatter_axis_set,
    "scatter": _scatter_axis_set, "u_scatter": _scatter_axis_set,
    "at_add": _scatter_add, "scatter_add": _scatter_add, "index_add": _scatter_add,
    "index_add_": _scatter_add, "index_put_acc": _scatter_add,
    "u_scatter_add": _scatter_add, "u_index_add": _scatter_add, "put": _scatter_add,
    "m_scatter_op": _m_scatter_op,
    # inplace
    "copy_": _shape_move,
    "index_copy_": _index_copy_or_fill, "index_fill_": _index_copy_or_fill,
    "index_reduce_": _index_reduce_inplace,
    "masked_fill_": _select,
    # shape / select / pad
    "where": _select, "where_bcast": _select, "where_promote": _select,
    "m_where": _select, "masked_fill": _select,
    "tril": _tri, "triu": _tri,
    "clip": _clamp, "clamp_t": _clamp,
    "nan_to_num": _nan_to_num,
    "index_put": _index_put_or_masked_scatter, "masked_scatter": _index_put_or_masked_scatter,
    "as_strided": _shape_move, "diagonal": _shape_move, "diag_embed": _shape_move,
    "flip": _shape_move, "flip_slice": _shape_move, "pad": _shape_move,
    "repeat": _shape_move, "repeat_interleave": _shape_move, "roll": _shape_move,
    "tile": _shape_move, "cat": _shape_move,
    "channel_shuffle": _shape_move, "pixel_shuffle": _shape_move, "pixel_unshuffle": _shape_move,
    "unfold": _shape_move, "unfold2d": _shape_move, "masked_select": _shape_move,
    "nonzero": _shape_move, "argwhere": _shape_move, "triu_indices": _shape_move,
    # cmp / logic
    "m_equal": _cmp, "m_not_equal": _cmp, "m_less": _cmp, "m_less_equal": _cmp,
    "m_greater": _cmp, "m_greater_equal": _cmp,
    "t_eq": _cmp, "t_ne": _cmp, "t_lt": _cmp, "t_le": _cmp, "t_gt": _cmp, "t_ge": _cmp,
    "eq": _cmp, "ne": _cmp, "lt": _cmp, "le": _cmp, "gt": _cmp, "ge": _cmp,
    "u_eq": _cmp, "u_ne": _cmp,
    "m_logical_and": _logic, "m_logical_or": _logic, "m_logical_not": _logic,
    "t_logical_and": _logic, "t_logical_or": _logic, "t_logical_xor": _logic,
    "logical_and": _logic, "logical_or": _logic, "logical_xor": _logic, "logical_not": _logic,
    "t_gcd": _int_bin, "t_lcm": _int_bin, "gcd": _int_bin, "lcm": _int_bin, "m_divmod": _int_bin,
    # uint / extended int
    "u_add": _int_bin, "u_sub": _int_bin, "u_mul": _int_bin,
    "u_maximum": _int_bin, "u_minimum": _int_bin,
    "u_bitwise_and": _int_bin, "u_bitwise_or": _int_bin, "u_bitwise_xor": _int_bin,
    "bitwise_or": _int_bin, "bitwise_not": _int_unary,
    "lshift": _int_bin, "rshift": _int_bin,
    "u_cast": _int_unary,
    "u_any": _u_reduce, "u_all": _u_reduce,
    "u_prod": _u_prod, "u_cumprod": _u_prod,
    "count_nonzero": _count_nonzero, "u_count_nonzero": _count_nonzero,
    # search / unique
    "searchsorted": _search, "searchsorted_batched": _search, "bucketize": _search,
    "unique": _unique,
    # order / topk / argpartition / minmax
    "topk": lambda c, x, i, w, o: _topk_mlx(c, x, i, w, o) if c.lib == "mlx" else _topk_torch(c, x, i, w, o),
    "topk_dt": _topk_torch,
    "argpartition": _argpartition,
    "kthvalue": _order, "median": _order, "median_dim": _order,
    "nanmedian_dim": _order, "mode": _order,
    "minmax": _minmax,
}
