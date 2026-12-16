"""Mixed-dtype promotion ops (C6): float/int/bool combinations and weak Python scalars.

Each library's promotion rules live in `airlean/fuzz/dtypes.py` (`promote`, `promote_scalar`),
tested against `torch.result_type` and `mx.result_type`. Reference computation casts inputs to
the expected promoted dtype and checks both the returned dtype and values.
"""
from __future__ import annotations

import numpy as np

from . import dtypes as D
from . import gen as G
from .core import Case, OpSpec
from .opbase import register
from .tolerance import Mismatch, cmp_exact, cmp_float


def _safe_values(ctx: G.Ctx, shape, d: str):
    """Moderate finite values so mixed int/float conversions stay exact or well-conditioned."""
    if d == "bool":
        return G.values(ctx, shape, "bool")
    if d in D.INTS:
        return G.values(ctx, shape, d, lo=-20 if d in D.SINTS else 0, hi=20)
    return G.values(ctx, shape, d, dist="uniform", lo=-8.0, hi=8.0, p_special=0.0)


def _weak_scalar(ctx: G.Ctx, *, allow_bool: bool = True):
    kind = ctx.choice(["bool", "int", "float"] if allow_bool else ["int", "float"])
    if kind == "bool":
        return kind, bool(ctx.coin(0.5))
    if kind == "int":
        return kind, int(ctx.choice([-3, -1, 0, 1, 2, 5, 7]))
    return kind, float(ctx.choice([-2.5, -0.5, 0.0, 0.5, 1.5, 3.25]))


def _cast_logical(a: np.ndarray, out_dt: str):
    if out_dt == "bool":
        return np.asarray(a).astype(np.bool_)
    if out_dt in D.INTS:
        return D.int_wrap(np.asarray(a, dtype=object), out_dt)
    return D.round_to(np.asarray(a, dtype=np.float64), out_dt).astype(np.float64)


def _cast_scalar(s, out_dt: str):
    if out_dt == "bool":
        return bool(s)
    if out_dt in D.INTS:
        return int(D.int_wrap(np.array([int(s)], dtype=object), out_dt)[0])
    return float(D.round_to(np.array([float(s)], dtype=np.float64), out_dt)[0])


def _bin_op_ref(op: str, a, b, out_dt: str) -> np.ndarray:
    if out_dt == "bool":
        if op == "add":
            return np.logical_or(a, b)
        if op == "mul":
            return np.logical_and(a, b)
        if op == "maximum":
            return np.logical_or(a, b)
        if op == "minimum":
            return np.logical_and(a, b)
        raise ValueError(op)
    if out_dt in D.INTS:
        ao, bo = np.asarray(a, dtype=object), np.asarray(b, dtype=object)
        if op == "add":
            return D.int_wrap(ao + bo, out_dt)
        if op == "sub":
            return D.int_wrap(ao - bo, out_dt)
        if op == "mul":
            return D.int_wrap(ao * bo, out_dt)
        if op == "maximum":
            return np.maximum(np.asarray(a), np.asarray(b)).astype(np.dtype(out_dt))
        if op == "minimum":
            return np.minimum(np.asarray(a), np.asarray(b)).astype(np.dtype(out_dt))
        raise ValueError(op)
    # float promoted dtype: float64 reference over rounded-to-out_dt operands
    if op == "add":
        return a + b
    if op == "sub":
        return a - b
    if op == "mul":
        return a * b
    if op == "maximum":
        return np.maximum(a, b)
    if op == "minimum":
        return np.minimum(a, b)
    raise ValueError(op)


def _promote_check(got, variants, case: Case):
    out_dt = case.dtype
    g = np.asarray(got[0])
    want_np = np.dtype(D.storage_np(out_dt))
    if g.dtype != want_np:
        return [Mismatch("dtype", got=str(g.dtype), ref=str(want_np), out=0)]
    if out_dt == "bool" or out_dt in D.INTS:
        return cmp_exact(g, variants[0][1][0], out=0)
    # float: single op on values already cast to out_dt -> 1 ulp bound
    r0 = variants[0][1][0]
    B = 2.0 * D.ulp(r0, out_dt)
    ms = cmp_float(g, r0, B, out_dt, out=0)
    if ms and len(variants) > 1:
        ms2 = cmp_float(g, variants[1][1][0], B, out_dt, out=0)
        if not ms2:
            return []
    return ms


def _binary_gen(op: str, lib: str):
    pool = D.TORCH_DTYPES if lib == "torch" else D.MLX_DTYPES
    allow_bool = not (op == "sub" and lib == "torch")
    op_pool = pool if allow_bool else tuple(d for d in pool if d != "bool")

    def g(ctx: G.Ctx) -> Case:
        shape = ctx.shape(cap=1 << 16)
        mode = ctx.choice(["mixed", "mixed", "scalar"])
        if mode == "scalar":
            dx = ctx.choice(op_pool)
            skind, sval = _weak_scalar(ctx, allow_bool=allow_bool)
            if op == "sub" and dx == "bool" and skind == "bool":
                dx = "int32"
            out_dt = D.promote_scalar(lib, dx, sval)
            xb, xo = G.layout_for(ctx, shape)
            x = _safe_values(ctx, xb, dx)
            return Case(
                f"promote_{op}", lib, out_dt, {"x": x},
                dtypes={"x": dx}, views={"x": xo} if xo else {},
                params={"mode": "scalar", "scalar": sval, "scalar_kind": skind,
                        "lhs_scalar": bool(ctx.coin(0.5))},
                tag=f"promote-{dx}-{skind}",
            )
        dx = ctx.choice(op_pool)
        dy = ctx.choice([d for d in op_pool if d != dx])
        if op == "sub" and dx == "bool" and dy == "bool":
            dy = "int32"
        out_dt = D.promote(lib, dx, dy)
        yshape = tuple(s if ctx.coin(0.6) else 1 for s in shape) if shape else ()
        xb, xo = G.layout_for(ctx, shape)
        yb, yo = G.layout_for(ctx, yshape) if yshape else ((), [])
        x = _safe_values(ctx, xb, dx)
        y = _safe_values(ctx, yb, dy)
        views = {}
        if xo:
            views["x"] = xo
        if yo:
            views["y"] = yo
        return Case(
            f"promote_{op}", lib, out_dt, {"x": x, "y": y},
            dtypes={"x": dx, "y": dy}, views=views,
            params={"mode": "tensor"},
            tag=f"promote-{dx}-{dy}",
        )
    return g


def _binary_call(op: str, lib: str):
    def call(L, a, p, dev, out=None):
        if p["mode"] == "scalar":
            x, s = a["x"], p["scalar"]
            u, v = (s, x) if p.get("lhs_scalar") else (x, s)
            if op == "add":
                return u + v
            if op == "sub":
                return u - v
            if op == "mul":
                return u * v
            if lib == "torch":
                # torch.maximum/minimum require tensors; wrap scalar only via op for add/sub/mul
                return u + v
            return getattr(L, op)(u, v)
        x, y = a["x"], a["y"]
        if op == "add":
            return x + y
        if op == "sub":
            return x - y
        if op == "mul":
            return x * y
        return getattr(L, op)(x, y)
    return call


def _binary_ref(op: str):
    def ref(x, p, c: Case):
        out_dt = c.dtype
        ax = _cast_logical(x["x"], out_dt)
        if p["mode"] == "scalar":
            s = _cast_scalar(p["scalar"], out_dt)
            u, v = (s, ax) if p.get("lhs_scalar") else (ax, s)
            return [_bin_op_ref(op, u, v, out_dt)]
        ay = _cast_logical(x["y"], out_dt)
        return [_bin_op_ref(op, ax, ay, out_dt)]
    return ref


def _where_gen(lib: str):
    pool = D.TORCH_DTYPES if lib == "torch" else D.MLX_DTYPES

    def g(ctx: G.Ctx) -> Case:
        shape = ctx.shape(cap=1 << 16)
        dx = ctx.choice(pool)
        dy = ctx.choice([d for d in pool if d != dx])
        out_dt = D.promote(lib, dx, dy)
        cb, co = G.layout_for(ctx, shape)
        xb, xo = G.layout_for(ctx, shape)
        yb, yo = G.layout_for(ctx, shape)
        cond = G.values(ctx, cb, "bool")
        x = _safe_values(ctx, xb, dx)
        y = _safe_values(ctx, yb, dy)
        views = {}
        if co:
            views["cond"] = co
        if xo:
            views["x"] = xo
        if yo:
            views["y"] = yo
        return Case(
            "promote_where", lib, out_dt, {"cond": cond, "x": x, "y": y},
            dtypes={"cond": "bool", "x": dx, "y": dy}, views=views,
            tag=f"promote-where-{dx}-{dy}",
        )
    return g


def build():
    for lib in ("mlx", "torch"):
        pool = D.TORCH_DTYPES if lib == "torch" else D.MLX_DTYPES
        for op in ("add", "sub", "mul"):
            code = f"x {'+' if op == 'add' else '-' if op == 'sub' else '*'} (p['scalar'] if p['mode'] == 'scalar' else y)"
            register(OpSpec(
                f"promote_{op}", lib, "promote", _binary_gen(op, lib),
                _binary_call(op, lib), _binary_ref(op), _promote_check,
                code=code, dtypes=pool, weight=0.4,
            ))
        for op in ("maximum", "minimum"):
            def _tensor_only_gen(op=op, lib=lib, pool=pool):
                base = _binary_gen(op, lib)
                def g(ctx: G.Ctx) -> Case:
                    # maximum/minimum require tensor operands in torch
                    shape = ctx.shape(cap=1 << 16)
                    dx = ctx.choice(pool)
                    dy = ctx.choice([d for d in pool if d != dx])
                    out_dt = D.promote(lib, dx, dy)
                    xb, xo = G.layout_for(ctx, shape)
                    yb, yo = G.layout_for(ctx, shape)
                    views = {}
                    if xo:
                        views["x"] = xo
                    if yo:
                        views["y"] = yo
                    return Case(
                        f"promote_{op}", lib, out_dt,
                        {"x": _safe_values(ctx, xb, dx), "y": _safe_values(ctx, yb, dy)},
                        dtypes={"x": dx, "y": dy}, views=views,
                        params={"mode": "tensor"}, tag=f"promote-{dx}-{dy}",
                    )
                _ = base
                return g
            code = f"{'mx' if lib == 'mlx' else 'torch'}.{op}(x, y)"
            register(OpSpec(
                f"promote_{op}", lib, "promote", _tensor_only_gen(),
                _binary_call(op, lib), _binary_ref(op), _promote_check,
                code=code, dtypes=pool, weight=0.3,
            ))
        register(OpSpec(
            "promote_where", lib, "promote", _where_gen(lib),
            lambda L, a, p, dev, out=None: L.where(a["cond"], a["x"], a["y"]),
            lambda x, p, c: [np.where(x["cond"], _cast_logical(x["x"], c.dtype), _cast_logical(x["y"], c.dtype))],
            _promote_check,
            code=f"{'mx' if lib == 'mlx' else 'torch'}.where(cond, x, y)",
            dtypes=pool, weight=0.4,
        ))
