"""Aliasing and donated-buffer metamorphic relations (C2).

Compares in-place (`op_(x)`), `out=x`, overlapping-view, and compiler-donated (`mx.compile`)
execution against out-of-place execution on independent copies of the same inputs:

  * Move / selection / exact-per-element ops (`copy`, `abs`, `neg`/`negative`, `floor`, `ceil`,
    `trunc`, `maximum`, `minimum`) and all integer/bool ops have class `exact` — violations are
    decided by Lean (`verdictcheck` `observed` `"metamorphic"`).
  * Floating-point arithmetic ops (`add`, `sub`, `mul`, `exp`, `sin`, `cos`, `tanh`, `sigmoid`)
    have class `round` — never CONFIRMED by the relation alone.
"""
from __future__ import annotations

from typing import Optional

import numpy as np

from . import dtypes as D
from . import gen as G
from .core import Case, OpSpec
from .opbase import exact_check, float_check, mkcall

EXACT_OPS = frozenset({
    "copy", "flip_copy", "abs", "neg", "negative", "floor", "ceil", "trunc", "round",
    "maximum", "minimum", "bitwise_not", "bitwise_and", "bitwise_or", "bitwise_xor",
})
INT_EXACT_OPS = frozenset({"add", "sub", "subtract", "mul", "multiply"})

TORCH_UNARY_EXACT = ("abs", "neg", "floor", "ceil", "trunc")
TORCH_UNARY_INT_ONLY = ("bitwise_not",)
TORCH_UNARY_FLOAT_ROUND = ("exp", "sin", "cos", "tanh", "sigmoid")

TORCH_BINARY_BOTH = ("add", "sub", "mul")
TORCH_BINARY_INT_ONLY = ("bitwise_and", "bitwise_or", "bitwise_xor")
TORCH_OUT_MOVE = ("maximum", "minimum")

MLX_UNARY_EXACT = ("abs", "negative", "floor", "ceil")
MLX_UNARY_FLOAT_ROUND = ("exp", "sin", "cos", "tanh")
MLX_BINARY_EXACT_MOVE = ("maximum", "minimum")
MLX_BINARY_ARITH = ("add", "subtract", "multiply")
MLX_BINARY_INT = ("bitwise_and", "bitwise_or", "bitwise_xor")

_INT_DTYPES = ("int8", "int16", "int32", "int64", "uint8")
_SIGNED_INT_DTYPES = ("int8", "int16", "int32", "int64")
_FLOAT_DTYPES = ("float32", "float16", "bfloat16")


def alias_cls(op_name: str, dtype: str) -> str:
    """Exactness class for an aliasing relation on `(op_name, dtype)`.

    Move ops and integer/bool ops are `exact`; floating-point arithmetic is `round`.
    """
    if op_name in EXACT_OPS:
        return "exact"
    if dtype not in D.FLOATS and op_name in INT_EXACT_OPS:
        return "exact"
    return "round"


def _store(a: np.ndarray, d: str) -> np.ndarray:
    if d == "bfloat16":
        return np.asarray(a, dtype=np.float32, order="C")
    if d == "bool":
        return np.asarray(a, dtype=np.bool_, order="C")
    return np.asarray(a, order="C").astype(D.storage_np(d))


def _ref_unary(x: np.ndarray, op: str, dtype: str) -> np.ndarray:
    if op == "bitwise_not":
        return np.bitwise_not(x)
    if op == "abs":
        return np.abs(x)
    if op in ("neg", "negative"):
        return -x
    if op == "floor":
        return np.floor(x)
    if op == "ceil":
        return np.ceil(x)
    if op == "trunc":
        return np.trunc(x)
    if op == "round":
        return np.rint(x)
    if op == "exp":
        return np.exp(x)
    if op == "sin":
        return np.sin(x)
    if op == "cos":
        return np.cos(x)
    if op == "tanh":
        return np.tanh(x)
    if op == "sigmoid":
        return 1.0 / (1.0 + np.exp(-x))
    raise ValueError(f"unknown unary alias op: {op}")


def _ref_binary(a: np.ndarray, b: np.ndarray, op: str, dtype: str) -> np.ndarray:
    if op == "add":
        r = a + b
    elif op in ("sub", "subtract"):
        r = a - b
    elif op in ("mul", "multiply"):
        r = a * b
    elif op == "maximum":
        r = np.maximum(a, b)
    elif op == "minimum":
        r = np.minimum(a, b)
    elif op == "bitwise_and":
        r = np.bitwise_and(a, b)
    elif op == "bitwise_or":
        r = np.bitwise_or(a, b)
    elif op == "bitwise_xor":
        r = np.bitwise_xor(a, b)
    else:
        raise ValueError(f"unknown binary alias op: {op}")
    if dtype not in D.FLOATS and dtype != "bool":
        return np.asarray(r, dtype=D.storage_np(dtype))
    return r


def _alias_check(got, variants, case: Case):
    op_name = case.params.get("op", "copy")
    if alias_cls(op_name, case.dtype) == "exact":
        return exact_check()(got, variants, case)
    return float_check(lambda _x, r, _c, _i: np.maximum(np.abs(r), 1.0) * 1e-2)(got, variants, case)


# ----------------------------------------------------------------------------- PyTorch specs

_TORCH_CODE = {
    # op_(x) vs op(x) on fresh clone of x (with optional non-contiguous layout view)
    "inplace_unary": (
        "(lambda b, ref: (getattr(b, p['op'] + '_')(), ref))"
        "(x.clone(), getattr(torch, p['op'])(x.clone()))"
    ),
    # self-aliasing b.op_(b), interleaved same-storage b[..., ::2].op_(b[..., 1::2]),
    # or half-split same-storage b[:k].op_(b[k:2*k]) vs out-of-place on cloned operands
    "inplace_binary": (
        "(lambda b, ref: ("
        "(getattr(b, p['op'] + '_') (b) if p['mode'] == 'self' else "
        " (getattr(b[..., ::2], p['op'] + '_')(b[..., 1::2]), b[..., ::2])[1] if p['mode'] == 'interleaved' else "
        " (getattr(b[:p['k']], p['op'] + '_')(b[p['k']:2*p['k']]), b[:p['k']])[1]), "
        "ref))"
        "(x.clone(), "
        "(getattr(torch, p['op'])(x.clone(), x.clone()) if p['mode'] == 'self' else "
        " getattr(torch, p['op'])(x[..., ::2].clone(), x[..., 1::2].clone()) if p['mode'] == 'interleaved' else "
        " getattr(torch, p['op'])(x[:p['k']].clone(), x[p['k']:2*p['k']].clone())))"
    ),
    # torch.op(..., out=...) where out aliases an input tensor or same-buffer slice
    "out_param": (
        "(lambda b, ref: ("
        "(getattr(torch, p['op'])(b, out=b) if p['mode'] == 'unary_self' else "
        " getattr(torch, p['op'])(b, b, out=b) if p['mode'] == 'binary_self' else "
        " getattr(torch, p['op'])(b[..., ::2], b[..., 1::2], out=b[..., ::2])), "
        "ref))"
        "(x.clone(), "
        "(getattr(torch, p['op'])(x.clone()) if p['mode'] == 'unary_self' else "
        " getattr(torch, p['op'])(x.clone(), x.clone()) if p['mode'] == 'binary_self' else "
        " getattr(torch, p['op'])(x[..., ::2].clone(), x[..., 1::2].clone())))"
    ),
    # same-buffer copy_ (interleaved / half-split / flip) and read-read overlapping views
    "overlap_views": (
        "(lambda b, ref: ("
        "((b[..., ::2].copy_(b[..., 1::2]), b[..., ::2])[1] if p['mode'] == 'copy_interleaved' else "
        " (b[:p['k']].copy_(b[p['k']:2*p['k']]), b[:p['k']])[1] if p['mode'] == 'copy_half' else "
        " (b.copy_(torch.flip(b, [0])), b)[1] if p['mode'] == 'flip_copy' else "
        " getattr(torch, p['op'])(b[:-1], b[1:]) if p['mode'] == 'read_shift' else "
        " getattr(torch, p['op'])(b, b.transpose(-2, -1))), "
        "ref))"
        "(x.clone(), "
        "(x[..., 1::2].clone() if p['mode'] == 'copy_interleaved' else "
        " x[p['k']:2*p['k']].clone() if p['mode'] == 'copy_half' else "
        " torch.flip(x.clone(), [0]) if p['mode'] == 'flip_copy' else "
        " getattr(torch, p['op'])(x[:-1].clone(), x[1:].clone()) if p['mode'] == 'read_shift' else "
        " getattr(torch, p['op'])(x.clone(), x.transpose(-2, -1).clone())))"
    ),
    # unaligned storage-offset in-place / out= / disjoint same-storage shift copy vs out-of-place clones
    "unaligned_offset_alias": (
        "(lambda b, ref: ("
        "(getattr(torch, p['op'])(b[1:1+p['n']], out=b[1:1+p['n']]) if p['mode'] == 'out_unary' else "
        " getattr(torch, p['op'])(b[1:1+p['n']], b[1+p['n']:1+2*p['n']], out=b[1:1+p['n']]) if p['mode'] == 'out_shift' else "
        " (b[1:1+p['n']].copy_(b[1+p['n']:1+2*p['n']]), b[1:1+p['n']])[1]), "
        "ref))"
        "(x.clone(), "
        "(getattr(torch, p['op'])(x[1:1+p['n']].clone()) if p['mode'] == 'out_unary' else "
        " getattr(torch, p['op'])(x[1:1+p['n']].clone(), x[1+p['n']:1+2*p['n']].clone()) if p['mode'] == 'out_shift' else "
        " x[1+p['n']:1+2*p['n']].clone()))"
    ),
}


def _torch_gen(name: str):
    def g(ctx: G.Ctx) -> Case:
        if name == "inplace_unary":
            d = ctx.choice(_FLOAT_DTYPES + _SIGNED_INT_DTYPES)
            if d in D.FLOATS:
                op = ctx.choice(TORCH_UNARY_EXACT + TORCH_UNARY_FLOAT_ROUND)
            else:
                op = ctx.choice(("abs", "neg") + TORCH_UNARY_INT_ONLY)
            nd = int(ctx.choice([1, 2, 2, 3]))
            shape = ctx.shape(nd, pool=G.SMALL, cap=1 << 14)
            arr, views = G.make_input(ctx, shape, d)
            if d in D.FLOATS and op in ("exp", "sigmoid"):
                arr = np.clip(arr, -4.0, 4.0).astype(arr.dtype)
            if d in _SIGNED_INT_DTYPES and op in ("abs", "neg"):
                lo = np.iinfo(np.dtype(d)).min
                arr = np.where(arr == lo, lo + 1, arr).astype(arr.dtype)
            return Case(f"alias_{name}", "torch", d, {"x": arr}, {}, {"x": views}, {"op": op})

        if name == "inplace_binary":
            d = ctx.choice(_FLOAT_DTYPES + _INT_DTYPES)
            if d in D.FLOATS:
                op = ctx.choice(TORCH_BINARY_BOTH)
            else:
                op = ctx.choice(TORCH_BINARY_BOTH + TORCH_BINARY_INT_ONLY)
            mode = ctx.choice(("self", "interleaved", "half"))
            if mode == "interleaved":
                r = int(ctx.choice([2, 3, 4, 8]))
                c = int(ctx.choice([2, 4, 6, 8, 16])) * 2
                shape = (r, c)
                k = 0
            elif mode == "half":
                k = int(ctx.choice([2, 3, 4, 8]))
                c = int(ctx.choice([2, 4, 8, 16]))
                shape = (2 * k, c)
            else:
                shape = ctx.shape(int(ctx.choice([1, 2, 3])), pool=G.SMALL, cap=1 << 14)
                k = 0
            arr, views = G.make_input(ctx, shape, d, layout=(mode == "self"))
            return Case(f"alias_{name}", "torch", d, {"x": arr}, {}, {"x": views},
                        {"op": op, "mode": mode, "k": k})

        if name == "out_param":
            mode = ctx.choice(("unary_self", "binary_self", "interleaved"))
            if mode == "unary_self":
                d = ctx.choice(_FLOAT_DTYPES + _SIGNED_INT_DTYPES)
                op = ctx.choice(("abs", "neg") + (() if d in D.FLOATS else TORCH_UNARY_INT_ONLY))
                shape = ctx.shape(int(ctx.choice([1, 2, 3])), pool=G.SMALL, cap=1 << 14)
                arr, views = G.make_input(ctx, shape, d)
                if d in _SIGNED_INT_DTYPES and op in ("abs", "neg"):
                    lo = np.iinfo(np.dtype(d)).min
                    arr = np.where(arr == lo, lo + 1, arr).astype(arr.dtype)
            else:
                d = ctx.choice(_FLOAT_DTYPES + _INT_DTYPES)
                ops_pool = (TORCH_OUT_MOVE + TORCH_BINARY_BOTH) if d in D.FLOATS else (
                    TORCH_OUT_MOVE + TORCH_BINARY_BOTH + TORCH_BINARY_INT_ONLY
                )
                op = ctx.choice(ops_pool)
                if mode == "interleaved":
                    shape = (int(ctx.choice([2, 3, 4, 8])), int(ctx.choice([2, 4, 6, 8])) * 2)
                    arr, views = G.make_input(ctx, shape, d, layout=False)
                else:
                    shape = ctx.shape(int(ctx.choice([1, 2, 3])), pool=G.SMALL, cap=1 << 14)
                    arr, views = G.make_input(ctx, shape, d)
            return Case(f"alias_{name}", "torch", d, {"x": arr}, {}, {"x": views}, {"op": op, "mode": mode})

        if name == "unaligned_offset_alias":
            mode = ctx.choice(("out_unary", "out_shift", "copy_shift"))
            d = ctx.choice(_FLOAT_DTYPES + _SIGNED_INT_DTYPES)
            n = int(ctx.choice([7, 15, 31, 63]))
            shape = (2 * n + 4,) if mode in ("out_shift", "copy_shift") else (n + 4,)
            arr, _ = G.make_input(ctx, shape, d, layout=False)
            if mode == "out_unary":
                op = ctx.choice(TORCH_UNARY_EXACT if d in D.FLOATS else ("abs", "neg"))
                if d in _SIGNED_INT_DTYPES:
                    lo = np.iinfo(np.dtype(d)).min
                    arr = np.where(arr == lo, lo + 1, arr).astype(arr.dtype)
            elif mode == "out_shift":
                op = ctx.choice(TORCH_OUT_MOVE + TORCH_BINARY_BOTH)
            else:
                op = "copy"
            return Case(f"alias_{name}", "torch", d, {"x": arr}, {}, {}, {"op": op, "mode": mode, "n": n})

        # overlap_views
        mode = ctx.choice(("copy_interleaved", "copy_half", "flip_copy", "read_shift", "read_transpose"))
        d = ctx.choice(_FLOAT_DTYPES + _INT_DTYPES)
        k = 0
        if mode == "copy_interleaved":
            op = "copy"
            shape = (int(ctx.choice([2, 3, 4, 8])), int(ctx.choice([2, 4, 6, 8])) * 2)
        elif mode == "copy_half":
            op = "copy"
            k = int(ctx.choice([2, 3, 4, 8]))
            shape = (2 * k, int(ctx.choice([2, 4, 8, 16])))
        elif mode == "flip_copy":
            op = "flip_copy"
            shape = (int(ctx.choice([3, 4, 7, 16])), int(ctx.choice([2, 4, 8])))
        elif mode == "read_shift":
            op = ctx.choice(TORCH_OUT_MOVE + TORCH_BINARY_BOTH)
            shape = (int(ctx.choice([3, 5, 8, 16])), int(ctx.choice([2, 4, 8])))
        else:
            op = ctx.choice(TORCH_OUT_MOVE + TORCH_BINARY_BOTH)
            n = int(ctx.choice([2, 3, 4, 8, 16]))
            shape = (n, n)
        arr, _ = G.make_input(ctx, shape, d, layout=False)
        return Case(f"alias_{name}", "torch", d, {"x": arr}, {}, {}, {"op": op, "mode": mode, "k": k})
    return g


def _torch_ref(name: str):
    def ref(x, p, case):
        arr = x["x"]
        d = case.dtype
        op = p["op"]
        if name == "inplace_unary":
            out = _ref_unary(arr, op, d)
        elif name == "inplace_binary":
            mode = p["mode"]
            if mode == "self":
                out = _ref_binary(arr, arr, op, d)
            elif mode == "interleaved":
                out = _ref_binary(arr[..., ::2], arr[..., 1::2], op, d)
            else:
                k = p["k"]
                out = _ref_binary(arr[:k], arr[k:2 * k], op, d)
        elif name == "out_param":
            mode = p["mode"]
            if mode == "unary_self":
                out = _ref_unary(arr, op, d)
            elif mode == "binary_self":
                out = _ref_binary(arr, arr, op, d)
            else:
                out = _ref_binary(arr[..., ::2], arr[..., 1::2], op, d)
        elif name == "unaligned_offset_alias":
            mode, n = p["mode"], p["n"]
            if mode == "out_unary":
                out = _ref_unary(arr[1:1 + n], op, d)
            elif mode == "out_shift":
                out = _ref_binary(arr[1:1 + n], arr[1 + n:1 + 2 * n], op, d)
            else:
                out = arr[1 + n:1 + 2 * n]
        else:
            mode = p["mode"]
            if mode == "copy_interleaved":
                out = arr[..., 1::2]
            elif mode == "copy_half":
                k = p["k"]
                out = arr[k:2 * k]
            elif mode == "flip_copy":
                out = np.flip(arr, axis=0)
            elif mode == "read_shift":
                out = _ref_binary(arr[:-1], arr[1:], op, d)
            else:
                out = _ref_binary(arr, np.swapaxes(arr, -2, -1), op, d)
        return [out, out]
    return ref


# ----------------------------------------------------------------------------- MLX specs

_MLX_CODE = {
    # mx.compile buffer donation on unary ops and overlapping views vs eager out-of-place
    "compile_donate": (
        "(mx.compile(lambda a: getattr(mx, p['op'])(a))(x), getattr(mx, p['op'])(mx.array(x))) "
        "if p['mode'] == 'unary' else "
        "(mx.compile(lambda a: getattr(mx, p['op'])(a[:-1], a[1:]))(x), "
        " getattr(mx, p['op'])(mx.array(x[:-1]), mx.array(x[1:]))) "
        "if p['mode'] == 'shift' else "
        "(mx.compile(lambda a: getattr(mx, p['op'])(a[..., ::2], a[..., 1::2]))(x), "
        " getattr(mx, p['op'])(mx.array(x[..., ::2]), mx.array(x[..., 1::2]))) "
        "if p['mode'] == 'interleaved' else "
        "(mx.compile(lambda a: getattr(mx, p['op'])(a, mx.swapaxes(a, -2, -1)))(x), "
        " getattr(mx, p['op'])(mx.array(x), mx.array(mx.swapaxes(x, -2, -1))))"
    ),
    # MLX .at[...] in-place-style slice updates reading from an overlapping slice of the same array
    "overlap_slice": (
        "(getattr(x.at[1:], p['op'])(x[:-1])[1:], getattr(mx, p['ref_op'])(mx.array(x[1:]), mx.array(x[:-1]))) "
        "if p['mode'] == 'shift_r' else "
        "(getattr(x.at[:-1], p['op'])(x[1:])[:-1], getattr(mx, p['ref_op'])(mx.array(x[:-1]), mx.array(x[1:]))) "
        "if p['mode'] == 'shift_l' else "
        "(getattr(x.at[:], p['op'])(mx.swapaxes(x, -2, -1)), getattr(mx, p['ref_op'])(mx.array(x), mx.array(mx.swapaxes(x, -2, -1))))"
    ),
    # unaligned storage-offset slice donation and overlapping slice update in MLX
    "unaligned_offset_alias": (
        "(mx.compile(lambda a: getattr(mx, p['op'])(a[1:1+p['n']]))(x), "
        " getattr(mx, p['op'])(mx.array(x[1:1+p['n']]))) "
        "if p['mode'] == 'donate_unary' else "
        "(getattr(x.at[1:1+p['n']], p['op'])(x[2:2+p['n']])[1:1+p['n']], "
        " getattr(mx, p['ref_op'])(mx.array(x[1:1+p['n']]), mx.array(x[2:2+p['n']])))"
    ),
}


def _mlx_gen(name: str):
    def g(ctx: G.Ctx) -> Case:
        if name == "compile_donate":
            mode = ctx.choice(("unary", "shift", "interleaved", "transpose"))
            if mode == "unary":
                d = ctx.choice(_FLOAT_DTYPES + _SIGNED_INT_DTYPES)
                op = ctx.choice((MLX_UNARY_EXACT + MLX_UNARY_FLOAT_ROUND) if d in D.FLOATS else ("abs", "negative"))
                shape = ctx.shape(int(ctx.choice([1, 2, 3])), pool=G.SMALL, cap=1 << 14)
                arr, _ = G.make_input(ctx, shape, d, layout=False)
                if d in D.FLOATS and op == "exp":
                    arr = np.clip(arr, -4.0, 4.0).astype(arr.dtype)
                if d in _SIGNED_INT_DTYPES and op in ("abs", "negative"):
                    lo = np.iinfo(np.dtype(d)).min
                    arr = np.where(arr == lo, lo + 1, arr).astype(arr.dtype)
            else:
                d = ctx.choice(_FLOAT_DTYPES + _INT_DTYPES + ("uint32",))
                ops_pool = (MLX_BINARY_EXACT_MOVE + MLX_BINARY_ARITH) if d in D.FLOATS else (
                    MLX_BINARY_EXACT_MOVE + MLX_BINARY_ARITH + MLX_BINARY_INT
                )
                op = ctx.choice(ops_pool)
                if mode == "shift":
                    shape = (int(ctx.choice([3, 5, 8, 16])), int(ctx.choice([2, 4, 8])))
                elif mode == "interleaved":
                    shape = (int(ctx.choice([2, 3, 4, 8])), int(ctx.choice([2, 4, 6, 8])) * 2)
                else:
                    n = int(ctx.choice([2, 3, 4, 8, 16]))
                    shape = (n, n)
                arr, _ = G.make_input(ctx, shape, d, layout=False)
            return Case(f"alias_{name}", "mlx", d, {"x": arr}, {}, {}, {"op": op, "mode": mode})

        if name == "unaligned_offset_alias":
            mode = ctx.choice(("donate_unary", "at_shift"))
            d = ctx.choice(_FLOAT_DTYPES + _SIGNED_INT_DTYPES)
            n = int(ctx.choice([7, 15, 31, 63]))
            arr, _ = G.make_input(ctx, (n + 4,), d, layout=False)
            if mode == "donate_unary":
                op = ctx.choice(MLX_UNARY_EXACT if d in D.FLOATS else ("abs", "negative"))
                if d in _SIGNED_INT_DTYPES:
                    lo = np.iinfo(np.dtype(d)).min
                    arr = np.where(arr == lo, lo + 1, arr).astype(arr.dtype)
                return Case(f"alias_{name}", "mlx", d, {"x": arr}, {}, {}, {"op": op, "mode": mode, "n": n})
            op = ctx.choice(("add", "maximum", "minimum"))
            return Case(f"alias_{name}", "mlx", d, {"x": arr}, {}, {}, {"op": op, "ref_op": op, "mode": mode, "n": n})

        # overlap_slice
        mode = ctx.choice(("shift_r", "shift_l", "transpose"))
        d = ctx.choice(_FLOAT_DTYPES + _INT_DTYPES + ("uint32",))
        op = ctx.choice(("add", "maximum", "minimum"))
        if mode == "transpose":
            n = int(ctx.choice([2, 3, 4, 8, 16]))
            shape = (n, n)
        else:
            shape = (int(ctx.choice([3, 5, 8, 16])), int(ctx.choice([2, 4, 8])))
        arr, _ = G.make_input(ctx, shape, d, layout=False)
        return Case(f"alias_{name}", "mlx", d, {"x": arr}, {}, {}, {"op": op, "ref_op": op, "mode": mode})
    return g


def _mlx_ref(name: str):
    def ref(x, p, case):
        arr = x["x"]
        d = case.dtype
        op = p["op"]
        mode = p["mode"]
        if name == "compile_donate":
            if mode == "unary":
                out = _ref_unary(arr, op, d)
            elif mode == "shift":
                out = _ref_binary(arr[:-1], arr[1:], op, d)
            elif mode == "interleaved":
                out = _ref_binary(arr[..., ::2], arr[..., 1::2], op, d)
            else:
                out = _ref_binary(arr, np.swapaxes(arr, -2, -1), op, d)
        elif name == "unaligned_offset_alias":
            n = p["n"]
            if mode == "donate_unary":
                out = _ref_unary(arr[1:1 + n], op, d)
            else:
                out = _ref_binary(arr[1:1 + n], arr[2:2 + n], op, d)
        else:
            if mode == "shift_r":
                out = _ref_binary(arr[1:], arr[:-1], op, d)
            elif mode == "shift_l":
                out = _ref_binary(arr[:-1], arr[1:], op, d)
            else:
                out = _ref_binary(arr, np.swapaxes(arr, -2, -1), op, d)
        return [out, out]
    return ref


_ALIAS_SPECS: dict[str, list[OpSpec]] = {}


def alias_specs(lib: str) -> list[OpSpec]:
    """Return the aliasing / donated-buffer OpSpecs for `lib` (`torch` or `mlx`)."""
    from .metamorphic import MetaRel
    if lib not in _ALIAS_SPECS:
        out: list[OpSpec] = []
        if lib == "torch":
            for name, code in _TORCH_CODE.items():
                dts = _FLOAT_DTYPES + _INT_DTYPES
                s = OpSpec(
                    f"alias_{name}", "torch", "alias", _torch_gen(name), mkcall("torch", code),
                    _torch_ref(name), _alias_check, code=code, dtypes=dts, weight=1.0,
                    category="incorrect algorithm",
                )
                s.metamorphic = (MetaRel("alias", "exact",
                                         "in-place / out= / overlapping-view result must match out-of-place"),)
                out.append(s)
        elif lib == "mlx":
            for name, code in _MLX_CODE.items():
                dts = _FLOAT_DTYPES + _INT_DTYPES + ("uint32",)
                s = OpSpec(
                    f"alias_{name}", "mlx", "alias", _mlx_gen(name), mkcall("mlx", code),
                    _mlx_ref(name), _alias_check, code=code, dtypes=dts, weight=1.0,
                    category="incorrect algorithm",
                )
                s.metamorphic = (MetaRel("alias", "exact",
                                         "compiled buffer donation / overlapping slice update must match out-of-place"),)
                out.append(s)
        _ALIAS_SPECS[lib] = out
    return _ALIAS_SPECS[lib]


def build_alias(spec: OpSpec, case: Case, rel, rng) -> Optional[object]:
    """Build a `MetaCase` for an aliasing / donated-buffer spec, resolving exact vs round class."""
    from .metamorphic import Compare, MetaCase, Variant, _is_float, _with_inputs

    op_name = case.params.get("op", "copy")
    cls = alias_cls(op_name, case.dtype)
    ins = {}
    for n, raw in case.inputs.items():
        d = case.dt(n)
        a = np.array(raw, copy=True)
        if _is_float(d):
            a64 = a.astype(np.float64)
            if d in ("float32", "bfloat16"):
                a64[(np.abs(a64) < D.min_normal(d)) & (a64 != 0)] = 0.0
            bad = ~np.isfinite(a64)
            a64[bad] = 1.0
            a = D.round_to(a64, d)
        ins[n] = _store(a, d)
    c = _with_inputs(case, ins, views=case.views, tag="+alias")
    kind = f"{spec.name}:{op_name}:{case.params.get('mode', 'default')}"
    mc = MetaCase("alias", kind, spec, cls, rel, [Variant("program", spec, c)])
    mc.compares = [Compare((0, 0, []), (0, 1, []))]
    return mc
