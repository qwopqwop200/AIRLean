"""PyTorch in-place index / fill / copy ops whose `self` may be a non-contiguous view.

The result is `self` itself, so the op has to write through the view's strides (offset,
padded rows, a size-1 dimension with a large stride, transposed storage). Indices are unique
(a permutation prefix), so every op is deterministic and exact:
  index_copy_ / index_fill_ / masked_fill_ / copy_ / index_reduce_(amax|amin): values only move;
  index_add_: one rounded add per element (unique indices).
"""
from __future__ import annotations

import numpy as np

from . import dtypes as D
from . import gen as G
from .core import Case, OpSpec
from .opbase import exact_check, float_check, mkcall, register, ulp_bound

DTYPES = ("float32", "float16", "bfloat16", "int16", "int32", "int64")


def _gen(name):
    def g(ctx: G.Ctx) -> Case:
        d = ctx.choice(DTYPES)
        nd = int(ctx.choice([1, 2, 2, 3]))
        shape = list(ctx.shape(nd, pool=G.MED, cap=1 << 20))
        dim = int(ctx.rng.integers(nd))
        if ctx.coin(0.35):
            shape[dim] = 1
        shape = tuple(shape)
        ins, views, dts = {}, {}, {}
        ins["x"], views["x"] = G.make_input(ctx, shape, d, allow=("contig", "transpose", "slice"))  # no stride-0 self
        params = {"dim": dim}
        n = shape[dim]
        if name in ("index_copy_", "index_fill_", "index_add_", "index_reduce_"):
            k = int(ctx.rng.integers(1, n + 1)) if n else 0
            ins["i"] = ctx.rng.permutation(n)[:k].astype(np.int64)
            dts["i"] = "int64"
            if name != "index_fill_":
                vs = list(shape)
                vs[dim] = k
                ins["v"], views["v"] = G.make_input(ctx, tuple(vs), d)
            else:
                params["val"] = float(ctx.choice([0.0, 1.5, -2.0, 7.0])) if d in D.FLOATS else int(ctx.choice([0, 3, -5]))
            if name == "index_reduce_":
                params["reduce"] = ctx.choice(["amax", "amin"])
        elif name == "masked_fill_":
            bshape, ops = G.layout_for(ctx, shape)
            ins["m"] = ctx.rng.random(bshape) < ctx.choice([0.1, 0.5, 0.9])
            views["m"] = ops
            dts["m"] = "bool"
            params["val"] = float(ctx.choice([0.0, 1.5, -2.0])) if d in D.FLOATS else int(ctx.choice([0, 3, -5]))
        elif name == "copy_":
            ins["y"], views["y"] = G.make_input(ctx, shape, d)
        return Case(name, "torch", d, ins, dts, views, params)
    return g


def _idx(p, nd, i):
    sl = [slice(None)] * nd
    sl[p["dim"]] = i
    return tuple(sl)


def _ref(name):
    def ref(x, p, case):
        r = np.array(x["x"], copy=True)
        nd = r.ndim
        if name == "index_copy_":
            r[_idx(p, nd, x["i"])] = x["v"]
        elif name == "index_fill_":
            r[_idx(p, nd, x["i"])] = p["val"]
        elif name == "index_add_":
            r[_idx(p, nd, x["i"])] = r[_idx(p, nd, x["i"])] + x["v"]
            if case.dtype in D.INTS:
                r = D.int_wrap(r, case.dtype)
        elif name == "index_reduce_":
            f = np.maximum if p["reduce"] == "amax" else np.minimum
            r[_idx(p, nd, x["i"])] = f(r[_idx(p, nd, x["i"])], x["v"])
        elif name == "masked_fill_":
            r[np.broadcast_to(x["m"], r.shape)] = p["val"]
        elif name == "copy_":
            r = np.array(x["y"], copy=True)
        if case.dtype in D.FLOATS:
            r = D.round_to(r, case.dtype).astype(np.float64)
        return [r]
    return ref


CODE = {
    "index_copy_": "x.index_copy_(p['dim'], i, v)",
    "index_fill_": "x.index_fill_(p['dim'], i, p['val'])",
    "index_add_": "x.index_add_(p['dim'], i, v)",
    "index_reduce_": "x.index_reduce_(p['dim'], i, v, p['reduce'], include_self=True)",
    "masked_fill_": "x.masked_fill_(m, p['val'])",
    "copy_": "x.copy_(y)",
}


def build():
    for name, code in CODE.items():
        chk = float_check(ulp_bound(1)) if name == "index_add_" else exact_check()
        register(OpSpec(name, "torch", "inplace", _gen(name), mkcall("torch", code), _ref(name), chk, code=code,
                        dtypes=DTYPES, weight=0.6, category="incorrect algorithm",
                        note="in-place op writing through the strides of a possibly non-contiguous self"))
