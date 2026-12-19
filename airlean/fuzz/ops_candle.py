"""Differential fuzzer op catalog for Hugging Face `candle` (`lib="candle"`).

Uses `CandleBackend.eval_op` (persistent JSON-over-stdio Rust bridge) so `airlean dev fuzz --lib candle`
runs the same float64 reference, tolerance, and Lean triage pipeline as MLX and PyTorch.
"""
from __future__ import annotations

import math

import numpy as np

from . import dtypes as D
from . import gen as G
from . import refmath as sp
from .core import Case, OpSpec
from .opbase import exact_check, float_check, register

_FLOAT_DTS = ("float32", "float16", "bfloat16")


def _candle_call(op_name: str, arg_order: tuple[str, ...], attr_keys: tuple[str, ...] = ()):
    def call(B, a, p, dev, out=None):
        inputs = [a[k] for k in arg_order]
        attrs = {k: p[k] for k in attr_keys if k in p}
        return B.eval_op(op_name, inputs, attrs)

    return call


def _ulp_bound(k: float = 16.0, c_abs: float = 4.0):
    def bound(_x, ref, case: Case, _i: int):
        u = float(D.u(case.dtype))
        return k * u * np.maximum(np.abs(ref), 1.0) + c_abs * u

    return bound


def _rand_shape(ctx: G.Ctx) -> tuple[int, ...]:
    nd = int(ctx.rng.integers(1, 4))
    return tuple(int(ctx.rng.integers(2, 13)) for _ in range(nd))


def _gen_unary(op_name: str, dtypes=_FLOAT_DTS, *, positive: bool = False):
    def gen(ctx: G.Ctx) -> Case:
        dt = ctx.choice(dtypes)
        shp = _rand_shape(ctx)
        n = int(np.prod(shp))
        if positive:
            vals = np.exp2(ctx.rng.uniform(-4.0, 4.0, n))
        else:
            vals = ctx.rng.uniform(-3.0, 3.0, n)
        arr = D.round_to(vals.reshape(shp), dt)
        return Case(op=op_name, lib="candle", dtype=dt, inputs={"x": arr})

    return gen


def _gen_binary(op_name: str, dtypes=_FLOAT_DTS, *, nonzero_b: bool = False):
    def gen(ctx: G.Ctx) -> Case:
        dt = ctx.choice(dtypes)
        shp = _rand_shape(ctx)
        n = int(np.prod(shp))
        a = D.round_to(ctx.rng.uniform(-3.0, 3.0, n).reshape(shp), dt)
        bv = ctx.rng.uniform(-3.0, 3.0, n)
        if nonzero_b:
            bv = np.where(np.abs(bv) < 0.25, 0.5, bv)
        b = D.round_to(bv.reshape(shp), dt)
        return Case(op=op_name, lib="candle", dtype=dt, inputs={"a": a, "b": b})

    return gen


def _gen_reduce(op_name: str, dtypes=_FLOAT_DTS):
    def gen(ctx: G.Ctx) -> Case:
        dt = ctx.choice(dtypes)
        shp = _rand_shape(ctx)
        ax = int(ctx.rng.integers(0, len(shp)))
        arr = D.round_to(ctx.rng.uniform(-2.0, 2.0, int(np.prod(shp))).reshape(shp), dt)
        return Case(op=op_name, lib="candle", dtype=dt, inputs={"x": arr}, params={"axis": ax})

    return gen


def _gen_matmul(strided: bool = False):
    def gen(ctx: G.Ctx) -> Case:
        dt = ctx.choice(("float32", "float16"))
        m = int(ctx.rng.integers(2, 12))
        k = int(ctx.rng.integers(2, 16))
        n = int(ctx.rng.integers(2, 12))
        if strided:
            b0, b1 = int(ctx.rng.integers(2, 4)), int(ctx.rng.integers(2, 4))
            a = D.round_to(ctx.rng.standard_normal((b0, b1, m, k)), dt)
            b = D.round_to(ctx.rng.standard_normal((b0, b1, k, n)), dt)
            views = {"a": [("transpose", [1, 0, 2, 3])], "b": [("transpose", [1, 0, 2, 3])]}
            return Case(op="matmul_strided_batch", lib="candle", dtype=dt, inputs={"a": a, "b": b}, views=views)
        a = D.round_to(ctx.rng.standard_normal((m, k)), dt)
        b = D.round_to(ctx.rng.standard_normal((k, n)), dt)
        return Case(op="matmul", lib="candle", dtype=dt, inputs={"a": a, "b": b})

    return gen


def _gen_sdpa(causal_bd128: bool = False):
    def gen(ctx: G.Ctx) -> Case:
        if causal_bd128:
            dt = "float16"
            b, h, s, d = 1, 2, int(ctx.rng.choice([17, 33, 35])), 128
            causal = True
        else:
            dt = ctx.choice(("float32", "float16"))
            b, h = 1, int(ctx.rng.integers(1, 3))
            s = int(ctx.rng.integers(4, 18))
            d = int(ctx.rng.choice([8, 16, 32]))
            causal = bool(ctx.rng.integers(0, 2))
        scale = 1.0 / math.sqrt(float(d))
        q = D.round_to(ctx.rng.standard_normal((b, h, s, d)) * 0.5, dt)
        k = D.round_to(ctx.rng.standard_normal((b, h, s, d)) * 0.5, dt)
        v = D.round_to(ctx.rng.standard_normal((b, h, s, d)) * 0.5, dt)
        name = "sdpa_causal_bd128" if causal_bd128 else "sdpa"
        return Case(op=name, lib="candle", dtype=dt, inputs={"q": q, "k": k, "v": v},
                    params={"causal": causal, "scale": scale})

    return gen


def _sdpa_ref(x, p, _c):
    q, k, v = x["q"], x["k"], x["v"]
    scores = np.matmul(q, np.swapaxes(k, -1, -2)) * float(p["scale"])
    if p.get("causal"):
        s = scores.shape[-1]
        scores = scores + np.triu(np.full((s, s), -np.inf), k=1)
    scores = scores - np.max(scores, axis=-1, keepdims=True)
    probs = np.exp(scores)
    probs = probs / np.sum(probs, axis=-1, keepdims=True)
    return [np.matmul(probs, v)]


def _gen_norm(op_name: str):
    def gen(ctx: G.Ctx) -> Case:
        dt = ctx.choice(("float32", "float16"))
        rows = int(ctx.rng.integers(2, 8))
        cols = int(ctx.rng.integers(4, 33))
        x = D.round_to(ctx.rng.standard_normal((rows, cols)), dt)
        w = D.round_to(ctx.rng.uniform(0.5, 1.5, cols), dt)
        ins = {"x": x, "w": w}
        if op_name == "layer_norm":
            ins["b"] = D.round_to(ctx.rng.uniform(-0.5, 0.5, cols), dt)
        return Case(op=op_name, lib="candle", dtype=dt, inputs=ins, params={"eps": 1e-5})

    return gen


def _gen_index_select(ctx: G.Ctx) -> Case:
    dt = ctx.choice(("float32", "float16"))
    shp = (int(ctx.rng.integers(3, 10)), int(ctx.rng.integers(3, 10)))
    ax = int(ctx.rng.integers(0, 2))
    n_idx = int(ctx.rng.integers(1, shp[ax] + 1))
    x = D.round_to(ctx.rng.standard_normal(shp), dt)
    idx = ctx.rng.integers(0, shp[ax], n_idx).astype(np.uint32)
    return Case(op="index_select", lib="candle", dtype=dt,
                inputs={"x": x, "idx": idx}, dtypes={"idx": "uint32"}, params={"axis": ax})


def _gen_gather(ctx: G.Ctx) -> Case:
    dt = ctx.choice(("float32", "float16"))
    shp = (int(ctx.rng.integers(3, 8)), int(ctx.rng.integers(3, 8)))
    ax = int(ctx.rng.integers(0, 2))
    x = D.round_to(ctx.rng.standard_normal(shp), dt)
    idx = ctx.rng.integers(0, shp[ax], shp).astype(np.uint32)
    return Case(op="gather", lib="candle", dtype=dt,
                inputs={"x": x, "idx": idx}, dtypes={"idx": "uint32"}, params={"axis": ax})


def _gen_cat(ctx: G.Ctx) -> Case:
    dt = ctx.choice(("float32", "float16"))
    r, c = int(ctx.rng.integers(2, 8)), int(ctx.rng.integers(2, 8))
    ax = int(ctx.rng.integers(0, 2))
    a = D.round_to(ctx.rng.standard_normal((r, c)), dt)
    b = D.round_to(ctx.rng.standard_normal((r, c)), dt)
    return Case(op="cat", lib="candle", dtype=dt, inputs={"a": a, "b": b}, params={"axis": ax})


def build() -> None:
    unary_specs = [
        ("neg", lambda x: -x, False, True),
        ("abs", lambda x: np.abs(x), False, True),
        ("exp", lambda x: np.exp(x), False, False),
        ("log", lambda x: np.log(x), True, False),
        ("sqrt", lambda x: np.sqrt(x), True, False),
        ("sqr", lambda x: x * x, False, False),
        ("sin", lambda x: np.sin(x), False, False),
        ("cos", lambda x: np.cos(x), False, False),
        ("tanh", lambda x: np.tanh(x), False, False),
        ("erf", lambda x: sp.erf(x), False, False),
        ("gelu", lambda x: 0.5 * x * sp.erfc(-x / math.sqrt(2.0)), False, False),
        ("silu", lambda x: x / (1.0 + np.exp(-x)), False, False),
        ("relu", lambda x: np.maximum(x, 0.0), False, True),
        ("recip", lambda x: 1.0 / x, True, False),
    ]
    for name, fn, pos, is_exact in unary_specs:
        register(OpSpec(
            name=name, lib="candle", family="elem",
            gen=_gen_unary(name, positive=pos),
            call=_candle_call(name, ("x",)),
            ref=lambda x, _p, _c, fn=fn: [fn(x["x"])],
            check=exact_check() if is_exact else float_check(_ulp_bound(32.0, 8.0)),
            dtypes=_FLOAT_DTS, ref_float64=True,
        ))

    binary_specs = [
        ("add", lambda a, b: a + b, False, False),
        ("sub", lambda a, b: a - b, False, False),
        ("mul", lambda a, b: a * b, False, False),
        ("div", lambda a, b: a / b, True, False),
        ("maximum", lambda a, b: np.maximum(a, b), False, True),
        ("minimum", lambda a, b: np.minimum(a, b), False, True),
    ]
    for name, fn, nz, is_exact in binary_specs:
        register(OpSpec(
            name=name, lib="candle", family="elem",
            gen=_gen_binary(name, nonzero_b=nz),
            call=_candle_call(name, ("a", "b")),
            ref=lambda x, _p, _c, fn=fn: [fn(x["a"], x["b"])],
            check=exact_check() if is_exact else float_check(_ulp_bound(16.0, 4.0)),
            dtypes=_FLOAT_DTS, ref_float64=True,
        ))

    # Reductions & softmax
    register(OpSpec(
        name="sum", lib="candle", family="reduce",
        gen=_gen_reduce("sum"), call=_candle_call("sum", ("x",), ("axis",)),
        ref=lambda x, p, _c: [np.sum(x["x"], axis=p["axis"])],
        check=float_check(_ulp_bound(64.0, 16.0)), dtypes=_FLOAT_DTS,
    ))
    register(OpSpec(
        name="mean", lib="candle", family="reduce",
        gen=_gen_reduce("mean"), call=_candle_call("mean", ("x",), ("axis",)),
        ref=lambda x, p, _c: [np.mean(x["x"], axis=p["axis"])],
        check=float_check(_ulp_bound(64.0, 16.0)), dtypes=_FLOAT_DTS,
    ))
    register(OpSpec(
        name="softmax", lib="candle", family="nn",
        gen=_gen_reduce("softmax"), call=_candle_call("softmax", ("x",), ("axis",)),
        ref=lambda x, p, _c: [
            np.exp(x["x"] - np.max(x["x"], axis=p["axis"], keepdims=True))
            / np.sum(np.exp(x["x"] - np.max(x["x"], axis=p["axis"], keepdims=True)), axis=p["axis"], keepdims=True)
        ],
        check=float_check(_ulp_bound(64.0, 16.0)), dtypes=_FLOAT_DTS,
    ))
    register(OpSpec(
        name="log_softmax", lib="candle", family="nn",
        gen=_gen_reduce("log_softmax"), call=_candle_call("log_softmax", ("x",), ("axis",)),
        ref=lambda x, p, _c: [
            (x["x"] - np.max(x["x"], axis=p["axis"], keepdims=True))
            - np.log(np.sum(np.exp(x["x"] - np.max(x["x"], axis=p["axis"], keepdims=True)),
                            axis=p["axis"], keepdims=True))
        ],
        check=float_check(_ulp_bound(64.0, 16.0)), dtypes=_FLOAT_DTS,
    ))
    register(OpSpec(
        name="argmax", lib="candle", family="reduce",
        gen=_gen_reduce("argmax", dtypes=("float32", "float16")),
        call=_candle_call("argmax", ("x",), ("axis",)),
        ref=lambda x, p, _c: [np.argmax(x["x"], axis=p["axis"]).astype(np.uint32)],
        check=exact_check(), dtypes=("float32", "float16"),
    ))
    register(OpSpec(
        name="argmin", lib="candle", family="reduce",
        gen=_gen_reduce("argmin", dtypes=("float32", "float16")),
        call=_candle_call("argmin", ("x",), ("axis",)),
        ref=lambda x, p, _c: [np.argmin(x["x"], axis=p["axis"]).astype(np.uint32)],
        check=exact_check(), dtypes=("float32", "float16"),
    ))

    # Linalg & Attention (including B-candle4033 and B-candle3852 patterns)
    register(OpSpec(
        name="matmul", lib="candle", family="linalg",
        gen=_gen_matmul(strided=False), call=_candle_call("matmul", ("a", "b")),
        ref=lambda x, _p, _c: [np.matmul(x["a"], x["b"])],
        check=float_check(_ulp_bound(128.0, 32.0)), dtypes=("float32", "float16"),
    ))
    register(OpSpec(
        name="matmul_strided_batch", lib="candle", family="linalg",
        gen=_gen_matmul(strided=True), call=_candle_call("matmul", ("a", "b")),
        ref=lambda x, _p, _c: [np.matmul(x["a"], x["b"])],
        check=float_check(_ulp_bound(128.0, 32.0)), dtypes=("float32", "float16"),
    ))
    register(OpSpec(
        name="sdpa", lib="candle", family="nn",
        gen=_gen_sdpa(causal_bd128=False), call=_candle_call("sdpa", ("q", "k", "v"), ("causal", "scale")),
        ref=_sdpa_ref, check=float_check(_ulp_bound(256.0, 64.0)), dtypes=("float32", "float16"),
    ))
    register(OpSpec(
        name="sdpa_causal_bd128", lib="candle", family="nn",
        gen=_gen_sdpa(causal_bd128=True), call=_candle_call("sdpa", ("q", "k", "v"), ("causal", "scale")),
        ref=_sdpa_ref, check=float_check(_ulp_bound(256.0, 64.0)), dtypes=("float16",),
    ))
    register(OpSpec(
        name="layer_norm", lib="candle", family="nn",
        gen=_gen_norm("layer_norm"), call=_candle_call("layer_norm", ("x", "w", "b"), ("eps",)),
        ref=lambda x, p, _c: [
            ((x["x"] - np.mean(x["x"], axis=-1, keepdims=True))
             / np.sqrt(np.var(x["x"], axis=-1, keepdims=True) + float(p["eps"])))
            * x["w"] + x["b"]
        ],
        check=float_check(_ulp_bound(128.0, 32.0)), dtypes=("float32", "float16"),
    ))
    register(OpSpec(
        name="rms_norm", lib="candle", family="nn",
        gen=_gen_norm("rms_norm"), call=_candle_call("rms_norm", ("x", "w"), ("eps",)),
        ref=lambda x, p, _c: [
            (x["x"] / np.sqrt(np.mean(x["x"] ** 2, axis=-1, keepdims=True) + float(p["eps"]))) * x["w"]
        ],
        check=float_check(_ulp_bound(128.0, 32.0)), dtypes=("float32", "float16"),
    ))

    # Indexing / layout
    register(OpSpec(
        name="index_select", lib="candle", family="index",
        gen=_gen_index_select, call=_candle_call("index_select", ("x", "idx"), ("axis",)),
        ref=lambda x, p, _c: [np.take(x["x"], x["idx"].astype(np.int64), axis=p["axis"])],
        check=exact_check(), dtypes=("float32", "float16"),
    ))
    register(OpSpec(
        name="gather", lib="candle", family="index",
        gen=_gen_gather, call=_candle_call("gather", ("x", "idx"), ("axis",)),
        ref=lambda x, p, _c: [np.take_along_axis(x["x"], x["idx"].astype(np.int64), axis=p["axis"])],
        check=exact_check(), dtypes=("float32", "float16"),
    ))
    register(OpSpec(
        name="cat", lib="candle", family="index",
        gen=_gen_cat, call=_candle_call("cat", ("a", "b"), ("axis",)),
        ref=lambda x, p, _c: [np.concatenate([x["a"], x["b"]], axis=p["axis"])],
        check=exact_check(), dtypes=("float32", "float16"),
    ))
