"""tinygrad Metal target driver: elementwise, reduction, and in-place assign workloads.

Runs under `airlean.targets.driver` or standalone:

    python -m airlean.targets.tinygrad --chunk 0 --nchunks 4 --out func.jsonl [--list]

Supports `--device gpu` (tinygrad `METAL`) and `--device cpu` (tinygrad `CPU`) so
`airlean.targets.triage` can confirm GPU-only compilation or runtime errors (such as
`B-tinygrad18701`, bfloat16 `floor`/`ceil`/`round`/`%`/`//` on tinygrad 0.14.0) and
check values against a float64 NumPy reference.
"""
from __future__ import annotations

import numpy as np

from .common import case_seed, list_cases, parser, run_chunk, select

UNARY_OPS = ("floor", "ceil", "round", "trunc", "abs", "exp", "sin", "cos", "sqrt", "relu", "silu")
BINARY_OPS = ("add", "sub", "mul", "div", "mod", "floordiv")
REDUCE_OPS = ("sum", "max", "softmax")
INT_OPS = ("add", "mul", "floordiv", "mod", "lt", "eq")
CAST_OPS = ("f32_to_f16", "f32_to_bf16", "f16_to_f32", "bf16_to_f32", "f32_to_i32")
FDTYPES = ("float32", "float16", "bfloat16")
IDTYPES = ("int32", "uint8")
EPS = {"float32": 2.0 ** -23, "float16": 2.0 ** -10, "bfloat16": 2.0 ** -7, "int32": 0.0, "uint8": 0.0}


def cases() -> list[tuple[str, dict]]:
    out: list[tuple[str, dict]] = []

    def add(**spec):
        out.append(("/".join(f"{k}={spec[k]}" for k in sorted(spec)), spec))

    for op in UNARY_OPS:
        for dt in FDTYPES:
            add(kind="un", op=op, dtype=dt)
    for op in BINARY_OPS:
        for dt in FDTYPES:
            add(kind="bin", op=op, dtype=dt)
    for op in REDUCE_OPS:
        for dt in FDTYPES:
            add(kind="red", op=op, dtype=dt)
    for dt in FDTYPES:
        add(kind="assign", op="assign_shift", dtype=dt)
    for dt in FDTYPES:
        add(kind="matmul", op="matmul", dtype=dt)
    for dt in ("float32", "float16"):
        add(kind="conv2d", op="conv2d", dtype=dt)
    for op in INT_OPS:
        for dt in IDTYPES:
            add(kind="int", op=op, dtype=dt)
    for op in CAST_OPS:
        add(kind="cast", op=op, dtype="float32")
    return out


def _ref_unary(op: str, x: np.ndarray) -> np.ndarray:
    x64 = x.astype(np.float64)
    if op == "floor":
        return np.floor(x64)
    if op == "ceil":
        return np.ceil(x64)
    if op == "round":
        return np.rint(x64)
    if op == "trunc":
        return np.trunc(x64)
    if op == "abs":
        return np.abs(x64)
    if op == "exp":
        return np.exp(x64)
    if op == "sin":
        return np.sin(x64)
    if op == "cos":
        return np.cos(x64)
    if op == "sqrt":
        return np.sqrt(np.abs(x64) + 0.25)
    if op == "relu":
        return np.maximum(x64, 0.0)
    if op == "silu":
        return x64 / (1.0 + np.exp(-x64))
    raise ValueError(op)


def _ref_binary(op: str, x: np.ndarray, y: np.ndarray) -> np.ndarray:
    x64, y64 = x.astype(np.float64), y.astype(np.float64)
    if op == "add":
        return x64 + y64
    if op == "sub":
        return x64 - y64
    if op == "mul":
        return x64 * y64
    if op == "div":
        return x64 / y64
    if op == "mod":
        return np.remainder(x64, y64)
    if op == "floordiv":
        return np.floor(x64 / y64)
    raise ValueError(op)


def _ref_int(op: str, x: np.ndarray, y: np.ndarray) -> np.ndarray:
    x64, y64 = x.astype(np.int64), y.astype(np.int64)
    if op == "add":
        return (x64 + y64).astype(x.dtype).astype(np.float64)
    if op == "mul":
        return (x64 * y64).astype(x.dtype).astype(np.float64)
    if op == "floordiv":
        # C/Metal integer division truncates toward zero for signed ints; test positive values for portability.
        return np.trunc(x64 / y64).astype(x.dtype).astype(np.float64)
    if op == "mod":
        return (x64 - np.trunc(x64 / y64).astype(np.int64) * y64).astype(x.dtype).astype(np.float64)
    if op == "lt":
        return (x64 < y64).astype(np.float64)
    if op == "eq":
        return (x64 == y64).astype(np.float64)
    raise ValueError(op)


def _ref_conv2d(x: np.ndarray, w: np.ndarray) -> np.ndarray:
    """Reference valid-padding NCHW 2D convolution in float64."""
    x64, w64 = x.astype(np.float64), w.astype(np.float64)
    n, ci, h, w_in = x64.shape
    co, _, kh, kw = w64.shape
    oh, ow = h - kh + 1, w_in - kw + 1
    out = np.zeros((n, co, oh, ow), dtype=np.float64)
    for b in range(n):
        for oc in range(co):
            for oy in range(oh):
                for ox in range(ow):
                    out[b, oc, oy, ox] = np.sum(x64[b, :, oy:oy + kh, ox:ox + kw] * w64[oc])
    return out


def _tg_dtype(dtypes_mod, name: str):
    return getattr(dtypes_mod, name)


def _run_case(cid: str, spec: dict, device: str) -> dict:
    try:
        from tinygrad import Tensor, dtypes
    except ImportError as exc:
        return {"status": "error", "detail": {"error": f"tinygrad not installed: {exc}"}}

    dev = "METAL" if device == "gpu" else "CPU"
    dt_name = spec["dtype"]
    tg_dt = _tg_dtype(dtypes, dt_name)
    rng = np.random.default_rng(case_seed(cid))
    kind = spec["kind"]
    op = spec["op"]

    if kind == "un":
        vals = rng.uniform(-3.0, 3.0, size=64).astype(np.float32)
        if op in ("floor", "ceil", "round", "trunc"):
            vals[:5] = np.array([1.5, -2.5, 3.7, 100.0, -0.3], dtype=np.float32)
        t = Tensor(vals, device=dev).cast(tg_dt)
        if op == "sqrt":
            out_t = (t.abs() + 0.25).sqrt()
        else:
            out_t = getattr(t, op)()
        got = out_t.cast(dtypes.float32).numpy()
        # Cast inputs through the target dtype on CPU so reference matches quantized inputs
        in_q = Tensor(vals, device="CPU").cast(tg_dt).cast(dtypes.float32).numpy()
        ref = _ref_unary(op, in_q)
    elif kind == "bin":
        x_vals = rng.uniform(-5.0, 5.0, size=64).astype(np.float32)
        y_vals = rng.choice([-2.0, -1.5, 0.5, 1.5, 2.0, 3.0], size=64).astype(np.float32)
        tx = Tensor(x_vals, device=dev).cast(tg_dt)
        ty = Tensor(y_vals, device=dev).cast(tg_dt)
        if op == "add":
            out_t = tx + ty
        elif op == "sub":
            out_t = tx - ty
        elif op == "mul":
            out_t = tx * ty
        elif op == "div":
            out_t = tx / ty
        elif op == "mod":
            out_t = tx % ty
        elif op == "floordiv":
            out_t = tx // ty
        else:
            raise ValueError(op)
        got = out_t.cast(dtypes.float32).numpy()
        xq = Tensor(x_vals, device="CPU").cast(tg_dt).cast(dtypes.float32).numpy()
        yq = Tensor(y_vals, device="CPU").cast(tg_dt).cast(dtypes.float32).numpy()
        ref = _ref_binary(op, xq, yq)
    elif kind == "red":
        vals = rng.uniform(-2.0, 2.0, size=(4, 65)).astype(np.float32)
        t = Tensor(vals, device=dev).cast(tg_dt)
        if op == "sum":
            out_t = t.sum(axis=-1)
        elif op == "max":
            out_t = t.max(axis=-1)
        elif op == "softmax":
            out_t = t.softmax(axis=-1)
        else:
            raise ValueError(op)
        got = out_t.cast(dtypes.float32).numpy()
        xq = Tensor(vals, device="CPU").cast(tg_dt).cast(dtypes.float32).numpy().astype(np.float64)
        if op == "sum":
            ref = xq.sum(axis=-1)
        elif op == "max":
            ref = xq.max(axis=-1)
        else:
            e = np.exp(xq - xq.max(axis=-1, keepdims=True))
            ref = e / e.sum(axis=-1, keepdims=True)
    elif kind == "assign":
        n = 128
        vals = np.arange(1, n + 1, dtype=np.float32)
        a = Tensor(vals, device=dev).cast(tg_dt).realize()
        a.assign(a.pad(((1, 0),))[:n]).realize()
        got = a.cast(dtypes.float32).numpy()
        vq = Tensor(vals, device="CPU").cast(tg_dt).cast(dtypes.float32).numpy()
        ref = np.concatenate(([0.0], vq[:-1])).astype(np.float64)
    elif kind == "matmul":
        a_vals = rng.uniform(-1.0, 1.0, size=(17, 33)).astype(np.float32)
        b_vals = rng.uniform(-1.0, 1.0, size=(33, 19)).astype(np.float32)
        ta = Tensor(a_vals, device=dev).cast(tg_dt)
        tb = Tensor(b_vals, device=dev).cast(tg_dt)
        got = (ta @ tb).cast(dtypes.float32).numpy()
        aq = Tensor(a_vals, device="CPU").cast(tg_dt).cast(dtypes.float32).numpy().astype(np.float64)
        bq = Tensor(b_vals, device="CPU").cast(tg_dt).cast(dtypes.float32).numpy().astype(np.float64)
        ref = aq @ bq
    elif kind == "conv2d":
        x_vals = rng.uniform(-1.0, 1.0, size=(2, 3, 9, 11)).astype(np.float32)
        w_vals = rng.uniform(-1.0, 1.0, size=(5, 3, 3, 3)).astype(np.float32)
        tx = Tensor(x_vals, device=dev).cast(tg_dt)
        tw = Tensor(w_vals, device=dev).cast(tg_dt)
        got = tx.conv2d(tw).cast(dtypes.float32).numpy()
        xq = Tensor(x_vals, device="CPU").cast(tg_dt).cast(dtypes.float32).numpy()
        wq = Tensor(w_vals, device="CPU").cast(tg_dt).cast(dtypes.float32).numpy()
        ref = _ref_conv2d(xq, wq)
    elif kind == "int":
        np_dt = np.int32 if dt_name == "int32" else np.uint8
        hi = 500 if dt_name == "int32" else 15
        x_vals = rng.integers(1, hi, size=64, dtype=np_dt)
        y_vals = rng.integers(1, max(2, hi // 2), size=64, dtype=np_dt)
        tx = Tensor(x_vals, device=dev, dtype=tg_dt)
        ty = Tensor(y_vals, device=dev, dtype=tg_dt)
        if op == "add":
            out_t = tx + ty
        elif op == "mul":
            out_t = tx * ty
        elif op == "floordiv":
            out_t = tx // ty
        elif op == "mod":
            out_t = tx % ty
        elif op == "lt":
            out_t = tx < ty
        elif op == "eq":
            out_t = tx == ty
        else:
            raise ValueError(op)
        got = out_t.cast(dtypes.float32).numpy()
        ref = _ref_int(op, x_vals, y_vals)
    elif kind == "cast":
        vals = rng.uniform(-20.0, 20.0, size=64).astype(np.float32)
        if op == "f32_to_f16":
            got = Tensor(vals, device=dev).cast(dtypes.float16).cast(dtypes.float32).numpy()
            ref = Tensor(vals, device="CPU").cast(dtypes.float16).cast(dtypes.float32).numpy().astype(np.float64)
        elif op == "f32_to_bf16":
            got = Tensor(vals, device=dev).cast(dtypes.bfloat16).cast(dtypes.float32).numpy()
            ref = Tensor(vals, device="CPU").cast(dtypes.bfloat16).cast(dtypes.float32).numpy().astype(np.float64)
        elif op == "f16_to_f32":
            vals16 = vals.astype(np.float16)
            got = Tensor(vals16, device=dev, dtype=dtypes.float16).cast(dtypes.float32).numpy()
            ref = vals16.astype(np.float64)
        elif op == "bf16_to_f32":
            t_in = Tensor(vals, device="CPU").cast(dtypes.bfloat16)
            got = t_in.to(dev).cast(dtypes.float32).numpy()
            ref = t_in.cast(dtypes.float32).numpy().astype(np.float64)
        elif op == "f32_to_i32":
            got = Tensor(vals, device=dev).cast(dtypes.int32).cast(dtypes.float32).numpy()
            ref = np.trunc(vals).astype(np.int32).astype(np.float64)
        else:
            raise ValueError(op)
    else:
        raise ValueError(kind)

    exact = kind in ("assign", "int", "cast")
    scale = 256.0 if kind in ("matmul", "conv2d") else 64.0
    tol = 0.0 if exact else scale * EPS[dt_name] * (1.0 + np.abs(ref))
    diff = np.abs(got.astype(np.float64) - ref)
    max_err = float(np.max(diff)) if diff.size else 0.0
    bad = bool(np.any(diff > tol) or np.any(np.isnan(got) != np.isnan(ref)))
    if bad:
        return {
            "status": "mismatch",
            "exact": exact,
            "specials": False,
            "detail": {"max_err": round(max_err, 6), "op": op, "dtype": dt_name},
        }
    return {"status": "ok", "max_err": max_err}


def main(argv: list[str] | None = None) -> int:
    ap = parser()
    a = ap.parse_args(argv)
    mine = select(ap, a, cases())
    if a.list:
        return list_cases(mine)
    return run_chunk(a, mine, lambda cid, spec: _run_case(cid, spec, a.device))


if __name__ == "__main__":
    raise SystemExit(main())
