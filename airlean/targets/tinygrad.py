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
FDTYPES = ("float32", "float16", "bfloat16")
EPS = {"float32": 2.0 ** -23, "float16": 2.0 ** -10, "bfloat16": 2.0 ** -7}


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
    for dt in ("float32", "float16"):
        add(kind="assign", op="assign_shift", dtype=dt)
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
        return np.fmod(x64, y64)
    if op == "floordiv":
        return np.floor(x64 / y64)
    raise ValueError(op)


def _tg_dtype(dtypes_mod, name: str):
    return getattr(dtypes_mod, name)


def _run_case(cid: str, spec: dict, device: str) -> dict:
    from tinygrad import Tensor, dtypes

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
        ref = np.concatenate(([0.0], vals[:-1])).astype(np.float64)
    else:
        raise ValueError(kind)

    tol = 64.0 * EPS[dt_name] * (1.0 + np.abs(ref))
    diff = np.abs(got.astype(np.float64) - ref)
    max_err = float(np.max(diff)) if diff.size else 0.0
    bad = bool(np.any(diff > tol) or np.any(np.isnan(got) != np.isnan(ref)))
    if bad:
        return {
            "status": "mismatch",
            "exact": kind == "assign",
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
