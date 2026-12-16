"""MLX runtime-compiled (JIT) kernels: `mx.compile` fused elementwise graphs and the
gather / scatter / indexing kernels MLX builds from source at runtime.

    python -m airlean.targets.mlx_jit --chunk 0 --nchunks 4 --out func.jsonl [--list]

Elementwise cases compare three results against a float64 numpy reference over wide value
ranges: eager MLX (precompiled kernels), `mx.compile` (runtime-compiled fused kernel) and MLX
CPU. A case is a *candidate* when the compiled kernel's error is >= 10x the tolerance while
eager GPU and CPU are within it; whether that is a bug is decided by hand (docs/findings.md).
Index cases compare against numpy exactly.
"""
from __future__ import annotations

from .common import case_seed, list_cases, parser, run_chunk, select

UNARY = ["abs", "exp", "expm1", "log", "log1p", "log2", "log10", "sqrt", "rsqrt", "sin",
         "cos", "tan", "arcsin", "arccos", "arctan", "sinh", "cosh", "tanh", "arcsinh",
         "arccosh", "arctanh", "erf", "erfinv", "sigmoid", "square", "reciprocal", "floor",
         "ceil", "round", "sign", "negative", "degrees", "radians"]
BINARY = ["add", "subtract", "multiply", "divide", "remainder", "power", "maximum", "minimum",
          "arctan2", "logaddexp", "floor_divide"]
RANGES = ["unit", "mid", "large", "huge", "tiny", "special"]
FDTYPES = ["float32", "float16", "bfloat16"]
EPS = {"float32": 2.0 ** -23, "float16": 2.0 ** -10, "bfloat16": 2.0 ** -7}
N = 4099


def cases():
    out = []

    def add(**spec):
        out.append(("/".join(f"{k}={spec[k]}" for k in sorted(spec)), spec))
    for op in UNARY:
        for dt in FDTYPES:
            for rg in RANGES:
                add(kind="un", op=op, dtype=dt, range=rg)
    for op in BINARY:
        for dt in FDTYPES:
            for rg in RANGES:
                add(kind="bin", op=op, dtype=dt, range=rg)
    for op in IDX_OPS:
        for dt in ("float32", "float16", "int32", "int64", "uint8"):
            for n in (1, 7, 33, 1025, 70000):
                add(kind="idx", op=op, dtype=dt, n=n)
    for dt in FDTYPES:
        for dag_id in range(8):
            add(kind="dag", op=f"dag{dag_id}", dtype=dt, exact_int=int(dag_id % 2 == 0))
    return out


IDX_OPS = ["getitem_arr", "getitem_neg", "getitem_2d_bcast", "take", "take_neg", "take_flat",
           "take_along", "setitem", "setitem_neg", "at_add_dup", "at_mul_dup", "at_max_dup",
           "at_min_dup", "at_subtract_dup", "put_along", "slice_update", "getitem_mixed",
           "scatter_bcast_val", "gather_strided_src", "compiled_gather_chain"]


def _values(np, rng, rg, n, dt):
    sgn = rng.choice([-1.0, 1.0], n)
    if rg == "unit":
        v = rng.uniform(-1, 1, n)
    elif rg == "mid":
        v = sgn * 10 ** rng.uniform(0, 2, n)
    elif rg == "large":
        v = sgn * 10 ** rng.uniform(2, 6, n)
    elif rg == "huge":
        hi = 38 if dt == "float32" or dt == "bfloat16" else 4.8
        v = sgn * 10 ** rng.uniform(4 if dt == "float16" else 6, hi, n)
    elif rg == "tiny":
        lo = -37 if dt != "float16" else -7
        v = sgn * 10 ** rng.uniform(lo, -3, n)
    else:
        base = [0.0, -0.0, 1.0, -1.0, 0.5, -0.5, 2.0, np.inf, -np.inf, np.nan, 1e-40, -1e-40,
                65504.0, 3.4e38, -3.4e38, 1e-8, 88.7, -88.7, 89.0, 11.0, -11.0, 3.14159265,
                1.5707963, 1e10, 7.0, -7.0]
        v = np.array(base * (n // len(base) + 1))[:n]
    return v


def _cast(np, v, dt):
    import mlx.core as mx
    a = mx.array(v.astype(np.float32)).astype(getattr(mx, dt))
    back = np.array(a.astype(mx.float32), dtype=np.float64)   # exact values seen by the kernel
    return a, back


def _np_ref(np, op, *xs):
    with np.errstate(all="ignore"):
        if op == "rsqrt":
            return 1.0 / np.sqrt(xs[0])
        if op == "sigmoid":
            return 1.0 / (1.0 + np.exp(-xs[0]))
        if op == "erf":
            import math as m
            return np.vectorize(m.erf)(xs[0])
        if op == "erfinv":
            import math as m
            y = xs[0]
            erf = np.vectorize(m.erf)
            # initial guess (Giles) then Newton steps on erf in float64
            w = -np.log((1.0 - y) * (1.0 + y))
            x = np.sign(y) * np.sqrt(np.maximum(w, 0)) * 0.9
            x = np.where(np.abs(y) < 0.7, y * np.sqrt(np.pi) / 2, x)
            for _ in range(60):
                x = x - (erf(x) - y) / (2 / np.sqrt(np.pi) * np.exp(-x * x))
            x = np.where(y == 1, np.inf, np.where(y == -1, -np.inf, x))
            return np.where(np.abs(y) > 1, np.nan, x)
        if op == "reciprocal":
            return 1.0 / xs[0]
        if op == "round":
            return np.round(xs[0])
        if op == "remainder":
            return np.remainder(xs[0], xs[1])
        if op == "power":
            return np.power(xs[0], xs[1])
        if op == "floor_divide":
            return np.floor_divide(xs[0], xs[1])
        return getattr(np, op)(*xs)


def _err(np, got, ref, dt):
    """Per-element error in units of the output dtype's eps (relative, with an absolute floor
    of the smallest normal), and special-value mismatches."""
    g = np.asarray(got, dtype=np.float64)
    r = np.asarray(ref, dtype=np.float64)
    gn, rn = np.isnan(g), np.isnan(r)
    gi, ri = np.isinf(g), np.isinf(r)
    tiny = {"float32": 1.18e-38, "float16": 6.1e-5, "bfloat16": 1.18e-38}[dt]
    fin = ~(gn | rn | gi | ri)
    e = np.zeros_like(g)
    with np.errstate(all="ignore"):
        e[fin] = np.abs(g[fin] - r[fin]) / np.maximum(np.abs(r[fin]), tiny) / EPS[dt]
    special = (gn != rn) | ((gi | ri) & ~(gn | rn) & (g != r))
    return e, special


def run_elementwise(np, mx, spec, seed):
    rng = np.random.default_rng(seed)
    op, dt, rg = spec["op"], spec["dtype"], spec["range"]
    f = getattr(mx, op)
    arity = 1 if spec["kind"] == "un" else 2
    xs, backs = [], []
    for k in range(arity):
        v = _values(np, rng, rg, N, dt)
        if op in ("arcsin", "arccos", "arctanh", "erfinv") and rg not in ("special",):
            v = np.clip(v, -1, 1) * 0.999 if rg != "unit" else v
        if op in ("log", "log2", "log10", "sqrt", "rsqrt") and rg != "special":
            v = np.abs(v)
        if op == "arccosh" and rg != "special":
            v = np.abs(v) + 1
        if op == "power" and k == 0 and rg != "special":
            v = np.abs(v)
        if op == "power" and k == 1 and rg != "special":
            v = rng.uniform(-4, 4, N) if rg != "large" else rng.uniform(-6, 6, N)
        if op == "power" and k == 0 and rg == "large":
            v = 10 ** rng.uniform(-6, 6, N)
        if k == 1 and rg == "special":
            v = rng.permutation(v)
        a, b = _cast(np, v, dt)
        xs.append(a)
        backs.append(b)
    mx.eval(*xs)
    eager = f(*xs)
    comp = mx.compile(lambda *t: mx.negative(mx.negative(f(*t))))(*xs)
    with mx.stream(mx.cpu):
        cpu = f(*xs)
    mx.eval(eager, comp, cpu)
    mx.synchronize()
    ref = _np_ref(np, op, *backs)
    # reference rounded to the output dtype (what a correctly rounded kernel would return)
    ref_r = np.array(mx.array(ref.astype(np.float32)).astype(getattr(mx, dt)).astype(mx.float32),
                     dtype=np.float64)
    res = {}
    for name, arr in (("compiled", comp), ("eager", eager), ("cpu", cpu)):
        got = np.array(arr.astype(mx.float32), dtype=np.float64)
        e, sp = _err(np, got, ref, dt)
        # ignore elements whose reference overflows/underflows the dtype
        valid = np.isfinite(ref_r) | ~np.isfinite(ref)
        if dt != "float16":
            # Apple GPUs flush float32 subnormals to zero: a hardware convention, not a bug
            sub = lambda v: (v != 0) & (np.abs(v) < 1.18e-38)  # noqa: E731
            for b in backs:
                valid &= ~sub(b)
            with np.errstate(all="ignore"):
                valid &= ~sub(ref)
        e = np.where(valid, e, 0)
        sp = sp & valid
        j = int(np.argmax(e))
        res[name] = {"max_ulp": float(e.max()), "special": int(sp.sum()),
                     "worst": [float(b[j]) for b in backs] + [float(got[j]), float(ref[j])]}
        if sp.any():
            i = int(np.flatnonzero(sp)[0])
            res[name]["first_special"] = [float(b[i]) for b in backs] + [float(got[i]), float(ref[i])]
    tol = 4.0 if dt != "float32" else 8.0   # ulps that any reasonable kernel stays within
    c, e_, p = res["compiled"], res["eager"], res["cpu"]
    status = "ok"
    if (c["max_ulp"] >= 10 * max(tol, e_["max_ulp"]) and c["max_ulp"] > 10 * tol) or (c["special"] > e_["special"]):
        status = "mismatch"   # compiled clearly worse than eager
    elif max(e_["max_ulp"], c["max_ulp"]) >= 10 * max(tol, p["max_ulp"]) or e_["special"] > p["special"]:
        status = "gpu_worse"  # GPU (eager and compiled) worse than CPU
    return {"status": status, "exact": False, "specials": spec.get("range") == "special", **res}


def run_index(np, mx, spec, seed):
    rng = np.random.default_rng(seed)
    op, dt, n = spec["op"], spec["dtype"], spec["n"]
    npdt = {"float32": np.float32, "float16": np.float16, "int32": np.int32, "int64": np.int64,
            "uint8": np.uint8}[dt]
    rows = 3
    xv = (rng.standard_normal((rows, n)) * 50).astype(npdt) if dt.startswith("float") else \
        rng.integers(0, 100, (rows, n)).astype(npdt)
    x = mx.array(xv)
    m = max(n, 1)
    idx = rng.integers(0, m, (rows, n))
    nidx = -rng.integers(1, m + 1, (rows, n))
    vals = (rng.standard_normal((rows, n)) * 5).astype(npdt) if dt.startswith("float") else \
        rng.integers(0, 5, (rows, n)).astype(npdt)
    mx.eval(x)
    if op == "getitem_arr":
        i = idx[0]
        got = x[:, mx.array(i)]
        ref = xv[:, i]
    elif op == "getitem_neg":
        i = nidx[0]
        got = x[:, mx.array(i)]
        ref = xv[:, i]
    elif op == "getitem_2d_bcast":
        r = rng.integers(0, rows, (5, 1))
        c = idx[0][:7].reshape(1, -1) if n >= 7 else idx[0].reshape(1, -1)
        got = x[mx.array(r), mx.array(c)]
        ref = xv[r, c]
    elif op == "take":
        i = idx.reshape(-1)[: 2 * n]
        got = mx.take(x, mx.array(i), axis=1)
        ref = np.take(xv, i, axis=1)
    elif op == "take_neg":
        i = nidx.reshape(-1)[: 2 * n]
        got = mx.take(x, mx.array(i), axis=1)
        ref = np.take(xv, i, axis=1)
    elif op == "take_flat":
        i = rng.integers(-rows * m, rows * m, 2 * n)
        got = mx.take(x, mx.array(i))
        ref = np.take(xv.reshape(-1), i)
    elif op == "take_along":
        got = mx.take_along_axis(x, mx.array(idx), axis=1)
        ref = np.take_along_axis(xv, idx, axis=1)
    elif op == "setitem":
        y = mx.array(xv)
        i = np.unique(idx[0])
        y[:, mx.array(i)] = mx.array(vals[:, : len(i)])
        ref = xv.copy()
        ref[:, i] = vals[:, : len(i)]
        got = y
    elif op == "setitem_neg":
        y = mx.array(xv)
        i = np.unique(nidx[0])
        y[:, mx.array(i)] = mx.array(vals[:, : len(i)])
        ref = xv.copy()
        ref[:, i] = vals[:, : len(i)]
        got = y
    elif op in ("at_add_dup", "at_mul_dup", "at_max_dup", "at_min_dup", "at_subtract_dup"):
        i = rng.integers(0, max(1, m // 4 + 1), n)  # many duplicates
        v = vals[0] if op != "at_mul_dup" else (np.ones(n) * rng.choice([1, 2], n)).astype(npdt)
        meth = {"add": "add", "mul": "multiply", "max": "maximum", "min": "minimum",
                "subtract": "subtract"}[op.split("_")[1]]
        got = getattr(x[0].at[mx.array(i)], meth)(mx.array(v))
        ref = xv[0].astype(np.float64 if dt.startswith("float") else np.int64).copy()
        uf = {"add": np.add, "multiply": np.multiply, "maximum": np.maximum,
              "minimum": np.minimum, "subtract": np.subtract}[meth]
        uf.at(ref, i, v)
        ref = ref.astype(npdt) if not dt.startswith("float") else ref
    elif op == "put_along":
        y = mx.put_along_axis(x, mx.array(idx[:, :1]), mx.array(vals[:, :1]), axis=1)
        ref = xv.copy()
        np.put_along_axis(ref, idx[:, :1], vals[:, :1], axis=1)
        got = y
    elif op == "slice_update":
        y = mx.array(xv)
        k = len(range(1, n, 2))
        y[:, 1::2] = mx.array(vals[:, :k])
        ref = xv.copy()
        ref[:, 1::2] = vals[:, :k]
        got = y
    elif op == "getitem_mixed":
        i = idx[0][: min(n, 5)]
        got = x[1:, mx.array(i)]
        ref = xv[1:, i]
    elif op == "scatter_bcast_val":
        y = mx.array(xv)
        i = np.unique(idx[0])
        y[:, mx.array(i)] = mx.array(vals[0, 0])
        ref = xv.copy()
        ref[:, i] = vals[0, 0]
        got = y
    elif op == "gather_strided_src":
        src = x[:, ::-2]
        i = rng.integers(0, src.shape[1], n)
        got = src[:, mx.array(i)]
        ref = xv[:, ::-2][:, i]
    elif op == "compiled_gather_chain":
        i = mx.array(idx)
        f = mx.compile(lambda a, j: mx.take_along_axis(a * 2, j, axis=1) + 1)
        got = f(x, i)
        ref = np.take_along_axis(xv * npdt(2) if dt.startswith("float") else xv * 2, idx, axis=1) + 1
        ref = ref.astype(npdt)
    else:
        raise ValueError(op)
    mx.eval(got)
    mx.synchronize()
    g = np.array(got.astype(mx.float32) if dt == "float16" else got)
    r = np.asarray(ref)
    if g.shape != r.shape:
        return {"status": "mismatch", "exact": True, "specials": False,
                "detail": f"shape {g.shape} vs {r.shape}"}
    if dt.startswith("float"):
        tol = 2 * EPS[dt] * np.maximum(np.abs(r.astype(np.float64)), 1.0) * (n if "dup" in op else 1)
        bad = ~(np.abs(g.astype(np.float64) - r.astype(np.float64)) <= tol * 10)
        bad &= ~(np.isnan(g) & np.isnan(r.astype(np.float64)))
    else:
        bad = g.astype(np.int64) != r.astype(np.int64)
    if bad.any():
        k = int(np.flatnonzero(bad.reshape(-1))[0])
        return {"status": "mismatch", "exact": not dt.startswith("float"), "specials": False,
                "detail": f"{int(bad.sum())}/{bad.size} wrong; first flat {k}: got {g.reshape(-1)[k]} ref {r.reshape(-1)[k]}"}
    return {"status": "ok"}


def run_dag(np, mx, spec, seed):
    from ..fuzz.fused_dag import generate_dag, run_mlx_dag
    dag = generate_dag(seed, exact_int=bool(spec.get("exact_int")))
    return run_mlx_dag(dag, dtype=spec["dtype"])


def main(argv=None):
    ap = parser()
    a = ap.parse_args(argv)
    mine = select(ap, a, cases())
    if a.list:
        return list_cases(mine)
    import mlx.core as mx
    import numpy as np
    mx.set_default_device(mx.cpu if a.device == "cpu" else mx.gpu)

    def run(cid, spec):
        if spec["kind"] in ("un", "bin"):
            f = run_elementwise
        elif spec["kind"] == "dag":
            f = run_dag
        else:
            f = run_index
        return f(np, mx, spec, case_seed(cid))
    return run_chunk(a, mine, run)


if __name__ == "__main__":
    raise SystemExit(main())
