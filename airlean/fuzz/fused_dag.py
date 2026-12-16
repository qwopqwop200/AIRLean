"""Random elementwise fused-graph DAG generator for `mx.compile` and Inductor-Metal (#60 / C9, L7).

Generates deterministic random elementwise DAGs composed strictly of IEEE correctly rounded and
exact operations (no transcendentals or approximate fast-math ops):

* Unary: `abs`, `neg`, `floor`, `ceil`, `sqrt_pos` (`sqrt(abs(x) + 1)`).
* Binary: `add`, `sub`, `mul`, `maximum`, `minimum`.
* Ternary: `where_gt0` (`where(c > 0, a, b)`).

Supports multi-use diamond nodes, broadcast inputs, and multi-output graphs so both `mx.compile`
and `torch.compile` (Inductor-Metal) compile non-trivial fused Metal kernels that can be recorded
and analysed by stages A and B.
"""
from __future__ import annotations

import argparse
import json
from dataclasses import dataclass

import numpy as np

CORRECTLY_ROUNDED_UNARY = ("abs", "neg", "floor", "ceil", "sqrt_pos")
CORRECTLY_ROUNDED_BINARY = ("add", "sub", "mul", "maximum", "minimum")
CORRECTLY_ROUNDED_TERNARY = ("where_gt0",)
ALL_OPS = CORRECTLY_ROUNDED_UNARY + CORRECTLY_ROUNDED_BINARY + CORRECTLY_ROUNDED_TERNARY
EXACT_INT_OPS = ("abs", "neg", "add", "sub", "maximum", "minimum", "where_gt0")


@dataclass(frozen=True)
class Node:
    op: str
    args: tuple[int, ...]   # indices into [input_0, ..., input_{k-1}, node_0, ...]


@dataclass(frozen=True)
class FusedDag:
    seed: int
    n_inputs: int
    nodes: tuple[Node, ...]
    outputs: tuple[int, ...]
    shape: tuple[int, ...]
    input_shapes: tuple[tuple[int, ...], ...]
    exact_int: bool = False

    def ops_used(self) -> tuple[str, ...]:
        return tuple(n.op for n in self.nodes)


def generate_dag(seed: int, *, n_inputs: int = 3, n_nodes: int = 8, n_outputs: int = 2,
                 shape: tuple[int, ...] | None = None, exact_int: bool = False,
                 allow_broadcast: bool = True) -> FusedDag:
    """Build a deterministic random elementwise DAG using only correctly rounded / exact ops."""
    rng = np.random.default_rng(int(seed))
    if shape is None:
        shapes = ((3, 33), (2, 65), (4, 17), (1, 129), (3, 7, 17))
        shape = shapes[int(rng.integers(len(shapes)))]
    input_shapes: list[tuple[int, ...]] = [shape]
    for _ in range(1, n_inputs):
        if allow_broadcast and len(shape) >= 2 and rng.random() < 0.45:
            b = list(shape)
            ax = int(rng.integers(len(shape)))
            b[ax] = 1
            input_shapes.append(tuple(b))
        else:
            input_shapes.append(shape)

    op_pool = EXACT_INT_OPS if exact_int else ALL_OPS
    nodes: list[Node] = []
    # Guarantee every input is consumed at least once so compilers fuse all inputs.
    total_vals = n_inputs
    for step in range(n_nodes):
        op = str(rng.choice(op_pool))
        if op in CORRECTLY_ROUNDED_UNARY:
            arity = 1
        elif op in CORRECTLY_ROUNDED_TERNARY:
            arity = 3
        else:
            arity = 2
        if step < n_inputs:
            first = step
            rest = [int(rng.integers(total_vals)) for _ in range(arity - 1)]
            args = tuple([first] + rest)
        else:
            # Prefer recent nodes to build deeper chains with diamond reuse.
            args = tuple(
                int(rng.integers(max(0, total_vals - 5), total_vals))
                if rng.random() < 0.7 else int(rng.integers(total_vals))
                for _ in range(arity)
            )
        nodes.append(Node(op=op, args=args))
        total_vals += 1

    n_out = max(1, min(n_outputs, len(nodes)))
    outs = [n_inputs + len(nodes) - 1]
    if n_out > 1 and len(nodes) >= 2:
        # Pick an earlier non-root node as a second fused output (multi-output fusion).
        mid = n_inputs + int(rng.integers(0, len(nodes) - 1))
        if mid not in outs:
            outs.append(mid)
    return FusedDag(
        seed=int(seed),
        n_inputs=n_inputs,
        nodes=tuple(nodes),
        outputs=tuple(outs),
        shape=shape,
        input_shapes=tuple(input_shapes),
        exact_int=exact_int,
    )


def make_inputs(dag: FusedDag, dtype: str = "float32", seed: int | None = None) -> list[np.ndarray]:
    """Generate finite numpy inputs for `dag` (small integers when `dag.exact_int` is True)."""
    rng = np.random.default_rng(dag.seed + 1009 if seed is None else int(seed))
    np_dt = np.float16 if dtype == "float16" else np.float32
    out: list[np.ndarray] = []
    for sh in dag.input_shapes:
        if dag.exact_int:
            # Small integers so +/-/abs/min/max over n_nodes stay well below 2^7 = 128 (bfloat16 exact)
            arr = rng.integers(-4, 5, size=sh).astype(np_dt)
        else:
            arr = (rng.uniform(-2.0, 2.0, size=sh)).astype(np_dt)
        out.append(arr)
    return out


def eval_numpy(dag: FusedDag, inputs: list[np.ndarray]) -> list[np.ndarray]:
    """Float64 reference evaluation of `dag`."""
    vals = [np.asarray(x, dtype=np.float64) for x in inputs]
    for nd in dag.nodes:
        a = [vals[i] for i in nd.args]
        op = nd.op
        if op == "abs":
            v = np.abs(a[0])
        elif op == "neg":
            v = -a[0]
        elif op == "floor":
            v = np.floor(a[0])
        elif op == "ceil":
            v = np.ceil(a[0])
        elif op == "sqrt_pos":
            v = np.sqrt(np.abs(a[0]) + 1.0)
        elif op == "add":
            v = a[0] + a[1]
        elif op == "sub":
            v = a[0] - a[1]
        elif op == "mul":
            v = a[0] * a[1]
        elif op == "maximum":
            v = np.maximum(a[0], a[1])
        elif op == "minimum":
            v = np.minimum(a[0], a[1])
        elif op == "where_gt0":
            v = np.where(a[0] > 0.0, a[1], a[2])
        else:
            raise ValueError(f"unsupported op {op}")
        vals.append(v)
    return [np.broadcast_to(vals[i], dag.shape).copy() for i in dag.outputs]


def make_mlx_fn(dag: FusedDag):
    """Build a pure MLX callable suitable for `mx.compile(fn)`."""
    import mlx.core as mx

    def fn(*xs):
        vals = list(xs)
        for nd in dag.nodes:
            a = [vals[i] for i in nd.args]
            op = nd.op
            if op == "abs":
                v = mx.abs(a[0])
            elif op == "neg":
                v = -a[0]
            elif op == "floor":
                v = mx.floor(a[0])
            elif op == "ceil":
                v = mx.ceil(a[0])
            elif op == "sqrt_pos":
                v = mx.sqrt(mx.abs(a[0]) + 1.0)
            elif op == "add":
                v = a[0] + a[1]
            elif op == "sub":
                v = a[0] - a[1]
            elif op == "mul":
                v = a[0] * a[1]
            elif op == "maximum":
                v = mx.maximum(a[0], a[1])
            elif op == "minimum":
                v = mx.minimum(a[0], a[1])
            elif op == "where_gt0":
                v = mx.where(a[0] > 0, a[1], a[2])
            else:
                raise ValueError(f"unsupported op {op}")
            vals.append(v)
        outs = tuple(mx.broadcast_to(vals[i], dag.shape) for i in dag.outputs)
        return outs[0] if len(outs) == 1 else outs
    return fn


def make_torch_fn(dag: FusedDag):
    """Build a pure PyTorch callable suitable for `torch.compile(fn)` (Inductor-Metal)."""
    import torch

    def fn(*xs):
        vals = list(xs)
        for nd in dag.nodes:
            a = [vals[i] for i in nd.args]
            op = nd.op
            if op == "abs":
                v = torch.abs(a[0])
            elif op == "neg":
                v = -a[0]
            elif op == "floor":
                v = torch.floor(a[0])
            elif op == "ceil":
                v = torch.ceil(a[0])
            elif op == "sqrt_pos":
                v = torch.sqrt(torch.abs(a[0]) + 1.0)
            elif op == "add":
                v = a[0] + a[1]
            elif op == "sub":
                v = a[0] - a[1]
            elif op == "mul":
                v = a[0] * a[1]
            elif op == "maximum":
                v = torch.maximum(a[0], a[1])
            elif op == "minimum":
                v = torch.minimum(a[0], a[1])
            elif op == "where_gt0":
                v = torch.where(a[0] > 0, a[1], a[2])
            else:
                raise ValueError(f"unsupported op {op}")
            vals.append(v)
        outs = tuple(vals[i].expand(dag.shape).contiguous() for i in dag.outputs)
        return outs[0] if len(outs) == 1 else outs
    return fn


def run_mlx_dag(dag: FusedDag, dtype: str = "float32") -> dict:
    """Compile and execute `dag` with `mx.compile` and compare against eager GPU and float64 ref."""
    import mlx.core as mx

    mdt = getattr(mx, dtype)
    raw = make_inputs(dag, dtype=dtype)
    xs = [mx.array(a).astype(mdt) for a in raw]
    xs_exact = [np.array(x.astype(mx.float32), dtype=np.float64) for x in xs]
    mx.eval(*xs)

    fn = make_mlx_fn(dag)
    cfn = mx.compile(fn)
    out_c = cfn(*xs)
    out_e = fn(*xs)
    outs_c = out_c if isinstance(out_c, tuple) else (out_c,)
    outs_e = out_e if isinstance(out_e, tuple) else (out_e,)
    mx.eval(*outs_c, *outs_e)
    mx.synchronize()

    refs = eval_numpy(dag, xs_exact)
    eps = {"float32": 2.0 ** -23, "float16": 2.0 ** -10, "bfloat16": 2.0 ** -7}[dtype]
    tol_mul = 0.0 if dag.exact_int else 16.0 * (len(dag.nodes) + 1)
    for k, (gc, ge, r) in enumerate(zip(outs_c, outs_e, refs)):
        ac = np.array(gc.astype(mx.float32), dtype=np.float64)
        ae = np.array(ge.astype(mx.float32), dtype=np.float64)
        if dag.exact_int:
            if not np.array_equal(ac, r):
                return {"status": "mismatch", "exact": True, "specials": False,
                        "detail": f"out[{k}] exact-int mismatch: max_diff={float(np.max(np.abs(ac - r)))}"}
        else:
            tol = tol_mul * eps * np.maximum(np.abs(r), 1.0)
            diff_c = np.abs(ac - r)
            diff_e = np.abs(ae - r)
            bad = (~np.isfinite(ac) & np.isfinite(r)) | ((diff_c > 10.0 * tol) & (diff_e <= tol))
            if np.any(bad):
                return {"status": "mismatch", "exact": False, "specials": False,
                        "detail": f"out[{k}] compiled diverged: max_diff_c={float(np.max(diff_c))}, max_diff_e={float(np.max(diff_e))}"}
    return {"status": "ok"}


def run_torch_dag(dag: FusedDag, dtype: str = "float32", device: str = "mps") -> dict:
    """Compile and execute `dag` with `torch.compile` (Inductor-Metal) and compare against eager/ref."""
    import torch

    tdt = getattr(torch, dtype)
    raw = make_inputs(dag, dtype=dtype)
    xs = [torch.tensor(a, device=device, dtype=tdt) for a in raw]
    xs_exact = [x.float().cpu().numpy().astype(np.float64) for x in xs]
    if device == "mps":
        torch.mps.synchronize()

    fn = make_torch_fn(dag)
    cfn = torch.compile(fn)
    out_c = cfn(*xs)
    out_e = fn(*xs)
    outs_c = out_c if isinstance(out_c, tuple) else (out_c,)
    outs_e = out_e if isinstance(out_e, tuple) else (out_e,)
    if device == "mps":
        torch.mps.synchronize()

    refs = eval_numpy(dag, xs_exact)
    eps = {"float32": 2.0 ** -23, "float16": 2.0 ** -10, "bfloat16": 2.0 ** -7}[dtype]
    tol_mul = 0.0 if dag.exact_int else 16.0 * (len(dag.nodes) + 1)
    for k, (gc, ge, r) in enumerate(zip(outs_c, outs_e, refs)):
        ac = gc.float().cpu().numpy().astype(np.float64)
        ae = ge.float().cpu().numpy().astype(np.float64)
        if dag.exact_int:
            if not np.array_equal(ac, r):
                return {"status": "mismatch", "exact": True, "specials": False,
                        "detail": f"out[{k}] exact-int mismatch: max_diff={float(np.max(np.abs(ac - r)))}"}
        else:
            tol = tol_mul * eps * np.maximum(np.abs(r), 1.0)
            diff_c = np.abs(ac - r)
            diff_e = np.abs(ae - r)
            bad = (~np.isfinite(ac) & np.isfinite(r)) | ((diff_c > 10.0 * tol) & (diff_e <= tol))
            if np.any(bad):
                return {"status": "mismatch", "exact": False, "specials": False,
                        "detail": f"out[{k}] compiled diverged: max_diff_c={float(np.max(diff_c))}, max_diff_e={float(np.max(diff_e))}"}
    return {"status": "ok"}


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(prog="python -m airlean.fuzz.fused_dag")
    ap.add_argument("--lib", choices=("mlx", "torch"), required=True)
    ap.add_argument("--count", type=int, default=4)
    ap.add_argument("--seed", type=int, default=0)
    ap.add_argument("--dtype", choices=("float32", "float16", "bfloat16"), default="float32")
    ap.add_argument("--exact-int", action="store_true")
    a = ap.parse_args(argv)
    rows = []
    for i in range(a.count):
        dag = generate_dag(a.seed + i, exact_int=a.exact_int)
        res = run_mlx_dag(dag, a.dtype) if a.lib == "mlx" else run_torch_dag(dag, a.dtype)
        rows.append({"seed": dag.seed, "ops": list(dag.ops_used()), **res})
    print(json.dumps({"lib": a.lib, "dtype": a.dtype, "results": rows}, indent=2))
    return 1 if any(r["status"] != "ok" for r in rows) else 0


if __name__ == "__main__":
    raise SystemExit(main())
