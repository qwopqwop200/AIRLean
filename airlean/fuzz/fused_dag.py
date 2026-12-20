"""Random elementwise fused-graph DAG generator for `mx.compile` and Inductor-Metal.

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


EXACT_INT_LIMITS = {"bfloat16": 1 << 8, "float16": 1 << 11, "float32": 1 << 24}


def make_inputs(dag: FusedDag, dtype: str = "float32", seed: int | None = None) -> list[np.ndarray]:
    """Generate finite numpy inputs for `dag` (bounded integers when `dag.exact_int` is True so
    no add/sub chain over `len(dag.nodes)` can exceed the format's exact integer limit `2^p`)."""
    rng = np.random.default_rng(dag.seed + 1009 if seed is None else int(seed))
    np_dt = np.float16 if dtype == "float16" else np.float32
    exact_lim = EXACT_INT_LIMITS.get(dtype, 1 << 8)
    # Worst-case magnitude after `d` add/sub steps from inputs in [-m, m] is `m * 2^d`.
    max_in = max(1, min(4, exact_lim // (1 << min(len(dag.nodes), 20))))
    out: list[np.ndarray] = []
    for sh in dag.input_shapes:
        if dag.exact_int:
            arr = rng.integers(-max_in, max_in + 1, size=sh).astype(np_dt)
        else:
            arr = (rng.uniform(-2.0, 2.0, size=sh)).astype(np_dt)
        out.append(arr)
    return out


def encode_dag(dag: FusedDag) -> str:
    """Serialize `dag.nodes` for Lean `fuzzcheck` `kDag` (`op:i0[:i1[:i2]];...`)."""
    return ";".join(f"{nd.op}:" + ":".join(str(i) for i in nd.args) for nd in dag.nodes)


def judge_dag_lean(
    dag: FusedDag,
    dtype: str,
    xs_exact: list[np.ndarray],
    outs_c: list[np.ndarray],
    outs_e: list[np.ndarray],
    refs: list[np.ndarray],
    *,
    lib: str = "mlx",
) -> dict:
    """Ask Lean `fuzzcheck` (`kDag`) to decide whether any compiled output element violates the
    proved interval bound while the eager baseline stays within it. Python searches for candidate
    worst-deviation elements; Lean makes the verdict decision (no Python `tol_mul` fallback)."""
    from airlean.lean import fuzzwire

    b_inputs = [np.broadcast_to(x, dag.shape) for x in xs_exact]
    dag_str = encode_dag(dag)
    reqs: list[str] = []
    meta: list[tuple[int, tuple[int, ...], float, float, float]] = []
    for k, (out_idx, ac, ae, r) in enumerate(zip(dag.outputs, outs_c, outs_e, refs)):
        diff_c = np.abs(ac - r)
        nonfin = ~np.isfinite(ac) & np.isfinite(r)
        if np.any(nonfin):
            flat_i = int(np.flatnonzero(nonfin)[0])
        else:
            score = np.where(np.isfinite(diff_c), diff_c, -1.0)
            flat_i = int(np.argmax(score))
            if float(score.flat[flat_i]) == 0.0:
                continue
        coord = tuple(int(c) for c in np.unravel_index(flat_i, dag.shape))
        inp_hex = ",".join(fuzzwire.hx(float(bi[coord])) for bi in b_inputs)
        g_val = float(ac[coord])
        e_val = float(ae[coord])
        r_val = float(r[coord])
        rid = f"d{k}"
        reqs.append(
            f"id={rid} op={lib}.fused_dag dt={dtype} dag={dag_str} out={out_idx} "
            f"exact={'1' if dag.exact_int else '0'} x={inp_hex} "
            f"gpu={fuzzwire.hx(g_val)} cpu={fuzzwire.hx(e_val)} ref={fuzzwire.hx(r_val)}"
        )
        meta.append((k, coord, g_val, e_val, r_val))

    if not reqs:
        return {"status": "ok"}

    ans = fuzzwire.run(reqs)
    for (k, coord, g_val, e_val, r_val), row in zip(meta, ans):
        if row["verdict"] == "confirmed":
            eager_v = row.get("cpu", "unchecked")
            return {
                "status": "mismatch",
                "exact": dag.exact_int,
                "specials": False,
                "fuzzcheck": row["verdict"],
                "eager": eager_v,
                "output_index": k,
                "coord": list(coord),
                "compiled": g_val,
                "eager_val": e_val,
                "ref": r_val,
                "why": row.get("why", ""),
                "detail": (
                    f"out[{k}]@{coord} Lean kDag {row['verdict']} (eager={eager_v}): "
                    f"compiled={g_val}, eager={e_val}, ref={r_val} ({row.get('why', '')})"
                ),
            }
    return {"status": "ok"}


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
    acs = [np.array(gc.astype(mx.float32), dtype=np.float64) for gc in outs_c]
    aes = [np.array(ge.astype(mx.float32), dtype=np.float64) for ge in outs_e]
    return judge_dag_lean(dag, dtype, xs_exact, acs, aes, refs, lib="mlx")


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
    acs = [gc.float().cpu().numpy().astype(np.float64) for gc in outs_c]
    aes = [ge.float().cpu().numpy().astype(np.float64) for ge in outs_e]
    return judge_dag_lean(dag, dtype, xs_exact, acs, aes, refs, lib="torch")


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
