"""MLX 0.32.5: matmul / addmm with a negative batch stride in one of two or more batch dims.

The 0.32.5 kernels compute batch offsets with elem_to_loc(tid.z, ...), whose index type is
deduced from the uint thread index, so a negative stride wraps in 32-bit arithmetic. Small
integer data: exact results. Reference: the MLX CPU stream.
Exit status: airlean/repro/contract.py (1: a negative-stride case is wrong and every control right)."""
import pathlib, sys
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[2]))
try:
    from airlean.repro.contract import cannot_run, need, reproduced
except ImportError as e:   # not run from an AIRLean checkout: exit 2, never 1
    print(f"CANNOT RUN: {e}", flush=True)
    sys.exit(2)

mx = need("mlx.core")
import numpy as np

print("mlx", mx.__version__)
rng = np.random.default_rng(0)


def ints(shape, dt=mx.float32):
    return mx.array(rng.integers(-3, 4, shape).astype(np.float32)).astype(dt)

wrong = {}


def check(name, f):
    ref = np.asarray(f(mx.cpu).astype(mx.float32)).astype(np.float64)
    got = np.asarray(f(mx.gpu).astype(mx.float32)).astype(np.float64)
    bad = got != ref
    print(f"{name:62s} wrong {int(bad.sum()):6d}/{bad.size:<6d} max|err| {np.abs(got - ref).max():g}")
    wrong[name] = (int(bad.sum()), bad.size)


# gemv (M = 1): b reversed along a batch axis
a4, b4 = ints((2, 4, 1, 17)), ints((2, 4, 17, 65))
check("matmul gemv, b[:, ::-1] (4-D)", lambda s: mx.matmul(a4, b4[:, ::-1], stream=s))
check("matmul gemv, b[::-1] (4-D)", lambda s: mx.matmul(a4, b4[::-1], stream=s))
a3, b3 = ints((4, 1, 17)), ints((4, 17, 65))
check("control: matmul gemv, b[::-1] (3-D, one batch dim)", lambda s: mx.matmul(a3, b3[::-1], stream=s))
# steel GEMM addmm: C reversed along a batch axis
for dt in (mx.float32, mx.float16):
    a, b, c = ints((2, 4, 64, 64), dt), ints((2, 4, 64, 32), dt), ints((2, 4, 64, 32), dt)
    check(f"addmm {dt}, c[::-1] (4-D)", lambda s: mx.addmm(c[::-1], a, b, beta=2.0, stream=s))
    check(f"addmm {dt}, c[:, ::-1] (4-D)", lambda s: mx.addmm(c[:, ::-1], a, b, beta=2.0, stream=s))
    check(f"control: addmm {dt}, c contiguous", lambda s: mx.addmm(c, a, b, beta=2.0, stream=s))
# gather_mm: b reversed along the expert axis (one batch dim suffices for the gather kernels)
ag, bg = ints((2, 3, 64)), ints((3, 64, 33))
ri = mx.array(np.array([2, 0, 1, 1] * 8 + [0], dtype=np.uint32))
li = mx.array(np.array([0, 1] * 16 + [1], dtype=np.uint32))
check("gather_mm, b[::-1] (3-D)", lambda s: mx.gather_mm(ag, bg[::-1], li, ri, stream=s))
check("control: gather_mm, b contiguous", lambda s: mx.gather_mm(ag, bg, li, ri, stream=s))
controls = {k: v for k, v in wrong.items() if k.startswith("control")}
if any(n for n, _ in controls.values()):
    cannot_run(f"a control case is wrong too: {controls}")
hits = {k: v for k, v in wrong.items() if not k.startswith("control") and v[0]}
reproduced(bool(hits), observed="; ".join(f"{k}: {n}/{t} wrong" for k, (n, t) in hits.items()) or "every case right",
           expected="every case equal to the CPU stream (controls: 0 wrong)")
