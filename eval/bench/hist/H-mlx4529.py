# https://github.com/ml-explore/mlx/pull/4529 : column reductions (all col_reduce_* paths, incl. col_reduce_longcolumn) on negative-stride views must match numpy (PR's test_col_reduce_negative_stride)
import math
import sys

import mlx.core as mx
import numpy as np

mx.set_default_device(mx.gpu)

cases = [
    ((2, 1024, 16), 1),
    ((2, 2, 1024, 16), 2),
    ((2, 512, 2, 2, 16), (1, 3)),
    ((2, 512, 64), 1),
    ((2, 64, 512), 1),
    ((2, 16, 16), 1),
]
bad = []
try:
    for shape, axis in cases:
        size = math.prod(shape)
        x_np = np.arange(1, size + 1).reshape(shape)[::-1]
        x_mx = mx.arange(1, size + 1).reshape(shape)[::-1]
        for op in ("sum", "max", "min", "mean", "var"):
            expected = getattr(np, op)(x_np, axis=axis)
            actual = np.array(getattr(mx, op)(x_mx, axis=axis))
            if not np.allclose(expected, actual):
                bad.append(f"{op} {shape} axis={axis}")
        x_ones = mx.ones(shape, dtype=mx.float32)[::-1]
        if not mx.all(mx.prod(x_ones, axis=axis) == 1).item():
            bad.append(f"prod {shape} axis={axis}")
        x_bool = mx.ones(shape, dtype=mx.bool_)[::-1]
        for op in ("all", "any"):
            if not mx.all(getattr(mx, op)(x_bool, axis=axis)).item():
                bad.append(f"{op} {shape} axis={axis}")
except Exception as e:
    print(f"BUG: exception {type(e).__name__}: {(str(e).strip().splitlines() or [''])[0][:200]}")
    sys.exit(1)
if bad:
    print(f"BUG: col reduce on negative stride wrong ({len(bad)} cases): " + ", ".join(bad[:6]))
    sys.exit(1)
print("OK: col reductions of negative-stride views match numpy")
