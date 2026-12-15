# https://github.com/ml-explore/mlx/pull/4267 : row reductions over 65-wide rows of a negative-stride view must match numpy (PR's test_row_reduce_negative_stride)
import sys

import numpy as np
import mlx.core as mx

mx.set_default_device(mx.gpu)

bad = []
try:
    x_np = np.arange(1, 131).reshape(2, 65)[::-1]
    x_mx = mx.arange(1, 131).reshape(2, 65)[::-1]
    for op in ("sum", "max", "min", "mean", "var"):
        expected = getattr(np, op)(x_np, axis=-1)
        actual = np.array(getattr(mx, op)(x_mx, axis=-1))
        if not np.allclose(expected, actual):
            bad.append(f"{op}: {actual.tolist()} vs {expected.tolist()}")
except Exception as e:
    print(f"BUG: exception {type(e).__name__}: {(str(e).strip().splitlines() or [''])[0][:200]}")
    sys.exit(1)
if bad:
    print("BUG: row reduce on negative stride wrong: " + "; ".join(bad))
    sys.exit(1)
print("OK: row reductions of negative-stride view match numpy")
