# https://github.com/ml-explore/mlx/pull/4252 : sort/argsort/partition of a view with a negative stride on a non-sorted axis (single and multi block) must match numpy (PR's test_sort addition)
import sys

import mlx.core as mx
import numpy as np

mx.set_default_device(mx.gpu)

bad = []
try:
    np.random.seed(0)
    for dtype in ("int32", "float32"):
        for size in (4, 32769):
            a_np = np.random.uniform(0, 100, size=(3, size)).astype(dtype)
            a_mx = mx.array(a_np)[::-1, :]
            a_np = a_np[::-1, :]
            b_np = np.sort(a_np, axis=-1)
            if not np.array_equal(b_np, np.array(mx.sort(a_mx, axis=-1))):
                bad.append(f"sort {dtype} n={size}")
            idx = mx.argsort(a_mx, axis=-1)
            if not np.array_equal(b_np, np.array(mx.take_along_axis(a_mx, idx, axis=-1))):
                bad.append(f"argsort {dtype} n={size}")
            b_mx = np.array(mx.partition(a_mx, 1, axis=-1))
            if not np.array_equal(b_np[:, 1], b_mx[:, 1]):
                bad.append(f"partition {dtype} n={size}")
except Exception as e:
    print(f"BUG: exception {type(e).__name__}: {(str(e).strip().splitlines() or [''])[0][:200]}")
    sys.exit(1)
if bad:
    print("BUG: sort of negative-stride view wrong: " + ", ".join(bad))
    sys.exit(1)
print("OK: sort of negative-stride views matches numpy")
