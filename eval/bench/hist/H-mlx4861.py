# https://github.com/ml-explore/mlx/pull/4861 : sort/argsort of bool arrays on the GPU (single and multi block) must work and match numpy (PR's test_sort_bool)
import sys

import mlx.core as mx
import numpy as np

mx.set_default_device(mx.gpu)

bad = []
try:
    np.random.seed(0)
    for size in (10, 5000, 50000):
        a_np = np.random.uniform(size=size) < 0.5
        a_mx = mx.array(a_np)
        s = mx.sort(a_mx)
        mx.eval(s)  # raises (catchable) if the kernel is missing
        if not np.array_equal(np.array(s), np.sort(a_np)) or s.dtype != mx.bool_:
            bad.append(f"sort n={size}")
        idx = mx.argsort(a_mx)
        if not np.array_equal(np.array(mx.take(a_mx, idx)), np.sort(a_np)):
            bad.append(f"argsort n={size}")
except Exception as e:
    print(f"BUG: exception {type(e).__name__}: {(str(e).strip().splitlines() or [''])[0][:200]}")
    sys.exit(1)
if bad:
    print("BUG: bool sort wrong: " + ",".join(bad))
    sys.exit(1)
print("OK: bool sort matches numpy")
