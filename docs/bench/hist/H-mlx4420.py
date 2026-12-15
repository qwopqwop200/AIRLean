# https://github.com/ml-explore/mlx/pull/4420 : strided cumsum on a transposed (2,4,9) view must not launch extra threadgroups that write past its output (Python port of the PR's C++ test "test gpu strided scan grid"; repeated)
import sys

import numpy as np
import mlx.core as mx

mx.set_default_device(mx.gpu)

TRIALS = 20
bad = []
try:
    x_np = np.ones((2, 9, 4), dtype=np.float32).transpose(0, 2, 1)
    cs_ref = np.cumsum(x_np, axis=-1)
    tri = np.tril(np.ones((9, 9), dtype=np.float32))
    for t in range(TRIALS):
        x = mx.transpose(mx.reshape(mx.array(np.ones(72, dtype=np.float32)), (2, 9, 4)), (0, 2, 1))
        cs = mx.cumsum(x, axis=-1, reverse=False, inclusive=True)
        causal = mx.tril(mx.ones((9, 9)), 0)
        relative = mx.expand_dims(cs, -1) - mx.expand_dims(cs, -2)
        mx.eval(relative, causal)
        if not np.array_equal(np.array(causal), tri):
            bad.append(f"trial {t}: neighbouring buffer corrupted")
        if not np.array_equal(np.array(cs), cs_ref):
            bad.append(f"trial {t}: cumsum wrong")
        if bad:
            break
except Exception as e:
    print(f"BUG: exception {type(e).__name__}: {(str(e).strip().splitlines() or [''])[0][:200]}")
    sys.exit(1)
if bad:
    print("BUG: strided scan wrote out of bounds: " + "; ".join(bad))
    sys.exit(1)
print(f"OK: strided scan output and neighbour intact in {TRIALS} trials")
