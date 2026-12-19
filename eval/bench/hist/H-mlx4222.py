# https://github.com/ml-explore/mlx/pull/4222 : nan_to_num default posinf/neginf for float16/bfloat16 must be the dtype's finite max, not 0 (PR's test_nan_to_num change)
import sys

import mlx.core as mx
import numpy as np

mx.set_default_device(mx.gpu)

bad = []
try:
    vals = [float("inf"), 6.9, float("nan"), float("-inf")]
    for t in (mx.float32, mx.float16):
        a = mx.array(vals).astype(t)
        out = np.array(mx.nan_to_num(a)).astype(np.float64)
        ref = np.nan_to_num(np.array(a)).astype(np.float64)
        if not np.allclose(out, ref):
            bad.append(f"{t}: {out.tolist()} vs {ref.tolist()}")
    a = mx.array(vals).astype(mx.bfloat16)
    out = mx.nan_to_num(a)
    bf_max = mx.finfo(mx.bfloat16).max
    expected = mx.array([bf_max, 6.9, 0.0, -bf_max]).astype(mx.bfloat16)
    if not mx.array_equal(out, expected).item():
        bad.append(f"bfloat16: {out.astype(mx.float32).tolist()}")
except Exception as e:
    print(f"BUG: exception {type(e).__name__}: {(str(e).strip().splitlines() or [''])[0][:200]}")
    sys.exit(1)
if bad:
    print("BUG: nan_to_num inf default wrong: " + "; ".join(bad))
    sys.exit(1)
print("OK: nan_to_num clamps inf to the dtype max")
