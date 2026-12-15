# https://github.com/ml-explore/mlx/pull/3960 : sorted gather_mm with an expand_dims singleton row dim must use row stride K (PR's reproduction)
import sys

import numpy as np
import mlx.core as mx

mx.set_default_device(mx.gpu)

try:
    rng = np.random.default_rng(42)
    xn = rng.standard_normal((2, 64)).astype(np.float32)
    wn = rng.standard_normal((4, 64, 128)).astype(np.float32)
    idx = np.array([3, 3], dtype=np.int32)
    a = mx.expand_dims(mx.array(xn), -2)  # [2, 1, 64]
    out = mx.gather_mm(a, mx.array(wn), rhs_indices=mx.array(idx), sorted_indices=True)
    out = np.array(out, dtype=np.float64)
    ref = xn.astype(np.float64)[:, None, :] @ wn.astype(np.float64)[idx]
    err = float(np.abs(out - ref).max())
except Exception as e:
    print(f"BUG: exception {type(e).__name__}: {(str(e).strip().splitlines() or [''])[0][:200]}")
    sys.exit(1)
if not err < 1e-3:
    print(f"BUG: sorted gather_mm wrong row stride, maxerr={err:.3g}")
    sys.exit(1)
print(f"OK: sorted gather_mm matches reference (maxerr={err:.2g})")
