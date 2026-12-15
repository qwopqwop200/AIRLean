# https://github.com/ml-explore/mlx/pull/4652 : block_masked_mm with a vector lhs and a strided output mask must honour the mask stride (PR's test_block_masked_matmul addition)
import sys

import numpy as np
import mlx.core as mx

mx.set_default_device(mx.gpu)

try:
    rng = np.random.default_rng(0)
    an = rng.standard_normal((1, 64)).astype(np.float32)
    bn = rng.standard_normal((64, 128)).astype(np.float32)
    mask_np = np.array([[True, False, False, True, True, False, False, True]])
    out_mask = mx.array(mask_np)[:, ::2]
    out = np.array(mx.block_masked_mm(mx.array(an), mx.array(bn), 32, out_mask))
    om = np.repeat(mask_np[:, ::2], 32, axis=1)[:1, :128].astype(np.float64)
    ref = (an.astype(np.float64) @ bn.astype(np.float64)) * om
    err = float(np.abs(out - ref).max())
except Exception as e:
    print(f"BUG: exception {type(e).__name__}: {(str(e).strip().splitlines() or [''])[0][:200]}")
    sys.exit(1)
if not err < 1e-4:
    print(f"BUG: block_masked_mm ignored output mask stride, maxerr={err:.3g}")
    sys.exit(1)
print("OK: block_masked_mm strided output mask correct")
