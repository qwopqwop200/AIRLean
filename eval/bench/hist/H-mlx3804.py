# https://github.com/ml-explore/mlx/pull/3804 : fp quantized matvec (M == 1) with output dim < 8 must decode the fp8 scale (PR's test_fp_qmv with out dims 5, 7)
import sys

import numpy as np
import mlx.core as mx

mx.set_default_device(mx.gpu)

bad = []
try:
    key = mx.random.key(0)
    k1, k2 = mx.random.split(key)
    for mode in ("mxfp4", "mxfp8", "nvfp4"):
        for out_dim in (5, 7):
            for K in (64, 256):
                x = mx.random.normal(shape=(1, K), key=k1)
                w = mx.random.normal(shape=(out_dim, K), key=k2)
                wq, s = mx.quantize(w, mode=mode)
                w_hat = np.array(mx.dequantize(wq, s, mode=mode).astype(mx.float32), dtype=np.float64)
                y = np.array(mx.quantized_matmul(x, wq, s, transpose=True, mode=mode), dtype=np.float64)
                ref = np.array(x, dtype=np.float64) @ w_hat.T
                err = float(np.abs(y - ref).max())
                if not err < 1e-3 * max(1.0, float(np.abs(ref).max())):
                    bad.append(f"{mode} N={out_dim} K={K} maxerr={err:.3g}")
except Exception as e:
    print(f"BUG: exception {type(e).__name__}: {(str(e).strip().splitlines() or [''])[0][:200]}")
    sys.exit(1)
if bad:
    print("BUG: fp qmv with out<8 wrong: " + "; ".join(bad[:4]))
    sys.exit(1)
print("OK: fp qmv out<8 matches dequantized reference")
