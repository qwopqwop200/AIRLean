# https://github.com/ml-explore/mlx/pull/3854 : nvfp4 quantized_matmul through the split-K path (x=[32,64], w=[128,64], gs=16) must match x @ dequantize(w).T (PR's testing section)
import sys

import mlx.core as mx
import numpy as np

mx.set_default_device(mx.gpu)

bad = []
try:
    key = mx.random.key(0)
    k1, k2 = mx.random.split(key)
    for M, K, N in ((32, 64, 128), (40, 64, 128), (32, 128, 64)):
        x = mx.random.normal(shape=(M, K), key=k1) / K**0.5
        w = mx.random.normal(shape=(N, K), key=k2)
        wq, s = mx.quantize(w, mode="nvfp4")
        w_hat = np.array(mx.dequantize(wq, s, mode="nvfp4").astype(mx.float32), dtype=np.float64)
        y = np.array(mx.quantized_matmul(x, wq, s, transpose=True, mode="nvfp4"), dtype=np.float64)
        ref = np.array(x, dtype=np.float64) @ w_hat.T
        err = float(np.abs(y - ref).max()) if np.all(np.isfinite(y)) else float("inf")
        if not err < 1e-3:
            bad.append(f"M={M} K={K} N={N} maxerr={err:.3g} nonfinite={int((~np.isfinite(y)).sum())}")
except Exception as e:
    print(f"BUG: exception {type(e).__name__}: {(str(e).strip().splitlines() or [''])[0][:200]}")
    sys.exit(1)
if bad:
    print("BUG: nvfp4 split-K qmm wrong: " + "; ".join(bad))
    sys.exit(1)
print("OK: nvfp4 qmm matches dequantized reference")
