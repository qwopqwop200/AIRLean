# https://github.com/ml-explore/mlx/pull/3912 : nvfp4 quantized_matmul with K or N % 32 == 16 on the tiled GPU kernels must match x @ dequantize(w) and be deterministic (PR's test_fp_qmm_non_multiple_of_32)
import sys

import mlx.core as mx

mx.set_default_device(mx.gpu)

TOL = {mx.float32: 1e-3, mx.float16: 5e-3}
bad = []
try:
    key = mx.random.key(0)
    k1, k2 = mx.random.split(key)
    shapes = [
        (50, 1040, 128, True),  # K % 32 == 16
        (33, 528, 64, True),
        (50, 512, 1040, False),  # N % 32 == 16
        (50, 1040, 1040, False),
        (50, 16, 128, True),
    ]
    for dtype in (mx.float32, mx.float16):
        for M, K, N, transpose in shapes:
            w_shape = (N, K) if transpose else (K, N)
            x = (mx.random.normal(shape=(M, K), key=k1) / K**0.5).astype(dtype)
            w = mx.random.normal(shape=w_shape, key=k2).astype(dtype)
            wq, s = mx.quantize(w, mode="nvfp4")
            w_hat = mx.dequantize(wq, s, mode="nvfp4")
            y1 = mx.quantized_matmul(x, wq, s, transpose=transpose, mode="nvfp4")
            y2 = mx.quantized_matmul(x, wq, s, transpose=transpose, mode="nvfp4")
            y_hat = x @ (mx.swapaxes(w_hat, -1, -2) if transpose else w_hat)
            mx.eval(y1, y2, y_hat)
            err = (y1 - y_hat).abs().max().item()
            same = mx.array_equal(y1, y2).item()
            if not (err < TOL[dtype] and same):
                bad.append(f"{dtype} M={M} K={K} N={N} t={transpose} maxerr={err:.3g} deterministic={same}")
except Exception as e:
    print(f"BUG: exception {type(e).__name__}: {(str(e).strip().splitlines() or [''])[0][:200]}")
    sys.exit(1)
if bad:
    print(f"BUG: nvfp4 qmm with 16-wide tail wrong ({len(bad)} cases): " + "; ".join(bad[:3]))
    sys.exit(1)
print("OK: nvfp4 qmm tails match dequantized reference")
