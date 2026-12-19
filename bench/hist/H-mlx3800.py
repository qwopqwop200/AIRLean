# https://github.com/ml-explore/mlx/pull/3800 : grouped strided conv2d VJP dL/dx on GPU must match the CPU stream (PR's test_conv2D_grad groups 2/4/32, stride 2)
import sys

import numpy as np
import mlx.core as mx

mx.set_default_device(mx.gpu)


def grads(x, w, ct, groups, device):
    def loss(x, w):
        y = mx.conv2d(x, w, stride=(2, 2), padding=(1, 1), groups=groups, stream=device)
        return mx.sum(y * ct, stream=device)

    with mx.stream(device):
        dx, dw = mx.grad(loss, argnums=(0, 1))(x, w)
        mx.eval(dx, dw)
    return np.array(dx, dtype=np.float64), np.array(dw, dtype=np.float64)


def rel(a, b):
    return float(np.linalg.norm(a - b) / max(np.linalg.norm(b), 1e-30))


bad = []
try:
    rng = np.random.default_rng(0)
    N, C, O, H, W, k = 4, 32, 32, 32, 32, 3
    oH = (H + 2 - k) // 2 + 1
    for groups in (2, 4, 32):
        x = mx.array(rng.normal(0, 0.5, (N, H, W, C)).astype(np.float32))
        w = mx.array(rng.normal(0, 0.5, (O, k, k, C // groups)).astype(np.float32))
        ct = mx.array(rng.normal(0, 0.5, (N, oH, oH, O)).astype(np.float32))
        dx_g, dw_g = grads(x, w, ct, groups, mx.gpu)
        dx_c, dw_c = grads(x, w, ct, groups, mx.cpu)
        ex, ew = rel(dx_g, dx_c), rel(dw_g, dw_c)
        if not (ex < 1e-4 and ew < 1e-4):
            bad.append(f"groups={groups} dx_rel={ex:.2e} dw_rel={ew:.2e}")
except Exception as e:
    print(f"BUG: exception {type(e).__name__}: {(str(e).strip().splitlines() or [''])[0][:200]}")
    sys.exit(1)
if bad:
    print("BUG: grouped strided conv2d grad wrong on GPU: " + "; ".join(bad))
    sys.exit(1)
print("OK: grouped strided conv2d grads match CPU")
