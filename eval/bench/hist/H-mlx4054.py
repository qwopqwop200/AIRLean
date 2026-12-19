# https://github.com/ml-explore/mlx/pull/4054 : hadamard_transform on GPU for n = 12, 20, 28 (no power-of-2 factor) must match the CPU stream (PR's test_hadamard_m_only)
import sys

import mlx.core as mx
import numpy as np

bad = []
try:
    for m in (12, 20, 28):
        for scale in (None, 0.25):
            for shape in ((m,), (4, m), (3, 5, m)):
                x = mx.array(np.random.RandomState(3).normal(size=shape).astype(np.float32))
                kw = {} if scale is None else {"scale": scale}
                y_cpu = mx.hadamard_transform(x, stream=mx.cpu, **kw)
                y_gpu = mx.hadamard_transform(x, stream=mx.gpu, **kw)
                y_nd = mx.hadamard_transform(x + 0.0, stream=mx.gpu, **kw)
                mx.eval(y_cpu, y_gpu, y_nd)  # raises (catchable) if the Metal library fails to build
                y_cpu, y_gpu, y_nd = np.array(y_cpu), np.array(y_gpu), np.array(y_nd)
                e1 = float(np.abs(y_cpu - y_gpu).max())
                e2 = float(np.abs(y_cpu - y_nd).max())
                if y_gpu.shape != shape or not (e1 < 1e-5 and e2 < 1e-5):
                    bad.append(f"m={m} shape={shape} scale={scale} err={e1:.3g}/{e2:.3g}")
except Exception as e:
    print(f"BUG: exception {type(e).__name__}: {(str(e).strip().splitlines() or [''])[0][:200]}")
    sys.exit(1)
if bad:
    print("BUG: hadamard m-only wrong: " + "; ".join(bad[:3]))
    sys.exit(1)
print("OK: hadamard n=12/20/28 matches CPU")
