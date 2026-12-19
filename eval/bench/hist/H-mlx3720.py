# https://github.com/ml-explore/mlx/pull/3720 : mx.compile on negative-strided views must match numpy (from the PR's test_compile_negative_strides)
import sys

import mlx.core as mx
import numpy as np

mx.set_default_device(mx.gpu)


def run():
    bad = []
    xn = np.arange(8, dtype=np.float32)
    f = mx.compile(lambda x: 2.0 * x[::-1])
    if not np.array_equal(np.array(f(mx.array(xn))), 2.0 * xn[::-1]):
        bad.append("1d_reverse")

    def g(x):
        base = mx.zeros_like(x)
        base[::-1] += 2.0 * x[::-1]
        return base

    if not np.array_equal(np.array(mx.compile(g)(mx.array(xn))), 2.0 * xn):
        bad.append("1d_slice_update")

    yn = np.arange(12, dtype=np.float32).reshape(3, 4)
    h = mx.compile(lambda x: x[::-1] + 1.0)
    if not np.array_equal(np.array(h(mx.array(yn))), yn[::-1] + 1.0):
        bad.append("2d_reverse")

    zn = np.arange(24, dtype=np.float32).reshape(4, 6)
    m = mx.compile(lambda x: x[::-1, ::2] * 3.0)
    if not np.array_equal(np.array(m(mx.array(zn))), zn[::-1, ::2] * 3.0):
        bad.append("mixed_strides")

    wn = np.arange(120, dtype=np.float32).reshape(2, 3, 4, 5)
    p = mx.compile(lambda x: x + 1.0)
    w = mx.array(wn)
    if not np.array_equal(np.array(p(w[::-1, :, ::-1, :])), wn[::-1, :, ::-1, :] + 1.0):
        bad.append("4d_reverse")
    return bad


try:
    bad = run()
except Exception as e:
    print(f"BUG: exception {type(e).__name__}: {(str(e).strip().splitlines() or [''])[0][:200]}")
    sys.exit(1)
if bad:
    print("BUG: compiled kernel wrong on negative strides: " + ",".join(bad))
    sys.exit(1)
print("OK: compiled negative-stride results match numpy")
