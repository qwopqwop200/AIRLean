# https://github.com/ml-explore/mlx/pull/4622 : gather/scatter with scalar (0-d) indices binds empty metadata vectors; the PR's C++ test runs under METAL_DEVICE_WRAPPER_TYPE=1 (Metal API validation) and fails only there
# Run as: METAL_DEVICE_WRAPPER_TYPE=1 METAL_DEBUG_ERROR_MODE=0 python H-mlx4622.py   (without validation the values are correct on buggy wheels too)
import sys

import mlx.core as mx
import numpy as np

mx.set_default_device(mx.gpu)

bad = []
try:
    xn = np.arange(12, dtype=np.int32).reshape(3, 4)
    x = mx.array(xn)
    # take with a scalar index along a non-leading axis
    if not np.array_equal(np.array(mx.take(x, mx.array(2), axis=1)), xn[:, 2]):
        bad.append("take_axis1")
    # strided (transposed) source
    if not np.array_equal(np.array(mx.take(mx.transpose(x), mx.array(-1), axis=0)), xn.T[-1]):
        bad.append("take_strided")
    # multiple scalar indices
    if x[mx.array(1), mx.array(-2)].item() != xn[1, -2]:
        bad.append("multi_scalar_gather")
    # scatter with scalar indices
    y = mx.zeros((3, 4), dtype=mx.int32).at[mx.array(1), mx.array(2)].add(mx.array(5, dtype=mx.int32))
    yn = np.zeros((3, 4), dtype=np.int32)
    yn[1, 2] = 5
    if not np.array_equal(np.array(y), yn):
        bad.append("scalar_scatter")
    # scalar scatter_max-like update on a 0-d array via put_along_axis-free path
    z = mx.array([1, 2, 3], dtype=mx.int32).at[mx.array(0)].maximum(mx.array(4, dtype=mx.int32))
    if z.tolist() != [4, 2, 3]:
        bad.append("scalar_scatter_max")
except Exception as e:
    print(f"BUG: exception {type(e).__name__}: {(str(e).strip().splitlines() or [''])[0][:200]}")
    sys.exit(1)
if bad:
    print("BUG: scalar-index gather/scatter wrong: " + ",".join(bad))
    sys.exit(1)
print("OK: scalar-index gather/scatter correct")
