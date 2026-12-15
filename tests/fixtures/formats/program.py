"""The program behind tests/fixtures/formats/*: a builtin MLX kernel, a custom kernel
(runtime-compiled source) and a reduction, then an exec into a second image with one launch."""
import os
import sys

import mlx.core as mx

k = mx.fast.metal_kernel(name="twice", input_names=["a"], output_names=["out"],
                         source="uint i = thread_position_in_grid.x; out[i] = 2 * a[i];")
a = mx.arange(16, dtype=mx.float32)
mx.eval(a)
(o,) = k(inputs=[a], grid=(16, 1, 1), threadgroup=(16, 1, 1), output_shapes=[(16,)],
         output_dtypes=[mx.float32])
mx.eval(o.sum())
sys.stdout.flush()
os.execv(sys.executable, [sys.executable, "-c", "import mlx.core as mx; mx.eval(mx.arange(4))"])
