"""A custom MLX kernel with an out-of-bounds read: the last thread reads one element past the
end of `inp`. `airlean check -- python airlean/examples/mlx_oob.py` (or
`airlean check -- python -m airlean.examples.mlx_oob`) finds it; `mlx_oob_fixed.py` is the
fixed twin."""
import mlx.core as mx

# out[i] = inp[i + 1] - inp[i], the forward difference (4095 valid outputs, but launched with 4096)
source = """
    uint i = thread_position_in_grid.x;
    out[i] = inp[i + 1] - inp[i];
"""
kernel = mx.fast.metal_kernel(name="diff", input_names=["inp"], output_names=["out"], source=source)
x = mx.arange(4096, dtype=mx.float32)
# the bug: one thread per element of inp, so the last thread reads inp[4096] and writes out[4095]
(y,) = kernel(inputs=[x], grid=(4096, 1, 1), threadgroup=(256, 1, 1),
              output_shapes=[(4096,)], output_dtypes=[mx.float32])
mx.eval(y)
