"""The fixed twin of mlx_oob.py: one thread per element of `out`, and a bounds check for the
threads of a partial threadgroup. `airlean check` reports no findings."""
import mlx.core as mx

source = """
    uint i = thread_position_in_grid.x;
    if (i + 1 >= inp_shape[0]) return;
    out[i] = inp[i + 1] - inp[i];
"""
kernel = mx.fast.metal_kernel(name="diff", input_names=["inp"], output_names=["out"], source=source)
x = mx.arange(4096, dtype=mx.float32)
(y,) = kernel(inputs=[x], grid=(4096, 1, 1), threadgroup=(256, 1, 1),
              output_shapes=[(4095,)], output_dtypes=[mx.float32])
mx.eval(y)
