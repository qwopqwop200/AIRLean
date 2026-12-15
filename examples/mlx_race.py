"""A custom MLX kernel with a race: threads read entries of threadgroup memory that other threads
write, with no barrier in between. `airlean check -- python examples/mlx_race.py` finds it;
mlx_race_fixed.py is the fixed twin."""
import mlx.core as mx

# reverse each block of 64 values through threadgroup memory
source = """
    threadgroup float tile[64];
    uint i = thread_position_in_grid.x;
    uint t = thread_position_in_threadgroup.x;
    tile[t] = inp[i];
    // the bug: a threadgroup_barrier(mem_flags::mem_threadgroup) is missing here
    out[i] = tile[63 - t];
"""
kernel = mx.fast.metal_kernel(name="reverse64", input_names=["inp"], output_names=["out"], source=source)
x = mx.arange(1024, dtype=mx.float32)
(y,) = kernel(inputs=[x], grid=(1024, 1, 1), threadgroup=(64, 1, 1),
              output_shapes=[x.shape], output_dtypes=[x.dtype])
mx.eval(y)
