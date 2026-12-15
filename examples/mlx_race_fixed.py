"""The fixed twin of mlx_race.py: a barrier between the writes to threadgroup memory and the
reads. `airlean check` reports no findings."""
import mlx.core as mx

source = """
    threadgroup float tile[64];
    uint i = thread_position_in_grid.x;
    uint t = thread_position_in_threadgroup.x;
    tile[t] = inp[i];
    threadgroup_barrier(mem_flags::mem_threadgroup);
    out[i] = tile[63 - t];
"""
kernel = mx.fast.metal_kernel(name="reverse64", input_names=["inp"], output_names=["out"], source=source)
x = mx.arange(1024, dtype=mx.float32)
(y,) = kernel(inputs=[x], grid=(1024, 1, 1), threadgroup=(64, 1, 1),
              output_shapes=[x.shape], output_dtypes=[x.dtype])
mx.eval(y)
