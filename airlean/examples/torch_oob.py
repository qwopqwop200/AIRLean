"""A PyTorch kernel compiled with torch.mps.compile_shader, with the out-of-bounds read of
mlx_oob.py: the last thread reads one element past the end of `inp`.
`airlean check -- python airlean/examples/torch_oob.py` (or
`airlean check -- python -m airlean.examples.torch_oob`) finds it; `torch_oob_fixed.py` is the
fixed twin."""
import torch

lib = torch.mps.compile_shader("""
kernel void diff(device float* out [[buffer(0)]], device const float* inp [[buffer(1)]],
                 uint i [[thread_position_in_grid]]) {
    out[i] = inp[i + 1] - inp[i];
}
""")
x = torch.arange(4096, dtype=torch.float32).to("mps")
y = torch.empty(4096, dtype=torch.float32, device="mps")
lib.diff(y, x)      # the bug: one thread per element of x (the default grid is y's size)
torch.mps.synchronize()
