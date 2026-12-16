"""The fixed twin of torch_oob.py: the output has one element fewer than the input, and the grid
follows the output. `airlean check` reports no findings."""
import torch

lib = torch.mps.compile_shader("""
kernel void diff(device float* out [[buffer(0)]], device const float* inp [[buffer(1)]],
                 uint i [[thread_position_in_grid]]) {
    out[i] = inp[i + 1] - inp[i];
}
""")
x = torch.arange(4096, dtype=torch.float32).to("mps")
y = torch.empty(4095, dtype=torch.float32, device="mps")
lib.diff(y, x, threads=y.numel())
torch.mps.synchronize()
