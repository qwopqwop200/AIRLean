# https://github.com/pytorch/pytorch/pull/189624 : clamp with tensor bounds into an out= tensor of another dtype on MPS must not fail pipeline creation and must match CPU (PR's test_clamp_tensor_bounds_out_dtype)
import sys

import torch

torch.manual_seed(0)
try:
    cpu_x = torch.randn(4, 5)
    cpu_min_t = torch.full((4, 5), -0.5)
    cpu_max_t = torch.full((4, 5), 0.5)
    cpu_out = torch.empty(4, 5, dtype=torch.float16)
    mps_out = torch.empty(4, 5, device="mps", dtype=torch.float16)
    torch.clamp(cpu_x, min=cpu_min_t, max=cpu_max_t, out=cpu_out)
    torch.clamp(cpu_x.to("mps"), min=cpu_min_t.to("mps"), max=cpu_max_t.to("mps"), out=mps_out)
    got = mps_out.cpu()
except Exception as e:
    print(f"BUG: exception {type(e).__name__}: {(str(e).strip().splitlines() or [''])[0][:200]}")
    sys.exit(1)
if not torch.equal(got, cpu_out):
    print(f"BUG: clamp out=float16 wrong: max|err|={float((got.float() - cpu_out.float()).abs().max()):.3g}")
    sys.exit(1)
print("OK: clamp with tensor bounds into float16 out matches CPU")
