# https://github.com/pytorch/pytorch/pull/163881 : grid_sampler_3d on MPS must treat a NaN grid coordinate like CPU (PR's test_grid_sampler_3d_nan)
import sys

import torch

try:
    inp = torch.ones(1, 1, 3, 3, 3)
    grid_nan = torch.tensor([[[[[torch.nan, 1., 1.], [1., 1., 1.]]]]])
    out_cpu = torch.grid_sampler_3d(inp, grid_nan, 0, 0, True)
    out_mps = torch.grid_sampler_3d(inp.to("mps"), grid_nan.to("mps"), 0, 0, True).cpu()
except Exception as e:
    print(f"BUG: exception {type(e).__name__}: {(str(e).strip().splitlines() or [''])[0][:200]}")
    sys.exit(1)
if out_mps.shape != out_cpu.shape or not torch.allclose(out_mps, out_cpu, equal_nan=True):
    print(f"BUG: grid_sampler_3d with NaN grid: mps={out_mps.flatten().tolist()} cpu={out_cpu.flatten().tolist()}")
    sys.exit(1)
print("OK: grid_sampler_3d NaN grid matches CPU")
