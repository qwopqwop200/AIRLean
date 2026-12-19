# https://github.com/pytorch/pytorch/pull/165961 : fp16 SDPA on MPS must not overflow to NaN in the scaled QK^T intermediate (PR's test_scaled_dot_product_attention_fp16_overflow)
import sys

import torch
import torch.nn.functional as F

try:
    x = torch.full((1, 32, 23, 80), 256.0, dtype=torch.half, device="mps")
    y = F.scaled_dot_product_attention(x, x, x).cpu()
except Exception as e:
    print(f"BUG: exception {type(e).__name__}: {(str(e).strip().splitlines() or [''])[0][:200]}")
    sys.exit(1)
# All keys are equal, so softmax is uniform and the output is exactly 256 everywhere (CPU float64 agrees).
ref = F.scaled_dot_product_attention(*(torch.full((1, 32, 23, 80), 256.0, dtype=torch.float64),) * 3)
nan = int(y.isnan().sum())
if nan or not torch.allclose(y.double(), ref, rtol=1e-3, atol=1e-3):
    print(f"BUG: fp16 SDPA overflow: {nan} NaN of {y.numel()}, max|err|={float((y.double() - ref).abs().nan_to_num(float('inf')).max()):.3g}")
    sys.exit(1)
print("OK: fp16 SDPA large inputs give no NaN")
