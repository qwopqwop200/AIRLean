# https://github.com/pytorch/pytorch/pull/181151 : SDPA vector kernel on permuted q/k/v with batch > 1 on MPS must match CPU (PR's test_fast_vector_permuted_inputs_regression)
import sys

import torch
import torch.nn.functional as F


def rel_err(y, ref):
    denom = torch.maximum(ref.abs(), torch.tensor([1e-6], dtype=ref.dtype))
    return ((y - ref).abs() / denom).mean().item()


torch.manual_seed(0)
try:
    B, S, H, D = 84, 3, 3, 64
    q = torch.randn(B, S, H, D)
    k = torch.randn(B, S, H, D)
    v = torch.randn(B, S, H, D)
    y_mps = F.scaled_dot_product_attention(*(t.to("mps").permute(0, 2, 1, 3) for t in (q, k, v))).cpu()
    y_cpu = F.scaled_dot_product_attention(*(t.permute(0, 2, 1, 3) for t in (q, k, v)))
except Exception as e:
    print(f"BUG: exception {type(e).__name__}: {(str(e).strip().splitlines() or [''])[0][:200]}")
    sys.exit(1)
err = rel_err(y_mps, y_cpu)
if not err < 0.01:
    print(f"BUG: SDPA on permuted qkv B={B} wrong: mean_rel={err:.3g} max|err|={float((y_mps - y_cpu).abs().max()):.3g}")
    sys.exit(1)
print("OK: SDPA on permuted qkv matches CPU")
