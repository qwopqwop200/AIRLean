# https://github.com/pytorch/pytorch/pull/182285 : 1-pass SDPA decode kernel with a 2-D bool mask on MPS must match CPU; mask strides were bound in the wrong order (PR's test_sdpa_math_mps_bool_mask_1pass)
import sys

import torch
import torch.nn.functional as F


def rel_err(y, ref):
    denom = torch.maximum(ref.abs(), torch.tensor([1e-6], dtype=ref.dtype))
    return ((y - ref).abs() / denom).mean().item()


bad = []
try:
    for dtype in (torch.float32, torch.bfloat16):
        torch.manual_seed(0)
        q = torch.randn(1, 1, 8, 64, dtype=dtype, device="mps")
        k = torch.randn(1, 1, 512, 64, dtype=dtype, device="mps")
        v = torch.randn(1, 1, 512, 64, dtype=dtype, device="mps")
        mask = torch.eye(8, 512, dtype=torch.bool, device="mps")
        out_mps, _ = torch.ops.aten._scaled_dot_product_attention_math_for_mps(q, k, v, mask)
        out_cpu = F.scaled_dot_product_attention(q.cpu(), k.cpu(), v.cpu(), attn_mask=mask.cpu())
        err = rel_err(out_mps.cpu().float(), out_cpu.float())
        if not err < 0.01:
            bad.append(f"{dtype} mean_rel={err:.3g}")
except Exception as e:
    print(f"BUG: exception {type(e).__name__}: {(str(e).strip().splitlines() or [''])[0][:200]}")
    sys.exit(1)
if bad:
    print("BUG: 1-pass SDPA with bool mask wrong: " + "; ".join(bad))
    sys.exit(1)
print("OK: 1-pass SDPA with bool mask matches CPU")
