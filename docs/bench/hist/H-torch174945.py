# https://github.com/pytorch/pytorch/pull/174945 : 2-pass SDPA vector kernel (GQA, kv len 1024) on MPS must match CPU for bf16/fp16/fp32; sums/maxs were sized by the input dtype (PR's test_sdpa_2pass)
import sys

import torch
import torch.nn.functional as F


def rel_err(y, ref):
    denom = torch.maximum(ref.abs(), torch.tensor([1e-6], dtype=ref.dtype))
    return ((y - ref).abs() / denom).mean().item()


torch.manual_seed(0)
bad = []
try:
    for rep in range(3):
        for dtype in (torch.bfloat16, torch.float16, torch.float32):
            q = torch.randn(1, 32, 1, 128, dtype=dtype)
            k = torch.randn(1, 2, 1024, 128, dtype=dtype)
            v = torch.randn(1, 2, 1024, 128, dtype=dtype)
            out_cpu = F.scaled_dot_product_attention(q, k, v, enable_gqa=True)
            out_mps = F.scaled_dot_product_attention(q.to("mps"), k.to("mps"), v.to("mps"), enable_gqa=True).cpu()
            tol = 0.1 if dtype == torch.bfloat16 else 0.01
            close = torch.allclose(out_mps.float(), out_cpu.float(), atol=1e-3, rtol=1e-6)
            err = rel_err(out_mps.float(), out_cpu.float())
            if not close or not err < tol:
                bad.append(f"{dtype} rep={rep} max|err|={float((out_mps.float() - out_cpu.float()).abs().max()):.3g} mean_rel={err:.3g}")
except Exception as e:
    print(f"BUG: exception {type(e).__name__}: {(str(e).strip().splitlines() or [''])[0][:200]}")
    sys.exit(1)
if bad:
    print("BUG: 2-pass SDPA wrong: " + "; ".join(bad[:3]))
    sys.exit(1)
print("OK: 2-pass SDPA matches CPU")
