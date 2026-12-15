# https://github.com/pytorch/pytorch/pull/189631 : SDPA (MATH backend) on MPS with q/k/v batch dims that broadcast must give CPU's shape and values (PR's test_sdpa_math_broadcast_batch_dims)
import sys

import torch
import torch.nn.functional as F
from torch.nn.attention import SDPBackend, sdpa_kernel

torch.manual_seed(0)
bad = []
try:
    shapes = [((1, 4, 4, 64), (2, 4, 16, 64)), ((1, 4, 4, 64), (2, 4, 1024, 64)), ((1, 4, 32, 64), (2, 4, 32, 64)),
              ((1, 4, 4, 8), (2, 4, 16, 8)), ((4, 4, 64), (2, 4, 16, 64)), ((2, 1, 4, 4, 64), (1, 3, 4, 16, 64))]
    for q_shape, kv_shape in shapes:
        for use_mask in (False, True):
            q, k, v = torch.randn(q_shape), torch.randn(kv_shape), torch.randn(kv_shape)
            mask = torch.randn(*q_shape[:-1], kv_shape[-2]) if use_mask else None
            batch_shape = torch.broadcast_shapes(q_shape[:-3], kv_shape[:-3])
            exp = F.scaled_dot_product_attention(*(t.double().expand(*batch_shape, *t.shape[-3:]) for t in (q, k, v)),
                                                 attn_mask=None if mask is None else mask.double())
            with sdpa_kernel(backends=[SDPBackend.MATH]):
                got = F.scaled_dot_product_attention(q.to("mps"), k.to("mps"), v.to("mps"),
                                                     attn_mask=None if mask is None else mask.to("mps")).cpu()
            if got.shape != exp.shape:
                bad.append(f"q={q_shape} kv={kv_shape} mask={use_mask}: shape {tuple(got.shape)} != {tuple(exp.shape)}")
            elif not torch.allclose(got.double(), exp, atol=1e-4, rtol=1e-4):
                bad.append(f"q={q_shape} kv={kv_shape} mask={use_mask}: max|err|={float((got.double() - exp).abs().max()):.3g}")
except Exception as e:
    print(f"BUG: exception {type(e).__name__}: {(str(e).strip().splitlines() or [''])[0][:200]}")
    sys.exit(1)
if bad:
    print(f"BUG: SDPA batch broadcast wrong in {len(bad)} cases, e.g. " + "; ".join(bad[:2]))
    sys.exit(1)
print("OK: SDPA batch broadcast matches CPU")
