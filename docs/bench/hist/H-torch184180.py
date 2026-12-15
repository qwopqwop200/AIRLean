# https://github.com/pytorch/pytorch/pull/184180 : SDPA vector kernels (1-pass and 2-pass) with a batch>1 mask broadcast over heads on MPS must match CPU (PR's reproducer and test_fast_vector_attention[_2pass] broadcast_mask, float and bool masks)
import sys

import torch
import torch.nn.functional as F


def rel_err(y, ref):
    denom = torch.maximum(ref.abs(), torch.tensor([1e-6], dtype=ref.dtype))
    return ((y - ref).abs() / denom).mean().item()


def bcast_mask(batch, q_len, s_len):
    m = torch.zeros(batch, 1, q_len, s_len)
    for b in range(batch):
        col = (b * 2) % s_len
        m[b, 0, :, col:col + max(1, s_len // 4)] = float("-inf")
    return m


bad = []
try:
    torch.manual_seed(0)
    q = torch.randn(2, 4, 8, 64)
    mask = torch.zeros(2, 1, 8, 8)
    mask[0, 0, 4:, :4] = float("-inf")
    y_cpu = F.scaled_dot_product_attention(q, q, q, attn_mask=mask)
    y_mps = F.scaled_dot_product_attention(q.to("mps"), q.to("mps"), q.to("mps"), attn_mask=mask.to("mps")).cpu()
    if not torch.allclose(y_mps, y_cpu, atol=1e-4, rtol=1e-4):
        bad.append(f"reproducer max|err|={float((y_mps - y_cpu).abs().max()):.3g}")
    for nh_kv, q_len, s_len in ((2, 4, 16), (8, 8, 1024)):
        for gqa in (1, 4):
            torch.manual_seed(1729)
            q = torch.randn(2, nh_kv * gqa, q_len, 64)
            k = torch.randn(2, nh_kv, s_len, 64)
            v = torch.randn(2, nh_kv, s_len, 64)
            fm = bcast_mask(2, q_len, s_len)
            for kind, m in (("float", fm), ("bool", fm == 0)):  # bool: True = attend, same pattern
                ref = F.scaled_dot_product_attention(q, k, v, attn_mask=m, enable_gqa=gqa > 1)
                if kind == "float":
                    with torch.nn.attention.sdpa_kernel([torch.nn.attention.SDPBackend.MATH]):
                        y = F.scaled_dot_product_attention(q.to("mps"), k.to("mps"), v.to("mps"),
                                                           attn_mask=m.to("mps"), enable_gqa=gqa > 1).cpu()
                elif gqa == 1:
                    # F.sdpa turns bool masks into float ones; the MPS op takes them as is (as in test_sdpa_math_mps_bool_mask_1pass)
                    y, _ = torch.ops.aten._scaled_dot_product_attention_math_for_mps(
                        q.to("mps"), k.to("mps"), v.to("mps"), m.to("mps"))
                    y = y.cpu()
                else:
                    continue
                err = rel_err(y, ref)
                if not err < 0.01:
                    bad.append(f"{kind} mask s_len={s_len} gqa={gqa} mean_rel={err:.3g}")
except Exception as e:
    print(f"BUG: exception {type(e).__name__}: {(str(e).strip().splitlines() or [''])[0][:200]}")
    sys.exit(1)
if bad:
    print("BUG: SDPA with head-broadcast batch mask wrong: " + "; ".join(bad[:3]))
    sys.exit(1)
print("OK: SDPA with head-broadcast batch mask matches CPU")
