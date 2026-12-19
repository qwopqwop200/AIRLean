# https://github.com/ml-explore/mlx/pull/4650 : negative-stride sources/indices in scatter, masked_scatter, SDPA vector mask and segmented_mm must give correct results (the four regression tests the PR adds)
import sys

import numpy as np
import mlx.core as mx

mx.set_default_device(mx.gpu)


def ref_attn(q, k, v, scale, mask):
    s = (q @ np.swapaxes(k, -1, -2)) * scale
    if mask.dtype == np.bool_:
        s = np.where(mask, s, -np.inf)
    else:
        s = s + mask
    s = s - s.max(-1, keepdims=True)
    p = np.exp(s)
    p /= p.sum(-1, keepdims=True)
    return p @ v


bad = []
try:
    # scatter (array.at) with reversed indices / reversed updates
    idx = mx.array([0, 1, 2, 3])
    upd = mx.array([1.0, 2.0, 3.0, 4.0])
    if mx.zeros(4).at[idx[::-1]].add(upd).tolist() != [4.0, 3.0, 2.0, 1.0]:
        bad.append("scatter_rev_idx")
    if mx.zeros(4).at[idx].add(upd[::-1]).tolist() != [4.0, 3.0, 2.0, 1.0]:
        bad.append("scatter_rev_upd")

    # masked_scatter with a reversed source
    a = mx.zeros((4,))
    mask = mx.array([True, False, True, True])
    a[mask] = mx.array([1.0, 2.0, 3.0, 4.0])[::-1]
    if a.tolist() != [4.0, 0.0, 3.0, 2.0]:
        bad.append("masked_scatter_rev_src")

    # SDPA vector kernel with a reversed mask
    rng = np.random.default_rng(0)
    qn = rng.standard_normal((1, 2, 1, 64)).astype(np.float32)
    kn = rng.standard_normal((1, 2, 16, 64)).astype(np.float32)
    vn = rng.standard_normal((1, 2, 16, 64)).astype(np.float32)
    fm = rng.standard_normal((1, 2, 1, 16)).astype(np.float32)
    bm = (np.arange(16) % 3 != 0).reshape(1, 1, 1, 16)
    for name, mnp, mmx in (
        ("sdpa_float_mask", fm[..., ::-1], mx.array(fm)[..., ::-1]),
        ("sdpa_bool_mask", bm[..., ::-1], mx.array(bm)[..., ::-1]),
    ):
        out = mx.fast.scaled_dot_product_attention(
            mx.array(qn), mx.array(kn), mx.array(vn), scale=0.125, mask=mmx
        )
        ref = ref_attn(qn.astype(np.float64), kn.astype(np.float64), vn.astype(np.float64), 0.125, mnp)
        if not np.allclose(np.array(out), ref, atol=1e-4, rtol=1e-4):
            bad.append(name)

    # segmented_mm with a negative leading dimension
    an = rng.standard_normal((8, 64)).astype(np.float32)
    bn = rng.standard_normal((64, 16)).astype(np.float32)
    b = mx.array(bn)[::-1]
    bnr = bn[::-1].astype(np.float64)
    segs = [[0, 20], [20, 64]]
    c = np.array(mx.segmented_mm(mx.array(an), b, mx.array(segs, dtype=mx.uint32)))
    ref = np.stack([an[:, s1:s2].astype(np.float64) @ bnr[s1:s2] for s1, s2 in segs])
    if not np.allclose(c, ref, atol=1e-4):
        bad.append("segmented_mm_neg_ld")
except Exception as e:
    print(f"BUG: exception {type(e).__name__}: {(str(e).strip().splitlines() or [''])[0][:200]}")
    sys.exit(1)
if bad:
    print("BUG: negative-stride indexing wrong: " + ",".join(bad))
    sys.exit(1)
print("OK: negative-stride scatter/masked_scatter/sdpa mask/segmented_mm correct")
