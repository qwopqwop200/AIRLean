# https://github.com/ml-explore/mlx/pull/4910 : fused Metal SDPA VJP with bf16/fp16 inputs and large scores must give finite gradients close to a float32 reference (PR's test_sdpa_grad_large_scores; reference vjp on the CPU stream)
import os
import sys

# same tile config as the PR's scoped_update (env vars are read by 0.32.4 and 0.32.5)
os.environ["MLX_SDPA_VJP_FALLBACK"] = "0"
os.environ["MLX_SDPA_VJP_BQ"] = "64"
os.environ["MLX_SDPA_VJP_BK"] = "48"

import mlx.core as mx

mx.set_default_device(mx.gpu)


def ref_attn(q, k, v, scale, mask):
    B, H, L, D = q.shape
    Hk, kL = k.shape[1], k.shape[2]
    r = H // Hk
    q = (q * scale).reshape(B, Hk, r, L, D)
    k = mx.expand_dims(k, 2)
    v = mx.expand_dims(v, 2)
    s = q @ mx.swapaxes(k, -1, -2)
    if mask == "causal":
        m = (mx.arange(L) + (kL - L))[:, None] >= mx.arange(kL)[None]
        s = mx.where(m, s, mx.finfo(s.dtype).min)
    p = mx.softmax(s, axis=-1, precise=True)
    return (p @ v).reshape(B, H, L, -1)


def rel_err(x, e):
    x = x.astype(mx.float32)
    return (mx.linalg.norm(x - e) / mx.linalg.norm(e)).item()


bad = []
try:
    mx.random.seed(0)
    B, H, Hk, qL, kL, D = 2, 4, 2, 200, 232, 64
    scale = D**-0.5
    for dtype in (mx.bfloat16, mx.float16):
        for mask in (None, "causal"):
            q = 32 * mx.random.normal((B, H, qL, D))
            k = 32 * mx.random.normal((B, Hk, kL, D))
            k[:, :, 0] = q[:, :: H // Hk, -1]
            v = mx.random.normal((B, Hk, kL, D))
            cot = mx.random.normal((B, H, qL, D))
            q, k, v, cot = (t.astype(dtype) for t in (q, k, v, cot))

            def fast(q, k, v):
                return mx.fast.scaled_dot_product_attention(q, k, v, scale=scale, mask=mask, force_fused=True)

            _, grads = mx.vjp(fast, [q, k, v], [cot])
            mx.eval(grads)
            with mx.stream(mx.cpu):
                prim = [t.astype(mx.float32) for t in (q, k, v)]
                _, exp = mx.vjp(lambda q, k, v: ref_attn(q, k, v, scale, mask), prim, [cot.astype(mx.float32)])
                mx.eval(exp)
            tols = (0.3, 0.3, 1e-2) if dtype == mx.bfloat16 else (5e-2, 5e-2, 2e-3)
            for name, g, e, tol in zip(("dq", "dk", "dv"), grads, exp, tols):
                fin = mx.all(mx.isfinite(g)).item()
                err = rel_err(g, e) if fin else float("inf")
                if not (fin and err < tol):
                    bad.append(f"{dtype} mask={mask} {name} rel={err:.3g}")
except Exception as e:
    print(f"BUG: exception {type(e).__name__}: {(str(e).strip().splitlines() or [''])[0][:200]}")
    sys.exit(1)
if bad:
    print(f"BUG: half SDPA VJP gradients wrong ({len(bad)}/12): " + "; ".join(bad[:3]))
    sys.exit(1)
print("OK: half SDPA VJP gradients match float32 reference")
