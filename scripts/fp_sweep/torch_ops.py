"""PyTorch MPS ops on small, partly odd shapes: SDPA (causal, masked), index ops, cumsum, sort,
topk, embedding, layer norm, softmax."""
import torch
import torch.nn.functional as F

torch.manual_seed(0)
dev = "mps"
r = lambda *s: torch.randn(*s, device=dev)  # noqa: E731
res = []
for dt in (torch.float32, torch.float16):
    q, k, v = (r(2, 4, 13, 32).to(dt) for _ in range(3))
    res += [F.scaled_dot_product_attention(q, k, v, is_causal=True),
            F.scaled_dot_product_attention(q[:, :, :1], k, v),
            F.scaled_dot_product_attention(q, k, v, attn_mask=torch.rand(13, 13, device=dev) > 0.3)]
x = r(37, 16)
i = torch.randint(0, 37, (20,), device=dev)
res += [x.index_select(0, i), x[i], torch.gather(x, 1, torch.randint(0, 16, (37, 5), device=dev)),
        torch.zeros(37, 16, device=dev).index_add_(0, i, r(20, 16)),
        torch.zeros(37, 16, device=dev).scatter_add_(0, i[:, None].expand(20, 16), r(20, 16)),
        x.masked_fill(x > 0.5, 0.0), torch.where(x > 0, x, -x)]
y = r(5, 1000)
res += [y.cumsum(-1), torch.sort(y, -1)[0], torch.argsort(y, -1).float(), torch.topk(y, 7, -1)[0],
        y.softmax(-1), y.log_softmax(0), F.layer_norm(y, (1000,)), y.amax(-1), y.argmax(-1).float()]
emb = torch.nn.Embedding(300, 24).to(dev)
res.append(emb(torch.randint(0, 300, (3, 9), device=dev)).detach())
torch.mps.synchronize()
print(sum(float(t.float().abs().sum()) for t in res))
