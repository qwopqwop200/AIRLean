"""Small Llama-style LM in MLX (mlx.nn modules): prompt forward, then greedy generation with a
KV cache, once with float16 weights and once each with 4-bit and 8-bit quantized linears."""
import mlx.core as mx
import mlx.nn as nn

V, D, H, L, F = 320, 64, 4, 2, 192


class Block(nn.Module):
    def __init__(self):
        super().__init__()
        self.n1, self.n2 = nn.RMSNorm(D), nn.RMSNorm(D)
        self.qkv, self.o = nn.Linear(D, 3 * D, bias=False), nn.Linear(D, D, bias=False)
        self.gate_up, self.down = nn.Linear(D, 2 * F, bias=False), nn.Linear(F, D, bias=False)
        self.rope = nn.RoPE(D // H, base=1e4)

    def __call__(self, x, cache, off):
        b, n, _ = x.shape
        q, k, v = self.qkv(self.n1(x)).reshape(b, n, 3, H, D // H).transpose(2, 0, 3, 1, 4)
        q, k = self.rope(q, offset=off), self.rope(k, offset=off)
        if cache:
            k, v = mx.concatenate([cache[0], k], 2), mx.concatenate([cache[1], v], 2)
        a = mx.fast.scaled_dot_product_attention(q, k, v, scale=(D // H) ** -0.5,
                                                 mask="causal" if n > 1 else None)
        x = x + self.o(a.transpose(0, 2, 1, 3).reshape(b, n, D))
        g, u = mx.split(self.gate_up(self.n2(x)), 2, axis=-1)
        return x + self.down(nn.silu(g) * u), (k, v)


class LM(nn.Module):
    def __init__(self):
        super().__init__()
        self.emb, self.blocks, self.norm = nn.Embedding(V, D), [Block() for _ in range(L)], nn.RMSNorm(D)

    def __call__(self, toks, caches, off):
        x = self.emb(toks)
        for i, blk in enumerate(self.blocks):
            x, caches[i] = blk(x, caches[i], off)
        return self.emb.as_linear(self.norm(x))[:, -1]


def generate(model, prompt, n):
    caches = [None] * L
    logits, out = model(prompt, caches, 0), []
    for i in range(n):
        t = mx.argmax(logits, axis=-1)
        out.append(t.item())
        logits = model(t[:, None], caches, prompt.shape[1] + i)
    return out


for mode in ("f16", "q4", "q8"):
    mx.random.seed(0)
    model = LM()
    model.set_dtype(mx.float16)
    if mode != "f16":
        nn.quantize(model, group_size=64 if mode == "q4" else 32, bits=int(mode[1]))
    print(mode, generate(model, mx.array([[1, 17, 42, 99, 7, 250, 3]]), 4))
