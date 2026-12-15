"""MLX training: a tiny transformer classifier (mlx.nn attention, LayerNorm, GELU) and a small
conv net, each a few steps of nn.value_and_grad + AdamW."""
import mlx.core as mx
import mlx.nn as nn
import mlx.optimizers as optim

mx.random.seed(0)


class TF(nn.Module):
    def __init__(self, v=100, d=48, n=16):
        super().__init__()
        self.emb, self.pos = nn.Embedding(v, d), nn.Embedding(n, d)
        self.enc = nn.TransformerEncoder(2, d, 4, mlp_dims=96)
        self.head = nn.Linear(d, 5)

    def __call__(self, x):
        h = self.emb(x) + self.pos(mx.arange(x.shape[1]))
        return self.head(self.enc(h, None).mean(1))


class CNN(nn.Module):
    def __init__(self):
        super().__init__()
        self.c1, self.c2 = nn.Conv2d(3, 8, 3, padding=1), nn.Conv2d(8, 16, 3, padding=1)
        self.bn, self.fc = nn.BatchNorm(8), nn.Linear(16 * 4 * 4, 10)
        self.pool = nn.MaxPool2d(2)

    def __call__(self, x):
        x = self.pool(nn.relu(self.bn(self.c1(x))))
        x = self.pool(nn.relu(self.c2(x)))
        return self.fc(x.reshape(x.shape[0], -1))


def train(model, x, y, steps=3):
    opt = optim.AdamW(1e-3)
    loss_and_grad = nn.value_and_grad(model, lambda m: nn.losses.cross_entropy(m(x), y).mean())
    for _ in range(steps):
        loss, g = loss_and_grad(model)
        opt.update(model, g)
        mx.eval(model.parameters(), opt.state, loss)
    return loss.item()


print(train(TF(), mx.random.randint(0, 100, (6, 16)), mx.random.randint(0, 5, (6,))))
print(train(CNN(), mx.random.normal((4, 16, 16, 3)), mx.random.randint(0, 10, (4,))))
