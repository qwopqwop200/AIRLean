"""PyTorch MPS training: a small CNN (conv, batch norm, max pool, dropout) and a small
transformer (embedding, TransformerEncoderLayer with SDPA, layer norm), two steps each."""
import torch
import torch.nn as nn

torch.manual_seed(0)
dev = "mps"


def train(net, x, y, opt, steps=2):
    for _ in range(steps):
        opt.zero_grad()
        loss = nn.functional.cross_entropy(net(x), y)
        loss.backward()
        opt.step()
    torch.mps.synchronize()
    return loss.item()


cnn = nn.Sequential(nn.Conv2d(3, 16, 3, padding=1), nn.BatchNorm2d(16), nn.ReLU(), nn.MaxPool2d(2),
                    nn.Conv2d(16, 32, 3, padding=1), nn.ReLU(), nn.AdaptiveAvgPool2d(1),
                    nn.Flatten(), nn.Dropout(0.1), nn.Linear(32, 10)).to(dev)
print(train(cnn, torch.randn(8, 3, 32, 32, device=dev), torch.randint(0, 10, (8,), device=dev),
            torch.optim.SGD(cnn.parameters(), lr=0.01, momentum=0.9)))


class TF(nn.Module):
    def __init__(self, v=200, d=64):
        super().__init__()
        self.emb = nn.Embedding(v, d)
        self.enc = nn.TransformerEncoderLayer(d, 4, 128, dropout=0.0, batch_first=True)
        self.norm, self.head = nn.LayerNorm(d), nn.Linear(d, 5)

    def forward(self, x):
        return self.head(self.norm(self.enc(self.emb(x), is_causal=False)).mean(1))


tf = TF().to(dev)
print(train(tf, torch.randint(0, 200, (4, 24), device=dev), torch.randint(0, 5, (4,), device=dev),
            torch.optim.AdamW(tf.parameters(), lr=1e-3)))
