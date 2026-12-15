"""torch.compile (Inductor, Metal kernels) on MPS: a small MLP block with layer norm, GELU,
softmax and a reduction, forward and backward."""
import torch
import torch.nn.functional as F

torch.manual_seed(0)
dev = "mps"
w1, w2 = torch.randn(48, 96, device=dev, requires_grad=True), torch.randn(96, 48, device=dev,
                                                                          requires_grad=True)


@torch.compile
def f(x):
    h = F.gelu(F.layer_norm(x, (48,)) @ w1)
    y = x + h @ w2 * 0.1
    return (y.softmax(-1) * y).sum(-1).mean()


x = torch.randn(7, 33, 48, device=dev)
loss = f(x)
loss.backward()
torch.mps.synchronize()
print(loss.item(), float(w1.grad.abs().sum()))
