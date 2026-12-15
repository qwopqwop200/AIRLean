"""MPS hardtanh_backward (F.hardtanh, F.relu6, nn.ReLU6, nn.Hardtanh) passes the gradient at the
clamp boundaries x == min_val and x == max_val; CPU and CUDA return 0 there
(`x <= min || x >= max ? 0 : grad`). relu6 at x == 0 is the common case: e.g. relu6 applied to
an input that is exactly 0. Exit status (airlean/repro/contract.py): 1 when the MPS gradient
differs from the CPU gradient."""
import pathlib, sys
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[2]))
try:
    from airlean.repro.contract import need, reproduced
except ImportError as e:   # not run from an AIRLean checkout: exit 2, never 1
    print(f"CANNOT RUN: {e}", flush=True)
    sys.exit(2)

torch = need("torch")
import torch.nn.functional as F

print("torch", torch.__version__)
bad = False
diffs = []
x = torch.tensor([-1.0, -0.0, 0.0, 0.5, 1.0, 6.0, 7.0])
cases = [("relu6", F.relu6), ("hardtanh(-1, 1)", lambda t: F.hardtanh(t, -1.0, 1.0)),
         ("hardtanh(0, 6)", lambda t: F.hardtanh(t, 0.0, 6.0))]
for dt in (torch.float32, torch.float16, torch.bfloat16):
    for name, f in cases:
        grads = {}
        for dev in ("cpu", "mps"):
            xx = x.to(dt).to(dev).detach().requires_grad_()
            f(xx).sum().backward()
            grads[dev] = xx.grad.float().cpu()
        diff = (grads["cpu"] != grads["mps"])
        print(f"{str(dt):15s} {name:16s} x={x.tolist()}\n    cpu grad {grads['cpu'].tolist()}\n    mps grad {grads['mps'].tolist()}"
              + ("   <-- differs at x=" + str(x[diff].tolist()) if diff.any() else ""))
        bad |= bool(diff.any())
        if diff.any():
            diffs.append(f"{dt} {name} at x={x[diff].tolist()}: mps {grads['mps'][diff].tolist()}, cpu {grads['cpu'][diff].tolist()}")

# Effect on a tiny training step: relu6 on an input with exact zeros
torch.manual_seed(0)
w = torch.randn(4, 4)
inp = torch.relu(torch.randn(8, 4))          # ~half of the entries are exactly 0
outs = {}
for dev in ("cpu", "mps"):
    ww = w.to(dev).detach().requires_grad_()
    xx = inp.to(dev).detach().requires_grad_()
    (F.relu6(xx) @ ww).sum().backward()
    outs[dev] = xx.grad.cpu()
print("relu6(relu(x)) @ w: input-gradient entries that differ:",
      int(((outs["cpu"] - outs["mps"]).abs() > 1e-4).sum()), "of", outs["cpu"].numel(),
      "(|diff| > 1e-4; exact zeros in the input:", int((inp == 0).sum()), ")",
      "| max abs diff", float((outs["cpu"] - outs["mps"]).abs().max()))
reproduced(bad, observed="; ".join(diffs[:3]) + (f" (+{len(diffs) - 3} more)" if len(diffs) > 3 else "")
           if diffs else "mps gradient equals cpu everywhere",
           expected="gradient 0 at x == min_val and x == max_val, like the cpu")
