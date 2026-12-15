#!/usr/bin/env python3
"""Fuzz finding torch-conv2d-float32-special-1cd55478: float32 conv2d on MPS returns NaN/inf at
elements whose exact value is finite (e.g. -4.46e35), with near-overflow inputs
(|x| up to 3.2e32, |w| up to 1.6e6; inputs from the recorded case in inputs.npz).

Shows: (1) single products x*w already exceed FLT_MAX and 23 exact outputs overflow;
(2) some wrong elements cannot overflow in a direct summation in ANY order (sum|terms| far below
FLT_MAX), so the overflow is in an internal intermediate of MPS's algorithm (e.g. a Winograd-style
transform that combines several inputs and taps before multiplying); (3) halving x (the exact
result simply halves) removes all wrong elements; (4) a single-output-channel conv on MPS (a
different algorithm choice) computes the same element correctly.
Exit status (airlean/repro/contract.py): 1 if the symptom (non-finite where exact finite) reproduces."""
import os, pathlib, sys
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[2]))
try:
    from airlean.repro.contract import need, reproduced
except ImportError as e:   # not run from an AIRLean checkout: exit 2, never 1
    print(f"CANNOT RUN: {e}", flush=True)
    sys.exit(2)

torch = need("torch")
import numpy as np
import torch.nn.functional as F

print("torch", torch.__version__)
d = np.load(os.path.join(os.path.dirname(os.path.abspath(__file__)), "inputs.npz"))
X, W, B = (torch.from_numpy(d[k]) for k in ("x", "w", "b"))
pad = (1, 2)
FM = float(torch.finfo(torch.float32).max)

def run(scale):
    Xs = X * scale
    ref = F.conv2d(Xs.double(), W.double(), B.double(), padding=pad)[0]
    mps = F.conv2d(Xs.to("mps"), W.to("mps"), B.to("mps"), padding=pad).cpu()[0].double()
    cpu = F.conv2d(Xs, W, B, padding=pad)[0].double()
    return Xs, ref, mps, cpu

Xs, ref, mps, cpu = run(1.0)
cols = F.unfold(F.pad(X.double(), (pad[1], pad[1], pad[0], pad[0])), (3, 3))[0]
prod = cols[None] * W.double().reshape(W.shape[0], -1)[:, :, None]
print(f"max|x|={X.abs().max().item():.3g} max|w|={W.abs().max().item():.3g} max|x*w|={prod.abs().max().item():.3g} "
      f"(FLT_MAX {FM:.3g}); exact outputs beyond FLT_MAX: {int((ref.abs() > FM).sum())}")
wrong = ~torch.isfinite(mps) & (ref.abs() < FM)
cpu_wrong = ~torch.isfinite(cpu) & (ref.abs() < FM)
print(f"MPS non-finite where exact is finite: {int(wrong.sum())}/{ref.numel()}   CPU: {int(cpu_wrong.sum())}")
sabs = torch.stack([prod[c, :, h * ref.shape[2] + w_].abs().sum() for c, h, w_ in torch.nonzero(wrong).tolist()])
print(f"  min over those elements of sum|x*w| / FLT_MAX = {sabs.min().item() / FM:.3g} "
      f"(< 1: no direct-summation order can overflow there)")
for c, h, w_ in torch.nonzero(wrong)[:6].tolist():
    t = prod[c, :, h * ref.shape[2] + w_]
    print(f"  [c{c},h{h},w{w_}] exact={ref[c, h, w_].item():.4g} mps={mps[c, h, w_].item()} cpu={cpu[c, h, w_].item():.4g} "
          f"sum|terms|={t.abs().sum().item():.3g}")
c, h, w_ = torch.nonzero(wrong)[-1].tolist()
one = F.conv2d(X.to("mps"), W[c:c + 1].to("mps"), None, padding=pad).cpu()[0, 0, h, w_].item() + B[c].item()
print(f"  [c{c},h{h},w{w_}] exact={ref[c, h, w_].item():.4g}: full conv on MPS gives {mps[c, h, w_].item()}, a 1-output-channel conv on MPS gives {one:.4g}")
_, ref2, mps2, _ = run(0.5)
print(f"x/2: MPS non-finite where exact finite: {int((~torch.isfinite(mps2) & (ref2.abs() < FM)).sum())}")
hit = int(wrong.sum()) > 0
print("symptom classified out-of-contract, see NOTES.md")
reproduced(hit, observed=f"MPS non-finite where exact is finite: {int(wrong.sum())}/{ref.numel()} (CPU {int(cpu_wrong.sum())})",
           expected="0 non-finite outputs where the float64 result is finite")
