#!/usr/bin/env python3
"""Fuzz finding torch-layer_norm-float32-special-78bfb2f9: float32 layer_norm on MPS returns finite
values where the float64 reference (and CPU) returns NaN.  The recorded rows contain NO inf/NaN:
each row is CONSTANT (4097 copies of -299.69... / -300.17...) and eps = 0, so the exact result
is (x - mean) / sqrt(var + 0) = 0/0 = NaN.

MPS computes the row mean in float32; for many constants the rounded mean differs from the
constant by one ulp, so x - mean = +-ulp, var = ulp^2 and the output is exactly +-1 (times w).
This is ordinary rounding of an infinitely ill-conditioned problem (eps = 0, zero variance),
not a defect.  (torch 2.9.1's MPS kernel computes the variance differently and returns +-inf
= ulp/0 or small finite values for the same rows: also valid roundings of 0/0.)  With eps = 0
and a zero-variance row every output is a legitimate float32 evaluation, so the exit status is
decided only by the well-posed case eps = 1e-5: exit 1 if MPS is farther from the exact 0 than
the rounding of the mean allows. Exit status: airlean/repro/contract.py."""
import pathlib, sys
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
rng = np.random.default_rng(0)
bad = 0
seen = {}
for v in (-300.1759033203125, -299.6934814453125, 0.1, 7.3, 1.0, -300.0, 3.0):
    for n in (7, 1024, 4096, 4097, 100000):
        w = torch.from_numpy(rng.uniform(0.5, 2.5, n).astype(np.float32))
        x = torch.full((1, n), v, dtype=torch.float32)
        y = F.layer_norm(x.to("mps"), (n,), w.to("mps"), None, 0.0).cpu()[0]
        yc = F.layer_norm(x, (n,), w, None, 0.0)[0]
        # float32 mean as a plain sum / n would compute it (one possible order)
        m32 = np.float32(np.sum(np.full(n, v, np.float32), dtype=np.float32) / np.float32(n))
        if torch.isnan(y).all():
            kind = "NaN"
        elif torch.allclose(y.abs(), w, rtol=1e-6, atol=0):
            kind = "+-w"
        elif torch.isinf(y).all():
            kind = "+-inf"
        else:
            kind = "other finite"
        seen[kind] = seen.get(kind, 0) + 1
        y5 = F.layer_norm(x.to("mps"), (n,), w.to("mps"), None, 1e-5).cpu()[0]
        lim = 8 * abs(v) * 2.0 ** -23 / np.sqrt(1e-5) * w.max().item()   # |mean error| <= ~ulp(v)
        ok5 = y5.abs().max().item() <= lim
        if v in (-300.1759033203125, 0.1):
            print(f"const {v:<20} n={n:<6}: mps eps=0 -> {kind:4s} (first {y[0].item():+.4f}, w[0]={w[0].item():.4f}) "
                  f"cpu -> {yc[0].item()}; float32 sum/n mean - v = {float(m32) - v:+.3g}; "
                  f"eps=1e-5 max|y|={y5.abs().max().item():.3g} (limit {lim:.3g})")
        bad += not ok5
print("outcomes over all constants/lengths (eps=0):", seen)
print("eps=1e-5 output not explained by rounding" if bad else "eps=1e-5 outputs are within mean-rounding noise; eps=0 outputs are float32 evaluations of 0/0")
reproduced(bad > 0, observed=f"{bad} constant rows with eps=1e-5 beyond the mean-rounding limit; eps=0 outcomes {seen}",
           expected="0 rows beyond the limit")
