#!/usr/bin/env python3
"""torch argmax/argmin on MPS with float32/bfloat16 subnormals (fuzz findings
torch-argmax-bfloat16-tie-955295dd, torch-argmin-bfloat16-tie-d16712b5).

Part 1 shows the fuzzer's two cases: MPS flushes float32/bfloat16 subnormals to zero, so a
subnormal maximum and 0 (or two subnormals) become equal and MPS returns the FIRST of the
flushed-equal values. This is consistent first-occurrence behaviour under flush-to-zero.
Part 2 is the real check: random bfloat16/float16/float32 tensors with genuine ties (no
subnormals), many shapes/axes/strides; exit 1 only if MPS ever returns a non-first index
among values that are equal after flushing (that would be a real tie-breaking bug).
Exit status: airlean/repro/contract.py."""
import pathlib, sys
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[2]))
try:
    from airlean.repro.contract import need, reproduced
except ImportError as e:   # not run from an AIRLean checkout: exit 2, never 1
    print(f"CANNOT RUN: {e}", flush=True)
    sys.exit(2)

torch = need("torch")
import numpy as np
print("torch", torch.__version__)

# --- Part 1: the fuzz cases (column extracted from the recorded inputs)
col = [-36608.0, -17.25, 9.183549615799121e-41, -4.15625, -6144.0, -8.249282836914062e-05, 5.877471754111438e-39]
for dt in (torch.bfloat16, torch.float32):
    t = torch.tensor(col, dtype=torch.float32).to(dt)
    print(f"argmax {dt}: cpu={torch.argmax(t).item()} mps={torch.argmax(t.to('mps')).item()}  "
          f"mps max value={t.to('mps').max().item()!r} (cpu {t.max().item()!r})")
col2 = [5.877472e-39, 0.0, 1.0, 1.0, 3.0]
for dt in (torch.bfloat16, torch.float32):
    t = torch.tensor(col2, dtype=torch.float32).to(dt)
    print(f"argmin {dt}: cpu={torch.argmin(t).item()} mps={torch.argmin(t.to('mps')).item()}")
s = torch.tensor([5.9e-39, 1e-41], dtype=torch.float32)
print("mps (x > 0) for subnormal x:", (s.to("mps") > 0).tolist(), " cpu:", (s > 0).tolist(),
      " -> MPS flushes float32 subnormals to zero")

# --- Part 2: genuine ties
def ftz(a, dt):
    if dt in (torch.float32, torch.bfloat16):
        tiny = torch.finfo(dt).tiny
        a = np.where(np.abs(a) < tiny, 0.0, a)
    return a

rng = np.random.default_rng(0)
viol = 0
checked = 0
for it in range(400):
    dt = [torch.bfloat16, torch.float16, torch.float32][it % 3]
    nd = rng.integers(1, 5)
    shape = tuple(int(v) for v in rng.choice([1, 2, 3, 5, 7, 8, 17, 33, 64, 129, 1025], nd))
    if np.prod(shape) > 300000:
        continue
    x = rng.integers(-3, 4, shape).astype(np.float32)
    t = torch.from_numpy(x).to(dt)
    if rng.random() < 0.3 and nd >= 2:
        t = t.transpose(0, nd - 1)
    ax = int(rng.integers(0, nd))
    for f, npf in ((torch.argmax, np.max), (torch.argmin, np.min)):
        g = f(t.to("mps"), dim=ax).cpu().numpy()
        xv = ftz(t.float().numpy().astype(np.float64), dt)
        best = npf(xv, axis=ax, keepdims=True)
        first = np.argmax(xv == best, axis=ax)
        checked += first.size
        viol += int((g != first).sum())
print(f"genuine-tie check: {viol} non-first indices out of {checked} reductions")
reproduced(bool(viol), observed=f"{viol} non-first indices out of {checked} reductions",
           expected="0: the first occurrence of the extremum (after flushing subnormals) every time")
