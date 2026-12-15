# https://github.com/pytorch/pytorch/pull/199134 : torch.compile'd argmax/argmin on MPS of transposed and sliced (>1024 element) inputs must return CPU's logical index (PR's reproducer)
import sys

import torch

torch.manual_seed(0)
bad = []
try:
    x = torch.randn(64, 70)
    xm = x.to("mps")
    cases = (
        ("t().argmax", lambda t: t.t().argmax()),
        ("t().argmin", lambda t: t.t().argmin()),
        ("[:,50:].argmax", lambda t: t[:, 50:].argmax()),
        ("[:,50:].argmin", lambda t: t[:, 50:].argmin()),
    )
    for name, f in cases:
        torch._dynamo.reset()
        got = int(torch.compile(f)(xm).cpu())
        exp = int(f(x))
        if got != exp:
            bad.append(f"{name}: compiled={got} cpu={exp}")
except Exception as e:
    print(f"BUG: exception {type(e).__name__}: {(str(e).strip().splitlines() or [''])[0][:200]}")
    sys.exit(1)
if bad:
    print("BUG: compiled arg-reduction index wrong: " + "; ".join(bad))
    sys.exit(1)
print("OK: compiled argmax/argmin indices match CPU")
