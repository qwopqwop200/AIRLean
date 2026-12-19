# https://github.com/pytorch/pytorch/pull/199132 : torch.compile'd bf16 argmax/argmin over 65536 elements on MPS must pick the extremum; Metal miscompiled the bf16 simdgroup combine (PR's test_argmax_bf16)
import sys

import torch

torch.manual_seed(0)
bad = []
try:
    for n in (65536, 131072):
        x = torch.randn(1, n, dtype=torch.bfloat16)
        xm = x.to("mps")
        for name, f, ext in (("argmax", lambda t: t.argmax(-1), x.max()), ("argmin", lambda t: t.argmin(-1), x.min())):
            torch._dynamo.reset()
            i = int(torch.compile(f)(xm).cpu()[0])
            i_cpu = int(f(x)[0])
            if not (0 <= i < n) or x[0, i] != ext or i != i_cpu:
                bad.append(f"{name} n={n}: compiled={i} cpu={i_cpu}")
except Exception as e:
    print(f"BUG: exception {type(e).__name__}: {(str(e).strip().splitlines() or [''])[0][:200]}")
    sys.exit(1)
if bad:
    print("BUG: compiled bf16 arg-reduction wrong: " + "; ".join(bad))
    sys.exit(1)
print("OK: compiled bf16 argmax/argmin match CPU")
