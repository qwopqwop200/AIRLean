# https://github.com/pytorch/pytorch/pull/174143 : orgqr (householder_product) on MPS for matrices with more elements than one threadgroup must match CPU (PR's test_householder_product_race)
import random
import sys

import torch

random.seed(0)
torch.manual_seed(0)
bad = []
try:
    m0 = 32  # sqrt(1024 = max threads per threadgroup on Apple GPUs), as in the PR test
    for rep in range(2):
        for m in range(m0, 5 * m0, m0):
            for num_batches in range(1, 11):
                A = torch.eye(m, m).repeat(num_batches, 1, 1)
                for i in range(num_batches):
                    j = random.randint(0, m - 1)
                    k = j
                    while k == j:
                        k = random.randint(0, m - 1)
                    A[i, j, k] = 1
                tau = torch.randn(num_batches, m)
                r_cpu = torch.orgqr(A, tau)
                r_mps = torch.orgqr(A.to("mps"), tau.to("mps")).cpu()
                if not torch.allclose(r_mps, r_cpu, rtol=1.3e-6, atol=1e-5):
                    bad.append(f"m={m} batches={num_batches} max|err|={float((r_mps - r_cpu).abs().max()):.3g}")
except Exception as e:
    print(f"BUG: exception {type(e).__name__}: {(str(e).strip().splitlines() or [''])[0][:200]}")
    sys.exit(1)
if bad:
    print(f"BUG: orgqr wrong on MPS in {len(bad)} cases, e.g. " + "; ".join(bad[:2]))
    sys.exit(1)
print("OK: orgqr matches CPU")
