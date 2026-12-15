# https://github.com/pytorch/pytorch/pull/183893 : layer_norm backward on MPS with a frozen input (no input grad) must still compute weight/bias grads like CPU (PR's test_layer_norm_backward_no_input_grad)
import sys

import torch

torch.manual_seed(0)
try:
    x = torch.randn(2, 4)

    def grads(device):
        w = torch.ones(4, device=device, requires_grad=True)
        b = torch.zeros(4, device=device, requires_grad=True)
        torch.nn.functional.layer_norm(x.to(device), (4,), w, b).sum().backward()
        return w.grad, b.grad

    cpu_w, cpu_b = grads("cpu")
    mps_w, mps_b = grads("mps")
    mps_w = None if mps_w is None else mps_w.cpu()
    mps_b = None if mps_b is None else mps_b.cpu()
except Exception as e:
    print(f"BUG: exception {type(e).__name__}: {(str(e).strip().splitlines() or [''])[0][:200]}")
    sys.exit(1)
ok = (mps_w is not None and mps_b is not None and torch.allclose(mps_w, cpu_w, rtol=1.3e-6, atol=1e-5)
      and torch.allclose(mps_b, cpu_b, rtol=1.3e-6, atol=1e-5))
if not ok:
    print(f"BUG: layer_norm weight/bias grads wrong: mps_w={mps_w if mps_w is None else mps_w.tolist()} "
          f"cpu_w={cpu_w.tolist()} mps_b={mps_b if mps_b is None else mps_b.tolist()} cpu_b={cpu_b.tolist()}")
    sys.exit(1)
print("OK: layer_norm weight/bias grads match CPU")
