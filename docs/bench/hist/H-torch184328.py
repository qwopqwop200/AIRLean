# https://github.com/pytorch/pytorch/pull/184328 : torch.compile'd BatchNorm2d training on MPS must give CPU's running stats; welford threadgroup reduce lacked a closing barrier (PR's test_batchnorm_train_running_stats)
import sys

import torch

torch.manual_seed(0)
xs = [torch.randn(16, 8, 4, 4) for _ in range(10)]


def run(device, compile_):
    torch.manual_seed(0)
    bn = torch.nn.BatchNorm2d(8).to(device).train()
    f = torch.compile(bn) if compile_ else bn
    for x in xs:
        f(x.to(device))
    return bn.running_mean.cpu(), bn.running_var.cpu()


try:
    m_ref, v_ref = run("cpu", False)
    m_mps, v_mps = run("mps", True)
except Exception as e:
    print(f"BUG: exception {type(e).__name__}: {(str(e).strip().splitlines() or [''])[0][:200]}")
    sys.exit(1)
if not (torch.allclose(m_mps, m_ref, rtol=1.3e-6, atol=1e-5) and torch.allclose(v_mps, v_ref, rtol=1.3e-6, atol=1e-5)):
    print(f"BUG: compiled BatchNorm2d running stats wrong: mean max|err|={float((m_mps - m_ref).abs().max()):.3g} "
          f"var max|err|={float((v_mps - v_ref).abs().max()):.3g}")
    sys.exit(1)
print("OK: compiled BatchNorm2d running stats match CPU")
