# https://github.com/pytorch/pytorch/pull/189659 : adaptive max pooling on MPS with input sizes not divisible by the output size must match CPU (PR's reproducer and adaptive_max_pool OpInfo samples)
import sys

import torch
import torch.nn.functional as F

torch.manual_seed(0)
bad = []
try:
    x = torch.tensor([[[0, 0, 0, 0, 1, 0, 0.0]]])
    got = F.adaptive_max_pool1d(x.to("mps"), 4).cpu()
    exp = F.adaptive_max_pool1d(x, 4)
    if not torch.equal(got, exp):
        bad.append(f"1d reproducer: mps={got.flatten().tolist()} cpu={exp.flatten().tolist()}")
    for shape, osz, cl in (((2, 3, 7), 4, False), ((3, 4, 4), 1, False), ((2, 3, 7, 11), (4, 5), False),
                           ((2, 3, 4, 10), (8, 5), False), ((2, 3, 7, 7), (4, 5), True)):
        t = torch.randn(shape)
        tm = t.to("mps")
        if cl:
            t = t.contiguous(memory_format=torch.channels_last)
            tm = tm.contiguous(memory_format=torch.channels_last)
        f = F.adaptive_max_pool1d if len(shape) == 3 else F.adaptive_max_pool2d
        v_c, i_c = f(t, osz, return_indices=True)
        try:
            v_m, i_m = f(tm, osz, return_indices=True)
        except RuntimeError as e:
            bad.append(f"shape={shape} out={osz}: {type(e).__name__}: {(str(e).strip().splitlines() or [''])[0][:120]}")
            continue
        if not (torch.equal(v_m.cpu(), v_c) and torch.equal(i_m.cpu(), i_c)):
            bad.append(f"shape={shape} out={osz} channels_last={cl} max|err|={float((v_m.cpu() - v_c).abs().max()):.3g}")
except Exception as e:
    print(f"BUG: exception {type(e).__name__}: {(str(e).strip().splitlines() or [''])[0][:200]}")
    sys.exit(1)
if bad:
    print("BUG: adaptive max pool wrong: " + "; ".join(bad[:3]))
    sys.exit(1)
print("OK: adaptive max pool matches CPU")
