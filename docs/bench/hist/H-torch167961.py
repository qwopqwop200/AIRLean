# https://github.com/pytorch/pytorch/pull/167961 : repeat_interleave with repeats that are a non-prefix slice (storage offset) on MPS must match CPU (PR's test_repeat_interleave_offset; crashed before the fix)
import sys

import torch

bad = []
try:
    counts = torch.tensor([0, 1, 0], device="mps")
    data = torch.arange(2, device="mps")
    out_mps = data.repeat_interleave(counts[1:], dim=0).cpu()
    out_cpu = data.cpu().repeat_interleave(counts.cpu()[1:], dim=0)
    if not torch.equal(out_mps, out_cpu):
        bad.append(f"counts[1:]: mps={out_mps.tolist()} cpu={out_cpu.tolist()}")
    torch.manual_seed(0)
    reps = torch.randint(0, 4, (40,))
    for off in (1, 5, 13):
        r_mps = reps.to("mps")[off:off + 20]
        o_mps = torch.repeat_interleave(r_mps).cpu()
        o_cpu = torch.repeat_interleave(reps[off:off + 20])
        if not torch.equal(o_mps, o_cpu):
            bad.append(f"offset {off}: mps={o_mps.tolist()[:8]}... cpu={o_cpu.tolist()[:8]}...")
except Exception as e:
    print(f"BUG: exception {type(e).__name__}: {(str(e).strip().splitlines() or [''])[0][:200]}")
    sys.exit(1)
if bad:
    print("BUG: repeat_interleave with sliced repeats wrong: " + "; ".join(bad[:2]))
    sys.exit(1)
print("OK: repeat_interleave with sliced repeats matches CPU")
