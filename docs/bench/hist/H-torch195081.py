# https://github.com/pytorch/pytorch/pull/195081 : scatter_add_/index_add_/index_put_(accumulate) into a bool view at a storage offset not a multiple of 4 on MPS must match CPU (PR's test_accumulate_misaligned_storage_offset)
import sys

import torch

bad = []
try:
    idx = torch.tensor([1, 3, 3, 6])
    for op in ("scatter_add_", "index_add_", "index_put_"):
        for dtype in (torch.bool, torch.uint8):
            for offset in (0, 1, 2, 3):
                src = torch.ones(idx.numel(), dtype=dtype)

                def run(dev):
                    base = torch.zeros(8 + offset, dtype=dtype, device=dev)
                    view = base.narrow(0, offset, 8)
                    index, values = idx.to(dev), src.to(dev)
                    if op == "index_put_":
                        view.index_put_((index,), values, accumulate=True)
                    else:
                        getattr(view, op)(0, index, values)
                    return base.cpu()

                got, exp = run("mps"), run("cpu")
                if not torch.equal(got, exp):
                    bad.append(f"{op} {dtype} offset={offset}: mps={got.int().tolist()} cpu={exp.int().tolist()}")
except Exception as e:
    print(f"BUG: exception {type(e).__name__}: {(str(e).strip().splitlines() or [''])[0][:200]}")
    sys.exit(1)
if bad:
    print(f"BUG: accumulate into misaligned view wrong in {len(bad)} cases, e.g. " + "; ".join(bad[:2]))
    sys.exit(1)
print("OK: accumulate into misaligned views matches CPU")
