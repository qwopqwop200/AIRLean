"""PyTorch MPS embedding_bag accepts index == num_weights and reads the row after the weight.

EmbeddingBag.metal checks `weight_idx > num_weights` instead of `>=`. Known upstream: fix PR
pytorch/pytorch#189973 was closed as stale without being merged; main still has `>`.
Exit status: airlean/repro/contract.py (1: an index >= num_weights is accepted).
"""
import pathlib, sys
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[2]))
try:
    from airlean.repro.contract import need, reproduced
except ImportError as e:   # not run from an AIRLean checkout: exit 2, never 1
    print(f"CANNOT RUN: {e}", flush=True)
    sys.exit(2)

torch = need("torch")
import torch.nn.functional as F

print("torch", torch.__version__)
storage = torch.full((38 * 8,), 1000.0, device="mps")
storage[: 37 * 8] = 0.0
w = storage[: 37 * 8].view(37, 8)          # all-zero weights; the memory after them holds 1000
off = torch.tensor([0], device="mps")
ok = True
seen = []
for bad in (37, 38):
    try:
        r = F.embedding_bag(torch.tensor([1, bad], device="mps"), w, off, mode="sum")
        torch.mps.synchronize()
        print(f"index {bad}: no error, out = {r[0, :4].cpu().tolist()}")
        seen.append(f"index {bad} of 37 rows: no error, out[:4] = {r[0, :4].cpu().tolist()}")
        ok = False
    except Exception as e:
        print(f"index {bad}: raises: {str(e)[:80]}")
        seen.append(f"index {bad}: raises")
try:
    F.embedding_bag(torch.tensor([1, 37]), w.cpu(), off.cpu(), mode="sum")
except Exception as e:
    print("cpu index 37: raises:", str(e)[:80])
reproduced(not ok, observed="; ".join(seen), expected="indices 37 and 38 (>= num_weights 37) raise, as on the CPU")
