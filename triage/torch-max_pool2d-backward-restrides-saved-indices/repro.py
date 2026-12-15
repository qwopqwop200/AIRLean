"""MPS max_pool2d backward restrides the saved `indices` tensor in place.

pool2d_template (aten/src/ATen/native/mps/operations/Pooling.mm) treats its `indices`
argument as an empty output and calls empty_tensor_restride(Contiguous) on it when it is
channels-last. max_pool2d_with_indices_backward passes the *populated* indices saved by the
forward pass, so after any backward the user's / autograd's indices tensor keeps its data
but gets contiguous strides: its values are permuted.
Exit status (airlean/repro/contract.py): 1 if any of the three checks fails on MPS.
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
torch.manual_seed(0)
fails = 0
seen = []

# 1. indices returned to the user change after backward (channels_last input)
for dev in ["cpu", "mps"]:
    x = torch.randn(1, 3, 4, 4, device=dev).to(memory_format=torch.channels_last).requires_grad_()
    y, idx = F.max_pool2d(x, 2, return_indices=True)
    before, stride_before = idx.clone(), idx.stride()
    y.sum().backward()
    same = torch.equal(idx, before)
    print(f"[1] {dev}: indices unchanged by backward: {same}; strides {stride_before} -> {idx.stride()}")
    if dev == "mps":
        seen.append(f"[1] indices unchanged: {same}")
    if dev == "mps" and not same:
        fails += 1
        print("    channel 0 before:", before[0, 0].flatten().tolist(), " after:", idx[0, 0].flatten().tolist())

# 2. max_unpool2d with those indices after backward
res = {}
for dev in ["cpu", "mps"]:
    x = torch.randn(1, 3, 4, 4, generator=torch.Generator().manual_seed(1)).to(dev).to(memory_format=torch.channels_last).requires_grad_()
    y, idx = F.max_pool2d(x, 2, return_indices=True)
    y.sum().backward()
    res[dev] = F.max_unpool2d(y.detach(), idx, 2).cpu()
err = (res["cpu"] - res["mps"]).abs().max().item()
print(f"[2] max_unpool2d(y, idx) after backward: max |mps - cpu| = {err:.4f}")
seen.append(f"[2] max |mps - cpu| {err:.4f}")
fails += err > 0

# 3. double backward of max_pool1d on a (N, L, C) -> (N, C, L) transposed input
res = {}
for dev in ["cpu", "mps"]:
    g = torch.Generator().manual_seed(2)
    x = torch.randn(2, 8, 3, generator=g).to(dev).transpose(1, 2).requires_grad_()  # (N, C, L), not contiguous
    v = torch.randn(2, 3, 3, generator=g).to(dev).requires_grad_()
    w = torch.randn(2, 3, 8, generator=g).to(dev)
    gx, = torch.autograd.grad(F.max_pool1d(x, 3, 2), x, v, create_graph=True)
    dv, = torch.autograd.grad((gx * w).sum(), v)
    res[dev] = dv.cpu()
err = (res["cpu"] - res["mps"]).abs().max().item()
print(f"[3] double backward d<grad_x, w>/dv: max |mps - cpu| = {err:.4f} (values are O(1))")
print("    cpu:", [round(t, 4) for t in res["cpu"][0, 0].tolist()], " mps:", [round(t, 4) for t in res["mps"][0, 0].tolist()])
fails += err > 1e-5
seen.append(f"[3] max |mps - cpu| {err:.4f}")

reproduced(fails > 0, observed=f"{fails} of 3 checks fail on MPS: " + "; ".join(seen),
           expected="indices unchanged by backward; [2] 0 and [3] <= 1e-5 difference from CPU")
