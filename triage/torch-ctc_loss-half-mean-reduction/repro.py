"""F.ctc_loss on MPS with float16/bfloat16 log_probs: reduction='none'/'sum' work,
reduction='mean' (the default) raises because LossCTC.cpp builds the target-length divisor
with at::tensor(int64 vector, options) using the half/bfloat16 dtype of the loss.
Exit status: airlean/repro/contract.py."""
import pathlib, sys
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[2]))
try:
    from airlean.repro.contract import cannot_run, need, reproduced
except ImportError as e:   # not run from an AIRLean checkout: exit 2, never 1
    print(f"CANNOT RUN: {e}", flush=True)
    sys.exit(2)

torch = need("torch")
import torch.nn.functional as F

print("torch", torch.__version__)
g = torch.Generator().manual_seed(0)
T, N, C, S = 12, 3, 6, 4
lp32 = torch.randn(T, N, C, generator=g).log_softmax(2)
tgt = torch.randint(1, C, (N, S), generator=g)
il = torch.tensor([12, 10, 9]); tl = torch.tensor([4, 3, 2])
fails = 0
errors, skipped = [], []
for dt in [torch.float16, torch.bfloat16, torch.float32]:
    # CPU has no half/bfloat16 ctc kernel: reference = CPU float32 on the dt-rounded log_probs
    ref = {r: F.ctc_loss(lp32.to(dt).float(), tgt, il, tl, reduction=r) for r in ["none", "sum", "mean"]}
    for red in ["none", "sum", "mean"]:
        lp = lp32.to(dt).to("mps").requires_grad_()
        try:
            loss = F.ctc_loss(lp, tgt.to("mps"), il.to("mps"), tl.to("mps"), reduction=red)
            loss.sum().backward()
            err = (loss.detach().float().cpu() - ref[red]).abs().max().item()
            print(f"{str(dt):15s} {red:5s} OK   loss max |mps - cpu f32| = {err:.3g} (loss scale {ref[red].abs().max().item():.3g})")
        except Exception as e:
            if "not currently implemented for the MPS device" in str(e):
                print(f"{str(dt):15s} {red:5s} op aten::_ctc_loss not implemented on MPS in this version")
                skipped.append(f"{dt} {red}")
                continue
            fails += 1
            errors.append(f"{dt} {red}: {type(e).__name__}: {str(e).splitlines()[0]}")
            print(f"{str(dt):15s} {red:5s} EXC  {type(e).__name__}: {str(e).splitlines()[0]}")
if not fails and skipped:
    cannot_run(f"aten::_ctc_loss is not implemented on MPS here ({', '.join(skipped)})")
reproduced(bool(fails), observed="; ".join(errors) or "no exception",
           expected="a loss for every dtype and reduction, no exception")
