#!/usr/bin/env python3
"""mlx-lm's fused KL / JS divergence Metal kernels (mlx_lm/tuner/losses.py) race on threadgroup memory.

Each kernel reduces the row maxima through `shared`, reads them back after a barrier, then writes
the row sums into the same `shared` slots with no barrier in between: a SIMD group that runs ahead
overwrites a maximum another SIMD group has not read yet (write-after-read race). That group then
rescales its partial sum against a wrong maximum and the row's loss is wrong. The same pattern is
in kl_forward, kl_backward, js_forward and js_backward. `kl_div_loss` is the distillation loss of
mlx-lm's DWQ and dynamic quantization (`mlx_lm/quant/dwq.py`, `dynamic_quant.py`).

Reference: the same divergence with mlx ops on the CPU stream. Control: the same kernel source
with one `threadgroup_barrier(mem_threadgroup)` after the maxima are read is right.

Exit status (airlean/repro/contract.py): 1 = kl_div_loss gives wrong rows on the GPU while the
patched kernel does not; 0 = not reproduced; 2 = cannot run.
"""
import inspect
import pathlib
import sys

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[2]))
try:
    from airlean.repro.contract import need, reproduced
except ImportError as e:   # not run from an AIRLean checkout: exit 2, never 1
    print(f"CANNOT RUN: {e}", flush=True)
    sys.exit(2)

mx = need("mlx.core")
mlx_lm = need("mlx_lm")
from mlx_lm.tuner import losses  # noqa: E402

print(f"mlx {mx.__version__}, mlx-lm {mlx_lm.__version__}")
mx.random.seed(0)
V, rows, runs = 4096, 4096, 10
q = mx.random.normal((rows, V)) * 3
p = mx.random.normal((rows, V)) * 3
with mx.stream(mx.cpu):
    lq = q - mx.logsumexp(q, -1, keepdims=True)
    lp = p - mx.logsumexp(p, -1, keepdims=True)
    ref = (mx.exp(lp) * (lp - lq)).sum(-1)     # KL(p || q) per row, what kl_div_loss computes
    mx.eval(ref)

src = inspect.getsource(losses._make_kl_forward_kernel).split('source = """')[1].split('"""')[0]
anchor = "max_p = shared[simd_lane_id * 2 + 1];\n"
if anchor not in src:
    print("CANNOT RUN: this mlx-lm's kl_forward source differs (fixed upstream?)", flush=True)
    sys.exit(2)
fixed = mx.fast.metal_kernel(
    name="kl_forward_barrier", input_names=["logits_q", "logits_p"], output_names=["out"],
    source=src.replace(anchor, anchor + "        threadgroup_barrier(mem_flags::mem_threadgroup);\n", 1),
    ensure_row_contiguous=True)


def wrong_rows(out):
    return int(((mx.abs(out - ref) / mx.abs(ref)) > 1e-3).sum().item())


bad, worst, bad_fixed = 0, 0.0, 0
for _ in range(runs):
    out = losses.kl_div_loss(q, p)
    bad += wrong_rows(out)
    worst = max(worst, (mx.abs(out - ref) / mx.abs(ref)).max().item())
    out = fixed(inputs=[q, p], output_shapes=[(rows,)], output_dtypes=[mx.float32],
                template=[("T", mx.float32), ("V", V)], grid=(1024, rows, 1),
                threadgroup=(1024, 1, 1))[0]
    bad_fixed += wrong_rows(out)
print(f"kl_div_loss: {bad} wrong rows of {rows * runs} (worst relative error {worst:.3g}); "
      f"with the barrier: {bad_fixed}")
reproduced(bad > 0 and bad_fixed == 0,
           observed=f"{bad} wrong rows (relative error up to {worst:.3g}); patched kernel {bad_fixed}",
           expected="every row equal to the CPU reference (relative error < 1e-3)")
