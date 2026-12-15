# mlx-lm fused KL / JS divergence kernels: threadgroup-memory race gives wrong losses

- Library: mlx-lm 0.32.2 (latest release, 2026-10-16) with MLX 0.32.5.
- Machine: Apple Silicon Mac (M-series), macOS 27.2.
- Kernels: `kl_forward`, `kl_backward`, `js_forward`, `js_backward` (`mx.fast.metal_kernel`,
  `mlx_lm/tuner/losses.py`), behind `kl_div_loss` / `js_div_loss`; `kl_div_loss` is the
  distillation loss of DWQ (`mlx_lm/quant/dwq.py`) and dynamic quantization.

## Bug

The row maxima go through `shared` (write, barrier, read), then each SIMD group writes its row sum
into the same `shared` slots with no barrier after the read. A SIMD group that runs ahead overwrites
a maximum another SIMD group has not read yet; that group rescales its partial sum against the wrong
maximum and the row's loss is wrong. Nondeterministic.

## Expected vs observed

V = 4096, 4096 rows, logits N(0, 9), 10 runs; reference: the same KL with mlx ops on the CPU.
- `kl_div_loss` on the GPU: 7,018 and 10,141 wrong rows of 40,960 (relative error up to 0.43) in
  the two repro runs; consecutive runs differ from each other.
- Same kernel source with one `threadgroup_barrier(mem_threadgroup)` after the maxima are read: 0.

`python repro.py` exits 1 on both runs (2026-12-14).

## Status upstream

Already fixed on mlx-lm main: ml-explore/mlx-lm#2010 "Fix shared-memory race in KL and JS divergence
kernels" (merged 2026-10-29, commit bffc0839; it adds the barrier and turns the `mem_none` barrier
into `mem_threadgroup`), after the 0.32.2 release; issue #1700 reported the DWQ overflow it caused.
Not released yet. Nothing to report; a true positive of AIRLean on the latest release.

## How found

`airlean check -- python d/losses_direct.py` (kl/js forward and backward at V 333, 4101, 8192):
12 DEFINITE `race` findings, one per kernel and shape, "write at line 152 vs read at line 128, same
threadgroup, no barrier in between" (`losses.py:105` write of the sums vs the read of the maxima).
