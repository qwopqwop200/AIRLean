# mlx-lm Mamba2 decode kernel drops state elements when the state size is not a multiple of 32

- Library: mlx-lm 0.32.2 (latest release) with MLX 0.32.5; also on mlx-lm main ba37bdb7
  (2026-12-11), where the kernel moved to `mlx_lm/kernels/ssm.py` and the dispatch to
  `mlx_lm/layers/recurrent.py`, unchanged.
- Machine: Apple Silicon Mac (M-series), macOS 27.2.
- Kernel: `custom_kernel_ssm_kernel_*` (`mx.fast.metal_kernel`, `mlx_lm/models/ssm.py`
  `make_ssm_kernel`), used by `ssm_update` for every single-token decode step on the GPU
  (mamba2, nemotron_h, falcon_h1, granitemoehybrid, plamo2).

## Bug

Each SIMD group of 32 lanes handles one (head, value row) and each lane takes
`n_per_t = Ds / 32` state elements (integer division). Nothing checks Ds. For Ds % 32 != 0 the last
Ds % 32 elements of every row are neither read nor written: the output misses their
contribution and `state_out` keeps the new buffer's old contents (uninitialised). Ds < 32 drops
the whole state. `gated_delta_update` in the same package guards this pattern (`Dk % 32 != 0`
-> ops fallback); `ssm_update` does not.

Reachable with real checkpoints: yujiepan/mamba2-tiny-random (state_size 8, 473 downloads),
onnx-internal-testing/tiny-random-NemotronHForCausalLM (ssm_state_size 16). Production models
checked (Falcon-H1-Tiny 64, granite-4.0-h 128, plamo-2 64) are multiples of 32.

## Expected vs observed

Reference: `ssm_attn` (mlx-lm's own ops path, used for prefill and on the CPU) on the CPU stream.
- Ds = 64 (control): max error 3.8e-6.
- Ds = 16: output error 20.3, state error 16.4 (state never written).
- Ds = 48: output error 8.3, state error 7.5.

`python repro.py` exits 1 (reproduced) on both runs (2026-12-14, runs 2 of 2).

## Status upstream

Already known: open PR ml-explore/mlx-lm#2172 (2026-12-12, "Fix `ssm_update_kernel` when state
size isn't a multiple of 32", strided loop over Ds), not merged. Nothing new to report; track the PR.

## How found

Batch C of the mlx-lm hunt (custom `mx.fast.metal_kernel` models): a differential test of each
custom kernel against mlx-lm's ops path over odd shapes, after reading the kernel's `n_per_t`.
`airlean check` on a mamba2 model with state size 48 was clean at first: the unwritten
`state_out` bytes hold an earlier array's data, which the reader's snapshot shows as ordinary
bytes, and the next decode step reads only the elements the kernel wrote. The `unwritten-read`
check (airlean/hazard/unwritten.py, preview) now reports it, DEFINITE with `--preview`: on
`repro.py` (Ds = 48; Ds = 16, where the kernel writes nothing to `state_out`, is SUSPECT) and on
a two-turn chat with a random mamba2 model (state size 48), whose second prefill reads the
cached state through mlx-lm's ops path.
