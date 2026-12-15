# PyTorch MPS: `hardtanh` / `relu6` backward passes the gradient at the clamp boundaries

Classification: NEW for the 2.15 release line (wrong gradients, silent); fixed on main as a side
effect of a performance PR that has no issue and does not describe the behaviour change (the same
situation as N33).

Versions: PyTorch 2.9.1 and **2.15.0 (latest release)**: wrong. Nightly 2.17.0.dev20261209:
correct. Apple M4 Pro, macOS 27.2. Outputs: `output_torch215.txt` (run twice, identical),
`output_torch291.txt`, `output_torchnightly.txt`.

## Symptom

`hardtanh_backward` on MPS returns `grad` where the CPU (and CUDA) return 0: at `x == min_val`
and at `x == max_val`. Every op that differentiates through `hardtanh_backward` is affected:
`F.hardtanh` / `nn.Hardtanh`, `F.relu6` / `nn.ReLU6` (also at x = -0.0), in float32, float16 and
bfloat16:

    x = [-1.0, -0.0, 0.0, 0.5, 1.0, 6.0, 7.0]
    relu6:          cpu grad [0, 0, 0, 1, 1, 0, 0]
                    mps grad [0, 1, 1, 1, 1, 1, 0]      (x = -0.0, 0.0, 6.0)
    hardtanh(-1,1): cpu grad [0, 1, 1, 1, 0, 0, 0]
                    mps grad [1, 1, 1, 1, 1, 0, 0]      (x = -1.0, 1.0)

The forward is correct. Exact boundary values are not rare for `relu6`: an input that is exactly
0 (after a ReLU, zero padding, masked or sparse features) lets the gradient through on MPS. In the
repro, `relu6(relu(x)) @ w` with 13 exact zeros among 32 inputs gives 13 wrong input-gradient
entries (max error 2.96) on 2.15; nightly matches the CPU.

## Root cause

v2.15.0 `aten/src/ATen/native/mps/operations/Activation.mm` `hardtanh_backward_out_mps` (lines
315-370, MPSGraph) builds the mask from strict comparisons:

    greaterThanMaxPredicateTensor = x >  max   -> 0 else 1
    lesserThanMinPredicateTensor  = x <  min   -> 0 else 1
    grad_input = mask_max * mask_min * grad_output

so `x == max` and `x == min` keep the gradient. CPU (v2.15.0 `cpu/Activation.cpp:706`) and
CUDA (v2.15.0 `cuda/ActivationHardtanhKernel.cu:37`) use `x <= min || x >= max ? 0 : grad`.

On main, commit 7ed5a45a06 "[MPS] Migrate hardtanh_backward to Metal" (PR #200791, 2026-10-14,
closes #200790, a performance-only description) replaced the MPSGraph code with a Metal functor
(`kernels/ActivationKernel.metal` `hardtanh_backward_functor`, main lines 181-191,
`self <= min_val || self >= max_val ? 0 : grad_output`) that uses the CPU convention, which
fixes it; it is not on `release/2.15`.

## Severity

Low-medium: silent gradient differences between MPS and CPU/CUDA for ReLU6/Hardtanh networks
(MobileNet-style models) whenever activations hit the boundaries exactly.

## How it was found

New activation-backward sweep (every `F.*` activation with parameters, float32/float16/bfloat16,
contiguous/transposed/strided, MPS autograd vs CPU float64 autograd from the same rounded inputs,
a scratch script, not kept): `relu6` and `hardtanh` were the
only mismatches beyond rounding on 2.15.0, besides a bfloat16 `threshold` difference that MPS
shares with CUDA (both round the threshold scalar to bfloat16; only the CPU compares in float), so
that one is not an MPS bug. Upstream (read-only search, 2026-12-10): no issue about the boundary
gradient on MPS; #200790 / #200791 are the migration that fixed it.
