# MLX: rms_norm / layer_norm with a reversed (negative-stride) weight or bias read ~16 GB past the buffer

Classification: KNOWN upstream, still unfixed. Reported as ml-explore/mlx#4605 ("Metal
RMSNorm::eval_gpu narrows stride to uint32_t", closed 2026-10-02 as not worth tracking, "proper
fixes would still be welcomed"); fix PR #4610 ("Fix Metal RMSNorm/LayerNorm with negative-stride
weights") closed unmerged the same day. The issue only describes the narrowing; this folder adds
the user-visible symptom (wrong outputs and gradients) and the shader-validation evidence of the
out-of-bounds load. Rediscovered unaided by the new `norm_w` probe (weight/bias views).

Versions: MLX 0.32.5 (latest release) and main at 14e9a56 (2026-12-09); identical outputs.
Apple M4 Pro, macOS 27.2.

## Symptom (`repro.py`, `output_mlx0325.txt`, `output_mlx_main_14e9a56.txt`)

`w = mx.array([1., 2., 3., 4.])[::-1]` (a view with stride -1):
`mx.fast.rms_norm(x, w, 1e-5)` on the GPU gives `[1.4606, 0, 0, 0]` per row instead of
`[1.4606, 2.1909, 2.1909, 1.4606]` (CPU, or GPU with `mx.contiguous(w)`); `layer_norm` with the
reversed weight or bias is wrong the same way, and so is the input gradient of `rms_norm` (error
0.37). `MTL_SHADER_VALIDATION=1`: "Invalid load in 'device' or 'constant' address space at offset
17179869192" in `rmsfloat32`, `layer_normfloat32` and `vjp_rmsfloat32_w`, on the 16-byte weight
buffer (`output_validation_mlx0325.txt`). On this machine the stray loads return 0; elsewhere
they could return other memory.

## Root cause

`mlx/backend/metal/normalization.cpp` lines 82, 186, 308-309, 441 (identical in 0.32.5 and main)
pass `uint32_t w_stride = w.strides()[0]` (and `b_stride`); -1 becomes 4294967295 and the kernels
index `w[w_stride * i]` (`rms_norm.metal` lines 32, 71, 77, 102; `layer_norm.metal` lines 70-71,
115, 120), i.e. 16 GB past the bound element for i = 1. Positive strides (e.g. `w[::2]`) and
broadcast weights (stride 0) are handled correctly. Fix: copy a weight/bias with a negative stride
(or pass a signed 64-bit stride), as PR #4610 did.

## Files

- `repro.py`; `output_mlx0325.txt`; `output_mlx_main_14e9a56.txt`;
  `output_validation_mlx0325.txt` (validation-layer lines, counted).
- Fuzzer: family `norm_w`, known-bug signature `mlx#4605`.
