# MLX 0.32.5: `matmul` / `addmm` with a negative batch stride over two or more batch dims

Classification: **fixed on main, affects the latest release**. MLX 0.32.5 is wrong (silently);
main 14e9a56 is correct. The fix is ml-explore/mlx PR #5060, "Fix batch stride in gemm and
gather_mm", merged 2026-12-09 and not in a release yet. No separate issue is needed. Found by the
metamorphic layout oracle (`airlean fuzz --oracle metamorphic`, `flip2` layout, which reverses an
axis of an MLX operand: a negative stride).

Apple M4 Pro, macOS 27.2. Outputs: `output_mlx0325.txt`, `output_mlx_main_14e9a56.txt`.

## Symptom

On the GPU, results are wrong for some batches when an operand has a negative stride
(`x[::-1]`, `x[:, ::-1]`) in one of two or more batch dimensions:

- the matrix of a matrix-vector product (`gemv` / `gemv_t`, M = 1 or N = 1): wrong
  outputs, often whole batches of 0 (up to 254/520 elements, max error 48 with inputs in [-3, 3]);
- the bias `c` of `addmm` on the steel GEMM path (float32 and float16): up to 7040/16384
  elements wrong;
- `gather_mm` with `b` reversed along its expert (batch) axis: wrong even with one batch dim
  (the campaign case: 1980/3267 elements wrong, `b[::-1]` of shape (3, 64, 33)).

Plain matmul / addmm with one batch dimension (3-D operands) are correct. The CPU stream is correct.

## Root cause

0.32.5 `kernels/gemv.h` (lines 478-482, 571-578, 644-648, 737-744 of the installed headers) and
`steel/gemm/kernels/steel_gemm_fused.h` (line 86):

    C += elem_to_loc(tid.z, batch_shape, C_bstrides, params->batch_ndim);

`elem_to_loc` deduces its index type from `tid.z` (`uint`), so a negative batch stride wraps in
32-bit unsigned arithmetic. With a single batch dimension the host collapses the batch and uses
a 64-bit `batch_stride * tid.z` instead. On main, PR #5060 changed these call sites, and the masked
and gather variants, to `elem_to_loc<int64_t>`.

## Labelling

`airlean/fuzz/triage.py` KnownBug `mlx#5060` (`last_affected="0.32.5"`): matmul / addmm cases
where an operand has a negative stride in a batch dimension and there are at least two batch
dimensions; gather_mm with a negative batch stride (any number of batch dims).
