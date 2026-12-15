# MLX gather_qmm with sorted_indices=True drops the broadcast of x on the GPU

Classification: found by AIRLean; public upstream through ml-explore/mlx#5107 (BUGS.md N80), **wrong output** (rows of the result never written). Medium-low
severity: the documented broadcasting of `x` against `rhs_indices` with `lhs_indices` omitted,
combined with `sorted_indices=True`. mlx-lm's `SwitchGLU` gathers x row by row before the sorted
call (`_gather_sort`), so it does not take this path.

Versions: MLX 0.32.5 (latest release, PyPI wheel) and main b38ebf4 (built from source); upstream
main afac18f (2026-12-12) still passes `x.size() / K` (quantized.cpp, both `gather_qmm_rhs` call
sites: GatherQMM and the bfloat16 GatherQQMM path). Apple M4 Pro, macOS 27.2.

## Symptom

`mx.gather_qmm(x, wq, scales, biases, rhs_indices=ri, transpose=True, mode=m,
sorted_indices=True)` with x of shape (8, 1, K) and sorted `ri` of shape (8, 1): the output has
shape (8, 8, 1, N) (out[i, j] = x[j] @ w[ri[i]].T), but on the GPU only out[0] is computed; out[1:]
holds the previous contents of the allocated buffer (zeros in a fresh process; stale values or NaN
otherwise). Every mode (affine, mxfp4, nvfp4) and dtype. `sorted_indices=False` and the CPU stream
are right (`output_mlx0325.txt`: max error 43-62 vs 0.017 for the control).

The garbage depends on the allocator: running the `sorted_indices=False` call first on the same
inputs leaves a freed buffer with the right values, which the sorted call then reuses, and the
output looks right. The repro runs the sorted call first.

## Root cause

`mlx/backend/metal/quantized.cpp`, `GatherQMM::eval_gpu`:

```cpp
  if (M == 1 && B >= 16 && right_sorted_ == true && B / E >= 4) {
    gather_qmm_rhs(x, w, scales, biases, global_scale, rhs_indices, out, transpose_,
                   group_size_, bits_, x.size() / K, N, K, d, s, mode);
```

`B = out.size() / M / N` is the broadcast batch (64 here) but `x.size() / K` (8) is passed as the
number of rows, and the kernel walks x row by row with `rhs_indices`. The unquantized counterpart
`gather_mm_rhs` (matmul.cpp) first broadcasts `a` against the indices and copies it ("Broadcast a
with indices ... as if applying the lhs_indices"). Fix: broadcast and copy x the same way (or skip
the sorted path when x's batch is broadcast).

## How it was found

`airlean fuzz --lib mlx --ops fp_gather_qmm` after this pass extended the generator with a
"bcast" kind (lhs_indices omitted, x broadcast against sorted (T, 1) rhs_indices): CONFIRMED
in the first 3-minute run (205 + 569 hits; NaN and 3.4e38 garbage rows). The affine `gather_qmm` fuzz op added
in the same pass found it too (4 CONFIRMED in 4 minutes, every one a broadcast-x case, also
with transpose=False). An earlier hand sweep
found the same shape while testing the nvfp4 qmm_t lead.

## Repro

`python repro.py`: exit 1 = reproduced. 0.32.5: two runs, exit 1 both; main b38ebf4: exit 1.

## Upstream status

No issue. PR ml-explore/mlx#5107 ("Fix Metal gather_qmm_rhs broadcasted M and fp_quantized
load_safe column bounds", opened by an outside contributor) proposed passing B; it was closed by a
maintainer on 2026-12-10 without a comment and without merging.
