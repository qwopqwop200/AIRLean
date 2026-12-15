# MLX logsumexp: rows with NaN and ±inf return ±inf instead of NaN

**Classification: CONVENTION.** This is not a Metal bug and is not promoted.

The behaviour comes from MLX's algorithm and the CPU backend shares it. It is not a Metal kernel defect. It is a library-wide NaN-propagation choice that is not documented and is inconsistent: MLX's own `mx.max` propagates NaN, while `logsumexp` drops it.

At most this deserves a low-priority, backend-independent issue ("logsumexp drops NaN when the row also has ±inf; numpy, SciPy, PyTorch and JAX return NaN"). Even then, it is not a Metal finding.

## Findings covered

- `mlx-logsumexp-float16-special-de55fef1` (confirmed): f16[128] containing 1 +inf and 2 NaN. GPU returns inf, CPU returns NaN.
- `mlx-logsumexp-float32-special-8d7526c1` (confirmed): f32[513] containing 3 +inf, 3 -inf and 4 NaN. GPU returns inf, CPU returns NaN.
- `mlx-logsumexp-bfloat16-special-59525a5e` (suspect, run 0325b): the fuzzer already found the same behaviour on the CPU.

## Behaviour (`repro.py`; `output_mlx0325.txt`, `output_mlx0324.txt`, identical on 0.32.5 and 0.32.4)

| Input | numpy | MLX GPU | MLX CPU |
|---|---|---|---|
| [nan, 1] | nan | nan | nan |
| [inf, nan] or [nan, inf] | nan | **inf** | **inf** |
| [-inf, nan] | nan | nan | **-inf** |
| [nan]*127 + [inf] | nan | **inf** | nan |
| [inf] + [1]*1000 + [nan] | nan | **inf** | **inf** |

PyTorch 2.15 returns NaN on both CPU and MPS for [inf, nan], [-inf, nan] and [nan, inf].

**GPU kernel** (`mlx/backend/metal/kernels/logsumexp.h`, identical in v0.32.5 and main):
- The running maximum is `maxval = (maxval < x) ? x : maxval` and then `simd_max`. Neither ever selects NaN.
- The result is `isinf(maxval) ? maxval : log(normalizer) + maxval`.
- So a row with +inf returns +inf whatever its NaNs. Without ±inf, `exp(nan - max)` makes the sum NaN, and NaN propagates.

**CPU backend:** it drops NaN for some orders too ([inf, nan] → inf; [-inf, nan] → -inf). Whether GPU and CPU agree depends on where the NaN sits relative to the inf and on the reduction order. The two confirmed findings are inputs where the CPU happened to keep the NaN.

## Why the fuzzer promoted it

`lse_ref` in `airlean/fuzz/ops_reduce.py` forces NaN for every row containing NaN. That is numpy's semantics, which MLX does not document. Condition 3 ("CPU backend passes") held only by accident of order: the same rule class fails on the CPU for [inf, nan]. A per-input CPU check cannot catch a convention that depends on position.

## Proposed fuzzer fix

In `airlean/fuzz/ops_reduce.py::lse_ref`, for `lib == "mlx"` only, change the expected value for rows that contain NaN **and** ±inf:
- Mark them as an accepted-alternatives value, `{'any_of': [nan, +inf, -inf]}`, using the same mechanism as the SDPA fully-masked-row conventions.
- Or classify them as `kind='semantics'` (soft, never CONFIRMED).

Rows with NaN and no inf must stay strict (NaN expected). Both backends propagate NaN there, and losing that would be a real bug.

Optionally, add a once-per-op "convention probe": evaluate [inf, nan], [nan, inf] and [-inf, nan] on the CPU backend. If the CPU drops NaN in any of them, treat NaN-with-inf rows as convention.
