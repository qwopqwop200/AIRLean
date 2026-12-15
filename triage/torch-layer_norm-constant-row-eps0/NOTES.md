# torch layer_norm float32: finite output where the reference is NaN (constant rows, eps = 0)

**Classification: FALSE POSITIVE** (fuzzer: it requires NaN for an ill-posed 0/0).

Finding: `torch-layer_norm-float32-special-78bfb2f9` (torch 2.15.0, CONFIRMED). x is (2, 4097),
w is (4097,), no bias, **eps = 0**.

## Facts

- The inputs contain **no inf or NaN**. The task description assumed rows with inf, which is not
  the case. Each row is constant: 4097 copies of -299.6935 and of -300.1759. The exact result
  is (x - mean)/sqrt(0 + 0) = 0/0 = NaN.
- MPS 2.15 computes the row mean in float32. For many constants the rounded mean is one ulp off
  the constant (float32 sum/n of 4097 copies of -300.1759 gives +3.05e-5). So x - mean = ±ulp,
  var = ulp², and the output is exactly ±w. Row 0 (-299.69) happens to round exactly and gives
  NaN; row 1 gives ±w. That is the reported "0.536" (= w[0]).
- On 2.9.1 the MPS kernel computes the variance differently. For the same rows it returns ±inf
  (ulp/0) or small finite values. That is also a valid float32 evaluation of 0/0.
- The well-posed case, eps = 1e-5, is correct everywhere: max|y| <= 0.072 against a
  mean-rounding limit of 0.21, for all constants and lengths 7 to 100000, on both versions.
  `repro.py` exits 0 on both.

## Fuzzer fix

`airlean/fuzz/ops_nn.py`. `ln_bound` already says "var+eps == 0 ... anything goes" and sets the
bound to inf, but `tolerance._ratios` treats NaN-vs-number as a *special* mismatch whatever the
bound is. Only the `loose` mask suppresses specials. So extend `norm_loose` (used by
`layer_norm` and `rms_norm`) with the rows whose exact variance plus eps is zero. The variance
is computed in float64 over the finite inputs:
`var = np.var(np.where(np.isfinite(a), a, 0.0), axis=-1, keepdims=True)`;
`loose |= np.broadcast_to(var + c.params["eps"] <= 0, a.shape)`
(for rms_norm, the analogue is `mean(x²) + eps == 0`). The same pattern probably explains the
MLX finding `mlx-layer_norm-float32-special-d6a1f09a`, which is SUSPECT because CPU behaves the same.

Upstream: no issue found (`mps layer_norm eps=0`). None is expected, since this is not a defect.
