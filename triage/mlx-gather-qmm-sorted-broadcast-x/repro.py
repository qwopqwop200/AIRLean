#!/usr/bin/env python3
"""MLX gather_qmm(sorted_indices=True) ignores the broadcast of x against rhs_indices on the GPU.

With lhs_indices omitted, x's batch broadcasts against rhs_indices. `GatherQMM::eval_gpu`
(mlx/backend/metal/quantized.cpp) takes the sorted-rhs kernel (`gather_qmm_rhs`) when M == 1,
B >= 16, sorted_indices and B / E >= 4, and passes `x.size() / K` as the row count instead of the
broadcast batch B. Only the first x.size() / K output rows are written; the others keep whatever
the output buffer held (zeros, stale values, NaN). The CPU stream and sorted_indices=False are
correct. `gather_mm` (unquantized) broadcasts `a` before its sorted kernel (`gather_mm_rhs`).

Exit status (airlean/repro/contract.py): 1 = the GPU result with sorted_indices=True is wrong
(the control without sorted_indices is right); 0 = not reproduced; 2 = cannot run.
"""
import pathlib
import sys

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[2]))
try:
    from airlean.repro.contract import need, reproduced
except ImportError as e:   # not run from an AIRLean checkout: exit 2, never 1
    print(f"CANNOT RUN: {e}", flush=True)
    sys.exit(2)

mx = need("mlx.core")
import numpy as np  # noqa: E402

rng = np.random.default_rng(0)
E, N, K, T = 4, 64, 128, 8
print(f"mlx {mx.__version__}")
worst, control = {}, 0.0
for mode in ["affine", "mxfp4", "nvfp4"]:
    w = mx.array(rng.standard_normal((E, N, K)).astype(np.float32)).astype(mx.float16)
    q = mx.quantize(w, mode=mode)
    b = q[2] if mode == "affine" else None
    wd = np.array(mx.dequantize(q[0], q[1], b, mode=mode).astype(mx.float32), np.float64)
    x = mx.array(rng.standard_normal((T, 1, K)).astype(np.float32)).astype(mx.float16)
    ri = np.sort(rng.integers(0, E, T)).astype(np.uint32).reshape(T, 1)   # sorted, broadcasts to (T, T)
    xr = np.array(x.astype(mx.float32), np.float64)
    ref = np.einsum("jk,ink->ijn", xr[:, 0], wd[ri[:, 0]])[:, :, None, :]  # out[i, j] = x[j] @ w[ri[i]].T
    for srt in [True, False]:          # sorted first: a recycled buffer could otherwise hold right values
        y = mx.gather_qmm(x, q[0], q[1], b, rhs_indices=mx.array(ri), transpose=True, mode=mode,
                          sorted_indices=srt)
        y = np.array(y.astype(mx.float32))
        err = float(np.nanmax(np.abs(y - ref))) if not np.isnan(y).any() else float("inf")
        bad_rows = int((np.abs(y - ref).max(axis=(1, 2, 3)) > 0.1).sum())
        print(f"{mode:6s} out {y.shape} sorted_indices={srt}: max |gpu - ref| = {err:.4g}, "
              f"wrong output rows {bad_rows} of {T}")
        if srt:
            worst[mode] = err
        else:
            control = max(control, err)
bug = [m for m, e in worst.items() if e > 0.1]
reproduced(bool(bug) and control < 0.1,
           observed=f"sorted_indices=True wrong for {bug or 'no mode'}; control max error {control:.3g}",
           expected="sorted_indices=True equal to sorted_indices=False and the reference (error < 0.1)")
