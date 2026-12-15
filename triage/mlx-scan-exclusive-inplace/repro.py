"""MLX Metal: exclusive scans (cumsum/cumprod/cummax/cummin/logcumsumexp with inclusive=False)
on a non-contiguous input (strided slice, flip, transpose, broadcast) are wrong once the scan axis
spans more than one block (threadgroup size x N_READS elements for the contiguous-axis kernel,
32 rows for the strided kernel). MLX copies a non-contiguous input into the output buffer and scans it in place;
the exclusive kernels shift every value by one position and overwrite the next block's input
before it is read. Upstream: ml-explore/mlx#4966 (merged 2026-11-27, after v0.32.5).

Exit status (airlean/repro/contract.py): 1 = GPU wrong while the CPU backend matches numpy."""
import pathlib, sys
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[2]))
try:
    from airlean.repro.contract import need, reproduced
except ImportError as e:   # not run from an AIRLean checkout: exit 2, never 1
    print(f"CANNOT RUN: {e}", flush=True)
    sys.exit(2)

mx = need("mlx.core")
import numpy as np

rng = np.random.default_rng(0)
a_np = rng.integers(-5, 6, (2, 10000)).astype(np.int32)
b_np = rng.integers(-5, 6, (68, 16)).astype(np.int32)
print("mlx", mx.__version__)
hit = False
first = None
for name, arr, axis in (("contig_scan (axis of 5000)", a_np, 1), ("strided_scan (34 rows)", b_np, 0)):
    x_np = arr[:, ::2] if axis == 1 else arr[::2]
    for reverse in (False, True):
        for inclusive in (False, True):
            x = mx.array(arr)[:, ::2] if axis == 1 else mx.array(arr)[::2]
            xr = np.flip(x_np, axis) if reverse else x_np
            exp = np.cumsum(xr, axis) - (0 if inclusive else xr)
            exp = np.flip(exp, axis) if reverse else exp
            res = {}
            for dev in ("gpu", "cpu"):
                with mx.stream(getattr(mx, dev)):
                    res[dev] = np.array(mx.cumsum(x, axis=axis, reverse=reverse, inclusive=inclusive))
            bg, bc = int((res["gpu"] != exp).sum()), int((res["cpu"] != exp).sum())
            # control: the same values as a contiguous array
            xc = mx.array(np.ascontiguousarray(x_np))
            bctl = int((np.array(mx.cumsum(xc, axis=axis, reverse=reverse, inclusive=inclusive)) != exp).sum())
            print(f"{name:27s} reverse={reverse!s:5} inclusive={inclusive!s:5}: wrong gpu {bg:5d}/{exp.size} "
                  f"cpu {bc}/{exp.size}  (contiguous copy on gpu: {bctl})")
            hit |= bool(bg and not bc)
            if bg and not bc and first is None:
                first = f"{name} reverse={reverse} inclusive={inclusive}: {bg}/{exp.size} wrong on gpu, cpu exact"
reproduced(hit, observed=first or "gpu matches numpy in every case",
           expected="cumsum equal to numpy on gpu and cpu")
