"""MLX logsumexp on rows that contain NaN together with +-inf: both backends drop the NaN in some
orders (the running max uses `(m < x) ? x : m`, which never selects NaN, and the result is then
`isinf(max) ? max : ...`). numpy / SciPy / PyTorch / JAX return NaN for every row containing NaN.
This records the behaviour; it is not a Metal-specific bug (the CPU backend does the same
for [inf, nan] and even returns -inf for [-inf, nan]).
Exit status (airlean/repro/contract.py): 1 if the GPU returns a non-NaN result for a row with NaN
(the convention is still there), 0 if every such row gives NaN."""
import pathlib, sys
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[2]))
try:
    from airlean.repro.contract import need, reproduced
except ImportError as e:   # not run from an AIRLean checkout: exit 2, never 1
    print(f"CANNOT RUN: {e}", flush=True)
    sys.exit(2)

mx = need("mlx.core")
import numpy as np

nan, inf = float("nan"), float("inf")
cases = {"[nan, 1]": [nan, 1.0], "[inf, nan]": [inf, nan], "[nan, inf]": [nan, inf],
         "[-inf, nan]": [-inf, nan], "[nan]*127 + [inf]": [nan] * 127 + [inf],
         "[inf] + [1]*1000 + [nan]": [inf] + [1.0] * 1000 + [nan], "[inf, -inf]": [inf, -inf]}
print("mlx", mx.__version__)
dropped = []
for dt in (mx.float32, mx.float16):
    for name, v in cases.items():
        out = {}
        for dev in ("gpu", "cpu"):
            with mx.stream(getattr(mx, dev)):
                out[dev] = np.array(mx.logsumexp(mx.array(v, dtype=dt)).astype(mx.float32)).item()
        with np.errstate(all="ignore"):
            ref = np.logaddexp.reduce(np.array(v))
        print(f"{str(dt):17s} {name:26s} numpy={ref!s:5}  gpu={out['gpu']!s:5}  cpu={out['cpu']!s:5}")
        if np.isnan(ref) and not np.isnan(out["gpu"]):
            dropped.append(f"{dt} {name}: gpu={out['gpu']}")
reproduced(bool(dropped), observed=f"{len(dropped)} rows with NaN give a non-NaN result on the GPU; first: "
                                  f"{dropped[0] if dropped else '-'}",
           expected="NaN for every row that contains NaN (numpy)")
