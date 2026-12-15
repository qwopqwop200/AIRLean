"""tinygrad on Metal: bfloat16 floor / ceil / round / % / // fail to compile.

    python repro.py            # Device.DEFAULT must be METAL (Apple silicon)

Prints, per op, the result or the first line of the exception, and the CPU device's result.
Exit status (airlean/repro/contract.py): 1 if an op fails on METAL while trunc (control) works.
"""
import pathlib, sys
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[2]))
try:
    from airlean.repro.contract import cannot_run, need, reproduced
except ImportError as e:   # not run from an AIRLean checkout: exit 2, never 1
    print(f"CANNOT RUN: {e}", flush=True)
    sys.exit(2)

tinygrad = need("tinygrad")
import numpy as np
from tinygrad import Tensor, dtypes, Device

try:
    from importlib.metadata import version
    ver = version("tinygrad")
except Exception:  # noqa: BLE001
    ver = "?"
print("tinygrad", ver, "from", tinygrad.__file__, "| default device", Device.DEFAULT)
if Device.DEFAULT != "METAL":
    cannot_run(f"tinygrad's default device is {Device.DEFAULT}, not METAL")

vals = np.array([1.5, -2.5, 3.7, 100.0, -0.3], np.float32)
den = np.array([0.5, 2.0, -1.5, 7.0, 3.0], np.float32)
OPS = {
    "floor": lambda x, y: x.floor(),
    "ceil": lambda x, y: x.ceil(),
    "round": lambda x, y: x.round(),
    "x % y": lambda x, y: x % y,
    "x // y": lambda x, y: x // y,
    "trunc (control)": lambda x, y: x.trunc(),
}
failed = 0
first = None
for name, f in OPS.items():
    res = {}
    for dev in ("METAL", "CPU"):
        x = Tensor(vals, device=dev).cast(dtypes.bfloat16)
        y = Tensor(den, device=dev).cast(dtypes.bfloat16)
        try:
            res[dev] = f(x, y).cast(dtypes.float32).numpy().tolist()
        except Exception as e:  # noqa: BLE001
            res[dev] = f"{type(e).__name__}: {str(e).splitlines()[0]}"
            failed += dev == "METAL"
            if dev == "METAL" and first is None:
                first = f"{name}: {res[dev]}"
    print(f"{name:16s} METAL: {res['METAL']}\n{'':16s} CPU:   {res['CPU']}")
if isinstance(res["METAL"], str):      # the last op is trunc, the control
    cannot_run(f"the control op fails on METAL too: {res['METAL']}")
reproduced(failed > 0, observed=f"{failed} of 5 bfloat16 ops fail on METAL; first: {first or '-'}",
           expected="every op returns the CPU device's values")
