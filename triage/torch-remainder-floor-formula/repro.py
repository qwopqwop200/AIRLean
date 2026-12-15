#!/usr/bin/env python3
"""torch.remainder (floating point) on MPS: fuzz findings torch-remainder-{float32-value-a96fb86e,
float32-value-027ecaa8, float16-special-dd101bde, float16-special-7ef03abd, float16-value-513c3f2b,
float16-value-bf412f70, bfloat16-value-57dd8524, bfloat16-value-b76e232b, bfloat16-special-e701d70f,
float32-special-768578f7, bfloat16-special-5b6940f2}.

Documented semantics: "Python's modulus operation"; the result has the sign of the divisor and
|result| < |divisor| (CPU and CUDA: fmod + sign correction).  torch 2.15.0's Metal kernel
(c10/metal/utils.h) computes x - y * floor_divide(x, y) in float32, which is NaN for infinite
divisors and loses everything for large quotients (|result| up to 1e31 for a divisor of 88.7).
Part B runs main's replacement (pytorch#200267: fmod + sign correction) as a custom Metal kernel
on the same inputs.  Exit status (airlean/repro/contract.py): 1 if the release reproduces the
wrong results."""
import math, pathlib, sys
from fractions import Fraction
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[2]))
try:
    from airlean.repro.contract import need, reproduced
except ImportError as e:   # not run from an AIRLean checkout: exit 2, never 1
    print(f"CANNOT RUN: {e}", flush=True)
    sys.exit(2)

torch = need("torch")
print("torch", torch.__version__)
CASES = [  # (dtype, x, y) -- the fuzz inputs
    ("float32", 0.08444693684577942, -3.4028234663852886e+38),
    ("float32", 1.2987004340302197e+38, 88.69999694824219),
    ("float16", 2.0, math.inf),
    ("float16", 65504.0, -math.inf),
    ("float16", -5096.0, 0.048431396484375),
    ("float16", -65504.0, -0.0015544891357421875),
    ("bfloat16", 3.3895313892515355e+38, -1.734375),
    ("bfloat16", 3.3895313892515355e+38, 7.71875),
    ("float32", 5.0, math.inf),
    ("float32", 1e10, 3.0),
]

def python_mod(x, y):
    """Python's float modulus, exact up to the final rounding (Fraction arithmetic)."""
    if math.isinf(y):
        return x if (x == 0 or (x > 0) == (y > 0)) else y
    q = math.floor(Fraction(x) / Fraction(y))
    return float(Fraction(x) - q * Fraction(y))

MAIN_SRC = """
#include <metal_stdlib>
using namespace metal;
// c10::metal::remainder (floating point) on pytorch main after #200267
kernel void rem_main(device const float* x [[buffer(0)]], device const float* y [[buffer(1)]],
                     device float* out [[buffer(2)]], uint i [[thread_position_in_grid]]) {
  float x_f = x[i], y_f = y[i];
  float mod = fmod(x_f, y_f);
  if (mod != 0 && (y_f < 0) != (mod < 0)) { mod += y_f; }
  out[i] = mod;
}
"""
lib = torch.mps.compile_shader(MAIN_SRC) if hasattr(torch.mps, "compile_shader") else None
bad = 0
fixed_ok = 0
first = None
for d, x, y in CASES:
    dt = getattr(torch, d)
    X, Y = torch.tensor([x], dtype=dt), torch.tensor([y], dtype=dt)
    xv, yv = X.item(), Y.item()
    exp = torch.tensor([python_mod(xv, yv)], dtype=dt).item()
    cpu = torch.remainder(X, Y).item()
    mps = torch.remainder(X.to("mps"), Y.to("mps")).cpu().item()
    main = float("nan")
    if lib is not None:
        o = torch.empty(1, device="mps")
        lib.rem_main(X.float().to("mps"), Y.float().to("mps"), o)
        main = torch.tensor([o.item()]).to(dt).item()   # the functor returns float, cast to T
    same = lambda a, b: (math.isnan(a) and math.isnan(b)) or a == b
    wrong = not same(mps, exp) and same(cpu, exp)
    bad += wrong
    if wrong and first is None:
        first = (f"{d} remainder({xv:.7g}, {yv:.7g}) = {mps:.7g}", f"{exp:.7g}")
    fixed_ok += same(main, exp)
    print(f"{d:8s} remainder({xv:.7g}, {yv:.7g}): python/exact={exp:.7g} cpu={cpu:.7g} mps={mps:.7g} "
          f"main-kernel={main:.7g}  {'WRONG' if wrong else 'ok'}")
print(f"release wrong on {bad}/{len(CASES)}; main's kernel correct on {fixed_ok}/{len(CASES)}"
      + ("" if lib is not None else " (torch.mps.compile_shader unavailable)"))
reproduced(bad > 0, observed=f"mps wrong on {bad}/{len(CASES)}" + (f"; first {first[0]}" if first else ""),
           expected="Python's modulus (CPU)" + (f"; first {first[1]}" if first else ""))
