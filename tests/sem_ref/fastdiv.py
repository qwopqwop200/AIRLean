"""Fast-math fp32 division as Apple GPUs compute it (docs/apple-gpu.md 4.6): the
interpreter's model, the reference of the tests (Lean's is `lean/AIRLean/Sem/FastDiv.lean`).

`fdiv fast` is x * rcp(y), and the hardware reciprocal depends only on the mantissa of y:
rcp(m * 2^e) = rcp(m) * 2^-e, with denormals flushed on input and output. rcp(m) is the
correctly rounded 1/m plus an offset of -1, 0 or +1 ulp from the table `airlean/gpu/fastdiv.py`
measures. MEASURED bit-exact on M4 (tests/sem/test_sem_fastdiv_hw.py).

`fast_div()` gives the model, or None when no table for the running GPU exists and none can
be measured (no GPU): the caller then keeps the correctly rounded quotient, APPROX.
"""
from __future__ import annotations

import functools
import math

from airlean.gpu.fastdiv import table

from .layout import f32_bits, f32_from_bits
from . import fp


def rcp(y: float, t: bytes) -> float:
    """The GPU's fast 1/y for an fp32 value y (with FTZ)."""
    y = fp.ftz32(y)
    if y != y:
        return fp.NAN
    if y == 0.0:
        return math.copysign(math.inf, y)
    if y in (math.inf, -math.inf):
        return math.copysign(0.0, y)
    b = f32_bits(y)
    m, e = b & 0x7FFFFF, (b >> 23) & 0xFF
    r1 = f32_bits(fp.r32(1.0 / f32_from_bits(m | (127 << 23)))) + (t[m] - 256 if t[m] > 127 else t[m])
    r = fp.ftz32(fp.r32(math.ldexp(f32_from_bits(r1), 127 - e)))
    return math.copysign(r, y)


@functools.cache
def fast_div():
    """x, y -> the GPU's fast-math fp32 x / y, or None without a table."""
    t = table()
    if t is None:
        return None
    z = fp.ftz32

    def g(x, y):
        return fp.rz32(z(x) * rcp(y, t))    # the product flushed on its exact value (MEASURED)
    return g
