"""Math functions as Apple GPUs compute them, from the measured tables
(docs/apple-gpu.md 4.6): the interpreter's models, the reference of the tests. The measurement,
the cache and the table file's layout are `airlean/gpu/mathtab.py` (its docstring has the
models); Lean's models are `lean/AIRLean/Sem/MathTab.lean` (`--math`).

Which calls the tables make exact depends on the code around them, since the back end rewrites
fast-math expressions (`intrinsics._tab_exact`).
"""
from __future__ import annotations

import functools
import math
from pathlib import Path

from airlean.gpu import mathtab as _gpu
from airlean.gpu.mathtab import (  # noqa: F401
    EXP2_AT,
    F32_FNS,
    HALF_AT,
    HALF_FNS,
    LOG2_10,
    LOG2E,
    MAGIC,
    MAGIC_NO_EXP2,
    MAGIC_NO_FTZ,
    N16,
    N23,
    RSQ_AT,
    SIZE,
    _pack2,
)

from . import fp
from .layout import f16_bits, f16_from_bits, f32_bits, f32_from_bits


def rsqrt_ref(p: int, m: int) -> int:
    """Bits of the reference rsqrt of the fp32 value with mantissa m and exponent 127 + p: 1 / sqrt
    in binary64, rounded to fp32 (`Sem.Float.rsqrt`)."""
    return f32_bits(fp.r32(1.0 / math.sqrt(f32_from_bits(m | (127 + p) << 23))))


def _unpack2(b: bytes):
    import numpy as np
    a = np.frombuffer(b, np.uint8)
    return np.stack([a & 3, a >> 2 & 3, a >> 4 & 3, a >> 6], 1).ravel()


class Tables:
    """The tables of a table file (`measure`)."""

    def __init__(self, b: bytes):
        import numpy as np
        if len(b) != SIZE or not (
            b.startswith(MAGIC) or b.startswith(MAGIC_NO_EXP2) or b.startswith(MAGIC_NO_FTZ)
        ):
            raise ValueError("not a math table file")
        self.has_exp2 = b.startswith(MAGIC) or b.startswith(MAGIC_NO_FTZ)
        self.table_ftz = not b.startswith(MAGIC_NO_FTZ)
        h = np.frombuffer(b, "<u2", N16 * len(HALF_FNS), HALF_AT)
        self.half = {f: h[j * N16:(j + 1) * N16] for j, f in enumerate(HALF_FNS)}
        self.rsq = _unpack2(b[RSQ_AT:EXP2_AT]).astype(np.int8) - 1
        self.exp2t = (np.cumsum(_unpack2(b[EXP2_AT:]), dtype=np.uint32) + np.uint32(0x3F800000))

    def rsqrt(self, x: float, ftz: bool = True) -> float:
        b = f32_bits(x)
        e, m = b >> 23 & 0xFF, b & 0x7FFFFF
        if x != x:
            return fp.NAN
        if e == 0:
            if ftz or m == 0:
                return math.copysign(math.inf, x)
            if b >> 31:
                return fp.NAN
            lz = 24 - m.bit_length()
            nm = (m << lz) & 0x7FFFFF
            e_eff = 1 - lz
            p = (e_eff - 127) & 1
            t = rsqrt_ref(p, nm) + int(self.rsq[p << 23 | nm])
            return f32_from_bits(t & 0x7FFFFF | ((t >> 23 & 0xFF) - (e_eff - 127 - p) // 2) << 23)
        if b >> 31:
            return fp.NAN
        if e == 255:
            return 0.0
        p = (e - 127) & 1
        t = rsqrt_ref(p, m) + int(self.rsq[p << 23 | m])
        return f32_from_bits(t & 0x7FFFFF | ((t >> 23 & 0xFF) - (e - 127 - p) // 2) << 23)

    def sqrt(self, x: float, ftz: bool = True) -> float:
        b = f32_bits(x)
        e, m = b >> 23 & 0xFF, b & 0x7FFFFF
        if x != x or (b >> 31 and (e != 0 or (not ftz and m != 0))):
            return fp.NAN
        if e == 0 and (ftz or m == 0):
            return math.copysign(0.0, x)
        if x == math.inf:
            return x
        return fp.r32(x * self.rsqrt(x, ftz=ftz))

    def exp2(self, x: float, ftz: bool = True) -> float:
        b = f32_bits(x)
        if x != x:
            return fp.NAN
        if b >> 23 & 0xFF < 104:            # |x| < 2^-23, zeros and denormals
            return 1.0
        if x >= 128.0:
            return math.inf
        if x < -160.0:
            return 0.0
        f = math.floor(x * 8388608.0)       # exact
        t = int(self.exp2t[f & 0x7FFFFF])
        e = (t >> 23 & 0xFF) + (f >> 23)
        if e >= 1:
            return f32_from_bits(t & 0x7FFFFF | e << 23)
        if ftz:
            return 0.0
        sh = 1 - e
        return 0.0 if sh >= 25 else f32_from_bits(((t & 0x7FFFFF) | 0x800000) >> sh)

    def exp2_of_product(self, c: int, ftz: bool = True):
        c = f32_from_bits(c)
        if ftz:
            return lambda x: self.exp2(fp.ftz32(fp.r32(fp.ftz32(x) * c)), ftz=True)
        return lambda x: self.exp2(fp.r32(x * c), ftz=False)


def tables() -> Tables | None:
    """The tables of `airlean.gpu.mathtab.table_file()` (measured on first use), or None."""
    p = _gpu.table_file()
    return _load(p) if p is not None else None


@functools.cache
def _load(p: Path) -> Tables:
    return Tables(p.read_bytes())


def model(fam: str, kind: str, ftz: bool):
    """The GPU's `air.<fam>` on scalars of `kind` from the tables, or None (no tables for this
    GPU, or not a tabled function; fp32 needs `ftz`)."""
    if kind == "half" and fam in HALF_FNS:
        t = tables()
        if t is None:
            return None
        tab = t.half[fam]
        return lambda x: f16_from_bits(int(tab[f16_bits(x)]))
    if kind != "float" or not ftz or fam not in F32_FNS:
        return None
    t = tables()
    if t is None:
        return None
    if fam in ("exp2", "fast_exp2", "fast_exp", "fast_exp10") and not t.has_exp2:
        return None
    return {"fast_rsqrt": t.rsqrt, "fast_sqrt": t.sqrt, "exp2": t.exp2, "fast_exp2": t.exp2,
            "fast_exp": t.exp2_of_product(LOG2E),
            "fast_exp10": t.exp2_of_product(LOG2_10)}[fam]
