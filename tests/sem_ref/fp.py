"""Floating-point model.

Arithmetic (fadd/fsub/fmul/fdiv/frem/sqrt, conversions) is bit-exact IEEE round-to-nearest-
even for float32 / half / bfloat: values are held as Python floats (binary64) that are exactly
representable in the narrow format; an operation is computed in binary64 and rounded once to
the narrow format. For + - * / and sqrt this is provably correctly rounded because
53 >= 2p + 2 for p in {24, 11, 8}.

fma / llvm.fmuladd are modelled *fused* (single rounding), done exactly with TwoSum and
rounding to odd (`fma_round`).

Math intrinsics (exp, log, sin, pow, rsqrt, fast_* ...) are an ACCURACY MODEL, not bit-exact:
they are evaluated in binary64 by Python's libm and rounded to the result format. Real GPU
results may differ by a few ulp (Metal spec Table 8.1/8.2 bounds).

NaN: every arithmetic result and conversion is the canonical positive NaN of its format
(0x7fc00000 / 0x7e00 / 0x7fc0); only sign-bit operations (fneg, fabs, copysign) and moves keep
a payload (NaNBits). Where the bits of an arithmetic NaN become visible (bitcast, copysign, an
integer load of its bytes) the value is APPROX (arith_nan).

Denormal flushing (air.compile.denorms_disable): fp32 denormal inputs and outputs of
arithmetic become sign-preserving zero (applied by the interpreter, see `ftz32`). An output is
flushed on its exact value, before rounding (`rz32`): a product, quotient or fma whose exact
value is below FLT_MIN gives a zero also where it would round to FLT_MIN. Apple GPUs
flush fp32 denormals in every math mode (the flag is always present); half keeps denormals;
bfloat values are produced through fp32 and therefore flushed (`rbf16`). fmin/fmax/fabs/
copysign do not flush (see intrinsics._hw_minmax). Facts and probes: docs/apple-gpu.md.
"""
from __future__ import annotations

import math
import struct
from array import array

_A32 = array("f", [0.0])
INF = float("inf")
NAN = float("nan")
FLT_MIN = 1.1754943508222875e-38      # smallest normal float32
FLT_MAX = 3.4028234663852886e+38


def r32(x: float) -> float:
    """Round a binary64 value to the nearest float32 (RNE), returned as Python float. A NaN
    becomes the canonical positive NaN: Apple GPUs return 0x7fc00000 from every arithmetic
    operation and conversion whatever the input payload or sign (MEASURED, docs/apple-gpu.md
    4.5; tests/sem/test_sem_hw.py::test_nan_canonicalisation_f32_bit_exact)."""
    _A32[0] = x
    r = _A32[0]
    return r if r == r else NAN


def ftz32(x: float) -> float:
    if -FLT_MIN < x < FLT_MIN and x != 0.0:
        return math.copysign(0.0, x)
    return x


def rz32(x: float) -> float:
    """r32 with fp32 denormals flushed as Apple GPUs flush them: on the value before rounding.
    A result whose exact value is below FLT_MIN in magnitude is a zero of its sign, also where it
    would round to FLT_MIN (MEASURED on M4 Pro, safe and fast math: fmul, fdiv, fma, dot,
    simd_product, fast division and bfloat fma; docs/apple-gpu.md 4.3). `x` is the binary64
    value of the operation on fp32 values: exact for a product, on the same side of FLT_MIN as
    the exact value for a sum or quotient (a quotient of 24-bit significands that is not a power
    of two differs from every power of two by more than 2^-26 of it), and for fma_round's sum
    rounded to odd (FLT_MIN is even)."""
    if -FLT_MIN < x < FLT_MIN:
        return math.copysign(0.0, x)
    return r32(x)


def _round_generic(x: float, p: int, emin: int, emax: int) -> float:
    """Round binary64 x to a binary format with p significand bits (incl. hidden bit),
    exponent range [emin, emax] (normal numbers), with gradual underflow. RNE."""
    if x != x or x == 0.0 or x in (INF, -INF):
        return x
    m, e = math.frexp(x)          # x = m * 2**e, 0.5 <= |m| < 1 ; normal exponent = e-1
    prec = p
    if e - 1 < emin:              # subnormal range of the target
        prec = p - (emin - (e - 1))
        if prec < 0:
            return math.copysign(0.0, x)
    q = round(math.ldexp(m, prec))   # Python round(): half-to-even, exact here
    maxv = math.ldexp(2.0 - math.ldexp(1.0, 1 - p), emax)
    try:
        r = math.ldexp(q, e - prec)
    except OverflowError:            # rounded up past the largest double
        return math.copysign(INF, x)
    if abs(r) > maxv:
        return math.copysign(INF, x)
    return r


_SE = struct.Struct("<e")
_SF = struct.Struct("<f")
_SI = struct.Struct("<I")


def r16(x: float) -> float:
    if x != x:
        return NAN                            # canonical NaN 0x7e00 (MEASURED)
    try:
        return _SE.unpack(_SE.pack(x))[0]     # CPython packs half with correct RNE
    except OverflowError:
        return math.copysign(INF, x)


def rbf16(x: float) -> float:
    """Round to bfloat (RNE) as the GPU produces bfloat values: through fp32 with denormals
    flushed. Apple GPUs compute bfloat arithmetic in fp32 and flush fp32 denormals, and the
    float->bfloat conversion flushes a denormal fp32 input, so a result whose fp32 rounding is
    denormal becomes a signed zero (MEASURED on M4 Pro: docs/apple-gpu.md, eval/research/probes/fp.py,
    tests/sem/test_sem_hw.py). bfloat->float conversions are exact and keep denormals."""
    if x != x:
        return NAN               # canonical NaN 0x7fc0 (MEASURED): payload and sign dropped
    if -FLT_MIN < x < FLT_MIN and x != 0.0:
        _A32[0] = x
        if -FLT_MIN < _A32[0] < FLT_MIN:
            return math.copysign(0.0, x)
    _A32[0] = x
    f = _A32[0]
    if f != x:                                 # avoid double rounding
        return _round_generic(x, 8, -126, 127)
    b = _SI.unpack(_SF.pack(f))[0]
    b = (b + 0x7FFF + ((b >> 16) & 1)) & 0xFFFF0000
    return _SF.unpack(_SI.pack(b & 0xFFFFFFFF))[0]


def canon(x: float) -> float:
    """Arithmetic result as the GPU produces it: any NaN is the canonical positive NaN."""
    return x if x == x else NAN


def arith_nan(x) -> bool:
    """x (or a lane or field of it) is a NaN as arithmetic gives it: a plain float, not a NaNBits
    read from memory or a constant. The GPU returns the canonical NaN at run time, but the
    compiler keeps the sign and payload of a NaN it folds (fma(FN, 2, x) with a NaN function
    constant FN gives FN's bits; docs/apple-gpu.md 4.5), so the bits of such a NaN are APPROX."""
    if x.__class__ is tuple:
        return any(arith_nan(e) for e in x)
    return x != x and x.__class__ is float


def r64(x: float) -> float:
    return float(x)


ROUND = {"float": r32, "half": r16, "bfloat": rbf16, "double": r64}
FMT = {"float": (24, -126, 127), "half": (11, -14, 15), "bfloat": (8, -126, 127),
       "double": (53, -1022, 1023)}


# --------------------------------------------------------------------------- arithmetic

def fdiv64(a: float, b: float) -> float:
    try:
        return a / b
    except ZeroDivisionError:
        if a != a or a == 0.0:
            return NAN
        neg = (math.copysign(1.0, a) < 0) != (math.copysign(1.0, b) < 0)
        return -INF if neg else INF


def frem64(a: float, b: float) -> float:
    if a != a or b != b or a in (INF, -INF) or b == 0.0:
        return NAN
    if b in (INF, -INF):
        return a
    return math.fmod(a, b)


def _two_sum(a, b):
    s = a + b
    bb = s - a
    err = (a - (s - bb)) + (b - bb)
    return s, err


_SD = struct.Struct("<d")
_SQ = struct.Struct("<q")


def fma_round(a: float, b: float, c: float, rnd) -> float:
    """a*b+c rounded once with `rnd` (one of the ROUND functions), for operands representable
    in a format with p <= 24 bits: the product is exact in binary64 (p <= 26), the sum is
    rounded to odd in binary64 (TwoSum), and rounding that to p + 2 <= 53 bits is the correct
    rounding of the exact value. A bfloat fma is an fp32 fma (flushed on the exact value, `rz32`)
    converted to bfloat, two roundings (MEASURED, llvm.fmuladd.bf16:
    tests/sem/test_sem_intrinsics_hw.py)."""
    if rnd is rbf16:
        return rbf16(fma_round(a, b, c, rz32))
    if rnd is r64:
        return _fma_exact64(a, b, c)
    p = a * b
    if p != p or c != c or p in (INF, -INF) or c in (INF, -INF):
        return rnd(p + c)
    s, err = _two_sum(p, c)
    if err != 0.0:
        # s is the nearest double to v = s + err: step toward v when s is even (round to odd)
        q = _SQ.unpack(_SD.pack(s))[0]
        if not q & 1:
            s = math.nextafter(s, INF if err > 0 else -INF)
    return rnd(s)


def _fma_exact64(a, b, c):
    from fractions import Fraction
    if any(x != x or x in (INF, -INF) for x in (a, b)):
        return a * b + c
    if c != c or c in (INF, -INF):
        return c                 # the exact product of finite a, b is finite
    v = Fraction(a) * Fraction(b) + Fraction(c)
    if v == 0:
        return a * b + c         # exact here; keeps the sign of -0 * x + -0
    try:
        return float(v)
    except OverflowError:
        return INF if v > 0 else -INF


def fsqrt64(a: float) -> float:
    if a != a or a < 0:
        return NAN
    if a == INF:
        return INF
    return math.sqrt(a)


# --------------------------------------------------------------------------- int <-> float

def int_to_float(v: int, kind: str) -> float:
    """Correctly rounded conversion of a Python int to `kind` (RNE)."""
    rnd = ROUND[kind]
    if -(1 << 53) <= v <= (1 << 53):
        return rnd(float(v))
    p, emin, emax = FMT[kind]
    neg = v < 0
    a = -v if neg else v
    nb = a.bit_length()
    shift = nb - p
    q = a >> shift
    rem = a - (q << shift)
    half = 1 << (shift - 1)
    if rem > half or (rem == half and (q & 1)):
        q += 1
    try:
        r = math.ldexp(float(q), shift)
    except OverflowError:
        r = INF
    r = rnd(r)
    return -r if neg else r


def s64_half_inf(v: int) -> bool:
    """i64 -> half on the GPU gives +-inf for 65504 < |v| < 65520, where RNE gives +-65504
    (MEASURED, docs/apple-gpu.md 4.7). Callers mark such a result APPROX."""
    return 65504 < abs(v) < 65520


def s64_to_half(v: int) -> float:
    """i64 -> half as the GPU computes it: RNE, except s64_half_inf."""
    return math.copysign(INF, v) if s64_half_inf(v) else int_to_float(v, "half")


def float_to_int_exact(x: float):
    """Truncate toward zero; returns None for NaN/inf."""
    if x != x or x in (INF, -INF):
        return None
    return int(x)  # Python int() truncates toward zero


def air_float_to_int(x: float, bits: int, signed: bool) -> int:
    """Metal float->int conversion (air.convert): round toward zero, NaN -> 0,
    saturating at the destination range. Returns the masked (unsigned) result."""
    if x != x:
        return 0
    if signed:
        lo, hi = -(1 << (bits - 1)), (1 << (bits - 1)) - 1
    else:
        lo, hi = 0, (1 << bits) - 1
    if x == INF:
        v = hi
    elif x == -INF:
        v = lo
    else:
        v = int(x)
        v = lo if v < lo else hi if v > hi else v
    return v & ((1 << bits) - 1)


# --------------------------------------------------------------------------- math library

def _safe(f):
    def g(*a):
        try:
            return f(*a)
        except (ValueError, ZeroDivisionError):
            return NAN
        except OverflowError:
            return INF
    return g


def _exp(x):
    if x != x:
        return x
    try:
        return math.exp(x)
    except OverflowError:
        return INF


def _exp2(x):
    if x != x:
        return x
    try:
        return math.pow(2.0, x)
    except OverflowError:
        return INF


def _exp10(x):
    if x != x:
        return x
    try:
        return math.pow(10.0, x)
    except OverflowError:
        return INF


def _log_any(f):
    def g(x):
        if x != x:
            return x
        if x == 0.0:
            return -INF
        if x < 0:
            return NAN
        if x == INF:
            return INF
        return f(x)
    return g


def _pow(x, y):
    try:
        return math.pow(x, y)
    except ValueError:
        return NAN
    except (OverflowError, ZeroDivisionError):
        # pow(0, negative) -> inf with sign rules; overflow -> inf
        if x == 0.0:
            if y == int(y) and int(y) % 2 == 1:
                return math.copysign(INF, x)
            return INF
        return INF if (x > 0 or y != int(y) or int(y) % 2 == 0) else -INF


def _powr(x, y):
    if x < 0:
        return NAN
    return _pow(x, y)


def _rsqrt(x):
    if x != x or x < 0:
        return NAN
    if x == 0.0:
        return math.copysign(INF, x)
    if x == INF:
        return 0.0
    return 1.0 / math.sqrt(x)


def _pi_times(f):
    def g(x):
        t = math.pi * x
        return f(t) if t not in (INF, -INF) and t == t else NAN
    return g


_sinpi, _cospi, _tanpi = _pi_times(math.sin), _pi_times(math.cos), _pi_times(math.tan)


def _trig(f):
    def g(x):
        if x != x or x in (INF, -INF):
            return NAN
        return f(x)
    return g


def _fmax(a, b):
    # IEEE maxNum: NaN loses
    if a != a:
        return b
    if b != b:
        return a
    if a == b == 0.0:
        return b if math.copysign(1.0, a) < 0 else a
    return a if a > b else b


def _fmin(a, b):
    if a != a:
        return b
    if b != b:
        return a
    if a == b == 0.0:
        return a if math.copysign(1.0, a) < 0 else b
    return a if a < b else b


def _rint(x):
    if x != x or x in (INF, -INF):
        return x
    r = round(x)  # half to even
    return math.copysign(float(r), x) if r == 0 else float(r)


def _round_away(x):
    """round(): halfway cases away from zero; a zero result is +0, also for a negative x
    (MEASURED, fp32 and half: tests/sem/test_sem_intrinsics_hw.py)."""
    if x != x or x in (INF, -INF):
        return x
    r = math.floor(abs(x) + 0.5)
    return math.copysign(float(r), x) if r else 0.0


def _trunc(x):
    if x != x or x in (INF, -INF):
        return x
    return math.copysign(float(math.trunc(x)), x)


def _floor(x):
    if x != x or x in (INF, -INF):
        return x
    return math.copysign(float(math.floor(x)), x) if x != 0 else x


def _ceil(x):
    if x != x or x in (INF, -INF):
        return x
    r = float(math.ceil(x))
    return math.copysign(r, x) if r == 0 else r


# the largest value below 1 in each format
FRACT_TOP = {"float": 1 - 2.0 ** -24, "half": 1 - 2.0 ** -11, "bfloat": 1 - 2.0 ** -8,
             "double": 1 - 2.0 ** -53}


def fract(kind):
    """Metal's fract in `kind`: fmin(x - floor(x), the largest value below 1), the difference
    rounded to `kind` before the fmin, a zero result +0 (MEASURED on M4 Pro: fract(-0) = +0;
    half fract(-0x1p-24) = 0x1.ffcp-1, not 1)."""
    rnd, top = ROUND[kind], FRACT_TOP[kind]

    def f(x):
        if x != x:
            return x
        if x in (INF, -INF):
            return 0.0
        return min(rnd(x - math.floor(x)), top) + 0.0
    return f


def _sign(x):
    """sign(): NaN and both zeros give +0 (MEASURED, fp32 and half)."""
    if x > 0:
        return 1.0
    if x < 0:
        return -1.0
    return 0.0


def _ldexp(x, e):
    try:
        return math.ldexp(x, e)
    except OverflowError:
        return math.copysign(INF, x)


def _tanh(x):
    if x != x:
        return x
    return math.tanh(x)


def _sinh(x):
    try:
        return math.sinh(x)
    except OverflowError:
        return math.copysign(INF, x)


def _cosh(x):
    try:
        return math.cosh(x)
    except OverflowError:
        return INF


def _atan2(y, x):
    if x != x or y != y:
        return NAN
    return math.atan2(y, x)


def _fmod(a, b):
    return frem64(a, b)


def _copysign(a, b):
    return math.copysign(a, b)


def _fdim(a, b):
    if a != a or b != b:
        return NAN
    return a - b if a > b else 0.0


def _erf(x):
    return math.erf(x) if x == x else x


# name (without air. / precision prefix) -> (arity, binary64 function)
MATH1 = {
    "exp": _exp, "exp2": _exp2, "exp10": _exp10,
    "log": _log_any(math.log), "log2": _log_any(math.log2), "log10": _log_any(math.log10),
    "sqrt": fsqrt64, "rsqrt": _rsqrt,
    "sin": _trig(math.sin), "cos": _trig(math.cos), "tan": _trig(math.tan),
    "asin": _safe(math.asin), "acos": _safe(math.acos), "atan": _safe(math.atan),
    "sinh": _sinh, "cosh": _cosh, "tanh": _tanh,
    "asinh": _safe(math.asinh), "acosh": _safe(math.acosh), "atanh": _safe(math.atanh),
    "sinpi": _sinpi, "cospi": _cospi, "tanpi": _tanpi,
    "fabs": abs, "floor": _floor, "ceil": _ceil, "trunc": _trunc, "rint": _rint,
    "round": _round_away, "fract": fract("double"), "sign": _sign, "erf": _erf,
}
MATH2 = {
    "pow": _pow, "powr": _powr, "atan2": _atan2, "fmax": _fmax, "fmin": _fmin,
    "fmod": _fmod, "copysign": _copysign, "fdim": _fdim,
}
# functions whose binary64 result, rounded, is exactly the correctly rounded result
EXACT1 = {"fabs", "floor", "ceil", "trunc", "rint", "round", "sqrt", "sign"}
EXACT2 = {"fmax", "fmin", "fmod", "copysign", "fdim"}
