"""Dtype helpers: host storage of tested dtypes, rounding, ulp/epsilon.

Host representation of a tensor of dtype `d` is a numpy array whose *values* are exactly the
values the device tensor holds:
  float32 -> np.float32, float16 -> np.float16, bfloat16 -> np.float32 holding bf16-representable
  values, ints/bool -> the matching numpy dtype.
"""
from __future__ import annotations

import numpy as np

FLOATS = ("float32", "float16", "bfloat16")
SINTS = ("int8", "int16", "int32", "int64")
UINTS = ("uint8", "uint16", "uint32", "uint64")
INTS = SINTS + UINTS

_P = {"float32": 24, "float16": 11, "bfloat16": 8}          # significand bits (incl. hidden)
_EMIN = {"float32": -126, "float16": -14, "bfloat16": -126}  # min normal exponent
_MAX = {"float32": float(np.finfo(np.float32).max), "float16": 65504.0,
        "bfloat16": float(np.float32(3.3895313892515355e38))}


def storage_np(d: str):
    if d == "bfloat16":
        return np.float32
    if d == "bool":
        return np.bool_
    return np.dtype(d).type


def itemsize(d: str) -> int:
    """Bytes per element of dtype d on the device."""
    return 2 if d == "bfloat16" else np.dtype(storage_np(d)).itemsize


def u(d: str) -> float:
    """Unit roundoff (half an ulp of 1)."""
    return 2.0 ** (-_P[d])


def eps(d: str) -> float:
    return 2.0 ** (1 - _P[d])


def max_finite(d: str) -> float:
    return _MAX[d]


def min_normal(d: str) -> float:
    return 2.0 ** _EMIN[d]


def min_subnormal(d: str) -> float:
    return 2.0 ** (_EMIN[d] - _P[d] + 1)


def _bf16_round(x32: np.ndarray) -> np.ndarray:
    x32 = np.asarray(x32, dtype=np.float32, order="C")
    b = x32.view(np.uint32).astype(np.uint64)
    r = np.asarray((b + 0x7FFF + ((b >> 16) & 1)) & 0xFFFF0000, np.uint32).view(np.float32)
    return np.where(np.isnan(x32), np.float32("nan"), r)


def _round_to_odd_f32(x64: np.ndarray) -> np.ndarray:
    """float64 -> float32 rounded to odd (truncated, last bit set when inexact): a float32 with
    two more bits than bfloat16, so rounding it to bfloat16 rounds the float64 value correctly
    (rounding to nearest twice can land on the other neighbour: -193.49999 ulps -> -193.5 -> -194)."""
    with np.errstate(over="ignore", invalid="ignore"):
        r = x64.astype(np.float32)
        r = np.where(np.abs(r.astype(np.float64)) > np.abs(x64), np.nextafter(r, np.float32(0)), r)
        inexact = np.isfinite(x64) & (r.astype(np.float64) != x64)
    return np.where(inexact, (r.view(np.uint32) | 1).view(np.float32), r)


def round_to(x, d: str) -> np.ndarray:
    """Round float64 (or any) values to dtype d; returns host storage array."""
    x = np.asarray(x)
    if d == "bfloat16":
        with np.errstate(over="ignore", invalid="ignore"):
            return _bf16_round(_round_to_odd_f32(x) if x.dtype == np.float64 else x.astype(np.float32))
    if d == "bool":
        return x.astype(np.bool_)
    if d in INTS:
        info = np.iinfo(np.dtype(d))
        if x.dtype.kind == "f":
            x = np.nan_to_num(x, nan=0, posinf=info.max, neginf=info.min)
            x = np.clip(np.round(x), info.min, info.max)
        return x.astype(np.dtype(d))
    with np.errstate(over="ignore", invalid="ignore"):
        return x.astype(storage_np(d))


def ulp(ref, d: str) -> np.ndarray:
    """Spacing of dtype d at |ref| (ref float64); subnormal spacing floor."""
    a = np.abs(np.asarray(ref, dtype=np.float64))
    e = np.where(a > 0, np.maximum(np.frexp(a)[1] - 1, _EMIN[d]), _EMIN[d])   # exact (log2 rounds up below 2^k)
    return np.where(np.isfinite(a), np.ldexp(1.0, e - (_P[d] - 1)), np.inf)


def flush_subnormals(x: np.ndarray, d: str) -> np.ndarray:
    if d not in FLOATS:
        return x
    x = np.array(x, copy=True)
    m = (np.abs(x) < min_normal(d)) & (x != 0)
    x[m] = 0.0 * np.sign(x[m])
    return x


def int_wrap(x_exact, d: str) -> np.ndarray:
    """Wrap exact Python/np integers into dtype d (two's complement wraparound)."""
    dt = np.dtype(d)
    xo = np.asarray(x_exact, dtype=object)
    mask = (1 << (8 * dt.itemsize)) - 1
    # the low bits as uint64; the cast to dt keeps them (numpy integer casts are modular)
    return np.array([int(v) & mask for v in xo.reshape(-1)], np.uint64).astype(dt).reshape(xo.shape)


# ----------------------------------------------------------------------------- dtype promotion

TORCH_DTYPES = ("bool", "uint8", "int8", "int16", "int32", "int64", "float16", "bfloat16", "float32")
MLX_DTYPES = ("bool", "uint8", "uint16", "uint32", "uint64", "int8", "int16", "int32", "int64",
              "float16", "bfloat16", "float32")

_INT_BITS = {"uint8": 8, "uint16": 16, "uint32": 32, "uint64": 64,
             "int8": 8, "int16": 16, "int32": 32, "int64": 64}


def promote(lib: str, a: str, b: str) -> str:
    """Result dtype of combining two tensors of dtypes `a` and `b` in library `lib` ('torch'|'mlx'),
    matching `torch.result_type` and `mx.result_type`."""
    if a == b:
        return a
    if a == "bool":
        return b
    if b == "bool":
        return a
    if a in FLOATS or b in FLOATS:
        if a in FLOATS and b in FLOATS:
            return "float32"  # distinct floats: (f16, bf16), (f16, f32), (bf16, f32) -> f32
        return a if a in FLOATS else b
    # both integers
    au, bu = a in UINTS, b in UINTS
    if au == bu:
        return a if _INT_BITS[a] >= _INT_BITS[b] else b
    u_dt, s_dt = (a, b) if au else (b, a)
    ub, sb = _INT_BITS[u_dt], _INT_BITS[s_dt]
    if ub == 64:
        return "float32"
    need = max(sb, ub * 2)
    return f"int{need}"


def promote_scalar(lib: str, tensor_dt: str, scalar) -> str:
    """Result dtype of combining a tensor of dtype `tensor_dt` with a weak Python scalar
    (`bool`, `int`, or `float`) in library `lib` ('torch'|'mlx')."""
    if isinstance(scalar, bool):
        return tensor_dt
    if isinstance(scalar, int):
        if tensor_dt == "bool":
            return "int64" if lib == "torch" else "int32"
        return tensor_dt
    if isinstance(scalar, float):
        return tensor_dt if tensor_dt in FLOATS else "float32"
    raise TypeError(f"unsupported weak scalar type: {type(scalar).__name__}")


def promote_many(lib: str, dts, scalars=()) -> str:
    """Fold `promote` over tensor dtypes `dts` and `promote_scalar` over weak `scalars`."""
    dts = list(dts)
    if not dts:
        raise ValueError("promote_many needs at least one tensor dtype")
    cur = dts[0]
    for d in dts[1:]:
        cur = promote(lib, cur, d)
    for s in scalars:
        cur = promote_scalar(lib, cur, s)
    return cur
