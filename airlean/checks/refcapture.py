"""Isolated subprocess reference capture -> `SpecBuilder` (`airlean.checks.prove`).

Runs a user-supplied Python/NumPy (or optional `torch.nn.Module` via `torch.export(..., device="meta")`)
reference function inside an isolated child Python subprocess (`sandbox.scrub_env`, `rlimit_preexec`,
wall-clock `timeout`) using a symbolic tensor proxy (`SymArray`) to propose a `SpecBuilder` with
`buffer` declarations and `ensure` conditions.

Before returning, `cross_check_reference` evaluates both the concrete reference and the lowered spec
expressions on seeded random concrete inputs, failing closed (`ValueError`) on any discrepancy.
Python only proposes specifications; Lean (`proveCheck` + verified LRAT) is always the sole decider.
"""

from __future__ import annotations

import ast
import builtins
import inspect
import json
import math
import operator
import struct
import subprocess
import sys
import textwrap
from collections.abc import Callable, Sequence
from dataclasses import dataclass, field
from typing import Any

import numpy as np

from airlean.engine import sandbox
from airlean.errors import UsageError

__all__ = [
    "CaptureResult",
    "SymArray",
    "SymExpr",
    "capture_reference",
    "cross_check_reference",
    "extract_wrapper_requires",
]

# Spec.lean scalar types: name -> (kind, bit_width, signed_or_none)
SPEC_TYPES: dict[str, tuple[str, int, bool | None]] = {
    "u8": ("int", 8, False),
    "u16": ("int", 16, False),
    "u32": ("int", 32, False),
    "u64": ("int", 64, False),
    "i8": ("int", 8, True),
    "i16": ("int", 16, True),
    "i32": ("int", 32, True),
    "i64": ("int", 64, True),
    "f16": ("flt", 16, None),
    "bf16": ("flt", 16, None),
    "f32": ("flt", 32, None),
}

_NP_DTYPE_MAP: dict[str, np.dtype] = {
    "u8": np.dtype(np.uint8),
    "u16": np.dtype(np.uint16),
    "u32": np.dtype(np.uint32),
    "u64": np.dtype(np.uint64),
    "i8": np.dtype(np.int8),
    "i16": np.dtype(np.int16),
    "i32": np.dtype(np.int32),
    "i64": np.dtype(np.int64),
    "f16": np.dtype(np.float16),
    "bf16": np.dtype(np.float32),  # emulated via round-to-bf16 helpers
    "f32": np.dtype(np.float32),
}

_NP_TO_SPEC_TY: dict[np.dtype, str] = {
    np.dtype(np.uint8): "u8",
    np.dtype(np.uint16): "u16",
    np.dtype(np.uint32): "u32",
    np.dtype(np.uint64): "u64",
    np.dtype(np.int8): "i8",
    np.dtype(np.int16): "i16",
    np.dtype(np.int32): "i32",
    np.dtype(np.int64): "i64",
    np.dtype(np.float16): "f16",
    np.dtype(np.float32): "f32",
    np.dtype(np.bool_): "u8",
}


def _is_int_ty(ty: str) -> bool:
    return ty in SPEC_TYPES and SPEC_TYPES[ty][0] == "int"


def _is_signed_int_ty(ty: str) -> bool:
    return ty in SPEC_TYPES and SPEC_TYPES[ty][0] == "int" and bool(SPEC_TYPES[ty][2])


def _is_flt_ty(ty: str) -> bool:
    return ty in SPEC_TYPES and SPEC_TYPES[ty][0] == "flt"


def _ty_bits(ty: str) -> int:
    if ty == "bool":
        return 1
    return SPEC_TYPES[ty][1]


def _normalize_dims(dims: int | Sequence[int], label: str) -> tuple[int, ...]:
    if isinstance(dims, (int, np.integer)) and not isinstance(dims, bool):
        out = (int(dims),)
    elif isinstance(dims, Sequence) and not isinstance(dims, (str, bytes)):
        out = tuple(int(d) for d in dims)
    else:
        raise UsageError(f"{label}: expected positive int or 1-3 ints, got {dims!r}")
    if not (1 <= len(out) <= 3) or any(d <= 0 for d in out):
        raise UsageError(f"{label}: expected 1 to 3 positive dimensions, got {out!r}")
    return out


def _normalize_inputs_with_inout(
    inputs: dict[str, Any],
    inout: bool | Sequence[str] | set[str] | None = None,
) -> tuple[dict[str, tuple[int, str, tuple[int, ...], int]], set[str]]:
    if not isinstance(inputs, dict) or not inputs:
        raise UsageError("inputs must be a non-empty dict mapping name -> (slot, dtype, count_or_shape[, inout])")
    out: dict[str, tuple[int, str, tuple[int, ...], int]] = {}
    inout_names: set[str] = set()
    seen_slots: set[int] = set()
    for name, spec in inputs.items():
        if not isinstance(name, str) or not name.isidentifier():
            raise UsageError(f"invalid input buffer name {name!r}")
        is_inout = False
        if isinstance(spec, dict):
            if "slot" not in spec or "dtype" not in spec:
                raise UsageError(f"input {name!r}: dict spec requires 'slot' and 'dtype', got {spec!r}")
            slot_raw = spec["slot"]
            ty = spec["dtype"]
            count_or_shape = spec.get("shape", spec.get("count"))
            if count_or_shape is None:
                raise UsageError(f"input {name!r}: dict spec requires 'shape' or 'count', got {spec!r}")
            is_inout = bool(spec.get("inout", False))
        elif isinstance(spec, (tuple, list)) and len(spec) in (3, 4):
            slot_raw, ty, count_or_shape = spec[0], spec[1], spec[2]
            if len(spec) == 4:
                if not isinstance(spec[3], bool):
                    raise UsageError(f"input {name!r}: 4th tuple entry (inout) must be a bool, got {spec[3]!r}")
                is_inout = spec[3]
        else:
            raise UsageError(f"input {name!r}: expected (slot, dtype, count_or_shape[, inout]), got {spec!r}")
        if isinstance(slot_raw, bool) or not isinstance(slot_raw, int) or slot_raw < 0:
            raise UsageError(f"input {name!r}: slot must be a non-negative int, got {slot_raw!r}")
        if slot_raw in seen_slots:
            raise UsageError(f"duplicate buffer slot {slot_raw}")
        seen_slots.add(slot_raw)
        if ty not in SPEC_TYPES:
            raise UsageError(f"input {name!r}: unknown spec dtype {ty!r}; valid: {', '.join(sorted(SPEC_TYPES))}")
        if isinstance(count_or_shape, int) and not isinstance(count_or_shape, bool):
            if count_or_shape <= 0:
                raise UsageError(f"input {name!r}: count must be positive, got {count_or_shape}")
            shape = (count_or_shape,)
            count = count_or_shape
        elif isinstance(count_or_shape, Sequence) and not isinstance(count_or_shape, (str, bytes)):
            shape = tuple(int(d) for d in count_or_shape)
            if not shape or any(d <= 0 for d in shape):
                raise UsageError(f"input {name!r}: shape dimensions must be positive, got {shape!r}")
            count = math.prod(shape)
        else:
            raise UsageError(f"input {name!r}: invalid count/shape {count_or_shape!r}")
        out[name] = (slot_raw, ty, shape, count)
        if is_inout:
            inout_names.add(name)

    if inout is True:
        inout_names.update(out.keys())
    elif inout is not None and inout is not False:
        if isinstance(inout, str):
            req_inout = [inout]
        elif isinstance(inout, (Sequence, set, frozenset)):
            req_inout = list(inout)
        else:
            raise UsageError(f"inout must be a bool or collection of input buffer names, got {inout!r}")
        for nm in req_inout:
            if not isinstance(nm, str) or nm not in out:
                raise UsageError(f"inout buffer {nm!r} is not in inputs ({sorted(out)})")
            inout_names.add(nm)
    return out, inout_names


def _normalize_inputs(
    inputs: dict[str, Any],
) -> dict[str, tuple[int, str, tuple[int, ...], int]]:
    out, _ = _normalize_inputs_with_inout(inputs)
    return out


# ---------------------------------------------------------------------------
# Float bit helpers (exact f16 / bf16 / f32 bit patterns)
# ---------------------------------------------------------------------------


def _f32_to_bits(x: float) -> int:
    return struct.unpack("<I", struct.pack("<f", float(x)))[0]


def _bits_to_f32(b: int) -> float:
    return struct.unpack("<f", struct.pack("<I", b & 0xFFFFFFFF))[0]


def _f16_to_bits(x: float) -> int:
    arr = np.asarray(x, dtype=np.float16)
    return int(arr.view(np.uint16).item())


def _bits_to_f16(b: int) -> float:
    arr = np.asarray(b & 0xFFFF, dtype=np.uint16).view(np.float16)
    return float(arr.item())


def _f32_bits_to_bf16_bits(b: int) -> int:
    b &= 0xFFFFFFFF
    exp = b & 0x7F800000
    frac = b & 0x007FFFFF
    if exp == 0x7F800000 and frac != 0:
        return 0x7FC0
    if exp == 0:
        return 0x8000 if (b & 0x80000000) else 0x0000
    lsb = (b >> 16) & 1
    rb = 0x8000 if lsb else 0x7FFF
    return ((b + rb) >> 16) & 0xFFFF


def _bf16_bits_to_f32_bits(b: int) -> int:
    b &= 0xFFFF
    if (b & 0x7FFF) > 0x7F80:
        return 0x7FC00000
    return (b << 16) & 0xFFFFFFFF


def _bf16_to_bits(x: float) -> int:
    return _f32_bits_to_bf16_bits(_f32_to_bits(x))


def _bits_to_bf16_f32(b: int) -> float:
    return _bits_to_f32(_bf16_bits_to_f32_bits(b))


def _flt_bits_of(ty: str, x: float) -> int:
    if ty == "f32":
        return _f32_to_bits(x)
    if ty == "f16":
        return _f16_to_bits(x)
    if ty == "bf16":
        return _bf16_to_bits(x)
    raise ValueError(f"not a float type: {ty}")


def _flt_val_of(ty: str, bits: int) -> float:
    if ty == "f32":
        return _bits_to_f32(bits)
    if ty == "f16":
        return _bits_to_f16(bits)
    if ty == "bf16":
        return _bits_to_bf16_f32(bits)
    raise ValueError(f"not a float type: {ty}")


def _flt_qnan(ty: str) -> int:
    return {"f16": 0x7E00, "bf16": 0x7FC0, "f32": 0x7FC00000}[ty]


def _flt_signbit_mask(ty: str) -> int:
    return {"f16": 0x8000, "bf16": 0x8000, "f32": 0x80000000}[ty]


def _flt_abs_mask(ty: str) -> int:
    return {"f16": 0x7FFF, "bf16": 0x7FFF, "f32": 0x7FFFFFFF}[ty]


def _flt_inf_bits(ty: str) -> int:
    return {"f16": 0x7C00, "bf16": 0x7F80, "f32": 0x7F800000}[ty]


def _flt_is_nan(ty: str, bits: int) -> bool:
    return (bits & _flt_abs_mask(ty)) > _flt_inf_bits(ty)


def _flt_is_zero(ty: str, bits: int) -> bool:
    return (bits & _flt_abs_mask(ty)) == 0


def _flt_neg(ty: str, bits: int) -> bool:
    return (bits & _flt_signbit_mask(ty)) != 0


def _fmt_float_lit(val: float, ty: str) -> str:
    if math.isnan(val):
        q = _flt_qnan(ty)
        if ty == "f32":
            return f"bitcast(f32, {q})"
        return f"bitcast({ty}, u16({q}))"
    if math.isinf(val):
        bits = _flt_inf_bits(ty) | (_flt_signbit_mask(ty) if val < 0 else 0)
        if ty == "f32":
            return f"bitcast(f32, {bits})"
        return f"bitcast({ty}, u16({bits}))"
    if val == 0.0:
        return "-0.0" if math.copysign(1.0, val) < 0 else "0.0"
    s = repr(float(val))
    if "." not in s and "e" not in s and "E" not in s:
        s += ".0"
    return s


# ---------------------------------------------------------------------------
# Symbolic scalar expression AST (`SymExpr`)
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class SymExpr:
    """Scalar expression that renders directly to `AIRLean.Prove.Spec` syntax."""

    kind: str
    ty: str
    args: tuple[Any, ...] = ()

    def render(self, *, typed_const: bool = False) -> str:
        k = self.kind
        a = self.args
        if k == "const_int":
            val = int(a[0])
            w = _ty_bits(self.ty)
            signed = _is_signed_int_ty(self.ty)
            if signed:
                lo = -(1 << (w - 1))
                hi = (1 << (w - 1)) - 1
                if not (lo <= val <= hi):
                    val = ((val + (1 << (w - 1))) % (1 << w)) - (1 << (w - 1))
                lit = str(val)
            else:
                lit = str(val % (1 << w))
            if typed_const and self.ty != "u32":
                return f"{self.ty}({lit})"
            return lit
        if k == "const_flt":
            lit = _fmt_float_lit(float(a[0]), self.ty)
            if typed_const and self.ty != "f32" and not lit.startswith("bitcast("):
                return f"{self.ty}({lit})"
            return lit
        if k == "const_bool":
            return "(1 == 1)" if bool(a[0]) else "(0 == 1)"
        if k == "var":
            return str(a[0])
        if k == "index":
            buf_name, idx_expr = a
            return f"{buf_name}[{idx_expr.render()}]"
        if k == "old":
            return f"old({a[0].render()})"
        if k == "un":
            op, x = a
            return f"({op}{x.render()})"
        if k == "bin":
            op, lhs, rhs = a
            # Keep literal adaptation clean when one side is a constant.
            return f"({lhs.render()} {op} {rhs.render()})"
        if k == "cond":
            c, t, f = a
            return f"({c.render()} ? {t.render()} : {f.render()})"
        if k == "call":
            fn_name = str(a[0])
            call_args = a[1]
            rendered = ", ".join(x.render() if isinstance(x, SymExpr) else str(x) for x in call_args)
            return f"{fn_name}({rendered})"
        if k == "reduce":
            fn_name, var_name, lo, hi, body = a
            return f"{fn_name}({var_name}, {lo}, {hi}, {body.render(typed_const=True)})"
        raise ValueError(f"unknown SymExpr kind: {k}")


def _wrap_old_for_bufs(expr: SymExpr, inout_bufs: set[str]) -> SymExpr:
    """Wrap any read of a buffer in `inout_bufs` with `old(...)` (`Spec.lean` pre-state read)."""
    if not inout_bufs:
        return expr
    k = expr.kind
    a = expr.args
    if k in ("const_int", "const_flt", "const_bool", "var", "old"):
        return expr
    if k == "index":
        buf_name, idx_expr = a
        new_idx = _wrap_old_for_bufs(idx_expr, inout_bufs)
        rebuilt = SymExpr("index", expr.ty, (buf_name, new_idx))
        if buf_name in inout_bufs:
            return SymExpr("old", expr.ty, (rebuilt,))
        return rebuilt
    if k == "un":
        op, x = a
        return SymExpr("un", expr.ty, (op, _wrap_old_for_bufs(x, inout_bufs)))
    if k == "bin":
        op, lhs, rhs = a
        return SymExpr("bin", expr.ty, (op, _wrap_old_for_bufs(lhs, inout_bufs), _wrap_old_for_bufs(rhs, inout_bufs)))
    if k == "cond":
        c, t, f = a
        return SymExpr(
            "cond",
            expr.ty,
            (_wrap_old_for_bufs(c, inout_bufs), _wrap_old_for_bufs(t, inout_bufs), _wrap_old_for_bufs(f, inout_bufs)),
        )
    if k == "call":
        fn_name, call_args = a
        new_args = tuple(_wrap_old_for_bufs(x, inout_bufs) if isinstance(x, SymExpr) else x for x in call_args)
        return SymExpr("call", expr.ty, (fn_name, new_args))
    if k == "reduce":
        fn_name, var_name, lo, hi, body = a
        return SymExpr("reduce", expr.ty, (fn_name, var_name, lo, hi, _wrap_old_for_bufs(body, inout_bufs)))
    return expr


def _idx_const(n: int) -> SymExpr:
    return SymExpr("const_int", "u32", (int(n),))


def _idx_add(a: SymExpr, b: SymExpr) -> SymExpr:
    if a.kind == "const_int" and a.args[0] == 0:
        return b
    if b.kind == "const_int" and b.args[0] == 0:
        return a
    if a.kind == "const_int" and b.kind == "const_int":
        return _idx_const(a.args[0] + b.args[0])
    return SymExpr("bin", "u32", ("+", a, b))


def _idx_sub(a: SymExpr, b: SymExpr) -> SymExpr:
    if b.kind == "const_int" and b.args[0] == 0:
        return a
    if a.kind == "const_int" and b.kind == "const_int":
        return _idx_const(a.args[0] - b.args[0])
    return SymExpr("bin", "u32", ("-", a, b))


def _idx_mul(a: SymExpr, b: SymExpr) -> SymExpr:
    if a.kind == "const_int" and a.args[0] == 1:
        return b
    if b.kind == "const_int" and b.args[0] == 1:
        return a
    if (a.kind == "const_int" and a.args[0] == 0) or (b.kind == "const_int" and b.args[0] == 0):
        return _idx_const(0)
    if a.kind == "const_int" and b.kind == "const_int":
        return _idx_const(a.args[0] * b.args[0])
    return SymExpr("bin", "u32", ("*", a, b))


def _linear_index(shape: tuple[int, ...], idxs: tuple[SymExpr, ...]) -> SymExpr:
    if not shape:
        return _idx_const(0)
    assert len(shape) == len(idxs)
    stride = 1
    acc = _idx_const(0)
    for dim, ix in zip(reversed(shape), reversed(idxs), strict=True):
        acc = _idx_add(_idx_mul(ix, _idx_const(stride)), acc)
        stride *= dim
    return acc


def _unravel_index(shape: tuple[int, ...], flat: SymExpr) -> tuple[SymExpr, ...]:
    if not shape:
        return ()
    if len(shape) == 1:
        return (flat,)
    rem = flat
    coords: list[SymExpr] = []
    for dim in reversed(shape):
        coords.append(SymExpr("bin", "u32", ("%", rem, _idx_const(dim))))
        rem = SymExpr("bin", "u32", ("/", rem, _idx_const(dim)))
    coords.reverse()
    return tuple(coords)


def _broadcast_shapes(s1: tuple[int, ...], s2: tuple[int, ...]) -> tuple[int, ...]:
    n = max(len(s1), len(s2))
    p1 = (1,) * (n - len(s1)) + s1
    p2 = (1,) * (n - len(s2)) + s2
    out: list[int] = []
    for d1, d2 in zip(p1, p2, strict=True):
        if d1 == d2:
            out.append(d1)
        elif d1 == 1:
            out.append(d2)
        elif d2 == 1:
            out.append(d1)
        else:
            raise ValueError(f"cannot broadcast shapes {s1} and {s2}")
    return tuple(out)


def _broadcast_index(src_shape: tuple[int, ...], dst_idx: tuple[SymExpr, ...]) -> tuple[SymExpr, ...]:
    if not src_shape:
        return ()
    offset = len(dst_idx) - len(src_shape)
    return tuple(
        _idx_const(0) if dim == 1 else dst_idx[offset + axis]
        for axis, dim in enumerate(src_shape)
    )


def _const_sym_for(val: Any, target_ty: str) -> SymExpr:
    if isinstance(val, SymExpr):
        return val
    if isinstance(val, np.generic):
        val = val.item()
    if target_ty == "bool":
        return SymExpr("const_bool", "bool", (bool(val),))
    if _is_flt_ty(target_ty):
        if isinstance(val, bool):
            raise TypeError(f"cannot convert bool {val!r} to float type {target_ty}")
        return SymExpr("const_flt", target_ty, (float(val),))
    if _is_int_ty(target_ty):
        if isinstance(val, bool):
            return SymExpr("const_int", target_ty, (1 if val else 0,))
        if isinstance(val, float) and not val.is_integer():
            raise TypeError(f"non-integer constant {val!r} for integer type {target_ty}")
        return SymExpr("const_int", target_ty, (int(val),))
    raise TypeError(f"unsupported constant {val!r} for type {target_ty}")


def _common_dtype(a: SymArray, b: Any) -> str:
    if isinstance(b, SymArray):
        if a.dtype == b.dtype:
            return a.dtype
        raise TypeError(f"incompatible SymArray dtypes {a.dtype!r} and {b.dtype!r}; insert an explicit cast")
    return a.dtype


def _coerce_pair(a: Any, b: Any) -> tuple[SymArray, SymArray]:
    if isinstance(a, SymArray) and isinstance(b, SymArray):
        _common_dtype(a, b)
        return a, b
    if isinstance(a, SymArray):
        return a, SymArray.scalar(b, a.dtype)
    if isinstance(b, SymArray):
        return SymArray.scalar(a, b.dtype), b
    raise TypeError("expected at least one SymArray")


_REDUCE_COUNTER = 0


def _fresh_var(prefix: str = "k") -> str:
    global _REDUCE_COUNTER
    name = f"{prefix}{_REDUCE_COUNTER}"
    _REDUCE_COUNTER += 1
    return name


def _reset_var_counter() -> None:
    global _REDUCE_COUNTER
    _REDUCE_COUNTER = 0


# ---------------------------------------------------------------------------
# Symbolic Tensor Proxy (`SymArray`)
# ---------------------------------------------------------------------------


class SymArray:
    """Lightweight symbolic N-D tensor proxy lowering NumPy/Python ops into `SymExpr`s."""

    __hash__ = None  # type: ignore[assignment]
    __array_priority__ = 1000.0

    def __init__(
        self,
        shape: tuple[int, ...],
        dtype: str,
        elem_fn: Callable[[tuple[SymExpr, ...]], SymExpr],
        *,
        input_name: str | None = None,
    ) -> None:
        if dtype != "bool" and dtype not in SPEC_TYPES:
            raise ValueError(f"unsupported SymArray dtype: {dtype!r}")
        self.shape = tuple(int(d) for d in shape)
        self.dtype = dtype
        self._elem_fn = elem_fn
        self._input_name: str | None = input_name
        self._mutated: bool = False

    @property
    def ndim(self) -> int:
        return len(self.shape)

    @property
    def size(self) -> int:
        return math.prod(self.shape) if self.shape else 1

    @property
    def T(self) -> SymArray:
        return self.transpose()

    def elem(self, idx: tuple[SymExpr, ...]) -> SymExpr:
        if len(idx) != len(self.shape):
            raise ValueError(f"rank mismatch: expected {len(self.shape)} indices, got {len(idx)}")
        return self._elem_fn(idx)

    @classmethod
    def input(cls, name: str, dtype: str, shape: tuple[int, ...]) -> SymArray:
        def _at(idx: tuple[SymExpr, ...]) -> SymExpr:
            return SymExpr("index", dtype, (name, _linear_index(shape, idx)))

        return cls(shape, dtype, _at, input_name=name)

    @classmethod
    def scalar(cls, val: Any, dtype: str) -> SymArray:
        expr = _const_sym_for(val, dtype)
        return cls((), dtype, lambda _idx: expr)

    def __bool__(self) -> bool:
        raise TypeError("The truth value of a SymArray is ambiguous; use where()/select() instead of Python if")

    def __len__(self) -> int:
        if not self.shape:
            raise TypeError("len() of unsized SymArray")
        return self.shape[0]

    # --- Indexing, slicing, reshaping ---

    def __getitem__(self, key: Any) -> SymArray:
        if not isinstance(key, tuple):
            key = (key,)
        # Handle Ellipsis if present.
        if Ellipsis in key:
            ell_pos = key.index(Ellipsis)
            if key.count(Ellipsis) > 1:
                raise IndexError("an index can only have a single ellipsis")
            n_explicit = sum(1 for k in key if k is not None and k is not Ellipsis)
            n_fill = max(0, self.ndim - n_explicit)
            key = key[:ell_pos] + (slice(None),) * n_fill + key[ell_pos + 1 :]
        if sum(1 for k in key if k is not None) > self.ndim:
            raise IndexError(f"too many indices for SymArray of shape {self.shape}")
        padded: list[Any] = list(key)
        n_non_none = sum(1 for k in padded if k is not None)
        while n_non_none < self.ndim:
            padded.append(slice(None))
            n_non_none += 1

        new_shape: list[int] = []
        # Map each source axis to either ("const", c) or ("slice", out_axis, start, step)
        src_map: list[tuple[str, ...]] = []
        src_axis = 0
        out_axis = 0
        for item in padded:
            if item is None:
                new_shape.append(1)
                out_axis += 1
            elif isinstance(item, (int, np.integer)) and not isinstance(item, bool):
                dim = self.shape[src_axis]
                ix = int(item)
                if ix < 0:
                    ix += dim
                if not (0 <= ix < dim):
                    raise IndexError(f"index {item} out of bounds for axis {src_axis} with size {dim}")
                src_map.append(("const", str(ix)))
                src_axis += 1
            elif isinstance(item, slice):
                dim = self.shape[src_axis]
                start, stop, step = item.indices(dim)
                length = len(range(start, stop, step))
                if length == 0:
                    raise ValueError(f"empty slice {item!r} on axis {src_axis} of size {dim}")
                new_shape.append(length)
                src_map.append(("slice", str(out_axis), str(start), str(step)))
                src_axis += 1
                out_axis += 1
            else:
                raise TypeError(f"unsupported SymArray index: {item!r}")

        src_fn = self._elem_fn

        def _at(out_idx: tuple[SymExpr, ...]) -> SymExpr:
            src_idx: list[SymExpr] = []
            for spec in src_map:
                if spec[0] == "const":
                    src_idx.append(_idx_const(int(spec[1])))
                else:
                    oa, start, step = int(spec[1]), int(spec[2]), int(spec[3])
                    iv = out_idx[oa]
                    if step >= 0:
                        src_idx.append(_idx_add(_idx_const(start), _idx_mul(iv, _idx_const(step))))
                    else:
                        src_idx.append(_idx_sub(_idx_const(start), _idx_mul(iv, _idx_const(-step))))
            return src_fn(tuple(src_idx))

        return SymArray(tuple(new_shape), self.dtype, _at)

    def __setitem__(self, key: Any, value: Any) -> None:
        """Support in-place slice/element updates on `SymArray` (marking it as mutated/inout)."""
        if not isinstance(key, tuple):
            key = (key,)
        if Ellipsis in key:
            ell_pos = key.index(Ellipsis)
            if key.count(Ellipsis) > 1:
                raise IndexError("an index can only have a single ellipsis")
            n_explicit = sum(1 for k in key if k is not None and k is not Ellipsis)
            n_fill = max(0, self.ndim - n_explicit)
            key = key[:ell_pos] + (slice(None),) * n_fill + key[ell_pos + 1 :]
        if any(k is None for k in key):
            raise IndexError("None/newaxis is not supported in in-place SymArray assignment")
        if len(key) > self.ndim:
            raise IndexError(f"too many indices for SymArray of shape {self.shape}")
        padded: list[Any] = list(key)
        while len(padded) < self.ndim:
            padded.append(slice(None))

        prev_fn = self._elem_fn
        # Fast path: full-array slice assignment (e.g. `a[:] = expr`).
        if all(isinstance(k, slice) and k == slice(None) for k in padded):
            rhs = value if isinstance(value, SymArray) else SymArray.scalar(value, self.dtype)
            _common_dtype(self, rhs)
            bshape = _broadcast_shapes(self.shape, rhs.shape)
            if bshape != self.shape:
                raise ValueError(f"cannot broadcast assignment of shape {rhs.shape} into {self.shape}")
            rhs_fn = rhs._elem_fn
            rhs_shape = rhs.shape

            def _full_at(idx: tuple[SymExpr, ...]) -> SymExpr:
                return rhs_fn(_broadcast_index(rhs_shape, idx))

            self._elem_fn = _full_at
            self._mutated = True
            return

        # General path: element or sub-slice assignment using conditional selection.
        target_shape: list[int] = []
        axis_specs: list[tuple[str, ...]] = []
        for ax, item in enumerate(padded):
            dim = self.shape[ax]
            if isinstance(item, (int, np.integer)) and not isinstance(item, bool):
                ix = int(item)
                if ix < 0:
                    ix += dim
                if not (0 <= ix < dim):
                    raise IndexError(f"index {item} out of bounds for axis {ax} with size {dim}")
                axis_specs.append(("const", str(ix)))
            elif isinstance(item, slice):
                start, stop, step = item.indices(dim)
                if step <= 0:
                    raise ValueError(f"in-place SymArray assignment requires positive slice step, got {item!r}")
                length = len(range(start, stop, step))
                if length == 0:
                    raise ValueError(f"empty slice {item!r} on axis {ax} of size {dim}")
                target_shape.append(length)
                axis_specs.append(("slice", str(start), str(stop), str(step)))
            else:
                raise TypeError(f"unsupported SymArray __setitem__ index: {item!r}")

        rhs = value if isinstance(value, SymArray) else SymArray.scalar(value, self.dtype)
        _common_dtype(self, rhs)
        t_shape = tuple(target_shape)
        bshape = _broadcast_shapes(t_shape, rhs.shape)
        if bshape != t_shape:
            raise ValueError(f"cannot broadcast assignment of shape {rhs.shape} into target slice shape {t_shape}")
        rhs_fn = rhs._elem_fn
        rhs_shape = rhs.shape
        dtype = self.dtype

        def _partial_at(idx: tuple[SymExpr, ...]) -> SymExpr:
            conds: list[SymExpr] = []
            dst_coords: list[SymExpr] = []
            for ax, spec in enumerate(axis_specs):
                iv = idx[ax]
                if spec[0] == "const":
                    cval = int(spec[1])
                    conds.append(SymExpr("bin", "bool", ("==", iv, _idx_const(cval))))
                else:
                    start, stop, step = int(spec[1]), int(spec[2]), int(spec[3])
                    if start > 0:
                        conds.append(SymExpr("bin", "bool", (">=", iv, _idx_const(start))))
                    if stop < self.shape[ax]:
                        conds.append(SymExpr("bin", "bool", ("<", iv, _idx_const(stop))))
                    rel = _idx_sub(iv, _idx_const(start)) if start > 0 else iv
                    if step > 1:
                        conds.append(
                            SymExpr("bin", "bool", ("==", SymExpr("bin", "u32", ("%", rel, _idx_const(step))), _idx_const(0)))
                        )
                        dst_coords.append(SymExpr("bin", "u32", ("/", rel, _idx_const(step))))
                    else:
                        dst_coords.append(rel)
            rhs_val = rhs_fn(_broadcast_index(rhs_shape, tuple(dst_coords)))
            if not conds:
                return rhs_val
            cond = conds[0]
            for c in conds[1:]:
                cond = SymExpr("bin", "bool", ("&&", cond, c))
            return SymExpr("cond", dtype, (cond, rhs_val, prev_fn(idx)))

        self._elem_fn = _partial_at
        self._mutated = True

    def _inplace_assign(self, res: SymArray) -> SymArray:
        if res.shape != self.shape:
            raise ValueError(f"in-place operation changed shape from {self.shape} to {res.shape}")
        if res.dtype != self.dtype:
            raise TypeError(f"in-place operation changed dtype from {self.dtype} to {res.dtype}")
        self._elem_fn = res._elem_fn
        self._mutated = True
        return self

    def __iadd__(self, other: Any) -> SymArray:
        return self._inplace_assign(self + other)

    def __isub__(self, other: Any) -> SymArray:
        return self._inplace_assign(self - other)

    def __imul__(self, other: Any) -> SymArray:
        return self._inplace_assign(self * other)

    def __itruediv__(self, other: Any) -> SymArray:
        return self._inplace_assign(self / other)

    def __ifloordiv__(self, other: Any) -> SymArray:
        return self._inplace_assign(self // other)

    def __imod__(self, other: Any) -> SymArray:
        return self._inplace_assign(self % other)

    def __iand__(self, other: Any) -> SymArray:
        return self._inplace_assign(self & other)

    def __ior__(self, other: Any) -> SymArray:
        return self._inplace_assign(self | other)

    def __ixor__(self, other: Any) -> SymArray:
        return self._inplace_assign(self ^ other)

    def __ilshift__(self, other: Any) -> SymArray:
        return self._inplace_assign(self << other)

    def __irshift__(self, other: Any) -> SymArray:
        return self._inplace_assign(self >> other)

    def reshape(self, *shape: Any) -> SymArray:
        if len(shape) == 1 and isinstance(shape[0], (tuple, list)):
            target = tuple(int(d) for d in shape[0])
        else:
            target = tuple(int(d) for d in shape)
        neg_count = target.count(-1)
        if neg_count > 1:
            raise ValueError("can only specify one unknown dimension (-1)")
        if neg_count == 1:
            known = math.prod(d for d in target if d != -1)
            if known <= 0 or self.size % known != 0:
                raise ValueError(f"cannot reshape size {self.size} into {target}")
            target = tuple(self.size // known if d == -1 else d for d in target)
        if any(d <= 0 for d in target) or math.prod(target) != self.size:
            raise ValueError(f"cannot reshape size {self.size} into {target}")
        src_shape = self.shape
        src_fn = self._elem_fn

        def _at(out_idx: tuple[SymExpr, ...]) -> SymExpr:
            flat = _linear_index(target, out_idx)
            return src_fn(_unravel_index(src_shape, flat))

        return SymArray(target, self.dtype, _at)

    def flatten(self) -> SymArray:
        return self.reshape((self.size,))

    ravel = flatten

    def transpose(self, *axes: Any) -> SymArray:
        if not axes or (len(axes) == 1 and axes[0] is None):
            perm = tuple(reversed(range(self.ndim)))
        elif len(axes) == 1 and isinstance(axes[0], (tuple, list)):
            perm = tuple(int(a) for a in axes[0])
        else:
            perm = tuple(int(a) for a in axes)
        if sorted(perm) != list(range(self.ndim)):
            raise ValueError(f"invalid transpose axes {perm} for rank {self.ndim}")
        new_shape = tuple(self.shape[a] for a in perm)
        inv = [0] * self.ndim
        for out_ax, src_ax in enumerate(perm):
            inv[src_ax] = out_ax

        src_fn = self._elem_fn

        def _at(out_idx: tuple[SymExpr, ...]) -> SymExpr:
            return src_fn(tuple(out_idx[inv[s]] for s in range(self.ndim)))

        return SymArray(new_shape, self.dtype, _at)

    def squeeze(self, axis: int | None = None) -> SymArray:
        if axis is None:
            new_shape = tuple(d for d in self.shape if d != 1)
        else:
            ax = axis + self.ndim if axis < 0 else axis
            if not (0 <= ax < self.ndim) or self.shape[ax] != 1:
                raise ValueError(f"cannot squeeze axis {axis} of shape {self.shape}")
            new_shape = self.shape[:ax] + self.shape[ax + 1 :]
        return self.reshape(new_shape) if new_shape else self[tuple(0 for _ in self.shape)]

    # --- Elementwise helpers ---

    def _unary(self, fn: Callable[[SymExpr], SymExpr], out_dtype: str | None = None) -> SymArray:
        dt = out_dtype or self.dtype
        src_fn = self._elem_fn
        return SymArray(self.shape, dt, lambda idx: fn(src_fn(idx)))

    @staticmethod
    def _binary(
        a: Any,
        b: Any,
        fn: Callable[[SymExpr, SymExpr], SymExpr],
        out_dtype: str | None = None,
    ) -> SymArray:
        sa, sb = _coerce_pair(a, b)
        out_shape = _broadcast_shapes(sa.shape, sb.shape)
        dt = out_dtype or sa.dtype
        fn_a, fn_b = sa._elem_fn, sb._elem_fn
        shape_a, shape_b = sa.shape, sb.shape

        def _at(idx: tuple[SymExpr, ...]) -> SymExpr:
            return fn(fn_a(_broadcast_index(shape_a, idx)), fn_b(_broadcast_index(shape_b, idx)))

        return SymArray(out_shape, dt, _at)

    # --- Arithmetic ---

    def __add__(self, other: Any) -> SymArray:
        return SymArray._binary(self, other, lambda x, y: SymExpr("bin", x.ty, ("+", x, y)))

    def __radd__(self, other: Any) -> SymArray:
        return SymArray._binary(other, self, lambda x, y: SymExpr("bin", x.ty, ("+", x, y)))

    def __sub__(self, other: Any) -> SymArray:
        return SymArray._binary(self, other, lambda x, y: SymExpr("bin", x.ty, ("-", x, y)))

    def __rsub__(self, other: Any) -> SymArray:
        return SymArray._binary(other, self, lambda x, y: SymExpr("bin", x.ty, ("-", x, y)))

    def __mul__(self, other: Any) -> SymArray:
        return SymArray._binary(self, other, lambda x, y: SymExpr("bin", x.ty, ("*", x, y)))

    def __rmul__(self, other: Any) -> SymArray:
        return SymArray._binary(other, self, lambda x, y: SymExpr("bin", x.ty, ("*", x, y)))

    def __truediv__(self, other: Any) -> SymArray:
        if not _is_flt_ty(self.dtype):
            raise TypeError(f"true division `/` is only supported on float SymArrays (use `//` for {self.dtype})")
        return SymArray._binary(self, other, lambda x, y: SymExpr("bin", x.ty, ("/", x, y)))

    def __rtruediv__(self, other: Any) -> SymArray:
        if not _is_flt_ty(self.dtype):
            raise TypeError(f"true division `/` is only supported on float SymArrays (use `//` for {self.dtype})")
        return SymArray._binary(other, self, lambda x, y: SymExpr("bin", x.ty, ("/", x, y)))

    def __floordiv__(self, other: Any) -> SymArray:
        if not _is_int_ty(self.dtype):
            raise TypeError(f"floor division `//` is only supported on integer SymArrays, got {self.dtype}")
        return SymArray._binary(self, other, lambda x, y: SymExpr("bin", x.ty, ("/", x, y)))

    def __rfloordiv__(self, other: Any) -> SymArray:
        if not _is_int_ty(self.dtype):
            raise TypeError(f"floor division `//` is only supported on integer SymArrays, got {self.dtype}")
        return SymArray._binary(other, self, lambda x, y: SymExpr("bin", x.ty, ("/", x, y)))

    def __mod__(self, other: Any) -> SymArray:
        if not _is_int_ty(self.dtype):
            raise TypeError(f"modulo `%` is only supported on integer SymArrays, got {self.dtype}")
        return SymArray._binary(self, other, lambda x, y: SymExpr("bin", x.ty, ("%", x, y)))

    def __rmod__(self, other: Any) -> SymArray:
        if not _is_int_ty(self.dtype):
            raise TypeError(f"modulo `%` is only supported on integer SymArrays, got {self.dtype}")
        return SymArray._binary(other, self, lambda x, y: SymExpr("bin", x.ty, ("%", x, y)))

    def __neg__(self) -> SymArray:
        if self.dtype == "bool":
            raise TypeError("cannot negate boolean SymArray")
        return self._unary(lambda x: SymExpr("un", x.ty, ("-", x)))

    def __pos__(self) -> SymArray:
        return self

    def __abs__(self) -> SymArray:
        return sym_abs(self)

    # --- Bitwise & logical ---

    def __and__(self, other: Any) -> SymArray:
        if self.dtype == "bool":
            return SymArray._binary(self, other, lambda x, y: SymExpr("bin", "bool", ("&&", x, y)), "bool")
        if not _is_int_ty(self.dtype):
            raise TypeError(f"bitwise `&` requires integer or bool SymArray, got {self.dtype}")
        return SymArray._binary(self, other, lambda x, y: SymExpr("bin", x.ty, ("&", x, y)))

    def __rand__(self, other: Any) -> SymArray:
        if self.dtype == "bool":
            return SymArray._binary(other, self, lambda x, y: SymExpr("bin", "bool", ("&&", x, y)), "bool")
        if not _is_int_ty(self.dtype):
            raise TypeError(f"bitwise `&` requires integer or bool SymArray, got {self.dtype}")
        return SymArray._binary(other, self, lambda x, y: SymExpr("bin", x.ty, ("&", x, y)))

    def __or__(self, other: Any) -> SymArray:
        if self.dtype == "bool":
            return SymArray._binary(self, other, lambda x, y: SymExpr("bin", "bool", ("||", x, y)), "bool")
        if not _is_int_ty(self.dtype):
            raise TypeError(f"bitwise `|` requires integer or bool SymArray, got {self.dtype}")
        return SymArray._binary(self, other, lambda x, y: SymExpr("bin", x.ty, ("|", x, y)))

    def __ror__(self, other: Any) -> SymArray:
        if self.dtype == "bool":
            return SymArray._binary(other, self, lambda x, y: SymExpr("bin", "bool", ("||", x, y)), "bool")
        if not _is_int_ty(self.dtype):
            raise TypeError(f"bitwise `|` requires integer or bool SymArray, got {self.dtype}")
        return SymArray._binary(other, self, lambda x, y: SymExpr("bin", x.ty, ("|", x, y)))

    def __xor__(self, other: Any) -> SymArray:
        if self.dtype == "bool":
            return SymArray._binary(self, other, lambda x, y: SymExpr("bin", "bool", ("!=", x, y)), "bool")
        if not _is_int_ty(self.dtype):
            raise TypeError(f"bitwise `^` requires integer or bool SymArray, got {self.dtype}")
        return SymArray._binary(self, other, lambda x, y: SymExpr("bin", x.ty, ("^", x, y)))

    def __rxor__(self, other: Any) -> SymArray:
        if self.dtype == "bool":
            return SymArray._binary(other, self, lambda x, y: SymExpr("bin", "bool", ("!=", x, y)), "bool")
        if not _is_int_ty(self.dtype):
            raise TypeError(f"bitwise `^` requires integer or bool SymArray, got {self.dtype}")
        return SymArray._binary(other, self, lambda x, y: SymExpr("bin", x.ty, ("^", x, y)))

    def __lshift__(self, other: Any) -> SymArray:
        if not _is_int_ty(self.dtype):
            raise TypeError(f"shift `<<` requires integer SymArray, got {self.dtype}")
        return SymArray._binary(self, other, lambda x, y: SymExpr("bin", x.ty, ("<<", x, y)))

    def __rlshift__(self, other: Any) -> SymArray:
        if not _is_int_ty(self.dtype):
            raise TypeError(f"shift `<<` requires integer SymArray, got {self.dtype}")
        return SymArray._binary(other, self, lambda x, y: SymExpr("bin", x.ty, ("<<", x, y)))

    def __rshift__(self, other: Any) -> SymArray:
        if not _is_int_ty(self.dtype):
            raise TypeError(f"shift `>>` requires integer SymArray, got {self.dtype}")
        return SymArray._binary(self, other, lambda x, y: SymExpr("bin", x.ty, (">>", x, y)))

    def __rrshift__(self, other: Any) -> SymArray:
        if not _is_int_ty(self.dtype):
            raise TypeError(f"shift `>>` requires integer SymArray, got {self.dtype}")
        return SymArray._binary(other, self, lambda x, y: SymExpr("bin", x.ty, (">>", x, y)))

    def __invert__(self) -> SymArray:
        if self.dtype == "bool":
            return self._unary(lambda x: SymExpr("un", "bool", ("!", x)), "bool")
        if not _is_int_ty(self.dtype):
            raise TypeError(f"bitwise `~` requires integer or bool SymArray, got {self.dtype}")
        return self._unary(lambda x: SymExpr("un", x.ty, ("~", x)))

    # --- Comparisons ---

    def __eq__(self, other: Any) -> SymArray:  # type: ignore[override]
        return SymArray._binary(self, other, lambda x, y: SymExpr("bin", "bool", ("==", x, y)), "bool")

    def __ne__(self, other: Any) -> SymArray:  # type: ignore[override]
        return SymArray._binary(self, other, lambda x, y: SymExpr("bin", "bool", ("!=", x, y)), "bool")

    def __lt__(self, other: Any) -> SymArray:
        return SymArray._binary(self, other, lambda x, y: SymExpr("bin", "bool", ("<", x, y)), "bool")

    def __le__(self, other: Any) -> SymArray:
        return SymArray._binary(self, other, lambda x, y: SymExpr("bin", "bool", ("<=", x, y)), "bool")

    def __gt__(self, other: Any) -> SymArray:
        return SymArray._binary(self, other, lambda x, y: SymExpr("bin", "bool", (">", x, y)), "bool")

    def __ge__(self, other: Any) -> SymArray:
        return SymArray._binary(self, other, lambda x, y: SymExpr("bin", "bool", (">=", x, y)), "bool")

    # --- Casts & reductions ---

    def astype(self, ty: Any) -> SymArray:
        if isinstance(ty, str):
            target = ty
        else:
            target = _NP_TO_SPEC_TY.get(np.dtype(ty), "")
        if target not in SPEC_TYPES:
            raise ValueError(f"unsupported astype target: {ty!r}")
        if target == self.dtype:
            return self
        return self._unary(lambda x: SymExpr("call", target, (target, (x,))), target)

    def clip(self, lo: Any, hi: Any) -> SymArray:
        return sym_clip(self, lo, hi)

    clamp = clip

    def sum(self, axis: int | tuple[int, ...] | None = None, keepdims: bool = False) -> SymArray:
        return sym_sum(self, axis=axis, keepdims=keepdims)

    def prod(self, axis: int | tuple[int, ...] | None = None, keepdims: bool = False) -> SymArray:
        return sym_prod(self, axis=axis, keepdims=keepdims)

    def min(self, axis: int | tuple[int, ...] | None = None, keepdims: bool = False) -> SymArray:
        return sym_min(self, axis=axis, keepdims=keepdims)

    def max(self, axis: int | tuple[int, ...] | None = None, keepdims: bool = False) -> SymArray:
        return sym_max(self, axis=axis, keepdims=keepdims)

    # --- NumPy NEP-13 / NEP-18 interop ---

    def __array_ufunc__(self, ufunc: Any, method: str, *inputs: Any, **kwargs: Any) -> Any:
        if method != "__call__" or kwargs:
            return NotImplemented
        name = getattr(ufunc, "__name__", "")
        unary_map: dict[str, Callable[[Any], SymArray]] = {
            "negative": operator.neg,
            "positive": operator.pos,
            "absolute": sym_abs,
            "fabs": sym_fabs,
            "invert": operator.invert,
            "bitwise_not": operator.invert,
            "logical_not": operator.invert,
            "sqrt": sym_sqrt,
            "exp": sym_exp,
            "exp2": sym_exp2,
            "floor": sym_floor,
            "ceil": sym_ceil,
            "trunc": sym_trunc,
            "rint": sym_rint,
            "signbit": sym_signbit,
        }
        binary_map: dict[str, Callable[[Any, Any], SymArray]] = {
            "add": operator.add,
            "subtract": operator.sub,
            "multiply": operator.mul,
            "true_divide": operator.truediv,
            "divide": operator.truediv,
            "floor_divide": operator.floordiv,
            "remainder": operator.mod,
            "mod": operator.mod,
            "bitwise_and": operator.and_,
            "bitwise_or": operator.or_,
            "bitwise_xor": operator.xor,
            "left_shift": operator.lshift,
            "right_shift": operator.rshift,
            "logical_and": operator.and_,
            "logical_or": operator.or_,
            "equal": operator.eq,
            "not_equal": operator.ne,
            "less": operator.lt,
            "less_equal": operator.le,
            "greater": operator.gt,
            "greater_equal": operator.ge,
            "minimum": sym_minimum,
            "maximum": sym_maximum,
            "fmin": sym_fmin,
            "fmax": sym_fmax,
        }
        if len(inputs) == 1 and name in unary_map:
            return unary_map[name](inputs[0])
        if len(inputs) == 2 and name in binary_map:
            return binary_map[name](inputs[0], inputs[1])
        return NotImplemented

    def __array_function__(self, func: Any, types: Any, args: tuple[Any, ...], kwargs: dict[str, Any]) -> Any:
        fn_map: dict[Any, Callable[..., Any]] = {
            np.where: sym_where,
            np.clip: sym_clip,
            np.sum: sym_sum,
            np.prod: sym_prod,
            np.min: sym_min,
            np.amin: sym_min,
            np.max: sym_max,
            np.amax: sym_max,
            np.abs: sym_abs,
            np.around: sym_round,
            np.round: sym_round,
            np.reshape: lambda a, newshape: a.reshape(newshape),
            np.transpose: lambda a, axes=None: a.transpose(axes),
            np.squeeze: lambda a, axis=None: a.squeeze(axis=axis),
        }
        handler = fn_map.get(func)
        if handler is None:
            return NotImplemented
        return handler(*args, **kwargs)


# ---------------------------------------------------------------------------
# SymArray functional ops
# ---------------------------------------------------------------------------


def sym_where(cond: Any, x: Any, y: Any) -> SymArray:
    if not isinstance(cond, SymArray):
        cond = SymArray.scalar(bool(cond), "bool")
    if cond.dtype != "bool":
        cond = cond != 0
    sx, sy = _coerce_pair(x, y)
    out_shape = _broadcast_shapes(_broadcast_shapes(cond.shape, sx.shape), sy.shape)

    fn_c, fn_x, fn_y = cond._elem_fn, sx._elem_fn, sy._elem_fn
    sh_c, sh_x, sh_y = cond.shape, sx.shape, sy.shape

    def _at(idx: tuple[SymExpr, ...]) -> SymExpr:
        ce = fn_c(_broadcast_index(sh_c, idx))
        xe = fn_x(_broadcast_index(sh_x, idx))
        ye = fn_y(_broadcast_index(sh_y, idx))
        return SymExpr("cond", sx.dtype, (ce, xe, ye))

    return SymArray(out_shape, sx.dtype, _at)


def sym_abs(x: Any) -> SymArray:
    if not isinstance(x, SymArray):
        return abs(x)
    if _is_flt_ty(x.dtype):
        return x._unary(lambda e: SymExpr("call", e.ty, ("fabs", (e,))))
    if _is_signed_int_ty(x.dtype):
        zero = SymExpr("const_int", x.dtype, (0,))
        return x._unary(
            lambda e: SymExpr("cond", e.ty, (SymExpr("bin", "bool", ("<", e, zero)), SymExpr("un", e.ty, ("-", e)), e))
        )
    if _is_int_ty(x.dtype):
        return x
    raise TypeError(f"abs not supported for dtype {x.dtype}")


def sym_fabs(x: SymArray) -> SymArray:
    if not _is_flt_ty(x.dtype):
        raise TypeError(f"fabs requires float SymArray, got {x.dtype}")
    return x._unary(lambda e: SymExpr("call", e.ty, ("fabs", (e,))))


def sym_minimum(a: Any, b: Any) -> SymArray:
    sa, sb = _coerce_pair(a, b)
    op = "fmin_nan" if _is_flt_ty(sa.dtype) else "min"
    return SymArray._binary(sa, sb, lambda x, y: SymExpr("call", x.ty, (op, (x, y))))


def sym_maximum(a: Any, b: Any) -> SymArray:
    sa, sb = _coerce_pair(a, b)
    op = "fmax_nan" if _is_flt_ty(sa.dtype) else "max"
    return SymArray._binary(sa, sb, lambda x, y: SymExpr("call", x.ty, (op, (x, y))))


def sym_fmin(a: Any, b: Any) -> SymArray:
    sa, sb = _coerce_pair(a, b)
    if not _is_flt_ty(sa.dtype):
        raise TypeError(f"fmin requires float SymArrays, got {sa.dtype}")
    return SymArray._binary(sa, sb, lambda x, y: SymExpr("call", x.ty, ("fmin", (x, y))))


def sym_fmax(a: Any, b: Any) -> SymArray:
    sa, sb = _coerce_pair(a, b)
    if not _is_flt_ty(sa.dtype):
        raise TypeError(f"fmax requires float SymArrays, got {sa.dtype}")
    return SymArray._binary(sa, sb, lambda x, y: SymExpr("call", x.ty, ("fmax", (x, y))))


def sym_fmin_nan(a: Any, b: Any) -> SymArray:
    sa, sb = _coerce_pair(a, b)
    if not _is_flt_ty(sa.dtype):
        raise TypeError(f"fmin_nan requires float SymArrays, got {sa.dtype}")
    return SymArray._binary(sa, sb, lambda x, y: SymExpr("call", x.ty, ("fmin_nan", (x, y))))


def sym_fmax_nan(a: Any, b: Any) -> SymArray:
    sa, sb = _coerce_pair(a, b)
    if not _is_flt_ty(sa.dtype):
        raise TypeError(f"fmax_nan requires float SymArrays, got {sa.dtype}")
    return SymArray._binary(sa, sb, lambda x, y: SymExpr("call", x.ty, ("fmax_nan", (x, y))))


def sym_clip(x: SymArray, lo: Any = None, hi: Any = None) -> SymArray:
    res = x
    if lo is not None:
        res = sym_maximum(res, lo)
    if hi is not None:
        res = sym_minimum(res, hi)
    return res


def sym_relu(x: SymArray) -> SymArray:
    if not isinstance(x, SymArray):
        return np.maximum(x, 0)
    if _is_flt_ty(x.dtype):
        return sym_fmax_nan(x, 0.0)
    if _is_signed_int_ty(x.dtype):
        return sym_maximum(x, 0)
    if _is_int_ty(x.dtype):
        return x
    raise TypeError(f"relu not supported for dtype {x.dtype}")


def sym_fma(a: Any, b: Any, c: Any) -> SymArray:
    sa, sb = _coerce_pair(a, b)
    sc = c if isinstance(c, SymArray) else SymArray.scalar(c, sa.dtype)
    _common_dtype(sa, sc)
    if not _is_flt_ty(sa.dtype):
        raise TypeError(f"fma requires float SymArrays, got {sa.dtype}")
    out_shape = _broadcast_shapes(_broadcast_shapes(sa.shape, sb.shape), sc.shape)

    fn_a, fn_b, fn_c = sa._elem_fn, sb._elem_fn, sc._elem_fn
    sh_a, sh_b, sh_c = sa.shape, sb.shape, sc.shape

    def _at(idx: tuple[SymExpr, ...]) -> SymExpr:
        return SymExpr(
            "call",
            sa.dtype,
            (
                "fma",
                (
                    fn_a(_broadcast_index(sh_a, idx)),
                    fn_b(_broadcast_index(sh_b, idx)),
                    fn_c(_broadcast_index(sh_c, idx)),
                ),
            ),
        )

    return SymArray(out_shape, sa.dtype, _at)


def _sym_flt_unary(op: str, x: SymArray) -> SymArray:
    if not _is_flt_ty(x.dtype):
        raise TypeError(f"{op} requires float SymArray, got {x.dtype}")
    return x._unary(lambda e: SymExpr("call", e.ty, (op, (e,))))


def sym_sqrt(x: SymArray) -> SymArray:
    return _sym_flt_unary("sqrt", x)


def sym_exp(x: SymArray) -> SymArray:
    return _sym_flt_unary("exp", x)


def sym_exp2(x: SymArray) -> SymArray:
    return _sym_flt_unary("exp2", x)


def sym_rsqrt(x: SymArray) -> SymArray:
    if not isinstance(x, SymArray):
        arr = np.asarray(x)
        return arr.dtype.type(1.0) / np.sqrt(arr)
    if not _is_flt_ty(x.dtype):
        raise TypeError(f"rsqrt requires float SymArray, got {x.dtype}")
    return 1.0 / sym_sqrt(x)


def sym_sigmoid(x: SymArray) -> SymArray:
    if not isinstance(x, SymArray):
        arr = np.asarray(x)
        return arr.dtype.type(1.0) / (arr.dtype.type(1.0) + np.exp(-arr))
    if not _is_flt_ty(x.dtype):
        raise TypeError(f"sigmoid requires float SymArray, got {x.dtype}")
    return 1.0 / (1.0 + sym_exp(-x))


def sym_floor(x: SymArray) -> SymArray:
    return _sym_flt_unary("floor", x)


def sym_ceil(x: SymArray) -> SymArray:
    return _sym_flt_unary("ceil", x)


def sym_trunc(x: SymArray) -> SymArray:
    return _sym_flt_unary("trunc", x)


def sym_round(x: SymArray) -> SymArray:
    return _sym_flt_unary("round", x)


def sym_rint(x: SymArray) -> SymArray:
    return _sym_flt_unary("rint", x)


def sym_saturate(x: SymArray) -> SymArray:
    return _sym_flt_unary("saturate", x)


def sym_signbit(x: SymArray) -> SymArray:
    if not _is_flt_ty(x.dtype):
        raise TypeError(f"signbit requires float SymArray, got {x.dtype}")
    return x._unary(lambda e: SymExpr("call", "bool", ("signbit", (e,))), "bool")


def sym_bitcast(ty: str, x: SymArray) -> SymArray:
    if ty not in SPEC_TYPES:
        raise ValueError(f"bitcast: unknown target type {ty!r}")
    if _ty_bits(x.dtype) != _ty_bits(ty):
        raise ValueError(f"bitcast width mismatch: {x.dtype} ({_ty_bits(x.dtype)}b) -> {ty} ({_ty_bits(ty)}b)")
    return x._unary(lambda e: SymExpr("call", ty, ("bitcast", (ty, e))), ty)


def _normalize_axes(ndim: int, axis: int | tuple[int, ...] | list[int] | None) -> tuple[int, ...]:
    if axis is None:
        return tuple(range(ndim))
    raw = (axis,) if isinstance(axis, int) else tuple(int(a) for a in axis)
    axes: list[int] = []
    for a in raw:
        ax = a + ndim if a < 0 else a
        if not (0 <= ax < ndim):
            raise ValueError(f"axis {a} out of bounds for rank {ndim}")
        if ax in axes:
            raise ValueError(f"duplicate axis {a}")
        axes.append(ax)
    return tuple(sorted(axes))


def _reduce_op(
    x: SymArray,
    kind: str,
    axis: int | tuple[int, ...] | list[int] | None = None,
    keepdims: bool = False,
) -> SymArray:
    axes = _normalize_axes(x.ndim, axis)
    axes_set = set(axes)
    if keepdims:
        out_shape = tuple(1 if i in axes_set else d for i, d in enumerate(x.shape))
    else:
        out_shape = tuple(d for i, d in enumerate(x.shape) if i not in axes_set)

    src_fn = x._elem_fn

    # Check Spec.lean native reduction vs float pairwise unroll
    def _build_nested(
        fixed_idx: tuple[SymExpr, ...],
        rem_axes: tuple[int, ...],
        chosen: dict[int, SymExpr],
    ) -> SymExpr:
        if not rem_axes:
            full: list[SymExpr] = []
            oi = 0
            for ax in range(x.ndim):
                if ax in chosen:
                    full.append(chosen[ax])
                    if keepdims:
                        oi += 1
                else:
                    full.append(fixed_idx[oi])
                    oi += 1
            return src_fn(tuple(full))
        ax = rem_axes[0]
        dim = x.shape[ax]
        if kind == "sum":
            v = _fresh_var("k")
            body = _build_nested(fixed_idx, rem_axes[1:], {**chosen, ax: SymExpr("var", "u32", (v,))})
            return SymExpr("reduce", x.dtype, ("sum", v, 0, dim, body))
        if _is_int_ty(x.dtype):
            spec_fn = {"prod": "prod", "min": "min_over", "max": "max_over"}[kind]
            v = _fresh_var("k")
            body = _build_nested(fixed_idx, rem_axes[1:], {**chosen, ax: SymExpr("var", "u32", (v,))})
            return SymExpr("reduce", x.dtype, (spec_fn, v, 0, dim, body))
        # Float prod / min / max: unroll explicitly using exact Spec ops.
        terms = [_build_nested(fixed_idx, rem_axes[1:], {**chosen, ax: _idx_const(j)}) for j in range(dim)]
        acc = terms[0]
        for t in terms[1:]:
            if kind == "prod":
                acc = SymExpr("bin", x.dtype, ("*", acc, t))
            elif kind == "min":
                acc = SymExpr("call", x.dtype, ("fmin_nan", (acc, t)))
            elif kind == "max":
                acc = SymExpr("call", x.dtype, ("fmax_nan", (acc, t)))
        return acc

    def _at(out_idx: tuple[SymExpr, ...]) -> SymExpr:
        return _build_nested(out_idx, axes, {})

    return SymArray(out_shape, x.dtype, _at)


def sym_sum(x: Any, axis: int | tuple[int, ...] | None = None, keepdims: bool = False) -> Any:
    if isinstance(x, SymArray):
        return _reduce_op(x, "sum", axis=axis, keepdims=keepdims)
    return builtins.sum(x)


def sym_prod(x: Any, axis: int | tuple[int, ...] | None = None, keepdims: bool = False) -> Any:
    if isinstance(x, SymArray):
        return _reduce_op(x, "prod", axis=axis, keepdims=keepdims)
    return math.prod(x)


def sym_min(*args: Any, axis: int | tuple[int, ...] | None = None, keepdims: bool = False) -> Any:
    if len(args) == 1 and isinstance(args[0], SymArray):
        return _reduce_op(args[0], "min", axis=axis, keepdims=keepdims)
    if len(args) == 2 and (isinstance(args[0], SymArray) or isinstance(args[1], SymArray)):
        return sym_minimum(args[0], args[1])
    return builtins.min(*args)


def sym_max(*args: Any, axis: int | tuple[int, ...] | None = None, keepdims: bool = False) -> Any:
    if len(args) == 1 and isinstance(args[0], SymArray):
        return _reduce_op(args[0], "max", axis=axis, keepdims=keepdims)
    if len(args) == 2 and (isinstance(args[0], SymArray) or isinstance(args[1], SymArray)):
        return sym_maximum(args[0], args[1])
    return builtins.max(*args)


# ---------------------------------------------------------------------------
# Spec expression rendering from captured `SymArray`
# ---------------------------------------------------------------------------


def _lower_symarray_to_ensures(
    out_arr: SymArray,
    output_name: str,
    *,
    old_bufs: set[str] | None = None,
) -> tuple[str, tuple[int, ...], list[str]]:
    """Lower a captured `SymArray` into `(output_ty, output_shape, ensure_exprs)`."""
    _reset_var_counter()
    if out_arr.dtype == "bool":
        out_arr = out_arr.astype("u8")
    out_ty = out_arr.dtype
    shape = out_arr.shape
    wrap = old_bufs or set()
    if not shape:
        rhs = _wrap_old_for_bufs(out_arr.elem(()), wrap)
        return out_ty, (), [f"{output_name}[0] == {rhs.render()}"]
    if len(shape) == 1:
        iv = SymExpr("var", "u32", ("i",))
        rhs = _wrap_old_for_bufs(out_arr.elem((iv,)), wrap)
        return out_ty, shape, [f"for i in 0..{shape[0]}: {output_name}[i] == {rhs.render()}"]
    vars_ = [SymExpr("var", "u32", (f"i{ax}",)) for ax in range(len(shape))]
    rhs = _wrap_old_for_bufs(out_arr.elem(tuple(vars_)), wrap)
    lhs_idx = _linear_index(shape, tuple(vars_))
    prefix = " ".join(f"for i{ax} in 0..{dim}:" for ax, dim in enumerate(shape))
    return out_ty, shape, [f"{prefix} {output_name}[{lhs_idx.render()}] == {rhs.render()}"]


# ---------------------------------------------------------------------------
# Optional PyTorch `torch.export(..., device="meta")` FX-graph lowering
# ---------------------------------------------------------------------------


def _torch_dtype_of(torch: Any, spec_ty: str) -> Any:
    mapping = {
        "u8": torch.uint8,
        "u16": getattr(torch, "uint16", None),
        "u32": getattr(torch, "uint32", None),
        "u64": getattr(torch, "uint64", None),
        "i8": torch.int8,
        "i16": torch.int16,
        "i32": torch.int32,
        "i64": torch.int64,
        "f16": torch.float16,
        "bf16": torch.bfloat16,
        "f32": torch.float32,
    }
    dt = mapping.get(spec_ty)
    if dt is None:
        raise ValueError(f"torch backend does not support dtype {spec_ty!r}")
    return dt


def _spec_ty_of_torch_dtype(torch: Any, dt: Any) -> str:
    pairs = [
        (torch.uint8, "u8"),
        (getattr(torch, "uint16", None), "u16"),
        (getattr(torch, "uint32", None), "u32"),
        (getattr(torch, "uint64", None), "u64"),
        (torch.int8, "i8"),
        (torch.int16, "i16"),
        (torch.int32, "i32"),
        (torch.int64, "i64"),
        (torch.float16, "f16"),
        (torch.bfloat16, "bf16"),
        (torch.float32, "f32"),
    ]
    for td, st in pairs:
        if td is not None and dt == td:
            return st
    raise ValueError(f"unsupported torch dtype in FX graph: {dt!r}")


def _lower_torch_meta(
    mod: Any,
    norm_inputs: dict[str, tuple[int, str, tuple[int, ...], int]],
) -> SymArray | tuple[SymArray, ...]:
    import torch

    meta_args = tuple(
        torch.empty(shape, dtype=_torch_dtype_of(torch, ty), device="meta")
        for _name, (_slot, ty, shape, _count) in norm_inputs.items()
    )
    ep = torch.export.export(mod, meta_args)
    env: dict[Any, Any] = {}
    in_items = list(norm_inputs.items())
    ph_idx = 0

    def _val(x: Any) -> Any:
        if hasattr(x, "op") and x in env:
            return env[x]
        if isinstance(x, (list, tuple)):
            return type(x)(_val(e) for e in x)
        return x

    for node in ep.graph.nodes:
        if node.op == "placeholder":
            if ph_idx >= len(in_items):
                raise ValueError("torch.export module has extra placeholder (parameters/buffers are not supported)")
            name, (_slot, ty, shape, _count) = in_items[ph_idx]
            ph_idx += 1
            env[node] = SymArray.input(name, ty, shape)
        elif node.op == "call_function":
            target_str = str(node.target)
            args = tuple(_val(a) for a in node.args)
            kwargs = {k: _val(v) for k, v in node.kwargs.items()}
            env[node] = _eval_aten_op(torch, target_str, args, kwargs)
        elif node.op == "output":
            res = _val(node.args[0])
            if isinstance(res, (tuple, list)):
                if not res:
                    raise ValueError("torch.export returned empty output")
                if len(res) == 1:
                    res = res[0]
                else:
                    if not all(isinstance(r, SymArray) for r in res):
                        raise ValueError("torch.export tuple output contains non-SymArray element")
                    return tuple(res)
            if not isinstance(res, SymArray):
                raise ValueError(f"torch.export output is not a SymArray: {type(res).__name__}")
            return res
        else:
            raise ValueError(f"unsupported FX node op {node.op!r} ({node.target})")
    raise ValueError("torch.export graph had no output node")


def _eval_aten_op(torch: Any, target: str, args: tuple[Any, ...], kwargs: dict[str, Any]) -> SymArray:
    base = target.split(".")[1] if target.startswith("aten.") else target
    if base == "add":
        alpha = kwargs.get("alpha", 1)
        return args[0] + (args[1] * alpha if alpha != 1 else args[1])
    if base == "sub":
        alpha = kwargs.get("alpha", 1)
        return args[0] - (args[1] * alpha if alpha != 1 else args[1])
    if base == "mul":
        return args[0] * args[1]
    if base == "div":
        mode = kwargs.get("rounding_mode")
        if mode == "trunc" or _is_int_ty(args[0].dtype):
            return args[0] // args[1]
        return args[0] / args[1]
    if base == "floor_divide":
        return args[0] // args[1]
    if base == "remainder":
        return args[0] % args[1]
    if base == "bitwise_and":
        return args[0] & args[1]
    if base == "bitwise_or":
        return args[0] | args[1]
    if base == "bitwise_xor":
        return args[0] ^ args[1]
    if base == "bitwise_left_shift":
        return args[0] << args[1]
    if base == "bitwise_right_shift":
        return args[0] >> args[1]
    if base == "bitwise_not":
        return ~args[0]
    if base == "neg":
        return -args[0]
    if base == "abs":
        return sym_abs(args[0])
    if base == "lt":
        return args[0] < args[1]
    if base == "le":
        return args[0] <= args[1]
    if base == "gt":
        return args[0] > args[1]
    if base == "ge":
        return args[0] >= args[1]
    if base == "eq":
        return args[0] == args[1]
    if base == "ne":
        return args[0] != args[1]
    if base == "where":
        return sym_where(args[0], args[1], args[2])
    if base == "minimum":
        return sym_minimum(args[0], args[1])
    if base == "maximum":
        return sym_maximum(args[0], args[1])
    if base == "clamp":
        lo = args[1] if len(args) > 1 else kwargs.get("min")
        hi = args[2] if len(args) > 2 else kwargs.get("max")
        return sym_clip(args[0], lo, hi)
    if base == "clamp_min":
        return sym_maximum(args[0], args[1])
    if base == "clamp_max":
        return sym_minimum(args[0], args[1])
    if base in ("relu", "relu_"):
        return sym_relu(args[0])
    if base == "sum":
        dim = args[1] if len(args) > 1 else kwargs.get("dim")
        keepdim = args[2] if len(args) > 2 else kwargs.get("keepdim", False)
        return sym_sum(args[0], axis=tuple(dim) if isinstance(dim, list) else dim, keepdims=bool(keepdim))
    if base == "prod":
        dim = args[1] if len(args) > 1 else kwargs.get("dim")
        keepdim = args[2] if len(args) > 2 else kwargs.get("keepdim", False)
        return sym_prod(args[0], axis=dim, keepdims=bool(keepdim))
    if base in ("amin", "min"):
        dim = args[1] if len(args) > 1 else kwargs.get("dim")
        keepdim = args[2] if len(args) > 2 else kwargs.get("keepdim", False)
        return sym_min(args[0], axis=tuple(dim) if isinstance(dim, list) else dim, keepdims=bool(keepdim))
    if base in ("amax", "max"):
        dim = args[1] if len(args) > 1 else kwargs.get("dim")
        keepdim = args[2] if len(args) > 2 else kwargs.get("keepdim", False)
        return sym_max(args[0], axis=tuple(dim) if isinstance(dim, list) else dim, keepdims=bool(keepdim))
    if base == "signbit":
        return sym_signbit(args[0])
    if base == "sqrt":
        return sym_sqrt(args[0])
    if base == "rsqrt":
        return sym_rsqrt(args[0])
    if base == "exp":
        return sym_exp(args[0])
    if base == "exp2":
        return sym_exp2(args[0])
    if base == "sigmoid":
        return sym_sigmoid(args[0])
    if base == "floor":
        return sym_floor(args[0])
    if base == "ceil":
        return sym_ceil(args[0])
    if base == "trunc":
        return sym_trunc(args[0])
    if base == "round":
        return sym_round(args[0])
    if base == "slice":
        x = args[0]
        dim = int(args[1]) if len(args) > 1 else 0
        start = args[2] if len(args) > 2 else None
        end = args[3] if len(args) > 3 else None
        step = args[4] if len(args) > 4 else 1
        if end is not None and int(end) >= 2**60:
            end = None
        idx = [slice(None)] * x.ndim
        idx[dim] = slice(start, end, step)
        return x[tuple(idx)]
    if base == "select":
        x, dim, index = args[0], int(args[1]), int(args[2])
        idx: list[Any] = [slice(None)] * x.ndim
        idx[dim] = index
        return x[tuple(idx)]
    if base in ("view", "reshape"):
        return args[0].reshape(args[1])
    if base == "_to_copy":
        dt = kwargs.get("dtype")
        if dt is None:
            return args[0]
        return args[0].astype(_spec_ty_of_torch_dtype(torch, dt))
    raise ValueError(f"unsupported aten op in torch.export graph: {target}")


# ---------------------------------------------------------------------------
# Spec.lean expression parser & exact concrete evaluator (for cross-check)
# ---------------------------------------------------------------------------

_SPEC_SYMS = [
    "..", "<<", ">>", "<=", ">=", "==", "!=", "&&", "||",
    "+", "-", "*", "/", "%", "&", "|", "^", "~", "!", "<", ">",
    "?", ":", "(", ")", "[", "]", ",", "=",
]

_SPEC_LEVELS = [
    ("||",),
    ("&&",),
    ("|",),
    ("^",),
    ("&",),
    ("==", "!="),
    ("<", "<=", ">", ">="),
    ("<<", ">>"),
    ("+", "-"),
    ("*", "/", "%"),
]


def _tokenize_spec(text: str) -> list[tuple[str, Any]]:
    toks: list[tuple[str, Any]] = []
    i = 0
    n = len(text)
    while i < n:
        c = text[i]
        if c.isspace():
            i += 1
            continue
        if c == "#":
            break
        if c.isdigit():
            if c == "0" and i + 1 < n and text[i + 1] in ("x", "X"):
                j = i + 2
                while j < n and (text[j].isalnum() or text[j] == "_"):
                    j += 1
                toks.append(("num", int(text[i:j], 16)))
                i = j
                continue
            j = i
            while j < n and text[j].isdigit():
                j += 1
            is_flt = False
            if j + 1 < n and text[j] == "." and text[j + 1].isdigit():
                is_flt = True
                j += 1
                while j < n and text[j].isdigit():
                    j += 1
            if j < n and text[j] in ("e", "E"):
                is_flt = True
                j += 1
                if j < n and text[j] in ("+", "-"):
                    j += 1
                while j < n and text[j].isdigit():
                    j += 1
            if j < n and text[j] == "f":
                is_flt = True
                j += 1
            raw = text[i:j]
            if is_flt:
                toks.append(("flit", raw[:-1] if raw.endswith("f") else raw))
            else:
                toks.append(("num", int(raw)))
            i = j
            continue
        if c.isalpha() or c == "_":
            j = i + 1
            while j < n and (text[j].isalnum() or text[j] == "_"):
                j += 1
            toks.append(("id", text[i:j]))
            i = j
            continue
        matched = None
        for s in _SPEC_SYMS:
            if text.startswith(s, i):
                matched = s
                break
        if matched is None:
            raise ValueError(f"unexpected character {c!r} in spec expression {text!r}")
        toks.append(("sym", matched))
        i += len(matched)
    return toks


class _SpecParser:
    def __init__(self, toks: list[tuple[str, Any]]) -> None:
        self.toks = toks
        self.pos = 0

    def peek(self) -> tuple[str, Any] | None:
        return self.toks[self.pos] if self.pos < len(self.toks) else None

    def advance(self) -> tuple[str, Any]:
        tok = self.toks[self.pos]
        self.pos += 1
        return tok

    def expect_sym(self, s: str) -> None:
        tok = self.peek()
        if tok != ("sym", s):
            raise ValueError(f"expected {s!r}, got {tok!r}")
        self.advance()

    def parse_cond(self) -> tuple[list[tuple[str, Any, Any]], Any]:
        loops: list[tuple[str, Any, Any]] = []
        while self.peek() == ("id", "for"):
            self.advance()
            kind, vname = self.advance()
            if kind != "id":
                raise ValueError(f"expected loop variable, got {vname!r}")
            if self.advance() != ("id", "in"):
                raise ValueError("expected 'in' in for clause")
            lo = self.parse_expr()
            self.expect_sym("..")
            hi = self.parse_expr()
            self.expect_sym(":")
            loops.append((vname, lo, hi))
        body = self.parse_expr()
        if self.peek() is not None:
            raise ValueError(f"unexpected trailing token {self.peek()!r}")
        return loops, body

    def parse_expr(self) -> Any:
        c = self.parse_bin(0)
        if self.peek() == ("sym", "?"):
            self.advance()
            a = self.parse_expr()
            self.expect_sym(":")
            b = self.parse_expr()
            return ("cond", c, a, b)
        return c

    def parse_bin(self, lvl: int) -> Any:
        if lvl >= len(_SPEC_LEVELS):
            return self.parse_unary()
        ops = _SPEC_LEVELS[lvl]
        left = self.parse_bin(lvl + 1)
        while (tok := self.peek()) is not None and tok[0] == "sym" and tok[1] in ops:
            self.advance()
            right = self.parse_bin(lvl + 1)
            left = ("bin", tok[1], left, right)
        return left

    def parse_unary(self) -> Any:
        tok = self.peek()
        if tok is not None and tok[0] == "sym" and tok[1] in ("-", "!", "~"):
            self.advance()
            return ("un", tok[1], self.parse_unary())
        return self.parse_primary()

    def parse_primary(self) -> Any:
        tok = self.peek()
        if tok is None:
            raise ValueError("unexpected end of spec expression")
        kind, val = tok
        if kind == "num":
            self.advance()
            return ("num", val)
        if kind == "flit":
            self.advance()
            return ("flit", val)
        if tok == ("sym", "("):
            self.advance()
            e = self.parse_expr()
            self.expect_sym(")")
            return e
        if kind == "id":
            self.advance()
            if self.peek() == ("sym", "["):
                self.advance()
                ix = self.parse_expr()
                self.expect_sym("]")
                return ("index", val, ix)
            if self.peek() == ("sym", "("):
                self.advance()
                args: list[Any] = []
                if self.peek() != ("sym", ")"):
                    args.append(self.parse_expr())
                    while self.peek() == ("sym", ","):
                        self.advance()
                        args.append(self.parse_expr())
                self.expect_sym(")")
                if val == "old":
                    if len(args) != 1:
                        raise ValueError("old takes one argument")
                    return ("old", args[0])
                return ("call", val, args)
            return ("var", val)
        raise ValueError(f"unexpected token {tok!r}")


def _mask_int(val: int, w: int) -> int:
    return val & ((1 << w) - 1)


def _signed_val(bits: int, w: int) -> int:
    bits &= (1 << w) - 1
    return bits - (1 << w) if bits >= (1 << (w - 1)) else bits


def _is_spec_lit(node: Any) -> bool:
    if node[0] in ("num", "flit"):
        return True
    return node[0] == "un" and node[1] == "-" and node[2][0] in ("num", "flit")


def _literal_as(ty: str, node: Any) -> tuple[str, int] | None:
    if _is_int_ty(ty):
        w = _ty_bits(ty)
        signed = _is_signed_int_ty(ty)
        if node[0] == "num":
            n = int(node[1])
            limit = 1 << (w - 1) if signed else 1 << w
            return (ty, n & ((1 << w) - 1)) if n < limit else None
        if node[0] == "un" and node[1] == "-" and node[2][0] == "num" and signed:
            n = int(node[2][1])
            return (ty, ((1 << w) - n) & ((1 << w) - 1)) if n <= (1 << (w - 1)) else None
        return None
    if _is_flt_ty(ty):
        if node[0] == "num":
            return (ty, _flt_bits_of(ty, float(node[1])))
        if node[0] == "flit":
            return (ty, _flt_bits_of(ty, float(node[1])))
        if node[0] == "un" and node[1] == "-" and node[2][0] in ("num", "flit"):
            return (ty, _flt_bits_of(ty, -float(node[2][1])))
        return None
    return None


def _flt_minmax(is_max: bool, propagate_nan: bool, ty: str, a_bits: int, b_bits: int) -> int:
    na = _flt_is_nan(ty, a_bits)
    nb = _flt_is_nan(ty, b_bits)
    if propagate_nan:
        if na or nb:
            return _flt_qnan(ty)
        if _flt_is_zero(ty, a_bits) and _flt_is_zero(ty, b_bits):
            neg_a, neg_b = _flt_neg(ty, a_bits), _flt_neg(ty, b_bits)
            if is_max:
                return _flt_signbit_mask(ty) if (neg_a and neg_b) else 0
            return _flt_signbit_mask(ty) if (neg_a or neg_b) else 0
        va, vb = _flt_val_of(ty, a_bits), _flt_val_of(ty, b_bits)
        return a_bits if ((va > vb) if is_max else (va < vb)) else b_bits
    if na:
        return b_bits
    if nb:
        return a_bits
    va, vb = _flt_val_of(ty, a_bits), _flt_val_of(ty, b_bits)
    return a_bits if ((va > vb) if is_max else (va < vb)) else b_bits


def _eval_spec_node(
    node: Any,
    bufs: dict[str, tuple[str, list[int]]],
    vars_: dict[str, tuple[str, int]],
    old_bufs: dict[str, tuple[str, list[int]]] | None = None,
) -> tuple[str, int]:
    """Evaluate a parsed `Spec.lean` expression to `(ty, raw_bit_pattern)`."""
    tag = node[0]

    def _pair(x: Any, y: Any) -> tuple[tuple[str, int], tuple[str, int]]:
        if _is_spec_lit(x) and not _is_spec_lit(y):
            b = _eval_spec_node(y, bufs, vars_, old_bufs)
            return _as(b[0], x), b
        a = _eval_spec_node(x, bufs, vars_, old_bufs)
        return a, _as(a[0], y)

    def _as(ty: str, x: Any) -> tuple[str, int]:
        if _is_spec_lit(x):
            lit = _literal_as(ty, x)
            if lit is not None:
                return lit
        v = _eval_spec_node(x, bufs, vars_, old_bufs)
        if x[0] == "var" and x[1] in vars_ and _is_int_ty(ty):
            vt, vn = vars_[x[1]]
            if _is_int_ty(vt) and not _is_signed_int_ty(vt):
                w = _ty_bits(ty)
                lim = 1 << (w - 1) if _is_signed_int_ty(ty) else 1 << w
                if vn < lim:
                    return (ty, vn & ((1 << w) - 1))
        if v[0] != ty:
            raise ValueError(f"spec type mismatch: expected {ty}, got {v[0]}")
        return v

    def _nat_of(x: Any) -> int:
        ty, val = _eval_spec_node(x, bufs, vars_, old_bufs)
        if not _is_int_ty(ty):
            raise ValueError("loop bound must be an integer")
        w = _ty_bits(ty)
        if _is_signed_int_ty(ty) and _signed_val(val, w) < 0:
            raise ValueError("loop bound must be non-negative")
        return val

    if tag == "num":
        n = int(node[1])
        return ("u32" if n < (1 << 32) else "u64", n)
    if tag == "flit":
        return ("f32", _f32_to_bits(float(node[1])))
    if tag == "var":
        name = node[1]
        if name in vars_:
            return vars_[name]
        if name in bufs:
            ty, data = bufs[name]
            return (ty, data[0] if data else 0)
        raise ValueError(f"unknown spec variable or buffer {name!r}")
    if tag == "index":
        bname, ix_node = node[1], node[2]
        if bname not in bufs:
            raise ValueError(f"unknown buffer {bname!r}")
        ty, data = bufs[bname]
        ity, ival = _eval_spec_node(ix_node, bufs, vars_, old_bufs)
        if not _is_int_ty(ity):
            raise ValueError("index must be an integer")
        return (ty, data[ival] if 0 <= ival < len(data) else 0)
    if tag == "old":
        src_bufs = old_bufs if old_bufs is not None else bufs
        return _eval_spec_node(node[1], src_bufs, vars_, src_bufs)
    if tag == "un":
        op, x = node[1], node[2]
        if op == "-" and x[0] == "flit":
            return ("f32", _f32_to_bits(-float(x[1])))
        vty, vval = _eval_spec_node(x, bufs, vars_, old_bufs)
        if op == "-":
            if _is_int_ty(vty):
                w = _ty_bits(vty)
                return (vty, (-vval) & ((1 << w) - 1))
            if _is_flt_ty(vty):
                return (vty, vval ^ _flt_signbit_mask(vty))
        if op == "~" and _is_int_ty(vty):
            w = _ty_bits(vty)
            return (vty, (~vval) & ((1 << w) - 1))
        if op == "!" and vty == "bool":
            return ("bool", 0 if (vval & 1) else 1)
        raise ValueError(f"unsupported unary op {op!r} on {vty}")
    if tag == "cond":
        cty, cval = _eval_spec_node(node[1], bufs, vars_, old_bufs)
        if cty != "bool":
            raise ValueError("ternary condition must be bool")
        a, b = _pair(node[2], node[3])
        return a if (cval & 1) else b
    if tag == "bin":
        op = node[1]
        (aty, aval), (_bty, bval) = _pair(node[2], node[3])
        if op == "&&":
            return ("bool", 1 if ((aval & 1) and (bval & 1)) else 0)
        if op == "||":
            return ("bool", 1 if ((aval & 1) or (bval & 1)) else 0)
        if op == "==":
            return ("bool", 1 if aval == bval else 0)
        if op == "!=":
            return ("bool", 1 if aval != bval else 0)
        if _is_int_ty(aty):
            w = _ty_bits(aty)
            signed = _is_signed_int_ty(aty)
            sa = _signed_val(aval, w) if signed else aval
            sb = _signed_val(bval, w) if signed else bval
            if op == "<":
                return ("bool", 1 if sa < sb else 0)
            if op == "<=":
                return ("bool", 1 if sa <= sb else 0)
            if op == ">":
                return ("bool", 1 if sa > sb else 0)
            if op == ">=":
                return ("bool", 1 if sa >= sb else 0)
            if op == "+":
                return (aty, _mask_int(aval + bval, w))
            if op == "-":
                return (aty, _mask_int(aval - bval, w))
            if op == "*":
                return (aty, _mask_int(aval * bval, w))
            if op == "/":
                if sb == 0:
                    raise ValueError("division by zero in spec evaluation")
                q = int(math.trunc(sa / sb)) if signed else (sa // sb)
                return (aty, _mask_int(q, w))
            if op == "%":
                if sb == 0:
                    raise ValueError("modulo by zero in spec evaluation")
                r = sa - int(math.trunc(sa / sb)) * sb if signed else (sa % sb)
                return (aty, _mask_int(r, w))
            if op == "&":
                return (aty, _mask_int(aval & bval, w))
            if op == "|":
                return (aty, _mask_int(aval | bval, w))
            if op == "^":
                return (aty, _mask_int(aval ^ bval, w))
            if op == "<<":
                sh = bval % w
                return (aty, _mask_int(aval << sh, w))
            if op == ">>":
                sh = bval % w
                return (aty, _mask_int(sa >> sh, w))
        if _is_flt_ty(aty):
            if _flt_is_nan(aty, aval) or _flt_is_nan(aty, bval):
                if op in ("<", "<=", ">", ">="):
                    return ("bool", 0)
                return (aty, _flt_qnan(aty))
            fa, fb = _flt_val_of(aty, aval), _flt_val_of(aty, bval)
            if op == "<":
                return ("bool", 1 if fa < fb else 0)
            if op == "<=":
                return ("bool", 1 if fa <= fb else 0)
            if op == ">":
                return ("bool", 1 if fa > fb else 0)
            if op == ">=":
                return ("bool", 1 if fa >= fb else 0)
            with np.errstate(all="ignore"):
                if aty == "f16":
                    na, nb = np.float16(fa), np.float16(fb)
                    res = {"+": na + nb, "-": na - nb, "*": na * nb, "/": na / nb}[op]
                    return (aty, _f16_to_bits(float(res)))
                na, nb = np.float32(fa), np.float32(fb)
                res = {"+": na + nb, "-": na - nb, "*": na * nb, "/": na / nb}[op]
                return (aty, _flt_bits_of(aty, float(res)))
        raise ValueError(f"unsupported binary op {op!r} on {aty}")
    if tag == "call":
        fn, args = node[1], node[2]
        if fn in ("sum", "prod", "min_over", "max_over") and len(args) == 4 and args[0][0] == "var":
            kname = args[0][1]
            lo = _nat_of(args[1])
            hi = _nat_of(args[2])
            body = args[3]
            if fn in ("min_over", "max_over") and lo >= hi:
                raise ValueError(f"{fn} requires a non-empty range")
            acc: tuple[str, int] | None = None
            for j in range(lo, hi):
                jty = "u32" if j < (1 << 32) else "u64"
                v = _eval_spec_node(body, bufs, {**vars_, kname: (jty, j)}, old_bufs)
                if acc is None:
                    acc = v
                else:
                    aty, aval = acc
                    if aty != v[0]:
                        raise ValueError(f"{fn} term type mismatch: {aty} vs {v[0]}")
                    if fn == "sum":
                        if _is_int_ty(aty):
                            acc = (aty, _mask_int(aval + v[1], _ty_bits(aty)))
                        else:
                            fa, fb = _flt_val_of(aty, aval), _flt_val_of(aty, v[1])
                            with np.errstate(all="ignore"):
                                if aty == "f16":
                                    acc = (aty, _f16_to_bits(float(np.float16(fa) + np.float16(fb))))
                                else:
                                    acc = (aty, _flt_bits_of(aty, float(np.float32(fa) + np.float32(fb))))
                    elif fn == "prod":
                        acc = (aty, _mask_int(aval * v[1], _ty_bits(aty)))
                    else:
                        w = _ty_bits(aty)
                        signed = _is_signed_int_ty(aty)
                        sa = _signed_val(aval, w) if signed else aval
                        sb = _signed_val(v[1], w) if signed else v[1]
                        if fn == "min_over":
                            acc = (aty, aval if sa < sb else v[1])
                        else:
                            acc = (aty, v[1] if sa < sb else aval)
            if acc is not None:
                return acc
            if fn == "sum":
                return ("u32", 0)
            # Empty prod: infer body integer type
            jty = "u32" if lo < (1 << 32) else "u64"
            v0 = _eval_spec_node(body, bufs, {**vars_, kname: (jty, lo)}, old_bufs)
            if not _is_int_ty(v0[0]):
                raise ValueError("prod of non-integers")
            return (v0[0], 1)
        if fn in ("min", "max") and len(args) == 2:
            (aty, aval), (_bty, bval) = _pair(args[0], args[1])
            w = _ty_bits(aty)
            signed = _is_signed_int_ty(aty)
            sa = _signed_val(aval, w) if signed else aval
            sb = _signed_val(bval, w) if signed else bval
            return (aty, aval if (sa < sb if fn == "min" else sa > sb) else bval)
        if fn == "select" and len(args) == 3:
            return _eval_spec_node(("cond", args[0], args[1], args[2]), bufs, vars_, old_bufs)
        if fn == "fabs" and len(args) == 1:
            aty, aval = _eval_spec_node(args[0], bufs, vars_, old_bufs)
            return (aty, aval & _flt_abs_mask(aty))
        if fn in ("fmin", "fmax", "fmin_nan", "fmax_nan") and len(args) == 2:
            (aty, aval), (_bty, bval) = _pair(args[0], args[1])
            return (aty, _flt_minmax("max" in fn, fn.endswith("_nan"), aty, aval, bval))
        if fn == "fma" and len(args) == 3:
            a = _eval_spec_node(args[0], bufs, vars_, old_bufs)
            b = _as(a[0], args[1])
            c = _as(a[0], args[2])
            fa, fb, fc = _flt_val_of(a[0], a[1]), _flt_val_of(a[0], b[1]), _flt_val_of(a[0], c[1])
            return (a[0], _flt_bits_of(a[0], math.fma(fa, fb, fc) if hasattr(math, "fma") else (fa * fb + fc)))
        if fn in ("exp", "exp2", "rsqrt", "sigmoid") and len(args) == 1:
            aty, aval = _eval_spec_node(args[0], bufs, vars_, old_bufs)
            if _flt_is_nan(aty, aval):
                return (aty, _flt_qnan(aty))
            fv = _flt_val_of(aty, aval)
            with np.errstate(all="ignore"):
                dt = np.float16 if aty == "f16" else np.float32
                nx = dt(fv)
                if fn == "exp":
                    res = np.exp(nx)
                elif fn == "exp2":
                    res = np.exp2(nx)
                elif fn == "rsqrt":
                    res = dt(1.0) / np.sqrt(nx)
                else:
                    res = dt(1.0) / (dt(1.0) + np.exp(-nx))
                if np.isnan(res):
                    return (aty, _flt_qnan(aty))
                return (aty, _flt_bits_of(aty, float(res)))
        if fn in ("floor", "ceil", "trunc", "round", "rint", "sqrt", "saturate") and len(args) == 1:
            aty, aval = _eval_spec_node(args[0], bufs, vars_, old_bufs)
            if _flt_is_nan(aty, aval):
                return (aty, 0 if fn == "saturate" else _flt_qnan(aty))
            fv = _flt_val_of(aty, aval)
            if fn == "saturate":
                return (aty, _flt_bits_of(aty, 0.0 if fv <= 0.0 else (1.0 if fv >= 1.0 else fv)))
            if fn == "sqrt":
                return (aty, _flt_qnan(aty) if fv < 0 else _flt_bits_of(aty, math.sqrt(fv)))
            if math.isinf(fv):
                return (aty, aval)
            if fn == "floor":
                r = float(math.floor(fv))
            elif fn == "ceil":
                r = float(math.ceil(fv))
            elif fn == "trunc":
                r = float(math.trunc(fv))
            elif fn == "rint":
                r = float(round(fv))
            else:
                r = float(math.copysign(math.floor(abs(fv) + 0.5), fv))
            if r == 0.0 and _flt_neg(aty, aval):
                return (aty, _flt_signbit_mask(aty))
            return (aty, _flt_bits_of(aty, r))
        if fn == "bits" and len(args) == 1:
            aty, aval = _eval_spec_node(args[0], bufs, vars_, old_bufs)
            return (f"u{_ty_bits(aty)}", aval)
        if fn == "signbit" and len(args) == 1:
            aty, aval = _eval_spec_node(args[0], bufs, vars_, old_bufs)
            return ("bool", 1 if _flt_neg(aty, aval) else 0)
        if fn == "bitcast" and len(args) == 2 and args[0][0] == "var":
            to = args[0][1]
            if to not in SPEC_TYPES:
                raise ValueError(f"bitcast: unknown target type {to}")
            aty, aval = _eval_spec_node(args[1], bufs, vars_, old_bufs)
            if _ty_bits(aty) != _ty_bits(to):
                raise ValueError(f"bitcast width mismatch: {aty} -> {to}")
            return (to, aval)
        if fn in SPEC_TYPES and len(args) == 1:
            if _is_spec_lit(args[0]):
                lit = _literal_as(fn, args[0])
                if lit is not None:
                    return lit
            aty, aval = _eval_spec_node(args[0], bufs, vars_, old_bufs)
            if aty == fn:
                return (fn, aval)
            if aty == "bool" and _is_int_ty(fn):
                return (fn, aval & 1)
            if _is_int_ty(aty) and _is_int_ty(fn):
                wa, wb = _ty_bits(aty), _ty_bits(fn)
                if wa < wb and _is_signed_int_ty(aty):
                    return (fn, _mask_int(_signed_val(aval, wa), wb))
                return (fn, _mask_int(aval, wb))
            if _is_int_ty(aty) and _is_flt_ty(fn):
                wa = _ty_bits(aty)
                sv = _signed_val(aval, wa) if _is_signed_int_ty(aty) else aval
                return (fn, _flt_bits_of(fn, float(sv)))
            if _is_flt_ty(aty) and _is_int_ty(fn):
                fv = _flt_val_of(aty, aval)
                return (fn, _mask_int(int(math.trunc(fv)), _ty_bits(fn)))
            if _is_flt_ty(aty) and _is_flt_ty(fn):
                if _flt_is_nan(aty, aval):
                    return (fn, _flt_qnan(fn))
                return (fn, _flt_bits_of(fn, _flt_val_of(aty, aval)))
        raise ValueError(f"unknown spec function {fn!r} with {len(args)} args")
    raise ValueError(f"unknown spec AST node {node!r}")


def _eval_spec_cond(
    cond_text: str,
    bufs: dict[str, tuple[str, list[int]]],
    *,
    old_bufs: dict[str, tuple[str, list[int]]] | None = None,
) -> bool:
    loops, body = _SpecParser(_tokenize_spec(cond_text)).parse_cond()

    def _run(rem: list[tuple[str, Any, Any]], vars_: dict[str, tuple[str, int]]) -> bool:
        if not rem:
            ty, val = _eval_spec_node(body, bufs, vars_, old_bufs)
            if ty != "bool":
                raise ValueError(f"ensure condition is not boolean: {cond_text!r}")
            return bool(val & 1)
        vname, lo_e, hi_e = rem[0]
        _, lo = _eval_spec_node(lo_e, bufs, vars_, old_bufs)
        _, hi = _eval_spec_node(hi_e, bufs, vars_, old_bufs)
        for j in range(lo, hi):
            jty = "u32" if j < (1 << 32) else "u64"
            if not _run(rem[1:], {**vars_, vname: (jty, j)}):
                return False
        return True

    return _run(loops, {})


def _infer_rhs_ty(cond_text: str, in_types: dict[str, str], output_name: str) -> str | None:
    try:
        loops, body = _SpecParser(_tokenize_spec(cond_text)).parse_cond()
    except Exception:
        return None
    if body[0] != "bin" or body[1] != "==":
        return None
    lhs, rhs = body[2], body[3]
    is_out_lhs = (lhs[0] == "index" and lhs[1] == output_name) or (lhs[0] == "var" and lhs[1] == output_name)
    target = rhs if is_out_lhs else lhs
    dummy_bufs = {name: (ty, [0]) for name, ty in in_types.items()}
    dummy_vars = {v: ("u32", 0) for v, _, _ in loops}
    try:
        ty, _ = _eval_spec_node(target, dummy_bufs, dummy_vars)
        return ty if ty in SPEC_TYPES else None
    except Exception:
        return None


# ---------------------------------------------------------------------------
# Concrete sample generation & reference execution (inside isolated worker)
# ---------------------------------------------------------------------------


def _array_to_raw_bits(arr: np.ndarray, ty: str) -> list[int]:
    flat = np.asarray(arr).reshape(-1)
    if _is_int_ty(ty):
        w = _ty_bits(ty)
        mask = (1 << w) - 1
        return [int(v) & mask for v in flat.tolist()]
    if ty == "f32":
        return [int(b) for b in flat.astype(np.float32).view(np.uint32).tolist()]
    if ty == "f16":
        return [int(b) for b in flat.astype(np.float16).view(np.uint16).tolist()]
    if ty == "bf16":
        return [_f32_bits_to_bf16_bits(int(b)) for b in flat.astype(np.float32).view(np.uint32).tolist()]
    raise ValueError(f"unsupported spec dtype: {ty}")


def _generate_sample_inputs(
    norm_inputs: dict[str, tuple[int, str, tuple[int, ...], int]],
    sample_idx: int,
    seed: int,
) -> dict[str, np.ndarray]:
    rng = np.random.default_rng(seed * 1000003 + sample_idx * 7919 + 1)
    out: dict[str, np.ndarray] = {}
    mode = sample_idx % 3
    for name, (_slot, ty, shape, count) in norm_inputs.items():
        if _is_int_ty(ty):
            w = _ty_bits(ty)
            signed = _is_signed_int_ty(ty)
            dt = _NP_DTYPE_MAP[ty]
            if mode == 0:
                lo, hi = (-8, 9) if signed else (1, 9)
                arr = rng.integers(lo, hi, size=shape, dtype=np.int64).astype(dt)
            elif mode == 1:
                if signed:
                    pool = np.array([-(1 << min(w - 1, 15)), -3, -1, 0, 1, 2, 7, (1 << min(w - 1, 15)) - 1], dtype=np.int64)
                    arr = rng.choice(pool, size=shape).astype(dt)
                else:
                    pool = np.array([0, 1, 2, 3, 7, 15, (1 << min(w, 16)) - 1], dtype=np.uint64)
                    arr = rng.choice(pool, size=shape).astype(dt)
            else:
                if signed:
                    lo = -(1 << (w - 1))
                    hi = (1 << (w - 1)) - 1
                    arr = rng.integers(max(lo, -(1 << 31)), min(hi, (1 << 31) - 1), size=shape, dtype=np.int64).astype(dt)
                else:
                    hi = min((1 << w) - 1, (1 << 32) - 1)
                    arr = rng.integers(1, hi, size=shape, dtype=np.uint64).astype(dt)
            out[name] = arr
        else:
            dt = np.float16 if ty == "f16" else np.float32
            if mode == 0:
                vals = rng.integers(-8, 9, size=shape).astype(dt) * dt(0.5)
            elif mode == 1:
                pool = np.array([-3.5, -1.0, -0.5, -0.0, 0.0, 0.25, 1.0, 2.5, 4.0], dtype=dt)
                vals = rng.choice(pool, size=shape).astype(dt)
            else:
                vals = (rng.uniform(-4.0, 4.0, size=shape)).astype(dt)
            if ty == "bf16":
                # Quantize concrete inputs to exact bf16 representable f32 values.
                bits = vals.view(np.uint32).reshape(-1)
                qbits = np.array([_bf16_bits_to_f32_bits(_f32_bits_to_bf16_bits(int(b))) for b in bits], dtype=np.uint32)
                vals = qbits.view(np.float32).reshape(shape)
            out[name] = vals
    return out


def _make_sym_namespace() -> dict[str, Any]:
    ns: dict[str, Any] = {
        "np": np,
        "numpy": np,
        "SymArray": SymArray,
        "where": sym_where,
        "select": sym_where,
        "abs": sym_abs,
        "fabs": sym_fabs,
        "minimum": sym_minimum,
        "maximum": sym_maximum,
        "fmin": sym_fmin,
        "fmax": sym_fmax,
        "fmin_nan": sym_fmin_nan,
        "fmax_nan": sym_fmax_nan,
        "clip": sym_clip,
        "clamp": sym_clip,
        "relu": sym_relu,
        "fma": sym_fma,
        "sqrt": sym_sqrt,
        "rsqrt": sym_rsqrt,
        "exp": sym_exp,
        "exp2": sym_exp2,
        "sigmoid": sym_sigmoid,
        "floor": sym_floor,
        "ceil": sym_ceil,
        "trunc": sym_trunc,
        "round": sym_round,
        "rint": sym_rint,
        "saturate": sym_saturate,
        "signbit": sym_signbit,
        "bitcast": sym_bitcast,
        "sum": sym_sum,
        "prod": sym_prod,
        "min": sym_min,
        "max": sym_max,
    }
    for ty in SPEC_TYPES:
        ns[ty] = (lambda x, _ty=ty: x.astype(_ty) if isinstance(x, SymArray) else _NP_DTYPE_MAP[_ty].type(x))
    return ns


def _make_concrete_namespace() -> dict[str, Any]:
    def _c_relu(x: Any) -> Any:
        arr = np.asarray(x)
        if np.issubdtype(arr.dtype, np.unsignedinteger):
            return arr
        return np.maximum(arr, arr.dtype.type(0))

    def _c_where(c: Any, x: Any, y: Any) -> Any:
        return np.where(c, x, y)

    def _c_sum(x: Any, *args: Any, **kwargs: Any) -> Any:
        return np.sum(x, *args, **kwargs) if isinstance(x, np.ndarray) else builtins.sum(x, *args)

    def _c_prod(x: Any, *args: Any, **kwargs: Any) -> Any:
        return np.prod(x, *args, **kwargs) if isinstance(x, np.ndarray) else math.prod(x)

    def _c_min(*args: Any, **kwargs: Any) -> Any:
        if len(args) == 1 and isinstance(args[0], np.ndarray):
            return np.min(args[0], **kwargs)
        if len(args) == 2 and (isinstance(args[0], np.ndarray) or isinstance(args[1], np.ndarray)):
            return np.minimum(args[0], args[1])
        return builtins.min(*args)

    def _c_max(*args: Any, **kwargs: Any) -> Any:
        if len(args) == 1 and isinstance(args[0], np.ndarray):
            return np.max(args[0], **kwargs)
        if len(args) == 2 and (isinstance(args[0], np.ndarray) or isinstance(args[1], np.ndarray)):
            return np.maximum(args[0], args[1])
        return builtins.max(*args)

    def _c_saturate(x: Any) -> Any:
        arr = np.asarray(x)
        out = np.clip(arr, arr.dtype.type(0.0), arr.dtype.type(1.0))
        return np.where(np.isnan(arr), arr.dtype.type(0.0), out)

    def _c_fma(a: Any, b: Any, c: Any) -> Any:
        return np.asarray(a) * np.asarray(b) + np.asarray(c)

    def _c_bitcast(ty: str, x: Any) -> Any:
        arr = np.asarray(x)
        return arr.view(_NP_DTYPE_MAP[ty])

    def _c_rsqrt(x: Any) -> Any:
        arr = np.asarray(x)
        return arr.dtype.type(1.0) / np.sqrt(arr)

    def _c_sigmoid(x: Any) -> Any:
        arr = np.asarray(x)
        return arr.dtype.type(1.0) / (arr.dtype.type(1.0) + np.exp(-arr))

    ns: dict[str, Any] = {
        "np": np,
        "numpy": np,
        "where": _c_where,
        "select": _c_where,
        "abs": np.abs,
        "fabs": np.fabs,
        "minimum": np.minimum,
        "maximum": np.maximum,
        "fmin": np.fmin,
        "fmax": np.fmax,
        "fmin_nan": np.minimum,
        "fmax_nan": np.maximum,
        "clip": np.clip,
        "clamp": np.clip,
        "relu": _c_relu,
        "fma": _c_fma,
        "sqrt": np.sqrt,
        "rsqrt": _c_rsqrt,
        "exp": np.exp,
        "exp2": np.exp2,
        "sigmoid": _c_sigmoid,
        "floor": np.floor,
        "ceil": np.ceil,
        "trunc": np.trunc,
        "round": np.round,
        "rint": np.rint,
        "saturate": _c_saturate,
        "signbit": np.signbit,
        "bitcast": _c_bitcast,
        "sum": _c_sum,
        "prod": _c_prod,
        "min": _c_min,
        "max": _c_max,
    }
    for ty in SPEC_TYPES:
        ns[ty] = (lambda x, _ty=ty: np.asarray(x).astype(_NP_DTYPE_MAP[_ty]))
    return ns


def _resolve_user_target(fn_source: str, ns: dict[str, Any]) -> tuple[str, Any]:
    """Execute `fn_source` in `ns` and return `(kind, target)` where `kind` is `'fn'` or `'torch_module'`."""
    base_keys = set(ns.keys())
    src = textwrap.dedent(fn_source).strip()
    if not src:
        raise ValueError("fn_source is empty")
    try:
        # Allow bare lambda/expression as well as def/class statements.
        val = eval(compile(src, "<refcapture>", "eval"), ns)  # noqa: S307
        if callable(val):
            return ("fn", val)
    except SyntaxError:
        pass
    exec(compile(src, "<refcapture>", "exec"), ns)  # noqa: S102
    new_items = [(k, ns[k]) for k in ns if k not in base_keys and not k.startswith("_")]

    # Check if a torch.nn.Module instance or subclass was defined.
    torch_mod = sys.modules.get("torch")
    nn_module = getattr(getattr(torch_mod, "nn", None), "Module", None) if torch_mod is not None else None
    if nn_module is not None:
        for _k, v in new_items:
            if isinstance(v, nn_module):
                return ("torch_module", v)
        for _k, v in new_items:
            if isinstance(v, type) and issubclass(v, nn_module) and v is not nn_module:
                return ("torch_module", v())

    for preferred in ("ref", "reference", "forward", "fn"):
        if preferred in ns and preferred not in base_keys and callable(ns[preferred]):
            return ("fn", ns[preferred])
    callables = [v for _k, v in new_items if callable(v) and not isinstance(v, type)]
    if callables:
        return ("fn", callables[-1])
    raise ValueError("fn_source must define a callable reference function or torch.nn.Module")


def _to_numpy_out(val: Any) -> np.ndarray:
    if hasattr(val, "detach"):
        t = val.detach().cpu()
        if str(getattr(t, "dtype", "")) == "torch.bfloat16":
            import torch

            return t.to(torch.float32).numpy()
        return t.numpy()
    return np.asarray(val)


def _worker_run_capture(payload: dict[str, Any]) -> dict[str, Any]:
    fn_source: str = payload["fn_source"]
    raw_inputs: dict[str, list[Any]] = payload["inputs"]
    norm_inputs = {
        name: (int(slot), str(ty), tuple(int(d) for d in shape), int(count))
        for name, (slot, ty, shape, count) in raw_inputs.items()
    }
    output_name: str = payload["output_name"]
    inout_names: list[str] = list(payload.get("inout_names") or ())
    backend: str = payload["backend"]
    samples: int = int(payload["samples"])
    seed: int = int(payload["seed"])

    use_torch = False
    if backend == "torch":
        try:
            import torch  # noqa: F401
        except ImportError as exc:
            raise ImportError("backend='torch' requires PyTorch to be installed") from exc
        use_torch = True
    elif backend == "auto":
        if "nn.Module" in fn_source or "torch." in fn_source:
            try:
                import torch  # noqa: F401
                use_torch = True
            except ImportError:
                use_torch = False
    elif backend != "symarray":
        raise ValueError(f"unknown backend {backend!r}; expected 'auto', 'symarray', or 'torch'")

    sym_ns = _make_sym_namespace()
    if use_torch:
        import torch
        sym_ns["torch"] = torch
        sym_ns["nn"] = torch.nn

    kind, target = _resolve_user_target(fn_source, sym_ns)
    sym_args_map: dict[str, SymArray] = {}
    if kind == "torch_module":
        if not use_torch:
            raise ValueError("torch.nn.Module requires backend='torch' or 'auto' with PyTorch installed")
        raw_out: Any = _lower_torch_meta(target, norm_inputs)
        backend_used = "torch_meta"
    else:
        if backend == "torch":
            import torch

            class _FnWrapper(torch.nn.Module):
                def forward(self, *xs: Any) -> Any:
                    return target(*xs)

            raw_out = _lower_torch_meta(_FnWrapper(), norm_inputs)
            backend_used = "torch_meta"
        else:
            sym_args_map = {
                name: SymArray.input(name, ty, shape)
                for name, (_slot, ty, shape, _count) in norm_inputs.items()
            }
            raw_out = target(*sym_args_map.values())
            backend_used = "symarray"

    first_ty = next(iter(norm_inputs.values()))[1]
    mutated_inputs = [nm for nm, sa in sym_args_map.items() if sa._mutated]
    effective_inout = set(inout_names) | set(mutated_inputs)

    def _coerce_out(val: Any) -> SymArray:
        if isinstance(val, SymArray):
            return val
        return SymArray.scalar(val, first_ty)

    def _check_inout_compat(nm: str, arr: SymArray) -> None:
        _slot, in_ty, in_shape, _cnt = norm_inputs[nm]
        eff_ty = "u8" if arr.dtype == "bool" else arr.dtype
        if arr.shape != in_shape:
            raise ValueError(f"inout buffer {nm!r}: output shape {arr.shape} != input shape {in_shape}")
        if eff_ty != in_ty:
            raise ValueError(f"inout buffer {nm!r}: output dtype {eff_ty!r} != input dtype {in_ty!r}")

    resolved: list[tuple[str, SymArray, bool]] = []
    return_mode = "single"
    if raw_out is None:
        if not mutated_inputs:
            raise ValueError("reference function returned None without mutating any input buffer")
        resolved = [(nm, sym_args_map[nm], True) for nm in mutated_inputs]
        return_mode = "none"
    elif isinstance(raw_out, dict):
        if not raw_out:
            raise ValueError("reference function returned an empty dict")
        for nm in mutated_inputs:
            if nm not in raw_out:
                resolved.append((nm, sym_args_map[nm], True))
        for k, v in raw_out.items():
            if not isinstance(k, str) or not k.isidentifier():
                raise UsageError(f"invalid dict output buffer name {k!r}")
            arr = _coerce_out(v)
            if k in norm_inputs:
                if k not in effective_inout:
                    raise UsageError(f"output key {k!r} collides with non-inout input buffer name")
                _check_inout_compat(k, arr)
                resolved.append((k, arr, True))
            else:
                resolved.append((k, arr, False))
        return_mode = "dict"
    elif isinstance(raw_out, (tuple, list)):
        if not raw_out:
            raise ValueError("reference function returned an empty tuple")
        included_mut: set[str] = set()
        for idx, elem in enumerate(raw_out):
            matched_mut = next(
                (nm for nm in mutated_inputs if elem is sym_args_map[nm] and nm not in included_mut),
                None,
            )
            if matched_mut is not None:
                resolved.append((matched_mut, elem, True))
                included_mut.add(matched_mut)
            else:
                out_nm = f"{output_name}_{idx}"
                if out_nm in norm_inputs:
                    raise UsageError(f"output name {out_nm!r} collides with an input buffer name")
                resolved.append((out_nm, _coerce_out(elem), False))
        for nm in reversed(mutated_inputs):
            if nm not in included_mut:
                resolved.insert(0, (nm, sym_args_map[nm], True))
        return_mode = "tuple"
    else:
        arr = _coerce_out(raw_out)
        matched_mut = next((nm for nm in mutated_inputs if raw_out is sym_args_map[nm]), None)
        if matched_mut is not None:
            resolved = [(nm, sym_args_map[nm], True) for nm in mutated_inputs]
            return_mode = "single_inout_mut"
        elif not mutated_inputs and len(inout_names) == 1 and output_name in ("out", inout_names[0]):
            io_nm = inout_names[0]
            _check_inout_compat(io_nm, arr)
            resolved = [(io_nm, arr, True)]
            return_mode = "single_inout_ret"
        else:
            resolved = [(nm, sym_args_map[nm], True) for nm in mutated_inputs]
            if output_name in norm_inputs:
                if output_name not in effective_inout:
                    raise UsageError(f"output_name {output_name!r} collides with an input buffer name")
                _check_inout_compat(output_name, arr)
                resolved.append((output_name, arr, True))
            else:
                resolved.append((output_name, arr, False))
            return_mode = "single"

    ensures: list[str] = []
    outputs_meta: list[dict[str, Any]] = []
    for out_nm, out_arr, is_inout in resolved:
        out_ty, out_shape, out_ensures = _lower_symarray_to_ensures(out_arr, out_nm, old_bufs=effective_inout)
        ensures.extend(out_ensures)
        outputs_meta.append({
            "name": out_nm,
            "ty": out_ty,
            "shape": list(out_shape),
            "count": math.prod(out_shape) if out_shape else 1,
            "is_inout": is_inout,
        })

    first_out = outputs_meta[0]
    checked = _worker_cross_check_inner(
        fn_source,
        norm_inputs,
        ensures,
        samples=samples,
        seed=seed,
        output_name=first_out["name"],
        output_ty=first_out["ty"],
        output_shape=tuple(first_out["shape"]),
        use_torch=(backend_used == "torch_meta"),
        outputs_meta=outputs_meta,
        inout_names=sorted(effective_inout),
        return_mode=return_mode,
    )
    return {
        "ensures": ensures,
        "outputs": outputs_meta,
        "inout_buffers": sorted(effective_inout),
        "output_ty": first_out["ty"],
        "output_shape": list(first_out["shape"]),
        "output_count": int(first_out["count"]),
        "backend_used": backend_used,
        "samples_checked": checked,
    }


def _worker_cross_check_inner(
    fn_source: str,
    norm_inputs: dict[str, tuple[int, str, tuple[int, ...], int]],
    ensure_exprs: list[str],
    *,
    samples: int,
    seed: int,
    output_name: str,
    output_ty: str | None,
    output_shape: tuple[int, ...] | None,
    use_torch: bool,
    outputs_meta: list[dict[str, Any]] | None = None,
    inout_names: list[str] | None = None,
    return_mode: str | None = None,
) -> int:
    if samples < 0:
        raise ValueError(f"samples must be non-negative, got {samples}")
    if samples == 0:
        return 0
    ns = _make_concrete_namespace()
    if use_torch:
        import torch
        ns["torch"] = torch
        ns["nn"] = torch.nn
    kind, target = _resolve_user_target(fn_source, ns)
    in_types = {name: ty for name, (_slot, ty, _shape, _count) in norm_inputs.items()}
    inferred_ty = output_ty
    if inferred_ty is None and ensure_exprs and outputs_meta is None:
        inferred_ty = _infer_rhs_ty(ensure_exprs[0], in_types, output_name)
    meta_by_name = {m["name"]: m for m in (outputs_meta or ())}
    io_set = set(inout_names or ())

    def _encode_out(arr: np.ndarray, expected_ty: str | None, expected_shape: tuple[int, ...] | None, k: int) -> tuple[str, list[int]]:
        cur_ty = expected_ty
        if cur_ty is None:
            cur_ty = _NP_TO_SPEC_TY.get(arr.dtype)
            if cur_ty is None:
                raise ValueError(f"cannot map concrete reference output dtype {arr.dtype!r} to a Spec type")
        if expected_shape is not None and arr.shape != expected_shape:
            raise ValueError(
                f"cross-check sample {k}: concrete reference shape {arr.shape} != captured shape {expected_shape}"
            )
        if cur_ty == "u8" and arr.dtype == np.bool_:
            bits = [1 if bool(v) else 0 for v in arr.reshape(-1).tolist()]
        else:
            bits = _array_to_raw_bits(arr, cur_ty)
        return cur_ty, bits

    for k in range(samples):
        sample_arrays = _generate_sample_inputs(norm_inputs, k, seed)
        old_bufs: dict[str, tuple[str, list[int]]] = {
            name: (ty, _array_to_raw_bits(sample_arrays[name], ty))
            for name, (_slot, ty, _shape, _count) in norm_inputs.items()
        }
        call_arrays = {name: arr.copy() for name, arr in sample_arrays.items()}

        with np.errstate(over="ignore", under="ignore", invalid="ignore", divide="ignore"):
            if kind == "torch_module" or use_torch:
                import torch

                t_args = [
                    torch.from_numpy(call_arrays[name]).to(_torch_dtype_of(torch, ty))
                    for name, (_slot, ty, _shape, _count) in norm_inputs.items()
                ]
                with torch.no_grad():
                    raw_ret = target(*t_args)
                for (name, (_slot, ty, _shape, _count)), targ in zip(norm_inputs.items(), t_args, strict=True):
                    call_arrays[name] = _to_numpy_out(targ)
            else:
                args = [call_arrays[name] for name in norm_inputs]
                raw_ret = target(*args)

        bufs: dict[str, tuple[str, list[int]]] = {
            name: (ty, _array_to_raw_bits(call_arrays[name], ty))
            for name, (_slot, ty, _shape, _count) in norm_inputs.items()
        }

        if raw_ret is None:
            pass
        elif isinstance(raw_ret, dict):
            for key, val in raw_ret.items():
                arr = _to_numpy_out(val)
                m = meta_by_name.get(str(key))
                ety = m["ty"] if m else None
                eshape = tuple(m["shape"]) if m else None
                bufs[str(key)] = _encode_out(arr, ety, eshape, k)
        elif isinstance(raw_ret, (tuple, list)):
            non_io_metas = [m for m in (outputs_meta or ()) if not m.get("is_inout")]
            for idx, val in enumerate(raw_ret):
                arr = _to_numpy_out(val)
                if outputs_meta is not None and idx < len(outputs_meta):
                    # Find matching metadata entry: prefer explicit tuple index name if present
                    t_name = f"{output_name}_{idx}"
                    if t_name in meta_by_name:
                        m = meta_by_name[t_name]
                    elif idx < len(non_io_metas):
                        m = non_io_metas[idx]
                    else:
                        m = outputs_meta[idx]
                    bufs[m["name"]] = _encode_out(arr, m["ty"], tuple(m["shape"]), k)
                else:
                    t_name = f"{output_name}_{idx}"
                    bufs[t_name] = _encode_out(arr, None, None, k)
        else:
            arr = _to_numpy_out(raw_ret)
            if return_mode == "single_inout_mut":
                pass
            elif return_mode == "single_inout_ret" and outputs_meta:
                m = outputs_meta[0]
                bufs[m["name"]] = _encode_out(arr, m["ty"], tuple(m["shape"]), k)
            else:
                if outputs_meta is not None:
                    non_io = [m for m in outputs_meta if not m.get("is_inout")]
                    target_m = non_io[-1] if non_io else outputs_meta[-1]
                    bufs[target_m["name"]] = _encode_out(arr, target_m["ty"], tuple(target_m["shape"]), k)
                elif len(io_set) == 1 and output_name in ("out", next(iter(io_set))):
                    io_nm = next(iter(io_set))
                    bufs[io_nm] = _encode_out(arr, norm_inputs[io_nm][1], norm_inputs[io_nm][2], k)
                else:
                    bufs[output_name] = _encode_out(arr, inferred_ty, output_shape, k)

        for expr in ensure_exprs:
            ok = _eval_spec_cond(expr, bufs, old_bufs=old_bufs)
            if not ok:
                raise ValueError(
                    f"cross-check failed on sample {k} (seed={seed}): lowered ensure {expr!r} "
                    f"disagreed with concrete reference output"
                )
    return samples


def _worker_main() -> int:
    raw = sys.stdin.read()
    try:
        req = json.loads(raw)
        mode = req["mode"]
        if mode == "capture":
            data = _worker_run_capture(req)
        elif mode == "cross_check":
            norm_inputs = {
                name: (int(slot), str(ty), tuple(int(d) for d in shape), int(count))
                for name, (slot, ty, shape, count) in req["inputs"].items()
            }
            use_torch = False
            if "nn.Module" in req["fn_source"] or "torch." in req["fn_source"]:
                try:
                    import torch  # noqa: F401
                    use_torch = True
                except ImportError:
                    use_torch = False
            checked = _worker_cross_check_inner(
                req["fn_source"],
                norm_inputs,
                list(req["ensure_exprs"]),
                samples=int(req["samples"]),
                seed=int(req["seed"]),
                output_name=str(req["output_name"]),
                output_ty=req.get("output_ty"),
                output_shape=None,
                use_torch=use_torch,
                inout_names=list(req.get("inout_names") or ()),
            )
            data = {"samples_checked": checked}
        else:
            raise ValueError(f"unknown worker mode: {mode!r}")
        sys.stdout.write(json.dumps({"ok": True, "data": data}) + "\n")
        return 0
    except Exception as exc:
        sys.stdout.write(json.dumps({"ok": False, "error_type": type(exc).__name__, "error": str(exc)}) + "\n")
        return 0


def _invoke_worker(payload: dict[str, Any], timeout: float) -> dict[str, Any]:
    cpu_lim = max(2, int(math.ceil(timeout)) + 2)
    env = sandbox.scrub_env({"PYTHONNOUSERSITE": "1"}, allow_airlean=True)
    try:
        proc = subprocess.run(
            [sys.executable, "-m", "airlean.checks.refcapture", "--worker"],
            input=json.dumps(payload),
            capture_output=True,
            text=True,
            timeout=timeout,
            env=env,
            preexec_fn=sandbox.rlimit_preexec(cpu_seconds=cpu_lim, fsize_bytes=64 << 20),
        )
    except subprocess.TimeoutExpired:
        raise TimeoutError(f"reference capture subprocess timed out after {timeout}s") from None
    if proc.returncode != 0:
        raise RuntimeError(
            f"reference capture subprocess exited {proc.returncode}: {proc.stderr[-500:]}"
        )
    try:
        resp = json.loads(proc.stdout)
    except json.JSONDecodeError as exc:
        raise RuntimeError(
            f"reference capture subprocess returned invalid JSON: {proc.stdout[-300:]!r} {proc.stderr[-300:]!r}"
        ) from exc
    if not resp.get("ok"):
        err_type = resp.get("error_type", "ValueError")
        err_msg = resp.get("error", "reference capture failed")
        if err_type == "ImportError":
            raise ImportError(err_msg)
        if err_type == "UsageError":
            raise UsageError(err_msg)
        raise ValueError(err_msg)
    return resp["data"]


def _extract_source(fn_source_or_callable: str | Callable[..., Any]) -> tuple[str, bool]:
    """Return `(source_text, is_torch_module)` for `fn_source_or_callable`."""
    if isinstance(fn_source_or_callable, str):
        return fn_source_or_callable, False
    if callable(fn_source_or_callable):
        torch_mod = sys.modules.get("torch")
        nn_module = getattr(getattr(torch_mod, "nn", None), "Module", None) if torch_mod is not None else None
        if nn_module is not None and isinstance(fn_source_or_callable, nn_module):
            if any(True for _ in fn_source_or_callable.parameters()) or any(True for _ in fn_source_or_callable.buffers()):
                raise ValueError(
                    "stateful torch.nn.Module with parameters/buffers is not supported; pass a stateless module"
                )
            try:
                cls_src = textwrap.dedent(inspect.getsource(type(fn_source_or_callable)))
            except (OSError, TypeError) as exc:
                raise ValueError(
                    f"cannot extract source of torch.nn.Module {type(fn_source_or_callable).__name__}; "
                    "pass fn_source as a string"
                ) from exc
            return "import torch\n" + cls_src, True
        try:
            src = textwrap.dedent(inspect.getsource(fn_source_or_callable))
        except (OSError, TypeError) as exc:
            raise ValueError(
                "cannot extract source for callable; pass fn_source as a string"
            ) from exc
        return src, False
    raise TypeError(f"fn_source_or_callable must be a str or callable, got {type(fn_source_or_callable).__name__}")


# ---------------------------------------------------------------------------
# Static host-wrapper precondition extractor (proposal-only; Lean decides!)
# ---------------------------------------------------------------------------

_WRAPPER_CMP_OPS: dict[type[ast.cmpop], str] = {
    ast.Eq: "==",
    ast.NotEq: "!=",
    ast.Lt: "<",
    ast.LtE: "<=",
    ast.Gt: ">",
    ast.GtE: ">=",
}

_WRAPPER_NEG_CMP: dict[type[ast.cmpop], str] = {
    ast.Eq: "!=",
    ast.NotEq: "==",
    ast.Lt: ">=",
    ast.LtE: ">",
    ast.Gt: "<=",
    ast.GtE: "<",
}

_WRAPPER_BIN_OPS: dict[type[ast.operator], str] = {
    ast.Add: "+",
    ast.Sub: "-",
    ast.Mult: "*",
    ast.FloorDiv: "/",
    ast.Mod: "%",
    ast.BitAnd: "&",
    ast.BitOr: "|",
    ast.BitXor: "^",
    ast.LShift: "<<",
    ast.RShift: ">>",
}

_GUARD_EXC_NAMES: frozenset[str] = frozenset({
    "ValueError",
    "AssertionError",
    "TypeError",
    "RuntimeError",
    "IndexError",
})


def _is_guard_raise_stmt(stmt: ast.stmt) -> bool:
    if not isinstance(stmt, ast.Raise):
        return False
    exc = stmt.exc
    if exc is None:
        return True
    if isinstance(exc, ast.Call):
        func = exc.func
        if isinstance(func, ast.Name) and func.id in _GUARD_EXC_NAMES:
            return True
        if isinstance(func, ast.Attribute) and func.attr in _GUARD_EXC_NAMES:
            return True
    if isinstance(exc, ast.Name) and exc.id in _GUARD_EXC_NAMES:
        return True
    return False


def _ast_scalar_expr(
    node: ast.expr,
    shapes: dict[str, tuple[int, ...]] | None,
) -> tuple[str, bool] | None:
    """Convert a simple arithmetic AST expression into `(spec_str, has_var)`, or `None` if unsupported."""
    if isinstance(node, ast.Constant):
        if isinstance(node.value, bool):
            return None
        if isinstance(node.value, int):
            return (str(node.value), False)
        return None
    if isinstance(node, ast.Name):
        if node.id in ("None", "True", "False"):
            return None
        return (node.id, True)
    if isinstance(node, ast.UnaryOp) and isinstance(node.op, (ast.USub, ast.UAdd, ast.Invert)):
        sub = _ast_scalar_expr(node.operand, shapes)
        if sub is None:
            return None
        s, hv = sub
        if isinstance(node.op, ast.UAdd):
            return (s, hv)
        op_s = "-" if isinstance(node.op, ast.USub) else "~"
        return (f"({op_s}{s})" if hv else f"{op_s}{s}", hv)
    if isinstance(node, ast.BinOp):
        op_s = _WRAPPER_BIN_OPS.get(type(node.op))
        if op_s is None:
            return None
        left = _ast_scalar_expr(node.left, shapes)
        right = _ast_scalar_expr(node.right, shapes)
        if left is None or right is None:
            return None
        return (f"({left[0]} {op_s} {right[0]})", left[1] or right[1])
    if shapes:
        # Resolve len(x), x.shape[idx], x.size, x.ndim against known concrete shapes.
        if (
            isinstance(node, ast.Call)
            and isinstance(node.func, ast.Name)
            and node.func.id == "len"
            and len(node.args) == 1
            and isinstance(node.args[0], ast.Name)
            and node.args[0].id in shapes
        ):
            shp = shapes[node.args[0].id]
            return (str(shp[0]), False) if shp else None
        if (
            isinstance(node, ast.Subscript)
            and isinstance(node.value, ast.Attribute)
            and node.value.attr == "shape"
            and isinstance(node.value.value, ast.Name)
            and node.value.value.id in shapes
        ):
            shp = shapes[node.value.value.id]
            sl = node.slice
            idx_val: int | None = None
            if isinstance(sl, ast.Constant) and isinstance(sl.value, int) and not isinstance(sl.value, bool):
                idx_val = sl.value
            elif (
                isinstance(sl, ast.UnaryOp)
                and isinstance(sl.op, ast.USub)
                and isinstance(sl.operand, ast.Constant)
                and isinstance(sl.operand.value, int)
            ):
                idx_val = -sl.operand.value
            if idx_val is not None:
                if idx_val < 0:
                    idx_val += len(shp)
                if 0 <= idx_val < len(shp):
                    return (str(shp[idx_val]), False)
        if isinstance(node, ast.Attribute) and isinstance(node.value, ast.Name) and node.value.id in shapes:
            shp = shapes[node.value.id]
            if node.attr == "size":
                return (str(math.prod(shp) if shp else 1), False)
            if node.attr == "ndim":
                return (str(len(shp)), False)
    return None


def _ast_bool_clauses(
    node: ast.expr,
    shapes: dict[str, tuple[int, ...]] | None,
    *,
    negate: bool = False,
) -> list[str]:
    """Lower a boolean guard AST node (optionally negated) into proposed `require` clause strings."""
    if isinstance(node, ast.UnaryOp) and isinstance(node.op, ast.Not):
        return _ast_bool_clauses(node.operand, shapes, negate=not negate)

    if isinstance(node, ast.BoolOp):
        # Conjunction (or negated disjunction via De Morgan) splits cleanly into independent clauses.
        if (isinstance(node.op, ast.And) and not negate) or (isinstance(node.op, ast.Or) and negate):
            out: list[str] = []
            for v in node.values:
                out.extend(_ast_bool_clauses(v, shapes, negate=negate))
            return out
        # Disjunction (or negated conjunction via De Morgan): combine into a single `||` clause.
        parts: list[str] = []
        for v in node.values:
            sub = _ast_bool_clauses(v, shapes, negate=negate)
            if not sub:
                return []
            parts.append(" && ".join(sub) if len(sub) > 1 else sub[0])
        return ["(" + " || ".join(parts) + ")"] if len(parts) > 1 else parts

    if isinstance(node, ast.Compare):
        if len(node.ops) == 1:
            op_map = _WRAPPER_NEG_CMP if negate else _WRAPPER_CMP_OPS
            op_s = op_map.get(type(node.ops[0]))
            if op_s is None:
                return []
            lhs = _ast_scalar_expr(node.left, shapes)
            rhs = _ast_scalar_expr(node.comparators[0], shapes)
            if lhs is None or rhs is None or not (lhs[1] or rhs[1]):
                return []
            return [f"{lhs[0]} {op_s} {rhs[0]}"]
        # Chained comparison: a < b <= c
        operands = [node.left, *node.comparators]
        if not negate:
            out_cmp: list[str] = []
            for left_n, op_n, right_n in zip(operands, node.ops, operands[1:], strict=False):
                op_s = _WRAPPER_CMP_OPS.get(type(op_n))
                if op_s is None:
                    return []
                lhs = _ast_scalar_expr(left_n, shapes)
                rhs = _ast_scalar_expr(right_n, shapes)
                if lhs is None or rhs is None or not (lhs[1] or rhs[1]):
                    return []
                out_cmp.append(f"{lhs[0]} {op_s} {rhs[0]}")
            return out_cmp
        # Negated chained comparison: !(a < b <= c) == (a >= b || b > c)
        disj: list[str] = []
        for left_n, op_n, right_n in zip(operands, node.ops, operands[1:], strict=False):
            op_s = _WRAPPER_NEG_CMP.get(type(op_n))
            if op_s is None:
                return []
            lhs = _ast_scalar_expr(left_n, shapes)
            rhs = _ast_scalar_expr(right_n, shapes)
            if lhs is None or rhs is None or not (lhs[1] or rhs[1]):
                return []
            disj.append(f"{lhs[0]} {op_s} {rhs[0]}")
        return ["(" + " || ".join(disj) + ")"] if disj else []

    return []


def extract_wrapper_requires(
    fn_source: str | Callable[..., Any],
    *,
    shapes: dict[str, tuple[int, ...]] | None = None,
) -> list[str]:
    """Statically inspect simple `assert` and `if ...: raise ValueError(...)` guards on
    shape/size/alignment arguments in a Python wrapper function and propose candidate
    `Spec.lean` `require` clauses.

    Strictly proposal-only and purely static (AST inspection, no code execution): Lean
    (`proveCheck`) always decides validity and proofs.
    """
    src, _ = _extract_source(fn_source)
    dedented = textwrap.dedent(src).strip()
    if not dedented:
        return []
    try:
        tree = ast.parse(dedented)
    except SyntaxError as exc:
        raise ValueError(f"cannot parse wrapper source: {exc}") from exc

    # Inspect top-level statements of function definition(s) or module body.
    stmt_lists: list[list[ast.stmt]] = []
    fn_defs = [n for n in tree.body if isinstance(n, (ast.FunctionDef, ast.AsyncFunctionDef))]
    if fn_defs:
        for fn in fn_defs:
            stmt_lists.append(list(fn.body))
    else:
        stmt_lists.append(list(tree.body))

    proposed: list[str] = []
    seen: set[str] = set()
    for stmts in stmt_lists:
        for stmt in stmts:
            clauses: list[str] = []
            if isinstance(stmt, ast.Assert):
                clauses = _ast_bool_clauses(stmt.test, shapes, negate=False)
            elif (
                isinstance(stmt, ast.If)
                and not stmt.orelse
                and len(stmt.body) == 1
                and _is_guard_raise_stmt(stmt.body[0])
            ):
                clauses = _ast_bool_clauses(stmt.test, shapes, negate=True)
            for c in clauses:
                if c not in seen:
                    seen.add(c)
                    proposed.append(c)
    return proposed


# ---------------------------------------------------------------------------
# Public API
# ---------------------------------------------------------------------------


@dataclass
class CaptureResult:
    """Result of isolated reference capture -> `SpecBuilder`."""

    spec: Any  # SpecBuilder (avoid circular import in type annotations)
    ensures: list[str]
    output_ty: str
    output_shape: tuple[int, ...]
    output_count: int
    output_slot: int
    backend_used: str
    samples_checked: int
    spec_text: str
    outputs: list[dict[str, Any]] = field(default_factory=list)
    inout_buffers: list[str] = field(default_factory=list)
    proposed_requires: list[str] = field(default_factory=list)


def cross_check_reference(
    fn_source: str | Callable[..., Any],
    inputs: dict[str, Any],
    ensure_exprs: Sequence[str],
    *,
    samples: int = 8,
    seed: int = 1,
    output_name: str = "out",
    output_ty: str | None = None,
    inout: bool | Sequence[str] | set[str] | None = None,
    timeout: float = 15.0,
) -> int:
    """Evaluate both the concrete NumPy/PyTorch reference and `ensure_exprs` on `samples` seeded
    random concrete inputs inside an isolated subprocess, failing closed (`ValueError`) on any
    discrepancy. Returns the number of samples checked."""
    src, _ = _extract_source(fn_source)
    norm, inout_names = _normalize_inputs_with_inout(inputs, inout=inout)
    if not ensure_exprs:
        raise ValueError("ensure_exprs must be non-empty")
    payload = {
        "mode": "cross_check",
        "fn_source": src,
        "inputs": {k: [slot, ty, list(shape), count] for k, (slot, ty, shape, count) in norm.items()},
        "inout_names": sorted(inout_names),
        "ensure_exprs": list(ensure_exprs),
        "samples": int(samples),
        "seed": int(seed),
        "output_name": output_name,
        "output_ty": output_ty,
    }
    data = _invoke_worker(payload, timeout=timeout)
    return int(data["samples_checked"])


def capture_reference(
    fn_source_or_callable: str | Callable[..., Any],
    inputs: dict[str, Any],
    *,
    kernel: str,
    grid: int | Sequence[int],
    threadgroup: int | Sequence[int],
    output_name: str = "out",
    output_slot: int | None = None,
    inout: bool | Sequence[str] | set[str] | None = None,
    backend: str = "auto",
    timeout: float = 15.0,
    samples: int = 8,
    seed: int = 1,
) -> CaptureResult:
    """Capture a Python/NumPy or optional `torch.nn.Module` (`device="meta"`) reference inside an
    isolated subprocess, verify it against `samples` concrete random inputs, and return a
    `CaptureResult` holding a ready-to-run `SpecBuilder`.

    Supports single-output, multi-output (`tuple` / `dict`), and in-place / `inout=True`
    references (emitting `old(buf[i])` reads).
    """
    from airlean.checks.prove import SpecBuilder

    src, is_torch_mod = _extract_source(fn_source_or_callable)
    norm, inout_names = _normalize_inputs_with_inout(inputs, inout=inout)
    if not output_name or not output_name.isidentifier():
        raise UsageError(f"invalid output_name {output_name!r}")
    if output_name in norm and output_name not in inout_names:
        raise UsageError(f"output_name {output_name!r} collides with an input buffer name")
    used_slots = {slot for slot, _ty, _shape, _count in norm.values()}
    if output_slot is None:
        base_out_slot = max(used_slots) + 1
    else:
        if isinstance(output_slot, bool) or not isinstance(output_slot, int) or output_slot < 0:
            raise UsageError(f"output_slot must be a non-negative int, got {output_slot!r}")
        if output_slot in used_slots:
            raise UsageError(f"output_slot {output_slot} collides with an input buffer slot")
        base_out_slot = output_slot

    grid_dims = _normalize_dims(grid, "grid")
    tg_dims = _normalize_dims(threadgroup, "threadgroup")
    eff_backend = "torch" if (backend == "auto" and is_torch_mod) else backend

    payload = {
        "mode": "capture",
        "fn_source": src,
        "inputs": {k: [slot, ty, list(shape), count] for k, (slot, ty, shape, count) in norm.items()},
        "inout_names": sorted(inout_names),
        "output_name": output_name,
        "backend": eff_backend,
        "samples": int(samples),
        "seed": int(seed),
    }
    data = _invoke_worker(payload, timeout=timeout)

    raw_outputs = list(data.get("outputs") or ())
    if not raw_outputs:
        raw_outputs = [{
            "name": output_name,
            "ty": str(data["output_ty"]),
            "shape": list(data["output_shape"]),
            "count": int(data["output_count"]),
            "is_inout": False,
        }]
    ensures = list(data["ensures"])

    sb = SpecBuilder(kernel).grid(*grid_dims).threadgroup(*tg_dims)
    for name, (slot, ty, _shape, count) in sorted(norm.items(), key=lambda kv: kv[1][0]):
        sb.buf(name, slot, ty, count)

    assigned_outputs: list[dict[str, Any]] = []
    next_slot = base_out_slot
    for entry in raw_outputs:
        oname = str(entry["name"])
        oty = str(entry["ty"])
        oshape = tuple(int(d) for d in entry["shape"])
        ocount = int(entry["count"])
        is_io = bool(entry.get("is_inout", False))
        if is_io:
            oslot = norm[oname][0]
        else:
            if next_slot in used_slots:
                raise UsageError(f"output slot {next_slot} for {oname!r} collides with an input buffer slot")
            oslot = next_slot
            used_slots.add(oslot)
            next_slot += 1
            sb.buf(oname, oslot, oty, ocount)
        assigned_outputs.append({
            "name": oname,
            "slot": oslot,
            "ty": oty,
            "shape": oshape,
            "count": ocount,
            "is_inout": is_io,
        })

    for expr in ensures:
        sb.ensure(expr)

    first = assigned_outputs[0]
    shapes_map = {nm: shp for nm, (_sl, _ty, shp, _cnt) in norm.items()}
    try:
        proposed_reqs = extract_wrapper_requires(src, shapes=shapes_map)
    except ValueError:
        proposed_reqs = []

    return CaptureResult(
        spec=sb,
        ensures=ensures,
        output_ty=first["ty"],
        output_shape=first["shape"],
        output_count=first["count"],
        output_slot=first["slot"],
        backend_used=str(data["backend_used"]),
        samples_checked=int(data["samples_checked"]),
        spec_text=sb.render(),
        outputs=assigned_outputs,
        inout_buffers=list(data.get("inout_buffers") or ()),
        proposed_requires=proposed_reqs,
    )


if __name__ == "__main__":
    if "--worker" in sys.argv:
        raise SystemExit(_worker_main())
