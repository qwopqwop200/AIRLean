"""Dev-only Causal Prefix-Invariance & Future-Token Poisoning oracle (`prefix_poison`)."""
from __future__ import annotations

from collections.abc import Callable, Mapping, Sequence
from dataclasses import dataclass, replace
from typing import Any

import numpy as np

from . import dtypes as D
from .core import Case

_FINITE_POISON_MAG: dict[str, float] = {
    "float16": 4096.0, "bfloat16": 1.0e8, "float32": 1.0e12, "float64": 1.0e12,
}


@dataclass(frozen=True)
class PrefixLeak:
    query_pos: int
    flat_index: int
    clean_value: float
    poisoned_value: float
    abs_diff: float


@dataclass(frozen=True)
class PrefixPoisonResult:
    cutoff_t: int
    seq_len: int
    window_size: int | None
    passed: bool
    protected_positions: tuple[int, ...]
    poisoned_positions: tuple[int, ...]
    max_abs_diff: float
    first_leak: PrefixLeak | None = None
    shape_preserved: bool = True
    strides_preserved: bool = True


def _normalize_axis(axis: int, ndim: int) -> int:
    ax = axis + ndim if axis < 0 else axis
    if ax < 0 or ax >= ndim:
        raise ValueError(f"seq_axis {axis} out of bounds for ndim={ndim}")
    return ax


def _poison_fill_array(shape: tuple[int, ...], dtype_name: str, np_dtype: np.dtype, rng: np.random.Generator) -> np.ndarray:
    if np_dtype.kind == "f":
        vals = np.where(rng.random(shape) < 0.5, -1.0, 1.0) * _FINITE_POISON_MAG.get(dtype_name, 1.0e6)
        return D.round_to(vals, dtype_name).astype(np_dtype, copy=False) if dtype_name in D.FLOATS else vals.astype(np_dtype)
    if np_dtype.kind in "iu":
        info = np.iinfo(np_dtype)
        hi = min(int(info.max) // 2, 1 << 20)
        lo = max(int(info.min) // 2, -(1 << 20)) if np_dtype.kind == "i" else hi
        return np.where(rng.random(shape) < 0.5, lo, hi).astype(np_dtype)
    return np.ones(shape, dtype=np.bool_) if np_dtype.kind == "b" else np.zeros(shape, dtype=np_dtype)


def _clone_same_strides(arr: np.ndarray) -> np.ndarray:
    base = np.empty_like(arr, order="K")
    np.copyto(base, arr)
    if base.strides == arr.strides or arr.size == 0:
        return base if base.strides == arr.strides else arr.copy()
    max_off = sum(max(0, (d - 1) * st) for d, st in zip(arr.shape, arr.strides, strict=True))
    min_off = sum(min(0, (d - 1) * st) for d, st in zip(arr.shape, arr.strides, strict=True))
    buf = np.zeros(max_off - min_off + arr.dtype.itemsize, dtype=np.uint8)
    view = np.ndarray(shape=arr.shape, dtype=arr.dtype, buffer=buf, offset=-min_off, strides=arr.strides)
    np.copyto(view, arr)
    return view


def _poison_indices(seq_len: int, cutoff_t: int, window_size: int | None) -> tuple[tuple[int, ...], tuple[int, ...]]:
    if cutoff_t < 0 or cutoff_t >= seq_len:
        raise ValueError(f"cutoff_t={cutoff_t} must satisfy 0 <= cutoff_t < seq_len={seq_len}")
    if window_size is None:
        return tuple(range(0, cutoff_t + 1)), tuple(range(cutoff_t + 1, seq_len))
    if window_size <= 0:
        raise ValueError(f"window_size must be positive, got {window_size}")
    win_start = max(0, cutoff_t - window_size + 1)
    return (cutoff_t,), tuple(j for j in range(seq_len) if j < win_start or j > cutoff_t)


def build_prefix_poison_inputs(
    inputs: Mapping[str, np.ndarray],
    *,
    seq_axis: int = -2,
    cutoff_t: int,
    poison_keys: Sequence[str] = ("k", "v", "x"),
    dtypes: Mapping[str, str] | None = None,
    window_size: int | None = None,
    seed: int = 0,
) -> tuple[dict[str, np.ndarray], tuple[int, ...], tuple[int, ...]]:
    rng = np.random.default_rng(seed)
    out: dict[str, np.ndarray] = {}
    protected: tuple[int, ...] = ()
    poisoned_pos: tuple[int, ...] = ()
    any_poisoned = False
    for name, arr in inputs.items():
        cloned = _clone_same_strides(arr)
        if name in poison_keys and arr.ndim > 0:
            ax = _normalize_axis(seq_axis, arr.ndim)
            protected, poisoned_pos = _poison_indices(arr.shape[ax], cutoff_t, window_size)
            dt_name = (dtypes or {}).get(name, str(arr.dtype))
            for j in poisoned_pos:
                slc: list[Any] = [slice(None)] * cloned.ndim
                slc[ax] = j
                cloned[tuple(slc)] = _poison_fill_array(cloned[tuple(slc)].shape, dt_name, cloned.dtype, rng)
            any_poisoned = True
        assert cloned.shape == arr.shape and cloned.strides == arr.strides and cloned.dtype == arr.dtype
        out[name] = cloned
    if not any_poisoned:
        raise ValueError(f"none of poison_keys={tuple(poison_keys)} found in inputs={tuple(inputs)}")
    return out, protected, poisoned_pos


def check_prefix_invariance(
    clean_out: np.ndarray,
    poisoned_out: np.ndarray,
    *,
    seq_axis: int = -2,
    cutoff_t: int,
    window_size: int | None = None,
    atol: float = 0.0,
    rtol: float = 0.0,
) -> PrefixPoisonResult:
    shape_ok, strides_ok = clean_out.shape == poisoned_out.shape, clean_out.strides == poisoned_out.strides
    ax = _normalize_axis(seq_axis, clean_out.ndim)
    seq_len = clean_out.shape[ax]
    protected, poisoned_pos = _poison_indices(seq_len, cutoff_t, window_size)
    if not shape_ok:
        return PrefixPoisonResult(
            cutoff_t, seq_len, window_size, False, protected, poisoned_pos, float("inf"),
            PrefixLeak(0, 0, 0.0, float("nan"), float("inf")), False, strides_ok,
        )
    max_diff, first_leak = 0.0, None
    for q_pos in protected:
        c = np.take(clean_out, q_pos, axis=ax).astype(np.float64, copy=False).reshape(-1)
        p = np.take(poisoned_out, q_pos, axis=ax).astype(np.float64, copy=False).reshape(-1)
        with np.errstate(invalid="ignore"):
            both_nan = np.isnan(c) & np.isnan(p)
            abs_err = np.where(both_nan, 0.0, np.abs(c - p))
            bad = ((~both_nan) & (~np.isfinite(c) | ~np.isfinite(p))) | (abs_err > atol + rtol * np.abs(c))
        if abs_err.size:
            max_diff = max(max_diff, float(np.max(np.where(np.isfinite(abs_err), abs_err, float("inf")))))
        if np.any(bad) and first_leak is None:
            idx = int(np.flatnonzero(bad)[0])
            first_leak = PrefixLeak(q_pos, idx, float(c[idx]), float(p[idx]), float(abs_err[idx]) if np.isfinite(abs_err[idx]) else float("inf"))
    return PrefixPoisonResult(cutoff_t, seq_len, window_size, first_leak is None, protected, poisoned_pos, max_diff, first_leak, shape_ok, strides_ok)


def default_cutoffs(seq_len: int) -> tuple[int, ...]:
    if seq_len < 2:
        return ()
    cands = [0, 1, seq_len // 2, seq_len - 2] + [x for tile in (16, 32, 64, 128) for x in (tile - 1, tile)]
    return tuple(sorted({t for t in cands if 0 <= t < seq_len - 1}))


def run_prefix_poison_oracle(
    fn: Callable[[Mapping[str, np.ndarray]], np.ndarray],
    inputs: Mapping[str, np.ndarray],
    *,
    seq_axis: int = -2,
    cutoffs: Sequence[int] | None = None,
    poison_keys: Sequence[str] = ("k", "v", "x"),
    dtypes: Mapping[str, str] | None = None,
    window_size: int | None = None,
    atol: float = 0.0,
    rtol: float = 0.0,
    seed: int = 0,
) -> list[PrefixPoisonResult]:
    first_key = next((k for k in poison_keys if k in inputs), None)
    if first_key is None:
        raise ValueError(f"none of poison_keys={tuple(poison_keys)} found in inputs={tuple(inputs)}")
    seq_len = inputs[first_key].shape[_normalize_axis(seq_axis, inputs[first_key].ndim)]
    chosen = tuple(cutoffs) if cutoffs is not None else default_cutoffs(seq_len)
    clean_out = fn(inputs)
    results = []
    for idx, t in enumerate(chosen):
        pins, _, _ = build_prefix_poison_inputs(
            inputs, seq_axis=seq_axis, cutoff_t=t, poison_keys=poison_keys,
            dtypes=dtypes, window_size=window_size, seed=seed + idx,
        )
        results.append(check_prefix_invariance(
            clean_out, fn(pins), seq_axis=seq_axis, cutoff_t=t, window_size=window_size, atol=atol, rtol=rtol
        ))
    return results


def poison_case(
    case: Case, *, seq_axis: int = -2, cutoff_t: int, poison_keys: Sequence[str] = ("k", "v", "x"),
    window_size: int | None = None, seed: int = 0,
) -> Case:
    pins, _, _ = build_prefix_poison_inputs(
        {k: case.logical(k) for k in case.inputs}, seq_axis=seq_axis, cutoff_t=cutoff_t,
        poison_keys=poison_keys, dtypes={k: case.dt(k) for k in case.inputs}, window_size=window_size, seed=seed,
    )
    return replace(case, inputs=pins, views={}, tag=f"{case.tag}+prefix_poison_t{cutoff_t}")
