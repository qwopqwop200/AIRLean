"""Dev-only Causal Prefix-Invariance & Future-Token Poisoning oracle (`prefix_poison`).

Catches causal-mask bugs, off-by-one boundary masks, and sliding-window attention leaks without
changing tensor shapes, strides, dtypes, or Metal launch grids:

* Given inputs containing sequence tensors (`K`, `V`, `X`, ...), `build_prefix_poison_inputs`
  constructs a companion input dict with **identical shape, strides, and dtype** where future
  sequence positions `j > cutoff_t` (and optionally out-of-window past positions
  `j < cutoff_t - window_size + 1` for sliding-window attention) are overwritten with extreme
  **finite** values (not NaN/Inf, avoiding false positives from `0 * Inf = NaN` in valid masked
  computations while making any leaked attention weight unmistakable).
* `check_prefix_invariance` verifies that every protected query position (`i <= cutoff_t` for
  causal attention, or `i == cutoff_t` when past tokens outside `window_size` are also poisoned)
  remains invariant between clean and poisoned outputs.
"""
from __future__ import annotations

from collections.abc import Callable, Mapping, Sequence
from dataclasses import dataclass, replace
from typing import Any

import numpy as np

from . import dtypes as D
from .core import Case

# Extreme *finite* poison magnitudes per floating-point dtype. Chosen well below overflow when
# added/scaled once, yet orders of magnitude larger than normal activations so any leaked weight
# produces an unambiguous divergence.
_FINITE_POISON_MAG: dict[str, float] = {
    "float16": 4096.0,
    "bfloat16": 1.0e8,
    "float32": 1.0e12,
    "float64": 1.0e12,
}


@dataclass(frozen=True)
class PrefixLeak:
    """First detected prefix/window leakage element."""

    query_pos: int
    flat_index: int
    clean_value: float
    poisoned_value: float
    abs_diff: float


@dataclass(frozen=True)
class PrefixPoisonResult:
    """Result of one `prefix_poison` check at a specific cutoff `t`."""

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
    """Generate alternating extreme finite poison values representable in `dtype_name`."""
    if np_dtype.kind == "f":
        mag = _FINITE_POISON_MAG.get(dtype_name, 1.0e6)
        signs = np.where(rng.random(shape) < 0.5, -1.0, 1.0)
        vals = signs * mag
        if dtype_name in D.FLOATS:
            return D.round_to(vals, dtype_name).astype(np_dtype, copy=False)
        return vals.astype(np_dtype)
    if np_dtype.kind in "iu":
        info = np.iinfo(np_dtype)
        hi = min(int(info.max) // 2, 1 << 20)
        lo = max(int(info.min) // 2, -(1 << 20)) if np_dtype.kind == "i" else hi
        return np.where(rng.random(shape) < 0.5, lo, hi).astype(np_dtype)
    if np_dtype.kind == "b":
        return np.ones(shape, dtype=np.bool_)
    return np.zeros(shape, dtype=np_dtype)


def _clone_same_strides(arr: np.ndarray) -> np.ndarray:
    """Clone an ndarray preserving its exact shape, dtype, and byte strides."""
    base = np.empty_like(arr, order="K")
    np.copyto(base, arr)
    if base.strides == arr.strides:
        return base
    # For arbitrary strided/transposed layouts, allocate a contiguous backing buffer large enough
    # to host an identical strided view so `clone.strides == arr.strides` strictly holds.
    if arr.size == 0:
        return arr.copy()
    item = arr.dtype.itemsize
    max_off = sum(max(0, (dim - 1) * st) for dim, st in zip(arr.shape, arr.strides, strict=True))
    min_off = sum(min(0, (dim - 1) * st) for dim, st in zip(arr.shape, arr.strides, strict=True))
    nbytes = max_off - min_off + item
    buf = np.zeros(nbytes, dtype=np.uint8)
    view = np.ndarray(
        shape=arr.shape,
        dtype=arr.dtype,
        buffer=buf,
        offset=-min_off,
        strides=arr.strides,
    )
    np.copyto(view, arr)
    return view


def _poison_indices(seq_len: int, cutoff_t: int, window_size: int | None) -> tuple[tuple[int, ...], tuple[int, ...]]:
    """Return `(protected_positions, poisoned_positions)` for cutoff `t` and optional sliding window."""
    if cutoff_t < 0 or cutoff_t >= seq_len:
        raise ValueError(f"cutoff_t={cutoff_t} must satisfy 0 <= cutoff_t < seq_len={seq_len}")
    if window_size is None:
        protected = tuple(range(0, cutoff_t + 1))
        poisoned = tuple(range(cutoff_t + 1, seq_len))
    else:
        if window_size <= 0:
            raise ValueError(f"window_size must be positive, got {window_size}")
        win_start = max(0, cutoff_t - window_size + 1)
        protected = (cutoff_t,)
        poisoned = tuple(j for j in range(seq_len) if j < win_start or j > cutoff_t)
    return protected, poisoned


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
    """Return `(poisoned_inputs, protected_positions, poisoned_positions)` preserving exact shapes & strides."""
    rng = np.random.default_rng(seed)
    poisoned_inputs: dict[str, np.ndarray] = {}
    protected: tuple[int, ...] = ()
    poisoned_pos: tuple[int, ...] = ()
    any_poisoned = False

    for name, arr in inputs.items():
        cloned = _clone_same_strides(arr)
        if name in poison_keys and arr.ndim > 0:
            ax = _normalize_axis(seq_axis, arr.ndim)
            seq_len = arr.shape[ax]
            protected, poisoned_pos = _poison_indices(seq_len, cutoff_t, window_size)
            dt_name = (dtypes or {}).get(name, str(arr.dtype))
            for j in poisoned_pos:
                slc: list[Any] = [slice(None)] * cloned.ndim
                slc[ax] = j
                sub_shape = cloned[tuple(slc)].shape
                cloned[tuple(slc)] = _poison_fill_array(sub_shape, dt_name, cloned.dtype, rng)
            any_poisoned = True
        assert cloned.shape == arr.shape, f"shape drift on {name}: {cloned.shape} != {arr.shape}"
        assert cloned.strides == arr.strides, f"stride drift on {name}: {cloned.strides} != {arr.strides}"
        assert cloned.dtype == arr.dtype, f"dtype drift on {name}: {cloned.dtype} != {arr.dtype}"
        poisoned_inputs[name] = cloned

    if not any_poisoned:
        raise ValueError(f"none of poison_keys={tuple(poison_keys)} found in inputs={tuple(inputs)}")
    return poisoned_inputs, protected, poisoned_pos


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
    """Compare clean vs future/out-of-window poisoned outputs on all protected query positions."""
    shape_ok = clean_out.shape == poisoned_out.shape
    strides_ok = clean_out.strides == poisoned_out.strides
    ax = _normalize_axis(seq_axis, clean_out.ndim)
    seq_len = clean_out.shape[ax]
    protected, poisoned_pos = _poison_indices(seq_len, cutoff_t, window_size)

    if not shape_ok:
        return PrefixPoisonResult(
            cutoff_t=cutoff_t,
            seq_len=seq_len,
            window_size=window_size,
            passed=False,
            protected_positions=protected,
            poisoned_positions=poisoned_pos,
            max_abs_diff=float("inf"),
            first_leak=PrefixLeak(query_pos=0, flat_index=0, clean_value=0.0, poisoned_value=float("nan"), abs_diff=float("inf")),
            shape_preserved=False,
            strides_preserved=strides_ok,
        )

    max_diff = 0.0
    first_leak: PrefixLeak | None = None
    for q_pos in protected:
        c_slice = np.take(clean_out, q_pos, axis=ax).astype(np.float64, copy=False).reshape(-1)
        p_slice = np.take(poisoned_out, q_pos, axis=ax).astype(np.float64, copy=False).reshape(-1)
        with np.errstate(invalid="ignore"):
            both_nan = np.isnan(c_slice) & np.isnan(p_slice)
            abs_err = np.where(both_nan, 0.0, np.abs(c_slice - p_slice))
            nonfinite_mismatch = (~both_nan) & (~np.isfinite(c_slice) | ~np.isfinite(p_slice))
            tol = atol + rtol * np.abs(c_slice)
            bad = nonfinite_mismatch | (abs_err > tol)
        if abs_err.size:
            finite_errs = np.where(np.isfinite(abs_err), abs_err, float("inf"))
            max_diff = max(max_diff, float(np.max(finite_errs)))
        if np.any(bad) and first_leak is None:
            idx = int(np.flatnonzero(bad)[0])
            cv = float(c_slice[idx])
            pv = float(p_slice[idx])
            err = float(abs_err[idx]) if np.isfinite(abs_err[idx]) else float("inf")
            first_leak = PrefixLeak(
                query_pos=q_pos,
                flat_index=idx,
                clean_value=cv,
                poisoned_value=pv,
                abs_diff=err,
            )

    return PrefixPoisonResult(
        cutoff_t=cutoff_t,
        seq_len=seq_len,
        window_size=window_size,
        passed=(first_leak is None),
        protected_positions=protected,
        poisoned_positions=poisoned_pos,
        max_abs_diff=max_diff,
        first_leak=first_leak,
        shape_preserved=shape_ok,
        strides_preserved=strides_ok,
    )


def default_cutoffs(seq_len: int) -> tuple[int, ...]:
    """Select boundary and tile-edge cutoffs `t in [0, seq_len - 2]` for causal poisoning."""
    if seq_len < 2:
        return ()
    candidates = [0, 1, seq_len // 2, seq_len - 2]
    for tile in (16, 32, 64, 128):
        candidates.extend([tile - 1, tile])
    uniq = sorted({t for t in candidates if 0 <= t < seq_len - 1})
    return tuple(uniq)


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
    """Run `prefix_poison` across boundary cutoffs, verifying causal / sliding-window invariance."""
    first_key = next((k for k in poison_keys if k in inputs), None)
    if first_key is None:
        raise ValueError(f"none of poison_keys={tuple(poison_keys)} found in inputs={tuple(inputs)}")
    ax = _normalize_axis(seq_axis, inputs[first_key].ndim)
    seq_len = inputs[first_key].shape[ax]
    chosen = tuple(cutoffs) if cutoffs is not None else default_cutoffs(seq_len)

    clean_out = fn(inputs)
    results: list[PrefixPoisonResult] = []
    for idx, t in enumerate(chosen):
        poisoned_ins, _, _ = build_prefix_poison_inputs(
            inputs,
            seq_axis=seq_axis,
            cutoff_t=t,
            poison_keys=poison_keys,
            dtypes=dtypes,
            window_size=window_size,
            seed=seed + idx,
        )
        poisoned_out = fn(poisoned_ins)
        results.append(
            check_prefix_invariance(
                clean_out,
                poisoned_out,
                seq_axis=seq_axis,
                cutoff_t=t,
                window_size=window_size,
                atol=atol,
                rtol=rtol,
            )
        )
    return results


def poison_case(
    case: Case,
    *,
    seq_axis: int = -2,
    cutoff_t: int,
    poison_keys: Sequence[str] = ("k", "v", "x"),
    window_size: int | None = None,
    seed: int = 0,
) -> Case:
    """Build a poisoned fuzzer `Case` with identical shapes, views, dtypes, and params."""
    logical_ins = {name: case.logical(name) for name in case.inputs}
    dt_map = {name: case.dt(name) for name in case.inputs}
    poisoned_ins, _, _ = build_prefix_poison_inputs(
        logical_ins,
        seq_axis=seq_axis,
        cutoff_t=cutoff_t,
        poison_keys=poison_keys,
        dtypes=dt_map,
        window_size=window_size,
        seed=seed,
    )
    return replace(
        case,
        inputs=poisoned_ins,
        views={},
        tag=f"{case.tag}+prefix_poison_t{cutoff_t}",
    )
