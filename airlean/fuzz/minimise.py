"""General shape and parameter delta-debug minimiser for fuzz and metamorphic cases (C10).

Shrinks any `Case` (regardless of op family) or `MetaCase` along two axes:
  1. Shape delta-debug: binary-halves dimensions (coupled across inputs sharing a size, and
     individually per input) and slices batch/non-failing dimensions to the failing index,
     prioritising dimensions that bring element counts below `leanfuzz.MAX_VALUES` (2^18).
  2. Parameter delta-debug: simplifies booleans (`True -> False`), positive integers (halving
     toward `1` or `0`), integer tuples/lists, and non-trivial floats (`-> 1.0 / 0.0`).
"""
from __future__ import annotations

import json
from dataclasses import replace
from typing import Callable, Optional

import numpy as np

from .core import Case
from .tolerance import Mismatch

INDEX_NAMES = frozenset({
    "i", "ia", "i1", "idx", "indices", "o", "off", "li", "ri", "seg", "bounds", "r", "m",
    "kp", "mo", "ml", "mr",
})


def case_complexity(case: Case) -> tuple[int, int, int]:
    """Monotonic minimisation order `(nelem, view_count, param_score)`."""
    n_views = sum(len(v) for v in (case.views or {}).values() if v)
    pscore = 0
    for v in (case.params or {}).values():
        if isinstance(v, bool):
            pscore += 1 if v else 0
        elif isinstance(v, int):
            pscore += abs(v)
        elif isinstance(v, float):
            pscore += 0 if v in (0.0, 1.0) else 2
        elif isinstance(v, (list, tuple)):
            pscore += len(v) + sum(abs(x) for x in v if isinstance(x, int))
    return (case.nelem(), n_views, pscore)


def _slice_axis(arr: np.ndarray, ax: int, start: int, stop: int) -> np.ndarray:
    idx = [slice(None)] * arr.ndim
    idx[ax] = slice(start, stop)
    return np.ascontiguousarray(arr[tuple(idx)])


def _clamp_indices(ins: dict[str, np.ndarray], case: Case, new_cap: int) -> dict[str, np.ndarray]:
    """Clamp integer index tensors whose max value exceeds `new_cap - 1` after shrinking a data axis."""
    if new_cap <= 0:
        return ins
    out = dict(ins)
    for n, a in ins.items():
        if n in INDEX_NAMES and a.dtype.kind in "iu" and a.size:
            if int(a.max()) >= new_cap or (a.dtype.kind == "i" and int(a.min()) < -new_cap):
                out[n] = np.ascontiguousarray(np.clip(a, 0, new_cap - 1).astype(a.dtype))
    return out


def _apply_slices(case: Case, targets: list[tuple[str, int]], start: int, stop: int, tag: str) -> Optional[Case]:
    """Slice each `(input_name, axis)` in `targets` to `[start:stop]` on logical arrays."""
    if stop <= start or start < 0:
        return None
    ins = {}
    views = dict(case.views)
    target_map: dict[str, list[int]] = {}
    for n, ax in targets:
        target_map.setdefault(n, []).append(ax)
    new_len = stop - start
    changed = False
    for n in case.inputs:
        a = np.asarray(case.logical(n), order="C")
        if n in target_map:
            for ax in sorted(set(target_map[n])):
                if ax >= a.ndim or stop > a.shape[ax] or new_len >= a.shape[ax]:
                    return None
                a = _slice_axis(a, ax, start, stop)
                changed = True
            ins[n] = a
            views[n] = []
        else:
            ins[n] = case.inputs[n]
    if not changed:
        return None
    ins = _clamp_indices(ins, case, new_len)
    return replace(case, inputs=ins, views=views, tag=case.tag + tag)


def _split_ranges(n: int, focus: Optional[int] = None) -> list[tuple[int, int]]:
    """Delta-debug sub-ranges of `[0, n)`, putting the chunk containing `focus` first."""
    if n <= 1:
        return []
    mid = n // 2
    ranges: list[tuple[int, int]] = []
    if focus is not None and 0 <= focus < n:
        ranges.append((focus, focus + 1))
    lo, hi = (0, mid), (mid, n)
    if focus is not None and focus >= mid:
        ranges.extend([hi, lo])
    else:
        ranges.extend([lo, hi])
    if n >= 8:
        q = max(1, n // 4)
        if focus is not None and 0 <= focus < n:
            s = max(0, min(n - q, focus - q // 2))
            ranges.insert(1, (s, s + q))
        else:
            ranges.append((0, q))
    # Deduplicate preserving order
    seen: set[tuple[int, int]] = set()
    out: list[tuple[int, int]] = []
    for r in ranges:
        if r not in seen and 0 <= r[0] < r[1] < n:
            seen.add(r)
            out.append(r)
    return out


def dd_shape_candidates(case: Case, m: Optional[Mismatch] = None) -> list[Case]:
    """Generate delta-debug shape-shrunk candidates for any `Case` (any op family)."""
    if not case.inputs:
        return []
    logicals = {n: np.asarray(case.logical(n)) for n in case.inputs}
    where = tuple(int(v) for v in m.where) if (m is not None and m.where is not None) else None

    out: list[Case] = []
    seen_shapes: set[tuple] = set()

    def _emit(c: Optional[Case]):
        if c is None:
            return
        sig = tuple((n, c.logical(n).shape) for n in sorted(c.inputs))
        if sig not in seen_shapes:
            seen_shapes.add(sig)
            out.append(c)

    # 1. Coupled dimensions across inputs: group all (input_name, axis) with the same size > 1,
    #    ordered largest size first so tensors > 2^18 halve rapidly.
    by_size: dict[int, list[tuple[str, int]]] = {}
    for n, a in logicals.items():
        for ax, sz in enumerate(a.shape):
            if sz > 1:
                by_size.setdefault(int(sz), []).append((n, ax))

    for sz in sorted(by_size.keys(), reverse=True):
        group = by_size[sz]
        # Infer focus coordinate if a single axis index matches `where`
        focus = None
        if where is not None:
            axes = {ax for _, ax in group}
            if len(axes) == 1:
                ax0 = next(iter(axes))
                if ax0 < len(where) and 0 <= where[ax0] < sz:
                    focus = where[ax0]
        # Try shrinking all coupled (name, axis) together
        for s, e in _split_ranges(sz, focus):
            _emit(_apply_slices(case, group, s, e, f"+dd{sz}->{e - s}"))
        # If multiple inputs share this size (e.g. square M==K or batch==dim), also try
        # shrinking same-axis subsets and individual (name, axis) pairs.
        if len(group) > 1:
            by_ax: dict[int, list[tuple[str, int]]] = {}
            for n, ax in group:
                by_ax.setdefault(ax, []).append((n, ax))
            for ax, sub in by_ax.items():
                if len(sub) < len(group):
                    f_ax = where[ax] if (where is not None and ax < len(where) and where[ax] < sz) else None
                    for s, e in _split_ranges(sz, f_ax)[:2]:
                        _emit(_apply_slices(case, sub, s, e, f"+ax{ax}->{e - s}"))
            for pair in group:
                n, ax = pair
                f_ax = where[ax] if (where is not None and ax < len(where) and where[ax] < sz) else None
                for s, e in _split_ranges(sz, f_ax)[:2]:
                    _emit(_apply_slices(case, [pair], s, e, f"+{n}[{ax}]->{e - s}"))

    return out


def dd_param_candidates(case: Case) -> list[Case]:
    """Generate delta-debug parameter-simplified candidates for `case.params`."""
    params = case.params or {}
    if not params:
        return []
    out: list[Case] = []
    for k, v in params.items():
        if isinstance(v, bool):
            if v:
                p = dict(params)
                p[k] = False
                out.append(replace(case, params=p, tag=case.tag + f"+{k}=F"))
        elif isinstance(v, int):
            if v > 1:
                for cand in dict.fromkeys([1, v // 2, 0] if k in ("padding", "pad", "offset", "diagonal") else [1, v // 2]):
                    if cand < v:
                        p = dict(params)
                        p[k] = cand
                        out.append(replace(case, params=p, tag=case.tag + f"+{k}={cand}"))
            elif v == 1 and k in ("padding", "pad", "offset", "diagonal"):
                p = dict(params)
                p[k] = 0
                out.append(replace(case, params=p, tag=case.tag + f"+{k}=0"))
            elif v < 0:
                p = dict(params)
                p[k] = 0
                out.append(replace(case, params=p, tag=case.tag + f"+{k}=0"))
        elif isinstance(v, float):
            if v not in (0.0, 1.0):
                for cand in (1.0, 0.0):
                    p = dict(params)
                    p[k] = cand
                    out.append(replace(case, params=p, tag=case.tag + f"+{k}={cand}"))
        elif isinstance(v, (list, tuple)) and v and all(isinstance(x, int) for x in v):
            ctor = tuple if isinstance(v, tuple) else list
            # Shrink positive entries toward 1 (or 0 for padding)
            floor_val = 0 if "pad" in k else 1
            if any(x > floor_val for x in v):
                p = dict(params)
                p[k] = ctor(max(floor_val, x // 2) if x > floor_val else x for x in v)
                if p[k] != v:
                    out.append(replace(case, params=p, tag=case.tag + f"+{k}half"))
                p1 = dict(params)
                p1[k] = ctor(floor_val for _ in v)
                if p1[k] != v and p1[k] != p[k]:
                    out.append(replace(case, params=p1, tag=case.tag + f"+{k}min"))
            # Drop one element from a multi-axis tuple/list (e.g. axes=(0, 1) -> (0,))
            if len(v) > 1 and k in ("axis", "axes", "dim", "dims"):
                for i in range(len(v)):
                    p = dict(params)
                    p[k] = ctor(v[:i] + v[i + 1:])
                    out.append(replace(case, params=p, tag=case.tag + f"+{k}drop{i}"))
    return out


def _meta_nelem(mc) -> int:
    return sum(v.case.nelem() for v in mc.variants)


def _meta_complexity(mc) -> tuple[int, int, int]:
    cs = [case_complexity(v.case) for v in mc.variants]
    return (sum(c[0] for c in cs), sum(c[1] for c in cs), sum(c[2] for c in cs))


def _slice_variant_preserving_view(case: Case, targets: list[tuple[str, int]], start: int, stop: int,
                                   tag: str) -> Optional[Case]:
    """Slice `(name, axis)` on a variant, preserving simple `transpose` views on the storage array
    when possible so layout relations stay non-contiguous."""
    if not any(case.views.get(n) for n, _ in targets):
        return _apply_slices(case, targets, start, stop, tag)
    ins = dict(case.inputs)
    views = dict(case.views)
    new_len = stop - start
    for n, ax in targets:
        vops = case.views.get(n) or []
        if len(vops) == 1 and vops[0][0] == "transpose":
            perm = list(vops[0][1])
            if ax >= len(perm):
                return None
            base_ax = perm[ax]
            base = ins[n]
            if stop > base.shape[base_ax] or new_len >= base.shape[base_ax]:
                return None
            ins[n] = _slice_axis(base, base_ax, start, stop)
        else:
            # Fall back to slicing the logical array
            return _apply_slices(case, targets, start, stop, tag)
    ins = _clamp_indices(ins, case, new_len)
    return replace(case, inputs=ins, views=views, tag=case.tag + tag)


def _meta_candidates(mc, m: Optional[Mismatch]) -> list:
    """Generate shape and parameter delta-debug candidates for a `MetaCase`."""
    from .metamorphic import Compare, MetaCase, Variant

    if not mc.variants:
        return []
    c0 = mc.variants[0].case
    logicals0 = {n: np.asarray(c0.logical(n)) for n in c0.inputs}
    where = tuple(int(v) for v in m.where) if (m is not None and m.where is not None) else None

    # For batch relations, avoid slicing the batch axis that `sel` slices over.
    batch_sel = None
    if mc.relation == "batch" and mc.note:
        try:
            batch_sel = json.loads(mc.note).get("sel")
        except Exception:  # noqa: BLE001
            batch_sel = None
    protected_ax = batch_sel[0] if (batch_sel and len(batch_sel) == 3) else None

    out = []
    # 1. Synchronous shape shrinking across all variants (for shared sizes > 1)
    by_size: dict[int, list[tuple[str, int]]] = {}
    for n, a in logicals0.items():
        for ax, sz in enumerate(a.shape):
            if sz > 1 and ax != protected_ax:
                by_size.setdefault(int(sz), []).append((n, ax))

    for sz in sorted(by_size.keys(), reverse=True):
        group = by_size[sz]
        # Keep only (n, ax) present with the same size across all variants
        common = [
            (n, ax) for (n, ax) in group
            if all(n in v.case.inputs and ax < v.case.logical(n).ndim and v.case.logical(n).shape[ax] == sz
                   for v in mc.variants)
        ]
        if not common:
            continue
        focus = None
        if where is not None:
            axes = {ax for _, ax in common}
            if len(axes) == 1:
                ax0 = next(iter(axes))
                if ax0 < len(where) and 0 <= where[ax0] < sz:
                    focus = where[ax0]
        for s, e in _split_ranges(sz, focus):
            new_vars = []
            ok = True
            for v in mc.variants:
                vc = _slice_variant_preserving_view(v.case, common, s, e, f"+mdd{sz}->{e - s}")
                if vc is None:
                    ok = False
                    break
                new_vars.append(Variant(v.label, v.spec, vc))
            if ok:
                nmc = MetaCase(
                    mc.relation, mc.kind, mc.spec, mc.cls, mc.rel, new_vars,
                    compares=[Compare(cp.a, cp.b, fits=cp.fits, sort_axis=cp.sort_axis) for cp in mc.compares],
                    skip_outs=set(mc.skip_outs), sort_outs=set(mc.sort_outs),
                    sort_axis=mc.sort_axis, note=mc.note,
                )
                out.append(nmc)

    # 2. Synchronous parameter simplification across all variants
    for pc in dd_param_candidates(c0):
        new_vars = [Variant(v.label, v.spec, replace(v.case, params=dict(pc.params), tag=v.case.tag + "+pdd"))
                    for v in mc.variants]
        nmc = MetaCase(
            mc.relation, mc.kind, mc.spec, mc.cls, mc.rel, new_vars,
            compares=[Compare(cp.a, cp.b, fits=cp.fits, sort_axis=cp.sort_axis) for cp in mc.compares],
            skip_outs=set(mc.skip_outs), sort_outs=set(mc.sort_outs),
            sort_axis=mc.sort_axis, note=mc.note,
        )
        out.append(nmc)

    return out


def minimise_meta(mc, m0: Mismatch, *, require_cpu_holds: bool = False,
                  max_evals: int = 24,
                  run_variants_fn: Optional[Callable] = None,
                  compare_fn: Optional[Callable] = None):
    """Delta-debug minimise a `MetaCase` while preserving its GPU violation (and CPU holding
    when `require_cpu_holds=True`). Returns `(minimised_mc, mismatch, evals)`."""
    from . import metamorphic as M

    run_v = run_variants_fn or M.run_variants
    cmp_v = compare_fn or M.compare_outputs

    cur, cur_m = mc, m0
    evals = 0
    progress = True
    while progress and evals < max_evals:
        progress = False
        cands = sorted(_meta_candidates(cur, cur_m), key=_meta_complexity)
        cur_score = _meta_complexity(cur)
        for cand in cands:
            if evals >= max_evals:
                break
            if _meta_complexity(cand) >= cur_score:
                continue
            evals += 1
            try:
                outs, errs = run_v(cand, "gpu")
            except Exception:  # noqa: BLE001
                continue
            if any(e is not None for e in errs):
                continue
            m = cmp_v(cand, outs)
            if m is None or m.kind != m0.kind:
                continue
            if require_cpu_holds:
                try:
                    oc, ec = run_v(cand, "cpu")
                except Exception:  # noqa: BLE001
                    continue
                if any(e is not None for e in ec) or cmp_v(cand, oc) is not None:
                    continue
            cur, cur_m = cand, m
            progress = True
            break
    return cur, cur_m, evals
