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


def _adjust_coupled_params(params: dict, old_size: int, new_len: int) -> dict:
    """Keep parameters coupled to a shrunken axis size valid (`k`, `groups`, `n`, `splits`, etc.)."""
    if not params or new_len <= 0:
        return dict(params or {})
    out = dict(params)
    for key, val in params.items():
        if isinstance(val, bool):
            continue
        if isinstance(val, int):
            if key in ("k", "topk", "n", "num_samples", "window", "kernel_size", "pool_size"):
                if val > new_len:
                    out[key] = max(1, new_len)
            elif key in ("groups", "num_groups"):
                if val > 1 and (val > new_len or new_len % val != 0):
                    # Pick largest divisor of new_len <= val
                    div = next((d for d in range(min(val, new_len), 0, -1) if new_len % d == 0), 1)
                    out[key] = div
            elif key in ("splits", "sections", "chunks") and val > new_len:
                out[key] = max(1, new_len)
            elif key == "diagonal" and abs(val) >= new_len:
                out[key] = 0
        elif isinstance(val, (list, tuple)) and val and all(isinstance(x, int) and not isinstance(x, bool) for x in val):
            if key in ("kernel_size", "pool_size", "output_size"):
                ctor = tuple if isinstance(val, tuple) else list
                adj = ctor(min(x, new_len) if x == old_size or x > new_len else x for x in val)
                if adj != val:
                    out[key] = adj
    return out


def _slice_input_preserving_view(
    base: np.ndarray,
    vops: list,
    ax: int,
    start: int,
    stop: int,
) -> Optional[tuple[np.ndarray, list]]:
    """Shrink logical axis `ax` to `[start:stop]` while preserving non-contiguous view ops
    (`transpose`, `flip`, `slice`, `broadcast`, `expand_dims`, `offset`, and compositions)."""
    from .backends import np_view

    if stop <= start or start < 0:
        return None
    new_len = stop - start
    if not vops:
        if ax >= base.ndim or stop > base.shape[ax] or new_len >= base.shape[ax]:
            return None
        return _slice_axis(base, ax, start, stop), []

    # Compute intermediate shapes forward so we can walk backward accurately.
    shapes = [base.shape]
    cur = base
    for op in vops:
        cur = np_view(cur, [op])
        shapes.append(cur.shape)
    if ax >= shapes[-1].__len__() or stop > shapes[-1][ax] or new_len >= shapes[-1][ax]:
        return None

    new_ops = list(vops)
    cur_ax: Optional[int] = ax
    cur_start, cur_stop = start, stop

    for idx in range(len(vops) - 1, -1, -1):
        op = new_ops[idx]
        in_shape = shapes[idx]
        out_shape = shapes[idx + 1]
        kind = op[0]
        if cur_ax is None:
            continue
        if kind == "transpose":
            perm = list(op[1])
            cur_ax = int(perm[cur_ax])
        elif kind == "flip":
            flip_ax = int(op[1]) % len(out_shape)
            if cur_ax == flip_ax:
                n = out_shape[cur_ax]
                cur_start, cur_stop = n - cur_stop, n - cur_start
        elif kind == "slice":
            sls = [list(s) for s in op[1]]
            s0, s1, step = sls[cur_ax]
            step_i = 1 if step is None else int(step)
            if step_i <= 0:
                return None
            n_in = in_shape[cur_ax]
            base_start = 0 if s0 is None else (s0 if s0 >= 0 else max(0, n_in + s0))
            new_s0 = base_start + cur_start * step_i
            new_s1 = new_s0 + (cur_stop - cur_start - 1) * step_i + 1
            if new_s1 > n_in:
                return None
            sls[cur_ax] = [new_s0, new_s1, step]
            new_ops[idx] = ("slice", sls)
            cur_ax = None  # absorbed cleanly into the slice view op!
        elif kind == "broadcast":
            tgt = list(op[1])
            tgt[cur_ax] = cur_stop - cur_start
            new_ops[idx] = ("broadcast", tgt)
            if in_shape[cur_ax] == 1:
                cur_ax = None  # broadcast dim stays 1 on base
            elif in_shape[cur_ax] != out_shape[cur_ax]:
                return None
        elif kind == "expand_dims":
            ins_ax = int(op[1]) % len(out_shape)
            if cur_ax == ins_ax:
                return None
            if cur_ax > ins_ax:
                cur_ax -= 1
        elif kind == "offset":
            off, shp = int(op[1]), list(op[2])
            if cur_ax >= len(shp) or cur_stop > shp[cur_ax]:
                return None
            # Keep the unaligned element offset intact while shrinking the logical view shape!
            shp[cur_ax] = cur_stop - cur_start
            new_ops[idx] = ("offset", off, shp)
            need = off + int(np.prod(shp))
            if base.size < need:
                return None
            cur_ax = None
        else:
            return None

    new_base = base
    if cur_ax is not None:
        if cur_ax >= base.ndim or cur_stop > base.shape[cur_ax] or cur_stop <= cur_start:
            return None
        new_base = _slice_axis(base, cur_ax, cur_start, cur_stop)

    # Verify the rewritten view produces the exact expected shape.
    try:
        check = np_view(new_base, new_ops)
    except Exception:  # noqa: BLE001
        return None
    want = list(shapes[-1])
    want[ax] = new_len
    if check.shape != tuple(want):
        return None
    return new_base, new_ops


def _apply_slices(
    case: Case,
    targets: list[tuple[str, int]],
    start: int,
    stop: int,
    tag: str,
    *,
    preserve_views: bool = False,
) -> Optional[Case]:
    """Slice each `(input_name, axis)` in `targets` to `[start:stop]`, optionally preserving
    non-contiguous views and adjusting coupled parameters."""
    if stop <= start or start < 0:
        return None
    ins = {}
    views = dict(case.views)
    target_map: dict[str, list[int]] = {}
    for n, ax in targets:
        target_map.setdefault(n, []).append(ax)
    new_len = stop - start
    old_size = 0
    changed = False
    for n in case.inputs:
        if n in target_map:
            axes = sorted(set(target_map[n]))
            vops = list(case.views.get(n) or [])
            if preserve_views and vops:
                cur_base, cur_vops = case.inputs[n], vops
                old_size = max(old_size, *(case.logical(n).shape[ax] for ax in axes if ax < case.logical(n).ndim))
                for ax in axes:
                    res = _slice_input_preserving_view(cur_base, cur_vops, ax, start, stop)
                    if res is None:
                        return None
                    cur_base, cur_vops = res
                    changed = True
                ins[n] = cur_base
                views[n] = cur_vops
            else:
                a = np.asarray(case.logical(n), order="C")
                for ax in axes:
                    if ax >= a.ndim or stop > a.shape[ax] or new_len >= a.shape[ax]:
                        return None
                    old_size = max(old_size, a.shape[ax])
                    a = _slice_axis(a, ax, start, stop)
                    changed = True
                ins[n] = a
                views[n] = []
        else:
            ins[n] = case.inputs[n]
    if not changed:
        return None
    ins = _clamp_indices(ins, case, new_len)
    new_params = _adjust_coupled_params(case.params, old_size, new_len)
    return replace(case, inputs=ins, views=views, params=new_params, tag=case.tag + tag)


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
        if r not in seen and 0 <= r[0] < r[1] <= n and r != (0, n):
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
        sig = (
            tuple((n, c.logical(n).shape, bool(c.views.get(n))) for n in sorted(c.inputs)),
            json.dumps(c.params or {}, sort_keys=True, default=str),
        )
        if sig not in seen_shapes:
            seen_shapes.add(sig)
            out.append(c)

    has_views = any(case.views.get(n) for n in case.inputs)

    def _emit_pair(targets, s, e, tag):
        if has_views:
            _emit(_apply_slices(case, targets, s, e, tag + "v", preserve_views=True))
        _emit(_apply_slices(case, targets, s, e, tag, preserve_views=False))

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
            _emit_pair(group, s, e, f"+dd{sz}->{e - s}")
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
                        _emit_pair(sub, s, e, f"+ax{ax}->{e - s}")
            for pair in group:
                n, ax = pair
                f_ax = where[ax] if (where is not None and ax < len(where) and where[ax] < sz) else None
                for s, e in _split_ranges(sz, f_ax)[:2]:
                    _emit_pair([pair], s, e, f"+{n}[{ax}]->{e - s}")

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
    """Slice `(name, axis)` on a variant, preserving non-contiguous views (`transpose`, `flip`,
    `slice`, `broadcast`, `expand_dims`, `offset`, and chains) so layout relations stay intact."""
    c = _apply_slices(case, targets, start, stop, tag, preserve_views=True)
    if c is not None:
        return c
    return _apply_slices(case, targets, start, stop, tag, preserve_views=False)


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
