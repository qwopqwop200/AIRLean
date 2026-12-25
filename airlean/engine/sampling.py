"""Stage B's threadgroup sample delegated to compiled Lean `enginecmd sample_tgs`."""
from __future__ import annotations

import itertools
import random

from airlean.lean import corecmd

MAX_STAGEB_THREADGROUPS = 4096


def _normalize_grid(grid) -> tuple[int, int, int]:
    d = (list(grid) + [1, 1, 1])[:3]
    return int(d[0]), int(d[1]), int(d[2])


def _lin_to_tg(idx: int, dims: tuple[int, int, int]) -> tuple[int, int, int]:
    return (idx % dims[0], (idx // dims[0]) % dims[1], idx // (dims[0] * dims[1]))


def _tg_head(d, opt, seed: int, tg_sample):
    X, Y, Z = _normalize_grid(d.threadgroups_per_grid())
    total = X * Y * Z
    if total == 0 or 0 in d.threads_per_threadgroup or 0 in d.threads_per_grid():
        return [], (X, Y, Z), {}, False, None
    if isinstance(tg_sample, (list, tuple)):
        return [c for raw in tg_sample if all(0 <= (c := (tuple(raw) + (0, 0, 0))[:3])[k] < (X, Y, Z)[k]
                                              for k in range(3))], (X, Y, Z), {}, False, None
    head = dict.fromkeys((x, y, z) for z in (0, Z - 1) for y in (0, Y - 1) for x in (0, X - 1))
    full = tg_sample == "all" or total <= opt.max_auto_threadgroups
    if opt.shape_threadgroups and len(head) < total:
        n = len(head)
        for c in shape_tgs(d, (X, Y, Z)):
            if not full and len(head) - n >= opt.max_shape_threadgroups:
                break
            head.setdefault(c)
    if full:
        return None, (X, Y, Z), head, True, None
    rng = random.Random(seed * 7919 + 3)
    for _ in range(opt.random_threadgroups):
        head.setdefault((rng.randrange(X), rng.randrange(Y), rng.randrange(Z)))
    st = (rng, (X, Y, Z), set(head)) if opt.tg_extra_time and opt.max_extra_threadgroups else None
    return None, (X, Y, Z), head, False, st


def affine_overlap_pairs(
    grid: tuple[int, int, int], *, stride_bytes: int, span_bytes: int, max_pairs: int = 8,
) -> list[tuple[tuple[int, int, int], tuple[int, int, int]]]:
    X, Y, Z = _normalize_grid(grid)
    total = X * Y * Z
    if min(X, Y, Z, span_bytes, max_pairs) <= 0 or total <= 1 or stride_bytes < 0 or (
        stride_bytes > 0 and span_bytes <= stride_bytes
    ):
        return []
    max_delta = total - 1 if stride_bytes == 0 else min(total - 1, (span_bytes - 1) // stride_bytes)
    if max_delta < 1:
        return []
    pairs, seen, cap = [], set(), MAX_STAGEB_THREADGROUPS

    def add(a: int, b: int) -> None:
        g1, g2 = (a, b) if a <= b else (b, a)
        if (len(pairs) < max_pairs and 0 <= g1 < g2 < total
                and (g2 - g1) * stride_bytes < span_bytes and (g1, g2) not in seen):
            seen.add((g1, g2))
            pairs.append((g1, g2))

    cands = [
        (0, 1), (total - 2, total - 1),
        *([(cap - 1, cap), (cap, cap + 1)] if total > cap else []),
        *([(total - 1 - max_delta, total - 1),
           *([(cap, cap + max_delta), (cap - 1, cap - 1 + max_delta)] if total > cap else []),
           (0, max_delta)] if max_delta > 1 else []),
        *([(0, total - 1)] if stride_bytes == 0 else []),
        *([(total - X - 1, total - X), (X - 1, X)] if Y > 1 else []),
        *([(total - X * Y - 1, total - X * Y), (X * Y - 1, X * Y)] if Z > 1 else []),
        ((3 * total) // 4, (3 * total) // 4 + 1), (total // 2, total // 2 + 1), (total // 4, total // 4 + 1),
    ]
    for g1, g2 in cands:
        add(g1, g2)
    for k in range((total - 1).bit_length() - 1, 0, -1):
        if len(pairs) >= max_pairs:
            break
        add((p := 1 << k) - 1, p)
        if max_delta > 1:
            add(p - 1, p - 1 + max_delta)
    if len(pairs) < max_pairs:
        step = max(1, (total - 1) // max(1, max_pairs))
        for g in itertools.chain(range(total - 2, -1, -step), range(total - 1)):
            add(g, g + 1)
            if len(pairs) >= max_pairs:
                break
    return [(_lin_to_tg(g1, (X, Y, Z)), _lin_to_tg(g2, (X, Y, Z))) for g1, g2 in pairs]


def augment_with_affine_overlaps(
    tgs, grid: tuple[int, int, int], *, strides=(), limit: int = MAX_STAGEB_THREADGROUPS, max_pairs_per_stride: int = 8,
) -> list[tuple[int, int, int]]:
    if limit <= 0:
        return []
    base_raw = list(tgs)
    pairs = list(dict.fromkeys(
        p for s in strides for p in affine_overlap_pairs(
            grid, stride_bytes=int(s[0]), span_bytes=int(s[1]),
            max_pairs=int(s[2]) if len(s) == 3 else max_pairs_per_stride,
        )
    )) if strides else []
    if not pairs:
        return base_raw[:limit]
    pinned: dict[tuple[int, int, int], None] = {}
    for a, b in pairs:
        if len(pinned) + len(need := [c for c in (a, b) if c not in pinned]) <= limit:
            pinned.update(dict.fromkeys(need))
    rem, out, seen = limit - len(pinned), [], set()
    for c in dict.fromkeys(base_raw):
        if c in pinned or rem > 0:
            rem -= 0 if c in pinned else 1
            out.append(c)
            seen.add(c)
    return out + [c for c in pinned if c not in seen]


def _maybe_augment(head_list, dims, full, extra_state, overlap_strides, overlap_limit):
    if overlap_strides and (not full or dims[0] * dims[1] * dims[2] > overlap_limit):
        head_list = augment_with_affine_overlaps(head_list, dims, strides=overlap_strides, limit=overlap_limit)
        if extra_state is not None:
            extra_state[2].update(head_list)
    return head_list, extra_state


def tg_plan(d, opt, seed: int, tg_sample, *, overlap_strides=(), overlap_limit: int = MAX_STAGEB_THREADGROUPS):
    explicit, dims, head, full, extra_state = _tg_head(d, opt, seed, tg_sample)
    if explicit is not None:
        return explicit, False, None
    head_list, extra_state = _maybe_augment(list(head), dims, full, extra_state, overlap_strides, overlap_limit)
    return (head_list, True, None) if full else (head_list, False, extra_state)


def tg_list(d, opt, seed: int, tg_sample, *, overlap_strides=(), overlap_limit: int = MAX_STAGEB_THREADGROUPS):
    explicit, dims, head, full, extra_state = _tg_head(d, opt, seed, tg_sample)
    if explicit is not None:
        return explicit, None
    head_list, extra_state = _maybe_augment(list(head), dims, full, extra_state, overlap_strides, overlap_limit)
    if full:
        head_set, (X, Y, Z) = dict.fromkeys(head_list), dims
        rest = (c for z in range(Z) for y in range(Y) for x in range(X) if (c := (x, y, z)) not in head_set)
        return (head_list + list(rest) if tg_sample != "all" else itertools.chain(head_list, rest)), None
    return head_list, extra_state


def shape_tgs(d, tpg) -> list:
    """Threadgroups where index arithmetic differs, delegating grid sampling to Lean `enginecmd sample_tgs`."""
    X, Y, Z = _normalize_grid(tpg)
    T, G = _normalize_grid(d.threads_per_threadgroup), _normalize_grid(d.threads_per_grid())
    Tn = T[0] * T[1] * T[2]
    if Tn == 0 or X * Y * Z == 0:
        return []
    out: list[tuple[int, int, int]] = []
    for k in (31, 32, 16, 15, 24):
        for L in ((1 << k) - 1, 1 << k):
            for ax in range(3):
                if L < G[ax] and (v := L // T[ax]) < (X, Y, Z)[ax]:
                    out.append((v, 0, 0) if ax == 0 else ((0, v, 0) if ax == 1 else (0, 0, v)))
            if L < G[0] * G[1] * G[2]:
                c = ((L % G[0]) // T[0], ((L // G[0]) % G[1]) // T[1], (L // (G[0] * G[1])) // T[2])
                if all(0 <= c[i] < (X, Y, Z)[i] for i in range(3)):
                    out.append(c)
            if (lt := L // Tn) < X * Y * Z:
                out.append(_lin_to_tg(lt, (X, Y, Z)))
    lean_tgs = corecmd.ask("enginecmd", "sample_tgs", grid=[X, Y, Z], tg=[1, 1, 1], budget=64, structural=True)["tgs"]
    return out + [(int(c[0]), int(c[1]), int(c[2])) for c in lean_tgs]


def extra(state, opt, n: int) -> list:
    if state is None or not opt.tg_extra_time > 0:
        return []
    rng, (X, Y, Z), done = state
    want, out = min(opt.max_extra_threadgroups, X * Y * Z - len(done)), []
    while len(out) < want:
        if (c := (rng.randrange(X), rng.randrange(Y), rng.randrange(Z))) not in done:
            done.add(c)
            out.append(c)
    return out
