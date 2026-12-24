"""Stage B's threadgroup sample: which threadgroups of a launch run, in which order (the Lean
finder's, airlean/lean/stageb.py, and the interpreter's, `Machine.tg_list`)."""
from __future__ import annotations

import itertools
import random


def _tg_head(d, opt, seed: int, tg_sample):
    """Build the priority head of threadgroups shared by `tg_plan` and `tg_list`.
    Returns `(explicit_or_none, dims, head_dict, full, extra)`."""
    tpg = d.threadgroups_per_grid()
    X, Y, Z = (list(tpg) + [1, 1, 1])[:3]
    total = X * Y * Z
    if total == 0 or 0 in d.threads_per_threadgroup or 0 in d.threads_per_grid():
        return [], (X, Y, Z), {}, False, None
    if isinstance(tg_sample, (list, tuple)):
        out = []
        for c in tg_sample:
            c = tuple(c) + (0,) * (3 - len(c))
            if all(0 <= c[k] < (X, Y, Z)[k] for k in range(3)):
                out.append(c)
        return out, (X, Y, Z), {}, False, None
    head = dict.fromkeys((x, y, z) for z in (0, Z - 1) for y in (0, Y - 1) for x in (0, X - 1))
    full = tg_sample == "all" or total <= opt.max_auto_threadgroups
    if opt.shape_threadgroups:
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
    extra = (rng, (X, Y, Z), set(head)) if opt.tg_extra_time and opt.max_extra_threadgroups else None
    return None, (X, Y, Z), head, False, extra


MAX_STAGEB_THREADGROUPS = 4096


def _normalize_grid(grid) -> tuple[int, int, int]:
    dims = (list(grid) + [1, 1, 1])[:3]
    return int(dims[0]), int(dims[1]), int(dims[2])


def _lin_to_tg(idx: int, dims: tuple[int, int, int]) -> tuple[int, int, int]:
    X, Y, _Z = dims
    return (idx % X, (idx // X) % Y, idx // (X * Y))


def affine_overlap_pairs(
    grid: tuple[int, int, int],
    *,
    stride_bytes: int,
    span_bytes: int,
    max_pairs: int = 8,
) -> list[tuple[tuple[int, int, int], tuple[int, int, int]]]:
    """Analytically find concrete colliding threadgroup pairs `(tg_a, tg_b)` for an affine
    per-threadgroup access `[base + stride_bytes * g, base + stride_bytes * g + span_bytes)`.

    Returns `[]` whenever intervals are provably pairwise disjoint (`span_bytes <= stride_bytes`
    for `stride_bytes > 0`, empty spans, or single-TG grids). When `span_bytes > stride_bytes`
    (or `stride_bytes == 0` with `span_bytes > 0`), deterministically selects colliding pairs
    including high-index tail, wrap, strided, and post-4,095 boundary pairs so Stage B can test
    cross-TG races on launches exceeding `MAX_STAGEB_THREADGROUPS` (4,096).

    Zero-FP: Python only proposes concrete TG coordinates; Lean's Stage B and replay decide.
    """
    X, Y, Z = _normalize_grid(grid)
    total = X * Y * Z
    if X <= 0 or Y <= 0 or Z <= 0 or total <= 1 or span_bytes <= 0 or stride_bytes < 0 or max_pairs <= 0:
        return []
    if stride_bytes > 0 and span_bytes <= stride_bytes:
        return []

    max_delta = total - 1 if stride_bytes == 0 else min(total - 1, (span_bytes - 1) // stride_bytes)
    if max_delta < 1:
        return []

    pairs: list[tuple[int, int]] = []
    seen: set[tuple[int, int]] = set()

    def add_pair(g1: int, g2: int) -> None:
        if len(pairs) >= max_pairs:
            return
        if g1 > g2:
            g1, g2 = g2, g1
        if g1 < 0 or g2 >= total or g1 == g2:
            return
        if (g2 - g1) * stride_bytes >= span_bytes:
            return
        key = (g1, g2)
        if key not in seen:
            seen.add(key)
            pairs.append(key)

    # 1. Low-index and high-index tail boundary collisions (tail > 4095 for total > 4096)
    add_pair(0, 1)
    add_pair(total - 2, total - 1)

    # 2. Collisions straddling and immediately past the Stage B 4,096-TG cap
    if total > MAX_STAGEB_THREADGROUPS:
        add_pair(MAX_STAGEB_THREADGROUPS - 1, MAX_STAGEB_THREADGROUPS)
        add_pair(MAX_STAGEB_THREADGROUPS, MAX_STAGEB_THREADGROUPS + 1)

    # 3. Maximum-distance strided overlap pairs (boundary, past-4095, and low-index)
    if max_delta > 1:
        add_pair(total - 1 - max_delta, total - 1)
        if total > MAX_STAGEB_THREADGROUPS:
            add_pair(MAX_STAGEB_THREADGROUPS, MAX_STAGEB_THREADGROUPS + max_delta)
            add_pair(MAX_STAGEB_THREADGROUPS - 1, MAX_STAGEB_THREADGROUPS - 1 + max_delta)
        add_pair(0, max_delta)
    if stride_bytes == 0:
        add_pair(0, total - 1)

    # 4. 2D/3D axis-wrap collisions (row/plane boundaries, both tail and head)
    if Y > 1:
        add_pair(total - X - 1, total - X)
        add_pair(X - 1, X)
    if Z > 1:
        plane = X * Y
        add_pair(total - plane - 1, total - plane)
        add_pair(plane - 1, plane)

    # 5. High-index and interior quarter/midpoint collisions
    add_pair((3 * total) // 4, (3 * total) // 4 + 1)
    add_pair(total // 2, total // 2 + 1)
    add_pair(total // 4, total // 4 + 1)

    # 6. Power-of-two boundaries, largest first (prioritizing high-index collisions > 4095)
    k = (total - 1).bit_length() - 1
    while k >= 1 and len(pairs) < max_pairs:
        p = 1 << k
        add_pair(p - 1, p)
        if max_delta > 1:
            add_pair(p - 1, p - 1 + max_delta)
        k -= 1

    # 7. Deterministic backfill if max_pairs is still not met
    if len(pairs) < max_pairs:
        step = max(1, (total - 1) // max(1, max_pairs))
        for g in range(total - 2, -1, -step):
            add_pair(g, g + 1)
            if len(pairs) >= max_pairs:
                break
        if len(pairs) < max_pairs:
            for g in range(total - 1):
                add_pair(g, g + 1)
                if len(pairs) >= max_pairs:
                    break

    dims = (X, Y, Z)
    return [(_lin_to_tg(g1, dims), _lin_to_tg(g2, dims)) for g1, g2 in pairs]


def augment_with_affine_overlaps(
    tgs,
    grid: tuple[int, int, int],
    *,
    strides=(),
    limit: int = MAX_STAGEB_THREADGROUPS,
    max_pairs_per_stride: int = 8,
) -> list[tuple[int, int, int]]:
    """Deterministically inject analytical affine overlap TG pairs into `tgs` without
    exceeding `limit`.

    - When `strides` is empty (or every stride is pairwise disjoint), `tgs` is returned
      unchanged (up to `limit`).
    - Each entry of `strides` is `(stride_bytes, span_bytes)` or
      `(stride_bytes, span_bytes, max_pairs)`.
    - Both threadgroups of every accepted colliding pair are guaranteed to appear in the
      returned list while preserving the relative priority order of `tgs` (evicting only
      trailing non-pinned entries if `len(tgs)` would otherwise exceed `limit`).
    """
    if limit <= 0:
        return []
    base_raw = list(tgs)
    if not strides:
        return base_raw[:limit]

    pairs: list[tuple[tuple[int, int, int], tuple[int, int, int]]] = []
    seen_pairs: set[tuple[tuple[int, int, int], tuple[int, int, int]]] = set()
    for spec in strides:
        if len(spec) == 3:
            stride_b, span_b, mp = int(spec[0]), int(spec[1]), int(spec[2])
        else:
            stride_b, span_b, mp = int(spec[0]), int(spec[1]), max_pairs_per_stride
        for pair in affine_overlap_pairs(grid, stride_bytes=stride_b, span_bytes=span_b, max_pairs=mp):
            if pair not in seen_pairs:
                seen_pairs.add(pair)
                pairs.append(pair)

    if not pairs:
        return base_raw[:limit]

    base = list(dict.fromkeys(base_raw))
    pinned: list[tuple[int, int, int]] = []
    pinned_set: set[tuple[int, int, int]] = set()
    for a, b in pairs:
        need = [c for c in (a, b) if c not in pinned_set]
        if len(pinned) + len(need) <= limit:
            pinned.extend(need)
            pinned_set.update(need)

    rem_slots = limit - len(pinned)
    out: list[tuple[int, int, int]] = []
    seen: set[tuple[int, int, int]] = set()
    non_pinned_kept = 0
    for c in base:
        if c in pinned_set:
            out.append(c)
            seen.add(c)
        elif non_pinned_kept < rem_slots:
            out.append(c)
            seen.add(c)
            non_pinned_kept += 1
    for c in pinned:
        if c not in seen:
            out.append(c)
            seen.add(c)
    return out


def tg_plan(d, opt, seed: int, tg_sample, *, overlap_strides=(), overlap_limit: int = MAX_STAGEB_THREADGROUPS):
    """(head_tgs, raster_rest, extra_state): compact form of `tg_list` for `leaneval`.
    When `raster_rest` is True, `leaneval` runs `head_tgs` first and then every remaining
    threadgroup in raster order without serializing all grid coordinates in JSON."""
    explicit, dims, head, full, extra = _tg_head(d, opt, seed, tg_sample)
    if explicit is not None:
        return explicit, False, None
    head_list = list(head)
    if overlap_strides:
        total = dims[0] * dims[1] * dims[2]
        if not full or total > overlap_limit:
            head_list = augment_with_affine_overlaps(head_list, dims, strides=overlap_strides, limit=overlap_limit)
            if extra is not None:
                rng, edims, done = extra
                done.update(head_list)
                extra = (rng, edims, done)
    if full:
        return head_list, True, None
    return head_list, False, extra


def tg_list(d, opt, seed: int, tg_sample, *, overlap_strides=(), overlap_limit: int = MAX_STAGEB_THREADGROUPS):
    """(threadgroups, extra): the threadgroups to run, in priority order, so that a time limit
    (which cuts the sequence from the end) keeps the groups where index bugs show: the corners of
    the grid first (first and last group along each axis; the last ones hold the partial tiles),
    then the shape groups (`shape_tgs`), then for "all" (and grids of at most
    `max_auto_threadgroups`) every other group in raster order, for "auto" seeded random groups.
    An explicit list runs as given (the groups inside the grid). A list, except for "all", where
    the rest of the grid is generated lazily (it can have millions of groups). `extra`: the state
    of the adaptive sampling's further random groups (`extra`), or None."""
    explicit, (X, Y, Z), head, full, extra = _tg_head(d, opt, seed, tg_sample)
    if explicit is not None:
        return explicit, None
    if overlap_strides:
        total = X * Y * Z
        if not full or total > overlap_limit:
            aug = augment_with_affine_overlaps(list(head), (X, Y, Z), strides=overlap_strides, limit=overlap_limit)
            head = dict.fromkeys(aug)
            if extra is not None:
                rng, edims, done = extra
                done.update(head)
                extra = (rng, edims, done)
    if full:
        raster = ((x, y, z) for z in range(Z) for y in range(Y) for x in range(X))
        rest = (c for c in raster if c not in head)
        return (list(head) + list(rest) if tg_sample != "all" else itertools.chain(head, rest)), None
    return list(head), extra


def shape_tgs(d, tpg) -> list:
    """Threadgroups whose position makes index arithmetic differ, in priority order."""
    X, Y, Z = tpg
    T = (list(d.threads_per_threadgroup) + [1, 1, 1])[:3]
    G = (list(d.threads_per_grid()) + [1, 1, 1])[:3]
    Tn = T[0] * T[1] * T[2]
    if Tn == 0:
        return []
    out = []

    def add(c):
        if all(0 <= c[k] < tpg[k] for k in range(3)):
            out.append(tuple(c))
    # thread positions / linear indices crossing 2^k
    for k in (31, 32, 16, 15, 24):
        for L in ((1 << k) - 1, 1 << k):
            for ax in range(3):            # per-dimension thread position
                if L < G[ax]:
                    c = [0, 0, 0]
                    c[ax] = L // T[ax]
                    add(c)
            if L < G[0] * G[1] * G[2]:     # row-major linear thread position
                x, y, z = L % G[0], (L // G[0]) % G[1], L // (G[0] * G[1])
                add((x // T[0], y // T[1], z // T[2]))
            lt = L // Tn                   # linear threadgroup index x threads per group
            if lt < X * Y * Z:
                add((lt % X, (lt // X) % Y, lt // (X * Y)))
    # penultimate threadgroups (right before the final/partial tile on each axis, where
    # off-by-one and halo/neighbor bugs commonly trigger)
    if X >= 3:
        add((X - 2, 0, 0))
        if Y >= 2 or Z >= 2:
            add((X - 2, Y - 1, Z - 1))
    if Y >= 3:
        add((0, Y - 2, 0))
        if X >= 2 or Z >= 2:
            add((X - 1, Y - 2, Z - 1))
    if Z >= 3:
        add((0, 0, Z - 2))
        if X >= 2 or Y >= 2:
            add((X - 1, Y - 1, Z - 2))
    if X >= 3 and Y >= 3:
        add((X - 2, Y - 2, 0))
        if Z >= 3:
            add((X - 2, Y - 2, Z - 2))
    # 2D and 3D edge midpoints and interior center
    if X >= 3 and Y >= 2:
        add((X // 2, 0, 0))
        add((X // 2, Y - 1, 0))
    if Y >= 3 and X >= 2:
        add((0, Y // 2, 0))
        add((X - 1, Y // 2, 0))
    if X >= 3 and Y >= 3:
        add((X // 2, Y // 2, 0))
    if Z >= 3 and (X >= 2 or Y >= 2):
        add((0, 0, Z // 2))
        add((X - 1, Y - 1, Z // 2))
        add((X // 2, Y // 2, Z - 1))
        add((X // 2, Y // 2, Z // 2))
    # power-of-two boundaries of the threadgroup grid, largest first
    for ax in range(3):
        n = tpg[ax]
        j = n.bit_length()
        while j > 0:
            for v in ((1 << j) - 1, 1 << j):
                if 0 < v < n - 1:
                    c = [0, 0, 0]
                    c[ax] = v
                    add(c)
            j -= 1
    return out


def extra(state, opt, n: int) -> list:
    """The adaptive sampling's seeded random threadgroups (`Machine._run_extra`'s sequence), up to
    `max_extra_threadgroups` (bounded at runtime by `tg_extra_time` and `tg_extra_factor`);
    `state`: `tg_list`'s, which this advances."""
    if state is None or not opt.tg_extra_time > 0:
        return []
    rng, (X, Y, Z), done = state
    want = min(opt.max_extra_threadgroups, X * Y * Z - len(done))
    out = []
    while len(out) < want:
        c = (rng.randrange(X), rng.randrange(Y), rng.randrange(Z))
        if c not in done:
            done.add(c)
            out.append(c)
    return out
