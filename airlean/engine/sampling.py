"""Stage B's threadgroup sample: which threadgroups of a launch run, in which order (the Lean
finder's, airlean/lean/stageb.py, and the interpreter's, `Machine.tg_list`)."""
from __future__ import annotations

import itertools
import random


def tg_plan(d, opt, seed: int, tg_sample):
    """(head_tgs, raster_rest, extra_state): compact form of `tg_list` for `leaneval`.
    When `raster_rest` is True, `leaneval` runs `head_tgs` first and then every remaining
    threadgroup in raster order without serializing all grid coordinates in JSON."""
    tpg = d.threadgroups_per_grid()
    X, Y, Z = (list(tpg) + [1, 1, 1])[:3]
    total = X * Y * Z
    if isinstance(tg_sample, (list, tuple)):
        out = []
        for c in tg_sample:
            c = tuple(c) + (0,) * (3 - len(c))
            if all(0 <= c[k] < (X, Y, Z)[k] for k in range(3)):
                out.append(c)
        return out, False, None
    head = dict.fromkeys((x, y, z) for z in (0, Z - 1) for y in (0, Y - 1) for x in (0, X - 1))
    full = tg_sample == "all" or total <= opt.max_auto_threadgroups
    if opt.shape_threadgroups:
        n = len(head)
        for c in shape_tgs(d, (X, Y, Z)):
            if not full and len(head) - n >= opt.max_shape_threadgroups:
                break
            head.setdefault(c)
    if full:
        return list(head), True, None
    rng = random.Random(seed * 7919 + 3)
    for _ in range(opt.random_threadgroups):
        head.setdefault((rng.randrange(X), rng.randrange(Y), rng.randrange(Z)))
    out = list(head)
    extra = (rng, (X, Y, Z), set(out)) if opt.tg_extra_time and opt.max_extra_threadgroups else None
    return out, False, extra


def tg_list(d, opt, seed: int, tg_sample):
    """(threadgroups, extra): the threadgroups to run, in priority order, so that a time limit
    (which cuts the sequence from the end) keeps the groups where index bugs show: the corners of
    the grid first (first and last group along each axis; the last ones hold the partial tiles),
    then the shape groups (`shape_tgs`), then for "all" (and grids of at most
    `max_auto_threadgroups`) every other group in raster order, for "auto" seeded random groups.
    An explicit list runs as given (the groups inside the grid). A list, except for "all", where
    the rest of the grid is generated lazily (it can have millions of groups). `extra`: the state
    of the adaptive sampling's further random groups (`extra`), or None."""
    tpg = d.threadgroups_per_grid()
    X, Y, Z = (list(tpg) + [1, 1, 1])[:3]
    total = X * Y * Z
    if isinstance(tg_sample, (list, tuple)):
        out = []
        for c in tg_sample:
            c = tuple(c) + (0,) * (3 - len(c))
            if all(0 <= c[k] < (X, Y, Z)[k] for k in range(3)):
                out.append(c)
        return out, None
    head = dict.fromkeys((x, y, z) for z in (0, Z - 1) for y in (0, Y - 1) for x in (0, X - 1))
    full = tg_sample == "all" or total <= opt.max_auto_threadgroups
    if opt.shape_threadgroups:
        n = len(head)
        for c in shape_tgs(d, (X, Y, Z)):
            if not full and len(head) - n >= opt.max_shape_threadgroups:
                break
            head.setdefault(c)
    if full:
        raster = ((x, y, z) for z in range(Z) for y in range(Y) for x in range(X))
        rest = (c for c in raster if c not in head)
        return (list(head) + list(rest) if tg_sample != "all" else itertools.chain(head, rest)), None
    rng = random.Random(seed * 7919 + 3)
    for _ in range(opt.random_threadgroups):
        head.setdefault((rng.randrange(X), rng.randrange(Y), rng.randrange(Z)))
    out = list(head)
    extra = (rng, (X, Y, Z), set(out)) if opt.tg_extra_time and opt.max_extra_threadgroups else None
    return out, extra


def shape_tgs(d, tpg) -> list:
    """Threadgroups whose position makes index arithmetic differ, in priority order."""
    X, Y, Z = tpg
    T = (list(d.threads_per_threadgroup) + [1, 1, 1])[:3]
    G = (list(d.threads_per_grid()) + [1, 1, 1])[:3]
    Tn = T[0] * T[1] * T[2]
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
