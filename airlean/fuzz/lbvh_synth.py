"""Dev-only adversarial duplicate-key LBVH & degenerate BVH input synthesizer."""
from __future__ import annotations

from dataclasses import dataclass, field
from typing import Literal

import numpy as np

CaseKind = Literal[
    "all_identical_morton", "boundary_duplicate_runs", "alternating_msb_morton",
    "coincident_centroids_triangles", "degenerate_zero_area_aabb", "tiny_edge_case",
]


@dataclass(frozen=True)
class LbvhTestCase:
    name: str
    kind: CaseKind
    morton_codes: np.ndarray
    aabbs_min: np.ndarray
    aabbs_max: np.ndarray
    notes: str = ""


@dataclass(frozen=True)
class KarrasSimResult:
    ok: bool
    bug_kind: str | None = None
    failing_node: int | None = None
    parents: list[int] = field(default_factory=list)
    left_children: list[int] = field(default_factory=list)
    right_children: list[int] = field(default_factory=list)


def _expand_bits_10(v: np.ndarray) -> np.ndarray:
    x = v.astype(np.uint32) & np.uint32(0x3FF)
    for mul, mask in ((0x00010001, 0xFF0000FF), (0x00000101, 0x0F00F00F), (0x00000011, 0xC30C30C3), (0x00000005, 0x49249249)):
        x = (x * np.uint32(mul)) & np.uint32(mask)
    return x


def morton3d_30bit(centroids: np.ndarray) -> np.ndarray:
    c = np.clip(np.nan_to_num(centroids, nan=0.0, posinf=1.0, neginf=0.0), 0.0, 1.0)
    q = np.minimum((c * 1024.0).astype(np.uint32), np.uint32(1023))
    return np.sort((_expand_bits_10(q[:, 0]) << np.uint32(2)) | (_expand_bits_10(q[:, 1]) << np.uint32(1)) | _expand_bits_10(q[:, 2]))


def synth_all_identical_morton(n: int = 64, code: int = 0x15555555) -> LbvhTestCase:
    return LbvhTestCase(
        f"all_identical_morton_n{n}", "all_identical_morton", np.full(n, code, dtype=np.uint32),
        np.full((n, 3), 0.5, dtype=np.float32), np.full((n, 3), 0.5, dtype=np.float32),
        "All keys identical: tests duplicate-key index tie-breaking.",
    )


def synth_boundary_duplicate_runs(n: int = 128) -> LbvhTestCase:
    codes = np.arange(n, dtype=np.uint32) << np.uint32(4)
    if n >= 8:
        codes[0:4], codes[n - 4 : n] = codes[0], codes[n - 4]
    for b in (16, 32, 64):
        if b + 3 < n:
            codes[b - 1 : b + 3] = codes[b - 1]
    codes = np.sort(codes)
    pts = (codes.astype(np.float32) / max(1.0, float(codes[-1] if n > 0 else 1)))[:, None]
    mins = np.repeat(pts, 3, axis=1)
    return LbvhTestCase(f"boundary_duplicate_runs_n{n}", "boundary_duplicate_runs", codes, mins, mins + np.float32(1e-4))


def synth_alternating_msb_morton(n: int = 64) -> LbvhTestCase:
    codes = np.sort(np.array([((i & 1) << 29) | ((i & 2) << 27) | (i >> 2) for i in range(n)], dtype=np.uint32))
    return LbvhTestCase(
        f"alternating_msb_morton_n{n}", "alternating_msb_morton", codes,
        np.zeros((n, 3), dtype=np.float32), np.ones((n, 3), dtype=np.float32) * np.float32(0.01),
    )


def synth_coincident_centroids(n: int = 32) -> LbvhTestCase:
    c = np.full((n, 3), 0.25, dtype=np.float32)
    r = (np.arange(1, n + 1, dtype=np.float32) * np.float32(1e-3))[:, None]
    return LbvhTestCase(f"coincident_centroids_n{n}", "coincident_centroids_triangles", morton3d_30bit(c), c - r, c + r)


def synth_degenerate_zero_area_aabb(n: int = 32, *, include_nan: bool = False) -> LbvhTestCase:
    t = np.linspace(0.0, 1.0, n, dtype=np.float32)
    mins = np.stack([t, np.zeros_like(t), np.zeros_like(t)], axis=1)
    maxs = mins.copy()
    if include_nan and n >= 2:
        mins[0, :] = maxs[0, :] = np.nan
    return LbvhTestCase(
        f"degenerate_zero_area_n{n}{'_nan' if include_nan else ''}", "degenerate_zero_area_aabb",
        morton3d_30bit(0.5 * (mins + maxs)), mins, maxs,
    )


def synth_lbvh_suite(n: int = 64) -> list[LbvhTestCase]:
    return [
        synth_all_identical_morton(n), synth_boundary_duplicate_runs(max(n, 32)),
        synth_alternating_msb_morton(n), synth_coincident_centroids(min(n, 32)),
        synth_degenerate_zero_area_aabb(min(n, 32), include_nan=False),
        synth_degenerate_zero_area_aabb(min(n, 32), include_nan=True),
        synth_all_identical_morton(2, code=0), synth_all_identical_morton(3, code=0x3FFFFFFF),
    ]


def _clz32(x: int) -> int:
    x &= 0xFFFFFFFF
    return 32 if x == 0 else 32 - x.bit_length()


def simulate_karras_lbvh(
    morton_codes: np.ndarray, *, tie_break_index: bool = True, max_iters: int = 64
) -> KarrasSimResult:
    codes = [int(c) & 0xFFFFFFFF for c in morton_codes]
    n = len(codes)
    if n <= 1:
        return KarrasSimResult(ok=True)

    def delta(i: int, j: int) -> int:
        if j < 0 or j >= n:
            return -1
        if codes[i] == codes[j]:
            return (32 + _clz32(i ^ j)) if tie_break_index else 32
        return _clz32(codes[i] ^ codes[j])

    total = 2 * n - 1
    parents, left_c, right_c = [-1] * total, [-1] * (n - 1), [-1] * (n - 1)
    for i in range(n - 1):
        d_diff = delta(i, i + 1) - delta(i, i - 1)
        if d_diff == 0:
            return KarrasSimResult(False, "karras-zero-direction-duplicate-key", i)
        d = 1 if d_diff > 0 else -1
        dmin = delta(i, i - d)
        l_max, iters = 2, 0
        while delta(i, i + l_max * d) > dmin:
            l_max *= 2
            iters += 1
            if iters > max_iters:
                return KarrasSimResult(False, "karras-range-hang", i)
        l_val, t = 0, l_max // 2
        while t >= 1:
            if delta(i, i + (l_val + t) * d) > dmin:
                l_val += t
            t //= 2
        j = i + l_val * d
        dnode, s, step, iters = delta(i, j), 0, l_val, 0
        while True:
            step = (step + 1) // 2
            if delta(i, i + (s + step) * d) > dnode:
                s += step
            iters += 1
            if iters > max_iters:
                return KarrasSimResult(False, "karras-split-hang", i)
            if step <= 1:
                break
        gamma = i + s * d + min(d, 0)
        lo, hi = min(i, j), max(i, j)
        if gamma < lo or gamma >= hi:
            return KarrasSimResult(False, "karras-split-oob", i)
        left = (n - 1 + gamma) if lo == gamma else gamma
        right = (n - 1 + gamma + 1) if hi == gamma + 1 else (gamma + 1)
        if left == i or right == i:
            return KarrasSimResult(False, "karras-self-cycle", i)
        if parents[left] != -1 or parents[right] != -1:
            return KarrasSimResult(False, "karras-duplicate-parent", i)
        left_c[i], right_c[i] = left, right
        parents[left] = parents[right] = i

    seen, stack = set(), [0]
    while stack:
        cur = stack.pop()
        if cur in seen:
            return KarrasSimResult(False, "karras-cycle", cur)
        seen.add(cur)
        if cur < n - 1:
            stack.extend((left_c[cur], right_c[cur]))
    if len(seen) != total:
        return KarrasSimResult(False, "karras-disconnected-tree", 0)
    return KarrasSimResult(True, parents=parents, left_children=left_c, right_children=right_c)
