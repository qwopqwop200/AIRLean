"""Dev-only adversarial duplicate-key LBVH & degenerate BVH input synthesizer.

Targets Karras (2012) parallel Linear BVH (LBVH) construction bugs on Metal GPUs:
* **Duplicate Morton code hangs**: naive `delta(i, j) = clz(k_i ^ k_j)` without index tie-breaking
  (`clz(i ^ j)`) returns identical prefix lengths across duplicate runs, producing range direction
  `d = sign(delta(i, i+1) - delta(i, i-1)) = 0` and causing infinite binary-search loops or
  cyclic internal parent pointers.
* **Boundary duplicate runs**: duplicate clusters at indices `0`, `N-1`, and power-of-2 boundaries
  (`31/32`, `63/64`, `255/256`).
* **Degenerate triangle / AABB geometry**: coincident centroids (all hashing to the same Morton
  cell), zero-area triangles, collinear needles, and non-finite (NaN/Inf) coordinates.
"""
from __future__ import annotations

from dataclasses import dataclass, field
from typing import Literal

import numpy as np

CaseKind = Literal[
    "all_identical_morton",
    "boundary_duplicate_runs",
    "alternating_msb_morton",
    "coincident_centroids_triangles",
    "degenerate_zero_area_aabb",
    "tiny_edge_case",
]


@dataclass(frozen=True)
class LbvhTestCase:
    """One adversarial LBVH / BVH input test case."""

    name: str
    kind: CaseKind
    morton_codes: np.ndarray  # shape (N,), dtype uint32 or uint64
    aabbs_min: np.ndarray  # shape (N, 3), dtype float32
    aabbs_max: np.ndarray  # shape (N, 3), dtype float32
    notes: str = ""


@dataclass(frozen=True)
class KarrasSimResult:
    """Result of simulating Karras (2012) LBVH internal-node range & split construction."""

    ok: bool
    bug_kind: str | None = None
    failing_node: int | None = None
    parents: list[int] = field(default_factory=list)
    left_children: list[int] = field(default_factory=list)
    right_children: list[int] = field(default_factory=list)


def _expand_bits_10(v: np.ndarray) -> np.ndarray:
    """Expand 10-bit integer into 30-bit Morton component (2 zero bits between each bit)."""
    x = v.astype(np.uint32) & np.uint32(0x3FF)
    x = (x * np.uint32(0x00010001)) & np.uint32(0xFF0000FF)
    x = (x * np.uint32(0x00000101)) & np.uint32(0x0F00F00F)
    x = (x * np.uint32(0x00000011)) & np.uint32(0xC30C30C3)
    x = (x * np.uint32(0x00000005)) & np.uint32(0x49249249)
    return x


def morton3d_30bit(centroids: np.ndarray) -> np.ndarray:
    """Compute sorted 30-bit Morton codes for centroids normalized to `[0, 1]^3`."""
    c = np.clip(np.nan_to_num(centroids, nan=0.0, posinf=1.0, neginf=0.0), 0.0, 1.0)
    q = np.minimum((c * 1024.0).astype(np.uint32), np.uint32(1023))
    codes = (_expand_bits_10(q[:, 0]) << np.uint32(2)) | (_expand_bits_10(q[:, 1]) << np.uint32(1)) | _expand_bits_10(q[:, 2])
    return np.sort(codes)


def synth_all_identical_morton(n: int = 64, code: int = 0x15555555) -> LbvhTestCase:
    """All `n` primitives have the exact same 30-bit Morton code (worst-case Karras hang)."""
    codes = np.full(n, code, dtype=np.uint32)
    mins = np.full((n, 3), 0.5, dtype=np.float32)
    maxs = np.full((n, 3), 0.5, dtype=np.float32)
    return LbvhTestCase(
        name=f"all_identical_morton_n{n}",
        kind="all_identical_morton",
        morton_codes=codes,
        aabbs_min=mins,
        aabbs_max=maxs,
        notes="All keys identical: naive clz(k_i ^ k_j) yields d=0 / cycle hang without index tie-breaking.",
    )


def synth_boundary_duplicate_runs(n: int = 128) -> LbvhTestCase:
    """Sorted Morton codes with duplicate clusters at 0, power-of-2 boundaries, and N-1."""
    codes = np.arange(n, dtype=np.uint32) << np.uint32(4)
    if n >= 8:
        codes[0:4] = codes[0]
        codes[n - 4 : n] = codes[n - 4]
    for b in (16, 32, 64):
        if b + 3 < n:
            codes[b - 1 : b + 3] = codes[b - 1]
    codes = np.sort(codes)
    pts = (codes.astype(np.float32) / max(1.0, float(codes[-1] if n > 0 else 1)))[:, None]
    mins = np.repeat(pts, 3, axis=1)
    maxs = mins + np.float32(1e-4)
    return LbvhTestCase(
        name=f"boundary_duplicate_runs_n{n}",
        kind="boundary_duplicate_runs",
        morton_codes=codes,
        aabbs_min=mins,
        aabbs_max=maxs,
        notes="Duplicate Morton runs straddling index 0, powers of 2, and N-1.",
    )


def synth_alternating_msb_morton(n: int = 64) -> LbvhTestCase:
    """Alternating high-bit Morton prefixes stressing `l_max` doubling and split search."""
    base = np.array(
        [((i & 1) << 29) | ((i & 2) << 27) | (i >> 2) for i in range(n)],
        dtype=np.uint32,
    )
    codes = np.sort(base)
    mins = np.zeros((n, 3), dtype=np.float32)
    maxs = np.ones((n, 3), dtype=np.float32) * np.float32(0.01)
    return LbvhTestCase(
        name=f"alternating_msb_morton_n{n}",
        kind="alternating_msb_morton",
        morton_codes=codes,
        aabbs_min=mins,
        aabbs_max=maxs,
        notes="High-bit alternating Morton codes exercising binary-search range boundaries.",
    )


def synth_coincident_centroids(n: int = 32) -> LbvhTestCase:
    """Distinct triangles whose centroids coincide exactly at `(0.25, 0.25, 0.25)`."""
    centroids = np.full((n, 3), 0.25, dtype=np.float32)
    codes = morton3d_30bit(centroids)
    radii = (np.arange(1, n + 1, dtype=np.float32) * np.float32(1e-3))[:, None]
    mins = centroids - radii
    maxs = centroids + radii
    return LbvhTestCase(
        name=f"coincident_centroids_n{n}",
        kind="coincident_centroids_triangles",
        morton_codes=codes,
        aabbs_min=mins,
        aabbs_max=maxs,
        notes="Concentric nested AABBs with identical centroids and identical Morton codes.",
    )


def synth_degenerate_zero_area_aabb(n: int = 32, *, include_nan: bool = False) -> LbvhTestCase:
    """Degenerate zero-area, collinear, and optional NaN-coordinate bounding boxes."""
    t = np.linspace(0.0, 1.0, n, dtype=np.float32)
    mins = np.stack([t, np.zeros_like(t), np.zeros_like(t)], axis=1)
    maxs = mins.copy()
    if include_nan and n >= 2:
        mins[0, :] = np.nan
        maxs[0, :] = np.nan
    centroids = 0.5 * (mins + maxs)
    codes = morton3d_30bit(centroids)
    return LbvhTestCase(
        name=f"degenerate_zero_area_n{n}{'_nan' if include_nan else ''}",
        kind="degenerate_zero_area_aabb",
        morton_codes=codes,
        aabbs_min=mins,
        aabbs_max=maxs,
        notes="Zero-area collinear AABBs (plus optional NaN primitive).",
    )


def synth_lbvh_suite(n: int = 64) -> list[LbvhTestCase]:
    """Generate the full adversarial LBVH / degenerate BVH test corpus."""
    return [
        synth_all_identical_morton(n),
        synth_boundary_duplicate_runs(max(n, 32)),
        synth_alternating_msb_morton(n),
        synth_coincident_centroids(min(n, 32)),
        synth_degenerate_zero_area_aabb(min(n, 32), include_nan=False),
        synth_degenerate_zero_area_aabb(min(n, 32), include_nan=True),
        synth_all_identical_morton(2, code=0),
        synth_all_identical_morton(3, code=0x3FFFFFFF),
    ]


def _clz32(x: int) -> int:
    x &= 0xFFFFFFFF
    if x == 0:
        return 32
    return 32 - x.bit_length()


def simulate_karras_lbvh(
    morton_codes: np.ndarray,
    *,
    tie_break_index: bool = True,
    max_iters: int = 64,
) -> KarrasSimResult:
    """Simulate Karras (2012) radix-tree LBVH construction on sorted 32-bit Morton codes.

    With `tie_break_index=False` (the classic GPU shader bug where `delta(i, j)` only computes
    `clz(k_i ^ k_j)`), duplicate keys trigger `direction == 0` / infinite loop / cyclic parent bugs.
    With `tie_break_index=True`, ties break via `32 + clz(i ^ j)` and produce a valid acyclic tree.
    """
    codes = [int(c) & 0xFFFFFFFF for c in morton_codes]
    n = len(codes)
    if n <= 1:
        return KarrasSimResult(ok=True)

    def delta(i: int, j: int) -> int:
        if j < 0 or j >= n:
            return -1
        ki, kj = codes[i], codes[j]
        if ki == kj:
            if tie_break_index:
                return 32 + _clz32(i ^ j)
            return 32
        return _clz32(ki ^ kj)

    # Nodes 0 .. n-2 are internal; nodes n-1 .. 2n-2 are leaves
    total_nodes = 2 * n - 1
    parents = [-1] * total_nodes
    left_c = [-1] * (n - 1)
    right_c = [-1] * (n - 1)

    for i in range(n - 1):
        d_diff = delta(i, i + 1) - delta(i, i - 1)
        if d_diff == 0:
            return KarrasSimResult(
                ok=False,
                bug_kind="karras-zero-direction-duplicate-key",
                failing_node=i,
            )
        d = 1 if d_diff > 0 else -1
        delta_min = delta(i, i - d)

        l_max = 2
        iters = 0
        while delta(i, i + l_max * d) > delta_min:
            l_max *= 2
            iters += 1
            if iters > max_iters:
                return KarrasSimResult(
                    ok=False,
                    bug_kind="karras-range-hang",
                    failing_node=i,
                )

        l_val = 0
        t = l_max // 2
        while t >= 1:
            if delta(i, i + (l_val + t) * d) > delta_min:
                l_val += t
            t //= 2
        j = i + l_val * d
        delta_node = delta(i, j)

        s = 0
        t = (l_val + 1) // 2
        step = l_val
        iters = 0
        while True:
            step = (step + 1) // 2
            if delta(i, i + (s + step) * d) > delta_node:
                s += step
            iters += 1
            if iters > max_iters:
                return KarrasSimResult(
                    ok=False,
                    bug_kind="karras-split-hang",
                    failing_node=i,
                )
            if step <= 1:
                break
        gamma = i + s * d + min(d, 0)
        lo, hi = min(i, j), max(i, j)
        if gamma < lo or gamma >= hi:
            return KarrasSimResult(
                ok=False,
                bug_kind="karras-split-oob",
                failing_node=i,
            )

        left = (n - 1 + gamma) if lo == gamma else gamma
        right = (n - 1 + gamma + 1) if hi == gamma + 1 else (gamma + 1)
        if left == i or right == i:
            return KarrasSimResult(
                ok=False,
                bug_kind="karras-self-cycle",
                failing_node=i,
            )
        left_c[i] = left
        right_c[i] = right
        if parents[left] != -1 or parents[right] != -1:
            return KarrasSimResult(
                ok=False,
                bug_kind="karras-duplicate-parent",
                failing_node=i,
            )
        parents[left] = i
        parents[right] = i

    # Verify acyclicity and exact tree reachability from root 0
    seen: set[int] = set()
    stack = [0]
    while stack:
        cur = stack.pop()
        if cur in seen:
            return KarrasSimResult(ok=False, bug_kind="karras-cycle", failing_node=cur)
        seen.add(cur)
        if cur < n - 1:
            stack.append(left_c[cur])
            stack.append(right_c[cur])
    if len(seen) != total_nodes:
        return KarrasSimResult(ok=False, bug_kind="karras-disconnected-tree", failing_node=0)

    return KarrasSimResult(
        ok=True,
        parents=parents,
        left_children=left_c,
        right_children=right_c,
    )
