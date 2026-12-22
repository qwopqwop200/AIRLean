"""Boundary engine: every registered op swept over the sizes where launches and indices cross
limits.

Limits (`LIMITS`): 1024 threads per threadgroup, 32 KiB threadgroup memory (64 KiB: the M4
wrap, docs/apple-gpu.md), 16-bit fields (2^15, 2^16), float-exact integers (2^24), 32-bit
element and byte offsets (2^31, 2^32), and grids of more than 2^32 threads. The sizes that
reach them are powers of two and their neighbours (`SIZE_EDGES`), and for offsets the row
counts that put an output or input element, or its byte, just past 2^31 or 2^32
(`row_counts`).

Per-op knobs (`knobs`) are read from the op's own generator, not declared by hand: the shape
parameters are the size draws it makes (`Ctx.size`, each dimension of `Ctx.shape`, a choice
from a size pool such as `gen.REDUCE_N`), and the dtype set is the dtypes its cases use. The
memory a case needs is estimated before it runs (`case_bytes`, `rows_bytes`); a case over the
budget is skipped. The budget defaults to half of the memory the system can hand out without
swapping (`available_bytes`), or `--max-gb`.

Two sources of cases, one run (`airlean dev fuzz --oracle boundary`, driver.run_boundary):

  size   the op's generator with one size draw pinned to a boundary value and the others small
         (`BoundaryCtx`). The cases go through the differential fuzz loop and its triage
         unchanged (runner.py, triage.py: 3/3 on the GPU, CPU backend, minimisation, fresh
         process, KnownBug labels), so this source adds inputs, not an oracle. Kernel
         variants it reaches: MLX `n` element-wise kernels (>= 2^16 elements), PyTorch ILP
         kernels (>= 2^18), reduction / scan / sort paths per length, launches of 1024
         threads.
  rows   row replication, an oracle ("boundary-rows"): a small
         case whose GPU output passes the float64 reference is replicated R times along a new
         leading axis by stride-0 broadcasting (`replicate`), so the logical size crosses a
         limit while the storage stays a few KiB. The op itself must pass the reference at
         R = 3 (the relation is checked per op and case, not assumed). At large R every
         output row must equal the small case's output; rows that differ are judged against
         the float64 reference of the small case (`spec.check`). Only the output is
         allocated (2-8 GiB at the 2^31 / 2^32 crossings), so this reaches MLX's 64-bit-index
         (`large`) kernels and PyTorch's 2^31 paths cheaply.

Tiers of a rows finding (`check_rows`; every run in a fresh `nice -n 20` process, one at a
time, after the load check):
  CONFIRMED  rows of the output at R are wrong against the float64 reference, or the GPU raises
             a library-internal error (triage.classify_gpu_error); the largest R below it that
             was run (or R / 2) is right; the CPU backend at R is right; the GPU at R is wrong
             again in another fresh process at the same first row (the same error).
  SUSPECT    the trigger is wrong but one of the other conditions fails.
  rejected-at-limit  the GPU raises a documented argument check or runs out of memory at R:
             the library refused the size, which is not a bug.

The hand-derived offset cases stay as fixed cases of the engine: the large-stride probes
(large_stride.py, large_stride_torch.py: strided views whose offset product crosses a limit,
with a computed trigger / control pair) and the large-tensor tests (large.py). `--list` shows
them with their limits and memory.

    python -m airlean.fuzz.boundary --list [--lib mlx]
    python -m airlean.fuzz.boundary --rows LIB OP SEED [--R N] [--dev gpu|cpu] [--max-gb G]
                                                      (one rows run in this process; RESULT line)
"""
from __future__ import annotations

import argparse
import gc
import itertools
import json
import math
import os
import re
import subprocess
import sys
import time
from dataclasses import dataclass, replace
from pathlib import Path

import numpy as np

from airlean.lean import observed

from .. import dispatch as DP
from . import dtypes as D
from . import gen as G
from . import triage as T

I32 = (1 << 31) - 1
U32 = (1 << 32) - 1

LIMITS = {
    "threads per threadgroup": 1024,
    "threadgroup memory (bytes)": 32768,
    "threadgroup memory wrap on M4 (bytes)": 65536,
    "short": (1 << 15) - 1,
    "ushort": (1 << 16) - 1,
    "float-exact integer": 1 << 24,
    "int": I32,
    "uint": U32,
}

# Powers of two and their neighbours, the most launch-relevant first: 2^10 (threads per
# threadgroup), 2^16 (ushort; MLX `n` kernels), 2^15 / 2^14 / 2^13 (threadgroup memory in
# elements), then the rest up to the generators' 2^22-element cap.
_K_ORDER = (10, 16, 15, 14, 13, 12, 11, 18, 17, 20, 19, 22, 21, 9, 8, 7, 6, 5, 4)
SIZE_EDGES = tuple(v for k in _K_ORDER for v in ((1 << k) + 1, (1 << k) - 1, 1 << k))
SMALL_MAX = 33             # the size draws that are not pinned stay at or below this
ROWS_SMALL_MAX = 8         # rows source: every size draw (rows of a few elements reach the grid limits)
ROW_GRID = tuple((1 << k) + 1 for k in (16, 20, 24, 27))   # grid sizes: rows x threads past 2^32
PREVIEW_KIND = "boundary-rows"
MODULE = "airlean.fuzz.boundary"


# ----------------------------------------------------------------------------- memory budget

def available_bytes() -> int:
    """Free + inactive + speculative pages (macOS vm_stat) or MemAvailable (/proc/meminfo)."""
    if sys.platform.startswith("linux"):
        try:
            for line in Path("/proc/meminfo").read_text().splitlines():
                if line.startswith("MemAvailable:"):
                    return int(line.split()[1]) * 1024
        except (OSError, ValueError, IndexError):
            pass
    try:
        out = subprocess.run(["vm_stat"], capture_output=True, text=True, timeout=10).stdout
        page = int(re.search(r"page size of (\d+)", out).group(1))
        n = sum(int(re.search(rf"{k}:\s+(\d+)", out).group(1))
                for k in ("Pages free", "Pages inactive", "Pages speculative"))
        return n * page
    except (OSError, AttributeError, ValueError, subprocess.SubprocessError):
        return 8 << 30


def budget_bytes(max_gb: float | None = None) -> int:
    """`max_gb`, else AIRLEAN_MEM_BUDGET_MB, else half of available_bytes() capped at 8 GiB."""
    if max_gb:
        return int(max_gb * 2 ** 30)
    env_mb = os.environ.get("AIRLEAN_MEM_BUDGET_MB")
    if env_mb:
        try:
            mb = int(env_mb)
            if mb > 0:
                return mb << 20
        except ValueError:
            pass
    return min(available_bytes() // 2, 8 << 30)


# ----------------------------------------------------------------------------- size source

def _is_size_pool(seq, *, broad: bool = False) -> bool:
    """A choice among sizes (gen.BOUNDARY, REDUCE_N, MED, SMALL and their slices); with
    `broad=True` (used for ops whose generators draw sizes from smaller pools), also matches
    positive integer pools of length >= 3 with max >= 4."""
    if not isinstance(seq, (list, tuple)):
        return False
    if not all(isinstance(v, (int, np.integer)) and not isinstance(v, bool) for v in seq):
        return False
    if broad:
        return len(seq) >= 3 and all(int(v) >= 1 for v in seq) and max(int(v) for v in seq) >= 4
    return len(seq) >= 8 and max(seq) >= SMALL_MAX and list(seq) == sorted(seq)


def _is_dtype_choice(seq) -> bool:
    return isinstance(seq, (list, tuple)) and len(seq) > 1 and all(
        isinstance(v, str) and (v in ("bool", "bfloat16") or v.startswith(("float", "int", "uint", "complex")))
        for v in seq)


class _BoundaryRng:
    """Proxy over `np.random.Generator` that records scalar `integers(low, high)` size draws
    for `BoundaryCtx(..., rng_fallback=True)` while keeping every value strictly in `[low, high)`."""

    def __init__(self, rng, ctx: BoundaryCtx):
        self._rng = rng
        self._ctx = ctx

    def integers(self, low, high=None, size=None, dtype=np.int64, endpoint=False):
        if size is None and not self._ctx._in_internal:
            lo = 0 if high is None else int(low)
            hi_excl = (int(low) if high is None else int(high)) + (1 if endpoint else 0)
            if lo >= 0 and hi_excl - lo >= 2:
                return self._ctx._draw_range(lo, hi_excl)
        return self._rng.integers(low, high=high, size=size, dtype=dtype, endpoint=endpoint)

    def __getattr__(self, name):
        return getattr(self._rng, name)


class BoundaryCtx(G.Ctx):
    """Generator context whose `pin`-th size draw returns `target` and whose other size draws
    are small (<= small_max). A size draw is Ctx.size, one dimension of Ctx.shape, or a choice
    from a size pool (and with `rng_fallback=True`, also scalar `ctx.rng.integers(lo, hi)` and
    smaller positive-int pools). `narrow`: dtype choices return the narrowest dtype offered."""

    def __init__(self, rng, lib, target=None, pin=0, narrow=False, small_max=SMALL_MAX,
                 rng_fallback: bool = False):
        super().__init__(rng, lib)
        self._raw_rng = rng
        self.rng_fallback = rng_fallback
        self.rng = _BoundaryRng(rng, self) if rng_fallback else rng
        self.target, self.pin, self.narrow, self.small_max = target, pin, narrow, small_max
        self.draws = 0
        self.dtypes = set()
        self._in_internal = False

    def _raw_choice(self, seq, p=None):
        self._in_internal = True
        try:
            return super().choice(seq, p)
        finally:
            self._in_internal = False

    def _draw_range(self, lo: int, hi_excl: int) -> int:
        """Scalar range draw in `[lo, hi_excl)` (strictly honoring generator bounds)."""
        i, self.draws = self.draws, self.draws + 1
        hi = hi_excl - 1
        if i == self.pin and self.target is not None:
            if lo <= self.target <= hi:
                return int(self.target)
            if self.target > hi:
                edges = [v for v in SIZE_EDGES if lo <= v <= hi]
                return int(max(edges)) if edges else hi
            return lo
        small_hi = min(hi_excl, max(lo + 1, self.small_max + 1))
        return int(self._raw_rng.integers(lo, small_hi))

    def _draw(self, pool, cap=None, *, member_only: bool = False):
        """A size draw. When `member_only` is True (an explicit choice list), the returned value
        is always a member of `pool` so per-op invariants (group sizes, Hadamard multiples) hold."""
        i, self.draws = self.draws, self.draws + 1
        if i == self.pin and self.target is not None:
            if member_only and pool:
                vals = sorted({int(v) for v in pool})
                if self.target in vals:
                    return int(self.target)
                le = [v for v in vals if v <= self.target]
                return int(le[-1]) if le else int(vals[0])
            top = cap or max(pool or G.BOUNDARY)
            return int(self.target) if self.target <= top else max([v for v in SIZE_EDGES if v <= top] or [1])
        small = [int(s) for s in (pool or G.SMALL) if 1 <= s <= self.small_max]
        if not small:
            small = sorted({int(s) for s in pool})[:2] if (member_only and pool) else [1, 2, 3]
        return int(self._raw_choice(small))

    def size(self, pool=None, small_bias=0.5):
        return self._draw(pool or G.BOUNDARY)

    def shape(self, ndim=None, pool=None, cap=G.MAX_ELEMS, allow_zero=False):
        if ndim is None:
            ndim = int(self._raw_choice([1, 1, 2, 2, 2, 3, 3, 4]))
        first = self.draws
        sh = [self._draw(pool, cap) for _ in range(ndim)]
        pinned = self.pin - first if self.target is not None else -1
        for i in sorted(range(ndim), key=lambda j: -sh[j]):     # the others shrink to fit the cap
            if math.prod(sh) <= cap:
                break
            if i != pinned:
                sh[i] = 1
        return tuple(sh)

    def choice(self, seq, p=None):
        if _is_size_pool(seq, broad=self.rng_fallback):
            return self._draw(seq, member_only=self.rng_fallback)
        if _is_dtype_choice(seq):
            d = min(seq, key=D.itemsize) if self.narrow else self._raw_choice(seq, p)
            self.dtypes.add(d)
            return d
        return self._raw_choice(seq, p)


@dataclass(frozen=True)
class Knobs:
    sizes: int          # size draws per case (0: the generator has no shape parameter)
    dtypes: tuple       # dtypes of its cases
    rng_fallback: bool = False


_KNOBS: dict = {}


def knobs(spec, n: int = 4) -> Knobs:
    """The shape parameters and dtypes of an op, read from `n` cases of its generator."""
    key = (spec.lib, spec.name)
    if key not in _KNOBS:
        sizes, dts = 0, set()
        for s in range(n):
            ctx = BoundaryCtx(np.random.default_rng(s), spec.lib)
            try:
                c = spec.gen(ctx)
                dts.add(c.dtype)
            except Exception:  # noqa: BLE001  (a generator that fails on small sizes)
                pass
            sizes = max(sizes, ctx.draws)
        fb = False
        if sizes == 0:
            fb = True
            for s in range(n):
                ctx = BoundaryCtx(np.random.default_rng(s), spec.lib, rng_fallback=True)
                try:
                    c = spec.gen(ctx)
                    dts.add(c.dtype)
                except Exception:  # noqa: BLE001
                    pass
                sizes = max(sizes, ctx.draws)
        _KNOBS[key] = Knobs(sizes, tuple(sorted(dts)), rng_fallback=fb)
    return _KNOBS[key]


def size_case(spec, seed: int):
    """The size-source case of `seed`: bits 0-5 pick the boundary value (SIZE_EDGES), bits 6-11
    the size draw it pins (modulo the draws this case makes)."""
    ei, pin = seed & 63, (seed >> 6) & 63
    fb = knobs(spec).rng_fallback
    for _ in range(2):
        ctx = BoundaryCtx(np.random.default_rng(seed), spec.lib, SIZE_EDGES[ei % len(SIZE_EDGES)], pin,
                          rng_fallback=fb)
        c = spec.gen(ctx)
        if pin < ctx.draws or not ctx.draws:
            break
        pin %= ctx.draws        # the same random stream up to the pinned draw: it is reached
    c.seed = int(seed)
    return c


def size_plan(specs, seed: int):
    """(spec, case seed) forever: each round pins the next boundary value into a random size
    draw of every op that has one."""
    rng = np.random.default_rng(seed)
    specs = [s for s in specs if knobs(s).sizes]
    for rnd in itertools.count():
        ei = rnd % len(SIZE_EDGES)
        for s in specs:
            pin = int(rng.integers(knobs(s).sizes))
            yield s, (int(rng.integers(1 << 40)) << 12) | (pin << 6) | ei


def case_bytes(case) -> int:
    """Peak bytes of judging `case` with the differential oracle: the inputs, their float64
    copies, and the float64 reference and the GPU / CPU outputs (each about the size of the
    largest input)."""
    return case.nbytes() + 8 * case.nelem() * (len(case.inputs) + 4)


# ----------------------------------------------------------------------------- rows source

AXIS_KEYS = ("axis", "dim", "axes", "dims", "ax")
# ways to replicate, tried in turn until the R = 3 check of rows_one holds: (parameter keys
# shifted with the new axis, replicate only the inputs of the largest rank). "dims" lists axes
# for some ops (flip) and is a count for others (rope); a 1-D weight must stay 1-D (rms_norm)
_NO_DIMS = ("axis", "dim", "axes", "ax")
PLANS = ((AXIS_KEYS, False), (_NO_DIMS, False), ((), False), (AXIS_KEYS, True), (_NO_DIMS, True), ((), True))


def _shift(v):
    if isinstance(v, bool) or v is None:
        return v
    if isinstance(v, (int, np.integer)):
        return int(v) + 1 if v >= 0 else int(v)
    if isinstance(v, (list, tuple)) and all(isinstance(a, (int, np.integer)) for a in v):
        return type(v)(int(a) + 1 if a >= 0 else int(a) for a in v)
    return v


def replicate(case, R: int, keys=AXIS_KEYS, top: bool = False):
    """`case` with every input (with `top`: every input of the largest rank) repeated R times
    along a new leading axis by stride-0 broadcasting (inputs of lower rank first get leading
    unit axes), and the non-negative axis parameters among `keys` shifted by one. The storage
    is the original inputs."""
    shapes = {n: case.logical(n).shape for n in case.inputs}
    nd = max([len(s) for s in shapes.values()] + [0])
    views = dict(case.views)
    for n, s in shapes.items():
        pad = nd - len(s)
        if top and pad:
            continue
        views[n] = list(case.views.get(n, [])) + [("expand_dims", 0)] * (pad + 1) + \
            [("broadcast", [R] + [1] * pad + list(s))]
    params = {k: (_shift(v) if k in keys else v) for k, v in case.params.items()}
    return replace(case, views=views, params=params, tag=f"{case.tag}+rows{R}")


def _rows_match(a, b) -> bool:
    """Every row of `a` (3, ...) equals `b` (float64 references: up to 1e-12 relative)."""
    a, b = np.asarray(a), np.asarray(b)
    if a.shape != (3,) + b.shape:
        return False
    if a.dtype.kind in "fc" and b.dtype.kind in "fc":
        return bool(np.allclose(a, b[None], rtol=1e-12, atol=0, equal_nan=True))
    return bool(np.all(a == b[None]))


def rows_case(spec, seed: int):
    """The small case a rows run replicates: all size draws small, the narrowest dtype."""
    c = spec.gen(BoundaryCtx(np.random.default_rng(seed), spec.lib, narrow=True, small_max=ROWS_SMALL_MAX))
    c.seed = int(seed)
    return c


def _row_tensors(case, outs) -> list:
    """(elements, itemsize) of each input (logical) and output in one replicated row."""
    return [(int(np.prod(case.logical(n).shape)), D.itemsize(case.dt(n))) for n in case.inputs] + \
        [(int(o.size), o.dtype.itemsize) for o in outs]


def rows_bytes(case, outs, R: int, measured: float = 0.0) -> int:
    """Peak bytes of a rows run at R plus one 128 MiB read-back chunk. Without a measurement:
    the outputs and, in case the op copies a broadcast input, the inputs at their logical size.
    With `measured` (peak device bytes per row of a smaller run): 1.25 times that, and at least the
    outputs."""
    out_row = sum(o.nbytes for o in outs)
    if measured:
        per_row = max(1.25 * measured, out_row)
    else:
        per_row = out_row + sum(int(np.prod(case.logical(n).shape)) * D.itemsize(case.dt(n)) for n in case.inputs)
    return int(R * per_row) + (128 << 20)


def row_counts(case, outs, budget: int) -> list:
    """Row counts R to run, ascending, whose outputs fit `budget`: grid sizes (ROW_GRID) and,
    for each input and output, the smallest counts whose last row starts past 2^31 - 1 and
    2^32 - 1, in elements and in bytes."""
    rs = set(ROW_GRID)
    for e, w in _row_tensors(case, outs):
        if e:
            rs |= {lim // m + 2 for lim in (I32, U32) for m in (e, e * w)}
    return sorted(r for r in rs if 3 < r <= I32 and r * sum(o.nbytes for o in outs) <= budget)


def _np_rows(lib, B, o, r0, r1):
    if lib == "mlx":
        mx = B.mx
        with mx.stream(mx.cpu):        # the read-back runs no GPU kernel
            return B.to_numpy(o[r0:r1])
    return B.to_numpy(o[r0:r1])


def _rows_equal(chunk, ref) -> np.ndarray:
    eq = chunk == ref
    if chunk.dtype.kind in "fc":
        eq |= np.isnan(chunk) & np.isnan(ref)
    return eq.reshape(len(chunk), -1).all(axis=1)


def _sample(rows: np.ndarray, k: int = 8) -> list:
    """First k, last k and k evenly spaced of the differing rows."""
    if len(rows) <= 3 * k:
        return [int(r) for r in rows]
    mid = rows[np.linspace(0, len(rows) - 1, k).astype(int)]
    return sorted({int(r) for r in np.concatenate([rows[:k], rows[-k:], mid])})


def run_rows(spec, case, variants, small_outs, R: int, dev: str, plan=PLANS[0]) -> dict:
    """One run of `case` replicated R times on `dev`; the output rows are screened against the
    small case's GPU output and the differing rows (sampled) judged with spec.check against the
    small case's float64 reference."""
    from . import backends
    from .core import NAN_SOFT, has_nan
    from .triage import candidate
    B = backends.get(spec.lib)
    L = B.mx if spec.lib == "mlx" else B.torch
    big = replicate(case, R, *plan)
    out = {"R": R, "dev": dev}
    t0 = time.time()
    if spec.lib == "mlx":
        L.reset_peak_memory()
    with B.device_ctx(dev):      # building the views is not under test: an error there is a tool error
        args = {n: B.view(B.array(case.inputs[n], case.dt(n), dev), big.views.get(n, []), dev) for n in case.inputs}
    try:
        with B.device_ctx(dev):
            res = spec.call(L, args, big.params, dev if spec.lib == "mlx" else B.devname(dev))
            outs = list(res) if isinstance(res, (tuple, list)) else [res]
            if spec.lib == "mlx":
                L.eval(*outs)
                out["peak_bytes"] = L.get_peak_memory()
            elif dev == "gpu":
                L.mps.synchronize()
                out["peak_bytes"] = L.mps.driver_allocated_memory()   # the cache keeps the temporaries
    except Exception as e:  # noqa: BLE001
        out.update(error=f"{type(e).__name__}: {str(e)[:400]}", seconds=round(time.time() - t0, 1))
        return out
    if [tuple(o.shape) for o in outs] != [(R,) + tuple(s.shape) for s in small_outs]:
        out.update(skip=f"output shapes {[tuple(o.shape) for o in outs]} are not R x the small case's")
        return out
    if spec.lib == "torch" and not all(o.is_contiguous() for o in outs):
        out.update(skip="output not contiguous (read-back would run a copy kernel)")
        return out
    diff = np.zeros(R, bool)
    for o, s in zip(outs, small_outs):
        step = max(1, (1 << 24) // max(1, s.size))
        for r0 in range(0, R, step):
            r1 = min(R, r0 + step)
            diff[r0:r1] |= ~_rows_equal(_np_rows(spec.lib, B, o, r0, r1), s[None])
    rows = np.flatnonzero(diff)
    wrong = []
    nan_unspec = spec.nan_semantics == "unspecified" and has_nan(case)
    for r in _sample(rows):
        got = [_np_rows(spec.lib, B, o, r, r + 1)[0] for o in outs]
        with np.errstate(all="ignore"):
            ms = spec.check(got, variants, case)
        if nan_unspec and any(m.kind in NAN_SOFT for m in ms):
            ms = [replace(m, kind="semantics", note="NaN input; NaN behaviour not specified by the library")
                  if m.kind in NAN_SOFT else m for m in ms]
        m = candidate(ms)
        if m is not None:
            wrong.append({"row": r, "mismatch": m.to_dict()})
    del outs, args
    out.update(n_diff=int(len(rows)), first_diff=int(rows[0]) if len(rows) else None,
               last_diff=int(rows[-1]) if len(rows) else None, wrong=wrong, ok=not wrong,
               seconds=round(time.time() - t0, 1))
    return out


def rows_one(lib: str, op: str, seed: int, *, R: int | None = None, dev: str = "gpu",
             max_gb: float | None = None, per_row: float = 0.0) -> dict:
    """The rows source for one case in this process: check that the small case and its R = 3
    replication pass the reference on `dev`, then run R (or every row_counts() value in turn,
    stopping at the first wrong or failing one). `per_row`: peak bytes per row measured by an
    earlier sweep of the case (rows_bytes)."""
    from . import backends
    from .core import compute_refs, evaluate
    from .ops import registry
    from .triage import candidate
    spec = registry()[(lib, op)]
    B = backends.get(lib)
    out = {"lib": lib, "op": op, "seed": seed, "runs": [],
           "version": (B.mx if lib == "mlx" else B.torch).__version__}
    try:
        case = rows_case(spec, seed)
    except Exception as e:  # noqa: BLE001
        return dict(out, skip=f"generator: {type(e).__name__}: {e}")
    out["case"] = case.describe()[:300]
    pre = evaluate(spec, case, dev=dev, sentinel=False)
    if pre.error or pre.ref_error or candidate(pre.mismatches) or not pre.outputs:
        return dict(out, skip="small case does not pass the reference")
    # the relation itself, per case: at R = 3 every row of the float64 reference equals the
    # small case's, and the GPU passes that reference
    for plan in PLANS:
        r3 = evaluate(spec, replicate(case, 3, *plan), dev=dev, sentinel=False)
        if not (r3.error or r3.ref_error or candidate(r3.mismatches)) and len(r3.refs) == len(pre.refs) \
                and all(_rows_match(a, b) for a, b in zip(r3.refs, pre.refs)):
            break
    else:
        return dict(out, skip="no row replication (at R = 3 the reference rows differ or the GPU fails them)")
    out["plan"] = [list(plan[0]), plan[1]]
    variants = compute_refs(spec, case)
    budget = budget_bytes(max_gb)
    rs = [R] if R else row_counts(case, pre.outputs, budget)
    out["planned"] = rs
    out["row_elems"] = max(int(np.prod(o.shape)) for o in pre.outputs)
    for r in rs:
        if rows_bytes(case, pre.outputs, r, per_row) > budget:
            out["runs"].append({"R": r, "skip": "over the memory budget"})
            continue
        B.clear()
        run = run_rows(spec, case, variants, pre.outputs, r, dev, plan)
        out["runs"].append(run)
        per_row = max(per_row, run.get("peak_bytes", 0) / r)
        gc.collect()
        B.clear()
        if "error" in run or run.get("wrong"):
            break
    return out


# ----------------------------------------------------------------------------- rows orchestration

def child(python: str, args: list, *, timeout: float = 900) -> dict:
    """`python -m airlean.fuzz.boundary --rows ...` in a fresh process (driver.result_child); its
    RESULT, or {"died": returncode, "tail": stderr}."""
    from .driver import result_child
    r, rc, tail = result_child([python, "-m", MODULE, "--rows"] + [str(a) for a in args], timeout=timeout)
    return r if r is not None else {"died": rc, "tail": tail}


def _fail(res: dict):
    """The first run of a rows result that is wrong or raised, or None."""
    return next((r for r in res.get("runs", []) if r.get("wrong") or "error" in r), None)


def _cls(run: dict) -> tuple:
    from .triage import classify_gpu_error
    return classify_gpu_error(run.get("error", ""))


def check_rows(python: str, lib: str, op: str, seed: int, *, max_gb: float | None = None,
               preview: bool = False, timeout: float = 600) -> dict:
    """Tier one rows case (module docstring). Returns a finding-like dict whose tier is
    pass / skipped / error / rejected-at-limit / suspect / confirmed, with its KnownBug label."""
    gb = round(budget_bytes(max_gb) / 2 ** 30, 2)
    rec = {"lib": lib, "op": op, "seed": seed, "oracle": PREVIEW_KIND, "max_gb": gb}

    def run(args):
        return child(python, args, timeout=timeout)
    s = run([lib, op, seed, "--max-gb", gb])
    rec["sweep"] = s
    if "died" in s:
        signal = isinstance(s["died"], int) and s["died"] < 0
        rec.update(tier=DP.SUSPECT if signal else "error", R=None, control_R=None,
                   what=f"the rows process died ({s['died']})", reason=f"died during the R sweep: {s['tail'][-200:]}")
        return rec
    if "skip" in s:
        rec.update(tier="skipped", reason=s["skip"])
        return rec
    f = _fail(s)
    if f is None:
        rec.update(tier="pass", reason=f"rows exact at R = {[r['R'] for r in s['runs'] if r.get('ok')]}")
        return rec
    R = f["R"]
    if "error" in f:
        cls, token = _cls(f)
        if f["error"].startswith("OverflowError"):    # the binding's documented int32 shape check
            cls = "rejection"
        if cls != "internal":
            rec.update(tier="rejected-at-limit" if cls == "rejection" else "suspect", R=R,
                       reason=f"GPU raised at R = {R}: {f['error'][:200]}")
            return rec
    ok_before = [r["R"] for r in s["runs"] if r.get("ok") and r["R"] < R]
    Rc = ok_before[-1] if ok_before else max(3, R // 2)
    pr = max([r.get("peak_bytes", 0) / r["R"] for r in s["runs"] if r.get("peak_bytes")] + [0.0])
    t2 = run([lib, op, seed, "--R", R, "--max-gb", gb, "--per-row", pr])
    c = run([lib, op, seed, "--R", Rc, "--max-gb", gb, "--per-row", pr])
    cpu = run([lib, op, seed, "--R", R, "--dev", "cpu", "--max-gb", gb, "--per-row", pr])
    t2r, cr, cpur = (_fail(x) or (x.get("runs") or [{}])[-1] for x in (t2, c, cpu))
    why = []
    for x, r, name in ((c, cr, f"control R = {Rc}"), (cpu, cpur, "CPU backend at R")):
        if not r.get("ok"):
            why.append(f"{name} not exact" + (f" ({r['error'][:80]})" if "error" in r else "") +
                       (f" (did not run: {r.get('skip') or x.get('skip') or x.get('died')})"
                        if not (r.get("wrong") or "error" in r) else ""))
    if "error" in f:
        if t2r.get("error", "").split(":")[0] != f["error"].split(":")[0] or _cls(t2r) != _cls(f):
            why.append("not the same error in a fresh process")
        what = f"GPU raises a library-internal error at R = {R}: {f['error'][:200]}"
    else:
        if not t2r.get("wrong"):
            why.append("not wrong again in a fresh process")
        elif t2r.get("first_diff") != f.get("first_diff"):
            why.append("wrong at other rows in a fresh process")
        what = (f"{f['n_diff']} of {R} replicated rows differ (rows {f['first_diff']}..{f['last_diff']}); "
                f"sampled rows wrong against the float64 reference: {[w['row'] for w in f['wrong']][:6]}")
    tier = DP.SUSPECT if why else DP.CONFIRMED
    rec.update(R=R, control_R=Rc, runs=[t2, c, cpu], what=what,
               reason="; ".join(why) or f"control R = {Rc} exact, CPU backend exact, reproduced in a fresh process")
    rec["tier"] = tier
    from airlean.lean import seal

    from .runner import finalize_fuzz_record
    with seal.ensure_session() as (seal_log, _owned):
        observed.check(rec, "boundary-rows", {"fail": f, "again": t2r, "control": cr, "cpu": cpur, "preview": preview})
        finalize_fuzz_record(rec, seal_log, source="boundary-rows")
    rec["known"] = label(rec)
    return rec


# KnownBugs the rows oracle re-finds: (lib, ops, fixed in version (or None), output elements the
# failing R must exceed (or 0), id). A label needs a CONFIRMED or SUSPECT result on one of the
# ops, on a version before the fix, past that size.
ROW_KNOWN = (
    # grid of more than 2^32 threads truncated: softmax rows past 2^27 left 0 (0.32.4; float16
    # (3, 8) flipped, replicated 44739244 times, wrong from replicated row 1; exact on 0.32.5)
    ("mlx", ("softmax",), "0.32.5", 0, "mlx#4717"),
)
# entries kept in bug folders (fuzz_known.py ROW_KNOWN: (position, entry); airlean/engine/bugdb.py)
ROW_KNOWN = T.with_positions(ROW_KNOWN, T.bugdb_entries("ROW_KNOWN"))


def _vt(v: str) -> tuple:
    return tuple(int(x) for x in re.findall(r"\d+", v)[:3])


def label(rec: dict) -> str:
    """The KnownBug id (ROW_KNOWN) explaining a rows result, or ''."""
    if rec.get("tier") not in (DP.CONFIRMED, DP.SUSPECT):
        return ""
    sw = rec.get("sweep", {})
    ver, n = sw.get("version", ""), (rec.get("R") or 0) * sw.get("row_elems", 0)
    for lib, ops, fixed, past, bid in ROW_KNOWN:
        if rec["lib"] == lib and rec["op"] in ops and (fixed is None or _vt(ver) < _vt(fixed)) \
                and (not past or n > past):
            return bid
    return ""


def finding(rec: dict, python: str) -> dict:
    """A findings<tag>.jsonl record (the fields summary.write_summary reads) of a check_rows
    result that is suspect or confirmed."""
    m = (rec.get("sweep", {}).get("runs") or [{}])[-1]
    wrong = (m.get("wrong") or [{}])[0].get("mismatch", {})
    fid = f"{rec['lib']}-{rec['op']}-rows-{rec.get('R')}"
    return {"id": fid, "tier": rec["tier"], "kind": PREVIEW_KIND, "lib": rec["lib"], "op": rec["op"],
            "dtype": "", "category": "boundary (row replication)", "message": rec.get("what") or rec["reason"],
            "reason": rec["reason"], "preview": True, "preview_tier": rec.get("preview_tier", ""),
            "known": rec.get("known", ""), "mismatch": wrong, "hits": 1, "original_seed": rec["seed"],
            "case": rec.get("sweep", {}).get("case", ""), "R": rec.get("R"), "control_R": rec.get("control_R"),
            "repro": f"{python} -m {MODULE} --rows {rec['lib']} {rec['op']} {rec['seed']} --R {rec.get('R')}",
            "time": time.strftime("%Y-%m-%d %H:%M:%S")}


def run_rows_sweep(python: str, lib: str, ops=None, *, budget_s: float, seed: int = 0,
                   max_gb: float | None = None, preview: bool = False, log=print) -> list:
    """check_rows on one case per op (ops in a seeded random order, then a second case each, ...)
    until the time budget is spent. Returns the check_rows results."""
    from .runner import select
    rng = np.random.default_rng(seed)
    specs = select(lib, ops)
    order = [specs[i] for i in rng.permutation(len(specs))]
    t_end = time.time() + budget_s
    res = []
    for rnd in itertools.count():
        for spec in order:
            if time.time() > t_end:
                return res
            cseed = int(rng.integers(1 << 40))
            r = check_rows(python, lib, spec.name, cseed, max_gb=max_gb, preview=preview)
            r["round"] = rnd
            res.append(r)
            if r["tier"] != "skipped":
                log(f"[rows] {lib}.{spec.name} seed {cseed}: {r['tier']} ({str(r.get('reason', ''))[:160]})")
        if rnd >= 3:
            return res


def rows_summary(res: list) -> list:
    """Markdown lines: the rows cases per tier and, per op, the largest R that ran."""
    from collections import Counter
    tiers = Counter(r["tier"] for r in res)
    lines = [f"## Rows source ({PREVIEW_KIND}, preview): {len(res)} cases", "",
             ", ".join(f"{k}: {v}" for k, v in sorted(tiers.items())), ""]
    reached = {}
    for r in res:
        for run in r.get("sweep", {}).get("runs", []):
            if run.get("ok"):
                reached[r["op"]] = max(reached.get(r["op"], 0), run["R"])
    if reached:
        lines += ["| op | largest R exact |", "|---|---|"] + [f"| {k} | {v} |" for k, v in sorted(reached.items())] + [""]
    for r in res:
        if r["tier"] in ("confirmed", "suspect", "rejected-at-limit", "error"):
            lines.append(f"- {r['tier']}: {r['lib']}.{r['op']} seed {r['seed']} R = {r.get('R')}: "
                         f"{str(r.get('what', ''))[:160]} ({str(r.get('reason', ''))[:200]})")
    return lines


# ----------------------------------------------------------------------------- listing

def listing(lib: str) -> list:
    """Lines describing the engine's sources for `lib`."""
    from .ops import registry
    specs = [s for (l, _), s in sorted(registry().items()) if l == lib]
    with_sizes = [s for s in specs if knobs(s).sizes]
    lines = [f"# boundary engine, {lib}",
             "limits: " + ", ".join(f"{k} {v}" for k, v in LIMITS.items()),
             f"size source: {len(with_sizes)} of {len(specs)} ops have shape parameters; "
             f"{len(SIZE_EDGES)} boundary values {min(SIZE_EDGES)}..{max(SIZE_EDGES)}",
             f"  ops without a size draw: {', '.join(s.name for s in specs if not knobs(s).sizes)}",
             f"rows source: {len(specs)} ops tried (replication checked per case at R = 3); "
             f"R from {ROW_GRID} and the 2^31 / 2^32 element and byte crossings",
             "fixed offset cases:"]
    if lib == "mlx":
        from . import large_stride as LS
        from .large import MLX_TESTS as LT
    else:
        from . import large_stride_torch as LS
        from .large import TORCH_TESTS as LT
    for p in LS.PROBES:
        g = LS.geometry(p, "trigger")
        lines.append(f"  large-stride {p.name}: offset {p.mult} x L past {'uint' if p.limit == U32 else 'int'}, "
                     f"{g.nbytes / 2 ** 30:.1f} GB")
    lines += [f"  large {t}" for t in LT]
    return lines


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description="boundary engine (see the module docstring)")
    ap.add_argument("--rows", nargs=3, metavar=("LIB", "OP", "SEED"), help="one rows case in this process")
    ap.add_argument("--R", type=int, default=None)
    ap.add_argument("--dev", default="gpu", choices=["gpu", "cpu"])
    ap.add_argument("--max-gb", type=float, default=None)
    ap.add_argument("--per-row", type=float, default=0.0, help="measured peak bytes per row (memory estimate)")
    ap.add_argument("--list", action="store_true")
    ap.add_argument("--lib", default="mlx", choices=["mlx", "torch"])
    a = ap.parse_args(argv)
    if a.rows:
        lib, op, seed = a.rows
        r = rows_one(lib, op, int(seed), R=a.R, dev=a.dev, max_gb=a.max_gb, per_row=a.per_row)
        print("RESULT " + json.dumps(r, default=str), flush=True)
        return 1 if _fail(r) else 0
    if a.list:
        print("\n".join(listing(a.lib)))
        return 0
    ap.print_help()
    return 2


if __name__ == "__main__":
    sys.exit(main())
