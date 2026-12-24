"""Case generators: sizes around tile/threadgroup boundaries, layouts, special values."""
from __future__ import annotations

import math

import numpy as np

from . import dtypes as D

# sizes around SIMD (32), threadgroup (256/1024), tile (8/16/32/64/128) and 2^k boundaries
BOUNDARY = [1, 2, 3, 4, 5, 7, 8, 9, 15, 16, 17, 31, 32, 33, 63, 64, 65, 127, 128, 129, 255, 256, 257,
            511, 512, 513, 1023, 1024, 1025, 2047, 2048, 2049, 4095, 4096, 4097, 8191, 8192, 8193]
SMALL = [1, 2, 3, 4, 5, 7, 8, 9, 15, 16, 17, 31, 32, 33]
MED = [1, 2, 3, 7, 8, 31, 32, 33, 63, 64, 65, 127, 128, 129, 255, 256, 257]
REDUCE_N = BOUNDARY + [16383, 16384, 16385, 32767, 32769, 65535, 65537, 131073, 262145, 1048577]

MAX_ELEMS = 1 << 22         # regular case cap (elements of the largest tensor)


class Ctx:
    """Per-case random context."""

    def __init__(self, rng: np.random.Generator, lib: str, *, extended: bool = False):
        self.rng = rng
        self.lib = lib
        self.extended = extended

    def choice(self, seq, p=None):
        i = self.rng.choice(len(seq), p=p)
        return seq[i]

    def coin(self, p=0.5) -> bool:
        return bool(self.rng.random() < p)

    def size(self, pool=None, small_bias=0.5):
        pool = pool or BOUNDARY
        if self.coin(small_bias):
            pool = [s for s in pool if s <= 257] or pool
        return int(self.choice(pool))

    def shape(self, ndim=None, pool=None, cap=MAX_ELEMS, allow_zero=False):
        if ndim is None:
            ranks = [0, 1, 2, 2, 3, 4, 5, 6, 7, 8] if self.extended else [1, 1, 2, 2, 2, 3, 3, 4]
            ndim = int(self.choice(ranks))
        if ndim == 0:
            return ()
        zero_p = 0.12 if self.extended else (0.04 if allow_zero else 0.0)
        hi_pool = [1, 2, 3] if ndim >= 5 else [1, 2, 3, 5, 7, 8, 9]
        for _ in range(50):
            if ndim >= 5:
                sh = [int(self.choice(hi_pool)) for _ in range(ndim - 2)] + [
                    self.size(pool or SMALL, small_bias=0.8) for _ in range(2)
                ]
            else:
                sh = [self.size(pool) for _ in range(ndim)]
                # higher dims are mostly small batch dims
                for i in range(max(0, ndim - 2)):
                    if self.coin(0.7):
                        sh[i] = int(self.choice(hi_pool))
            if zero_p > 0 and self.coin(zero_p):
                sh[int(self.rng.integers(ndim))] = 0
            if math.prod(sh) <= cap:
                return tuple(sh)
        return tuple([1] * ndim)


# ----------------------------------------------------------------------------- values

def specials(d: str):
    if d in D.FLOATS:
        mf = D.max_finite(d)
        mn = D.min_normal(d)
        return [np.nan, np.inf, -np.inf, 0.0, -0.0, mn, -mn, mn * 0.5, D.min_subnormal(d), mf, -mf,
                1.0, -1.0, 0.5, 2.0, 1e-30, 88.7, 89.0, -103.0, 710.0, 11.09, -17.3]
    if d == "bool":
        return [True, False]
    info = np.iinfo(np.dtype(d))
    return [0, 1, -1 if info.min < 0 else 2, info.max, info.min, info.max - 1, info.min + 1,
            info.max // 2, info.max // 2 + 1]


def float_values(ctx: Ctx, n: int, d: str, dist: str = None, lo=None, hi=None, p_special=None) -> np.ndarray:
    """float64 values to be rounded to d."""
    rng = ctx.rng
    if dist is None:
        dist = ctx.choice(["normal", "normal", "uniform", "wide", "ints", "mixed"])
    if dist == "normal":
        v = rng.standard_normal(n) * float(ctx.choice([1.0, 1.0, 3.0, 0.1, 10.0]))
    elif dist == "uniform":
        a = -1.0 if lo is None else lo
        b = 1.0 if hi is None else hi
        v = rng.uniform(a, b, n)
    elif dist == "wide":
        emax = math.log2(D.max_finite(d)) - 1
        emin = math.log2(D.min_normal(d)) + 1
        e = rng.uniform(emin, emax, n)
        v = np.exp2(e) * rng.choice([-1.0, 1.0], n)
    elif dist == "ints":
        v = rng.integers(-4, 5, n).astype(np.float64)
    elif dist == "const":
        v = np.full(n, float(rng.standard_normal()))
    else:  # mixed scales
        v = rng.standard_normal(n) * np.exp2(rng.integers(-20, 20, n))
    if lo is not None or hi is not None:
        v = np.clip(v, -np.inf if lo is None else lo, np.inf if hi is None else hi)
    if p_special is None:
        p_special = ctx.choice([0.0, 0.0, 0.01, 0.1])
    if p_special > 0 and n > 0:
        m = rng.random(n) < p_special
        sp = np.array(specials(d), dtype=np.float64)
        v[m] = rng.choice(sp, int(m.sum()))
    return v


def int_values(ctx: Ctx, n: int, d: str, lo=None, hi=None, p_special=0.05) -> np.ndarray:
    rng = ctx.rng
    if d == "bool":
        return rng.random(n) < ctx.choice([0.5, 0.01, 0.99])
    info = np.iinfo(np.dtype(d))
    a = info.min if lo is None else max(info.min, lo)
    b = info.max if hi is None else min(info.max, hi)
    mode = ctx.choice(["full", "small", "full"]) if lo is None and hi is None else "range"
    if mode == "small":
        a2, b2 = max(a, -100), min(b, 100)
        v = rng.integers(a2, b2 + 1, n, dtype=np.int64) if b2 >= a2 else np.zeros(n, np.int64)
        v = v.astype(np.dtype(d))
    else:
        if np.dtype(d) == np.uint64:
            v = rng.integers(0, np.iinfo(np.uint64).max, n, dtype=np.uint64, endpoint=True)
            v = np.clip(v, a, b).astype(np.uint64)
        else:
            v = rng.integers(a, b, n, dtype=np.int64, endpoint=True).astype(np.dtype(d))
    if p_special and n and lo is None and hi is None:
        m = rng.random(n) < p_special
        v[m] = rng.choice(np.array(specials(d), dtype=object), int(m.sum())).astype(np.dtype(d))
    return v


def values(ctx: Ctx, shape, d: str, **kw) -> np.ndarray:
    n = int(math.prod(shape))
    if d in D.FLOATS:
        v = float_values(ctx, n, d, **kw)
        return D.round_to(v, d).reshape(shape)
    kw.pop("dist", None)
    kw.pop("p_special", None)
    return int_values(ctx, n, d, **{k: v for k, v in kw.items() if k in ("lo", "hi")}).reshape(shape)


# ----------------------------------------------------------------------------- layouts

def _single_view_step(ctx: Ctx, shape: tuple, kind: str):
    """Inverse of one view op `kind`: return (prev_shape, op) whose op(prev) has `shape`,
    or (shape, None) if `kind` does not apply to `shape`."""
    nd = len(shape)
    if kind == "transpose" and nd >= 2:
        perm = list(range(nd))
        if ctx.coin(0.6):
            perm[-1], perm[-2] = perm[-2], perm[-1]
        else:
            ctx.rng.shuffle(perm)
        if perm == list(range(nd)):
            perm[-1], perm[-2] = perm[-2], perm[-1]
        inv = list(np.argsort(perm))
        base = tuple(shape[p] for p in inv)
        permp = [int(v) for v in np.argsort(inv)]
        return base, ("transpose", permp)
    if kind == "slice" and nd >= 1:
        ax = int(ctx.rng.integers(nd))
        step = int(ctx.choice([2, 3, 2]))
        start = int(ctx.choice([0, 1]))
        base = list(shape)
        base[ax] = start + (shape[ax] - 1) * step + 1 + int(ctx.choice([0, 1])) if shape[ax] > 0 else 0
        sl = [[None, None, None] for _ in range(nd)]
        sl[ax] = [start, start + (shape[ax] - 1) * step + 1 if shape[ax] > 0 else start, step]
        return tuple(base), ("slice", sl)
    if kind == "flip" and nd >= 1:
        return shape, ("flip", int(ctx.rng.integers(nd)))
    if kind == "broadcast" and nd >= 1:
        cand = [i for i in range(nd) if shape[i] > 1]
        if cand:
            base = list(shape)
            for i in cand:
                if ctx.coin(0.5):
                    base[i] = 1
            if tuple(base) != shape:
                return tuple(base), ("broadcast", list(shape))
    if kind == "expand_dims" and nd >= 1:
        ones = [i for i in range(nd) if shape[i] == 1]
        if ones:
            ax = int(ctx.choice(ones))
            base = shape[:ax] + shape[ax + 1:]
            return base, ("expand_dims", ax)
    if kind == "offset" and nd >= 1:
        # Unaligned element offset (odd 1/3/5/7 -> 2..28 byte offset, breaking 16B alignment)
        elem_off = int(ctx.choice([1, 3, 5, 7]))
        tail = int(ctx.choice([0, 1, 3]))
        total = elem_off + int(math.prod(shape)) + tail
        return (total,), ("offset", elem_off, list(shape))
    return shape, None


def unaligned_offset_view(ctx: Ctx, shape: tuple) -> tuple[tuple[int, ...], list]:
    """Return `(base_shape, [("offset", elem_off, list(shape))])` with an unaligned element offset."""
    base, op = _single_view_step(ctx, tuple(shape), "offset")
    return (base, [op]) if op is not None else (tuple(shape), [])


def compose_views(ctx: Ctx, shape, allow=("transpose", "slice", "flip", "broadcast", "expand_dims", "offset"),
                  depth: int = 2, cap: int = MAX_ELEMS):
    """Compose up to `depth` view ops whose chain maps a base tensor of `base_shape` to `shape`."""
    cur = tuple(shape)
    opts = [a for a in allow if a != "contig" and (a != "flip" or ctx.lib == "mlx")]
    if not opts or len(cur) == 0:
        return cur, []
    rev_ops = []
    for _ in range(max(1, depth)):
        if len(cur) == 0:
            break
        kind = ctx.choice(opts)
        nxt, op = _single_view_step(ctx, cur, kind)
        if op is None or math.prod(nxt) > cap:
            continue
        rev_ops.append(op)
        cur = nxt
    rev_ops.reverse()
    return cur, rev_ops


def layout_for(ctx: Ctx, shape, allow=("contig", "transpose", "slice", "flip", "broadcast")):
    """Choose a base shape and view ops such that the logical tensor has `shape`.
    Returns (base_shape, ops)."""
    shape = tuple(shape)
    nd = len(shape)
    opts = [a for a in allow if a != "flip" or ctx.lib == "mlx"]
    if ctx.extended and nd >= 1 and ctx.coin(0.5):
        ext_allow = tuple(opts) + tuple(x for x in ("expand_dims", "offset") if x not in opts)
        base, ops = compose_views(ctx, shape, allow=ext_allow, depth=int(ctx.choice([2, 2, 3])))
        if ops:
            return base, ops
    kind = ctx.choice(["contig"] * 3 + opts) if nd > 0 else "contig"
    if kind == "contig":
        return shape, []
    base, op = _single_view_step(ctx, shape, kind)
    return (base, [op]) if op is not None else (shape, [])


def zero_size_case(case, rng):
    """Return a copy of `case` with one dimension of its primary input (and any other inputs
    sharing that shape) set to length 0, keeping views contiguous and valid. None if all inputs
    are 0-d."""
    from dataclasses import replace
    nonscalar = [n for n in case.inputs if case.logical(n).ndim >= 1]
    if not nonscalar:
        return None
    primary = max(nonscalar, key=lambda k: case.logical(k).size)
    pshape = case.logical(primary).shape
    ax = int(rng.integers(len(pshape)))
    new_inputs = {}
    new_views = {}
    for n, arr in case.inputs.items():
        log = case.logical(n)
        if n == primary or log.shape == pshape:
            zshape = list(log.shape)
            zshape[ax] = 0
            new_inputs[n] = np.empty(tuple(zshape), dtype=arr.dtype)
        else:
            new_inputs[n] = arr
            if n in case.views:
                new_views[n] = case.views[n]
    return replace(case, inputs=new_inputs, views=new_views, tag=(case.tag + "+zero").lstrip("+"))


def make_input(ctx: Ctx, shape, d: str, layout=True, allow=None, **kw):
    """Return (base_array, view_ops) whose logical view has `shape`."""
    if layout:
        base_shape, ops = layout_for(ctx, shape, allow) if allow else layout_for(ctx, shape)
    else:
        base_shape, ops = tuple(shape), []
    return values(ctx, base_shape, d, **kw), ops


# ----------------------------------------------------------------------------- special-value placement

# families whose bugs depend on where a special value sits: reductions,
# arg-reductions, scans, sort / topk, softmax / attention, pooling, norms
PLACE_FAMILIES = ("reduce", "scan", "sort", "order", "stats", "softmax", "sdpa", "sdpa_ext", "attention", "pool",
                  "norm", "norm_w", "norm2", "xent", "loss")
# positions along the op's axis: first, last, SIMD / tile / threadgroup boundaries, the middle
PLACE_AT = (0, -1, 31, 32, 63, 64, 255, 256, 1023, 1024, "mid")


def place_special(case, rng):
    """`case` with one NaN, +-inf, -0 or float32-subnormal-sized value written into its largest
    float input, at a structural position along the op's axis (PLACE_AT; the other coordinates
    random). That input becomes contiguous. None if the case has no float input."""
    from dataclasses import replace
    fl = [n for n in case.inputs if case.dt(n) in D.FLOATS and case.logical(n).size]
    if not fl:
        return None
    n = max(fl, key=lambda k: case.logical(k).size)
    a = np.array(case.logical(n), dtype=np.float64)
    ax = case.params.get("axis", case.params.get("dim", -1))
    ax = ax % a.ndim if isinstance(ax, (int, np.integer)) and a.ndim else max(a.ndim - 1, 0)
    idx = [int(rng.integers(s)) for s in a.shape]
    if a.ndim:
        size = a.shape[ax]
        at = [p for p in PLACE_AT if p == "mid" or -size <= p < size]
        p = at[int(rng.integers(len(at)))]
        idx[ax] = size // 2 if p == "mid" else p % size
    d = case.dt(n)
    v = [np.nan, np.inf, -np.inf, -0.0, D.min_normal(d) * 0.5][int(rng.integers(5))]
    a[tuple(idx)] = v
    store = D.round_to(a, d).astype(case.inputs[n].dtype)
    views = {k: w for k, w in case.views.items() if k != n}
    return replace(case, inputs=dict(case.inputs, **{n: store}), views=views, tag=case.tag + "+sv")


# ----------------------------------------------------------------------------- adversarial regimes

E8M0_EDGE_LOW: tuple[int, ...] = tuple(range(103, 116))
E8M0_EDGE_HIGH: tuple[int, ...] = tuple(range(139, 152))
E8M0_EDGE_SPECIAL: tuple[int, ...] = (0, 255)
_E8M0_EDGE_POOL = np.array(E8M0_EDGE_LOW + E8M0_EDGE_HIGH + E8M0_EDGE_SPECIAL, dtype=np.uint8)


def _norm_shape(shape) -> tuple[int, ...]:
    if isinstance(shape, (int, np.integer)):
        sh = (int(shape),)
    else:
        sh = tuple(int(d) for d in shape)
    if any(d < 0 for d in sh):
        raise ValueError(f"negative dimension in shape {sh!r}")
    return sh


def gen_prefix_masked(rng: np.random.Generator, shape, dtype=np.float32) -> np.ndarray:
    """Generate float tensor with contiguous leading `-inf` masked prefix blocks along the last axis.

    Targets online softmax, logsumexp, cross-entropy, and SDPA kernels where an all-`-inf`
    leading tile triggers `(-inf) - (-inf) = NaN` if running-max transitions are unguarded.
    """
    sh = _norm_shape(shape)
    dt = np.dtype(dtype)
    if not np.issubdtype(dt, np.floating):
        raise ValueError(f"gen_prefix_masked requires a floating dtype, got {dt}")
    if len(sh) == 0:
        return np.asarray(-np.inf, dtype=dt)
    if 0 in sh:
        return np.empty(sh, dtype=dt)

    n = sh[-1]
    rows = int(math.prod(sh[:-1]))
    # Finite suffix values in a safe range across f16/f32/f64.
    out = np.clip(rng.standard_normal((rows, n)) * 2.0, -20.0, 20.0).astype(dt)
    if n == 1:
        out[:, 0] = dt.type(-np.inf)
        return out.reshape(sh)

    # Structural prefix lengths hitting SIMD (32), tile (64/128), half-row, and edge boundaries.
    struct_k = sorted({k for k in (1, 2, 16, 31, 32, 33, 64, 128, n // 2, n - 1) if 1 <= k < n})
    for r in range(rows):
        if r == 0 or not struct_k or rng.random() < 0.75:
            # Guarantee a contiguous leading `-inf` prefix followed by finite tail.
            if struct_k and rng.random() < 0.7:
                k = int(struct_k[int(rng.integers(len(struct_k)))])
            else:
                k = int(rng.integers(1, n))
        else:
            # For multi-row tensors, occasionally mask an entire row to test all-masked handling.
            k = n
        out[r, :k] = dt.type(-np.inf)
    return out.reshape(sh)


def gen_steep_log_decay(rng: np.random.Generator, shape, dtype=np.float32) -> np.ndarray:
    """Generate steep/bimodal log-decay sequences with dynamic-range span > 80.

    Targets chunked linear attention, Mamba, and GLA kernels where extreme log-decay spans
    trigger `exp(S_i - S_j)` overflow/underflow (`inf * 0 = NaN`). All values are finite and <= 0.
    """
    sh = _norm_shape(shape)
    dt = np.dtype(dtype)
    if not np.issubdtype(dt, np.floating):
        raise ValueError(f"gen_steep_log_decay requires a floating dtype, got {dt}")
    if len(sh) == 0:
        return np.asarray(-95.0, dtype=dt)
    if 0 in sh:
        return np.empty(sh, dtype=dt)

    size = int(math.prod(sh))
    if size == 1:
        val = float(rng.uniform(-120.0, -85.0))
        return np.full(sh, val, dtype=dt)

    # Bimodal log-decays: near-zero retention in [-0.5, -1e-3] and steep decay in [-120.0, -85.0].
    steep_mask = rng.random(size) < 0.5
    if not np.any(steep_mask):
        steep_mask[int(rng.integers(size))] = True
    if np.all(steep_mask):
        steep_mask[int(rng.integers(size))] = False

    near_zero = rng.uniform(-0.5, -1e-3, size=size)
    steep = rng.uniform(-120.0, -85.0, size=size)
    vals = np.where(steep_mask, steep, near_zero).astype(dt)
    return vals.reshape(sh)


def gen_raw_e8m0_edge(rng: np.random.Generator, count: int) -> np.ndarray:
    """Generate raw uint8 E8M0 scale exponent bytes concentrated at boundary exponents.

    Concentrates samples in `[103..115]` (underflow/subnormal edge), `[139..151]` (overflow edge),
    plus `0` and `255` (E8M0 extreme/NaN) for MXFP4/FP8 dequantization and QMM kernels.
    """
    n = int(count)
    if n < 0:
        raise ValueError(f"count must be non-negative, got {count!r}")
    if n == 0:
        return np.empty((0,), dtype=np.uint8)
    if n < 4:
        idx = rng.integers(len(_E8M0_EDGE_POOL), size=n)
        return _E8M0_EDGE_POOL[idx].astype(np.uint8, copy=False)

    # Guarantee coverage of all three edge regimes (low, high, and 0/255 specials).
    out = np.empty(n, dtype=np.uint8)
    out[0] = E8M0_EDGE_LOW[int(rng.integers(len(E8M0_EDGE_LOW)))]
    out[1] = E8M0_EDGE_HIGH[int(rng.integers(len(E8M0_EDGE_HIGH)))]
    out[2] = 0
    out[3] = 255
    if n > 4:
        idx = rng.integers(len(_E8M0_EDGE_POOL), size=n - 4)
        out[4:] = _E8M0_EDGE_POOL[idx]
    rng.shuffle(out)
    return out


def gen_inner_stride0_2p31_meta(block_size: int = 256) -> dict[str, object]:
    """Return descriptor metadata for inner-axis stride-0 replication near `2^31 - block_size`.

    Exercises 32-bit signed loop-counter wraparound (`i + block_size >= 2^31`) using a 1-element
    stride-0 broadcast view instead of allocating ~8 GiB of backing memory.
    """
    bs = int(block_size)
    if bs <= 0 or bs >= (1 << 31):
        raise ValueError(f"block_size must be in [1, 2^31 - 1], got {block_size!r}")
    limit_i32 = (1 << 31) - 1
    wrap_start = (1 << 31) - bs
    return {
        "regime": "inner_stride0_2p31",
        "block_size": bs,
        "base_shape": (1, 1),
        "logical_shape": (1, limit_i32),
        "strides": (1, 0),
        "inner_axis": 1,
        "inner_stride": 0,
        "wrap_start": wrap_start,
        "logical_inner": limit_i32,
        "physical_elems": 1,
        "view_ops": [("broadcast", [1, limit_i32])],
    }
