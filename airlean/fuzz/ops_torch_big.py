"""PyTorch MPS: unsigned integer dtypes (uint16 / uint32 / uint64, plus uint8).

Registry families (small tensors, part of normal fuzz runs), all compared exactly against the
CPU backend on the same inputs (CPU semantics define correctness):

  u_cumsum, u_cumprod   scans of unsigned inputs (CPU returns int64 holding the exact sum / product
                        mod 2^64)
  u_cast                unsigned -> other integer dtypes / float32 (integer conversions are modular;
                        uint -> float32 rounds to nearest)
  u_eq, u_ne            elementwise comparisons, tensor-tensor and tensor-scalar
  u_sort                stable sort / argsort (values and indices exact)
  u_sum, u_prod, u_any, u_all, u_count_nonzero
                        reductions (full or over one dim; CPU returns int64 / bool)
  u_gather, u_scatter, u_scatter_add, u_index_add
                        indexing with int64 indices (scatter_ indices unique along dim)
  u_maximum, u_minimum, u_mul, u_bitwise_and, u_bitwise_or, u_bitwise_xor
                        element-wise, tensor-tensor or tensor-scalar
  u_add, u_sub          element-wise; the CPU has no unsigned add, so the reference is the int64
                        CPU result wrapped to the dtype (modular arithmetic). Their GPU exceptions
                        are dropped by triage, because the CPU backend raises too (likewise
                        u_count_nonzero over all elements and u_index_add in some layouts, which
                        also use the int64 reference, as do gather / scatter / scatter_add on
                        torch 2.9.1; maximum / minimum there use NumPy).

The mul / bitwise ops on MPS hit pytorch/pytorch#176296. The CPU backend runs all of them except
u_add and u_sub.
"""
from __future__ import annotations

import numpy as np

from . import dtypes as D
from . import gen as G
from .core import Case, OpSpec
from .opbase import exact_check, mkcall, register

U = D.UINTS
TWO31 = 1 << 31
TWO32 = 1 << 32


# ----------------------------------------------------------------------------- helpers

def _cpu_ref(call, modular=False, fallback=None):
    """Reference = the CPU backend on the same inputs. modular=True: if the CPU has no kernel for
    the unsigned dtype, run it on the inputs as int64; outputs of the case dtype (arithmetic mod
    2^bits, e.g. add / sub) are wrapped back to it, others (counts, int64 already) are kept.
    fallback(x, p, case): the reference where the CPU has no kernel."""
    def ref(x, p, case):
        import torch

        def run(conv):
            args = {n: torch.from_numpy(np.ascontiguousarray(conv(a)).copy()) for n, a in x.items()}
            with torch.no_grad():
                r = call(torch, args, p, "cpu")
            rs = list(r) if isinstance(r, (tuple, list)) else [r]
            return [t.detach().cpu().numpy().copy() if isinstance(t, torch.Tensor) else np.asarray(t) for t in rs]
        try:
            return run(lambda a: a)
        except (NotImplementedError, RuntimeError):
            if fallback is not None:
                return fallback(x, p, case)
            if not modular:
                raise
        out = run(lambda a: a.astype(np.int64) if a.dtype.kind == "u" else a)
        return out if case.op in INT64_OUT else [o.astype(np.dtype(case.dtype)) if o.dtype == np.int64 else o for o in out]
    return ref


INT64_OUT = ("u_count_nonzero",)    # ops whose result is int64 whatever the input dtype


def _udt(ctx):
    # uint32 / uint64 carry the interesting value ranges; uint8 / uint16 are controls
    return ctx.choice(list(U), p=[0.1, 0.2, 0.35, 0.35])


def _uvals(ctx, n, d):
    v = G.int_values(ctx, n, d)
    if ctx.coin(0.3):
        # values around the signed boundary of the dtype (2^(bits-1)) and of int32
        bits = np.iinfo(np.dtype(d)).bits
        pts = [1 << (bits - 1), (1 << (bits - 1)) - 1, (1 << bits) - 1]
        if bits > 32:
            pts += [TWO31, TWO32 - 1, TWO32, TWO32 + 1]
        m = ctx.rng.random(n) < 0.5
        v[m] = np.array(ctx.rng.choice(np.array(pts, dtype=object), int(m.sum())), dtype=object).astype(np.dtype(d))
    return v


def _uinput(ctx, shape, d, allow=("contig", "transpose", "slice", "flip")):
    base, ops = G.layout_for(ctx, tuple(shape), allow)
    return _uvals(ctx, int(np.prod(base)), d).reshape(base), ops


def _case(name, d, inputs, views, params):
    return Case(name, "torch", d, inputs, views={k: v for k, v in views.items() if v}, params=params, tag=name)


def uspec(name, family, gen, code, weight=1.0, modular=False, fallback=None):
    call = mkcall("torch", code)
    return register(OpSpec(name, "torch", family, gen, call, _cpu_ref(call, modular, fallback), exact_check(),
                           code=code, dtypes=U, weight=weight, category="integer"))


# ----------------------------------------------------------------------------- generators

def scan_gen(name):
    def gen(ctx):
        d = _udt(ctx)
        shape = ctx.shape(ndim=ctx.choice([1, 2, 3]))
        x, vx = _uinput(ctx, shape, d)
        dim = int(ctx.rng.integers(-len(shape), len(shape)))
        return _case(name, d, {"x": x}, {"x": vx}, {"dim": dim})
    return gen


CAST_TARGETS = ("int8", "int16", "int32", "int64", "uint8", "float32")


def cast_gen(ctx):
    d = _udt(ctx)
    shape = ctx.shape()
    x, vx = _uinput(ctx, shape, d)
    return _case("u_cast", d, {"x": x}, {"x": vx}, {"to": ctx.choice(list(CAST_TARGETS))})


def cmp_gen(name):
    def gen(ctx):
        d = _udt(ctx)
        shape = ctx.shape()
        x, vx = _uinput(ctx, shape, d)
        if ctx.coin(0.3):
            # tensor-scalar: Python ints below 2^63 (larger scalars are not accepted for uint64)
            s = int(ctx.choice([0, 1, (1 << 31), (1 << 31) - 1, (1 << 32) - 1, (1 << 62) + 1]))
            s = min(s, int(np.iinfo(np.dtype(d)).max))
            return _case(name, d, {"x": x}, {"x": vx}, {"s": s})
        y, vy = _uinput(ctx, shape, d)
        # make about half of the elements equal, including pairs that differ only in high bits
        m = ctx.rng.random(x.size) < 0.5
        yl = np.ascontiguousarray(y).reshape(-1)
        xl = np.ascontiguousarray(x).reshape(-1)
        if yl.size == xl.size and not vx and not vy:
            yl[m] = xl[m]
            y = yl.reshape(y.shape)
        return _case(name, d, {"x": x, "y": y}, {"x": vx, "y": vy}, {"s": None})
    return gen


def sort_gen(ctx):
    d = _udt(ctx)
    shape = ctx.shape(ndim=ctx.choice([1, 2, 3]))
    x, vx = _uinput(ctx, shape, d)
    if ctx.coin(0.3) and x.size:
        # many duplicates: stability decides the index order
        x = (x % np.dtype(d).type(5)).astype(np.dtype(d)) + np.dtype(d).type(np.iinfo(np.dtype(d)).max - 4) \
            if ctx.coin(0.5) else (x % np.dtype(d).type(3)).astype(np.dtype(d))
    dim = int(ctx.rng.integers(-len(shape), len(shape)))
    return _case("u_sort", d, {"x": x}, {"x": vx}, {"dim": dim, "desc": bool(ctx.coin(0.5))})


def _with_zeros(ctx, x):
    """Zero a random share of the elements (any / all / count_nonzero need both outcomes)."""
    if x.size and ctx.coin(0.7):
        x = x.copy()
        frac = ctx.choice([0.02, 0.5, 0.98, 1.0])
        x.reshape(-1)[ctx.rng.random(x.size) < frac] = 0
    return x


def _small_factors(ctx, x, d):
    """Factors in {0, 1, 2, 3} (mostly 1) whose product over the whole tensor stays below 2^62,
    so no reduction of it overflows int64."""
    if not x.size:
        return x
    v = np.ones(x.size, np.float64)
    big = ctx.rng.random(x.size) < min(1.0, 20.0 / x.size)
    v[big] = ctx.rng.integers(2, 4, int(big.sum()))
    v[ctx.rng.random(x.size) < (0.05 if ctx.coin(0.3) else 0.0)] = 0
    lg = np.log2(np.where(v > 1, v, 1.0))
    over = np.flatnonzero(np.cumsum(lg) >= 61)
    if over.size:
        v[over] = 1
    return v.astype(np.dtype(d)).reshape(x.shape)


def red_gen(name):
    def gen(ctx):
        d = _udt(ctx)
        shape = ctx.shape(ndim=ctx.choice([1, 2, 3]))
        x, vx = _uinput(ctx, shape, d)
        if name in ("u_any", "u_all", "u_count_nonzero"):
            x = _with_zeros(ctx, x)
        # sum / prod return int64: keep every result below 2^63 (signed overflow is not defined
        # behaviour that the CPU and the GPU must agree on)
        if name == "u_sum" and d == "uint64" and x.size:
            x = (x >> np.uint64(int(np.ceil(np.log2(x.size))) + 1)).astype(np.uint64)
        if name == "u_prod":
            x = _small_factors(ctx, x, d)
        # count_nonzero over all elements has no unsigned CPU kernel (the CPU check would raise)
        dim = None if ctx.coin(0.1 if name == "u_count_nonzero" else 0.3) else \
            int(ctx.rng.integers(-len(shape), len(shape)))
        return _case(name, d, {"x": x}, {"x": vx}, {"dim": dim, "kd": bool(ctx.coin(0.3))})
    return gen


def _idx_case(ctx, name):
    """x (uint), dim, and the int64 index tensor of gather / scatter / scatter_add / index_add."""
    d = _udt(ctx)
    shape = ctx.shape(ndim=ctx.choice([1, 2, 3]))
    x, vx = _uinput(ctx, shape, d)
    nd = len(shape)
    dim = int(ctx.rng.integers(0, nd))
    n = shape[dim]
    if name == "u_index_add":
        k = int(ctx.rng.integers(1, 2 * n + 1))
        i = ctx.rng.integers(0, n, size=k).astype(np.int64)
        ss = list(shape)
        ss[dim] = k
        src, vs = _uinput(ctx, ss, d)
        return d, {"x": x, "i": i, "s": src}, {"x": vx, "s": vs}, {"dim": dim}
    ishape = [int(ctx.rng.integers(1, sz + 1)) for sz in shape]
    if name == "u_scatter":
        # unique target positions along dim for each index row: scatter_ with duplicates is
        # nondeterministic by documentation
        ishape[dim] = int(ctx.rng.integers(1, n + 1))
        perm = np.argsort(ctx.rng.random([n] + [s for j, s in enumerate(ishape) if j != dim]), axis=0)
        i = np.moveaxis(perm[:ishape[dim]], 0, dim).astype(np.int64)
    else:
        i = ctx.rng.integers(0, n, size=ishape).astype(np.int64)
    ins, views = {"x": x, "i": np.ascontiguousarray(i)}, {"x": vx}
    if name != "u_gather":
        src, vs = _uinput(ctx, ishape, d)
        ins["s"], views["s"] = src, vs
    return d, ins, views, {"dim": dim}


def idx_gen(name):
    def gen(ctx):
        d, ins, views, p = _idx_case(ctx, name)
        c = _case(name, d, ins, views, p)
        c.dtypes = {"i": "int64"}
        return c
    return gen


def bin_gen(name, scalar=True):
    def gen(ctx):
        d = _udt(ctx)
        shape = ctx.shape()
        x, vx = _uinput(ctx, shape, d)
        if scalar and ctx.coin(0.4):
            s = int(ctx.choice([0, 1, 3, 255, (1 << 16) - 1, (1 << 31) - 1, (1 << 32) - 1, (1 << 62) + 1]))
            return _case(name, d, {"x": x}, {"x": vx}, {"s": min(s, int(np.iinfo(np.dtype(d)).max))})
        y, vy = _uinput(ctx, shape, d)
        return _case(name, d, {"x": x, "y": y}, {"x": vx, "y": vy}, {"s": None})
    return gen


def _bin_code(expr_t, expr_s):
    return f"({expr_t}) if p['s'] is None else ({expr_s})"


# ----------------------------------------------------------------------------- registration

def build():
    uspec("u_cumsum", "uint", scan_gen("u_cumsum"), "torch.cumsum(x, p['dim'])")
    uspec("u_cumprod", "uint", scan_gen("u_cumprod"), "torch.cumprod(x, p['dim'])")
    uspec("u_cast", "uint", cast_gen, "x.to(getattr(torch, p['to']))")
    uspec("u_eq", "uint", cmp_gen("u_eq"), "torch.eq(x, y) if p['s'] is None else torch.eq(x, p['s'])")
    uspec("u_ne", "uint", cmp_gen("u_ne"), "torch.ne(x, y) if p['s'] is None else torch.ne(x, p['s'])")
    uspec("u_sort", "uint", sort_gen,
          "torch.sort(x, dim=p['dim'], descending=p['desc'], stable=True)")
    for nm, fn in (("u_sum", "sum"), ("u_prod", "prod"), ("u_any", "any"), ("u_all", "all")):
        if fn == "prod":    # torch.prod has no dim=None overload with keepdim
            code = "torch.prod(x) if p['dim'] is None else torch.prod(x, p['dim'], keepdim=p['kd'])"
        else:
            code = f"torch.{fn}(x) if p['dim'] is None else torch.{fn}(x, p['dim'], keepdim=p['kd'])"
        uspec(nm, "uint", red_gen(nm), code, weight=0.5)
    # the CPU has no unsigned count_nonzero over all elements and no unsigned index_add_ for some
    # layouts: int64 reference there (sums mod 2^bits are the same; counts are int64 anyway)
    uspec("u_count_nonzero", "uint", red_gen("u_count_nonzero"), "torch.count_nonzero(x, p['dim'])", weight=0.5,
          modular=True)
    # torch 2.9.1's CPU has no uint32 / uint64 gather / scatter (values move or add mod 2^bits)
    uspec("u_gather", "uint", idx_gen("u_gather"), "torch.gather(x, p['dim'], i)", weight=0.5, modular=True)
    uspec("u_scatter", "uint", idx_gen("u_scatter"), "x.clone().scatter_(p['dim'], i, s)", weight=0.5, modular=True)
    uspec("u_scatter_add", "uint", idx_gen("u_scatter_add"), "x.clone().scatter_add_(p['dim'], i, s)", weight=0.5,
          modular=True)
    uspec("u_index_add", "uint", idx_gen("u_index_add"), "x.clone().index_add_(p['dim'], i, s)", weight=0.5,
          modular=True)
    # nor maximum / minimum (NumPy: int64 copies would reorder uint64 values >= 2^63)
    uspec("u_maximum", "uint", bin_gen("u_maximum", scalar=False), "torch.maximum(x, y)", weight=0.5,
          fallback=lambda x, p, c: [np.maximum(x["x"], x["y"])])
    uspec("u_minimum", "uint", bin_gen("u_minimum", scalar=False), "torch.minimum(x, y)", weight=0.5,
          fallback=lambda x, p, c: [np.minimum(x["x"], x["y"])])
    uspec("u_mul", "uint", bin_gen("u_mul"), _bin_code("x * y", "x * p['s']"), weight=0.5)
    for nm, op in (("u_bitwise_and", "&"), ("u_bitwise_or", "|"), ("u_bitwise_xor", "^")):
        uspec(nm, "uint", bin_gen(nm), _bin_code(f"x {op} y", f"x {op} p['s']"), weight=0.3)
    uspec("u_add", "uint", bin_gen("u_add"), _bin_code("x + y", "x + p['s']"), weight=0.2, modular=True)
    uspec("u_sub", "uint", bin_gen("u_sub"), _bin_code("x - y", "x - p['s']"), weight=0.2, modular=True)
