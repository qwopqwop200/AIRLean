"""Elementwise ops: unary float math, activations, binary float, integer arithmetic/shifts.

Error model (unary f, output dtype d, u = unit roundoff of d):
    B(x) = k*ulp_d(f(x)) + c_cond*u*|x f'(x)| + c_abs*u*S(x)
k: 16 for library math functions (Metal precise-mode functions are <= 4-5 ulp; MLX/torch were
   measured to call metal::precise for exp/tanh/sin/cos), 32 for composites.
c_cond: only for composite implementations that legitimately perturb the argument (e.g.
   gelu = x*(1+erf(x/sqrt2))/2: the division rounds the erf argument).
c_abs*S: absolute slack for formulas that legitimately cancel (e.g. sigmoid via tanh, softplus
   as log(1+exp(x)), elu as exp(x)-1 in MLX's documented formula).  Functions whose contract
   is relative accuracy near zero (expm1, log1p, sinh, tanh, erf, erfinv, ...) get c_abs = 0.
"""
from __future__ import annotations

import math

import numpy as np

from . import dtypes as D
from . import gen as G
from . import refmath as sp
from .core import Case, OpSpec
from .opbase import exact_check, float_check, float_p, mkcall, register

LN2 = math.log(2.0)


# ----------------------------------------------------------------------------- samplers

def s_generic(ctx, n, d):
    return G.float_values(ctx, n, d)


def s_mix(*parts):
    """parts: (weight, sampler) -> sampler drawing each element from a random part."""
    def s(ctx, n, d):
        w = np.array([p[0] for p in parts], float)
        w /= w.sum()
        which = ctx.rng.choice(len(parts), n, p=w)
        out = np.empty(n)
        for j, (_, f) in enumerate(parts):
            m = which == j
            if m.any():
                out[m] = f(ctx, int(m.sum()), d)
        return out
    return s


def uni(a, b):
    return lambda ctx, n, d: ctx.rng.uniform(a, b, n)


def tiny(lo=-12, hi=-1):
    return lambda ctx, n, d: np.exp(ctx.rng.uniform(lo * LN2 * 3.32, hi * LN2 * 3.32, n)) * ctx.rng.choice([-1., 1.], n)


def logpos(lo, hi):
    return lambda ctx, n, d: np.exp2(ctx.rng.uniform(lo, hi, n))


def near(c, w):
    return lambda ctx, n, d: c + ctx.rng.uniform(-w, w, n)


def spec_vals(ctx, n, d):
    return ctx.rng.choice(np.array(G.specials(d)), n)


def near_one_from_below(ctx, n, d):
    k = ctx.rng.integers(1, D._P[d] + 1 if d in D._P else 24, n)
    return (1.0 - np.exp2(-k.astype(float))) * ctx.rng.choice([-1., 1.], n)


# ----------------------------------------------------------------------------- references

def gelu_ref(x):
    return 0.5 * x * sp.erfc(-x / math.sqrt(2.0))


def gelu_tanh_ref(x):
    z = math.sqrt(2 / math.pi) * (x + 0.044715 * x ** 3)
    return x * sp.expit(2 * z)


def softplus_ref(x):
    return np.logaddexp(0.0, x)


def torch_softplus_ref(x):  # beta=1, threshold=20: linear above threshold
    return np.where(x > 20, x, np.logaddexp(0.0, x))


def mish_ref(x):
    return x * np.tanh(softplus_ref(x))


def elu_ref(x, a=1.0):
    return np.where(x > 0, x, a * np.expm1(x))


def selu_ref(x):
    return 1.0507009873554804934193349852946 * elu_ref(x, 1.6732632423543772848170429916717)


def selu_ref_mlx(x):
    return 1.0507 * elu_ref(x, 1.67326)


def hardswish_ref(x):
    return x * np.clip(x + 3, 0, 6) / 6


# derivative helpers |x f'(x)|
def xd_erf_arg(x):  # composite erf(x/sqrt2) * x / 2: |x * d/dx|
    return np.abs(x) * np.abs(x) * np.exp(-x * x / 2) / math.sqrt(2 * math.pi) + 0 * x


def xd_erfinv(x):
    with np.errstate(all="ignore"):
        y = sp.erfinv(x)
        return np.abs(x) * math.sqrt(math.pi) / 2 * np.exp(y * y)


def xd_generic(f, h=1e-7):
    def g(x):
        with np.errstate(all="ignore"):
            ax = np.where(np.abs(x) > 1e-30, x, 1e-30)
            return np.abs(ax * (f(ax * (1 + h)) - f(ax * (1 - h))) / (2 * ax * h))
    return g


def unary_bound(k, cond=None, c_cond=0.0, absS=None, c_abs=0.0):
    def b(x, r, case, i):
        d = case.dtype
        xx = x["x"]
        bound = k * D.ulp(r, d)
        if cond is not None and c_cond:
            with np.errstate(all="ignore"):
                cc = np.nan_to_num(cond(xx), nan=0.0, posinf=np.inf)
            bound = bound + c_cond * D.u(d) * cc
        if absS is not None and c_abs:
            bound = bound + c_abs * D.u(d) * absS(xx)
        return bound
    return b


ONE = lambda x: np.ones_like(x)
ABSX = lambda x: np.abs(x)

# name: (mlx code, torch code, ref, sampler, k, cond, c_cond, absS, c_abs); a None code: not
# registered for that library (torch log_sigmoid is in ops_torch_extra's special family)
UNARY = {
    "exp": ("mx.exp(x)", "torch.exp(x)", np.exp, s_mix((3, s_generic), (3, uni(-110, 110)), (1, spec_vals)), 16, None, 0, None, 0),
    "expm1": ("mx.expm1(x)", "torch.expm1(x)", np.expm1,
              s_mix((2, s_generic), (3, uni(-100, 100)), (2, tiny()), (1, near(LN2 / 2, 0.05)), (1, near(-LN2 / 2, 0.05)),
                    (1, spec_vals)), 16, None, 0, None, 0),
    "log": ("mx.log(x)", "torch.log(x)", np.log, s_mix((3, logpos(-140, 128)), (1, near(1, 1e-3)), (1, s_generic), (1, spec_vals)), 16, None, 0, None, 0),
    "log1p": ("mx.log1p(x)", "torch.log1p(x)", np.log1p,
              s_mix((2, logpos(-140, 128)), (2, tiny()), (1, near(-1, 1e-3)), (1, uni(-1, 3)), (1, spec_vals)), 16, None, 0, None, 0),
    "log2": ("mx.log2(x)", "torch.log2(x)", np.log2, s_mix((3, logpos(-140, 128)), (1, near(1, 1e-3)), (1, spec_vals)), 16, None, 0, None, 0),
    "log10": ("mx.log10(x)", "torch.log10(x)", np.log10, s_mix((3, logpos(-140, 128)), (1, near(1, 1e-3)), (1, spec_vals)), 16, None, 0, None, 0),
    "sigmoid": ("mx.sigmoid(x)", "torch.sigmoid(x)", sp.expit, s_mix((2, s_generic), (2, uni(-120, 120)), (1, spec_vals)), 16, None, 0, ONE, 4),
    "tanh": ("mx.tanh(x)", "torch.tanh(x)", np.tanh, s_mix((2, s_generic), (2, uni(-12, 12)), (1, tiny()), (1, spec_vals)), 16, None, 0, None, 0),
    "sinh": ("mx.sinh(x)", "torch.sinh(x)", np.sinh, s_mix((2, s_generic), (2, uni(-95, 95)), (1, tiny()), (1, spec_vals)), 16, None, 0, None, 0),
    "cosh": ("mx.cosh(x)", "torch.cosh(x)", np.cosh, s_mix((2, s_generic), (2, uni(-95, 95)), (1, spec_vals)), 16, None, 0, None, 0),
    "erf": ("mx.erf(x)", "torch.erf(x)", sp.erf, s_mix((2, s_generic), (2, uni(-6, 6)), (1, tiny()), (1, spec_vals)), 16, None, 0, None, 0),
    "erfinv": ("mx.erfinv(x)", "torch.erfinv(x)", sp.erfinv,
               s_mix((3, uni(-1, 1)), (2, near_one_from_below), (1, tiny()), (1, spec_vals)), 16, xd_erfinv, 2, None, 0),
    "sqrt": ("mx.sqrt(x)", "torch.sqrt(x)", np.sqrt, s_mix((3, logpos(-140, 128)), (1, spec_vals)), 4, None, 0, None, 0),
    "rsqrt": ("mx.rsqrt(x)", "torch.rsqrt(x)", lambda x: 1 / np.sqrt(x), s_mix((3, logpos(-140, 128)), (1, spec_vals)), 8, None, 0, None, 0),
    "sin": ("mx.sin(x)", "torch.sin(x)", np.sin, s_mix((3, uni(-10, 10)), (1, uni(-1e4, 1e4)), (1, tiny()), (1, spec_vals)), 16, None, 0, ONE, 2),
    "cos": ("mx.cos(x)", "torch.cos(x)", np.cos, s_mix((3, uni(-10, 10)), (1, uni(-1e4, 1e4)), (1, spec_vals)), 16, None, 0, ONE, 2),
    "arctan": ("mx.arctan(x)", "torch.atan(x)", np.arctan, s_mix((2, s_generic), (1, tiny()), (1, spec_vals)), 16, None, 0, None, 0),
    "arcsinh": ("mx.arcsinh(x)", "torch.asinh(x)", np.arcsinh, s_mix((2, s_generic), (1, tiny()), (1, uni(-1e6, 1e6)), (1, spec_vals)), 16, None, 0, None, 0),
    "arccosh": ("mx.arccosh(x)", "torch.acosh(x)", np.arccosh, s_mix((2, logpos(0, 100)), (1, near(1, 1e-3)), (1, spec_vals)), 16, xd_generic(np.arccosh), 2, None, 0),
    "arctanh": ("mx.arctanh(x)", "torch.atanh(x)", np.arctanh, s_mix((2, uni(-1, 1)), (1, tiny()), (1, near_one_from_below), (1, spec_vals)), 16, xd_generic(np.arctanh), 2, None, 0),
    "arcsin": ("mx.arcsin(x)", "torch.asin(x)", np.arcsin, s_mix((3, uni(-1, 1)), (1, tiny()), (1, near_one_from_below), (1, spec_vals)), 16, xd_generic(np.arcsin), 2, None, 0),
    "arccos": ("mx.arccos(x)", "torch.acos(x)", np.arccos, s_mix((3, uni(-1, 1)), (1, near_one_from_below), (1, spec_vals)), 16, xd_generic(np.arccos), 2, ONE, 2),
    "softplus": ("nn.softplus(x)", "F.softplus(x)", softplus_ref, s_mix((2, s_generic), (2, uni(-110, 110)), (1, spec_vals)), 32, None, 0, ONE, 8),
    "silu": ("nn.silu(x)", "F.silu(x)", lambda x: x * sp.expit(x), s_mix((2, s_generic), (2, uni(-110, 110)), (1, spec_vals)), 32, None, 0, ABSX, 8),
    "gelu": ("nn.gelu(x)", "F.gelu(x)", gelu_ref, s_mix((2, s_generic), (2, uni(-12, 12)), (1, spec_vals)), 32, xd_erf_arg, 4, ABSX, 8),
    "gelu_tanh": ("nn.gelu_approx(x)", "F.gelu(x, approximate='tanh')", gelu_tanh_ref, s_mix((2, s_generic), (2, uni(-12, 12)), (1, spec_vals)), 32, xd_generic(gelu_tanh_ref), 4, ABSX, 8),
    "mish": ("nn.mish(x)", "F.mish(x)", mish_ref, s_mix((2, s_generic), (2, uni(-30, 30)), (1, spec_vals)), 32, None, 0, ABSX, 8),
    "log_sigmoid": ("nn.log_sigmoid(x)", None, lambda x: -softplus_ref(-x), s_mix((2, s_generic), (2, uni(-110, 110)), (1, spec_vals)), 32, None, 0, ONE, 8),
    "elu": ("nn.elu(x)", "F.elu(x)", elu_ref, s_mix((2, s_generic), (1, tiny()), (1, uni(-20, 5)), (1, spec_vals)), 32, None, 0, ONE, 4),
    "selu": ("nn.selu(x)", "F.selu(x)", None, s_mix((2, s_generic), (1, tiny()), (1, spec_vals)), 32, None, 0, ONE, 8),
    "celu": ("nn.celu(x)", "F.celu(x)", elu_ref, s_mix((2, s_generic), (1, tiny()), (1, spec_vals)), 32, None, 0, ONE, 4),
    "hardswish": ("nn.hardswish(x)", "F.hardswish(x)", hardswish_ref, s_mix((2, s_generic), (1, uni(-4, 4)), (1, spec_vals)), 4, None, 0, ABSX, 2),
    "relu": ("nn.relu(x)", "F.relu(x)", lambda x: np.where(np.isnan(x), np.nan, np.maximum(x, 0)), s_mix((2, s_generic), (1, spec_vals)), 0.5, None, 0, None, 0),
    "relu6": ("nn.relu6(x)", "F.relu6(x)", lambda x: np.where(np.isnan(x), np.nan, np.clip(x, 0, 6)), s_mix((2, s_generic), (1, spec_vals)), 0.5, None, 0, None, 0),
    "hardtanh": ("nn.hard_tanh(x)", "F.hardtanh(x)", lambda x: np.where(np.isnan(x), np.nan, np.clip(x, -1, 1)), s_mix((2, s_generic), (1, spec_vals)), 0.5, None, 0, None, 0),
    "leaky_relu": ("nn.leaky_relu(x)", "F.leaky_relu(x)", lambda x: np.where(x > 0, x, 0.01 * x), s_mix((2, s_generic), (1, spec_vals)), 2, None, 0, None, 0),
    "softshrink": ("nn.softshrink(x)", "F.softshrink(x)", lambda x: np.where(np.isnan(x), np.nan, np.where(np.abs(x) > 0.5, x - np.sign(x) * 0.5, 0.0)), s_mix((2, s_generic), (1, uni(-1, 1)), (1, spec_vals)), 2, None, 0, ONE, 2),
    "hardshrink": ("nn.hard_shrink(x)", "F.hardshrink(x)", lambda x: np.where(np.isnan(x), np.nan, np.where(np.abs(x) > 0.5, x, 0.0)), s_mix((2, s_generic), (1, uni(-1, 1)), (1, spec_vals)), 0.5, None, 0, None, 0),
    "hardsigmoid": (None, "F.hardsigmoid(x)", lambda x: np.where(np.isnan(x), np.nan, np.clip(x / 6 + 0.5, 0, 1)), s_mix((2, s_generic), (1, uni(-4, 4)), (1, spec_vals)), 4, None, 0, ONE, 2),
    "reciprocal": ("mx.reciprocal(x)", "torch.reciprocal(x)", lambda x: 1 / x, s_mix((2, s_generic), (1, spec_vals)), 4, None, 0, None, 0),
}
# exactly-specified unary ops (compare exactly; -0 ignored)
UNARY_EXACT = {
    "abs": ("mx.abs(x)", "torch.abs(x)", np.abs),
    "negative": ("mx.negative(x)", "torch.neg(x)", np.negative),
    "sign": ("mx.sign(x)", "torch.sign(x)", lambda x: np.where(np.isnan(x), np.nan, np.sign(x))),
    "floor": ("mx.floor(x)", "torch.floor(x)", np.floor),
    "ceil": ("mx.ceil(x)", "torch.ceil(x)", np.ceil),
    "round": ("mx.round(x)", "torch.round(x)", np.round),     # half to even in all three
    "trunc": (None, "torch.trunc(x)", np.trunc),
    "square": ("mx.square(x)", "torch.square(x)", None),
}
# elements where the documented formula legitimately overflows in an intermediate
LOOSE = {
    "hardswish": lambda x, c, i: np.abs(np.nan_to_num(x["x"])) * 6 >= D.max_finite(c.dtype) * 0.5,
}
TORCH_CODE_OUT = {"exp", "expm1", "log", "log1p", "log2", "log10", "sigmoid", "tanh", "sinh", "cosh", "erf", "erfinv",
                  "sqrt", "rsqrt", "sin", "cos", "arctan", "arcsinh", "arccosh", "arctanh", "arcsin", "arccos",
                  "reciprocal", "abs", "negative", "sign", "floor", "ceil", "round", "trunc", "square"}


def unary_gen(name, sampler, dtypes, lib):
    def g(ctx: G.Ctx) -> Case:
        d = ctx.choice(dtypes, p=float_p(dtypes))
        shape = ctx.shape(cap=1 << 20) if not ctx.coin(0.15) else (int(ctx.choice(G.BOUNDARY + [65535, 65537, 1 << 20, (1 << 20) + 3])),)
        base_shape, ops = G.layout_for(ctx, shape)
        n = int(np.prod(base_shape))
        v = sampler(ctx, n, d)
        x = D.round_to(v, d).reshape(base_shape)
        return Case(name, lib, d, {"x": x}, views={"x": ops} if ops else {}, tag="unary")
    return g


def _torch_ref_override(name):
    return {"softplus": torch_softplus_ref, "selu": selu_ref}.get(name)


def _mlx_ref_override(name):
    # MLX documents these as compositions (mx.where(|x| > l, ...)); NaN -> 0 by that formula
    return {"selu": selu_ref_mlx,
            "softshrink": lambda x: np.where(np.abs(x) > 0.5, x - np.sign(x) * 0.5, 0.0),
            "hardshrink": lambda x: np.where(np.abs(x) > 0.5, x, 0.0)}.get(name)


def build_unary():
    for name, (mc, tc, ref, smp, k, cond, cc, absS, ca) in UNARY.items():
        for lib, code in (("mlx", mc), ("torch", tc)):
            if code is None:
                continue
            r = (_torch_ref_override(name) if lib == "torch" else _mlx_ref_override(name)) or ref
            rf = (lambda f: (lambda x, p, c: [f(x["x"])]))(r)
            dtypes = D.FLOATS
            code_out = None
            if lib == "torch" and name in TORCH_CODE_OUT:
                code_out = code[:-1] + ", out=out)"
            register(OpSpec(name, lib, "unary", unary_gen(name, smp, dtypes, lib), mkcall(lib, code, code_out), rf,
                            float_check(unary_bound(k, cond, cc, absS, ca), loose_fn=LOOSE.get(name)), code=code, dtypes=dtypes,
                            out_sentinel=code_out is not None, weight=1.0, ref_float64=True))
    for name, (mc, tc, ref) in UNARY_EXACT.items():
        for lib, code in (("mlx", mc), ("torch", tc)):
            if code is None:
                continue
            dtypes = D.FLOATS
            if name == "square":
                rf = lambda x, p, c: [x["x"] * x["x"]]
                chk = float_check(unary_bound(1.0))
            else:
                rf = (lambda f: (lambda x, p, c: [f(x["x"])]))(ref)
                chk = exact_check()
            code_out = code[:-1] + ", out=out)" if lib == "torch" and name in TORCH_CODE_OUT else None
            register(OpSpec(name, lib, "unary_exact", unary_gen(name, s_mix((3, s_generic), (1, uni(-5, 5)), (1, spec_vals)), dtypes, lib),
                            mkcall(lib, code, code_out), rf, chk, code=code, dtypes=dtypes, out_sentinel=code_out is not None,
                            weight=0.3, category="incorrect algorithm", ref_float64=True))


# ----------------------------------------------------------------------------- binary float

def bin_gen(name, sx, sy, lib, dtypes=D.FLOATS):
    def g(ctx: G.Ctx) -> Case:
        d = ctx.choice(dtypes, p=float_p(dtypes))
        shape = ctx.shape(cap=1 << 20)
        # y broadcast variants
        mode = ctx.choice(["same", "same", "bcast", "scalar"])
        if mode == "bcast" and len(shape) >= 1:
            yshape = tuple(s if ctx.coin(0.5) else 1 for s in shape)
        elif mode == "scalar":
            yshape = ()
        else:
            yshape = shape
        xb, xo = G.layout_for(ctx, shape)
        yb, yo = G.layout_for(ctx, yshape) if yshape else ((), [])
        x = D.round_to(sx(ctx, int(np.prod(xb)), d), d).reshape(xb)
        y = D.round_to(sy(ctx, int(np.prod(yb)), d), d).reshape(yb)
        views = {}
        if xo:
            views["x"] = xo
        if yo:
            views["y"] = yo
        return Case(name, lib, d, {"x": x, "y": y}, views=views, tag="binary")
    return g


def pow_bound(x, r, case, i):
    d = case.dtype
    a, b = x["x"], x["y"]
    with np.errstate(all="ignore"):
        la = np.abs(np.log(np.abs(a)))
        c = np.abs(b) * (1 + la)
        c = np.nan_to_num(c, nan=0, posinf=0)
    return (16 + 2 * c) * D.ulp(r, d)


def fmod_bound(x, r, case, i):
    # exact in real arithmetic; allow an ulp of the divisor for the sign-adjusting add
    return 2 * D.ulp(np.abs(x["y"]), case.dtype) + 2 * D.ulp(r, case.dtype)


def py_remainder(a, b):
    with np.errstate(all="ignore"):
        # sign of the divisor (Python semantics); x finite, b infinite of the other sign: r + b = b
        r = np.fmod(a, b)
        adj = (r != 0) & ((r < 0) != (b < 0))
        return np.where(adj, r + b, r)


def floordiv_ref(a, b):
    # finite operands: Python/numpy divmod-consistent floor division; otherwise IEEE floor(a/b)
    with np.errstate(all="ignore"):
        ok = np.isfinite(a) & np.isfinite(b) & (b != 0)
        return np.where(ok, np.floor_divide(a, b), np.floor(a / b))


def floordiv_bound(x, r, case, i):
    return 1.0 + 2 * D.ulp(r, case.dtype)


BIN = {
    # name: (mlx code, torch code, ref(x, y), sx, sy, bound)
    "add": ("mx.add(x, y)", "torch.add(x, y)", lambda a, b: a + b, s_generic, s_generic, lambda x, r, c, i: 1 * D.ulp(r, c.dtype)),
    "subtract": ("mx.subtract(x, y)", "torch.sub(x, y)", lambda a, b: a - b, s_generic, s_generic, lambda x, r, c, i: 1 * D.ulp(r, c.dtype)),
    "multiply": ("mx.multiply(x, y)", "torch.mul(x, y)", lambda a, b: a * b, s_generic, s_generic, lambda x, r, c, i: 1 * D.ulp(r, c.dtype)),
    "divide": ("mx.divide(x, y)", "torch.div(x, y)", lambda a, b: a / b, s_generic, s_generic, lambda x, r, c, i: 4 * D.ulp(r, c.dtype)),
    "power": ("mx.power(x, y)", "torch.pow(x, y)", np.power,
              s_mix((3, logpos(-20, 20)), (1, s_generic), (1, spec_vals)), s_mix((2, uni(-30, 30)), (2, lambda c, n, d: c.rng.integers(-8, 9, n).astype(float)), (1, spec_vals)), pow_bound),
    "remainder": ("mx.remainder(x, y)", "torch.remainder(x, y)", py_remainder,
                  s_mix((2, s_generic), (2, s_mix((1, uni(-1e7, 1e7)), (1, lambda c, n, d: G.float_values(c, n, d, "wide")))), (1, spec_vals)),
                  s_mix((2, s_generic), (1, uni(-10, 10)), (1, spec_vals)), fmod_bound),
    "fmod": (None, "torch.fmod(x, y)", np.fmod,
             s_mix((2, s_generic), (2, uni(-1e7, 1e7)), (1, spec_vals)), s_mix((2, s_generic), (1, uni(-10, 10)), (1, spec_vals)), fmod_bound),
    "floor_divide": ("mx.floor_divide(x, y)", "torch.floor_divide(x, y)", floordiv_ref,
                     s_mix((2, s_generic), (2, uni(-1e3, 1e3)), (1, spec_vals)), s_mix((2, s_generic), (1, uni(-10, 10)), (1, spec_vals)), floordiv_bound),
    "maximum": ("mx.maximum(x, y)", "torch.maximum(x, y)", lambda a, b: np.maximum(a, b), s_mix((3, s_generic), (1, spec_vals)), s_mix((3, s_generic), (1, spec_vals)), lambda x, r, c, i: 0.0 * r),
    "minimum": ("mx.minimum(x, y)", "torch.minimum(x, y)", lambda a, b: np.minimum(a, b), s_mix((3, s_generic), (1, spec_vals)), s_mix((3, s_generic), (1, spec_vals)), lambda x, r, c, i: 0.0 * r),
    "arctan2": ("mx.arctan2(x, y)", "torch.atan2(x, y)", np.arctan2, s_mix((3, s_generic), (1, spec_vals)), s_mix((3, s_generic), (1, spec_vals)), lambda x, r, c, i: 16 * D.ulp(r, c.dtype)),
    "logaddexp": ("mx.logaddexp(x, y)", "torch.logaddexp(x, y)", np.logaddexp, s_mix((2, s_generic), (2, uni(-100, 100)), (1, spec_vals)), s_mix((2, s_generic), (2, uni(-100, 100)), (1, spec_vals)),
                  lambda x, r, c, i: 16 * D.ulp(r, c.dtype) + 4 * D.u(c.dtype) * np.maximum(np.abs(np.nan_to_num(x["x"], posinf=0, neginf=0)), np.abs(np.nan_to_num(x["y"], posinf=0, neginf=0)))),
    "hypot": (None, "torch.hypot(x, y)", np.hypot, s_mix((2, s_generic), (2, lambda c, n, d: G.float_values(c, n, d, "wide")), (1, spec_vals)),
              s_mix((2, s_generic), (2, lambda c, n, d: G.float_values(c, n, d, "wide")), (1, spec_vals)), lambda x, r, c, i: 8 * D.ulp(r, c.dtype)),
}


def build_binary():
    for name, (mc, tc, ref, sx, sy, bnd) in BIN.items():
        for lib, code in (("mlx", mc), ("torch", tc)):
            if code is None:
                continue
            rf = (lambda f: (lambda x, p, c: [f(*np.broadcast_arrays(x["x"], x["y"]))]))(ref)
            code_out = code[:-1] + ", out=out)" if lib == "torch" else None
            exact = name in ("maximum", "minimum")
            register(OpSpec(name, lib, "binary", bin_gen(name, sx, sy, lib), mkcall(lib, code, code_out), rf,
                            exact_check() if exact else float_check(bnd), code=code, dtypes=D.FLOATS,
                            out_sentinel=True if lib == "torch" else False, weight=1.0, ref_float64=True))
    # lerp (torch only; 3 inputs; NaN/inf semantics compared exactly)
    register(OpSpec("lerp", "torch", "binary", _lerp_gen, mkcall("torch", "torch.lerp(x, y, w)", "torch.lerp(x, y, w, out=out)"),
                    lambda x, p, c: [_lerp_ref(x)],
                    float_check(lambda x, r, c, i: 8 * D.ulp(r, c.dtype) + 4 * D.u(c.dtype) * (np.abs(np.nan_to_num(x["x"], posinf=0, neginf=0)) + np.abs(np.nan_to_num(x["y"], posinf=0, neginf=0))),
                                loose_fn=lambda x, c, i: np.broadcast_to(np.abs(np.nan_to_num(x["y"]) - np.nan_to_num(x["x"])) * np.maximum(1, np.abs(np.nan_to_num(x["w"]))) >= D.max_finite(c.dtype) * 0.25,
                                                                         np.broadcast_shapes(x["x"].shape, x["y"].shape, x["w"].shape))),
                    code="torch.lerp(x, y, w)", out_sentinel=True, ref_float64=True,
                    ))
    # nextafter: exact
    for lib, code in (("mlx", None), ("torch", "torch.nextafter(x, y)")):
        if code:
            register(OpSpec("nextafter", lib, "binary", bin_gen("nextafter", s_mix((3, s_generic), (1, spec_vals)), s_mix((3, s_generic), (1, spec_vals)), lib),
                            mkcall(lib, code, "torch.nextafter(x, y, out=out)"), _nextafter_ref, exact_check(signed_zero=False),
                            code=code, out_sentinel=True, weight=0.5, category="incorrect algorithm",
                            ref_float64=True))


def _lerp_gen(ctx):
    c = bin_gen("lerp", s_mix((3, s_generic), (1, spec_vals)), s_mix((3, s_generic), (1, spec_vals)), "torch")(ctx)
    shape = c.logical("x").shape
    w = D.round_to(np.where(ctx.rng.random(int(np.prod(shape))) < 0.8, ctx.rng.uniform(-0.5, 1.5, int(np.prod(shape))),
                            ctx.rng.choice(np.array(G.specials(c.dtype)), int(np.prod(shape)))), c.dtype).reshape(shape)
    c.inputs["w"] = w
    return c


def _lerp_ref(x):
    a, b, w = np.broadcast_arrays(x["x"], x["y"], x["w"])
    # torch semantics: w < 0.5 ? a + w*(b-a) : b - (b-a)*(1-w)
    with np.errstate(all="ignore"):
        return np.where(np.abs(w) < 0.5, a + w * (b - a), b - (b - a) * (1 - w))


def _nextafter_ref(x, p, c):
    a, b = np.broadcast_arrays(x["x"], x["y"])
    d = c.dtype
    if d in ("float32", "float16"):
        t = np.float32 if d == "float32" else np.float16
        return [np.nextafter(a.astype(t), b.astype(t)).astype(np.float64)]
    # bfloat16 by bit manipulation on the upper 16 bits
    a32 = a.astype(np.float32)
    bits = (a32.view(np.uint32) >> 16).astype(np.int64)
    res = a32.copy()
    for i in np.ndindex(a.shape):
        av, bv = float(a[i]), float(b[i])
        if np.isnan(av) or np.isnan(bv):
            res[i] = np.nan
        elif av == bv:
            res[i] = bv
        elif av == 0:
            res[i] = np.float32(np.uint32(1 << 16).view(np.float32)) * (1 if bv > 0 else -1)
        else:
            bb = int(bits[i])
            up = (bv > av) == (av > 0)
            bb = bb + 1 if up else bb - 1
            res[i] = np.uint32((bb & 0xFFFF) << 16).view(np.float32)
    return [res.astype(np.float64)]


# ----------------------------------------------------------------------------- integer

INT_BIN = {
    # name: (mlx code, torch code, exact python ref on ints, y-range kind); torch bitwise_and /
    # bitwise_xor are in ops_torch_extra's shape family (also bool, broadcast operands)
    "int_add": ("mx.add(x, y)", "torch.add(x, y)", lambda a, b: a + b, "any"),
    "int_sub": ("mx.subtract(x, y)", "torch.sub(x, y)", lambda a, b: a - b, "any"),
    "int_mul": ("mx.multiply(x, y)", "torch.mul(x, y)", lambda a, b: a * b, "any"),
    "int_floor_divide": ("mx.floor_divide(x, y)", "torch.floor_divide(x, y)", lambda a, b: a // b, "nonzero"),
    "int_remainder": ("mx.remainder(x, y)", "torch.remainder(x, y)", lambda a, b: a % b, "nonzero"),
    "left_shift": ("mx.left_shift(x, y)", "torch.bitwise_left_shift(x, y)", None, "shift"),
    "right_shift": ("mx.right_shift(x, y)", "torch.bitwise_right_shift(x, y)", None, "shift"),
    "bitwise_and": ("mx.bitwise_and(x, y)", None, lambda a, b: a & b, "any"),
    "bitwise_xor": ("mx.bitwise_xor(x, y)", None, lambda a, b: a ^ b, "any"),
    "int_maximum": ("mx.maximum(x, y)", "torch.maximum(x, y)", lambda a, b: max(a, b), "any"),
}
INT_DT = {"mlx": D.INTS, "torch": ("int8", "int16", "int32", "int64", "uint8")}


def _shift_ref(a, b, bits, signed, left):
    if b >= bits:
        if left:
            return 0
        return -1 if (signed and a < 0) else 0
    return (a << b) if left else (a >> b)


def int_bin_gen(name, kind, lib):
    def g(ctx: G.Ctx) -> Case:
        d = ctx.choice(INT_DT[lib])
        shape = ctx.shape(cap=1 << 18)
        xb, xo = G.layout_for(ctx, shape)
        nb = int(np.prod(xb))
        x = G.int_values(ctx, nb, d).reshape(xb)
        info = np.iinfo(np.dtype(d))
        n = int(np.prod(shape))
        if kind == "shift":
            bits = np.dtype(d).itemsize * 8
            y = ctx.rng.integers(0, bits + 4, n)
            y = np.where(ctx.rng.random(n) < 0.6, ctx.rng.integers(0, bits, n), y).astype(np.dtype(d)).reshape(shape)
        else:
            y = G.int_values(ctx, n, d).reshape(shape)
            if kind == "nonzero":
                y[y == 0] = 3
                if info.min < 0:
                    # avoid INT_MIN // -1 (undefined in C, traps on some CPUs)
                    xl = backends_view(x, xo)
                    bad = (xl == info.min) & (y == -1)
                    y[bad] = 7
        views = {"x": xo} if xo else {}
        return Case(name, lib, d, {"x": x, "y": y}, views=views, tag="int")
    return g


def backends_view(x, ops):
    from .backends import np_view
    return np_view(x, ops)


def int_ref(f, name):
    def r(x, p, c):
        d = c.dtype
        a = x["x"].astype(object)
        b = np.broadcast_to(x["y"], a.shape).astype(object)
        bits = np.dtype(d).itemsize * 8
        signed = np.dtype(d).kind == "i"
        if name in ("left_shift", "right_shift"):
            fn = np.vectorize(lambda u, v: _shift_ref(int(u), int(v), bits, signed, name == "left_shift"), otypes=[object])
        else:
            fn = np.vectorize(lambda u, v: f(int(u), int(v)), otypes=[object])
        e = fn(a, b) if a.size else a
        return [D.int_wrap(e, d)]
    return r


def build_int():
    for name, (mc, tc, f, kind) in INT_BIN.items():
        for lib, code in (("mlx", mc), ("torch", tc)):
            if code is None:
                continue
            register(OpSpec(name, lib, "int", int_bin_gen(name, kind, lib), mkcall(lib, code, code[:-1] + ", out=out)" if lib == "torch" else None),
                            int_ref(f, name), exact_check(), code=code, dtypes=INT_DT[lib], weight=0.6,
                            out_sentinel=lib == "torch", category="incorrect algorithm"))
    # integer unary: abs / negative (wraparound at INT_MIN)
    for name, mc, tc, f in (("int_abs", "mx.abs(x)", "torch.abs(x)", abs), ("int_negative", "mx.negative(x)", "torch.neg(x)", lambda a: -a)):
        for lib, code in (("mlx", mc), ("torch", tc)):
            def gg(ctx, name=name, lib=lib):
                d = ctx.choice([t for t in INT_DT[lib] if np.dtype(t).kind == "i"])
                shape = ctx.shape(cap=1 << 18)
                xb, xo = G.layout_for(ctx, shape)
                return Case(name, lib, d, {"x": G.int_values(ctx, int(np.prod(xb)), d).reshape(xb)}, views={"x": xo} if xo else {})

            def rr(x, p, c, f=f):
                e = np.vectorize(lambda u: f(int(u)), otypes=[object])(x["x"].astype(object)) if x["x"].size else x["x"]
                return [D.int_wrap(e, c.dtype)]
            register(OpSpec(name, lib, "int", gg, mkcall(lib, code), rr, exact_check(), code=code, weight=0.2,
                            category="incorrect algorithm"))


def build():
    build_unary()
    build_binary()
    build_int()
