"""PyTorch backward of clamping activations (hardtanh, relu6) with inputs on the clamp boundaries.

The derivative is undefined at the kinks; PyTorch's CPU and CUDA kernels define it as 0 at
x <= min and x >= max (cpu/Activation.cpp, cuda/ActivationHardtanhKernel.cu), so the input
gradient is exactly `g` strictly inside (min, max) and exactly 0 elsewhere. Reference: that
rule in NumPy; comparison exact. Inputs mix exact boundary values (min, max, +-0) with values
inside and outside the range.
"""
from __future__ import annotations

import numpy as np

from . import dtypes as D
from . import gen as G
from .core import Case, OpSpec
from .opbase import exact_check, mkcall, register

DTYPES = ("float32", "float16", "bfloat16")


def _gen(name):
    def g(ctx: G.Ctx) -> Case:
        d = ctx.choice(DTYPES)
        shape = ctx.shape(int(ctx.choice([1, 2, 3])), pool=G.MED, cap=1 << 18)
        lo, hi = (0.0, 6.0) if name == "grad_relu6" else ctx.choice([(-1.0, 1.0), (-2.5, 3.0), (0.0, 0.5)])
        n = int(np.prod(shape))
        pool = np.array([lo, hi, 0.0, -0.0, (lo + hi) / 2, lo - 1.0, hi + 1.0, lo + 0.25, hi - 0.25])
        x = np.where(ctx.rng.random(n) < ctx.choice([0.3, 0.6]), ctx.rng.choice(pool, n),
                     ctx.rng.uniform(lo - 2, hi + 2, n))
        bshape, ops = G.layout_for(ctx, shape)
        # only the shape of this draw is used (kept so that seeds reproduce their cases)
        G.values(ctx, bshape, d, dist="uniform", lo=lo - 2, hi=hi + 2, p_special=0.0)
        # boundary-heavy values in the base buffer (views keep a subset of them)
        ins = {"x": D.round_to(np.resize(x, bshape), d)}
        ins["g"], gops = G.make_input(ctx, shape, d, dist="normal", p_special=0.0)
        return Case(name, "torch", d, ins, {}, {"x": ops, "g": gops}, {"lo": lo, "hi": hi})
    return g


def _ref(x, p, case):
    xv, gv = x["x"], x["g"]
    inside = (xv > p["lo"]) & (xv < p["hi"])
    return [np.where(inside, gv, 0.0)]


CODE = {
    "grad_hardtanh": "torch.autograd.grad(F.hardtanh((xg := x.detach().requires_grad_()), p['lo'], p['hi']), xg, g)[0]",
    "grad_relu6": "torch.autograd.grad(F.relu6((xg := x.detach().requires_grad_())), xg, g)[0]",
}


def build():
    for name, code in CODE.items():
        register(OpSpec(name, "torch", "grad_act", _gen(name), mkcall("torch", code), _ref, exact_check(),
                        code=code, dtypes=DTYPES, weight=0.3, category="incorrect algorithm",
                        note="gradient at the clamp boundaries is 0 (CPU / CUDA convention)"))
