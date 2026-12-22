"""PyTorch Inductor on MPS (`torch.compile`): workloads that make Inductor generate many Metal
kernel shapes (reductions incl. Welford, argmax/argmin, scans, fused pointwise chains,
broadcast/strided inputs, index ops) and check every compiled result against a float64 CPU
reference (and against eager MPS, to tell Inductor problems from shared MPS behaviour).

Run one chunk in this process (this is what the driver records):

    python -m airlean.targets.inductor --chunk 0 --nchunks 8 --out func.jsonl [--list]

Every case writes one JSON line: {"case", "status": ok|mismatch|error|skip, ...}. A mismatch is
a *candidate* only: it still has to pass the checks of docs/findings.md.

Families (kind=...): red, pw, int, idx, misc, dyn (generic op coverage); flex (FlexAttention
template); edge (single-semantics probes); argtie (first-occurrence index of arg reductions over
> 1024 elements, static vs dynamic); flexmod (score_mod / mask_mod with dtype conversions and
add/sub alpha); flexbf16 (bfloat16 FlexAttention over head dims). argtie, flexmod and flexbf16
are value checks: their bugs are not visible to the sanitizers (see the AIRLean-bugs notes named in
each run_* docstring). FlexAttention eager calls are higher-order ops; run flex* families
standalone (--functional-only) when the recorder interferes with them.
"""
from __future__ import annotations

import math

from .common import case_seed, list_cases, parser, run_chunk, select

# Reduction sizes around the simdgroup (32) / max threadgroup (1024) boundaries; Inductor uses
# a serial loop below 32, one threadgroup up to 1024 and a multistage loop above.
SIZES = [1, 2, 3, 7, 8, 17, 31, 32, 33, 63, 64, 65, 127, 129, 255, 256, 257, 511, 513,
         1023, 1024, 1025, 1027, 2047, 2049, 4097]
SIZES_S = [1, 3, 31, 32, 33, 65, 129, 257, 1023, 1024, 1025, 2049]
PW_SIZES = [1, 7, 33, 1025, 4097]
ROWS = 3

FLOATS = ("float32", "float16", "bfloat16")
INTS = ("int32", "int64")


# ----------------------------------------------------------------------------- op registry
def _red_ops(torch):
    F = torch.nn.functional
    return {
        "sum": lambda x: x.sum(-1),
        "mean": lambda x: x.mean(-1),
        "amax": lambda x: x.amax(-1),
        "amin": lambda x: x.amin(-1),
        "prod": lambda x: x.prod(-1),
        "var0": lambda x: x.var(-1, correction=0),
        "var1": lambda x: x.var(-1),
        "std1": lambda x: x.std(-1),
        "var_mean": lambda x: torch.var_mean(x, -1),
        "softmax": lambda x: x.softmax(-1),
        "log_softmax": lambda x: x.log_softmax(-1),
        "logsumexp": lambda x: x.logsumexp(-1),
        "layer_norm": lambda x: F.layer_norm(x, (x.shape[-1],), eps=1e-5),
        "rms_norm": lambda x: x * torch.rsqrt((x * x).mean(-1, keepdim=True) + 1e-6),
        "center": lambda x: x - x.mean(-1, keepdim=True),
        "argmax": lambda x: x.argmax(-1),
        "argmin": lambda x: x.argmin(-1),
        "max_dim": lambda x: torch.max(x, -1),
        "cumsum": lambda x: x.cumsum(-1),
        "cumprod": lambda x: x.cumprod(-1),
        "logcumsumexp": lambda x: x.logcumsumexp(-1),
        "norm2": lambda x: torch.linalg.vector_norm(x, 2, -1),
        "sumsq_fused": lambda x: (x * x + 1).sum(-1),
        "any": lambda x: (x > 0).any(-1),
        "all": lambda x: (x > -1).all(-1),
        "count": lambda x: (x > 0).sum(-1),
        "sum_mean2": lambda x: x.sum(-1) + x.mean(-1) * x.amax(-1),
    }


def _pw_ops(torch):
    F = torch.nn.functional
    return {
        # (fn, arity, value-kind)
        "gelu_mul": (lambda x, y: F.gelu(x) * y + torch.sigmoid(x), 2, "n"),
        "gelu_tanh": (lambda x, y: F.gelu(x, approximate="tanh") - y, 2, "n"),
        "silu_add": (lambda x, y: F.silu(x) + y.exp(), 2, "n"),
        "where_exp_log1p": (lambda x, y: torch.where(x > 0, x.exp(), y.abs().log1p()), 2, "n"),
        "erf_chain": (lambda x, y: torch.erf(x) * torch.erfc(y) + torch.special.erfinv(x.tanh() * 0.99), 2, "n"),
        "pow_abs": (lambda x, y: x.abs().pow(y) + x.pow(3), 2, "n"),
        "atan2_hypot": (lambda x, y: torch.atan2(x, y) + torch.hypot(x, y), 2, "n"),
        "remainder": (lambda x, y: torch.remainder(x * 7, y), 2, "n"),
        "fmod": (lambda x, y: torch.fmod(x * 7, y), 2, "n"),
        "floor_divide": (lambda x, y: torch.floor_divide(x * 7, y), 2, "n"),
        "round_trunc": (lambda x, y: torch.round(x * 4) + torch.trunc(y * 3) + torch.ceil(x) - torch.floor(y), 2, "n"),
        "sigmoid_tanh": (lambda x: torch.sigmoid(x) * torch.tanh(x * 3), 1, "n"),
        "clamp_sqrt": (lambda x: x.clamp(min=0.1, max=2.0).sqrt() + x.abs().sqrt(), 1, "n"),
        "expm1_log1p": (lambda x: torch.expm1(x) + torch.log1p(x.abs()), 1, "n"),
        "sin_cos_large": (lambda x: torch.sin(x) + torch.cos(x) * 2, 1, "big"),
        "tan_large": (lambda x: torch.tan(x), 1, "mid"),
        "exp_log_wide": (lambda x: torch.exp(x) + torch.log(x.abs() + 1e-30), 1, "wide"),
        "exp2_log2": (lambda x: torch.exp2(x) + torch.log2(x.abs() + 1e-3) + torch.log10(x.abs() + 1), 1, "n"),
        "rsqrt_recip": (lambda x: torch.rsqrt(x.abs() + 1e-3) + torch.reciprocal(x + 10), 1, "n"),
        "sinh_cosh_asinh": (lambda x: torch.sinh(x) + torch.cosh(x) + torch.asinh(x) + torch.atanh(x.tanh() * 0.9), 1, "n"),
        "acos_asin_atan": (lambda x: torch.acos(x.tanh()) + torch.asin(x.tanh() * 0.5) + torch.atan(x * 10), 1, "n"),
        "lerp": (lambda x, y: torch.lerp(x, y, 0.3), 2, "n"),
        "nan_to_num": (lambda x: torch.nan_to_num(torch.log(x), nan=0.0, posinf=1.0, neginf=-1.0), 1, "n"),
        "sign_copysign": (lambda x, y: torch.sign(x) + torch.copysign(x, y) + torch.signbit(y).float(), 2, "n"),
        "isfinite_mix": (lambda x: torch.where(torch.isfinite(1 / x), x, 0.0) + torch.isnan(x.log()).float(), 1, "n"),
        "logaddexp": (lambda x, y: torch.logaddexp(x * 30, y * 30), 2, "n"),
        "sinc_xlogy": (lambda x, y: torch.special.sinc(x) + torch.special.xlogy(x.abs(), y.abs()), 2, "n"),
        "lgamma_digamma": (lambda x: torch.lgamma(x.abs() + 0.1) + torch.digamma(x.abs() + 0.5), 1, "n"),
        "i0_i1": (lambda x: torch.special.i0(x) + torch.special.i1e(x), 1, "n"),
        "softplus_mish": (lambda x: F.softplus(x) + F.mish(x) + F.elu(x) + F.leaky_relu(x, 0.1), 1, "n"),
        "to_half_overflow": (lambda x: (x * 1e5).half().float(), 1, "n"),
        "to_bf16": (lambda x: (x * 1e3).bfloat16().float(), 1, "n"),
    }


def _int_ops(torch):
    return {
        "int_floordiv": (lambda a, b: a // b, 2),
        "int_remainder": (lambda a, b: a % b, 2),
        "int_fmod": (lambda a, b: torch.fmod(a, b), 2),
        "int_truediv": (lambda a, b: a / b, 2),
        "int_shift": (lambda a, b: (a << (b.abs() % 8)) + (a >> (b.abs() % 8)), 2),
        "int_bitwise": (lambda a, b: (a & b) | (a ^ ~b), 2),
        "int_abs_neg": (lambda a, b: a.abs() - (-b) + a.sign(), 2),
        "int_minmax": (lambda a, b: torch.maximum(a, b) * 2 - torch.minimum(a, b) + a.clamp(-5, 5), 2),
        "int_pow": (lambda a, b: a.pow(2) + (b % 3).abs().pow(3), 2),
        "int_mixed_float": (lambda a, b: (a.float() * 0.5 + b).round().long() if a.dtype == torch.int64 else (a.float() * 0.5 + b).round().int(), 2),
    }


def _idx_ops(torch):
    return {
        "gather": lambda x, i: torch.gather(x, 1, i % x.shape[1]),
        "index_neg": lambda x, i: x[:, -(i[0] % x.shape[1]) - 1],
        "index_select": lambda x, i: torch.index_select(x, 1, i[0] % x.shape[1]) * 2,
        "scatter_add_dup": lambda x, i: torch.zeros_like(x).scatter_add(1, i % x.shape[1], x),
        "index_put_acc": lambda x, i: torch.zeros(x.shape[1], dtype=x.dtype, device=x.device).index_put((i[0] % x.shape[1],), x[0], accumulate=True),
        "embedding": lambda x, i: torch.nn.functional.embedding(i % x.shape[0], x),
        "take_along": lambda x, i: torch.take_along_dim(x, i % x.shape[1], 1) + 1,
        "flip_roll": lambda x, i: x.flip(-1) + x.roll(5, -1),
        "pad_cat": lambda x, i: torch.cat([torch.nn.functional.pad(x, (3, 2), value=-1.0), x[:, :1]], -1),
        "scatter_reduce_amax": lambda x, i: torch.full_like(x, -1e4).scatter_reduce(1, i % x.shape[1], x, "amax", include_self=True),
    }


# ----------------------------------------------------------------------------- case list
def cases():
    """Deterministic list of (case_id, spec dict)."""
    out = []

    def add(**spec):
        cid = "/".join(f"{k}={spec[k]}" for k in sorted(spec))
        out.append((cid, spec))

    red_f32 = list(_red_ops_names())
    for op in red_f32:
        for n in SIZES:
            add(kind="red", op=op, dtype="float32", n=n, layout="c")
    core = ["sum", "mean", "amax", "var1", "var_mean", "softmax", "layer_norm", "argmax",
            "argmin", "max_dim", "cumsum", "logsumexp", "any"]
    for op in core:
        for n in SIZES_S:
            for layout in ("t", "s", "full"):
                if layout == "full" and op in ("softmax", "layer_norm", "cumsum", "max_dim", "argmin"):
                    continue
                add(kind="red", op=op, dtype="float32", n=n, layout=layout)
    lowp = ["sum", "mean", "amax", "amin", "var1", "var_mean", "std1", "softmax", "log_softmax",
            "layer_norm", "rms_norm", "argmax", "argmin", "cumsum", "logsumexp", "norm2"]
    for dt in ("float16", "bfloat16"):
        for op in lowp:
            for n in SIZES_S:
                add(kind="red", op=op, dtype=dt, n=n, layout="c")
        for op in ("sum", "var1", "argmax", "softmax", "layer_norm"):
            for n in SIZES_S:
                add(kind="red", op=op, dtype=dt, n=n, layout="t")
    int_red = ["sum", "prod", "amax", "amin", "argmax", "argmin", "max_dim", "cumsum", "count",
               "any", "all"]
    for dt in INTS:
        for op in int_red:
            for n in SIZES:
                add(kind="red", op=op, dtype=dt, n=n, layout="c")
        for op in ("sum", "amax", "argmax"):
            for n in SIZES_S:
                for layout in ("t", "full"):
                    add(kind="red", op=op, dtype=dt, n=n, layout=layout)
    for dt in ("int8", "uint8", "int16", "bool"):
        for op in ("sum", "amax", "any", "all", "argmax"):
            if dt == "bool" and op in ("argmax",):
                continue
            for n in SIZES_S:
                add(kind="red", op=op, dtype=dt, n=n, layout="c")
    for op in _pw_ops_names():
        for dt in FLOATS:
            for n in PW_SIZES:
                for bc in ("row", "col", "same"):
                    if dt != "float32" and bc != "row":
                        continue
                    add(kind="pw", op=op, dtype=dt, n=n, bcast=bc)
    for op in _int_ops_names():
        for dt in ("int32", "int64", "int16", "int8", "uint8"):
            for n in PW_SIZES:
                if dt == "uint8" and op in ("int_abs_neg",):
                    continue
                add(kind="int", op=op, dtype=dt, n=n)
    for op in _idx_ops_names():
        for dt in ("float32", "float16"):
            for n in (7, 33, 1025):
                add(kind="idx", op=op, dtype=dt, n=n)
    for op in MISC:
        for dyn in (False, True):
            add(kind="misc", op=op, dtype="float32", n=int(dyn))
    # FlexAttention: MPS lowers it to its own Metal template (metal_flex_attention_template.py)
    for op in FLEX:
        for dt in ("float32", "float16"):
            if dt == "float16" and op not in ("causal", "gqa_causal", "relbias_neg"):
                continue
            add(kind="flex", op=op, dtype=dt, n=0)
    for op in EDGE:
        add(kind="edge", op=op, dtype="mixed", n=0)
    # first-occurrence semantics of arg reductions over > 1024 elements, static and dynamic
    for op in ARGTIE:
        for dt in ("float32", "float16", "int8"):
            if dt == "int8" and op in ("nan_argmax", "nan_argmin"):
                continue
            for dyn in (False, True):
                add(kind="argtie", op=op, dtype=dt, n=int(dyn))
    # FlexAttention score_mod / mask_mod with conversions and alpha (template FX translation)
    for op in FLEXMOD:
        for dt in ("float32", "float16"):
            add(kind="flexmod", op=op, dtype=dt, n=0)
    # FlexAttention bfloat16 over head dims (output store of the template)
    for d in FLEXBF16_D:
        for causal in (False, True):
            add(kind="flexbf16", op="causal" if causal else "plain", dtype="bfloat16", n=d)
    # dynamic shapes: one compiled function reused over several sizes -> symbolic kernels
    for op in ("sum", "var_mean", "softmax", "layer_norm", "argmax", "amax", "logsumexp",
               "rms_norm", "cumsum", "max_dim"):
        for dt in ("float32", "int64", "float16"):
            if dt == "int64" and op in ("var_mean", "softmax", "layer_norm", "logsumexp", "rms_norm"):
                continue
            add(kind="dyn", op=op, dtype=dt, n=0)
    # random elementwise fused DAGs (correctly rounded / exact ops only)
    for dt in FLOATS:
        for dag_id in range(8):
            add(kind="dag", op=f"dag{dag_id}", dtype=dt, n=dag_id % 2)
    return out


def _red_ops_names():
    return ["sum", "mean", "amax", "amin", "prod", "var0", "var1", "std1", "var_mean", "softmax",
            "log_softmax", "logsumexp", "layer_norm", "rms_norm", "center", "argmax", "argmin",
            "max_dim", "cumsum", "cumprod", "logcumsumexp", "norm2", "sumsq_fused", "any",
            "all", "count", "sum_mean2"]


def _pw_ops_names():
    return ["gelu_mul", "gelu_tanh", "silu_add", "where_exp_log1p", "erf_chain", "pow_abs",
            "atan2_hypot", "remainder", "fmod", "floor_divide", "round_trunc", "sigmoid_tanh",
            "clamp_sqrt", "expm1_log1p", "sin_cos_large", "tan_large", "exp_log_wide",
            "exp2_log2", "rsqrt_recip", "sinh_cosh_asinh", "acos_asin_atan", "lerp",
            "nan_to_num", "sign_copysign", "isfinite_mix", "logaddexp", "sinc_xlogy",
            "lgamma_digamma", "i0_i1", "softplus_mish", "to_half_overflow", "to_bf16"]


def _int_ops_names():
    return ["int_floordiv", "int_remainder", "int_fmod", "int_truediv", "int_shift",
            "int_bitwise", "int_abs_neg", "int_minmax", "int_pow", "int_mixed_float"]


def _idx_ops_names():
    return ["gather", "index_neg", "index_select", "scatter_add_dup", "index_put_acc",
            "embedding", "take_along", "flip_roll", "pad_cat", "scatter_reduce_amax"]


# ----------------------------------------------------------------------------- inputs
def _dt(torch, name):
    return getattr(torch, name)


def _red_input(torch, g, op, dtype, n, layout):
    dt = _dt(torch, dtype)
    shape = (ROWS, n)
    if dtype == "bool":
        base = torch.rand(shape, generator=g) > 0.5
    elif dtype in ("float32", "float16", "bfloat16"):
        if op in ("prod", "cumprod"):
            base = torch.exp(torch.randn(shape, generator=g, dtype=torch.float64) * (1.0 / math.sqrt(max(n, 1))))
        else:
            base = torch.randn(shape, generator=g, dtype=torch.float64) * 3 + 1
        base = base.to(dt)
    else:
        info = torch.iinfo(dt)
        if op in ("prod",):
            base = torch.randint(0, 2, shape, generator=g) * 2 - 1
            base[:, :: max(1, n // 3)] = 2 if dtype in ("int32", "int64") else 1
            base = base.to(dt)
        elif dtype == "int64" and op not in ("cumsum",):
            # values above 2^32 exercise 64-bit SIMD reductions (pytorch#207536)
            base = torch.randint(-(1 << 40), 1 << 40, shape, generator=g, dtype=torch.int64)
        elif dtype == "int64":
            base = torch.randint(-(1 << 33), 1 << 33, shape, generator=g, dtype=torch.int64)
        else:
            lo = max(info.min, -100)
            hi = min(info.max, 100)
            base = torch.randint(lo, hi + 1, shape, generator=g, dtype=torch.int64).to(dt)
    if layout == "t":
        t = torch.empty((n, ROWS), dtype=base.dtype)
        t.copy_(base.t())
        return ("t", t)
    if layout == "s":
        w = torch.zeros((ROWS, 2 * n), dtype=base.dtype)
        w[:, ::2] = base
        return ("s", w)
    return (layout, base.contiguous())


def _view(t, layout):
    if layout == "t":
        return t.t()
    if layout == "s":
        return t[:, ::2]
    return t


def _float_vals(torch, g, kind, shape):
    if kind == "big":
        return torch.randn(shape, generator=g, dtype=torch.float64) * 1e4
    if kind in ("mid", "wide"):
        return torch.randn(shape, generator=g, dtype=torch.float64) * 30
    return torch.randn(shape, generator=g, dtype=torch.float64) * 2


# ----------------------------------------------------------------------------- comparison
EPS = {"float32": 2.0 ** -23, "float16": 2.0 ** -10, "bfloat16": 2.0 ** -7, "float64": 2.0 ** -52}


def _flat(o):
    if isinstance(o, (tuple, list)):
        r = []
        for e in o:
            r += _flat(e)
        return r
    if hasattr(o, "values") and hasattr(o, "indices") and not hasattr(o, "shape"):
        return [o.values, o.indices]
    return [o]


def _compare(torch, got, ref, *, tol_abs, tol_rel, exact=False):
    """Return (worst ratio of |got-ref| to tolerance, special mismatch count, detail)."""
    got = got.detach().cpu()
    ref = ref.detach().cpu()
    if got.shape != ref.shape:
        return math.inf, 0, f"shape {tuple(got.shape)} vs {tuple(ref.shape)}"
    if got.numel() == 0:
        return 0.0, 0, ""
    if not got.is_floating_point() and not ref.is_floating_point():
        bad = (got.to(torch.int64) != ref.to(torch.int64)) if got.dtype != torch.bool else (got != ref)
        nb = int(bad.sum())
        if nb:
            i = int(bad.flatten().nonzero()[0])
            return math.inf, nb, f"{nb} differ; first flat {i}: got {got.flatten()[i].item()} ref {ref.flatten()[i].item()}"
        return 0.0, 0, ""
    g = got.to(torch.float64)
    r = ref.to(torch.float64)
    gn, rn = torch.isnan(g), torch.isnan(r)
    gi, ri = torch.isinf(g), torch.isinf(r)
    special = (gn != rn) | ((gi | ri) & ~(gn | rn) & (g != r))
    ns = int(special.sum())
    fin = ~(gn | rn | gi | ri)
    if fin.any():
        if exact:
            bad = g[fin] != r[fin]
            nb = int(bad.sum())
            if nb:
                j = int(bad.nonzero()[0])
                ratio = math.inf
                det = f"{nb} differ; first finite #{j}: got {g[fin][j].item():.9g} ref {r[fin][j].item():.9g}"
            else:
                ratio, det = 0.0, ""
        else:
            err = (g[fin] - r[fin]).abs()
            tol = tol_abs + tol_rel * r[fin].abs()
            ratio = (err / tol).max().item()
            j = int((err / tol).argmax())
            det = f"max err/tol {ratio:.3g} at finite #{j}: got {g[fin][j].item():.9g} ref {r[fin][j].item():.9g}"
    else:
        ratio, det = 0.0, ""
    if ns:
        i = int(special.flatten().nonzero()[0])
        det = f"{ns} special-value mismatches; first flat {i}: got {g.flatten()[i].item()} ref {r.flatten()[i].item()}; " + det
    return ratio, ns, det


# ----------------------------------------------------------------------------- runners
def _reference(torch, fn, inputs):
    def up(t):
        if t.is_floating_point():
            return t.to(torch.float64)
        return t
    return fn(*[up(t) for t in inputs])


def _tolerances(spec, x_list):
    """Tolerances that hold for any summation order and float32 accumulation."""
    import torch
    dtype = spec["dtype"]
    n = max(spec.get("n", 1), 1)
    op = spec["op"]
    if op == "int_truediv":
        return 1e-30, 32 * EPS["float32"], False
    if dtype not in EPS:
        return 0.0, 0.0, True
    eps_out = EPS[dtype]
    eps_acc = EPS["float32"]
    amax = max((float(x.abs().to(torch.float64).max()) if x.numel() and x.is_floating_point() else 1.0)
               for x in x_list) if x_list else 1.0
    if spec["kind"] == "red":
        nn = n * (ROWS if spec.get("layout") == "full" else 1)
        if op in ("argmax", "argmin", "any", "all", "count"):
            return 0.0, 0.0, True
        if op in ("var0", "var1", "std1", "var_mean", "layer_norm", "rms_norm", "norm2", "sumsq_fused"):
            a = 4 * eps_acc * nn * (amax ** 2 + 1) + 4 * eps_out * (amax ** 2 + 1)
            return a, 8 * eps_out, False
        if op in ("prod", "cumprod"):
            return 0.0, 8 * eps_out + 4 * eps_acc * nn, False
        if op in ("softmax", "log_softmax", "logsumexp", "logcumsumexp"):
            return 4 * eps_acc * nn * (amax + 1) + 4 * eps_out, 8 * eps_out, False
        return 4 * eps_acc * nn * (amax + 1) + 4 * eps_out * (amax + 1), 8 * eps_out, False
    if spec["kind"] in ("pw", "idx"):
        # math functions: a few ulp of the output; float16/bfloat16 inputs are exact in fp32
        return 1e-30, 32 * eps_out if dtype == "float32" else 4 * eps_out, False
    return 0.0, 0.0, True


def _sync(torch, dev: str) -> None:
    if dev == "mps":
        torch.mps.synchronize()


def _compile(torch, fn, dev: str, **kw):
    return fn if dev == "cpu" else torch.compile(fn, **kw)


def run_case(torch, cid, spec, seed, device: str = "mps"):
    g = torch.Generator().manual_seed(seed)
    kind, op, dtype = spec["kind"], spec["op"], spec["dtype"]
    dev = device
    res = {"case": cid}
    if kind == "dag":
        from ..fuzz.fused_dag import generate_dag, run_torch_dag
        dag = generate_dag(seed, exact_int=bool(spec.get("n")))
        return {"case": cid, **run_torch_dag(dag, dtype=dtype, device=dev)}
    if kind == "red":
        fn = _red_ops(torch)[op]
        layout, x = _red_input(torch, g, op, dtype, spec["n"], spec["layout"])
        if layout == "full":
            fn0 = fn
            fn = lambda t, fn0=fn0: fn0(t.reshape(1, -1))  # noqa: E731
        xm = x.to(dev)
        _sync(torch, dev)
        cfn = _compile(torch, lambda t, fn=fn, layout=layout: fn(_view(t, layout)), dev,
                       dynamic=False, fullgraph=False)
        got = cfn(xm)
        _sync(torch, dev)
        eager = fn(_view(xm, layout))
        ref = _reference(torch, lambda t: fn(_view(t, layout)), [x])
        inputs = [_view(x, layout)]
    elif kind == "dyn":
        fn = _red_ops(torch)[op]
        cfn = _compile(torch, fn, dev, dynamic=True)
        worst = []
        for n in (5, 33, 257, 1025, 3000):
            _, x = _red_input(torch, g, op, dtype, n, "c")
            xm = x.to(dev)
            _sync(torch, dev)
            got = cfn(xm)
            _sync(torch, dev)
            eager = fn(xm)
            ref = _reference(torch, fn, [x])
            sub = dict(spec, n=n, kind="red", layout="c")
            r = _judge(torch, sub, got, eager, ref, [x])
            r["n"] = n
            worst.append(r)
        bad = [r for r in worst if r["status"] != "ok"]
        res.update(bad[0] if bad else worst[-1])
        res["case"] = cid
        return res
    elif kind == "pw":
        fn, arity, vk = _pw_ops(torch)[op]
        dt = _dt(torch, dtype)
        n = spec["n"]
        x = _float_vals(torch, g, vk, (ROWS, n)).to(dt)
        bc = spec["bcast"]
        yshape = {"row": (n,), "col": (ROWS, 1), "same": (ROWS, n)}[bc]
        y = (_float_vals(torch, g, "n", yshape) + 0.5).to(dt)
        if op in ("remainder", "fmod", "floor_divide"):
            y = torch.where(y.abs() < 0.1, torch.full_like(y, 0.75), y)
        inputs = [x, y][:arity]
        if bc == "same" and arity == 2:
            # non-contiguous second operand
            yy = torch.zeros((n, ROWS), dtype=dt)
            yy.copy_(y.t())
            ms = [x.to(dev), yy.to(dev).t()]
            inputs = [x, yy.t()]
        else:
            ms = [t.to(dev) for t in inputs]
        _sync(torch, dev)
        cfn = _compile(torch, fn, dev, dynamic=False)
        got = cfn(*ms)
        _sync(torch, dev)
        eager = fn(*ms)
        ref = _reference(torch, fn, inputs)
    elif kind == "int":
        fn, arity = _int_ops(torch)[op]
        dt = _dt(torch, dtype)
        info = torch.iinfo(dt)
        n = spec["n"]
        lo, hi = max(info.min, -1000), min(info.max, 1000)
        if dtype == "int64":
            lo, hi = -(1 << 40), 1 << 40
        a = torch.randint(lo, hi, (ROWS, n), generator=g, dtype=torch.int64).to(dt)
        b = torch.randint(lo, hi, (n,), generator=g, dtype=torch.int64).to(dt)
        b = torch.where(b == 0, torch.ones_like(b), b)
        if op == "int_pow":
            a = (a % 50).to(dt)
        inputs = [a, b]
        ms = [t.to(dev) for t in inputs]
        _sync(torch, dev)
        cfn = _compile(torch, fn, dev, dynamic=False)
        got = cfn(*ms)
        _sync(torch, dev)
        eager = fn(*ms)
        ref = fn(*inputs)  # same dtype on CPU: exact integer semantics (wrap-around included)
    elif kind == "idx":
        fn = _idx_ops(torch)[op]
        dt = _dt(torch, dtype)
        n = spec["n"]
        x = (torch.randn((ROWS, n), generator=g, dtype=torch.float64)).to(dt)
        i = torch.randint(-3 * n, 3 * n, (ROWS, n), generator=g)
        if op in ("gather", "take_along", "scatter_add_dup", "scatter_reduce_amax"):
            i = i % n
        inputs = [x, i]
        ms = [t.to(dev) for t in inputs]
        _sync(torch, dev)
        cfn = _compile(torch, fn, dev, dynamic=False)
        got = cfn(*ms)
        _sync(torch, dev)
        eager = fn(*ms)
        ref = _reference(torch, fn, inputs)
    elif kind == "misc":
        return {**res, **run_misc(torch, spec, g, dev)}
    elif kind == "flex":
        return {**res, **run_flex(torch, spec, g, dev)}
    elif kind == "edge":
        return {**res, **run_edge(torch, spec, g, dev)}
    elif kind == "argtie":
        return {**res, **run_argtie(torch, spec, g, dev)}
    elif kind == "flexmod":
        return {**res, **run_flexmod(torch, spec, g, dev)}
    elif kind == "flexbf16":
        return {**res, **run_flexbf16(torch, spec, g, dev)}
    else:
        raise ValueError(kind)
    res.update(_judge(torch, spec, got, eager, ref, inputs))
    return res


MISC = ["bn_train", "bn_train_big", "const_sum_big", "const_sum_big_int", "complex_prod",
        "int64_cumsum_big", "welford_chain", "softmax_bwd", "layer_norm_bwd", "sum_dim0_wide",
        "mean_dims_3d", "amax_nan"]


def run_misc(torch, spec, g, dev: str = "mps"):
    """Hand-written cases (several outputs, in-place buffers, autograd). Returns a result dict."""
    op, dyn = spec["op"], bool(spec["n"])
    F = torch.nn.functional
    outs = []  # (name, compiled, reference float64/CPU, tolerance abs, rel)

    def comp(fn):
        return _compile(torch, fn, dev, dynamic=dyn)
    if op in ("bn_train", "bn_train_big"):
        shape = (4, 64, 7, 7) if op == "bn_train" else (16, 512, 14, 14)
        x = torch.randn(shape, generator=g) + 1
        C = shape[1]
        rm, rv = torch.zeros(C), torch.ones(C)
        rm_m, rv_m = rm.to(dev), rv.to(dev)
        xm = x.to(dev)
        _sync(torch, dev)
        y = comp(lambda a, m, v: F.batch_norm(a, m, v, training=True, momentum=0.1))(xm, rm_m, rv_m)
        _sync(torch, dev)
        rm64, rv64 = rm.double(), rv.double()
        y64 = F.batch_norm(x.double(), rm64, rv64, training=True, momentum=0.1)
        n = x.numel() // C
        outs += [("y", y, y64, 1e-4 * math.sqrt(n), 1e-4), ("running_mean", rm_m, rm64, 1e-5, 1e-4),
                 ("running_var", rv_m, rv64, 1e-5, 1e-4)]
    elif op in ("const_sum_big", "const_sum_big_int"):
        dt = torch.float32 if op == "const_sum_big" else torch.int64
        x = torch.randn(4000, generator=g).to(dt)
        f = comp(lambda a: torch.ones_like(a).sum() + a.sum())
        got = f(x.to(dev))
        outs.append(("sum", got, torch.ones_like(x).sum().double() + x.double().sum(), 1e-2, 1e-5))
    elif op == "complex_prod":
        for n in (5, 33, 100):
            x = torch.complex(torch.randn(3, n, generator=g), torch.randn(3, n, generator=g)) * 0.3 + 1
            got = comp(lambda a: a.prod(-1))(x.to(dev))
            ref = x.to(torch.complex128).prod(-1)
            outs.append((f"prod{n}", torch.view_as_real(got), torch.view_as_real(ref), 1e-4, 1e-4))
    elif op == "int64_cumsum_big":
        x = torch.randint(-(1 << 40), 1 << 40, (3, 3000), generator=g)
        got = comp(lambda a: a.cumsum(-1))(x.to(dev))
        outs.append(("cumsum", got, x.cumsum(-1), 0, 0))
    elif op == "welford_chain":
        x = torch.randn(5, 37, 129, generator=g) * 4 + 2
        f = comp(lambda a: (a - a.mean((1, 2), keepdim=True)) / (a.var((1, 2), keepdim=True) + 1e-5).sqrt())
        got = f(x.to(dev))
        x64 = x.double()
        outs.append(("norm", got, (x64 - x64.mean((1, 2), keepdim=True)) / (x64.var((1, 2), keepdim=True) + 1e-5).sqrt(), 1e-3, 1e-4))
    elif op in ("softmax_bwd", "layer_norm_bwd"):
        x = torch.randn(7, 257, generator=g)
        w = torch.randn(7, 257, generator=g)

        def f(a, ww):
            a = a.clone().requires_grad_(True)
            y = a.softmax(-1) if op == "softmax_bwd" else F.layer_norm(a, (a.shape[-1],))
            (y * ww).sum().backward()
            return a.grad
        got = comp(f)(x.to(dev), w.to(dev))
        ref = f(x.double(), w.double())
        outs.append(("grad", got, ref, 1e-3, 1e-3))
    elif op == "sum_dim0_wide":
        x = torch.randn(2049, 33, generator=g)
        got = comp(lambda a: a.sum(0) + a.amax(0))(x.to(dev))
        outs.append(("sum0", got, x.double().sum(0) + x.double().amax(0), 4e-7 * 2049 * 4, 1e-5))
    elif op == "mean_dims_3d":
        x = torch.randn(3, 65, 17, generator=g)
        got = comp(lambda a: a.mean((0, 2)) * a.std((0, 2)))(x.to(dev))
        x64 = x.double()
        outs.append(("m", got, x64.mean((0, 2)) * x64.std((0, 2)), 1e-4, 1e-4))
    elif op == "amax_nan":
        x = torch.randn(3, 333, generator=g)
        x[1, 200] = float("nan")
        x[2, 0] = float("nan")
        got = comp(lambda a: torch.stack([a.amax(-1), a.amin(-1), a.sum(-1)]))(x.to(dev))
        outs.append(("nanprop", got, torch.stack([x.amax(-1), x.amin(-1), x.sum(-1)]).double(), 1e-3, 1e-4))
    else:
        raise ValueError(op)
    _sync(torch, dev)
    out = {"status": "ok"}
    det = []
    exact_all = True
    for name, got, ref, ta, tr in outs:
        is_exact = ta == 0 and tr == 0
        ratio, ns, d = _compare(torch, got, ref, tol_abs=ta, tol_rel=tr, exact=is_exact)
        if ratio > 10 or ns:
            out["status"] = "mismatch"
            exact_all = exact_all and is_exact
            det.append(f"{name}: {d}")
    if det:
        out["detail"] = det
        out["exact"] = exact_all
        out["specials"] = op == "amax_nan"
    return out


FLEX = ["plain", "causal", "gqa_causal", "lse_causal", "doc_mask", "d12_causal", "relbias_shift",
        "relbias_neg", "nan_key"]


def run_flex(torch, spec, g, dev: str = "mps"):
    """Compiled FlexAttention on MPS vs uncompiled flex_attention on CPU in float64 (and eager
    MPS). relbias_neg indexes a captured tensor with q_idx - kv_idx (negative half the time,
    which wraps like any torch index); nan_key puts one NaN into K, which eager propagates."""
    import warnings

    from torch.nn.attention.flex_attention import create_block_mask, flex_attention
    warnings.filterwarnings("ignore", message=".*flex_attention.*")
    op = spec["op"]
    dt = _dt(torch, spec["dtype"])
    B, H, Hkv, L, D = 2, 4, 4, 100, 64
    if op == "gqa_causal":
        H, Hkv = 8, 2
    if op == "d12_causal":
        D = 12  # head dim not a multiple of 8: the non-MMA template
    q = torch.randn(B, H, L, D, generator=g)
    k = torch.randn(B, Hkv, L, D, generator=g)
    v = torch.randn(B, Hkv, L, D, generator=g)
    if op == "nan_key":
        k[0, 0, 5, 3] = float("nan")
    rel = torch.randn(2 * L - 1, generator=g)
    docs = torch.randint(0, 4, (L,), generator=g).sort().values

    def mods(dev):
        r, dd = rel.to(dev), docs.to(dev)
        sm = mm = None
        if op == "relbias_neg":
            sm = lambda s, b, h, qi, kv: s + r[qi - kv]  # noqa: E731
        elif op == "relbias_shift":
            sm = lambda s, b, h, qi, kv: s + r[qi - kv + L - 1]  # noqa: E731
        if op in ("causal", "gqa_causal", "lse_causal", "d12_causal"):
            mm = lambda b, h, qi, kv: qi >= kv  # noqa: E731
        elif op == "doc_mask":
            mm = lambda b, h, qi, kv: dd[qi] == dd[kv]  # noqa: E731
        bm = create_block_mask(mm, B, H, L, L, device=dev) if mm else None
        return dict(score_mod=sm, block_mask=bm, enable_gqa=H != Hkv, return_lse=op == "lse_causal")
    ms = [t.to(dev, dt) for t in (q, k, v)]
    _sync(torch, dev)
    got = _compile(torch, flex_attention, dev)(*ms, **mods(dev))
    _sync(torch, dev)
    eager = flex_attention(*ms, **mods(dev))
    ref = flex_attention(q.double(), k.double(), v.double(), **mods("cpu"))
    tol = 1e-3 if dt == torch.float32 else 3e-2
    out = {"status": "ok"}
    det = []
    for i, (c, e, r) in enumerate(zip(_flat(got), _flat(eager), _flat(ref))):
        ratio, ns, d = _compare(torch, c, r, tol_abs=tol, tol_rel=tol)
        if ratio > 1 or ns:
            eratio, ens, _ = _compare(torch, e, r, tol_abs=tol, tol_rel=tol)
            out["status"] = "mismatch"
            out["eager_also_bad"] = bool(eratio > 1 or ens)
            det.append(f"out[{i}] compiled vs ref: {d} | eager-mps vs ref ratio {eratio:.3g} special {ens}")
    if det:
        out["detail"] = det
        out["exact"] = False
        out["specials"] = op == "nan_key"
    return out


EDGE = ["u8_mul_cmp", "argmax_ties_dyn", "i64_amax_neg", "i64_argmax_neg", "f32_floordiv",
        "nearest_sf_dyn", "argmax_2p32"]


def run_edge(torch, spec, g, dev: str = "mps"):
    """Small graphs for semantics the generic families miss (see the notes of each)."""
    op = spec["op"]
    dyn, ref = False, None
    if op == "u8_mul_cmp":  # pytorch#202598: uint8/int8/int16 math is not wrapped
        fn = lambda a: (a * a) > 100  # noqa: E731
        x = torch.tensor([16, 20, 100, 127, 3, 64] * 6, dtype=torch.uint8)
    elif op == "argmax_ties_dyn":  # dynamic rnumel > 1024: strided chunks, ties not first
        fn, dyn = (lambda a: a.argmax(-1)), True  # noqa: E731
        x = torch.zeros(3, 2000)
        x[:, 5] = 1.0
        x[:, 1024] = 1.0  # thread 0 holds index 1024 when 1024 threads stride over the row
    elif op in ("i64_amax_neg", "i64_argmax_neg"):  # pytorch#207536 family (inactive lanes)
        fn = (lambda a: a.amax(-1)) if op == "i64_amax_neg" else (lambda a: a.argmax(-1))  # noqa: E731
        x = -torch.randint(1, 1 << 40, (3, 100), generator=g)
    elif op == "f32_floordiv":  # generic Inductor floor(a / b) instead of div_floor
        fn = lambda a: a // 0.1  # noqa: E731
        x = torch.tensor([1.0, 7.0, 5.5, -1.0, 0.3])
    elif op == "nearest_sf_dyn":  # scale isize / (isize * s) evaluated in float32 in the kernel
        fn, dyn = (lambda a: torch.nn.functional.interpolate(a, scale_factor=0.3, mode="nearest")), True  # noqa: E731
        x = torch.randn(1, 3, 224, 224, generator=g)
    elif op == "argmax_2p32":  # linear reduction index wraps at 2^32
        fn = lambda a: (a[:, None] * a[None, :]).flatten().argmax()  # noqa: E731
        n = 65537                 # n * n > 2^32; the broadcast is never materialised
        x = torch.rand(n, generator=g)
        x[n - 2] = 2.0
        ref = torch.tensor((n - 2) * n + n - 2)   # eager and CPU would materialise 17 GB
        if dev == "cpu":
            return {"status": "ok"}               # analytic reference; eager CPU would allocate 17 GB
    else:
        raise ValueError(op)
    xm = x.to(dev)
    _sync(torch, dev)
    got = _compile(torch, fn, dev, dynamic=dyn)(xm)
    _sync(torch, dev)
    own_ref = ref is not None
    ref = fn(x) if ref is None else ref
    ratio, ns, d = _compare(torch, got, ref, tol_abs=0, tol_rel=0, exact=True)
    out = {"status": "ok"}
    if ratio > 0 or ns:
        out.update(status="mismatch", detail=[d], exact=True, specials=False)
        if not own_ref:
            eratio, _, _ = _compare(torch, fn(xm), ref, tol_abs=0, tol_rel=0, exact=True)
            out["eager_also_bad"] = bool(eratio > 0)
    return out


ARGTIE = ["argmax", "argmin", "max_dim", "min_dim", "first_true", "nan_argmax", "nan_argmin",
          "random_ties"]


def run_argtie(torch, spec, g, dev: str = "mps"):
    """argmax / argmin / max(dim) / min(dim) document the index of the FIRST extreme value. Rows of
    2000-3100 elements (> 1024: multistage reduction) whose extreme value repeats, one early
    occurrence (< 1024) and later ones at or past 1024. n=1 compiles with dynamic=True (symbolic
    rnumel: threads stride over the row; see AIRLean-bugs/torch-inductor-mps-argmax-ties-dynamic).
    Compared exactly with the CPU result; any other index is a mismatch."""
    op, dyn = spec["op"], bool(spec["n"])
    dt = _dt(torch, spec["dtype"])
    early = [7, 100, 1500 - 1024, 0]
    late = [[1030], [1124, 2500], [1500 + 300, 2600], [1024]]
    lo, hi = (-5, 5) if dt == torch.int8 else (-1.0, 1.0)
    fns = {"argmax": lambda a: a.argmax(-1), "argmin": lambda a: a.argmin(-1),
           "max_dim": lambda a: torch.max(a, -1).indices, "min_dim": lambda a: torch.min(a, -1).indices,
           "nan_argmax": lambda a: a.argmax(-1), "nan_argmin": lambda a: a.argmin(-1),
           "random_ties": lambda a: a.argmax(-1),
           "first_true": lambda a: (a == 9).int().argmax(-1)}
    fn = fns[op]
    got, ref, eager = [], [], []
    cf = _compile(torch, fn, dev, dynamic=dyn)
    for n in ((3000, 3100) if dyn else (3000,)):
        if op == "random_ties":  # few distinct values: the maximum repeats many times per row
            x = torch.randint(0, 4, (4, n), generator=g).to(dt)
        else:
            x = (torch.rand(4, n, generator=g) * 0.5 - 0.25) if dt.is_floating_point else \
                torch.randint(-2, 3, (4, n), generator=g)
            x = x.to(dt)
            special = {"argmin": lo, "min_dim": lo, "nan_argmin": float("nan"),
                       "nan_argmax": float("nan"), "first_true": 9}.get(op, hi)
            for r in range(4):
                for c in [early[r]] + late[r]:
                    x[r, c] = special
        xm = x.to(dev)
        _sync(torch, dev)
        got.append(cf(xm).cpu())
        _sync(torch, dev)
        eager.append(fn(xm).cpu())
        ref.append(fn(x.float() if dt == torch.float16 else x))
    out = {"status": "ok"}
    det = []
    for i, (c, e, r) in enumerate(zip(got, eager, ref)):
        if not torch.equal(c.to(torch.int64), r.to(torch.int64)):
            det.append(f"call {i}: compiled {c.tolist()} eager-mps {e.tolist()} cpu {r.tolist()}")
            out["eager_also_bad"] = out.get("eager_also_bad", False) or not torch.equal(e.to(torch.int64), r.to(torch.int64))
    if det:
        out.update(status="mismatch", detail=det, exact=True,
                   specials=op in ("nan_argmax", "nan_argmin"))
    return out


FLEXMOD = ["chunk_long", "chunk_int", "bucket_int64", "bucket_neg_int64", "bool_add",
           "bool_and_mask", "to_int8", "add_alpha", "sub_alpha", "to_half", "ctl_floordiv",
           "ctl_scaled_add"]


def run_flexmod(torch, spec, g, dev: str = "mps"):
    """score_mod / mask_mod graphs with dtype conversions and add/sub alpha, compiled through the
    MPS FlexAttention template (its own FX -> Metal translation, _fx_graph_to_metal) vs uncompiled
    flex_attention on CPU in float64 and eager MPS. ctl_* are the same functions written without
    conversions / alpha."""
    import warnings

    from torch.nn.attention.flex_attention import create_block_mask, flex_attention
    warnings.filterwarnings("ignore", message=".*flex_attention.*")
    op = spec["op"]
    dt = _dt(torch, spec["dtype"])
    B, H, L, D = 1, 2, 256, 64
    q, k, v = (torch.randn(B, H, L, D, generator=g) for _ in range(3))
    bias = torch.randn(L, generator=g)
    scores = {
        "bucket_int64": lambda t: lambda s, b, h, qi, kv: s - 0.5 * ((qi - kv).abs() / 8).to(torch.int64),
        "bucket_neg_int64": lambda t: lambda s, b, h, qi, kv: s - 0.1 * ((qi - kv) / 3).to(torch.int64),
        "bool_add": lambda t: lambda s, b, h, qi, kv: s + (kv % 4).bool(),
        "to_int8": lambda t: lambda s, b, h, qi, kv: s + 0.01 * (t[kv] * 30).to(torch.int8),
        "add_alpha": lambda t: lambda s, b, h, qi, kv: torch.add(s, t[kv], alpha=3.0),
        "sub_alpha": lambda t: lambda s, b, h, qi, kv: torch.sub(s, t[kv], alpha=0.25),
        "to_half": lambda t: lambda s, b, h, qi, kv: s + (t[kv] * 1000.0 + 0.3).half() - t[kv] * 1000.0,
        "ctl_scaled_add": lambda t: lambda s, b, h, qi, kv: s + 3.0 * t[kv],
    }
    masks = {
        "chunk_long": lambda b, h, qi, kv: (qi / 64).long() == (kv / 64).long(),
        "chunk_int": lambda b, h, qi, kv: (qi / 64).int() == (kv / 64).int(),
        "bool_and_mask": lambda b, h, qi, kv: (kv % 3).bool() & (qi >= kv),
        "ctl_floordiv": lambda b, h, qi, kv: qi // 64 == kv // 64,
    }

    def mods(dev):
        kw = {}
        if op in scores:
            kw["score_mod"] = scores[op](bias.to(dev))
        if op in masks:
            kw["block_mask"] = create_block_mask(masks[op], B, H, L, L, device=dev)
        return kw
    ms = [t.to(dev, dt) for t in (q, k, v)]
    _sync(torch, dev)
    got = _compile(torch, flex_attention, dev)(*ms, **mods(dev))
    _sync(torch, dev)
    eager = flex_attention(*ms, **mods(dev))
    ref = flex_attention(q.double(), k.double(), v.double(), **mods("cpu"))
    tol = 1e-3 if dt == torch.float32 else 3e-2
    out = {"status": "ok"}
    ratio, ns, d = _compare(torch, got, ref, tol_abs=tol, tol_rel=tol)
    if ratio > 1 or ns:
        eratio, ens, _ = _compare(torch, eager, ref, tol_abs=tol, tol_rel=tol)
        out.update(status="mismatch", eager_also_bad=bool(eratio > 1 or ens),
                   exact=False, specials=False,
                   detail=[f"compiled vs ref: {d} | eager-mps vs ref ratio {eratio:.3g}"])
    return out


FLEXBF16_D = [16, 32, 48, 64, 80, 96, 112, 128]


def run_flexbf16(torch, spec, g, dev: str = "mps"):
    """Compiled FlexAttention in bfloat16 over head dims (n = D), with or without a causal mask, vs
    CPU float64 and eager MPS. The detail names the wrong output channels."""
    import warnings

    from torch.nn.attention.flex_attention import create_block_mask, flex_attention
    warnings.filterwarnings("ignore", message=".*flex_attention.*")
    B, H, L, D = 1, 2, 100, spec["n"]
    causal = spec["op"] == "causal"
    q, k, v = (torch.randn(B, H, L, D, generator=g).bfloat16() for _ in range(3))

    def bm(dev):
        return create_block_mask(lambda b, h, qi, kv: qi >= kv, B, H, L, L, device=dev) if causal else None
    ms = [t.to(dev) for t in (q, k, v)]
    _sync(torch, dev)
    got = _compile(torch, flex_attention, dev)(*ms, block_mask=bm(dev))
    _sync(torch, dev)
    eager = flex_attention(*ms, block_mask=bm(dev))
    ref = flex_attention(q.double(), k.double(), v.double(), block_mask=bm("cpu"))
    err = (got.cpu().double() - ref).abs()
    out = {"status": "ok"}
    if not (err.max().item() <= 3e-2):
        eerr = (eager.cpu().double() - ref).abs().max().item()
        cols = (err.amax((0, 1, 2)) > 3e-2).nonzero().flatten().tolist()
        out.update(status="mismatch", eager_also_bad=bool(eerr > 3e-2), exact=False, specials=False,
                   detail=[f"max |compiled - ref| {err.max().item():.3g}, eager {eerr:.3g}, wrong channels {cols}"])
    return out


def _judge(torch, spec, got, eager, ref, inputs):
    ga, ea, ra = _flat(got), _flat(eager), _flat(ref)
    tol_abs, tol_rel, exact = _tolerances(spec, [t for t in inputs if hasattr(t, "abs")])
    out = {"status": "ok"}
    worst = 0.0
    details = []
    for k, (g, e, r) in enumerate(zip(ga, ea, ra)):
        is_idx = (spec["op"] in ("argmax", "argmin") and k == 0) or (spec["op"] == "max_dim" and k == 1)
        if is_idx:
            # indices: compare the selected values (ties) and then the index itself
            x = inputs[0]
            if spec.get("layout") == "full":
                x = x.reshape(1, -1)
            xv = x.to(torch.float64) if x.is_floating_point() else x.to(torch.int64)
            gi = g.cpu().to(torch.int64)
            ri = r.cpu().to(torch.int64)
            if gi.shape != ri.shape or (gi < 0).any() or (gi >= xv.shape[-1]).any():
                details.append(f"out[{k}] index out of range / shape: {gi.flatten()[:8].tolist()} vs {ri.flatten()[:8].tolist()}")
                worst = math.inf
                continue
            gv = torch.gather(xv, -1, gi.reshape(xv.shape[0], -1))
            rv = torch.gather(xv, -1, ri.reshape(xv.shape[0], -1))
            vbad = ~((gv == rv) | (torch.isnan(gv) & torch.isnan(rv)))
            if vbad.any():
                details.append(f"out[{k}] selects a different value: idx {gi.flatten()[:6].tolist()} ref {ri.flatten()[:6].tolist()}")
                worst = math.inf
            elif (gi != ri).any():
                details.append(f"out[{k}] tie broken differently (not first occurrence): {gi.flatten()[:6].tolist()} vs {ri.flatten()[:6].tolist()}")
                out["tie"] = True
            continue
        ratio, ns, det = _compare(torch, g, r, tol_abs=tol_abs, tol_rel=tol_rel, exact=exact)
        if ratio > 10 or ns:
            eratio, ens, _ = _compare(torch, e, r, tol_abs=tol_abs, tol_rel=tol_rel, exact=exact)
            gr2, _, _ = _compare(torch, g, e.cpu(), tol_abs=tol_abs, tol_rel=tol_rel, exact=exact)
            details.append(f"out[{k}] compiled vs ref: {det} | eager-mps vs ref ratio {eratio:.3g} special {ens} | compiled vs eager ratio {gr2:.3g}")
            worst = max(worst, ratio if not ns else math.inf)
            out["eager_also_bad"] = out.get("eager_also_bad", False) or bool(eratio > 10 or ens)
    if worst > 10:
        out["status"] = "mismatch"
        out["exact"] = bool(exact)
        out["specials"] = any(
            hasattr(t, "is_floating_point") and t.is_floating_point() and not bool(torch.isfinite(t).all().item())
            for t in inputs
        )
    elif out.get("tie"):
        out["status"] = "tie"
    if details:
        out["detail"] = details
    return out


def main(argv=None):
    ap = parser()
    a = ap.parse_args(argv)
    mine = select(ap, a, cases())
    if a.list:
        return list_cases(mine)
    import torch
    import torch._dynamo
    torch._dynamo.config.cache_size_limit = 1 << 20
    torch._dynamo.config.accumulated_cache_size_limit = 1 << 20
    torch._dynamo.config.automatic_dynamic_shapes = False
    torch._dynamo.config.suppress_errors = False
    dev = "cpu" if a.device == "cpu" else "mps"

    def run(cid, spec):
        torch._dynamo.config.automatic_dynamic_shapes = spec["kind"] == "dyn"
        try:
            return run_case(torch, cid, spec, seed=case_seed(cid), device=dev)
        finally:
            torch._dynamo.config.automatic_dynamic_shapes = False
            torch._dynamo.reset()
    return run_chunk(a, mine, run)


if __name__ == "__main__":
    raise SystemExit(main())
