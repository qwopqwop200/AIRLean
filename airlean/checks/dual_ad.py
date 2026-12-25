"""Forward/backward adjoint shim backed by compiled Lean `wavecheck dual_ad`."""
from __future__ import annotations

import re
from collections.abc import Callable
from dataclasses import dataclass, make_dataclass
from fractions import Fraction
from typing import Any

import numpy as np

from airlean.lean import wavecheck

EQUIV_TIER_IDEAL_REAL = "ideal-real"
_FP_TY = r"(?:[a-z]+\s+)*(?:half|bfloat|float|double)"
_BIN_RE = re.compile(rf"^\s*%([A-Za-z0-9_$.]+)\s*=\s*(fadd|fsub|fmul|fdiv)\s+{_FP_TY}\s+([^,\s]+)\s*,\s*([^,\s]+)")
_FNEG_RE = re.compile(rf"^\s*%([A-Za-z0-9_$.]+)\s*=\s*fneg\s+{_FP_TY}\s+([^,\s]+)")
_CALL_RE = re.compile(rf"^\s*%([A-Za-z0-9_$.]+)\s*=\s*(?:tail\s+)?call\s+{_FP_TY}\s+@([A-Za-z0-9_$.]+)\(([^)]*)\)")
AdjointCheckResult = make_dataclass(
    "AdjointCheckResult",
    [("equiv_tier", str), ("lean_verified", bool), ("fd_passed", bool),
     ("fd_max_rel_err", float), ("fd_max_abs_err", float), ("note", str, "")],
)

def _frac(val: int | float | Fraction) -> Fraction:
    return Fraction(val).limit_denominator(1 << 30) if isinstance(val, float) else Fraction(val)

@dataclass(frozen=True)
class AdExpr:
    kind: str
    args: tuple[Any, ...] = ()

    const = staticmethod(lambda val: AdExpr("const", (_frac(val),)))
    var, dvar = staticmethod(lambda i: AdExpr("var", (int(i),))), staticmethod(lambda i: AdExpr("dvar", (int(i),)))
    cotan = staticmethod(lambda i: AdExpr("cotan", (int(i),)))
    param = staticmethod(lambda i: AdExpr("param", (int(i),)))
    neg, inv = staticmethod(lambda a: AdExpr("neg", (a,))), staticmethod(lambda a: AdExpr("inv", (a,)))
    exp, rsqrt = staticmethod(lambda a: AdExpr("exp", (a,))), staticmethod(lambda a: AdExpr("rsqrt", (a,)))
    scale = staticmethod(lambda c, a: AdExpr("scale", (_frac(c), a)))
    add, sub = staticmethod(lambda a, b: AdExpr("add", (a, b))), staticmethod(lambda a, b: AdExpr("sub", (a, b)))
    mul, fma = staticmethod(lambda a, b: AdExpr("mul", (a, b))), staticmethod(lambda a, b, c: AdExpr("fma", (a, b, c)))

    def eval_f64(self, x: np.ndarray, v: np.ndarray | None = None,
                 p: np.ndarray | None = None, u: np.ndarray | None = None) -> float:
        k, a = self.kind, self.args
        ev = lambda e: e.eval_f64(x, v, p, u)
        if k == "const":
            return float(a[0])
        if k in ("var", "dvar", "cotan", "param"):
            return float({"var": x, "dvar": u, "cotan": v, "param": p}[k][int(a[0])])  # type: ignore[index]
        if k == "scale":
            return float(a[0]) * ev(a[1])
        ops = {"neg": lambda: -ev(a[0]), "add": lambda: ev(a[0]) + ev(a[1]), "sub": lambda: ev(a[0]) - ev(a[1]),
               "mul": lambda: ev(a[0]) * ev(a[1]), "fma": lambda: ev(a[0]) * ev(a[1]) + ev(a[2]),
               "inv": lambda: 1.0 / ev(a[0]), "exp": lambda: float(np.exp(ev(a[0]))),
               "rsqrt": lambda: 1.0 / float(np.sqrt(ev(a[0])))}
        if k in ops:
            return ops[k]()
        raise ValueError(f"unsupported AdExpr kind: {k!r}")

    def to_rpc(self) -> dict[str, Any]:
        k, a = self.kind, self.args
        if k == "const":
            return {"op": "const", "val": [a[0].numerator, a[0].denominator]}
        if k in ("var", "dvar", "cotan", "param"):
            return {"op": k, "id": int(a[0])}
        if k == "scale":
            return {"op": "scale", "c": [a[0].numerator, a[0].denominator], "a": a[1].to_rpc()}
        if k in ("neg", "inv", "exp", "rsqrt", "add", "sub", "mul", "fma"):
            return {"op": k, **{nm: x.to_rpc() for nm, x in zip(("a", "b", "c"), a)}}
        raise ValueError(f"unsupported AdExpr kind: {k!r}")

def finite_diff_adjoint_check(
    fwd_fn: Callable[[np.ndarray], np.ndarray], bwd_fn: Callable[[np.ndarray, np.ndarray], np.ndarray],
    n_inputs: int, n_outputs: int, *, num_trials: int = 8, step: float = 1e-6,
    rtol: float = 1e-5, atol: float = 1e-7, seed: int = 0,
) -> tuple[bool, float, float]:
    rng, max_abs, max_rel = np.random.default_rng(seed), 0.0, 0.0
    for _ in range(num_trials):
        x, u = rng.uniform(0.3, 1.7, (n_inputs,)), rng.standard_normal((n_inputs,))
        v = rng.standard_normal((n_outputs,))
        jvp = (np.asarray(fwd_fn(x + step * u), float) - np.asarray(fwd_fn(x - step * u), float)) / (2.0 * step)
        lhs, rhs = float(np.dot(v, jvp)), float(np.dot(np.asarray(bwd_fn(x, v), float), u))
        if not (np.isfinite(lhs) and np.isfinite(rhs)):
            return False, float("inf"), float("inf")
        ae = abs(lhs - rhs)
        max_abs, max_rel = max(max_abs, ae), max(max_rel, ae / max(abs(lhs), abs(rhs), 1.0))
    return (max_abs <= atol) or (max_rel <= rtol), max_rel, max_abs

def _extract_ll_scalar_exprs(ll_text: str, var_map: dict[str, AdExpr], output_ssa: list[str]) -> list[AdExpr]:
    env = dict(var_map)
    def resolve(tok: str) -> AdExpr:
        t = tok.strip()
        if not t.startswith("%"):
            return AdExpr.const(float(t))
        if t[1:] not in env:
            raise ValueError(f"undefined SSA value {t}")
        return env[t[1:]]
    for raw in ll_text.splitlines():
        line = raw.split(";", 1)[0].strip()
        if not line or line.startswith(("define ", "}", "entry:", "ret ")):
            continue
        if m := _BIN_RE.match(line):
            res, op, a, b = m.groups()
            env[res] = {"fadd": AdExpr.add, "fsub": AdExpr.sub, "fmul": AdExpr.mul}.get(
                op, lambda x, y: AdExpr.mul(x, AdExpr.inv(y)))(resolve(a), resolve(b))
        elif m := _FNEG_RE.match(line):
            env[m.group(1)] = AdExpr.neg(resolve(m.group(2)))
        elif m := _CALL_RE.match(line):
            res, callee, args_s = m.groups()
            toks = [seg.strip().split()[-1] for seg in args_s.split(",") if seg.strip()]
            base = (callee.split(".")[1] if "." in callee else callee).removeprefix("fast_").removeprefix("precise_")
            if base in ("fma", "fmuladd") and len(toks) == 3:
                env[res] = AdExpr.fma(resolve(toks[0]), resolve(toks[1]), resolve(toks[2]))
            elif base in ("exp", "rsqrt") and len(toks) == 1:
                env[res] = (AdExpr.exp if base == "exp" else AdExpr.rsqrt)(resolve(toks[0]))
            else:
                raise ValueError(f"unsupported AIR intrinsic @{callee}")
        else:
            raise ValueError(f"unsupported AIR instruction: {line!r}")
    return [resolve(n if n.startswith("%") else f"%{n}") for n in output_ssa]

def pair_ll_forward_backward(
    fwd_ll: str, bwd_ll: str, *, primal_names: list[str], cotan_names: list[str],
    param_names: list[str] | None = None, fwd_outputs: list[str], bwd_outputs: list[str],
) -> tuple[list[AdExpr], list[AdExpr]]:
    vmap = {**{n: AdExpr.var(i) for i, n in enumerate(primal_names)},
            **{n: AdExpr.param(i) for i, n in enumerate(param_names or ())}}
    return _extract_ll_scalar_exprs(fwd_ll, vmap, fwd_outputs), _extract_ll_scalar_exprs(
        bwd_ll, {**vmap, **{n: AdExpr.cotan(j) for j, n in enumerate(cotan_names)}}, bwd_outputs)

def verify_dual_ad_lean(fwd: list[AdExpr], bwd: list[AdExpr], **_kw: object) -> bool:
    ans = wavecheck.ask("dual_ad", fwd=[e.to_rpc() for e in fwd], bwd=[e.to_rpc() for e in bwd])
    return bool(ans.get("adjoint_equiv", False))

def verify_adjoint_pair(
    fwd: list[AdExpr], bwd: list[AdExpr], *, n_inputs: int, n_params: int = 0,
    seed: int = 0, run_lean: bool = True, **_kw: object,
) -> AdjointCheckResult:
    params = np.random.default_rng(seed + 101).uniform(0.4, 1.6, size=(max(1, n_params),))
    fd_ok, rel, ae = finite_diff_adjoint_check(
        lambda x: np.array([e.eval_f64(x, p=params) for e in fwd], float),
        lambda x, v: np.array([e.eval_f64(x, v=v, p=params) for e in bwd], float), n_inputs, len(fwd), seed=seed)
    lean_ok = verify_dual_ad_lean(fwd, bwd) if run_lean else False
    note = ("verified by Lean DualAd (ideal-real tier)" if lean_ok
            else ("finite-difference only" if not run_lean else "rejected by Lean DualAd (adjoint mismatch)"))
    return AdjointCheckResult(EQUIV_TIER_IDEAL_REAL, lean_ok, fd_ok, rel, ae, note)
