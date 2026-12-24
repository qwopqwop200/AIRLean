"""Forward/backward adjoint checker backed by compiled Lean `wavecheck dual_ad` (`ideal-real` tier)."""
from __future__ import annotations

import re
from collections.abc import Callable
from dataclasses import dataclass
from fractions import Fraction
from typing import Any

import numpy as np

from airlean.lean import wavecheck

EQUIV_TIER_IDEAL_REAL = "ideal-real"
_BIN_RE = re.compile(r"^\s*%([A-Za-z0-9_$.]+)\s*=\s*(fadd|fsub|fmul|fdiv)\s+(?:[a-z]+\s+)*(?:half|bfloat|float|double)\s+([^,\s]+)\s*,\s*([^,\s]+)")
_FNEG_RE = re.compile(r"^\s*%([A-Za-z0-9_$.]+)\s*=\s*fneg\s+(?:[a-z]+\s+)*(?:half|bfloat|float|double)\s+([^,\s]+)")
_CALL_RE = re.compile(r"^\s*%([A-Za-z0-9_$.]+)\s*=\s*(?:tail\s+)?call\s+(?:[a-z]+\s+)*(?:half|bfloat|float|double)\s+@([A-Za-z0-9_$.]+)\(([^)]*)\)")


def _frac(val: int | float | Fraction) -> Fraction:
    return Fraction(val).limit_denominator(1 << 30) if isinstance(val, float) else Fraction(val)


@dataclass(frozen=True)
class AdExpr:
    kind: str
    args: tuple[object, ...] = ()

    const = staticmethod(lambda val: AdExpr("const", (_frac(val),)))
    var = staticmethod(lambda idx: AdExpr("var", (int(idx),)))
    dvar = staticmethod(lambda idx: AdExpr("dvar", (int(idx),)))
    cotan = staticmethod(lambda idx: AdExpr("cotan", (int(idx),)))
    param = staticmethod(lambda idx: AdExpr("param", (int(idx),)))
    neg = staticmethod(lambda a: AdExpr("neg", (a,)))
    scale = staticmethod(lambda c, a: AdExpr("scale", (_frac(c), a)))
    add = staticmethod(lambda a, b: AdExpr("add", (a, b)))
    sub = staticmethod(lambda a, b: AdExpr("sub", (a, b)))
    mul = staticmethod(lambda a, b: AdExpr("mul", (a, b)))
    fma = staticmethod(lambda a, b, c: AdExpr("fma", (a, b, c)))
    inv = staticmethod(lambda a: AdExpr("inv", (a,)))
    exp = staticmethod(lambda a: AdExpr("exp", (a,)))
    rsqrt = staticmethod(lambda a: AdExpr("rsqrt", (a,)))

    def eval_f64(self, x: np.ndarray, v: np.ndarray | None = None,
                 p: np.ndarray | None = None, u: np.ndarray | None = None) -> float:
        k = self.kind
        ev = lambda e: e.eval_f64(x, v, p, u)  # noqa: E731
        if k == "const":
            return float(self.args[0])  # type: ignore[arg-type]
        if k in ("var", "dvar", "cotan", "param"):
            arr = {"var": x, "dvar": u, "cotan": v, "param": p}[k]
            assert arr is not None
            return float(arr[int(self.args[0])])  # type: ignore[arg-type]
        if k == "scale":
            return float(self.args[0]) * ev(self.args[1])  # type: ignore[arg-type]
        ops = {
            "neg": lambda: -ev(self.args[0]), "add": lambda: ev(self.args[0]) + ev(self.args[1]),
            "sub": lambda: ev(self.args[0]) - ev(self.args[1]), "mul": lambda: ev(self.args[0]) * ev(self.args[1]),
            "fma": lambda: ev(self.args[0]) * ev(self.args[1]) + ev(self.args[2]),
            "inv": lambda: 1.0 / ev(self.args[0]), "exp": lambda: float(np.exp(ev(self.args[0]))),
            "rsqrt": lambda: 1.0 / float(np.sqrt(ev(self.args[0]))),
        }
        if k in ops:
            return ops[k]()
        raise ValueError(f"unsupported AdExpr kind: {k!r}")

    def to_rpc(self) -> dict[str, Any]:
        k = self.kind
        if k == "const":
            q: Fraction = self.args[0]  # type: ignore[assignment]
            return {"op": "const", "val": [q.numerator, q.denominator]}
        if k in ("var", "dvar", "cotan", "param"):
            return {"op": k, "id": int(self.args[0])}  # type: ignore[arg-type]
        if k in ("neg", "inv", "exp", "rsqrt"):
            return {"op": k, "a": self.args[0].to_rpc()}  # type: ignore[attr-defined]
        if k == "scale":
            q = self.args[0]  # type: ignore[assignment]
            return {"op": "scale", "c": [q.numerator, q.denominator], "a": self.args[1].to_rpc()}  # type: ignore[attr-defined]
        if k in ("add", "sub", "mul"):
            return {"op": k, "a": self.args[0].to_rpc(), "b": self.args[1].to_rpc()}  # type: ignore[attr-defined]
        if k == "fma":
            return {"op": "fma", "a": self.args[0].to_rpc(), "b": self.args[1].to_rpc(), "c": self.args[2].to_rpc()}  # type: ignore[attr-defined]
        raise ValueError(f"unsupported AdExpr kind: {k!r}")


@dataclass
class AdjointCheckResult:
    equiv_tier: str
    lean_verified: bool
    fd_passed: bool
    fd_max_rel_err: float
    fd_max_abs_err: float
    note: str = ""


def finite_diff_adjoint_check(
    fwd_fn: Callable[[np.ndarray], np.ndarray], bwd_fn: Callable[[np.ndarray, np.ndarray], np.ndarray],
    n_inputs: int, n_outputs: int, *, num_trials: int = 8, step: float = 1e-6,
    rtol: float = 1e-5, atol: float = 1e-7, seed: int = 0,
) -> tuple[bool, float, float]:
    rng = np.random.default_rng(seed)
    max_abs = max_rel = 0.0
    for _ in range(num_trials):
        x, u, v = rng.uniform(0.3, 1.7, (n_inputs,)), rng.standard_normal((n_inputs,)), rng.standard_normal((n_outputs,))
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
        if t.startswith("%"):
            if t[1:] not in env:
                raise ValueError(f"undefined SSA value {t}")
            return env[t[1:]]
        return AdExpr.const(float(t))

    for raw in ll_text.splitlines():
        line = raw.split(";", 1)[0].strip()
        if not line or line.startswith(("define ", "}", "entry:", "ret ")):
            continue
        if m := _BIN_RE.match(line):
            res, op, a, b = m.groups()
            env[res] = {"fadd": AdExpr.add, "fsub": AdExpr.sub, "fmul": AdExpr.mul}.get(
                op, lambda x, y: AdExpr.mul(x, AdExpr.inv(y))
            )(resolve(a), resolve(b))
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
    bmap = {**vmap, **{n: AdExpr.cotan(j) for j, n in enumerate(cotan_names)}}
    return _extract_ll_scalar_exprs(fwd_ll, vmap, fwd_outputs), _extract_ll_scalar_exprs(bwd_ll, bmap, bwd_outputs)


def verify_dual_ad_lean(fwd: list[AdExpr], bwd: list[AdExpr], **_kw: object) -> bool:
    return bool(wavecheck.ask("dual_ad", fwd=[e.to_rpc() for e in fwd], bwd=[e.to_rpc() for e in bwd]).get("adjoint_equiv", False))


def verify_adjoint_pair(
    fwd: list[AdExpr], bwd: list[AdExpr], *, n_inputs: int, n_params: int = 0,
    seed: int = 0, run_lean: bool = True, **_kw: object,
) -> AdjointCheckResult:
    params = np.random.default_rng(seed + 101).uniform(0.4, 1.6, size=(max(1, n_params),))
    fd_ok, rel, ae = finite_diff_adjoint_check(
        lambda x: np.array([e.eval_f64(x, p=params) for e in fwd], float),
        lambda x, v: np.array([e.eval_f64(x, v=v, p=params) for e in bwd], float),
        n_inputs=n_inputs, n_outputs=len(fwd), seed=seed,
    )
    lean_ok = verify_dual_ad_lean(fwd, bwd) if run_lean else False
    note = ("verified by Lean DualAd (ideal-real tier)" if lean_ok
            else ("finite-difference only" if not run_lean else "rejected by Lean DualAd (adjoint mismatch)"))
    return AdjointCheckResult(EQUIV_TIER_IDEAL_REAL, lean_ok, fd_ok, rel, ae, note)
