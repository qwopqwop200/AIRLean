"""Shipped helper pairing forward + backward `.ll` / symbolic expressions and running
finite-difference sanity checks + Lean `AIRLean.Prove.DualAd` adjoint verification.

**STRICT TIER SEPARATION**: `DualAd` verifies algebraic/exponential-field adjoint equivalence
`⟨v, J(x)·u⟩ = ⟨J(x)^T·v, u⟩` strictly under `EquivTier.idealReal`, NEVER conflated with
IEEE-754 `EquivTier.bitExact`.

Python searches / extracts expressions and runs fast float64 finite-difference pre-checks;
Lean (`AIRLean.Prove.DualAd.checkAdjointEquiv`) decides algebraic adjoint equivalence.
"""
from __future__ import annotations

import re
import subprocess
from collections.abc import Callable
from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path

import numpy as np

from airlean.paths import REPO

EQUIV_TIER_IDEAL_REAL = "ideal-real"


@dataclass(frozen=True)
class AdExpr:
    """Python mirror of `AIRLean.Prove.DualAd.AdExpr` for building and serializing
    differentiable expressions to Lean."""

    kind: str
    args: tuple[object, ...] = ()

    @staticmethod
    def const(val: int | float | Fraction) -> AdExpr:
        frac = Fraction(val).limit_denominator(1 << 30) if isinstance(val, float) else Fraction(val)
        return AdExpr("const", (frac,))

    @staticmethod
    def var(idx: int) -> AdExpr:
        return AdExpr("var", (int(idx),))

    @staticmethod
    def dvar(idx: int) -> AdExpr:
        return AdExpr("dvar", (int(idx),))

    @staticmethod
    def cotan(idx: int) -> AdExpr:
        return AdExpr("cotan", (int(idx),))

    @staticmethod
    def param(idx: int) -> AdExpr:
        return AdExpr("param", (int(idx),))

    @staticmethod
    def neg(a: AdExpr) -> AdExpr:
        return AdExpr("neg", (a,))

    @staticmethod
    def scale(c: int | float | Fraction, a: AdExpr) -> AdExpr:
        frac = Fraction(c).limit_denominator(1 << 30) if isinstance(c, float) else Fraction(c)
        return AdExpr("scale", (frac, a))

    @staticmethod
    def add(a: AdExpr, b: AdExpr) -> AdExpr:
        return AdExpr("add", (a, b))

    @staticmethod
    def sub(a: AdExpr, b: AdExpr) -> AdExpr:
        return AdExpr("sub", (a, b))

    @staticmethod
    def mul(a: AdExpr, b: AdExpr) -> AdExpr:
        return AdExpr("mul", (a, b))

    @staticmethod
    def fma(a: AdExpr, b: AdExpr, c: AdExpr) -> AdExpr:
        return AdExpr("fma", (a, b, c))

    @staticmethod
    def inv(a: AdExpr) -> AdExpr:
        return AdExpr("inv", (a,))

    @staticmethod
    def exp(a: AdExpr) -> AdExpr:
        return AdExpr("exp", (a,))

    @staticmethod
    def rsqrt(a: AdExpr) -> AdExpr:
        return AdExpr("rsqrt", (a,))

    def eval_f64(
        self,
        x: np.ndarray,
        v: np.ndarray | None = None,
        p: np.ndarray | None = None,
        u: np.ndarray | None = None,
    ) -> float:
        """Evaluate this `AdExpr` numerically in `float64`."""
        k = self.kind
        if k == "const":
            return float(self.args[0])  # type: ignore[arg-type]
        if k == "var":
            return float(x[int(self.args[0])])  # type: ignore[arg-type]
        if k == "dvar":
            assert u is not None
            return float(u[int(self.args[0])])  # type: ignore[arg-type]
        if k == "cotan":
            assert v is not None
            return float(v[int(self.args[0])])  # type: ignore[arg-type]
        if k == "param":
            assert p is not None
            return float(p[int(self.args[0])])  # type: ignore[arg-type]
        if k == "neg":
            return -self.args[0].eval_f64(x, v, p, u)  # type: ignore[attr-defined]
        if k == "scale":
            return float(self.args[0]) * self.args[1].eval_f64(x, v, p, u)  # type: ignore[arg-type,attr-defined]
        if k == "add":
            return self.args[0].eval_f64(x, v, p, u) + self.args[1].eval_f64(x, v, p, u)  # type: ignore[attr-defined]
        if k == "sub":
            return self.args[0].eval_f64(x, v, p, u) - self.args[1].eval_f64(x, v, p, u)  # type: ignore[attr-defined]
        if k == "mul":
            return self.args[0].eval_f64(x, v, p, u) * self.args[1].eval_f64(x, v, p, u)  # type: ignore[attr-defined]
        if k == "fma":
            return (
                self.args[0].eval_f64(x, v, p, u) * self.args[1].eval_f64(x, v, p, u)  # type: ignore[attr-defined]
                + self.args[2].eval_f64(x, v, p, u)  # type: ignore[attr-defined]
            )
        if k == "inv":
            return 1.0 / self.args[0].eval_f64(x, v, p, u)  # type: ignore[attr-defined]
        if k == "exp":
            return float(np.exp(self.args[0].eval_f64(x, v, p, u)))  # type: ignore[attr-defined]
        if k == "rsqrt":
            return 1.0 / float(np.sqrt(self.args[0].eval_f64(x, v, p, u)))  # type: ignore[attr-defined]
        raise ValueError(f"unsupported AdExpr kind: {k!r}")

    def to_lean(self) -> str:
        """Render this `AdExpr` into Lean 4 syntax for `AIRLean.Prove.DualAd.AdExpr`."""
        k = self.kind
        if k == "const":
            return f"(AdExpr.const {_rat_to_lean(self.args[0])})"  # type: ignore[arg-type]
        if k in ("var", "dvar", "cotan", "param"):
            return f"(AdExpr.{k} {int(self.args[0])})"  # type: ignore[arg-type]
        if k in ("neg", "inv", "exp", "rsqrt"):
            return f"(AdExpr.{k} {self.args[0].to_lean()})"  # type: ignore[attr-defined]
        if k == "scale":
            return f"(AdExpr.scale {_rat_to_lean(self.args[0])} {self.args[1].to_lean()})"  # type: ignore[arg-type,attr-defined]
        if k in ("add", "sub", "mul"):
            return f"(AdExpr.{k} {self.args[0].to_lean()} {self.args[1].to_lean()})"  # type: ignore[attr-defined]
        if k == "fma":
            return (
                f"(AdExpr.fma {self.args[0].to_lean()} "  # type: ignore[attr-defined]
                f"{self.args[1].to_lean()} {self.args[2].to_lean()})"  # type: ignore[attr-defined]
            )
        raise ValueError(f"unsupported AdExpr kind: {k!r}")


def _rat_to_lean(frac: Fraction) -> str:
    num, den = frac.numerator, frac.denominator
    n_s = f"({num} : Rat)" if num < 0 else f"({num} : Rat)"
    if den == 1:
        return n_s
    return f"({n_s} / ({den} : Rat))"


@dataclass
class AdjointCheckResult:
    """Combined finite-difference + Lean `DualAd` adjoint equivalence report."""

    equiv_tier: str
    lean_verified: bool
    fd_passed: bool
    fd_max_rel_err: float
    fd_max_abs_err: float
    note: str = ""


def finite_diff_adjoint_check(
    fwd_fn: Callable[[np.ndarray], np.ndarray],
    bwd_fn: Callable[[np.ndarray, np.ndarray], np.ndarray],
    n_inputs: int,
    n_outputs: int,
    *,
    num_trials: int = 8,
    step: float = 1e-6,
    rtol: float = 1e-5,
    atol: float = 1e-7,
    seed: int = 0,
) -> tuple[bool, float, float]:
    """Numerical central finite-difference directional adjoint check:
    verifies `⟨v, (f(x + h*u) - f(x - h*u)) / (2h)⟩ ≈ ⟨bwd(x, v), u⟩` across `num_trials`
    random `(x, u, v)` triples in `float64`."""
    rng = np.random.default_rng(seed)
    max_abs = 0.0
    max_rel = 0.0
    for _ in range(num_trials):
        x = rng.uniform(0.3, 1.7, size=(n_inputs,))
        u = rng.standard_normal(size=(n_inputs,))
        v = rng.standard_normal(size=(n_outputs,))
        y_plus = np.asarray(fwd_fn(x + step * u), dtype=np.float64)
        y_minus = np.asarray(fwd_fn(x - step * u), dtype=np.float64)
        jvp = (y_plus - y_minus) / (2.0 * step)
        vjp = np.asarray(bwd_fn(x, v), dtype=np.float64)
        lhs = float(np.dot(v, jvp))
        rhs = float(np.dot(vjp, u))
        if not (np.isfinite(lhs) and np.isfinite(rhs)):
            return False, float("inf"), float("inf")
        abs_err = abs(lhs - rhs)
        rel_err = abs_err / max(abs(lhs), abs(rhs), 1.0)
        max_abs = max(max_abs, abs_err)
        max_rel = max(max_rel, rel_err)
    ok = (max_abs <= atol) or (max_rel <= rtol)
    return ok, max_rel, max_abs


def _extract_ll_scalar_exprs(
    ll_text: str,
    var_map: dict[str, AdExpr],
    output_ssa: list[str],
) -> list[AdExpr]:
    """Lightweight acyclic SSA float extractor for scalar AIR/LLVM `.ll` snippets.

    Supports `fadd`, `fsub`, `fmul`, `fneg`, `fdiv` (via `mul a (inv b)`), and `fma`/`exp`/`rsqrt`
    intrinsic calls. Fails closed (`ValueError`) on unsupported instructions or undefined SSA names.
    """
    env: dict[str, AdExpr] = dict(var_map)

    def resolve(tok: str) -> AdExpr:
        t = tok.strip()
        if t.startswith("%"):
            name = t[1:]
            if name not in env:
                raise ValueError(f"undefined SSA value %{name}")
            return env[name]
        try:
            return AdExpr.const(float(t))
        except ValueError as exc:
            raise ValueError(f"unsupported operand token: {t!r}") from exc

    bin_re = re.compile(
        r"^\s*%([A-Za-z0-9_$.]+)\s*=\s*(fadd|fsub|fmul|fdiv)\s+(?:[a-z]+\s+)*"
        r"(?:half|bfloat|float|double)\s+([^,\s]+)\s*,\s*([^,\s]+)"
    )
    fneg_re = re.compile(
        r"^\s*%([A-Za-z0-9_$.]+)\s*=\s*fneg\s+(?:[a-z]+\s+)*"
        r"(?:half|bfloat|float|double)\s+([^,\s]+)"
    )
    call_re = re.compile(
        r"^\s*%([A-Za-z0-9_$.]+)\s*=\s*(?:tail\s+)?call\s+(?:[a-z]+\s+)*"
        r"(?:half|bfloat|float|double)\s+@([A-Za-z0-9_$.]+)\(([^)]*)\)"
    )

    for raw_line in ll_text.splitlines():
        line = raw_line.split(";", 1)[0].strip()
        if not line or line.startswith(("define ", "}", "entry:", "ret ")):
            continue
        m = bin_re.match(line)
        if m:
            res, op, lhs_s, rhs_s = m.groups()
            a, b = resolve(lhs_s), resolve(rhs_s)
            if op == "fadd":
                env[res] = AdExpr.add(a, b)
            elif op == "fsub":
                env[res] = AdExpr.sub(a, b)
            elif op == "fmul":
                env[res] = AdExpr.mul(a, b)
            else:
                env[res] = AdExpr.mul(a, AdExpr.inv(b))
            continue
        m = fneg_re.match(line)
        if m:
            res, arg_s = m.groups()
            env[res] = AdExpr.neg(resolve(arg_s))
            continue
        m = call_re.match(line)
        if m:
            res, callee, args_str = m.groups()
            arg_toks = [seg.strip().split()[-1] for seg in args_str.split(",") if seg.strip()]
            base = callee.split(".")[1] if "." in callee else callee
            for prefix in ("fast_", "precise_"):
                if base.startswith(prefix):
                    base = base[len(prefix) :]
            if base in ("fma", "fmuladd") and len(arg_toks) == 3:
                env[res] = AdExpr.fma(resolve(arg_toks[0]), resolve(arg_toks[1]), resolve(arg_toks[2]))
            elif base == "exp" and len(arg_toks) == 1:
                env[res] = AdExpr.exp(resolve(arg_toks[0]))
            elif base == "rsqrt" and len(arg_toks) == 1:
                env[res] = AdExpr.rsqrt(resolve(arg_toks[0]))
            else:
                raise ValueError(f"unsupported AIR intrinsic call @{callee}")
            continue
        raise ValueError(f"unsupported AIR instruction line: {line!r}")

    return [resolve(f"%{name}" if not name.startswith("%") else name) for name in output_ssa]


def pair_ll_forward_backward(
    fwd_ll: str,
    bwd_ll: str,
    *,
    primal_names: list[str],
    cotan_names: list[str],
    param_names: list[str] | None = None,
    fwd_outputs: list[str],
    bwd_outputs: list[str],
) -> tuple[list[AdExpr], list[AdExpr]]:
    """Extract paired `(fwd_exprs, bwd_exprs)` from scalar forward and backward `.ll` IR."""
    vmap: dict[str, AdExpr] = {name: AdExpr.var(i) for i, name in enumerate(primal_names)}
    for i, name in enumerate(param_names or ()):
        vmap[name] = AdExpr.param(i)
    fwd_exprs = _extract_ll_scalar_exprs(fwd_ll, vmap, fwd_outputs)

    bwd_map = dict(vmap)
    for j, name in enumerate(cotan_names):
        bwd_map[name] = AdExpr.cotan(j)
    bwd_exprs = _extract_ll_scalar_exprs(bwd_ll, bwd_map, bwd_outputs)
    return fwd_exprs, bwd_exprs


def verify_dual_ad_lean(
    fwd: list[AdExpr],
    bwd: list[AdExpr],
    *,
    lean_dir: Path | None = None,
    timeout: float = 120.0,
) -> bool:
    """Invoke Lean `AIRLean.Prove.DualAd.checkAdjointEquiv` on `(fwd, bwd)`."""
    ldir = lean_dir or (REPO / "lean")
    fwd_lean = "[" + ", ".join(e.to_lean() for e in fwd) + "]"
    bwd_lean = "[" + ", ".join(e.to_lean() for e in bwd) + "]"
    snippet = (
        "import AIRLean.Prove.DualAd\n"
        "open AIRLean.Prove.DualAd\n"
        f"def _fwd : List AdExpr := {fwd_lean}\n"
        f"def _bwd : List AdExpr := {bwd_lean}\n"
        '#eval IO.println s!"DUAL_AD_OK:{checkAdjointEquiv _fwd _bwd}"\n'
    )
    cp = subprocess.run(
        ["lake", "env", "lean", "--stdin"],
        input=snippet,
        cwd=ldir,
        capture_output=True,
        text=True,
        timeout=timeout,
    )
    if cp.returncode != 0:
        raise RuntimeError(f"Lean DualAd check failed:\n{cp.stdout}\n{cp.stderr}")
    for line in cp.stdout.splitlines():
        if line.startswith("DUAL_AD_OK:"):
            return line.split(":", 1)[1].strip() == "true"
    raise RuntimeError(f"missing DUAL_AD_OK output from Lean:\n{cp.stdout}")


def verify_adjoint_pair(
    fwd: list[AdExpr],
    bwd: list[AdExpr],
    *,
    n_inputs: int,
    n_params: int = 0,
    seed: int = 0,
    run_lean: bool = True,
    lean_dir: Path | None = None,
) -> AdjointCheckResult:
    """Run float64 finite-difference pre-check followed by Lean `DualAd` verification."""
    rng = np.random.default_rng(seed + 101)
    params = rng.uniform(0.4, 1.6, size=(max(1, n_params),))

    def fwd_fn(x: np.ndarray) -> np.ndarray:
        return np.array([e.eval_f64(x, p=params) for e in fwd], dtype=np.float64)

    def bwd_fn(x: np.ndarray, v: np.ndarray) -> np.ndarray:
        return np.array([e.eval_f64(x, v=v, p=params) for e in bwd], dtype=np.float64)

    fd_ok, max_rel, max_abs = finite_diff_adjoint_check(
        fwd_fn, bwd_fn, n_inputs=n_inputs, n_outputs=len(fwd), seed=seed
    )
    if not run_lean:
        return AdjointCheckResult(
            equiv_tier=EQUIV_TIER_IDEAL_REAL,
            lean_verified=False,
            fd_passed=fd_ok,
            fd_max_rel_err=max_rel,
            fd_max_abs_err=max_abs,
            note="finite-difference only (Lean verification skipped)",
        )

    lean_ok = verify_dual_ad_lean(fwd, bwd, lean_dir=lean_dir)
    note = (
        "verified by Lean AIRLean.Prove.DualAd (ideal-real tier)"
        if lean_ok
        else "rejected by Lean AIRLean.Prove.DualAd (adjoint mismatch)"
    )
    return AdjointCheckResult(
        equiv_tier=EQUIV_TIER_IDEAL_REAL,
        lean_verified=lean_ok,
        fd_passed=fd_ok,
        fd_max_rel_err=max_rel,
        fd_max_abs_err=max_abs,
        note=note,
    )
