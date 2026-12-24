"""Shipped Zeller delta-debugging (`ddmin`) searcher for counterfactual 1-minimal
FP16/BF16-to-FP32 promotion auto-blame certificates (`AIRLean.Nan.BlameCert`).

Given a set of candidate low-precision instruction sites `S` and an error oracle
`eval_err(promoted_sites) -> Fraction | float`, this module:
1. Searches for a **1-minimal** promotion subset `S* ⊆ S` (`ddmin_promotion_set`) such that:
   - promoting `S*` achieves `err(S*) <= tol` (sufficiency), and
   - dropping any single site `l in S*` fails `err(S* \\ {l}) > tol` (1-minimality).
2. Packages exact rational (`Fraction`) counterfactual evaluations into a `BlameCertificate`.
3. Invokes Lean (`AIRLean.Nan.BlameCert.checkBlameCert`) to certify `S*` (`verify_blame_cert_lean`).

Python searches, Lean decides.
"""
from __future__ import annotations

import subprocess
from collections.abc import Callable, Sequence
from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path

import numpy as np

from airlean.paths import REPO


@dataclass(frozen=True)
class BlameCertificate:
    """Exact-rational counterfactual 1-minimal promotion certificate matching
    `AIRLean.Nan.BlameCert.BlameCert`."""

    tol: Fraction
    base_err: Fraction
    blame_set: tuple[int, ...]
    promoted_err: Fraction
    drop_evals: tuple[tuple[int, Fraction], ...]
    eval_count: int = 0
    lean_verified: bool = False


def _to_fraction(val: int | float | Fraction) -> Fraction:
    if isinstance(val, Fraction):
        return val
    if isinstance(val, int):
        return Fraction(val)
    if not np.isfinite(val):
        raise ValueError(f"non-finite counterfactual error cannot be certified: {val!r}")
    return Fraction(float(val))


def _dedup_sorted(sites: Sequence[int]) -> list[int]:
    return sorted({int(s) for s in sites})


def ddmin_promotion_set(
    sites: Sequence[int],
    eval_err: Callable[[tuple[int, ...]], int | float | Fraction],
    tol: int | float | Fraction,
) -> tuple[list[int], dict[tuple[int, ...], Fraction]]:
    """Find a 1-minimal promotion subset `S* ⊆ sites` with `eval_err(S*) <= tol` via Zeller's
    `ddmin` algorithm with memoized counterfactual evaluations.

    Returns `(blame_set, eval_cache)`. Raises `ValueError` if even promoting ALL `sites` fails
    to bring the error within `tol`.
    """
    tol_q = _to_fraction(tol)
    universe = _dedup_sorted(sites)
    cache: dict[tuple[int, ...], Fraction] = {}

    def query(subset: Sequence[int]) -> Fraction:
        key = tuple(_dedup_sorted(subset))
        if key not in cache:
            cache[key] = _to_fraction(eval_err(key))
        return cache[key]

    def passes(subset: Sequence[int]) -> bool:
        return query(subset) <= tol_q

    # Baseline already within tolerance -> empty 1-minimal blame set
    if passes(()):
        return [], cache

    if not passes(universe):
        raise ValueError(
            f"promoting all {len(universe)} sites still exceeds tol={float(tol_q):.6g} "
            f"(err={float(query(universe)):.6g})"
        )

    current = list(universe)
    n = 2
    while len(current) >= 2:
        chunk_size = (len(current) + n - 1) // n
        chunks = [current[i : i + chunk_size] for i in range(0, len(current), chunk_size)]
        reduced = False

        # Try individual chunks first (fast coarse reduction)
        for ch in chunks:
            if passes(ch):
                current = list(ch)
                n = 2
                reduced = True
                break
        if reduced:
            continue

        # Try complements (dropping one chunk at a time)
        for idx, ch in enumerate(chunks):
            comp = [s for j, other in enumerate(chunks) if j != idx for s in other]
            if passes(comp):
                current = comp
                n = max(n - 1, 2)
                reduced = True
                break
        if reduced:
            continue

        if n >= len(current):
            break
        n = min(len(current), 2 * n)

    # Final 1-minimality sweep guaranteeing every l in current is strictly necessary
    i = 0
    while i < len(current):
        without = current[:i] + current[i + 1 :]
        if passes(without):
            current = without
        else:
            i += 1

    return current, cache


def build_blame_certificate(
    sites: Sequence[int],
    eval_err: Callable[[tuple[int, ...]], int | float | Fraction],
    tol: int | float | Fraction,
    *,
    verify_lean: bool = False,
    lean_dir: Path | None = None,
) -> BlameCertificate:
    """Search for a 1-minimal promotion set `S*` and package all counterfactual evaluations
    into a `BlameCertificate` (optionally certifying it in Lean)."""
    tol_q = _to_fraction(tol)
    blame_list, cache = ddmin_promotion_set(sites, eval_err, tol_q)

    def query(subset: Sequence[int]) -> Fraction:
        key = tuple(_dedup_sorted(subset))
        if key not in cache:
            cache[key] = _to_fraction(eval_err(key))
        return cache[key]

    base_err = query(())
    blame_tuple = tuple(blame_list)
    promoted_err = query(blame_tuple)
    drop_evals = tuple(
        (site, query(tuple(s for s in blame_tuple if s != site))) for site in blame_tuple
    )
    cert = BlameCertificate(
        tol=tol_q,
        base_err=base_err,
        blame_set=blame_tuple,
        promoted_err=promoted_err,
        drop_evals=drop_evals,
        eval_count=len(cache),
        lean_verified=False,
    )
    if verify_lean:
        ok = verify_blame_cert_lean(cert, lean_dir=lean_dir)
        cert = BlameCertificate(
            tol=cert.tol,
            base_err=cert.base_err,
            blame_set=cert.blame_set,
            promoted_err=cert.promoted_err,
            drop_evals=cert.drop_evals,
            eval_count=cert.eval_count,
            lean_verified=ok,
        )
    return cert


def _frac_to_lean(q: Fraction) -> str:
    if q.denominator == 1:
        return f"({q.numerator} : Rat)"
    return f"(({q.numerator} : Rat) / ({q.denominator} : Rat))"


def verify_blame_cert_lean(
    cert: BlameCertificate,
    *,
    lean_dir: Path | None = None,
    timeout: float = 120.0,
) -> bool:
    """Invoke Lean `AIRLean.Nan.BlameCert.checkBlameCert` to certify `cert`."""
    ldir = lean_dir or (REPO / "lean")
    blame_s = "[" + ", ".join(str(s) for s in cert.blame_set) + "]"
    drops_s = (
        "["
        + ", ".join(f"({site}, {_frac_to_lean(err)})" for site, err in cert.drop_evals)
        + "]"
    )
    snippet = (
        "import AIRLean.Nan.BlameCert\n"
        "open AIRLean.Nan.BlameCert\n"
        "def _cert : BlameCert := {\n"
        f"  tol := {_frac_to_lean(cert.tol)},\n"
        f"  baseErr := {_frac_to_lean(cert.base_err)},\n"
        f"  blameSet := {blame_s},\n"
        f"  promotedErr := {_frac_to_lean(cert.promoted_err)},\n"
        f"  dropEvals := {drops_s}\n"
        "}\n"
        '#eval IO.println s!"BLAME_CERT_OK:{checkBlameCert _cert}"\n'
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
        raise RuntimeError(f"Lean BlameCert check failed:\n{cp.stdout}\n{cp.stderr}")
    for line in cp.stdout.splitlines():
        if line.startswith("BLAME_CERT_OK:"):
            return line.split(":", 1)[1].strip() == "true"
    raise RuntimeError(f"missing BLAME_CERT_OK output from Lean:\n{cp.stdout}")


def simulate_mixed_precision_sites(
    ops: Sequence[tuple[int, str, Callable[..., np.ndarray]]],
    inputs: dict[str, np.ndarray],
    promoted_sites: Sequence[int],
    *,
    low_dtype: np.dtype = np.dtype(np.float16),
) -> dict[str, np.ndarray]:
    """Deterministic counterfactual mixed-precision evaluator for a sequence of named SSA ops.

    Each entry in `ops` is `(site_id, out_name, fn)` where `fn(env, cast)` computes `out_name`
    using `cast(arr)` — which rounds to `float32` if `site_id in promoted_sites`, else `low_dtype`.
    """
    promoted = set(promoted_sites)
    env: dict[str, np.ndarray] = {k: np.asarray(v) for k, v in inputs.items()}
    for site_id, out_name, fn in ops:
        target_dt = np.dtype(np.float32) if site_id in promoted else low_dtype

        def _cast(val: np.ndarray | float, dt: np.dtype = target_dt) -> np.ndarray:
            return np.asarray(val, dtype=dt)

        env[out_name] = np.asarray(fn(env, _cast), dtype=target_dt)
    return env
