"""Zeller ddmin 1-minimal promotion auto-blame shim certified by `wavecheck blame_cert`."""
from __future__ import annotations

from collections.abc import Callable, Sequence
from dataclasses import make_dataclass, replace
from fractions import Fraction

import numpy as np

from airlean.lean import wavecheck

BlameCertificate = make_dataclass(
    "BlameCertificate",
    [("tol", Fraction), ("base_err", Fraction), ("blame_set", tuple[int, ...]), ("promoted_err", Fraction),
     ("drop_evals", tuple[tuple[int, Fraction], ...]), ("eval_count", int, 0), ("lean_verified", bool, False)],
    frozen=True,
)

def _to_fraction(val: int | float | Fraction) -> Fraction:
    if isinstance(val, (Fraction, int)):
        return Fraction(val)
    if not np.isfinite(val):
        raise ValueError(f"non-finite counterfactual error: {val!r}")
    return Fraction(float(val))

def ddmin_promotion_set(
    sites: Sequence[int], eval_err: Callable[[tuple[int, ...]], int | float | Fraction], tol: int | float | Fraction,
) -> tuple[list[int], dict[tuple[int, ...], Fraction]]:
    tol_q, universe, cache = _to_fraction(tol), sorted({int(s) for s in sites}), {}
    def query(sub: Sequence[int]) -> Fraction:
        k = tuple(sorted({int(s) for s in sub}))
        return cache[k] if k in cache else cache.setdefault(k, _to_fraction(eval_err(k)))
    if query(()) <= tol_q:
        return [], cache
    if query(universe) > tol_q:
        raise ValueError(f"promoting all {len(universe)} sites exceeds tol={float(tol_q):.6g}")
    cur, n = list(universe), 2
    while len(cur) >= 2:
        sz = (len(cur) + n - 1) // n
        chunks = [cur[i : i + sz] for i in range(0, len(cur), sz)]
        comps = ([s for j, o in enumerate(chunks) if j != i for s in o] for i in range(len(chunks)))
        if (hit := next((ch for ch in chunks if query(ch) <= tol_q), None)) is not None:
            cur, n = list(hit), 2
        elif (comp := next((c for c in comps if query(c) <= tol_q), None)) is not None:
            cur, n = comp, max(n - 1, 2)
        elif n >= len(cur):
            break
        else:
            n = min(len(cur), 2 * n)
    i = 0
    while i < len(cur):
        if query(without := cur[:i] + cur[i + 1 :]) <= tol_q:
            cur = without
        else:
            i += 1
    return cur, cache

def verify_blame_cert_lean(cert: BlameCertificate, **_kw: object) -> bool:
    q = lambda f: [f.numerator, f.denominator]
    return bool(wavecheck.ask(
        "blame_cert", tol=q(cert.tol), base_err=q(cert.base_err), blame_set=list(cert.blame_set),
        promoted_err=q(cert.promoted_err), drop_evals=[[s, q(e)] for s, e in cert.drop_evals],
    ).get("valid", False))

def build_blame_certificate(
    sites: Sequence[int], eval_err: Callable[[tuple[int, ...]], int | float | Fraction],
    tol: int | float | Fraction, *, verify_lean: bool = False, **_kw: object,
) -> BlameCertificate:
    tol_q = _to_fraction(tol)
    blame_list, cache = ddmin_promotion_set(sites, eval_err, tol_q)
    query = lambda sub: cache.setdefault(tuple(sorted(sub)), _to_fraction(eval_err(tuple(sorted(sub)))))
    bt = tuple(blame_list)
    cert = BlameCertificate(tol_q, query(()), bt, query(bt),
                            tuple((s, query(tuple(x for x in bt if x != s))) for s in bt), len(cache), False)
    return replace(cert, lean_verified=verify_blame_cert_lean(cert)) if verify_lean else cert

def simulate_mixed_precision_sites(
    ops: Sequence[tuple[int, str, Callable[..., np.ndarray]]], inputs: dict[str, np.ndarray],
    promoted_sites: Sequence[int], *, low_dtype: np.dtype = np.dtype(np.float16),
) -> dict[str, np.ndarray]:
    promoted, env = set(promoted_sites), {k: np.asarray(v) for k, v in inputs.items()}
    for site_id, out_name, fn in ops:
        dt = np.dtype(np.float32) if site_id in promoted else low_dtype
        env[out_name] = np.asarray(fn(env, lambda v, d=dt: np.asarray(v, dtype=d)), dtype=dt)
    return env
