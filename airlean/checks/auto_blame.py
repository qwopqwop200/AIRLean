"""Zeller ddmin 1-minimal promotion auto-blame searcher certified by `wavecheck blame_cert`."""
from __future__ import annotations

from collections.abc import Callable, Sequence
from dataclasses import dataclass
from fractions import Fraction

import numpy as np

from airlean.lean import wavecheck


@dataclass(frozen=True)
class BlameCertificate:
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
        raise ValueError(f"non-finite counterfactual error: {val!r}")
    return Fraction(float(val))


def ddmin_promotion_set(
    sites: Sequence[int], eval_err: Callable[[tuple[int, ...]], int | float | Fraction], tol: int | float | Fraction,
) -> tuple[list[int], dict[tuple[int, ...], Fraction]]:
    """Find a 1-minimal promotion subset `S* ⊆ sites` with `eval_err(S*) <= tol` via ddmin."""
    tol_q = _to_fraction(tol)
    universe = sorted({int(s) for s in sites})
    cache: dict[tuple[int, ...], Fraction] = {}

    def query(sub: Sequence[int]) -> Fraction:
        key = tuple(sorted({int(s) for s in sub}))
        if key not in cache:
            cache[key] = _to_fraction(eval_err(key))
        return cache[key]

    if query(()) <= tol_q:
        return [], cache
    if query(universe) > tol_q:
        raise ValueError(f"promoting all {len(universe)} sites exceeds tol={float(tol_q):.6g}")

    cur, n = list(universe), 2
    while len(cur) >= 2:
        sz = (len(cur) + n - 1) // n
        chunks = [cur[i : i + sz] for i in range(0, len(cur), sz)]
        hit = next((list(ch) for ch in chunks if query(ch) <= tol_q), None)
        if hit is not None:
            cur, n = hit, 2
            continue
        comp_hit = next(
            ([s for j, o in enumerate(chunks) if j != i for s in o]
             for i in range(len(chunks))
             if query([s for j, o in enumerate(chunks) if j != i for s in o]) <= tol_q),
            None,
        )
        if comp_hit is not None:
            cur, n = comp_hit, max(n - 1, 2)
            continue
        if n >= len(cur):
            break
        n = min(len(cur), 2 * n)

    i = 0
    while i < len(cur):
        without = cur[:i] + cur[i + 1 :]
        if query(without) <= tol_q:
            cur = without
        else:
            i += 1
    return cur, cache


def verify_blame_cert_lean(cert: BlameCertificate, **_kw: object) -> bool:
    """Certify `cert` directly in compiled Lean (`wavecheck blame_cert`)."""
    ans = wavecheck.ask(
        "blame_cert",
        tol=[cert.tol.numerator, cert.tol.denominator],
        base_err=[cert.base_err.numerator, cert.base_err.denominator],
        blame_set=list(cert.blame_set),
        promoted_err=[cert.promoted_err.numerator, cert.promoted_err.denominator],
        drop_evals=[[s, [e.numerator, e.denominator]] for s, e in cert.drop_evals],
    )
    return bool(ans.get("valid", False))


def build_blame_certificate(
    sites: Sequence[int], eval_err: Callable[[tuple[int, ...]], int | float | Fraction],
    tol: int | float | Fraction, *, verify_lean: bool = False, **_kw: object,
) -> BlameCertificate:
    tol_q = _to_fraction(tol)
    blame_list, cache = ddmin_promotion_set(sites, eval_err, tol_q)

    def query(sub: Sequence[int]) -> Fraction:
        key = tuple(sorted({int(s) for s in sub}))
        if key not in cache:
            cache[key] = _to_fraction(eval_err(key))
        return cache[key]

    bt = tuple(blame_list)
    cert = BlameCertificate(
        tol=tol_q, base_err=query(()), blame_set=bt, promoted_err=query(bt),
        drop_evals=tuple((s, query(tuple(x for x in bt if x != s))) for s in bt),
        eval_count=len(cache), lean_verified=False,
    )
    if verify_lean:
        ok = verify_blame_cert_lean(cert)
        cert = BlameCertificate(cert.tol, cert.base_err, cert.blame_set, cert.promoted_err,
                                cert.drop_evals, cert.eval_count, ok)
    return cert


def simulate_mixed_precision_sites(
    ops: Sequence[tuple[int, str, Callable[..., np.ndarray]]], inputs: dict[str, np.ndarray],
    promoted_sites: Sequence[int], *, low_dtype: np.dtype = np.dtype(np.float16),
) -> dict[str, np.ndarray]:
    promoted = set(promoted_sites)
    env: dict[str, np.ndarray] = {k: np.asarray(v) for k, v in inputs.items()}
    for site_id, out_name, fn in ops:
        dt = np.dtype(np.float32) if site_id in promoted else low_dtype
        env[out_name] = np.asarray(fn(env, lambda v, d=dt: np.asarray(v, dtype=d)), dtype=dt)
    return env
