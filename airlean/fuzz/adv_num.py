"""Feedback-guided error-maximizing evolutionary numerical fuzzer (dev-only)."""
from __future__ import annotations

from collections.abc import Callable
from dataclasses import dataclass, field

import numpy as np

from . import dtypes as D


@dataclass
class AdversarialCandidate:
    inputs: np.ndarray
    dtype: str
    fitness: float
    max_abs_err: float
    max_rel_err: float
    max_ulp_err: float
    condition_number: float
    generation: int
    strategy: str
    meta: dict[str, object] = field(default_factory=dict)


def _as_storage(x: np.ndarray, dtype: str) -> np.ndarray:
    return D.round_to(np.asarray(x, dtype=np.float64), dtype)


def mutate_ieee_bits(
    arr: np.ndarray,
    dtype: str,
    rng: np.random.Generator,
    *,
    mantissa_flips: int = 2,
    exp_delta: int = 2,
    sign_flip_prob: float = 0.15,
    rate: float = 0.5,
) -> np.ndarray:
    if dtype not in D.FLOATS:
        raise ValueError(f"unsupported float dtype for bit mutation: {dtype!r}")
    base = _as_storage(arr, dtype)
    shape = base.shape
    flat = base.reshape(-1).copy()
    if flat.size == 0:
        return base
    mask = rng.random(flat.size) < max(0.0, min(1.0, rate))
    if not np.any(mask):
        mask[int(rng.integers(0, flat.size))] = True
    idxs = np.flatnonzero(mask)

    if dtype == "float16":
        ebits, mbits, shift, u_dt, f_dt = 5, 10, 0, np.uint16, np.float16
    elif dtype == "bfloat16":
        ebits, mbits, shift, u_dt, f_dt = 8, 7, 16, np.uint32, np.float32
    else:
        ebits, mbits, shift, u_dt, f_dt = 8, 23, 0, np.uint32, np.float32

    bits = flat.view(u_dt).copy()
    exp_mask, max_exp, mant_mask, s_shift = (1 << ebits) - 1, (1 << ebits) - 2, (1 << mbits) - 1, ebits + mbits
    for i in idxs:
        raw = int(bits[i]) >> shift
        sign, exp, mant = (raw >> s_shift) & 1, (raw >> mbits) & exp_mask, raw & mant_mask
        if exp == exp_mask:
            exp = max_exp
        if exp_delta > 0:
            exp = max(1, min(max_exp, exp + int(rng.integers(-exp_delta, exp_delta + 1))))
        for _ in range(max(0, mantissa_flips)):
            mant ^= 1 << int(rng.integers(0, mbits))
        if rng.random() < sign_flip_prob:
            sign ^= 1
        bits[i] = u_dt(((sign << s_shift) | (exp << mbits) | mant) << shift)
    return bits.view(f_dt).reshape(shape)


def make_cancellation_vectors(
    shape: tuple[int, ...],
    dtype: str,
    rng: np.random.Generator,
    *,
    shift_exponents: tuple[int, ...] | None = None,
    count: int = 6,
) -> list[np.ndarray]:
    exps = shift_exponents or (
        (5, 7, 8, 9, 10, 11) if dtype == "float16" else (4, 5, 6, 7, 8, 10) if dtype == "bfloat16" else (10, 12, 14, 16, 18, 20)
    )
    out: list[np.ndarray] = []
    n = int(np.prod(shape))
    for k in range(count):
        center = float(2.0 ** exps[k % len(exps)])
        if k % 2 == 0:
            vec = center + rng.uniform(-1.0, 1.0, size=shape)
        else:
            vals, half = np.empty(n, dtype=np.float64), n // 2
            base = rng.uniform(0.5, 1.5, size=half) * center
            vals[:half], vals[half : 2 * half] = base, -base + rng.uniform(-1e-3, 1e-3, size=half)
            if n % 2 == 1:
                vals[-1] = float(rng.uniform(-1.0, 1.0))
            vec = vals.reshape(shape)
        out.append(_as_storage(vec, dtype))
    return out


def make_absorption_vectors(
    shape: tuple[int, ...], dtype: str, rng: np.random.Generator, *, count: int = 4
) -> list[np.ndarray]:
    u, out, n = D.u(dtype), [], int(np.prod(shape))
    for k in range(count):
        scale = float(2.0 ** (2 * (k + 1)))
        tiny = max(D.min_normal(dtype) * 4.0, scale * u * 0.25)
        vals = np.full(n, tiny, dtype=np.float64)
        if n > 0:
            vals[0] = scale
        if n > 2:
            vals[1:] *= rng.uniform(0.5, 0.9, size=n - 1)
        out.append(_as_storage(vals.reshape(shape), dtype))
    return out


def estimate_condition_number(
    fn_ref: Callable[[np.ndarray], np.ndarray],
    x: np.ndarray,
    *,
    rel_step: float = 1e-6,
    rng: np.random.Generator | None = None,
) -> float:
    x64 = np.asarray(x, dtype=np.float64)
    if x64.size == 0:
        return 1.0
    y0 = np.asarray(fn_ref(x64), dtype=np.float64)
    if not np.all(np.isfinite(y0)):
        return float("inf")
    if rng is None:
        alt = np.where((np.arange(x64.size) % 2) == 0, 1.0, -1.0).reshape(x64.shape)
        probes = [alt, np.ones_like(x64)] if x64.size > 1 else [np.ones_like(x64)]
    else:
        probes = [rng.standard_normal(size=x64.shape)]
    x_norm = float(np.linalg.norm(x64))
    h, denom, best = rel_step * max(1.0, x_norm), max(float(np.linalg.norm(y0)), 1e-30), 1.0
    for d in probes:
        dn = float(np.linalg.norm(d))
        if dn == 0.0:
            continue
        ud = d / dn
        yp, ym = np.asarray(fn_ref(x64 + h * ud), dtype=np.float64), np.asarray(fn_ref(x64 - h * ud), dtype=np.float64)
        if not (np.all(np.isfinite(yp)) and np.all(np.isfinite(ym))):
            return float("inf")
        best = max(best, (max(x_norm, 1e-30) * float(np.linalg.norm((yp - ym) / (2.0 * h)))) / denom)
    return best


def fpcc_fitness(
    got: np.ndarray, ref: np.ndarray, dtype: str, cond: float, *, cond_weight: float = 0.25
) -> tuple[float, float, float, float]:
    g64, r64 = np.asarray(got, dtype=np.float64), np.asarray(ref, dtype=np.float64)
    if g64.shape != r64.shape or g64.size == 0:
        return 0.0, 0.0, 0.0, 0.0
    if np.any((np.isnan(g64) != np.isnan(r64)) | (np.isinf(g64) != np.isinf(r64))):
        return 1e18, float("inf"), float("inf"), float("inf")
    fin = np.isfinite(g64) & np.isfinite(r64)
    if not np.any(fin):
        return 0.0, 0.0, 0.0, 0.0
    abs_err = np.abs(g64[fin] - r64[fin])
    max_abs = float(np.max(abs_err))
    max_rel = float(np.max(abs_err / np.maximum(np.abs(r64[fin]), D.min_normal(dtype))))
    max_ulp = float(np.max(abs_err / np.maximum(D.ulp(r64[fin], dtype), D.min_subnormal(dtype))))
    cbonus = cond_weight * float(np.log1p(min(cond, 1e15))) if np.isfinite(cond) else 50.0
    return float(np.log1p(max_ulp)) + float(np.log1p(max_rel * 1e6)) + cbonus, max_abs, max_rel, max_ulp


def evolve_numerical_witness(
    fn_low: Callable[[np.ndarray], np.ndarray],
    fn_ref: Callable[[np.ndarray], np.ndarray],
    shape: tuple[int, ...],
    dtype: str = "float32",
    *,
    pop_size: int = 16,
    generations: int = 8,
    seed: int = 0,
    mode: str = "mixed",
    top_k: int = 5,
) -> list[AdversarialCandidate]:
    if dtype not in D.FLOATS:
        raise ValueError(f"unsupported float dtype: {dtype!r}")
    rng = np.random.default_rng(seed)
    seeds: list[tuple[np.ndarray, str]] = []
    if mode in ("mixed", "cancellation"):
        seeds.extend((v, "cancellation-seed") for v in make_cancellation_vectors(shape, dtype, rng, count=max(2, pop_size // 3)))
    if mode in ("mixed", "absorption"):
        seeds.extend((v, "absorption-seed") for v in make_absorption_vectors(shape, dtype, rng, count=max(2, pop_size // 4)))
    while len(seeds) < pop_size:
        seeds.append((_as_storage(rng.standard_normal(size=shape) * (2.0 ** int(rng.integers(-4, 8))), dtype), "random-seed"))
    seeds = seeds[:pop_size]

    def evaluate(vec: np.ndarray, gen: int, strat: str) -> AdversarialCandidate:
        xl = _as_storage(vec, dtype)
        x64 = xl.astype(np.float64)
        got, ref = np.asarray(fn_low(xl), dtype=np.float64), np.asarray(fn_ref(x64), dtype=np.float64)
        cond = estimate_condition_number(fn_ref, x64, rng=rng)
        fit, ma, mr, mu = fpcc_fitness(got, ref, dtype, cond)
        return AdversarialCandidate(xl, dtype, fit, ma, mr, mu, cond, gen, strat)

    pop = sorted((evaluate(v, 0, s) for v, s in seeds), key=lambda c: c.fitness, reverse=True)
    archive, elite_n = list(pop), max(2, pop_size // 4)
    for gen in range(1, generations + 1):
        elites = pop[:elite_n]
        nxt = list(elites)
        while len(nxt) < pop_size:
            p = elites[int(rng.integers(0, len(elites)))]
            ch = int(rng.integers(0, 3))
            if ch == 0:
                arr, strat = mutate_ieee_bits(p.inputs, dtype, rng, mantissa_flips=int(rng.integers(1, 4)), exp_delta=int(rng.integers(0, 4))), "ieee-bitflip"
            elif ch == 1:
                se = 7 if dtype in ("float16", "bfloat16") else 14
                arr, strat = _as_storage(p.inputs.astype(np.float64) + float(2.0 ** int(rng.integers(max(2, se - 3), se + 3))), dtype), "constant-shift"
            else:
                other = elites[int(rng.integers(0, len(elites)))]
                arr = mutate_ieee_bits(np.where(rng.random(size=shape) < 0.5, p.inputs, other.inputs), dtype, rng, mantissa_flips=1, exp_delta=1, sign_flip_prob=0.05)
                strat = "crossover-bitflip"
            cand = evaluate(arr, gen, strat)
            nxt.append(cand)
            archive.append(cand)
        pop = sorted(nxt, key=lambda c: c.fitness, reverse=True)[:pop_size]

    archive.sort(key=lambda c: (c.fitness, c.max_ulp_err, c.max_abs_err), reverse=True)
    deduped, seen = [], set()
    for c in archive:
        if (k := c.inputs.tobytes()) not in seen:
            seen.add(k)
            deduped.append(c)
        if len(deduped) >= top_k:
            break
    return deduped
