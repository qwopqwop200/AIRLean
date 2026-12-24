"""Feedback-guided error-maximizing evolutionary numerical fuzzer (dev-only).

Generates adversarial floating-point inputs designed to trigger catastrophic cancellation,
weight-update absorption, and high-condition-number numerical divergence in GPU kernels:
* IEEE-754 mantissa & exponent bit-level mutation (`mutate_ieee_bits`) for `float32`,
  `float16`, and `bfloat16`;
* Constant-shifted catastrophic cancellation vector generators (`make_cancellation_vectors`,
  e.g., `C + delta_i` with `C >> |delta_i|` to break naive one-pass variance `E[x^2] - E[x]^2`
  and unshifted reductions);
* Absorption vector generators (`make_absorption_vectors`, e.g., large accumulator `a` paired
  with tiny nonzero updates `b` below half-ULP of `a`);
* FPCC-style local condition-number fitness signal (`estimate_condition_number`, `fpcc_fitness`)
  combining observed relative/ULP error with estimated input sensitivity `|x| * |f'(x)| / |f(x)|`;
* Deterministic evolutionary search (`evolve_numerical_witness`) returning ranked candidate
  witnesses for downstream Lean certification (`CancelCert` / `FpCert` / `CrossFrameworkGate`).

Python searches, Lean decides: this module only proposes candidate inputs and never promotes
a finding to CONFIRMED or DEFINITE on its own.
"""
from __future__ import annotations

from collections.abc import Callable
from dataclasses import dataclass, field

import numpy as np

from . import dtypes as D


@dataclass
class AdversarialCandidate:
    """One ranked adversarial numerical witness discovered by evolutionary search."""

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
    """Round an array to the exact host storage representation of `dtype`."""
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
    """Apply IEEE-754 mantissa, exponent, and sign-bit mutations to `arr` in `dtype`.

    Preserves finite values (clamping exponent bits strictly below the Inf/NaN all-ones
    exponent) so mutated inputs remain valid finite numerical test cases.
    """
    if dtype not in D.FLOATS:
        raise ValueError(f"unsupported float dtype for bit mutation: {dtype!r}")

    base = _as_storage(arr, dtype)
    shape = base.shape
    flat = base.reshape(-1).copy()
    n = flat.size
    if n == 0:
        return base

    mask = rng.random(n) < max(0.0, min(1.0, rate))
    if not np.any(mask):
        mask[int(rng.integers(0, n))] = True
    idxs = np.flatnonzero(mask)

    if dtype == "float16":
        bits = flat.view(np.uint16).copy()
        exp_bits, mant_bits = 5, 10
        max_exp = (1 << exp_bits) - 2
        mant_mask = (1 << mant_bits) - 1
        sign_shift = exp_bits + mant_bits
        for i in idxs:
            b = int(bits[i])
            sign = (b >> sign_shift) & 1
            exp = (b >> mant_bits) & ((1 << exp_bits) - 1)
            mant = b & mant_mask
            if exp == (1 << exp_bits) - 1:
                exp = max_exp
            if exp_delta > 0:
                delta = int(rng.integers(-exp_delta, exp_delta + 1))
                exp = max(1, min(max_exp, exp + delta))
            for _ in range(max(0, mantissa_flips)):
                bit = int(rng.integers(0, mant_bits))
                mant ^= 1 << bit
            if rng.random() < sign_flip_prob:
                sign ^= 1
            bits[i] = np.uint16((sign << sign_shift) | (exp << mant_bits) | mant)
        return bits.view(np.float16).reshape(shape)

    # float32 and bfloat16 (bfloat16 is stored in the top 16 bits of float32)
    bits32 = flat.view(np.uint32).copy()
    is_bf16 = dtype == "bfloat16"
    exp_bits = 8
    mant_bits = 7 if is_bf16 else 23
    shift = 16 if is_bf16 else 0
    max_exp = (1 << exp_bits) - 2
    mant_mask = (1 << mant_bits) - 1
    sign_shift = exp_bits + mant_bits

    for i in idxs:
        raw = int(bits32[i]) >> shift
        sign = (raw >> sign_shift) & 1
        exp = (raw >> mant_bits) & ((1 << exp_bits) - 1)
        mant = raw & mant_mask
        if exp == (1 << exp_bits) - 1:
            exp = max_exp
        if exp_delta > 0:
            delta = int(rng.integers(-exp_delta, exp_delta + 1))
            exp = max(1, min(max_exp, exp + delta))
        for _ in range(max(0, mantissa_flips)):
            bit = int(rng.integers(0, mant_bits))
            mant ^= 1 << bit
        if rng.random() < sign_flip_prob:
            sign ^= 1
        mutated = (sign << sign_shift) | (exp << mant_bits) | mant
        bits32[i] = np.uint32(mutated << shift)
    return bits32.view(np.float32).reshape(shape)


def make_cancellation_vectors(
    shape: tuple[int, ...],
    dtype: str,
    rng: np.random.Generator,
    *,
    shift_exponents: tuple[int, ...] | None = None,
    count: int = 6,
) -> list[np.ndarray]:
    """Generate constant-shifted vectors `C + delta` that induce catastrophic cancellation.

    For naive variance `E[x^2] - E[x]^2`, `C = 2^e` with `|delta| ~ 1` forces `C^2` to absorb
    low-order variance bits in `float16`/`bfloat16`/`float32`, triggering severe relative error
    or negative variance.
    """
    if shift_exponents is None:
        if dtype == "float16":
            shift_exponents = (5, 7, 8, 9, 10, 11)
        elif dtype == "bfloat16":
            shift_exponents = (4, 5, 6, 7, 8, 10)
        else:
            shift_exponents = (10, 12, 14, 16, 18, 20)

    out: list[np.ndarray] = []
    for k in range(count):
        e = shift_exponents[k % len(shift_exponents)]
        center = float(2.0**e)
        if k % 2 == 0:
            # Small zero-mean perturbation around large constant C
            deltas = rng.uniform(-1.0, 1.0, size=shape)
            vec = center + deltas
        else:
            # Alternating +/- nearly-cancelling pairs + small residual
            n = int(np.prod(shape))
            vals = np.empty(n, dtype=np.float64)
            half = n // 2
            base = rng.uniform(0.5, 1.5, size=half) * center
            vals[:half] = base
            vals[half : 2 * half] = -base + rng.uniform(-1e-3, 1e-3, size=half)
            if n % 2 == 1:
                vals[-1] = float(rng.uniform(-1.0, 1.0))
            vec = vals.reshape(shape)
        out.append(_as_storage(vec, dtype))
    return out


def make_absorption_vectors(
    shape: tuple[int, ...],
    dtype: str,
    rng: np.random.Generator,
    *,
    count: int = 4,
) -> list[np.ndarray]:
    """Generate `(large_accumulator, sub_half_ulp_update)` vectors that trigger absorption."""
    u = D.u(dtype)
    out: list[np.ndarray] = []
    n = int(np.prod(shape))
    for k in range(count):
        scale = float(2.0 ** (2 * (k + 1)))
        # Ensure update magnitude is strictly below half-ULP (u * scale) while still normal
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
    """Estimate local FPCC condition number `||x|| * ||J(x) d|| / (||f(x)|| * ||d||)` via
    central finite differences along a deterministic unit probe direction."""
    x64 = np.asarray(x, dtype=np.float64)
    if x64.size == 0:
        return 1.0
    y0 = np.asarray(fn_ref(x64), dtype=np.float64)
    if not np.all(np.isfinite(y0)):
        return float("inf")

    if rng is None:
        # Use a deterministic alternating-sign probe (avoiding the constant-shift nullspace of
        # translation-invariant ops like variance, softmax, and layer normalization) plus ones.
        n = x64.size
        alt = np.where((np.arange(n) % 2) == 0, 1.0, -1.0).reshape(x64.shape)
        probes = [alt, np.ones_like(x64, dtype=np.float64)] if n > 1 else [np.ones_like(x64, dtype=np.float64)]
    else:
        probes = [rng.standard_normal(size=x64.shape)]

    x_norm = float(np.linalg.norm(x64))
    h = rel_step * max(1.0, x_norm)
    y_norm = float(np.linalg.norm(y0))
    denom = max(y_norm, 1e-30)

    best_cond = 1.0
    for direction in probes:
        d_norm = float(np.linalg.norm(direction))
        if d_norm == 0.0:
            continue
        unit_d = direction / d_norm
        y_plus = np.asarray(fn_ref(x64 + h * unit_d), dtype=np.float64)
        y_minus = np.asarray(fn_ref(x64 - h * unit_d), dtype=np.float64)
        if not (np.all(np.isfinite(y_plus)) and np.all(np.isfinite(y_minus))):
            return float("inf")
        jvp_norm = float(np.linalg.norm((y_plus - y_minus) / (2.0 * h)))
        cond = (max(x_norm, 1e-30) * jvp_norm) / denom
        best_cond = max(best_cond, cond)
    return best_cond


def fpcc_fitness(
    got: np.ndarray,
    ref: np.ndarray,
    dtype: str,
    cond: float,
    *,
    cond_weight: float = 0.25,
) -> tuple[float, float, float, float]:
    """Compute `(fitness, max_abs_err, max_rel_err, max_ulp_err)` combining observed error with
    log-scaled FPCC condition number so evolution climbs ill-conditioned basins even before
    error spikes discontinuously."""
    g64 = np.asarray(got, dtype=np.float64)
    r64 = np.asarray(ref, dtype=np.float64)
    if g64.shape != r64.shape or g64.size == 0:
        return 0.0, 0.0, 0.0, 0.0

    special_mismatch = (np.isnan(g64) != np.isnan(r64)) | (
        np.isinf(g64) != np.isinf(r64)
    )
    if np.any(special_mismatch):
        return 1e18, float("inf"), float("inf"), float("inf")

    fin = np.isfinite(g64) & np.isfinite(r64)
    if not np.any(fin):
        return 0.0, 0.0, 0.0, 0.0

    abs_err = np.abs(g64[fin] - r64[fin])
    max_abs = float(np.max(abs_err))
    rel_denom = np.maximum(np.abs(r64[fin]), D.min_normal(dtype))
    max_rel = float(np.max(abs_err / rel_denom))
    ulps = D.ulp(r64[fin], dtype)
    max_ulp = float(np.max(abs_err / np.maximum(ulps, D.min_subnormal(dtype))))

    cond_bonus = cond_weight * float(np.log1p(min(cond, 1e15))) if np.isfinite(cond) else 50.0
    fitness = float(np.log1p(max_ulp)) + float(np.log1p(max_rel * 1e6)) + cond_bonus
    return fitness, max_abs, max_rel, max_ulp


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
    """Run feedback-guided evolutionary numerical fuzzing and return top-`top_k` candidates.

    `mode`: `"mixed"` (default: cancellation + absorption + uniform), `"cancellation"`,
    `"absorption"`, or `"bitflip"`.
    """
    if dtype not in D.FLOATS:
        raise ValueError(f"unsupported float dtype: {dtype!r}")
    rng = np.random.default_rng(seed)

    # Seed initial population with targeted numerical-pathology generators
    seeds: list[tuple[np.ndarray, str]] = []
    if mode in ("mixed", "cancellation"):
        for v in make_cancellation_vectors(shape, dtype, rng, count=max(2, pop_size // 3)):
            seeds.append((v, "cancellation-seed"))
    if mode in ("mixed", "absorption"):
        for v in make_absorption_vectors(shape, dtype, rng, count=max(2, pop_size // 4)):
            seeds.append((v, "absorption-seed"))
    while len(seeds) < pop_size:
        raw = rng.standard_normal(size=shape) * (2.0 ** int(rng.integers(-4, 8)))
        seeds.append((_as_storage(raw, dtype), "random-seed"))
    seeds = seeds[:pop_size]

    def evaluate(vec: np.ndarray, gen: int, strat: str) -> AdversarialCandidate:
        x_low = _as_storage(vec, dtype)
        x64 = x_low.astype(np.float64)
        got = np.asarray(fn_low(x_low), dtype=np.float64)
        ref = np.asarray(fn_ref(x64), dtype=np.float64)
        cond = estimate_condition_number(fn_ref, x64, rng=rng)
        fit, m_abs, m_rel, m_ulp = fpcc_fitness(got, ref, dtype, cond)
        return AdversarialCandidate(
            inputs=x_low,
            dtype=dtype,
            fitness=fit,
            max_abs_err=m_abs,
            max_rel_err=m_rel,
            max_ulp_err=m_ulp,
            condition_number=cond,
            generation=gen,
            strategy=strat,
        )

    population = [evaluate(v, 0, strat) for v, strat in seeds]
    population.sort(key=lambda c: c.fitness, reverse=True)
    archive: list[AdversarialCandidate] = list(population)

    elite_n = max(2, pop_size // 4)
    for gen in range(1, generations + 1):
        elites = population[:elite_n]
        next_pop: list[AdversarialCandidate] = list(elites)
        while len(next_pop) < pop_size:
            parent = elites[int(rng.integers(0, len(elites)))]
            choice = int(rng.integers(0, 3))
            if choice == 0:
                child_arr = mutate_ieee_bits(
                    parent.inputs,
                    dtype,
                    rng,
                    mantissa_flips=int(rng.integers(1, 4)),
                    exp_delta=int(rng.integers(0, 4)),
                )
                strat = "ieee-bitflip"
            elif choice == 1:
                # Constant-shift amplification of elite
                shift_exp = 7 if dtype in ("float16", "bfloat16") else 14
                shift = float(2.0 ** int(rng.integers(max(2, shift_exp - 3), shift_exp + 3)))
                child_arr = _as_storage(parent.inputs.astype(np.float64) + shift, dtype)
                strat = "constant-shift"
            else:
                # Crossover two elites + small mantissa jitter
                other = elites[int(rng.integers(0, len(elites)))]
                pick = rng.random(size=shape) < 0.5
                blended = np.where(pick, parent.inputs, other.inputs)
                child_arr = mutate_ieee_bits(
                    blended, dtype, rng, mantissa_flips=1, exp_delta=1, sign_flip_prob=0.05
                )
                strat = "crossover-bitflip"
            cand = evaluate(child_arr, gen, strat)
            next_pop.append(cand)
            archive.append(cand)
        next_pop.sort(key=lambda c: c.fitness, reverse=True)
        population = next_pop[:pop_size]

    archive.sort(key=lambda c: (c.fitness, c.max_ulp_err, c.max_abs_err), reverse=True)
    # Deduplicate by exact input bytes while preserving rank order
    deduped: list[AdversarialCandidate] = []
    seen_bytes: set[bytes] = set()
    for cand in archive:
        key = cand.inputs.tobytes()
        if key not in seen_bytes:
            seen_bytes.add(key)
            deduped.append(cand)
        if len(deduped) >= top_k:
            break
    return deduped
