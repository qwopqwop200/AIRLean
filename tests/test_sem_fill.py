"""Generated input bytes (Machine._gen_fill): the numpy fill for large regions gives the same
bytes as the per-element Python fill and leaves the seeded generator in the same state, so
analysis results do not depend on which one ran."""
from __future__ import annotations

import random

import numpy as np
import pytest

from sem_ref import machine

TYPES = [("float", 4), ("float4", 4), ("half", 2), ("half4", 2), ("bfloat", 2), ("bool", 1),
         ("char", 1), ("ushort", 2), ("uint", 4), ("ulong", 8), ("", 4)]


def both(tn, es, n, seed):
    out = []
    for fill in (machine._py_gen_fill, machine._np_gen_fill):
        rng = random.Random(seed)
        data = bytearray(n)
        fill(data, tn, es, rng)
        out.append((bytes(data), rng.getstate()))
    return out


@pytest.mark.parametrize("tn,es", TYPES)
def test_numpy_fill_is_bit_identical(tn, es, monkeypatch):
    monkeypatch.setattr(machine, "_NP_CHUNK", 1000)      # several chunks and rejection rounds
    for seed in (0, 17, 1000020):
        for n in (0, 1, 7, 4097, 12_003):
            py, nup = both(tn, es, n, seed)
            assert py == nup, (tn, seed, n)


@pytest.mark.parametrize("tn", ["half", "bfloat"])
def test_numpy_fill_rounds_like_python(tn):
    """Enough values to hit half subnormals and bfloat values whose float32 rounding would
    round differently (double rounding)."""
    py, nup = both(tn, 2, 400_000, 5)
    assert py == nup
    if tn == "half":
        h = np.abs(np.frombuffer(py[0], "<f2"))
        assert ((h > 0) & (h < 2.0 ** -14)).any()


@pytest.mark.parametrize("fill", machine.FILLS)
def test_fill_patterns_use_no_random_values(fill):
    class M:
        generated = False
    M.fill = fill
    for tn, es in TYPES:
        for n in (5, 12_003):
            rng = random.Random(1)
            state = rng.getstate()
            data = bytearray(n)
            machine.Machine._gen_fill(M, data, tn, es, rng)
            u = machine._fill_unit(fill, tn, es)
            k = n // len(u)
            assert bytes(data) == u * k + bytes(n - k * len(u))
            assert rng.getstate() == state
