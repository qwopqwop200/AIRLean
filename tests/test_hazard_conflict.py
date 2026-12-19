"""The conflict between two access sets (`access.decide`) is Lean's (hazardcheck `conflict`,
lean/AIRLean/Hazard/HazardConflict.lean): on random access sets it equals the Python decision it
replaced (tests/hazard_ref.py `decide`), verdict, kinds, bytes, reason, directions and witness
bytes, and it asks for the bytes before each side exactly when Python read them."""
import random

import numpy as np
import pytest

from airlean.hazard import access

pytestmark = pytest.mark.lean


def _mask(rng, n):
    m = np.zeros(rng.randint(0, n), np.uint8)
    for _ in range(rng.randint(0, 3)):
        lo = rng.randint(0, len(m))
        m[lo:rng.randint(lo, len(m))] = rng.choice((1, 1, 2))
    return m


def _side(rng, n):
    if rng.random() < 0.1:
        return None
    a = access.Access(complete=rng.random() < 0.7, error=rng.choice(("", "", "stopped: x")))
    a.tgs = (rng.randint(0, 5), 5)
    for m in (a.reads, a.writes, a.atomics):
        if rng.random() < 0.6:
            m["B"] = _mask(rng, n)
    if rng.random() < 0.7:
        k = rng.randint(0, n)
        a.final["B"] = (np.array([rng.choice((0, 7, 9)) for _ in range(k)], np.uint8),
                        np.array([rng.choice((0, 1, 1, 1, 2)) for _ in range(k)], np.uint8))
    if rng.random() < 0.8:
        a.may_write["B"] = rng.random() < 0.7
    return a


def _inputs(rng, n):
    def one():
        if rng.random() < 0.2:
            return None
        k = rng.randint(0, n)
        return (bytes(rng.choice((0, 7, 9)) for _ in range(k)),
                bytes(rng.choice((0, 1, 1, 1)) for _ in range(k)))
    ins = (one(), one())
    return lambda m: tuple(x and (x[0][:m], x[1][:m]) for x in ins)


def _view(v):
    return (v.tier, v.what, [tuple(r) for r in v.bytes_], v.reason, list(v.directions),
            [list(w) for w in v.witness])


def test_lean_conflict_is_the_python_decision(cases=600):
    from hazard_ref import decide
    rng = random.Random(0)
    tiers = set()
    for _ in range(cases):
        n = rng.randint(1, 48)
        a, b = _side(rng, n), _side(rng, n)
        ins = _inputs(rng, n) if rng.random() < 0.8 else None
        asked = ([], [])

        def rec(k):
            return None if ins is None else (lambda m: asked[k].append(m) or ins(m))
        want = decide(a, b, "B", rec(0))
        got = access.decide(a, b, "B", rec(1))
        assert _view(got) == _view(want)
        assert asked[0] == asked[1]
        tiers.add(want.tier)
    assert len(tiers) == 3          # no finding, SUSPECT and DEFINITE all met
