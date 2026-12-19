"""Sparse buffer pages in Lean (lean/AIRLean/Sem/Sparse.lean, PyRandom.lean)
against the interpreter's, byte for byte.

`lake exe airlean-test memcheck` answers `sha512`, `mt` (the first outputs of `random.Random(str)`) and `page`
(a page of a sparse buffer, data and byte states, as `Machine._fill_page` fills it) in one batch;
each answer must equal `hashlib`, `random.Random` and `_fill_page` on seeded random seeds, element
types, multi-fill patterns, generated ranges, snapshot windows and extents.
"""
from __future__ import annotations

import hashlib
import random

import pytest
import test_lean_mem
from sem_ref import SemOptions, machine
from test_sem_ir import STORE, mod

from airlean.dispatch import BufferBinding, Dispatch

pytestmark = pytest.mark.lean
memcheck = test_lean_mem.memcheck                # the memcheck runner (a fixture)

TYPES = [("float", 4), ("float4", 16), ("half", 2), ("half2", 4), ("bfloat", 2), ("bool", 1),
         ("int", 4), ("uint", 4), ("char", 1), ("short", 2), ("long", 8), ("", 4), ("S", 12),
         (" float ", 4)]


def test_sha512(memcheck):
    rng = random.Random(1)
    msgs = [bytes(rng.randrange(256) for _ in range(n)) for n in [0, 1, 111, 112, 127, 128, 129, 239,
                                                                  240, 255, 256, 300]]
    msgs += [f"{s}:{k}:{p}".encode() for s, k, p in [(0, 2, 5), (-3, "#4", 81919), (12, "abc", 0)]]
    got = memcheck([f"sha512 {m.hex()}" for m in msgs])
    assert got == [f"ok {hashlib.sha512(m).hexdigest()}" for m in msgs]


def test_python_random_from_a_string(memcheck):
    seeds = [f"{s}:{k}:{p}" for s in (0, 1, 7, -2, 123456789) for k in ("2", "#3", "buf7")
             for p in (0, 1, 65535, 81919)] + ["", "x", "é", "a" * 300]
    got = memcheck([f"mt {s} 1300" for s in seeds if s and " " not in s])
    for s, line in zip([s for s in seeds if s and " " not in s], got):
        r = random.Random(s)
        assert line == "ok " + " ".join(str(r.getrandbits(32)) for _ in range(1300)), s


def _machine(seed, fill):
    d = Dispatch(kernel="k", dispatch_kind="threads", grid=(1, 1, 1), threads_per_threadgroup=(1, 1, 1),
                 buffers=[BufferBinding(0, 16, data=bytes(16), data_valid=True, buffer_id="1")])
    M = machine.Machine(mod(STORE.replace("%v", "0")), d, SemOptions(), seed, 100)
    M.fill = fill
    return M


def _cases(rng, n):
    for _ in range(n):
        page = rng.choice([64, 256, 4096, 65536])
        size = rng.randrange(1, 6 * page)
        tn, ts = rng.choice(TYPES)
        sp = machine.Sparse(rng.choice(["2", "#5", "x9"]), size)
        sp.type_name, sp.type_size = tn, ts
        sp.gen = [(0, size)] if rng.random() < 0.6 else sorted(
            (a, rng.randrange(a, size + 1)) for a in (rng.randrange(size) for _ in range(rng.randrange(3))))
        for _ in range(rng.randrange(4)):
            w0 = rng.randrange(size)
            snap = bytes(rng.randrange(256) for _ in range(rng.randrange(1, 3 * page // 2)))
            sp.windows.append((w0, snap, rng.choice([1, 2])))
        if rng.random() < 0.5:
            e0 = rng.randrange(size)
            sp.ext = (e0, rng.randrange(e0, size + 1))
        k = rng.randrange((size + page - 1) // page)
        yield page, sp, k, rng.randrange(-5, 1 << 20), rng.choice([None] * 3 + ["zero", "ones", "max"])


def test_pages_equal_fill_page(memcheck, monkeypatch):
    rng = random.Random(7)
    cases = list(_cases(rng, 400))
    lines, want = [], []
    for page, sp, k, seed, fill in cases:
        monkeypatch.setattr(machine, "PAGE", page)
        M = _machine(seed, fill)
        M._fill_page(sp, k)
        lo, hi = k * page, min(k * page + page, sp.size)
        want.append(f"ok {bytes(sp.data[lo:hi]).hex()} {bytes(sp.state[lo:hi]).hex()}")
        gen = " ".join(f"{a} {b}" for a, b in sp.gen)
        win = " ".join(f"{o} {st} {s.hex()}" for o, s, st in sp.windows)
        ext = "-" if sp.ext is None else f"{sp.ext[0]},{sp.ext[1]}"
        lines.append(f"page {sp.size} {page} {seed}:{sp.key}: {sp.type_name.strip() or '-'} "
                     f"{sp.type_size} {fill or '-'} {k} {len(sp.gen)} {gen} {len(sp.windows)} {win} {ext}")
    got = memcheck(lines)
    for c, g, w in zip(cases, got, want):
        assert g == w, c
