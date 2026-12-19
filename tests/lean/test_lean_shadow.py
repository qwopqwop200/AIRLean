"""The Lean taint monitor (lean/AIRLean/IR/CFG.lean, lean/AIRLean/Sem/Shadow.lean) against the
Python one, through `lake exe airlean-test shadowcheck` (lean/Cmd/ShadowCheck.lean).

Post-dominators and branch regions of random CFGs against compile.FnCompiler.compute_ipdom and
region; byte shadows of random store / may-write / load sequences against
Machine._write_leaf_state, _taint_bytes and _leaf_shadow.
"""
from __future__ import annotations

import random
import subprocess
from pathlib import Path
from types import SimpleNamespace

import pytest
from air_ref.parse import parse_module
from conftest import lean_bin
from sem_ref.compile import FnCompiler
from sem_ref.machine import Machine
from sem_ref.state import APPROX, Alloc, Bad

pytestmark = pytest.mark.lean


@pytest.fixture(scope="module")
def shadowcheck() -> Path:
    return lean_bin("shadowcheck") / "shadowcheck"


def _run(exe: Path, text: str) -> list[str]:
    r = subprocess.run([str(exe)], input=text, capture_output=True, text=True, timeout=300)
    assert r.returncode == 0, r.stderr
    return r.stdout.splitlines()


# ------------------------------------------------------------------ post-dominators and regions

def _random_cfg(rng: random.Random) -> list[list[int]]:
    n = rng.randint(2, 9)
    succ = []
    for b in range(n):
        k = rng.choice((0, 1, 1, 2, 2, 2, 3)) if b else rng.choice((1, 2, 2))
        succ.append(sorted({rng.randrange(n) for _ in range(k)}) if k else [])
    return succ


def _ir(succ: list[list[int]]) -> str:
    out = ["define void @f(i1 %c, i32 %x) {"]
    for b, ss in enumerate(succ):
        out.append(f"b{b}:")
        if not ss:
            out.append("  ret void")
        elif len(ss) == 1:
            out.append(f"  br label %b{ss[0]}")
        elif len(ss) == 2:
            out.append(f"  br i1 %c, label %b{ss[0]}, label %b{ss[1]}")
        else:
            cases = " ".join(f"i32 {i}, label %b{t}" for i, t in enumerate(ss[1:]))
            out.append(f"  switch i32 %x, label %b{ss[0]} [ {cases} ]")
    out.append("}")
    return "\n".join(out) + "\n"


class _Block:
    def __init__(self, label):
        self.label = label
        self.ipdom = None


def _python_regions(succ):
    """compile.py's ipdom and region of each block, on a stub FnCompiler."""
    fn = parse_module(_ir(succ)).functions["f"]
    st = SimpleNamespace(fn=fn, cf=SimpleNamespace(rpo={}, dom=None), M=SimpleNamespace(flag_reads={}),
                         blocks={b.label: _Block(b.label) for b in fn.blocks})
    st.succs = lambda b: FnCompiler.succs(st, b)
    st.compute_controlled_stores = lambda s: setattr(st, "succ", s)
    FnCompiler.compute_ipdom(st)
    ip = [st.blocks[f"b{b}"].ipdom for b in range(len(succ))]
    ip = [None if x is None else int(x.label[1:]) for x in ip]
    regions = {b: {int(x[1:]) for x in FnCompiler.region(st, f"b{b}")}
               for b in range(len(succ)) if len(succ[b]) >= 2}
    return ip, regions


def _reaches_exit(succ):
    pred = {b: [] for b in range(len(succ))}
    for b, ss in enumerate(succ):
        for t in ss:
            pred[t].append(b)
    work = [b for b, ss in enumerate(succ) if not ss]
    seen = set(work)
    while work:
        for p in pred[work.pop()]:
            if p not in seen:
                seen.add(p)
                work.append(p)
    return seen


def test_ipdom_and_regions_match_compile(shadowcheck):
    rng = random.Random(27)
    cases = [_random_cfg(rng) for _ in range(400)]
    text = "".join(f"cfg {len(s)}\n" + "".join(" ".join(map(str, ss)) + "\n" for ss in s)
                   for s in cases)
    lines = iter(_run(shadowcheck, text))
    compared = 0
    for succ in cases:
        lean_ip = [None if x == "-" else int(x) for x in next(lines).split()[1:]]
        lean_rg = {}
        for _ in range(sum(len(ss) >= 2 for ss in succ)):
            _, b, bits, j = next(lines).split()
            lean_rg[int(b)] = ({i for i, c in enumerate(bits) if c == "1"},
                               None if j == "-" else int(j))
        py_ip, py_rg = _python_regions(succ)
        for b in range(len(succ)):  # no path to the exit: no junction on both sides
            assert lean_ip[b] == py_ip[b], (succ, b)
            if b in py_rg:
                # the region is closed, so the Lean check accepts it, and it is compile.py's
                assert lean_rg[b] == (py_rg[b], py_ip[b]), (succ, b)
                compared += 1
        assert all(py_ip[b] is None for b in set(range(len(succ))) - _reaches_exit(succ))
    assert compared > 400


# ------------------------------------------------------------------ byte shadows

KINDS = ("uninit", "inactive", "int-overflow", "undef", "race")


def _py_shadow(lvl, kind, taint):
    if kind != "-":
        return Bad(kind, 1, taint == 1)
    return (0, APPROX, 1, 1)[lvl]


def _py_load(m, a, off, n, fr):
    st = bytes(a.state[off:off + n])
    s = Machine._leaf_shadow(m, a, off, n, st, 7, fr)
    if s.__class__ is Bad:
        part = "-" if s.part is None or n > 8 else f"{s.part[0]},{s.part[1]}"
        return s.kind, (int(bool(s.taint)), s.gen), part
    return ("-", 0, "-") if s == 0 else ("tainted", 0, "-")


def test_byte_shadows_match_machine(shadowcheck):
    rng = random.Random(6)
    m = SimpleNamespace(read_tainted=False)
    fr = SimpleNamespace(th=SimpleNamespace(pt=False, wit=None))
    script, expect = [], []
    for _ in range(300):
        size = rng.randint(1, 40)
        init = rng.randrange(3)
        a = Alloc(1, size, 0, "a", "alloca", state=bytearray([init] * size))
        lo = hi = "-"
        if rng.random() < 0.3:
            lo = rng.randrange(size)
            hi = rng.randint(lo, size)
            for i in range(size):
                if not lo <= i < hi:
                    a.state[i] = 4
            a.ext_in = (lo, hi)
        script.append(f"mem {size} {init} {lo} {hi}\n")
        for _ in range(12):
            off = rng.randrange(size)
            n = rng.randint(1, min(12, size - off))
            r = rng.random()
            if r < 0.4:
                lvl = rng.randrange(4)
                kind = rng.choice(KINDS) if rng.random() < 0.3 else "-"
                taint = rng.randrange(2) if kind != "-" else 0
                if kind != "-":
                    lvl = 0             # Python's Bad has no level of its own
                script.append(f"store {off} {n} {lvl} {kind} {taint}\n")
                Machine._write_leaf_state(m, a, off, n, _py_shadow(lvl, kind, taint))
            elif r < 0.55:
                script.append(f"taint {off} {n}\n")
                Machine._taint_bytes(m, a, off, off + n)
            else:
                script.append(f"load {off} {n}\n")
                expect.append((_py_load(m, a, off, n, fr), bytes(a.state[off:off + n])))
    got = _run(shadowcheck, "".join(script))
    assert len(got) == len(expect)
    seen = {k for (k, _, _), _ in expect} | {p != "-" for (_, _, p), _ in expect}
    assert {"-", "tainted", "uninit", "stale", "inactive", True} <= seen
    assert any(t == (0, True) for (_, t, _), _ in expect)      # untainted, generated bits
    for line, ((kind, taint, part), st) in zip(got, expect):
        _, lvl, lkind, ltaint, lpart = line.split()
        if kind == "tainted":
            assert (lkind, lvl != "0") == ("-", True), (line, st)
        elif kind == "-":
            assert (lkind, lvl) == ("-", "0"), (line, st)
        else:
            # Lean also keeps the level of the bits; Python's Bad.gen (or its taint, which
            # counts too) is never more exact. A stale byte (state 4) has no level in Python:
            # Lean keeps the generated bit of the buffer under it.
            (taint, gen) = taint
            assert (lkind, int(ltaint), lpart) == (kind, taint, part), (line, st)
            assert (lvl != "0") <= bool(taint or gen) or 4 in st, (line, st)
