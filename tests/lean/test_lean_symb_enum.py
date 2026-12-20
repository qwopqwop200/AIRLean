"""`AIRLean.Symb.Search.Solver` (lean/AIRLean/Symb/Enum.lean) against airlean/symb/solver.py.

The fixture holds the calls the search made to its solvers while checking test_symb kernels
(push, pop, check, with the terms they name) and Python's answer to each check: the verdict,
the work it counted (and the part symbcheck took), whether it enumerated or asked symbcheck,
and the model. `lake exe airlean-test symbenum` replays them on the Lean solver. A check must take the same
path with the same enumeration work and, when enumerated, the same model (the first row of the
same join); a symbcheck answer the same verdict (`unknown` only where Python's was), its model
satisfying the query under bv's meaning. The work of a symbcheck query is not compared: its CNF
comes from another rendering of the same terms (`Tab.query`, `bv.to_query`).

Regenerate the fixture (no GPU):
    python tests/lean/test_lean_symb_enum.py tests/fixtures/symb_enum_traces.txt.gz -- -q \
        tests/symb/test_symb.py -k "..."
"""
from __future__ import annotations

import gzip
import os
import subprocess
import sys
from pathlib import Path

import pytest

from airlean.symb import bv

FX = Path(__file__).resolve().parents[1] / "fixtures" / "symb_enum_traces.txt.gz"
pytestmark = pytest.mark.lean


def _value(nodes, i, env, memo):
    """The value of node line i of a trace (bv.apply), inputs from env (line -> int)."""
    if i in memo:
        return memo[i]
    op, w, args = nodes[i]
    if op == "const":
        r = args[0]
    elif op == "var":
        r = env.get(i, 0) & bv.mask(w)
    elif op == "extract":
        r = bv.apply(op, w, args[0], [nodes[args[1]][1]], [_value(nodes, args[1], env, memo)])
    else:
        r = bv.apply(op, w, None, [nodes[a][1] for a in args],
                     [_value(nodes, a, env, memo) for a in args])
    memo[i] = r
    return r


def _calls(text):
    """Per check: (Python's answer line, the node lines, the Booleans of the query)."""
    out, nodes, stack = [], [], []
    lines = text.splitlines()
    for k, line in enumerate(lines):
        t = line.split()
        if not t or t[0].startswith("="):
            continue
        if t[0] == "conflicts":
            nodes, stack = [], []
        elif t[0] == "push":
            stack.append(int(t[1]))
        elif t[0] == "pop":
            del stack[len(stack) - int(t[1]):]
        elif t[0] == "check":
            out.append((lines[k + 1], nodes, stack + ([] if t[1] == "-" else [int(t[1])])))
        elif t[0] == "var":
            nodes.append(("var", int(t[1]), ()))
        else:
            nodes.append((t[0], int(t[1]), [int(a) for a in t[2:]]))
    return out


def _fields(ans):
    """'sat work=1 ... 3=4' -> (verdict, {field: int}, model {line: int})."""
    v, *rest = ans.lstrip("= ").split()
    kv = dict(x.split("=") for x in rest)
    f = {k: int(x) for k, x in kv.items() if not k.isdigit()}
    return v, f, {int(k): int(x) for k, x in kv.items() if k.isdigit()}


def _lean(text):
    """symbenum's answer lines to the calls of `text`."""
    from conftest import lean_bin

    from airlean.lean import exe as leanexe
    exe = lean_bin("symbenum") / "symbenum"
    # every join also row by row (Enum.lean's tables against the plain evaluation); a
    # difference panics, and LEAN_ABORT_ON_PANIC makes that a failure
    out = subprocess.run([str(exe), "--cadical", leanexe.cadical(), "--check-tables"], input=text,
                         text=True, capture_output=True, timeout=1800,
                         env={**os.environ, "LEAN_ABORT_ON_PANIC": "1"})
    assert out.returncode == 0, out.stderr[-2000:]
    return out.stdout.splitlines()


def _disagreements(text):
    """The checks of `text` (with Python's answers) that the Lean solver answers otherwise, and
    how many were enumerated."""
    calls = _calls(text)
    got = _lean(text)
    assert len(got) == len(calls)
    bad, enum = [], 0
    for (want, nodes, cs), ans in zip(calls, got):
        pv, pf, pm = _fields(want)
        lv, lf, lm = _fields(ans)
        same = (lf["enum"], lf["symb"]) == (pf["enum"], pf["symb"]) and \
            lf["work"] - lf["symbwork"] == pf["work"] - pf["symbwork"]
        if lf["enum"]:
            enum += 1
            same = same and (lv, lm) == (pv, pm)
        else:
            same = same and (lv == pv or pv == "unknown")
        if lv == "sat":
            memo = {}
            same = same and all(_value(nodes, c, lm, memo) == 1 for c in cs)
        if not same:
            bad.append((want, ans))
    return bad, enum, len(calls)


def test_lean_solver_agrees_with_python():
    bad, enum, n = _disagreements(gzip.decompress(FX.read_bytes()).decode())
    assert bad == [], bad[:5]
    assert enum >= 500 and n - enum >= 50, (enum, n)


# a term wider than 64 bits; an input without an upper bound until a later level; a join over
# the budget; a query's rows kept for the push of its Boolean; strict bounds at their ends
EDGES = ["""var 32 4294967295 y
zext 128 0
const 128 7
ult 1 1 2
push 3
check -""", """var 32 4294967295 a
var 32 4294967295 b
ult 1 0 1
push 2
check -
const 32 100
ult 1 1 3
push 4
check -
pop 1
check -""", """var 16 65535 p
var 16 65535 q
mul 16 0 1
const 16 12345
eq 1 2 3
push 4
check -""", """var 8 255 x
const 8 10
ult 1 0 1
check 2
push 2
check -
const 1 0
check 3
const 8 3
eq 1 0 4
check 5""", """var 8 255 x
var 8 255 y
ult 1 1 0
push 2
const 8 200
ule 1 0 3
not 1 4
push 5
check -
const 8 255
eq 1 0 6
check 7"""]


def _replay(text):
    """Python's solver on the calls of `text` (terms built as written: bv's raw nodes)."""
    from symb_ref import engine

    from airlean.symb import solver
    ts, s = [], solver.Solver(solver.CONFLICTS, engine._symbcheck)
    for line in text.splitlines():
        k, *a = line.split()
        if k in ("push", "check", "pop"):
            x = None if a[0] == "-" else int(a[0])
            if k == "pop":
                s.pop(x)
            else:
                getattr(s, k)(None if x is None else ts[x])
        elif k == "var":
            ts.append(bv.BitVec(a[2], int(a[0]), int(a[1])))
        elif k == "const":
            ts.append(bv.const(int(a[1]), int(a[0])))
        elif k == "extract":
            ts.append(bv._mk(k, int(a[0]), (ts[int(a[2])],), int(a[1])))
        else:
            ts.append(bv._mk(k, int(a[0]), tuple(ts[int(i)] for i in a[1:])))


def test_edge_cases_agree(monkeypatch, tmp_path):
    _trace(tmp_path, monkeypatch.setattr)
    with bv.fresh_context():
        for e in EDGES:
            _replay(e)
    bad, enum, n = _disagreements("".join(p.read_text() for p in sorted(tmp_path.glob("*.t"))))
    assert bad == [], bad
    assert n == 11 and 0 < enum < n


def test_klee_independent_component_slicing_and_cache():
    """With --ext (useSatCache), Solver.solve slices independent variable components and caches
    each component separately so changing an unrelated component reuses cached component results."""
    from conftest import lean_bin

    from airlean.lean import exe as leanexe

    # Two independent nonlinear components: (a, b) and (c, d).
    # First check solves both components (symb=2); second check changes only (c, d) and reuses
    # the cached (a, b) component (symb=1); third check adds a contradicting (e, f) component -> unsat.
    script = "\n".join([
        "conflicts 50000",
        "var 16 65535 a",      # 0
        "var 16 65535 b",      # 1
        "mul 16 0 1",          # 2: a * b
        "const 16 12345",      # 3
        "eq 1 2 3",            # 4: a * b == 12345
        "var 16 65535 c",      # 5
        "var 16 65535 d",      # 6
        "mul 16 5 6",          # 7: c * d
        "const 16 6789",       # 8
        "eq 1 7 8",            # 9: c * d == 6789
        "const 16 54321",      # 10
        "eq 1 7 10",           # 11: c * d == 54321
        "push 4",
        "check 9",
        "check 11",
        "const 1 0",           # 12: false
        "check 12",
    ]) + "\n"
    exe = lean_bin("symbenum") / "symbenum"
    out = subprocess.run(
        [str(exe), "--cadical", leanexe.cadical(), "--ext"],
        input=script, text=True, capture_output=True, timeout=60,
        env={**os.environ, "LEAN_ABORT_ON_PANIC": "1"},
    )
    assert out.returncode == 0, out.stderr
    lines = out.stdout.splitlines()
    assert len(lines) == 3, lines
    v1, f1, m1 = _fields(lines[0])
    v2, f2, m2 = _fields(lines[1])
    v3, f3, _m3 = _fields(lines[2])
    assert v1 == "sat" and ((m1.get(0, 0) * m1.get(1, 0)) & 0xFFFF) == 12345
    assert ((m1.get(5, 0) * m1.get(6, 0)) & 0xFFFF) == 6789
    assert v2 == "sat" and ((m2.get(0, 0) * m2.get(1, 0)) & 0xFFFF) == 12345
    assert ((m2.get(5, 0) * m2.get(6, 0)) & 0xFFFF) == 54321
    assert f1["symb"] == 2 and f2["symb"] == 1, (f1, f2)
    assert v3 == "unsat" and f3["symb"] == 0, (v3, f3)


# ---------------------------------------------------------------------------- the fixture

def _trace(d, setattr=setattr):
    """Patch solver.Solver to write each solver's calls and answers to a file in d."""
    import itertools
    import os
    import time

    from airlean.symb import solver
    S = solver.Solver
    init, push, pop, check, symbcheck = S.__init__, S.push, S.pop, S.check, S.symbcheck
    files = itertools.count()

    def emit(self, e):
        num = self._num
        if e.id not in num:
            for t in bv.topo([e]):
                if t.id in num:
                    continue
                if t.op == "const":
                    line = f"const {t.w} {t.p}"
                elif t.op == "var":
                    line = f"var {t.w} {bv.mask(t.w) if t.hi is None else t.hi} {t.p}"
                elif t.op == "extract":
                    line = f"extract {t.w} {t.p} {num[t.a[0].id]}"
                else:
                    line = f"{t.op} {t.w} " + " ".join(str(num[x.id]) for x in t.a)
                num[t.id] = len(num)
                self._out.append(line)
        return num[e.id]

    def _init(self, *a, **kw):
        init(self, *a, **kw)
        self._num, self._symbwork = {}, 0
        self._out = [f"conflicts {self.conflicts}"]
        self._path = os.path.join(d, f"t{os.getpid()}-{next(files):06d}.t")

    def _push(self, c):
        self._out.append(f"push {emit(self, c)}")
        push(self, c)

    def _pop(self, k=1):
        self._out.append(f"pop {k}")
        pop(self, k)

    def _symbcheck(self, cs):
        w = self.work
        try:
            return symbcheck(self, cs)
        finally:
            self._symbwork += self.work - w

    def _check(self, extra=None):
        x = "-" if extra is None else emit(self, extra)
        w, sw, st = self.work, self._symbwork, dict(self.stats)
        t = time.perf_counter_ns()
        r, m = check(self, extra)
        dt = time.perf_counter_ns() - t
        vals = sorted((self._num[v.id], x) for v, x in (m or {}).items() if x)
        self._out += [f"check {x}", " ".join(
            [f"= {r}", f"work={self.work - w}", f"symbwork={self._symbwork - sw}",
             f"enum={self.stats['enumerated'] - st['enumerated']}",
             f"symb={self.stats['symbcheck'] - st['symbcheck']}", f"ns={dt}"]
            + [f"{k}={v}" for k, v in vals])]
        with open(self._path, "a") as f:
            f.write("".join(x + "\n" for x in self._out))
        self._out = []
        return r, m

    for k, f in (("__init__", _init), ("push", _push), ("pop", _pop), ("check", _check),
                 ("symbcheck", _symbcheck)):
        setattr(S, k, f)


if __name__ == "__main__":
    import tempfile
    sep = sys.argv.index("--")
    with tempfile.TemporaryDirectory() as d:
        _trace(d)
        pytest.main(sys.argv[sep + 1:])
        text = "".join(p.read_text() for p in sorted(Path(d).glob("*.t")))
    Path(sys.argv[1]).write_bytes(gzip.compress(text.encode(), 9))
