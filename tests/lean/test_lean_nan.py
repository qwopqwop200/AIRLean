"""The Lean decider of the NaN-origin and shadow-precision rules (airlean.lean.nan, `lake exe
nancheck`, docs/lean.md "NaN origin and precision rules"): its answers on fixed observations
(tests/fixtures/nan_expected.json, frozen on 2026-12-14 from a run where the former Python rules
agreed on 10,000 random cases; each case covers one answer of the rule), on the interpreter's own
float operations on special operands, and on refused witnesses."""
from __future__ import annotations

import json
import math
import subprocess
from pathlib import Path

import pytest
from conftest import lean_bin
from sem_ref import fp
from sem_ref.compile import make_float_scalar_fn

from airlean.checks import nan
from airlean.errors import ToolError
from airlean.lean.nan import bits

pytestmark = pytest.mark.lean
INF, NAN = math.inf, math.nan


@pytest.fixture(scope="module")
def exe() -> Path:
    return lean_bin("nancheck") / "nancheck"


def _ask(exe: Path, qs: list) -> list:
    r = subprocess.run([str(exe)], input="".join(json.dumps(q) + "\n" for q in qs),
                       capture_output=True, text=True, timeout=600)
    assert r.returncode == 0, r.stderr
    out = [json.loads(x) for x in r.stdout.splitlines()]
    assert len(out) == len(qs)
    return out


EXPECTED = json.loads((Path(__file__).parents[1] / "fixtures" / "nan_expected.json").read_text())


@pytest.mark.parametrize("op", ["origin", "birth", "site"])
def test_expected_answers(exe, op):
    """nancheck's answer to each frozen request is the frozen answer."""
    cases = EXPECTED[op]
    got = _ask(exe, [q for q, _a in cases])
    assert [(q, g, a) for (q, a), g in zip(cases, got) if g != a] == []


# ------------------------------------------------------------------------------------- origin
def test_origin_refuses_a_witness_that_is_not_nan(exe):
    one = [[0, "float", "write", True, 0, 0, [1, 0, 0x3F800000, None, "after-snapshot"]]]   # 1.0
    same = [[0, "half", "write", True, 0, 0, [1, 0, 0x7E00, 0x7E00, "after-snapshot"]]]     # unchanged
    wide = [[0, "half", "write", True, 0, 0, [1, 0, 0x17E00, None, "after-snapshot"]]]      # 17 bits
    got = _ask(exe, [{"op": "origin", "launches": [{"seq": 0, "skip": None, "binds": b}]}
                     for b in (one, same, wide)])
    assert all("error" in g for g in got), got


# ------------------------------------------------------------------------------------- birth
_POOL = [0.0, -0.0, 1e-40, -1e-40, 1e-5, -1e-5, 1.0, -1.0, 2.5, -3.0, 65504.0, 3.4e38, -3.4e38, 1e300]


@pytest.mark.parametrize("ftz", [True, False])
def test_interpreter_results_are_never_refused(exe, ftz):
    """Every NaN or Inf the interpreter's float operations make from finite operands (special
    values, every format, with and without the flush) gets a cause from Lean: none is refused."""
    births = []
    for kind in ("float", "half", "bfloat"):
        for op in ("fadd", "fsub", "fmul", "fdiv", "frem"):
            f = make_float_scalar_fn(op, kind, ftz)
            for a in _POOL:
                for b in _POOL:
                    x, y = fp.ROUND[kind](a), fp.ROUND[kind](b)
                    if any(v != v or v in (INF, -INF) for v in (x, y)):
                        continue
                    r = f(x, y)[0]
                    if r != r or r in (INF, -INF):
                        births.append({"inst": op, "callee": "", "kind": kind, "operands": [x, y], "result": r})
        for a in _POOL + [7e4, 1e39]:
            r = fp.ROUND[kind](a)
            if r != r or r in (INF, -INF):
                births.append({"inst": "fptrunc", "callee": "", "kind": kind, "operands": [a], "result": r})
        for n in (70000, 2 ** 64 - 1, 2 ** 200):
            r = fp.ROUND[kind](float(n))
            if r in (INF, -INF):
                births.append({"inst": "uitofp", "callee": "", "kind": kind, "operands": [n], "result": r})
    reqs = [{"op": "birth", "inst": b["inst"], "callee": "", "kind": b["kind"],
             "operands": [[bits(x)] for x in b["operands"]], "result": [bits(b["result"])]} for b in births]
    got = _ask(exe, reqs)
    assert len(births) > 100
    assert [(b, g) for b, g in zip(births, got) if g.get("cause") is None] == []
    assert {"0/0", "division by zero", "remainder by zero", "overflow"} <= {g["cause"] for g in got}


def test_a_nan_ieee_cannot_make_is_a_tool_failure(exe):
    b = {"line": 3, "inst": "fadd", "callee": "", "kind": "float", "operands": [1.0, 2.0], "result": NAN}
    failures: list = []
    nan.birth_causes([dict(b)], failures)
    assert len(failures) == 1 and "IEEE arithmetic cannot make" in failures[0]


def test_without_nancheck_is_a_tool_failure(monkeypatch):
    """No current nancheck: exit 4 naming `airlean setup --lean`, never a Python rule."""
    monkeypatch.setattr("airlean.lean.exe.BIN", Path("/nonexistent"))
    with pytest.raises(ToolError, match="nancheck.*airlean setup --lean"):
        nan.birth_causes([{"line": 3, "inst": "fadd", "callee": "", "kind": "float",
                           "operands": [1.0, 2.0], "result": NAN}], [])


# ------------------------------------------------------------------------------------- site
def test_site_refuses_a_witness_that_does_not_cross(exe):
    assert all("error" in g for g in _ask(exe, EXPECTED["site_refused"]))


def _q(x) -> list:
    from fractions import Fraction
    q = Fraction(x)
    return [q.numerator, q.denominator]


def test_site_exact_witness(exe):
    """An exact witness (shadows as [num, den]) is reported `exact` when its result shadow is the
    operation's value on the operands' shadows (`site_exact`), refused otherwise."""
    from fractions import Fraction
    a = Fraction(1) + Fraction(1, 2 ** 30)            # 1 + 2^-30 - 1 = 2^-30, computed 0: 24 bits
    w = {"vals": [bits(1.0), bits(-1.0)], "shs": [_q(a), _q(-1)], "x": bits(0.0)}
    q = {"op": "site", "name": "fadd", "kind": "float", "k": 12, "n": 1, "bad": 1, "cross": 1}
    good, wrong, estimate = _ask(exe, [
        {**q, "worst": {**w, "s": _q(Fraction(1, 2 ** 30))}},
        {**q, "worst": {**w, "s": _q(Fraction(1, 2 ** 31))}},
        {**q, "worst": {**w, "s": bits(2.0 ** -30)}}])
    assert good == {"report": True, "bits": bits(24.0), "cause": "cancellation", "exact": True}
    assert "error" in wrong
    assert estimate == {**good, "exact": False}
