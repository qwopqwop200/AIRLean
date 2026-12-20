"""`lake exe airlean-bin symbcheck` (lean/Cmd/SymbCheck.lean) against the engine's terms.

symbcheck answers `valid` only when Lean's verified LRAT checker accepts CaDiCaL's proof for the
CNF of the proved, simplified encoding with the proved quotient facts
(`AIRLean.Symb.Prog.holds_of_check_divFacts`), and `invalid` only with inputs on which its own
evaluation falsifies the goal. Here: on random formulas over every
operation and small widths its verdicts agree with an exhaustive evaluation of the engine's
terms (airlean/symb/bv.py: what the search and its models rest on), and its counterexamples
satisfy them; it decides queries harvested from real symbolic runs as z3 did when they were
recorded (tests/fixtures/symb_queries.q.gz), ring identities of 32- and 64-bit products and
bounds of quotients of products; a solver that lies is not believed.
"""
from __future__ import annotations

import gzip
import random
from pathlib import Path

import pytest
from conftest import lean_bin

from airlean.symb import bv, lean, solver

FX = Path(__file__).resolve().parents[1] / "fixtures" / "symb_queries.q.gz"
pytestmark = pytest.mark.lean


@pytest.fixture(scope="module")
def exe() -> Path:
    lean_bin("symbcheck")
    return lean.EXE


def _run(cases, exe, timeout=60, args=()):
    """[(Booleans, satisfiable?)] -> the cases where symbcheck disagrees, the answers. An
    `invalid` answer must come with inputs that satisfy the Booleans here."""
    qs, names = [], []
    for a, _ in cases:
        names.append({})
        qs.append(bv.to_query(a, names[-1]))
    out = lean.run(qs, timeout=timeout, exe=exe, args=args)
    bad = []
    for (a, sat), o, n in zip(cases, out, names):
        v = o.split()[0]
        ok = v == "valid" if not sat else \
            v == "invalid" and bv.value(bv.And(*a), bv.model(o, n)) == 1
        if not ok and not o.startswith("unknown limit"):
            bad.append((bv.sexpr(bv.And(*a), 300), o))
    return bad, out


def test_harvested_queries(exe):
    """Queries the symbolic engine asked while checking the test_symb kernels (32- and 64-bit
    address arithmetic, divisions by constants), with the answers z3 gave when they were
    recorded."""
    texts = gzip.decompress(FX.read_bytes()).decode().split("# query ")[1:]
    want = [t.split("\n", 1)[0] for t in texts]
    qs = [t.split("\n", 1)[1] for t in texts]
    for args in ((), ("--plain", "--no-trim")):
        out = lean.run(qs, exe=exe, args=args)
        got = ["unsat" if o.startswith("valid") else "sat" if o.startswith("invalid") else o
               for o in out]
        assert got == want, args
        assert want.count("unsat") >= 20 and want.count("sat") >= 10


def test_findings_are_proved_from_the_air(exe):
    """Stage C runs symbcheck on every finding, and every DEFINITE carries its `valid` answer,
    here built by Lean from the AIR."""
    import test_symb as ts
    r = ts.ir_check(ts.OOB_STORE)
    assert r.definite() and all(f.details["symbcheck"].startswith("valid") for f in r.definite())
    assert {f.details["symbcheck_path"] for f in r.definite()} == {"air"}


def test_air_claims_agree_with_the_search(monkeypatch):
    """`symbcheck --air` refuting a claim the search proves on the stage-C query is a tool bug;
    when it cannot build the formula the terms of the query decide (details.symbcheck_path).
    On the Python reference engine (tests/symb_ref/), whose symbcheck answers can be faked;
    lean/AIRLean/Symb/Search.lean decides the same way."""
    import test_symb as ts
    from symb_ref import check as ref
    from symb_ref import lean as ref_lean
    real = ref_lean.run

    def fake(air_answer):
        return lambda qs, timeout=60, args=(): \
            [air_answer] if "--air" in args else real(qs, timeout=timeout, args=args)
    monkeypatch.setattr(ref_lean, "run", fake("invalid ms=1"))
    with pytest.raises(lean.Mismatch, match="from the AIR"):
        ref.check_all_threads(*ts.ir_launch(ts.OOB_STORE), use_cache=False)
    monkeypatch.setattr(ref_lean, "run", fake("unsupported instruction not supported ms=1"))
    r = ref.check_all_threads(*ts.ir_launch(ts.OOB_STORE), use_cache=False)
    assert r.definite() and {f.details["symbcheck_path"] for f in r.definite()} == {"to_query"}


def test_lean_to_query_fallback_is_capped_to_suspect():
    """Production Stage C (`leaneval --symb`) never promotes an unproved `to_query` fallback to
    DEFINITE: a construct unsupported by `SymEval.formula` (such as `unreachable`) stays SUSPECT."""
    import test_symb as ts

    from airlean.dispatch import SUSPECT

    unreach = """entry:
  unreachable"""
    r = ts.ir_check(unreach)
    assert not r.definite(), r.findings
    susp = [f for f in r.findings if f.tier == SUSPECT and f.kind == "undef-use"]
    assert susp, r.findings
    assert any("to_query fallback capped to SUSPECT" in f.details.get("reason", "") for f in susp), susp


def _term(rng, vs, w, depth):
    """A random term of width w."""
    if depth == 0 or rng.random() < 0.2:
        c = [v for v in vs if v.w == w]
        if c and rng.random() < 0.7:
            return rng.choice(c)
        return bv.BitVecVal(rng.choice([0, 1, 2, (1 << w) - 1, 1 << (w - 1), rng.getrandbits(w)]), w)
    k = rng.randrange(9)
    x = _term(rng, vs, w, depth - 1)
    if k == 0:
        y = _term(rng, vs, w, depth - 1)
        return rng.choice([lambda: x + y, lambda: x - y, lambda: x * y, lambda: bv.UDiv(x, y),
                           lambda: bv.URem(x, y), lambda: x / y, lambda: bv.SRem(x, y), lambda: x % y,
                           lambda: x & y, lambda: x | y, lambda: x ^ y, lambda: x << y,
                           lambda: bv.LShR(x, y), lambda: x >> y])()
    if k == 1:
        return rng.choice([-x, ~x])
    if k == 2 and w > 1:
        lo = rng.randrange(w)
        return bv.ZeroExt(lo, bv.Extract(w - 1 - lo, 0, x)) if rng.random() < 0.5 else \
            bv.SignExt(lo, bv.Extract(w - 1, lo, x))
    if k == 3 and w > 1:
        h = rng.randrange(1, w)
        return bv.Concat(_term(rng, vs, w - h, depth - 1), bv.Extract(h - 1, 0, x))
    if k == 4:
        return bv.If(_pred(rng, vs, depth - 1), x, _term(rng, vs, w, depth - 1))
    return x


def _pred(rng, vs, depth):
    w = rng.choice([1, 3, 4, 8])
    x, y = _term(rng, vs, w, depth), _term(rng, vs, w, depth)
    p = rng.choice([x == y, bv.ULT(x, y), bv.ULE(x, y), bv.UGT(x, y), x < y, x <= y, x > y,
                    x >= y, x != y])
    if depth > 0 and rng.random() < 0.3:
        p = rng.choice([bv.And, bv.Or, bv.Xor])(p, _pred(rng, vs, depth - 1))
    if rng.random() < 0.2:
        p = bv.Not(p)
    if rng.random() < 0.2:
        p = bv.And(p, rng.choice([bv.uadd_ovf, bv.sadd_ovf, bv.ssub_ovf, bv.umul_ovf,
                                  bv.smul_ovf])(x, y))
    return p


def _enumerate(q):
    """Is the conjunction q satisfiable? Every value of its inputs (the solver's enumeration),
    None if there are too many."""
    rows, _ = solver.extend(solver.Rows({}, 1), bv.And(*q))
    return None if rows is None else rows.n > 0


@bv.fresh_context()
def test_random_formulas_agree_with_the_terms(exe):
    """Random formulas over every operation and small widths (division by zero, shifts by the
    width or more, the most negative value, the overflow predicates), half of them
    unsatisfiable, each decided by evaluating the terms on every value of their inputs: symbcheck
    agrees, with the simplifier and the proof trimming on and off (`--plain --no-trim`)."""
    rng = random.Random(14)
    vs = [bv.BitVec(f"v{w}_{i}", w) for w in (1, 3, 4, 8) for i in range(2)]
    cases = {True: [], False: []}
    while min(len(c) for c in cases.values()) < 150:
        q = [_pred(rng, vs, 3) for _ in range(rng.choice([1, 2, 3]))]
        sat = _enumerate(q)
        if sat is not None and len(cases[sat]) < 150 and not bv.is_bv_value(bv.And(*q)):
            cases[sat].append((q, sat))
    cases = cases[True] + cases[False]
    # widths stay small: an identity of products of two wide unknowns can take CaDiCaL minutes
    # (the harvested queries cover 32 and 64 bits)
    for args in ((), ("--plain", "--no-trim")):
        bad, out = _run(cases, exe, timeout=5, args=args)
        assert not bad, (args, bad[:5])
        assert not any(o.startswith("unknown") for o in out)


def _poly(rng, vs, depth):
    """A random ring expression (+, -, *, negation, constants) over vs: (term, its polynomial
    {sorted tuple of vars: coefficient})."""
    if depth == 0 or rng.random() < 0.25:
        if rng.random() < 0.8:
            v = rng.choice(vs)
            return v, {(v.p,): 1}
        c = rng.getrandbits(8)
        return bv.BitVecVal(c, vs[0].w), {(): c}
    (x, px), (y, py) = _poly(rng, vs, depth - 1), _poly(rng, vs, depth - 1)
    k = rng.randrange(4)
    if k == 3:
        return -x, {m: -c for m, c in px.items()}
    if k == 2:
        p = {}
        for mx, cx in px.items():
            for my, cy in py.items():
                m = tuple(sorted(mx + my))
                p[m] = p.get(m, 0) + cx * cy
        return x * y, p
    p = dict(px)
    for m, c in py.items():
        p[m] = p.get(m, 0) + (c if k == 0 else -c)
    return (x + y if k == 0 else x - y), p


def _monomials(p, vs, w):
    """The sum of monomials of polynomial p, as a term."""
    by = {v.p: v for v in vs}
    acc = bv.BitVecVal(0, w)
    for m, c in sorted(p.items()):
        t = bv.BitVecVal(c, w)
        for name in m:
            t = t * by[name]
        acc = acc + t
    return acc


@pytest.mark.parametrize("w", [32, 64])
def test_product_identities(exe, w):
    """Ring identities between products of wide unknowns: the SAT problem of the bit-blasted
    multipliers takes CaDiCaL minutes, the polynomials of the simplifier (AIRLean.Symb.Poly)
    decide them before bit-blasting. Random ones are a term against its sum of monomials; the
    non-identities (off by `x * y`) stay `invalid` with a model."""
    x, y, z = (bv.BitVec(n, w) for n in "xyz")
    fixed = [x * y != y * x, (x * y) * z != x * (y * z), (x + 1) * y != x * y + y,
             (x + y) * (x + y) != x * x + 2 * x * y + y * y, (x - y) * (x + y) != x * x - y * y]
    rng = random.Random(w)
    rand = [_poly(rng, [x, y, z], 4) for _ in range(40)]
    eqs = [t != _monomials(p, [x, y, z], w) for t, p in rand]
    cases = [([q], False) for q in fixed + eqs if not bv.is_bv_value(q)]
    cases += [([t != _monomials(p, [x, y, z], w) + x * y], True) for t, p in rand[:10]]
    bad, out = _run(cases, exe, timeout=20)
    assert not bad, bad[:5]
    assert not any(o.startswith("unknown") for o in out), [o for o in out if o.startswith("unknown")]
    assert max(int(o.rsplit("ms=", 1)[1]) for o in out[:len(fixed)]) < 1000, out


@bv.fresh_context()
def test_quotients_of_products(exe):
    """`x * y / m < y` from `x < m` and `0 < y` (the source index of nearest-neighbour
    resampling; a product that wraps is smaller): CaDiCaL does not find it through 64-bit
    multiplier and divider circuits within its conflict limit; symbcheck adds it as a proved fact
    (`AIRLean.Symb.Prog.holds_of_withDivFacts`). Where it does not hold (`x <= m`, `y = 0`) the
    answer stays `invalid`, with a model."""
    x, y, m = (bv.BitVec(n, 21) for n in "xym")
    X, Y, M = (bv.ZeroExt(43, v) for v in (x, y, m))
    q = bv.UDiv(X * Y, M)
    one = bv.BitVecVal(1, 64)
    unsat = [[bv.ULT(X, M), bv.UGE(Y, one), bv.UGE(q, Y)],
             [bv.ULT(Y, M), bv.UGE(X, one), bv.UGE(q, X)],
             # stage C's resample_u64 bound: 4 * q + 4 <= 4 * y
             [bv.ULT(X, M), bv.UGE(Y, one), bv.UGT(4 * q + 4, 4 * Y)]]
    a, b, c = (bv.BitVec(n, 32) for n in "abc")
    unsat.append([bv.ULT(a, c), bv.UGE(b, 1), bv.UGE(bv.UDiv(a * b, c), b)])  # a * b wraps
    sat = [[bv.ULE(X, M), bv.UGE(Y, one), bv.UGE(q, Y)],                    # x = m
           [bv.ULT(X, M), bv.UGE(q, Y)]]                                    # y = 0
    bad, out = _run([(u, False) for u in unsat] + [(s, True) for s in sat], exe, timeout=20)
    assert not bad, bad
    assert not any(o.startswith("unknown") for o in out), out
    # without the facts (--plain) the first stays out of reach
    plain = lean.run([bv.to_query(unsat[0])], exe=exe, args=("--plain", "--conflicts", "20000"))
    assert plain[0].startswith("unknown limit"), plain


def test_a_lying_solver_is_not_believed(exe, tmp_path):
    """A solver that claims UNSAT with a bogus proof, or SAT with a model that does not
    falsify the goal, gives `unknown`."""
    unsat = tmp_path / "unsat.sh"
    unsat.write_text('#!/bin/sh\necho garbage > "$2"\necho "s UNSATISFIABLE"\nexit 20\n')
    sat = tmp_path / "sat.sh"
    sat.write_text('#!/bin/sh\necho "s SATISFIABLE"\necho "v 0"\nexit 10\n')
    for f in (unsat, sat):
        f.chmod(0o755)
    x = bv.BitVec("x", 8)
    false_q = bv.to_query([bv.ULT(x, 3), bv.UGT(x, 5)])     # unsatisfiable: goal valid
    true_q = bv.to_query([x == 7])                             # satisfiable: goal invalid
    assert lean.run([true_q], exe=exe, cadical=str(unsat))[0].startswith("unknown proof rejected")
    assert lean.run([false_q], exe=exe, cadical=str(sat))[0].startswith(
        "unknown model does not falsify")
    assert lean.run([false_q, true_q], exe=exe)[0].startswith("valid")


def test_malformed_queries_are_errors(exe):
    """The width check of the parser: the answer is `error`, never a verdict."""
    qs = ["var 8 x\nadd 16 0 0\nult 1 1 #3\ngoal 2\n",     # operand read at another width
          "var 8 x\nult 1 0 #300\ngoal 1\n",                # immediate wider than 8 bits
          "var 8 x\nzext 4 0\nult 1 1 #3\ngoal 2\n",       # zext to fewer bits
          "var 8 x\nult 1 0 #3\ngoal 0\n",                  # goal of width 8
          "var 8 x\nult 1 3 #3\ngoal 1\n"]                  # forward reference
    out = lean.run(qs, exe=exe)
    assert all(o.startswith("error") for o in out), out
