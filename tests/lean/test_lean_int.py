"""Differential test of the Lean integer semantics (docs/lean.md).

`lake exe airlean-test intcheck` (lean/Cmd/IntCheck.lean) evaluates `AIRLean.Sem.Int`, which is proved equal to
the LLVM 14 specification `AIRLean.Sem.IntSpec` for every width 1..64. Here the same cases run
through the Python interpreter's own closures (tests/sem_ref/compile.py binops, icmp, casts,
select, freeze; tests/sem_ref/intrinsics.py `_make`) and the symbolic engine's concrete integer
rules (tests/symb_ref/ops.int_op, values.py: the Python engine's), and every answer must agree: exhaustively for
widths 1-8, on edge and random values for 16, 32 and 64.

Model choices where Lean answers "unsupported" on purpose (the checker cannot decide them):
`air.clz/ctz(0, true)` (zero is undefined when the flag is set), `extract_bits`/`insert_bits`
with `offset + bits > width` (undefined in Metal), `llvm.bswap` of a width that is not a
multiple of 16 (invalid IR).
"""
from __future__ import annotations

import random
import subprocess
from types import SimpleNamespace as NS

import pytest
from air_ref.ast import IntType, StructType, VecType
from conftest import lean_bin
from sem_ref import intrinsics
from sem_ref.compile import FnCompiler, make_int_binop_closure, make_int_scalar_fn
from sem_ref.state import Bad
from symb_ref import ops as symb_ops
from symb_ref import values as symb_values

pytestmark = pytest.mark.lean

POISON = Bad("undef", 0, False)
BINOPS = {"add": [(), ("nsw",), ("nuw",), ("nsw", "nuw")], "sub": [(), ("nsw",), ("nuw",), ("nsw", "nuw")],
          "mul": [(), ("nsw",), ("nuw",), ("nsw", "nuw")], "shl": [(), ("nsw",), ("nuw",), ("nsw", "nuw")],
          "lshr": [(), ("exact",)], "ashr": [(), ("exact",)], "udiv": [(), ("exact",)],
          "sdiv": [(), ("exact",)], "urem": [()], "srem": [()], "and": [()], "or": [()], "xor": [()]}
PREDS = ["eq", "ne", "ugt", "uge", "ult", "ule", "sgt", "sge", "slt", "sle"]


@pytest.fixture(scope="module")
def intcheck():
    exe = lean_bin("intcheck") / "intcheck"

    def run(lines):
        out = subprocess.run([exe], input="".join(f"{ln}\n" for ln in lines), capture_output=True,
                             text=True, timeout=600, check=True).stdout.splitlines()
        assert len(out) == len(lines)
        return out
    return run


def _values(w, rng):
    """Every value for w <= 8; else edges, every shift amount and random values."""
    if w <= 8:
        return list(range(1 << w))
    m, h = (1 << w) - 1, 1 << (w - 1)
    edge = {0, 1, 2, 3, m, m - 1, h, h - 1, h + 1, 0x7FFF, 0x8000, 0xFFFF, 0xFFFFFF, 0x800000}
    edge |= set(range(w + 2)) | {rng.getrandbits(w) for _ in range(24)}
    return sorted(v & m for v in edge)


def _pairs(w, rng):
    vs = _values(w, rng)
    ps = [(x, y) for x in vs for y in vs]
    return ps + [(x, None) for x in vs[:8]] + [(None, y) for y in vs[:8]] + [(None, None)]


def _tok(v):
    return "p" if v is None else str(v)


class _M:
    """Machine stub: records the first fault an operation reports."""

    def __init__(self):
        self.fault = None

    def report_bad(self, fr, b, line, use, suspect_note=None):
        self.fault = self.fault or "poisonUse"

    def report_div(self, fr, line, msg, tainted):
        self.fault = self.fault or ("divOverflow" if "overflows" in msg else "divByZero")

    def tid_of(self, fr):
        return 0


class _C:
    """FnCompiler stub for the c_* methods and intrinsics._make: operand i is register i."""

    def __init__(self):
        self.M = _M()
        self.L = NS(resolve=lambda t: t)

    def reg(self, v):
        return v.idx

    def dst(self, ins):
        return ins.d

    def _part_op(self, ins):
        return None


def _arg(i, ty, value=None):
    return NS(idx=i, ty=ty, value=value)


def _run(f, M, args, d):
    """Run closure f on operands args (None = poison); the result as intcheck prints it."""
    M.fault = None
    R, S = [], []
    for a in args:
        if isinstance(a, tuple):
            R.append(tuple(0 if x is None else x for x in a))
            S.append(tuple(POISON if x is None else 0 for x in a))
        else:
            R.append(0 if a is None else a)
            S.append(POISON if a is None else 0)
    R.append(0)
    S.append(0)
    fr = NS(R=R, S=S, th=NS(lane=0, pt=False, wit=None))
    f(fr)
    if M.fault:
        return "F " + M.fault
    r, s = fr.R[d], fr.S[d]
    if isinstance(r, tuple) and isinstance(s, tuple):
        return "<" + ",".join("p" if isinstance(si, Bad) else str(ri) for ri, si in zip(r, s)) + ">"
    if isinstance(s, Bad):
        return "p"
    if isinstance(r, tuple):
        return "<" + ",".join(map(str, r)) + ">"
    return str(r)


def _compare(intcheck, cases, allowed_unsupported=lambda name: False):
    """cases: [(lean line, python answer)]; every answer must agree."""
    got = intcheck([c[0] for c in cases])
    bad = [(line, py, lean) for (line, py), lean in zip(cases, got)
           if lean != py and not (lean == "F unsupported" and allowed_unsupported(line))]
    assert not bad, f"{len(bad)} disagreements, first: {bad[:10]}"
    return got


def test_binops(intcheck):
    """Every binary operation and flag combination, sem closures and the symbolic engine's
    concrete rules (value, poison condition, division faults)."""
    rng = random.Random(1)
    cases = []
    for w in (1, 2, 3, 4, 5, 6, 7, 8, 16, 32, 64):
        ps = _pairs(w, rng)
        if w > 8:
            ps = [p for p in ps if p[0] is None or p[1] is None or rng.random() < 0.5]
        for op, fls in BINOPS.items():
            for fl in fls:
                M = _M()
                f = make_int_binop_closure(M, op, fl, w, 0, 1, 2, 1)
                name = ".".join((op,) + fl)
                for x, y in ps:
                    cases.append((f"{name} {w} {_tok(x)} {_tok(y)}", _run(f, M, (x, y), 2)))
    got = _compare(intcheck, cases)
    # the symbolic engine on the same concrete operands (it models poison operands elsewhere)
    eng = NS(fault=False)
    eng.check = lambda st, kind, line, cond, dd, msg: setattr(eng, "fault", bool(cond))
    bad = []
    for (line, _), lean in zip(cases, got):
        name, w, x, y = line.split()
        if "p" in (x, y):
            continue
        op, *fl = name.split(".")
        w, x, y = int(w), int(x), int(y)
        eng.fault = False
        r, oc = symb_ops.int_op(eng, None, NS(op=op, line=1, flags=fl), x, y, None, w)
        if eng.fault:
            sym = "F " + ("divByZero" if y == 0 else "divOverflow")
        else:
            sym = "p" if oc else str(r)
        if sym != lean:
            bad.append((line, sym, lean))
    assert not bad, f"symb: {len(bad)} disagreements, first: {bad[:10]}"


def test_icmp(intcheck):
    rng = random.Random(2)
    cases = []
    for w in (1, 2, 3, 4, 5, 6, 7, 8, 16, 32, 64):
        ps = _pairs(w, rng)
        for p in PREDS:
            f = FnCompiler._icmp_scalar(p, w, 0, 1, 2)
            M = _M()
            for x, y in ps:
                py = _run(f, M, (x, y), 2)
                cases.append((f"icmp.{p} {w} {_tok(x)} {_tok(y)}", py))
                if x is not None and y is not None and w <= 8:
                    assert int(py) == symb_values._icmp_c(p, x, y, w), (p, w, x, y)
    _compare(intcheck, cases)


def test_casts_select_freeze(intcheck):
    rng = random.Random(3)
    cases = []
    C = _C()
    widths = (1, 2, 3, 5, 7, 8, 16, 32, 64)
    for w in widths:
        vs = _values(w, rng) + [None]
        for v in widths:
            for op in ("trunc", "zext", "sext"):
                if (op == "trunc") != (v < w) or v == w:
                    continue
                ins = NS(args=[_arg(0, IntType(w))], ty=IntType(v), d=1)
                f = getattr(FnCompiler, "c_" + op)(C, ins, None)
                for x in vs:
                    py = _run(f, C.M, (x,), 1)
                    cases.append((f"{op}.{v} {w} {_tok(x)}", py))
                    if x is not None:
                        assert int(py) == symb_values.resize(x, w, v, op == "sext"), (op, w, v, x)
        ins = NS(args=[_arg(0, IntType(1)), _arg(1, IntType(w)), _arg(2, IntType(w))],
                 ty=IntType(w), d=3)
        f = FnCompiler.c_select(C, ins, None)
        for c in (0, 1, None):
            for x, y in ((vs[0], vs[-2]), (None, vs[-2]), (vs[-2], None)):
                cases.append((f"select {w} {_tok(c)} {_tok(x)} {_tok(y)}", _run(f, C.M, (c, x, y), 3)))
        f = FnCompiler.c_freeze(C, NS(args=[_arg(0, IntType(w))], ty=IntType(w), d=1), None)
        for x in vs:
            cases.append((f"freeze {w} {_tok(x)}", _run(f, C.M, (x,), 1)))
    _compare(intcheck, cases)


LLVM1 = ["ctpop", "bitreverse", "bswap"]
LLVM1F = ["abs", "ctlz", "cttz"]
LLVM2 = ["smax", "smin", "umax", "umin", "sadd.sat", "uadd.sat", "ssub.sat", "usub.sat"]
OVF = ["sadd", "uadd", "ssub", "usub", "smul", "umul"]
AIR1 = ["abs", "popcount", "reverse_bits"]
AIR2 = ["max", "min", "abs_diff", "mul_hi", "add_sat", "sub_sat", "hadd", "rhadd", "rotate",
        "mul24"]
AIR3 = ["max3", "min3", "median3", "clamp", "mad_hi", "mad_sat", "mad24"]


def _intr(C, name, w, tys, flag=None):
    args = [_arg(i, t) for i, t in enumerate(tys)]
    if flag is not None:
        args.append(_arg(len(args), IntType(1), flag))
    rty = StructType((IntType(w), IntType(1))) if "with.overflow" in name else IntType(w)
    ins = NS(args=args, ty=rty, line=1, op="call", extra={"callee": name}, d=len(args))
    return intrinsics._make(C, ins, name, len(args)), len(args)


def _triples(w, rng):
    if w <= 4:
        vs = list(range(1 << w))
        return [(x, y, z) for x in vs for y in vs for z in vs]
    vs = _values(w, rng)
    return [(rng.choice(vs), rng.choice(vs), rng.choice(vs)) for _ in range(600)]


def _unsupported_ok(line):
    name, w, *args = line.split()
    if name.startswith(("air.clz", "air.ctz")):
        return args[0] == "0" and args[1].startswith("1")
    if name.startswith(("air.extract_bits", "air.insert_bits")):
        off, bits = (int(a.split(":")[0]) for a in args[-2:])
        return off + bits > int(w) or off >= int(w)
    return name.startswith("llvm.bswap") and int(w) % 16 != 0


def test_intrinsics(intcheck):
    """The LLVM and AIR integer intrinsics through intrinsics._make, the interpreter's own
    dispatch by name."""
    rng = random.Random(4)
    cases = []
    C = _C()

    def add(name, w, tys, ops, flag=None, tail=""):
        f, d = _intr(C, name, w, tys, flag)
        for xs in ops:
            py = _run(f, C.M, xs + ((flag,) if flag is not None else ()), d)
            line = f"{name} {w} " + " ".join(map(_tok, xs)) + (f" {flag}:1" if flag is not None else "")
            cases.append((line + tail, py))

    for w in (1, 2, 3, 4, 5, 6, 7, 8, 16, 32, 64):
        t = IntType(w)
        vs = _values(w, rng)
        ps = _pairs(w, rng) if w <= 8 else [(rng.choice(vs), rng.choice(vs)) for _ in range(1500)]
        ones = [(x,) for x in vs] + [(None,)]
        for b in LLVM1:
            if b == "bswap" and w % 8:
                continue
            add(f"llvm.{b}.i{w}", w, [t], ones)
        for b in LLVM1F:
            for fl in (0, 1):
                add(f"llvm.{b}.i{w}", w, [t], ones, flag=fl)
        for b in LLVM2:
            add(f"llvm.{b}.i{w}", w, [t, t], ps)
        for b in ("fshl", "fshr"):
            add(f"llvm.{b}.i{w}", w, [t, t, t], _triples(w, rng))
        for b in OVF:
            f, d = _intr(C, f"llvm.{b}.with.overflow.i{w}", w, [t, t])
            for x, y in ps:
                py = _run(f, C.M, (x, y), d)
                if py.startswith("<"):
                    py = "{" + py[1:-1] + "}"
                elif py == "p":
                    py = "{p,p}"
                cases.append((f"llvm.{b}.with.overflow.i{w} {w} {_tok(x)} {_tok(y)}", py))
        for s in ("s", "u"):
            for fam in AIR1:
                add(f"air.{fam}.{s}.i{w}", w, [t], ones)
            for fam in AIR2:
                add(f"air.{fam}.{s}.i{w}", w, [t, t], ps)
            for fam in AIR3:
                add(f"air.{fam}.{s}.i{w}", w, [t, t, t], _triples(w, rng))
            i32 = IntType(32)
            f, d = _intr(C, f"air.extract_bits.{s}.i{w}", w, [t, i32, i32])
            g, e = _intr(C, f"air.insert_bits.{s}.i{w}", w, [t, t, i32, i32])
            for off in range(min(w, 9) + 1) if w <= 8 else (0, 1, w // 2, w - 1, w):
                for bits in sorted({0, 1, 2, w - off, w - off + 1, w // 2, w}):
                    for x in (vs[-1], vs[len(vs) // 2], rng.choice(vs)):
                        cases.append((f"air.extract_bits.{s}.i{w} {w} {x} {off}:32 {bits}:32",
                                      _run(f, C.M, (x, off, bits), d)))
                        y = rng.choice(vs)
                        cases.append((f"air.insert_bits.{s}.i{w} {w} {x} {y} {off}:32 {bits}:32",
                                      _run(g, C.M, (x, y, off, bits), e)))
        for fam in ("clz", "ctz"):
            for fl in (0, 1):
                add(f"air.{fam}.i{w}", w, [t], ones, flag=fl)
    _compare(intcheck, cases, _unsupported_ok)


def test_vectors(intcheck):
    """Lane-wise lifting: vector binops (compile.FnCompiler.vec_binop) and select."""
    rng = random.Random(5)
    cases = []
    C = _C()
    for w in (8, 32):
        vs = _values(w, rng)
        for op, fls in BINOPS.items():
            for fl in fls:
                f = FnCompiler.vec_binop(C, make_int_scalar_fn(op, fl, w), 0, 1, 2, 3,
                                         NS(op=op, line=1))
                for _ in range(60):
                    xs = tuple(rng.choice(vs + [None]) for _ in range(3))
                    ys = tuple(rng.choice(vs[:4] + vs + [None]) for _ in range(3))
                    cases.append((f"{'.'.join((op,) + fl)} {w} {','.join(map(_tok, xs))} "
                                  f"{','.join(map(_tok, ys))}", _run(f, C.M, (xs, ys), 2)))
        vt, ct = VecType(3, IntType(w)), VecType(3, IntType(1))
        ins = NS(args=[_arg(0, ct), _arg(1, vt), _arg(2, vt)], ty=vt, d=3)
        f = FnCompiler.c_select(C, ins, None)
        for _ in range(40):
            c = tuple(rng.choice([0, 1, None]) for _ in range(3))
            xs = tuple(rng.choice(vs + [None]) for _ in range(3))
            ys = tuple(rng.choice(vs + [None]) for _ in range(3))
            cases.append((f"select {w} {','.join(map(_tok, c))} {','.join(map(_tok, xs))} "
                          f"{','.join(map(_tok, ys))}", _run(f, C.M, (c, xs, ys), 3)))
    _compare(intcheck, cases)
