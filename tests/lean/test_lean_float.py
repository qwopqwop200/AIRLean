"""Bit-exact floats in Lean against the Python interpreter (docs/lean.md).

`lake exe airlean-test floatcheck` (lean/Cmd/FloatCheck.lean) answers questions about lean/AIRLean/Sem/Float.lean
in batch; the expected answers come from the interpreter's own code: compile.make_float_binop_closure,
make_fcmp_fn, the FnCompiler cast methods, intrinsics._air_float, _llvm and _convert, run on a
one-instruction frame. `floatcheck --self` compares Sem.Float's IEEE core with Sem.FloatSpec.

A Lean result marked approximate must have a Python result the interpreter marks approximate or
cannot model bit for bit (a binary64 NaN, whose payload the host CPU keeps); otherwise the bits
must be equal.
"""
from __future__ import annotations

import random
import subprocess
from pathlib import Path
from types import SimpleNamespace as NS

import pytest
from air_ref.ast import FloatType, IntType, Local
from conftest import lean_bin
from sem_ref import compile as cp
from sem_ref import fp
from sem_ref import intrinsics as it
from sem_ref.layout import FLOAT_FROM_BITS as FB
from sem_ref.layout import FLOAT_TO_BITS as TB

pytestmark = pytest.mark.lean
KINDS = ("half", "bfloat", "float", "double")
WIDTH = {"half": 16, "bfloat": 16, "float": 32, "double": 64}
SUFFIX = {"half": "f16", "bfloat": "bf16", "float": "f32", "double": "f64"}
SIGN = {k: 1 << (w - 1) for k, w in WIDTH.items()}
INF = {"half": 0x7C00, "bfloat": 0x7F80, "float": 0x7F800000, "double": 0x7FF0000000000000}
ONE = {"half": 0x3C00, "bfloat": 0x3F80, "float": 0x3F800000, "double": 0x3FF0000000000000}
FRAC = {k: (1 << p) - 1 for k, p in (("half", 10), ("bfloat", 7), ("float", 23), ("double", 52))}
PREDS = ("false", "oeq", "ogt", "oge", "olt", "ole", "one", "ord", "ueq", "ugt", "uge", "ult",
         "ule", "une", "uno", "true")


@pytest.fixture(scope="module")
def floatcheck() -> Path:
    return lean_bin("floatcheck") / "floatcheck"


def ask(exe, questions):
    r = subprocess.run([str(exe)], input="".join(q + "\n" for q in questions), capture_output=True,
                       text=True, timeout=1800)
    assert r.returncode == 0, r.stderr[-2000:]
    out = r.stdout.splitlines()
    assert len(out) == len(questions)
    return out


# --------------------------------------------------------------------------- the interpreter

def _ctx(ftz):
    M = NS(ftz=ftz)
    return NS(M=M, L=NS(resolve=lambda t: t), reg=lambda v: int(v.name), defs={}, folds_memo={},
              fn=NS(blocks=[]), narrow_values=set(), cur_line=0)


def _run(f, vals):
    fr = NS(R=list(vals) + [None], S=[0] * (len(vals) + 1), th=None)
    f(fr)
    return fr.R[-1], fr.S[-1] != 0


def _ins(kind, n, ty=None, name=""):
    t = FloatType(kind)
    return NS(args=[Local(str(i), t) for i in range(n)], ty=ty or t, line=0, flags=(), op="call",
              extra={"callee": name}, res=str(n))


def _out(kind, r, approx):
    return (TB[kind](r), approx)


def py_bin(op, kind, ftz, a, b):
    f = cp.make_float_binop_closure(op, kind, ftz, 0, 1, 2)
    return _out(kind, *_run(f, [FB[kind](a), FB[kind](b)]))


def py_fcmp(pred, kind, ftz, a, b):
    return cp.make_fcmp_fn(pred, ftz and kind == "float")(FB[kind](a), FB[kind](b))


def _cast(method, ftz, sty, dty):
    """The scalar function an FnCompiler cast method builds (`conv(st, dt)`)."""
    got = []
    me = NS(M=NS(ftz=ftz), L=NS(resolve=lambda t: t), dst=lambda ins: 0, reg=lambda v: 0,
            _float_cast=lambda ins, conv: got.append(conv(sty, dty)) or got[0], defs={})
    getattr(cp.FnCompiler, method)(me, NS(args=[NS(ty=sty)], ty=dty, line=0), None)
    return got[0]


def py_fpcast(method, k, ko, ftz, a):
    r, _ = _cast(method, ftz, FloatType(k), FloatType(ko))(FB[k](a))
    return TB[ko](r)


def py_itof(signed, w, ko, x):
    r, _ = _cast("c_sitofp" if signed else "c_uitofp", False, IntType(w), FloatType(ko))(x)
    return TB[ko](r), signed and w == 64 and ko == "half" and fp.s64_half_inf(cp.sext(x, 64))


def py_fptoi(signed, w, k, a):
    r, msg = _cast("c_fptosi" if signed else "c_fptoui", False, FloatType(k), IntType(w))(FB[k](a))
    return None if msg else r


def py_air(fam, kind, ftz, args):
    name = f"air.{fam}.{SUFFIX[kind]}"
    ins = _ins(kind, len(args), name=name)
    f = it._air_float(_ctx(ftz), ins, fam, name.split("."), len(args), kind)
    if f is None:
        return None
    return _out(kind, *_run(f, [FB[kind](a) for a in args]))


def py_llvm(base, kind, ftz, args):
    name = f"llvm.{base}.{SUFFIX[kind]}"
    ins = _ins(kind, len(args), name=name)
    f = it._llvm(_ctx(ftz), ins, name, name.split("."), len(args))
    if f is None:
        return None
    return _out(kind, *_run(f, [FB[kind](a) for a in args]))


def py_fsat(signed, w, k, ftz, a):
    """air.convert.<s|u>.i<w>.f.<k> (intrinsics._convert)."""
    dk = "s" if signed else "u"
    name = f"air.convert.{dk}.i{w}.f.{SUFFIX[k]}"
    ins = _ins(k, 1, ty=IntType(w))
    f = it._convert(_ctx(ftz), ins, name, name.split("."), 1)
    return _run(f, [FB[k](a)])[0]


# --------------------------------------------------------------------------- operands

def edges(k):
    s, f, i, o = SIGN[k], FRAC[k], INF[k], ONE[k]
    qn = i | (f + 1) >> 1
    base = [0, 1, 2, 3, f, f - 1, f + 1, f + 2, o, o + 1, o - 1, o + (f + 1) // 2, o + f + 1,
            i - 1, i - f - 1, i, qn, i + 1, qn + 1, o + (f + 1) // 4, o - (f + 1) // 4]
    return base + [v | s for v in base]


def operands(k, n, rng):
    m = (1 << WIDTH[k]) - 1
    e = edges(k)
    out = [(a, b) for a in e for b in e]
    for _ in range(n):
        a = rng.getrandbits(WIDTH[k])
        c = rng.randrange(6)
        if c == 0:
            b = rng.choice(e)
        elif c in (1, 2):
            b = (a + rng.randrange(-32, 32)) & m      # cancellation, ties
        elif c == 3:
            b = (a ^ SIGN[k]) + rng.randrange(-4, 4) & m
        else:
            b = rng.getrandbits(WIDTH[k])
        out.append((a, b) if rng.random() < .5 else (b, a))
    return out


def _check(exe, cases, py_answer):
    """cases: (question, python args); py_answer(args) -> (bits, approx) | bits | None (no
    model: "U") | "P" (poison)."""
    got = ask(exe, [q for q, _ in cases])
    bad = []
    for (q, args), g in zip(cases, got):
        want = py_answer(*args)
        if want is None or want == "P":
            if g != (want or "U"):
                bad.append((q, g, want or "U"))
            continue
        wbits, wapprox = want if isinstance(want, tuple) else (want, False)
        if g in ("U", "P"):
            bad.append((q, g, f"{wbits:x}"))
            continue
        gbits, gapprox = int(g.split()[0], 16), g.endswith(" A")
        if wapprox and not gapprox:
            bad.append((q, g, f"{wbits:x} A"))
        elif not gapprox and gbits != wbits:
            bad.append((q, g, f"{wbits:x}"))
    first = {}
    for b in bad:
        first.setdefault(" ".join(b[0].split()[:3]), b)
    assert not bad, f"{len(bad)} of {len(cases)} differ: {sorted(first.values())}"


# --------------------------------------------------------------------------- tests

def test_core_equals_specification(floatcheck):
    """Sem.Float's IEEE core against Sem.FloatSpec (Lean core's float model)."""
    r = subprocess.run([str(floatcheck), "--self", "100000", "20261214"], capture_output=True,
                       text=True, timeout=1800)
    assert r.returncode == 0 and r.stdout.endswith(" 0 mismatches\n"), r.stdout[-3000:]


@pytest.mark.parametrize("k", KINDS)
def test_binary_ops(floatcheck, k):
    rng = random.Random(k)
    ops = operands(k, 4000, rng)
    cases = []
    for ftz in (0, 1):
        for a, b in ops:
            for op in ("fadd", "fsub", "fmul", "fdiv", "frem"):
                cases.append((f"bin {op} {k} {ftz} {a:x} {b:x}", (op, k, ftz, a, b)))
    _check(floatcheck, cases, lambda op, k, z, a, b: py_bin(op, k, bool(z), a, b))
    cases = [(f"fcmp {p} {k} {z} {a:x} {b:x}", (p, k, z, a, b))
             for z in (0, 1) for a, b in ops[:3000] for p in PREDS]
    _check(floatcheck, cases, lambda p, k, z, a, b: (py_fcmp(p, k, bool(z), a, b), False))


def test_tiny_results_flush_on_the_exact_value(floatcheck):
    """Products, quotients and fmas near +-2^-126, where Apple GPUs flush on the exact value
    (fp.rz32, Float.tinyFix): fp32 fmul / fdiv / air.divide / fma and bfloat fma."""
    import struct
    rng = random.Random("tiny")

    def b32(x):
        return struct.unpack("<I", struct.pack("<f", x))[0]
    cases = []
    for i in range(3000):
        a = rng.uniform(1, 2) * 2.0 ** rng.randrange(-60, 0) * rng.choice((-1, 1))
        t = 2.0 ** -126 * (1 + rng.uniform(-1, 1) * 2.0 ** -22)
        a, b = b32(a), b32(t / a) + rng.randrange(-1, 2)
        c = b32(rng.choice((0.0, 2.0 ** -126, -2.0 ** -126, 2.0 ** -125, -2.0 ** -125)))
        if i % 4 == 0:            # a * b near 2^-152, c = +-2^-126
            a, b = (b32(rng.uniform(1, 2) * 2.0 ** -76 * rng.choice((-1, 1))) for _ in "ab")
            c = b32(rng.choice((2.0 ** -126, -2.0 ** -126)))
        q = (b32(1 - 2.0 ** -24) + rng.randrange(-2, 3), b32(2.0 ** rng.randrange(100, 127)))
        for z in (0, 1):
            cases += [(f"bin fmul float {z} {a:x} {b:x}", ("bin", "fmul", "float", z, (a, b))),
                      (f"bin fdiv float {z} {q[0]:x} {q[1]:x}", ("bin", "fdiv", "float", z, q)),
                      (f"air divide float {z} {q[0]:x} {q[1]:x}", ("air", "divide", "float", z, q)),
                      (f"air fma float {z} {a:x} {b:x} {c:x}", ("air", "fma", "float", z, (a, b, c)))]
            h = [x >> 16 for x in (a, b, c)]
            cases.append((f"llvm fmuladd bfloat {z} " + " ".join(f"{x:x}" for x in h),
                          ("llvm", "fmuladd", "bfloat", z, h)))

    def py(which, f, k, z, xs):
        if which == "bin":
            return py_bin(f, k, bool(z), *xs)
        return (py_air if which == "air" else py_llvm)(f, k, bool(z), list(xs))
    _check(floatcheck, cases, py)
    flushed = sum(py("bin", "fmul", "float", 1, xs) == (0, False) and
                  py("bin", "fmul", "float", 0, xs)[0] == 0x800000 for (_, (_, _, _, z, xs)) in
                  cases[::10])
    assert flushed > 20


@pytest.mark.parametrize("k", KINDS)
def test_air_and_llvm_intrinsics(floatcheck, k, monkeypatch):
    from sem_ref import mathtab
    monkeypatch.setattr(mathtab, "tables", lambda: None)   # Lean's Float has no GPU tables
    rng = random.Random("intr" + k)
    ops = operands(k, 1500, rng)
    two = ["fmax", "fmin", "fast_fmax", "copysign", "fmod", "fast_fmod", "fdim", "divide",
           "fast_divide", "step", "pow", "powr", "atan2", "nextafter"]
    one = ["sqrt", "fast_sqrt", "rsqrt", "fast_rsqrt", "floor", "ceil", "trunc", "rint", "round",
           "sign", "fabs", "saturate", "exp", "exp2", "exp10", "log", "log2", "log10", "sin",
           "cos", "tan", "asin", "acos", "atan", "sinh", "cosh", "tanh", "asinh", "acosh",
           "atanh", "sinpi", "cospi", "tanpi", "fract", "erf", "frexp"]
    three = ["fma", "fmax3", "fmin3", "fmedian3", "clamp", "mix"]
    lone = ["sqrt", "floor", "ceil", "trunc", "rint", "round", "nearbyint", "roundeven",
            "fabs", "exp", "exp2", "log", "log2", "log10", "sin", "cos"]
    ltwo = ["minnum", "maxnum", "minimum", "maximum", "copysign", "pow"]
    cases = []
    for z in (0, 1):
        for i, (a, b) in enumerate(ops):
            c = ops[(i * 7 + 3) % len(ops)][0]
            fams = [(f, (a,)) for f in one] + [(f, (a, b)) for f in two] + \
                [(f, (a, b, c)) for f in three]
            cases += [(f"air {f} {k} {z} " + " ".join(f"{x:x}" for x in xs), ("air", f, k, z, xs))
                      for f, xs in fams]
            fams = [(f, (a,)) for f in lone] + [(f, (a, b)) for f in ltwo] + \
                [(f, (a, b, c)) for f in ("fma", "fmuladd")]
            cases += [(f"llvm {f} {k} {z} " + " ".join(f"{x:x}" for x in xs), ("llvm", f, k, z, xs))
                      for f, xs in fams]

    def py(which, f, k, z, xs):
        if f == "erf":
            return None             # no erf in Lean core: Lean has no model (fail closed)
        if which == "air":
            return py_air(f, k, bool(z), list(xs))
        return py_llvm(f, k, bool(z), list(xs))
    _check(floatcheck, cases, py)


@pytest.mark.parametrize("k", KINDS)
def test_conversions(floatcheck, k):
    rng = random.Random("cvt" + k)
    xs = [a for a, _ in operands(k, 6000, rng)]
    _conversions(floatcheck, k, xs)


@pytest.mark.slow
@pytest.mark.parametrize("k", ("half", "bfloat"))
def test_conversions_exhaustive_16bit(floatcheck, k):
    """Every half and bfloat bit pattern through the conversions and unary intrinsics."""
    xs = list(range(1 << 16))
    _conversions(floatcheck, k, xs)
    cases = [(f"air {f} {k} {z} {a:x}", (f, k, z, a)) for z in (0, 1) for a in xs
             for f in ("sqrt", "rsqrt", "floor", "ceil", "trunc", "rint", "round", "sign",
                       "fabs", "saturate")]
    _check(floatcheck, cases, lambda f, k, z, a: py_air(f, k, bool(z), [a]))


def _conversions(exe, k, xs):
    cases = []
    for z in (0, 1):
        for ko in KINDS:
            if WIDTH[ko] > WIDTH[k]:
                cases += [(f"fpext {k} {ko} {z} {a:x}", ("c_fpext", k, ko, z, a)) for a in xs]
            elif WIDTH[ko] < WIDTH[k]:
                cases += [(f"fptrunc {k} {ko} {z} {a:x}", ("c_fptrunc", k, ko, z, a)) for a in xs]
    _check(exe, cases, lambda m, k, ko, z, a: py_fpcast(m, k, ko, bool(z), a))
    cases = [(f"cvtff {k} {ko} {z} {a:x}", (k, ko, z, a))
             for z in (0, 1) for ko in KINDS if ko != k for a in xs]

    def conv(k, ko, z, a):
        name = f"air.convert.f.{SUFFIX[ko]}.f.{SUFFIX[k]}"
        f = it._convert(_ctx(bool(z)), _ins(k, 1, ty=FloatType(ko)), name, name.split("."), 1)
        return TB[ko](_run(f, [FB[k](a)])[0]), False
    _check(exe, cases, conv)
    cases = [(f"fptoi {'s' if s else 'u'} {w} {k} {a:x}", (s, w, k, a))
             for s in (True, False) for w in (8, 16, 32, 64) for a in xs]
    _check(exe, cases, lambda s, w, k, a: (lambda r: "P" if r is None else r)(py_fptoi(s, w, k, a)))
    cases = [(f"fsat {'s' if s else 'u'} {w} {k} {z} {a:x}", (s, w, k, z, a))
             for z in (0, 1) for s in (True, False) for w in (1, 8, 16, 32, 64) for a in xs]
    _check(exe, cases, lambda s, w, k, z, a: py_fsat(s, w, k, bool(z), a))


def test_fptoi_poison_is_unanswered_by_python(floatcheck):
    """fptosi out of range is poison in both (LangRef), not a saturated value."""
    assert ask(floatcheck, ["fptoi s 32 float 4f000000", "fptoi s 32 float cf000000",
                            "fptoi u 8 float 43800000", "fptoi u 8 float bf000000"]) == \
        ["P", "80000000", "P", "0"]


def test_int_to_float(floatcheck):
    rng = random.Random(7)
    ints = {w: [0, 1, 2, (1 << w) - 1, 1 << (w - 1), (1 << (w - 1)) - 1, (1 << (w - 1)) + 1]
            + [rng.getrandbits(w) >> rng.randrange(w) for _ in range(3000)] for w in (8, 16, 32, 64)}
    ints[64] += [65505, 65519, 65520, (1 << 64) - 65510, (1 << 64) - 65504, 2**53 + 1, 2**63 + 2**10]
    cases = [(f"itof {'s' if s else 'u'} {w} {ko} {x:x}", (s, w, ko, x))
             for s in (True, False) for w, xs in ints.items() for ko in KINDS for x in xs]
    _check(floatcheck, cases, lambda s, w, ko, x: py_itof(s, w, ko, x))


def test_exactness_classification(floatcheck):
    """Lean's exact / approximate split is intrinsics.exact_air_float, exact_llvm_float and
    compile.rcp_division, name for name."""
    names = sorted(fp.MATH1.keys() | fp.MATH2.keys() | it._EXACT_AIR | {"mix", "sincos", "dot"})
    cases = [(f"class air {p}{n} {k}", it.exact_air_float(p + n, k))
             for p in ("", "fast_", "precise_") for n in names for k in KINDS]
    cases += [(f"class llvm {b}", it.exact_llvm_float(b) or b in ("fma", "fmuladd"))
              for b in names + ["minnum", "maxnum", "fma", "fmuladd", "minimum"]]
    flags = ["-", "fast", "arcp", "afn", "nnan,ninf", "reassoc,contract", "contract,arcp"]
    cases += [(f"class rcp {op} {f} {k}", cp.rcp_division(op, [] if f == "-" else f.split(","), k))
              for op in ("fdiv", "frem") for f in flags for k in KINDS]
    got = ask(floatcheck, [q for q, _ in cases])
    bad = [(q, g) for (q, w), g in zip(cases, got) if g != str(int(w))]
    assert not bad, bad[:10]


def test_fract_mix_sign_exactness(floatcheck):
    """F4: fract (non-fast f32 all inputs, f16 finite inputs), mix (two-FMA for float/half/bfloat),
    and sign (float/half/bfloat) are exact; fast_fract.f32, fract.f16 on inf/NaN, and double stay approx."""
    qs = [
        # sign: exact on float & half (positive, negative, -0, NaN), approx on double
        "air sign float 1 3fc00000",          # 1.5 -> 1.0, exact (0)
        "air sign float 1 bfc00000",          # -1.5 -> -1.0, exact (0)
        "air sign float 1 80000000",          # -0.0 -> +0.0, exact (0)
        "air sign float 1 7fc00000",          # NaN -> +0.0, exact (0)
        "air sign half 0 bc00",               # -1.0 -> -1.0, exact (0)
        "air sign double 0 3ff0000000000000", # double -> approx (1)
        # fract: exact on float (all) & half (finite); approx on fast_fract.f32, half inf/NaN, double
        "air fract float 1 3fc00000",         # 1.5 -> 0.5, exact (0)
        "air fract float 1 bf400000",         # -0.75 -> 0.25, exact (0)
        "air fract float 1 80800000",         # -FLT_MIN -> 0x3f7fffff, exact (0)
        "air fract float 1 7f800000",         # +inf -> 0.0, exact (0)
        "air fast_fract float 1 3fc00000",    # fast_fract.f32 -> approx (1)
        "air fract half 0 3e00",              # 1.5 -> 0.5 (0x3800), exact (0)
        "air fract half 0 7c00",              # +inf half -> approx (1)
        "air fract half 0 7e00",              # NaN half -> approx (1)
        # mix: exact two-FMA on float & half (both safe and fast_mix), approx on double
        "air mix float 1 3f800000 40400000 3e800000",        # mix(1, 3, 0.25) = 1.5, exact (0)
        "air fast_mix float 1 3f800000 40400000 3e800000",   # fast_mix exact (0)
        "air mix half 0 3c00 4200 3400",                     # mix(1, 3, 0.25) = 1.5 (0x3e00), exact (0)
        "air mix double 0 3ff0000000000000 4008000000000000 3fd0000000000000",  # double -> approx (1)
    ]
    want = [
        "3f800000", "bf800000", "0", "0", "bc00", "3ff0000000000000 A",
        "3f000000", "3e800000", "3f7fffff", "0", "3f000000 A", "3800", "0 A", "7e00 A",
        "3fc00000", "3fc00000", "3e00", "3ff8000000000000 A",
    ]
    assert ask(floatcheck, qs) == want
