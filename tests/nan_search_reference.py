"""The former Python searches of `nan-origin --instr` and `analyze --precision` on the
interpreter (tests/sem_ref, `explain_reference.run_hooked`): the reference
tests/lean/test_lean_nan_search.py holds the Lean searches (lean/AIRLean/Nan/BirthRun.lean,
ShadowRun.lean) to. AIRLean does not use it."""
from __future__ import annotations

import math
import operator
from fractions import Fraction
from typing import Optional

from airlean.dispatch import Dispatch

P = {"float": 24, "half": 11, "bfloat": 8}       # significand bits
EMIN = {"float": -126, "half": -14, "bfloat": -126}
TIME_LIMIT = 60.0      # seconds of hooked interpretation per launch
MAX_BITS = 4096        # an exact shadow with a longer numerator or denominator becomes an estimate

_BIN = ("fadd", "fsub", "fmul", "fdiv")
_UNARY = {"sqrt": math.sqrt, "fabs": abs, "exp": math.exp, "exp2": lambda x: 2.0 ** x,
          "log": math.log, "log2": math.log2}
# operations whose value on rationals is rational (the `opQ` of lean/AIRLean/Nan/Precision.lean)
_EXACT = {"fadd": operator.add, "fsub": operator.sub, "fmul": operator.mul,
          "fdiv": operator.truediv, "fabs": abs, "fma": lambda a, b, c: a * b + c,
          "fmuladd": lambda a, b, c: a * b + c}
_TERMS = ("br", "condbr", "switch")
_HALF = Fraction(1, 2)


class Approx(float):
    """A shadow computed in binary64 (through sqrt, exp, exp2, log or log2, from such a value, or
    past MAX_BITS): an estimate of the exact value. Plain floats and Fractions are exact."""
    __slots__ = ()


def _q(v) -> Optional[Fraction]:
    """The exact value of a float or Fraction; None when not finite."""
    if v.__class__ is Fraction:
        return v
    return Fraction(v) if math.isfinite(v) else None


def _ulp_exp(s: Fraction, kind: str) -> int:
    """The exponent of the spacing of `kind` at s: floor(log2 |s|), EMIN below the smallest
    normal (the spacing is 2^(e - p + 1))."""
    a = abs(s)
    if a < Fraction(2) ** EMIN[kind]:
        return EMIN[kind]
    n, d = a.numerator, a.denominator
    e = n.bit_length() - d.bit_length()
    return e if (n << max(0, -e)) >= (d << max(0, e)) else e - 1


def _no_loss(x: Fraction, s: Fraction, kind: str) -> bool:
    tiny = Fraction(2) ** EMIN[kind]
    return x == s or (abs(s) < tiny and abs(x) < tiny)


def loses(x, s, kind: str, k: int) -> bool:
    """x (format `kind`) loses at least k significand bits against s, decided exactly (the
    `loses` of lean/AIRLean/Nan/Precision.lean): |x - s| >= 2^(k - 1) ulp(s), k <= p."""
    if k <= 0:
        return True
    xq, sq = _q(x), _q(s)
    if xq is None or sq is None or k > P[kind] or _no_loss(xq, sq, kind):
        return False
    return abs(xq - sq) >= Fraction(2) ** (_ulp_exp(sq, kind) - P[kind] + k)


def lost(x, s, kind: str) -> float:
    """Bits of the significand of x (format `kind`) that are wrong against the exact value s:
    log2 of the exact distance in ulps of s, plus one, in [0, p]."""
    xq, sq = _q(x), _q(s)
    if xq is None or sq is None or _no_loss(xq, sq, kind):
        return 0.0
    ulps = abs(xq - sq) / Fraction(2) ** (_ulp_exp(sq, kind) - P[kind] + 1)
    return 0.0 if ulps < _HALF else min(float(P[kind]), math.log2(ulps) + 1.0)


def _kind(L, ty) -> Optional[tuple]:
    """(float kind, lanes) of type ty; None unless a float, half or bfloat scalar or vector."""
    from air_ref.ast import FloatType, VecType
    t = L.resolve(ty) if ty is not None else None
    n = 0
    if isinstance(t, VecType):
        n, t = t.n, L.resolve(t.elem)
    return (t.kind, n) if isinstance(t, FloatType) and t.kind in P else None


def _base(ins) -> str:
    """`fma` of llvm.fma.f32 / air.fast_fma.f32, '' for a call of anything else."""
    p = (ins.extra.get("callee") or "").split(".")
    if len(p) < 3 or p[0] not in ("air", "llvm"):
        return ""
    b = p[1]
    for pre in ("fast_", "precise_"):
        if b.startswith(pre):
            b = b[len(pre):]
    return b if b in _UNARY or b in ("fma", "fmuladd") else ""


class _Site:
    __slots__ = ("name", "kind", "n", "bad", "cross", "worst")

    def __init__(self, name, kind):
        self.name, self.kind = name, kind
        self.n = self.bad = self.cross = 0
        self.worst = None       # (bits, operands, shadows, result, shadow, thread)


class Shadow:
    """The hooks of one shadow-precision run (run_hooked's want and after)."""

    def __init__(self, layout, bits: Optional[int] = None):
        self.L = layout
        self.bits = bits
        self.info = {}          # id(ins) -> (op, kind, lanes)
        self.frames = {}        # Frame -> {register: (value object, shadow)}
        self.sites = {}         # AIR line -> _Site

    def k(self, kind):
        return self.bits if self.bits is not None else P[kind] // 2

    # ------------------------------------------------------------------ compile time
    def want(self, ins) -> bool:
        op = ins.op
        if op in _TERMS or op == "ret":
            return True
        if op == "call":
            op = _base(ins)
            if not op:
                return False
        elif op not in _BIN and op not in ("fneg", "fpext", "fptrunc", "select"):
            return False
        k = _kind(self.L, ins.ty) if ins.res is not None else None
        if k is None:
            return False
        self.info[id(ins)] = (op,) + k
        return True

    # ------------------------------------------------------------------ run time
    def after(self, fr, ins, dst, ops, r):
        op = ins.op
        if op == "ret":
            self.frames.pop(fr, None)
            return
        H = self.frames.get(fr)
        if op in _TERMS:
            mv = r.phi_moves.get(fr.blk.label) if H and r is not None and hasattr(r, "phi_moves") else None
            if mv:
                R = fr.R
                new = [(md, H.get(ms)) for md, ms in mv]
                for md, e in new:
                    if e is not None and e[0] is R[md]:
                        H[md] = e
                    else:
                        H.pop(md, None)
            return
        if r is not None or dst < 0:
            return
        name, kind, n = self.info[id(ins)]
        R = fr.R
        x = R[dst]
        if op == "select":
            c, a, b = R[ops[0]], self._sh(H, R, ops[1]), self._sh(H, R, ops[2])
            s = tuple(a[i] if c[i] else b[i] for i in range(n)) if c.__class__ is tuple else (a if c else b)
        elif name in ("fneg", "fpext", "fptrunc"):
            a = self._sh(H, R, ops[0])
            s = _map(_neg, a) if name == "fneg" else a
        else:
            s = self._arith(fr, ins, name, kind, n, x, [R[o] for o in ops],
                            [self._sh(H, R, o) for o in ops])
        if s is None or s == x:
            if H is not None:
                H.pop(dst, None)
            return
        if H is None:
            H = self.frames[fr] = {}
        H[dst] = (x, s)

    @staticmethod
    def _sh(H, R, o):
        v = R[o]
        if H is not None:
            e = H.get(o)
            if e is not None and e[0] is v:
                return e[1]
        return v

    def _arith(self, fr, ins, name, kind, n, x, vals, shs):
        """The shadow of the result of a modelled operation (a tuple for vectors); counts its
        execution at its AIR line."""
        if n:
            if x.__class__ is not tuple:
                return None
            out = []
            for i in range(n):
                out.append(self._lane(fr, ins, name, kind, x[i], [v[i] for v in vals],
                                      [s[i] for s in shs]))
            return None if None in out else tuple(out)
        return self._lane(fr, ins, name, kind, x, vals, shs)

    def _lane(self, fr, ins, name, kind, x, vals, shs):
        if x.__class__ is not float or any(t.__class__ not in _NUM for t in shs):
            return None
        try:
            s = _shadow(name, shs)
        except (ArithmeticError, ValueError):
            return None
        if s.__class__ is Approx and not math.isfinite(s) or not math.isfinite(x):
            return s
        k = self.k(kind)
        site = self.sites.get(ins.line)
        if site is None:
            site = self.sites[ins.line] = _Site(name, kind)
        site.n += 1
        if not loses(x, s, kind, k):
            return s
        site.bad += 1
        if any(loses(v, t, kind, k) for v, t in zip(vals, shs)):
            return s
        site.cross += 1
        bits = lost(x, s, kind)
        if site.worst is None or bits > site.worst[0]:
            site.worst = (bits, list(vals), list(shs), x, s, fr.th.wit)
        return s

_NUM = (float, Fraction, Approx)


def _shadow(name, shs):
    """The shadow of an operation's result from its operands' shadows: exact for the rational
    operations on exact shadows, else a binary64 estimate."""
    if name not in _EXACT or any(t.__class__ is Approx for t in shs):
        return Approx((_EXACT.get(name) or _UNARY[name])(*map(float, shs)))
    s = _EXACT[name](*map(Fraction, shs))
    if s.numerator.bit_length() > MAX_BITS or s.denominator.bit_length() > MAX_BITS:
        return Approx(float(s))
    return s


def _neg(v):
    if v.__class__ is Approx:
        return Approx(-v)
    return -v if v.__class__ in _NUM else None


def _map(f, v):
    if v.__class__ is tuple:
        out = tuple(map(f, v))
        return None if None in out else out
    return f(v)


_BIRTH_OPS = frozenset(("fadd", "fsub", "fmul", "fdiv", "frem", "fptrunc", "sitofp", "uitofp", "call"))
MAX_BIRTHS = 8      # distinct AIR lines named before the run stops


def nan_births(d: Dispatch, module, tgs="all", time_limit: float = 60.0) -> tuple:
    """(births, notes): run dispatch d (with exact snapshots) in the interpreter and name the
    instructions that made NaN or Inf from finite operands, in the order first seen: dicts
    {"line", "count", "thread", "operands", "result", "exact", "inst", "callee", "kind"}
    (exact: no operand depends on generated data). Stops after MAX_BIRTHS distinct lines."""
    from air_ref.ast import FloatType, VecType
    from airlean.diffexec import _nonfinite
    from explain_reference import StopRun, run_hooked
    from sem_ref.state import is_tainted
    births: dict = {}

    def after(fr, ins, dst, ops, r):
        if r is not None or dst < 0:
            return
        v = fr.R[dst]
        if not _nonfinite(v):
            return
        vals = [fr.R[o] for o in ops]
        if any(_nonfinite(x) for x in vals):
            return
        b = births.get(ins.line)
        if b is not None:
            b["count"] += 1
            return
        t = ins.ty.elem if isinstance(ins.ty, VecType) else ins.ty
        births[ins.line] = {"line": ins.line, "count": 1, "thread": fr.th.wit, "operands": vals,
                            "result": v, "exact": not any(is_tainted(fr.S[o]) for o in ops),
                            "inst": ins.op, "callee": ins.extra.get("callee") or "",
                            "kind": t.kind if isinstance(t, FloatType) else None}
        if len(births) >= MAX_BIRTHS:
            raise StopRun

    notes = run_hooked(module, d, tgs, lambda ins: ins.op in _BIRTH_OPS and ins.res is not None,
                       after, time_limit=time_limit)
    return list(births.values()), notes


def shadow_sites(module, d: Dispatch, *, bits: Optional[int] = None, tgs="auto",
                 time_limit: float = TIME_LIMIT) -> tuple:
    """(Shadow, notes): the former `precision.shadow_run` up to the sites it sent to nancheck
    (`Shadow.sites`)."""
    from explain_reference import run_hooked
    from sem_ref.layout import Layout
    sh = Shadow(Layout(module), bits)
    notes = run_hooked(module, d, tgs, sh.want, sh.after, time_limit=time_limit)
    return sh, notes


def _shadow_json(t):
    from airlean.nanlean import bits
    if t.__class__ is Approx:
        return bits(float(t))
    q = Fraction(t)
    return [q.numerator, q.denominator]


def site_requests(sh: Shadow) -> list:
    """The sites of a run, sorted by line, as `leaneval --precision` answers them: nancheck
    `site` requests with "line" and the worst crossing's "thread"."""
    from airlean.nanlean import bits
    out = []
    for line, st in sorted(sh.sites.items()):
        w = None
        if st.worst is not None:
            _b, vals, shs, x, s, th = st.worst
            w = {"vals": [bits(v) for v in vals], "shs": [_shadow_json(t) for t in shs], "x": bits(x),
                 "s": _shadow_json(s), "thread": [list(c) for c in th]}
        out.append({"line": line, "name": st.name, "kind": st.kind, "k": sh.k(st.kind), "n": st.n,
                    "bad": st.bad, "cross": st.cross, "worst": w})
    return out
