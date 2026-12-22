"""Bit-vector terms of the symbolic engine (stage C): its solver language and their meaning.

Terms are hash-consed (one object per distinct term in a context, `fresh_context`) and
simplified as they are built (constants folded, local identities). Their meaning is SMT-LIB
QF_BV's, the meaning `AIRLean.Symb.Formula` (`Node.sem`) gives the nodes of `airlean-bin
symbcheck`, whose language this is: Booleans are 1-bit vectors, a division by zero gives what
SMT-LIB says. The builders mirror z3's Python API, which this replaced:
`If`, `And`, `ULT`, `Extract`, ... and the operators `+ - * & | ^ ~ << ==`, `<` (signed), `>>`
(arithmetic), `/` (signed division) and `%` (signed modulo).

    value(e, env)           e's value for the inputs env (dict var -> int; a missing one is 0)
    columns(es, cols, n)    the values of es over n rows of input values (numpy, widths <= 64)
    to_query(es)            symbcheck's query "the conjunction of es is false for every input"
    free_vars(e)            the inputs e reads
"""
from __future__ import annotations

import itertools
from contextlib import contextmanager

import numpy as np

_ids = itertools.count()
_table: dict = {}


def mask(w):
    return (1 << w) - 1


@contextmanager
def fresh_context():
    """A new table of terms for the duration of a call (one per check: memory is freed after
    it); usable as a decorator."""
    global _table
    old, _table = _table, {}
    try:
        yield
    finally:
        _table = old


class T:
    """A term: op, width w, arguments a, parameter p (const: value, var: name, extract: low
    bit), hi (var: largest value the caller allows, its domain for enumeration)."""
    __slots__ = ("op", "w", "a", "p", "id", "hi", "_fv")

    def __init__(self, op, w, a, p):
        self.op, self.w, self.a, self.p = op, w, a, p
        self.id = next(_ids)
        self.hi = None
        self._fv = None

    __hash__ = object.__hash__

    def __bool__(self):
        # as z3: a constant is its value, `x == y` of two distinct terms (they would have
        # been folded if equal) is structural equality, anything else has no truth value
        if self.op == "const" and self.w == 1:
            return bool(self.p)
        if self.op == "eq":
            return False
        raise TypeError("a symbolic term has no truth value")

    def get_id(self):
        return self.id

    def size(self):
        return self.w

    def as_long(self):
        if self.op != "const":
            raise TypeError(f"not a constant: {self}")
        return self.p

    def __repr__(self):
        return sexpr(self)

    # z3's operators
    def __add__(self, o): return _bin("add", self, o)
    def __radd__(self, o): return _bin("add", o, self)
    def __sub__(self, o): return _bin("sub", self, o)
    def __rsub__(self, o): return _bin("sub", o, self)
    def __mul__(self, o): return _bin("mul", self, o)
    def __rmul__(self, o): return _bin("mul", o, self)
    def __and__(self, o): return _bin("and", self, o)
    def __rand__(self, o): return _bin("and", o, self)
    def __or__(self, o): return _bin("or", self, o)
    def __ror__(self, o): return _bin("or", o, self)
    def __xor__(self, o): return _bin("xor", self, o)
    def __rxor__(self, o): return _bin("xor", o, self)
    def __lshift__(self, o): return _bin("shl", self, o)
    def __rshift__(self, o): return _bin("ashr", self, o)
    def __truediv__(self, o): return _bin("sdiv", self, o)
    def __mod__(self, o): return _bin("smod", self, o)
    def __neg__(self): return _bin("sub", 0, self)
    def __invert__(self): return Not(self) if self.w == 1 else _bin("xor", self, mask(self.w))
    def __eq__(self, o): return _bin("eq", self, o)
    def __ne__(self, o): return Not(_bin("eq", self, o))
    def __lt__(self, o): return _bin("slt", self, o)
    def __le__(self, o): return _bin("sle", self, o)
    def __gt__(self, o): return _bin("slt", o, self)
    def __ge__(self, o): return _bin("sle", o, self)


def _mk(op, w, a=(), p=None, hi=None):
    key = (op, w, p, hi, *[x.id for x in a])
    t = _table.get(key)
    if t is None:
        t = _table[key] = T(op, w, a, p)
        t.hi = hi
    return t


def const(v, w):
    return _mk("const", w, (), v & mask(w))


def _c(t):
    return t.op == "const"


# --------------------------------------------------------------------------- meaning

def _sx(v, w):
    return v - (1 << w) if v >> (w - 1) & 1 else v


def _sdivrem(op, x, y, w):
    """SMT-LIB bvsdiv / bvsrem / bvsmod through the unsigned operation on magnitudes."""
    m = mask(w)
    sx, sy = x >> (w - 1) & 1, y >> (w - 1) & 1
    ax, ay = (-x) & m if sx else x, (-y) & m if sy else y
    if op == "sdiv":
        q = ax // ay if ay else m
        return (-q) & m if sx != sy else q
    u = ax % ay if ay else ax
    if op == "srem":
        return (-u) & m if sx else u
    if u == 0 or sx == sy:
        return (-u) & m if sx else u
    return ((-u) + y) & m if sx else (u + y) & m


def apply(op, w, p, ws, v):
    """The value of a node from its arguments' values v (widths ws), Python ints."""
    m = mask(w)
    if op == "add":
        return (v[0] + v[1]) & m
    if op == "sub":
        return (v[0] - v[1]) & m
    if op == "mul":
        return (v[0] * v[1]) & m
    if op == "and":
        return v[0] & v[1]
    if op == "or":
        return v[0] | v[1]
    if op == "xor":
        return v[0] ^ v[1]
    if op == "not":
        return v[0] ^ m
    if op == "udiv":
        return v[0] // v[1] if v[1] else m
    if op == "urem":
        return v[0] % v[1] if v[1] else v[0]
    if op in ("sdiv", "srem", "smod"):
        return _sdivrem(op, v[0], v[1], w)
    if op == "shl":
        return (v[0] << v[1]) & m if v[1] < w else 0
    if op == "lshr":
        return v[0] >> v[1] if v[1] < w else 0
    if op == "ashr":
        return (_sx(v[0], w) >> min(v[1], w)) & m
    if op == "ite":
        return v[1] if v[0] else v[2]
    if op == "zext":
        return v[0]
    if op == "sext":
        return _sx(v[0], ws[0]) & m
    if op == "extract":
        return (v[0] >> p) & m
    if op == "concat":
        return (v[0] << ws[1]) | v[1]
    if op == "eq":
        return int(v[0] == v[1])
    if op == "ult":
        return int(v[0] < v[1])
    if op == "ule":
        return int(v[0] <= v[1])
    if op == "slt":
        return int(_sx(v[0], ws[0]) < _sx(v[1], ws[0]))
    if op == "sle":
        return int(_sx(v[0], ws[0]) <= _sx(v[1], ws[0]))
    raise ValueError(op)


_U = np.uint64


def _vsdivrem(op, x, y, w):
    m = _U(mask(w))
    sh = _U(w - 1)
    sx, sy = (x >> sh) & _U(1), (y >> sh) & _U(1)
    ax = np.where(sx == 1, (_U(0) - x) & m, x)
    ay = np.where(sy == 1, (_U(0) - y) & m, y)
    nz = ay != 0
    ay1 = np.where(nz, ay, _U(1))
    if op == "sdiv":
        q = np.where(nz, ax // ay1, m)
        return np.where(sx != sy, (_U(0) - q) & m, q)
    u = np.where(nz, ax % ay1, ax)
    neg_u = (_U(0) - u) & m
    if op == "srem":
        return np.where(sx == 1, neg_u, u)
    r = np.where(sx == 1, neg_u, u)
    return np.where((u == 0) | (sx == sy), r, (r + y) & m)


def _vsigned(x, w):
    """Unsigned order of the signed values: flip the sign bit."""
    return x ^ _U(1 << (w - 1))


def vapply(op, w, p, ws, v):
    """apply() on numpy uint64 arrays (widths up to 64)."""
    m = _U(mask(w))
    if op == "add":
        return (v[0] + v[1]) & m
    if op == "sub":
        return (v[0] - v[1]) & m
    if op == "mul":
        return (v[0] * v[1]) & m
    if op == "and":
        return v[0] & v[1]
    if op == "or":
        return v[0] | v[1]
    if op == "xor":
        return v[0] ^ v[1]
    if op == "not":
        return v[0] ^ m
    if op == "udiv":
        nz = v[1] != 0
        return np.where(nz, v[0] // np.where(nz, v[1], _U(1)), m)
    if op == "urem":
        nz = v[1] != 0
        return np.where(nz, v[0] % np.where(nz, v[1], _U(1)), v[0])
    if op in ("sdiv", "srem", "smod"):
        return _vsdivrem(op, v[0], v[1], w)
    if op in ("shl", "lshr", "ashr"):
        big = v[1] >= _U(w)
        s = np.minimum(v[1], _U(w - 1))
        if op == "shl":
            return np.where(big, _U(0), (v[0] << s) & m)
        if op == "lshr":
            return np.where(big, _U(0), v[0] >> s)
        neg = (v[0] >> _U(w - 1)) & _U(1)
        fill = np.where(neg == 1, m, _U(0))
        r = (v[0] >> s) | ((fill << (_U(w - 1) - s)) & m)
        return np.where(big, fill, r)
    if op == "ite":
        return np.where(v[0] != 0, v[1], v[2])
    if op == "zext":
        return v[0]
    if op == "sext":
        neg = (v[0] >> _U(ws[0] - 1)) & _U(1)
        return np.where(neg == 1, v[0] | (m ^ _U(mask(ws[0]))), v[0])
    if op == "extract":
        return (v[0] >> _U(p)) & m
    if op == "concat":
        return (v[0] << _U(ws[1])) | v[1]
    if op == "eq":
        return (v[0] == v[1]).astype(_U)
    if op == "ult":
        return (v[0] < v[1]).astype(_U)
    if op == "ule":
        return (v[0] <= v[1]).astype(_U)
    if op == "slt":
        return (_vsigned(v[0], ws[0]) < _vsigned(v[1], ws[0])).astype(_U)
    if op == "sle":
        return (_vsigned(v[0], ws[0]) <= _vsigned(v[1], ws[0])).astype(_U)
    raise ValueError(op)


def topo(es):
    """The nodes of the terms es, each after its arguments."""
    out, seen = [], set()
    for e in es:
        if e.id in seen:
            continue
        stack = [(e, False)]
        while stack:
            t, done = stack.pop()
            if done:
                out.append(t)
                continue
            if t.id in seen:
                continue
            seen.add(t.id)
            stack.append((t, True))
            stack.extend((x, False) for x in reversed(t.a) if x.id not in seen)
    return out


def value(e, env):
    """e's value when each input var has the value env.get(var, 0)."""
    if e.op == "const":
        return e.p
    vals = {}
    for t in topo([e]):
        if t.op == "const":
            r = t.p
        elif t.op == "var":
            r = env.get(t, 0) & mask(t.w)
        else:
            r = apply(t.op, t.w, t.p, [x.w for x in t.a], [vals[x.id] for x in t.a])
        vals[t.id] = r
    return vals[e.id]


class TooWide(Exception):
    """A term wider than 64 bits: columns() cannot evaluate it."""


def columns(es, cols, n, nodes=None):
    """Arrays of the values of es over n rows: cols maps each input var to its n values
    (uint64); nodes: topo(es) if the caller has it. A constant stays a numpy scalar, which
    broadcasts; a node's array is freed after its last use."""
    nodes = topo(es) if nodes is None else nodes
    uses = {}
    for t in nodes:
        if t.w > 64:
            raise TooWide(t.w)
        for x in t.a:
            uses[x.id] = uses.get(x.id, 0) + 1
    keep = {e.id for e in es}
    vals = {}
    with np.errstate(over="ignore"):        # numpy scalars warn where arrays wrap silently
        for t in nodes:
            if t.op == "const":
                r = _U(t.p)
            elif t.op == "var":
                r = cols[t].astype(_U, copy=False)
            else:
                r = vapply(t.op, t.w, t.p, [x.w for x in t.a], [vals[x.id] for x in t.a])
                for x in t.a:
                    uses[x.id] -= 1
                    if not uses[x.id] and x.id not in keep:
                        del vals[x.id]
            vals[t.id] = r
    return [np.broadcast_to(vals[e.id], n) for e in es]


def free_vars(e):
    """The input vars e reads (a frozenset, cached on the term)."""
    if e._fv is not None:
        return e._fv
    for t in topo([e]):
        if t._fv is None:
            if t.op == "var":
                t._fv = frozenset((t,))
            elif not t.a:
                t._fv = frozenset()
            elif len(t.a) == 1:
                t._fv = t.a[0]._fv
            else:
                t._fv = frozenset().union(*(x._fv for x in t.a))
    return e._fv


# --------------------------------------------------------------------------- builders

_COMM = {"add", "mul", "and", "or", "xor", "eq"}


def _coerce(x, w):
    if x.__class__ is T:
        return x
    if x is True or x is False:
        return const(int(x), 1)
    return const(x, w)


def _bin(op, x, y):
    w = x.w if x.__class__ is T else y.w
    x, y = _coerce(x, w), _coerce(y, w)
    if x.w != y.w:
        raise TypeError(f"{op} of widths {x.w} and {y.w}")
    cx, cy = _c(x), _c(y)
    if op in ("eq", "ult", "ule", "slt", "sle"):
        rw = 1
    else:
        rw = w
    if cx and cy:
        return const(apply(op, rw, None, (w, w), (x.p, y.p)), rw)
    if op in _COMM and (cx or (not cy and x.id > y.id)):
        x, y, cx, cy = y, x, cy, cx
    if op in _NARROW and (x.op == "zext" or y.op == "zext"):
        r = _narrow(op, x, y, w)
        if r is not None:
            return r
    m = mask(w)
    yv = y.p if cy else None
    if op == "add":
        if yv == 0:
            return x
    elif op == "sub":
        if yv == 0:
            return x
        if x is y:
            return const(0, w)
    elif op == "mul":
        if yv == 0:
            return y
        if yv == 1:
            return x
    elif op == "and":
        if yv == 0:
            return y
        if yv == m or x is y:
            return x
    elif op == "or":
        if yv == 0 or x is y:
            return x
        if yv == m:
            return y
    elif op == "xor":
        if yv == 0:
            return x
        if x is y:
            return const(0, w)
        if yv == m and w == 1:
            return Not(x)
    elif op in ("shl", "lshr"):
        if yv == 0:
            return x
        if yv is not None and yv >= w:
            return const(0, w)
    elif op == "ashr":
        if yv == 0:
            return x
    elif op in ("udiv", "sdiv"):
        if yv == 1:
            return x
        if op == "udiv" and yv and not yv & (yv - 1):       # by 2^k: a shift
            return _bin("lshr", x, yv.bit_length() - 1)
    elif op in ("urem", "srem", "smod"):
        if yv == 1:
            return const(0, w)
        if op == "urem" and yv and not yv & (yv - 1):
            return _bin("and", x, yv - 1)
    elif op == "eq":
        if x is y:
            return const(1, 1)
        if w == 1 and cy:
            return x if yv else Not(x)
    elif op in ("ult", "slt"):
        if x is y:
            return const(0, 1)
        if op == "ult" and yv == 0:
            return const(0, 1)
    elif op in ("ule", "sle"):
        if x is y:
            return const(1, 1)
        if op == "ule" and (yv == m or (cx and x.p == 0)):
            return const(1, 1)
    return _mk(op, rw, (x, y))


_NARROW = {"add", "mul", "shl", "udiv", "urem", "eq", "ult", "ule"}


def _ew(t):
    """Bits t's value needs (a zero extension or a constant: fewer than its width)."""
    if t.op == "zext":
        return t.a[0].w
    if t.op == "const":
        return max(1, t.p.bit_length())
    return t.w


def _low(t, k):
    """t (with _ew(t) <= k) as a k-bit term."""
    if t.op == "const":
        return const(t.p, k)
    a = t.a[0] if t.op == "zext" else t
    return ZeroExt(k - a.w, a)


def _narrow(op, x, y, w):
    """op of w-bit x and y, one of them zero-extended, computed at the width k < w its
    result needs and zero-extended (a comparison: of the operands at width k); None if that
    is w. Exact: the operands are below 2^_ew, so a sum is below 2^(max + 1), a product below
    2^(ex + ey), x << c below 2^(ex + c), x / c (c a nonzero constant) and x % y at most x."""
    ex, ey = _ew(x), _ew(y)
    if op in ("eq", "ult", "ule") and (x.op == "const" or y.op == "const"):
        # one side a constant the other cannot reach
        if y.op == "const" and y.p > mask(ex):
            return const(int(op != "eq"), 1)
        if x.op == "const" and x.p > mask(ey):
            return const(0, 1)
    if op == "add":
        k = max(ex, ey) + 1
    elif op == "mul":
        k = ex + ey
    elif op == "shl":
        if y.op != "const":
            return None
        k = ex + y.p
    elif op == "udiv" and not (y.op == "const" and y.p):
        return None         # x / 0 is all ones of width w
    else:
        k = max(ex, ey)
    if k >= w:
        return None
    r = _bin(op, _low(x, k), _low(y, k))
    return r if op in ("eq", "ult", "ule") else ZeroExt(w - k, r)


def BitVec(name, w, hi=None):
    """An input of width w; hi: its largest value (default 2^w - 1), for enumeration. Inputs
    of one name with other bounds are other inputs (launch shapes of one size-mode check)."""
    return _mk("var", w, (), name, hi if hi is not None and hi < mask(w) else None)


def Bool(name):
    return _mk("var", 1, (), name)


def BitVecVal(v, w):
    return const(v, w)


def BoolVal(b):
    return const(int(bool(b)), 1)


def Not(x):
    x = _coerce(x, 1)
    if _c(x):
        return const(x.p ^ 1, 1)
    if x.op == "not":
        return x.a[0]
    return _mk("not", 1, (x,))


def And(*xs):
    if len(xs) == 1 and isinstance(xs[0], (list, tuple)):
        xs = xs[0]
    r = const(1, 1)
    for x in xs:
        r = _bin("and", r, _coerce(x, 1))
    return r


def Or(*xs):
    if len(xs) == 1 and isinstance(xs[0], (list, tuple)):
        xs = xs[0]
    r = const(0, 1)
    for x in xs:
        r = _bin("or", r, _coerce(x, 1))
    return r


def Xor(x, y):
    return _bin("xor", _coerce(x, 1), _coerce(y, 1))


def Implies(x, y):
    return Or(Not(x), y)


def If(c, x, y):
    c = _coerce(c, 1)
    w = x.w if x.__class__ is T else y.w
    x, y = _coerce(x, w), _coerce(y, w)
    if _c(c):
        return x if c.p else y
    if x is y:
        return x
    if w == 1 and _c(x) and _c(y):
        return c if x.p else Not(c)
    if c.op == "not":
        return _mk("ite", w, (c.a[0], y, x))
    return _mk("ite", w, (c, x, y))


def Extract(hi, lo, x):
    w = hi - lo + 1
    if lo == 0 and w == x.w:
        return x
    if _c(x):
        return const(x.p >> lo, w)
    if x.op == "extract":
        return Extract(hi + x.p, lo + x.p, x.a[0])
    if x.op in ("zext", "sext") and hi < x.a[0].w:
        return Extract(hi, lo, x.a[0])
    if x.op == "zext" and lo >= x.a[0].w:
        return const(0, w)
    if x.op == "zext":      # lo < a.w <= hi: a's high bits, zero-extended
        a = x.a[0]
        return ZeroExt(hi + 1 - a.w, Extract(a.w - 1, lo, a))
    if x.op == "concat":
        h, l = x.a
        if hi < l.w:
            return Extract(hi, lo, l)
        if lo >= l.w:
            return Extract(hi - l.w, lo - l.w, h)
    return _mk("extract", w, (x,), lo)


def ZeroExt(k, x):
    if k == 0:
        return x
    if _c(x):
        return const(x.p, x.w + k)
    if x.op == "zext":
        return _mk("zext", x.w + k, x.a)
    return _mk("zext", x.w + k, (x,))


def SignExt(k, x):
    if k == 0:
        return x
    if _c(x):
        return const(_sx(x.p, x.w), x.w + k)
    return _mk("sext", x.w + k, (x,))


def Concat(*xs):
    r = xs[0]
    for y in xs[1:]:
        if _c(r) and _c(y):
            r = const((r.p << y.w) | y.p, r.w + y.w)
        else:
            r = _mk("concat", r.w + y.w, (r, y))
    return r


def ULT(x, y): return _bin("ult", x, y)
def ULE(x, y): return _bin("ule", x, y)
def UGT(x, y): return _bin("ult", y, x)
def UGE(x, y): return _bin("ule", y, x)
def UDiv(x, y): return _bin("udiv", x, y)
def URem(x, y): return _bin("urem", x, y)
def SRem(x, y): return _bin("srem", x, y)
def LShR(x, y): return _bin("lshr", x, y)


# overflow of w-bit operations, without wider terms (columns() evaluates up to 64 bits)

def uadd_ovf(x, y):
    return ULT(x + y, x)


def sadd_ovf(x, y):
    r = x + y
    return ((r ^ x) & (r ^ y)) < 0


def usub_ovf(x, y):
    return ULT(x, y)


def ssub_ovf(x, y):
    r = x - y
    return ((x ^ y) & (x ^ r)) < 0


def umul_ovf(x, y):
    return And(x != 0, UDiv(x * y, x) != y)


def smul_ovf(x, y):
    w = x.w if x.__class__ is T else y.w
    x, y = _coerce(x, w), _coerce(y, w)
    lo = 1 << (w - 1)
    return And(x != 0, Or((x * y) / x != y, And(x == mask(w), y == lo)))


def substitute(e, *pairs):
    """e with each var of the (var, term) pairs replaced, rebuilt (so simplified again)."""
    sub = {v.id: t for v, t in pairs}
    done = {}
    for t in topo([e]):
        r = sub.get(t.id)
        if r is None:
            if not t.a:
                r = t
            else:
                a = [done[x.id] for x in t.a]
                r = t if all(x is y for x, y in zip(a, t.a)) else rebuild(t, a)
        done[t.id] = r
    return done[e.id]


def rebuild(t, a):
    """A node like t over the arguments a (simplified)."""
    op = t.op
    if op == "not":
        return Not(a[0])
    if op == "ite":
        return If(*a)
    if op == "extract":
        return Extract(t.p + t.w - 1, t.p, a[0])
    if op == "zext":
        return ZeroExt(t.w - a[0].w, a[0])
    if op == "sext":
        return SignExt(t.w - a[0].w, a[0])
    if op == "concat":
        return Concat(*a)
    return _bin(op, a[0], a[1])


def is_bv_value(e):
    return e.__class__ is T and e.op == "const"


def is_true(e):
    return e.__class__ is T and e.op == "const" and e.w == 1 and e.p == 1


def is_false(e):
    return e.__class__ is T and e.op == "const" and e.w == 1 and e.p == 0


def is_var(e):
    return e.__class__ is T and e.op == "var"


def sexpr(e, limit=2000):
    """A readable S-expression of e (shared nodes repeated), cut at `limit` characters."""
    out = []
    n = 0

    def rec(t):
        nonlocal n
        if n > limit:
            return
        if t.op == "const":
            s = f"#{t.p}" if t.w > 1 else ("true" if t.p else "false")
        elif t.op == "var":
            s = str(t.p)
        else:
            out.append(f"({t.op}{'' if t.p is None else ' ' + str(t.p)}")
            n += len(out[-1])
            for x in t.a:
                out.append(" ")
                n += 1
                rec(x)
            out.append(")")
            n += 1
            return
        out.append(s)
        n += len(s)
    rec(e)
    return "".join(out)[:limit]


# --------------------------------------------------------------------------- symbcheck

_RESERVED = frozenset(("clauses", "ms"))


def _name(t, names):
    name = "".join(c if c.isalnum() or c in "_." else "_" for c in str(t.p)) or "v"
    while name in names or name in _RESERVED:
        name += "_"
    names[name] = t
    return name


def to_query(es, names=None) -> str:
    """The symbcheck query (lean/Cmd/SymbCheck.lean) whose goal is the negation of the conjunction
    of the Booleans es: `valid` exactly when they are unsatisfiable, and the inputs of
    `invalid` satisfy them. `names`, if given, receives the var of each input name."""
    conj = And(*es)
    goal = Not(conj)
    lines, num = [], {}
    nm = {} if names is None else names
    for t in topo([goal]):
        if t.op == "const":
            line = f"const {t.w} {t.p}"
        elif t.op == "var":
            line = f"var {t.w} {_name(t, nm)}"
        elif t.op == "extract":
            line = f"extract {t.w} {t.p} {num[t.a[0].id]}"
        else:
            line = f"{t.op} {t.w} " + " ".join(str(num[x.id]) for x in t.a)
        num[t.id] = len(lines)
        lines.append(line)
    return "\n".join(lines) + f"\ngoal {num[goal.id]}\n"


def model(answer, names) -> dict:
    """The input values of symbcheck's `invalid` answer: {var: int}."""
    toks = answer.split()[1:]
    while toks:
        k, sep, _ = toks[-1].partition("=")
        if sep and k in _RESERVED:
            toks.pop()
        else:
            break
    out = {}
    for tok in toks:
        k, sep, v = tok.partition("=")
        if sep and k in names and names[k] not in out:
            out[names[k]] = int(v)
    return out
