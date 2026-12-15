"""Symbolic values for the AIR symbolic executor.

Representation (mirrors sem_ref's concrete one where possible):
  * iN, concrete   -> Python int in [0, 2**N)
  * iN, symbolic   -> S(e, w, lo, hi, dd): a bv term of width N (a Boolean for i1), plus an
                      unsigned interval [lo, hi] that over-approximates every value the
                      expression can take (cheap pre-filter before calling the solver) and
                      `dd` = depends on unknown data (fresh values for loads we could not
                      resolve, collective results, unmodelled intrinsics)
  * float          -> Python float (exact value of the format) or FSym (unknown)
  * pointer        -> Ptr(uid, off): allocation uid (sem_ref allocation numbering, or a
                      symbolic-executor alloca uid) + 64-bit byte offset (int or S)
  * vector/aggregate -> tuple of element values
Poison is tracked next to the value by the executor (see engine.py), not here.
"""
from __future__ import annotations

import itertools

from airlean.symb import bv

_ids = itertools.count()


def mask(w):
    return (1 << w) - 1


class S:
    __slots__ = ("e", "w", "lo", "hi", "dd")

    def __init__(self, e, w, lo, hi, dd=False):
        self.e = e
        self.w = w
        self.lo = lo
        self.hi = hi
        self.dd = dd

    def __repr__(self):
        return f"S({self.e}, i{self.w}, [{self.lo},{self.hi}]{', dd' if self.dd else ''})"


class FSym:
    """Unknown floating-point value."""
    __slots__ = ("dd",)

    def __init__(self, dd=True):
        self.dd = dd

    def __repr__(self):
        return "FSym"


FUNK = FSym(True)


class Ptr:
    __slots__ = ("uid", "off")

    def __init__(self, uid, off):
        self.uid = uid
        self.off = off

    def __repr__(self):
        return f"Ptr({self.uid}, {self.off})"


class PtrUnknown:
    """A pointer whose target allocation is not known (e.g. loaded from unknown data)."""
    __slots__ = ("why",)

    def __init__(self, why):
        self.why = why


def mk(e, w, lo, hi, dd=False):
    if e.op == "const":
        return e.p
    m = mask(w)
    if lo < 0 or hi > m or lo > hi:
        lo, hi = 0, m
    if lo == hi:
        return lo
    return S(e, w, lo, hi, dd)


def fresh_int(w, tag="d", dd=True):
    n = f"{tag}!{next(_ids)}"
    if w == 1:
        return S(bv.Bool(n), 1, 0, 1, dd)
    return S(bv.BitVec(n, w), w, 0, mask(w), dd)


def dd_of(*vs):
    for v in vs:
        c = v.__class__
        if c is S or c is FSym:
            if v.dd:
                return True
        elif c is tuple:
            if dd_of(*v):
                return True
        elif c is Ptr and v.off.__class__ is S and v.off.dd:
            return True
    return False


def z(v, w):
    """bv term of an integer value of width w."""
    if v.__class__ is S:
        return v.e
    if w == 1:
        return bv.BoolVal(bool(v & 1))
    return bv.BitVecVal(v & mask(w), w)


def zbv(v, w):
    """bv term (an i1 is a 1-bit vector, as every Boolean)."""
    return z(v, w)


def rng(v, w):
    if v.__class__ is S:
        return v.lo, v.hi
    return v, v


def sext_int(x, w):
    return x - (1 << w) if x >> (w - 1) else x


# --------------------------------------------------------------------------- arithmetic

def _np2m1(x):
    return (1 << x.bit_length()) - 1


def binop(op, a, b, w):
    """Integer binop without poison semantics (wrapping); returns a value."""
    m = mask(w)
    ca, cb = a.__class__ is not S, b.__class__ is not S
    if ca and cb:
        return _conc(op, a, b, w)
    dd = (a.dd if not ca else False) or (b.dd if not cb else False)
    if w == 1:
        ea, eb = z(a, 1), z(b, 1)
        if op in ("and", "mul"):
            if ca:
                return b if a & 1 else 0
            if cb:
                return a if b & 1 else 0
            return S(bv.And(ea, eb), 1, 0, 1, dd)
        if op == "or":
            if ca:
                return 1 if a & 1 else b
            if cb:
                return 1 if b & 1 else a
            return S(bv.Or(ea, eb), 1, 0, 1, dd)
        if op in ("xor", "add", "sub"):
            if ca and not a & 1:
                return b
            if cb and not b & 1:
                return a
            return S(bv.Xor(ea, eb), 1, 0, 1, dd)
        # shifts / divisions on i1: go through 1-bit vectors
        r = _sym(op, zbv(a, 1), zbv(b, 1))
        return S(r == 1, 1, 0, 1, dd)
    alo, ahi = rng(a, w)
    blo, bhi = rng(b, w)
    ea, eb = z(a, w), z(b, w)
    lo, hi = 0, m
    if op == "add":
        if cb and b == 0:
            return a
        if ca and a == 0:
            return b
        if ahi + bhi <= m:
            lo, hi = alo + blo, ahi + bhi
    elif op == "sub":
        if cb and b == 0:
            return a
        if alo >= bhi:
            lo, hi = alo - bhi, ahi - blo
    elif op == "mul":
        if cb and b == 1:
            return a
        if ca and a == 1:
            return b
        if (ca and a == 0) or (cb and b == 0):
            return 0
        if ahi * bhi <= m:
            lo, hi = alo * blo, ahi * bhi
    elif op == "and":
        if cb and b == m:
            return a
        if ca and a == m:
            return b
        if (ca and a == 0) or (cb and b == 0):
            return 0
        lo, hi = 0, min(ahi, bhi)
    elif op == "or":
        if cb and b == 0:
            return a
        if ca and a == 0:
            return b
        lo, hi = max(alo, blo), _np2m1(max(ahi, bhi))
    elif op == "xor":
        if cb and b == 0:
            return a
        lo, hi = 0, _np2m1(max(ahi, bhi))
    elif op == "shl":
        if cb:
            if b >= w:
                return 0
            if b == 0:
                return a
            if ahi << b <= m:
                lo, hi = alo << b, ahi << b
    elif op == "lshr":
        if cb:
            if b >= w:
                return 0
            if b == 0:
                return a
            lo, hi = alo >> b, ahi >> b
        else:
            lo, hi = 0, ahi
    elif op == "ashr":
        if cb and b < w and ahi < (1 << (w - 1)):
            lo, hi = alo >> b, ahi >> b
        elif ahi < (1 << (w - 1)):
            lo, hi = 0, ahi
    elif op == "udiv":
        if cb and b == 1:
            return a
        if blo > 0:
            lo, hi = alo // bhi, ahi // blo
    elif op == "urem":
        if blo > 0:
            lo, hi = 0, min(ahi, bhi - 1)
    elif op == "sdiv":
        if blo > 0 and ahi < (1 << (w - 1)) and bhi < (1 << (w - 1)):
            lo, hi = alo // bhi, ahi // blo
    elif op == "srem":
        if blo > 0 and ahi < (1 << (w - 1)) and bhi < (1 << (w - 1)):
            lo, hi = 0, min(ahi, bhi - 1)
    return mk(_sym(op, ea, eb), w, lo, hi, dd)


def _sym(op, ea, eb):
    if op == "add":
        return ea + eb
    if op == "sub":
        return ea - eb
    if op == "mul":
        return ea * eb
    if op == "and":
        return ea & eb
    if op == "or":
        return ea | eb
    if op == "xor":
        return ea ^ eb
    if op == "shl":
        return ea << eb
    if op == "lshr":
        return bv.LShR(ea, eb)
    if op == "ashr":
        return ea >> eb
    if op == "udiv":
        return bv.UDiv(ea, eb)
    if op == "urem":
        return bv.URem(ea, eb)
    if op == "sdiv":
        return ea / eb
    if op == "srem":
        return bv.SRem(ea, eb)
    raise ValueError(op)


def _conc(op, x, y, w):
    m = mask(w)
    if op == "add":
        return (x + y) & m
    if op == "sub":
        return (x - y) & m
    if op == "mul":
        return (x * y) & m
    if op == "and":
        return x & y
    if op == "or":
        return x | y
    if op == "xor":
        return x ^ y
    if op == "shl":
        return (x << y) & m if y < w else 0
    if op == "lshr":
        return x >> y if y < w else 0
    if op == "ashr":
        return (sext_int(x, w) >> y) & m if y < w else 0
    if op == "udiv":
        return x // y if y else 0
    if op == "urem":
        return x % y if y else 0
    if op in ("sdiv", "srem"):
        if y == 0:
            return 0
        a, b = sext_int(x, w), sext_int(y, w)
        if a == -(1 << (w - 1)) and b == -1:
            return x if op == "sdiv" else 0
        q = abs(a) // abs(b)
        if (a < 0) != (b < 0):
            q = -q
        if op == "sdiv":
            return q & m
        return (a - q * b) & m
    raise ValueError(op)


def overflow_cond(op, flags, a, b, w):
    """bv Boolean / Python bool: the poison condition of an int binop (nsw/nuw/exact, shift
    amount >= width), or None if the op cannot produce poison."""
    nsw, nuw, exact = "nsw" in flags, "nuw" in flags, "exact" in flags
    shift = op in ("shl", "lshr", "ashr")
    if not (nsw or nuw or exact or shift):
        return None
    if a.__class__ is not S and b.__class__ is not S:
        return _conc_poison(op, nsw, nuw, exact, a, b, w)
    ea, eb = zbv(a, w), zbv(b, w)
    alo, ahi = rng(a, w)
    blo, bhi = rng(b, w)
    m = mask(w)
    cs = []
    if op == "add":
        if nuw and ahi + bhi > m:
            cs.append(bv.uadd_ovf(ea, eb))
        if nsw and not (ahi + bhi < (1 << (w - 1))):
            cs.append(bv.sadd_ovf(ea, eb))
    elif op == "sub":
        if nuw and not alo >= bhi:
            cs.append(bv.ULT(ea, eb))
        if nsw and not (ahi < (1 << (w - 1)) and bhi < (1 << (w - 1))):
            cs.append(bv.ssub_ovf(ea, eb))
    elif op == "mul":
        if nuw and ahi * bhi > m:
            cs.append(bv.umul_ovf(ea, eb))
        if nsw and not (ahi * bhi < (1 << (w - 1))):
            cs.append(bv.smul_ovf(ea, eb))
    elif shift:
        if bhi >= w:
            cs.append(bv.UGE(eb, w))
        if op == "shl":
            if nuw:
                cs.append(bv.LShR(ea << eb, eb) != ea)
            if nsw:
                cs.append(((ea << eb) >> eb) != ea)
        elif exact:
            r = bv.LShR(ea, eb) if op == "lshr" else ea >> eb
            cs.append((r << eb) != ea)
    elif op in ("udiv", "sdiv") and exact:
        cs.append(bv.And(eb != 0, (bv.URem(ea, eb) if op == "udiv" else bv.SRem(ea, eb)) != 0))
    if not cs:
        return None
    return cs[0] if len(cs) == 1 else bv.Or(*cs)


def _conc_poison(op, nsw, nuw, exact, x, y, w):
    m = mask(w)
    w1 = w - 1
    if op == "add":
        r = (x + y) & m
        if nuw and x + y > m:
            return True
        if nsw and ((x ^ r) & (y ^ r)) >> w1:
            return True
    elif op == "sub":
        r = (x - y) & m
        if nuw and x < y:
            return True
        if nsw and ((x ^ y) & (x ^ r)) >> w1:
            return True
    elif op == "mul":
        if nuw and x * y > m:
            return True
        if nsw:
            p = sext_int(x, w) * sext_int(y, w)
            if p < -(1 << w1) or p >= (1 << w1):
                return True
    elif op == "shl":
        if y >= w:
            return True
        r = (x << y) & m
        if nuw and (x << y) >> w:
            return True
        if nsw and (sext_int(r, w) >> y) != sext_int(x, w):
            return True
    elif op in ("lshr", "ashr"):
        if y >= w:
            return True
        if exact and x & ((1 << y) - 1):
            return True
    elif op in ("udiv", "sdiv") and exact and y:
        if op == "udiv" and x % y:
            return True
        if op == "sdiv":
            a, b = sext_int(x, w), sext_int(y, w)
            if not (a == -(1 << w1) and b == -1) and abs(a) % abs(b):
                return True
    return None


# --------------------------------------------------------------------------- casts

def zext(a, w0, w1):
    if a.__class__ is not S:
        return a
    return S(bv.ZeroExt(w1 - w0, a.e), w1, a.lo, a.hi, a.dd)


def sext(a, w0, w1):
    if a.__class__ is not S:
        return sext_int(a, w0) & mask(w1)
    if w0 == 1:
        return S(bv.If(a.e, bv.BitVecVal(mask(w1), w1), bv.BitVecVal(0, w1)), w1, 0,
                 mask(w1), a.dd)
    e = bv.SignExt(w1 - w0, a.e)
    half = 1 << (w0 - 1)
    if a.hi < half:
        return S(e, w1, a.lo, a.hi, a.dd)
    if a.lo >= half:
        d = mask(w1) - mask(w0)
        return S(e, w1, a.lo + d, a.hi + d, a.dd)
    return S(e, w1, 0, mask(w1), a.dd)


def trunc(a, w0, w1):
    if a.__class__ is not S:
        return a & mask(w1)
    if w1 == 1:
        return mk(bv.Extract(0, 0, a.e), 1, 0, 1, a.dd) if a.hi > 0 else 0
    e = bv.Extract(w1 - 1, 0, a.e)
    if a.hi <= mask(w1):
        return mk(e, w1, a.lo, a.hi, a.dd)
    return S(e, w1, 0, mask(w1), a.dd)


def resize(a, w0, w1, signed=False):
    if w0 == w1:
        return a
    if w1 < w0:
        return trunc(a, w0, w1)
    return sext(a, w0, w1) if signed else zext(a, w0, w1)


# --------------------------------------------------------------------------- comparisons

_SGN = {"slt", "sle", "sgt", "sge"}


def icmp(pred, a, b, w):
    if a.__class__ is not S and b.__class__ is not S:
        return _icmp_c(pred, a, b, w)
    dd = (a.__class__ is S and a.dd) or (b.__class__ is S and b.dd)
    if w == 1:
        ea, eb = z(a, 1), z(b, 1)
        if pred == "eq":
            return S(ea == eb, 1, 0, 1, dd)
        if pred == "ne":
            return S(bv.Xor(ea, eb), 1, 0, 1, dd)
        ea, eb = zbv(a, 1), zbv(b, 1)
    else:
        ea, eb = z(a, w), z(b, w)
    alo, ahi = rng(a, w)
    blo, bhi = rng(b, w)
    p = pred
    if p in _SGN:
        half = 1 << (w - 1)
        if (ahi < half and bhi < half) or (alo >= half and blo >= half):
            p = "u" + p[1:]
    r = None
    if p == "eq":
        if ahi < blo or bhi < alo:
            r = 0
    elif p == "ne":
        if ahi < blo or bhi < alo:
            r = 1
    elif p == "ult":
        r = 1 if ahi < blo else (0 if alo >= bhi else None)
    elif p == "ule":
        r = 1 if ahi <= blo else (0 if alo > bhi else None)
    elif p == "ugt":
        r = 1 if alo > bhi else (0 if ahi <= blo else None)
    elif p == "uge":
        r = 1 if alo >= bhi else (0 if ahi < blo else None)
    if r is not None:
        return r
    e = {
        "eq": lambda: ea == eb, "ne": lambda: ea != eb,
        "ult": lambda: bv.ULT(ea, eb), "ule": lambda: bv.ULE(ea, eb),
        "ugt": lambda: bv.UGT(ea, eb), "uge": lambda: bv.UGE(ea, eb),
        "slt": lambda: ea < eb, "sle": lambda: ea <= eb,
        "sgt": lambda: ea > eb, "sge": lambda: ea >= eb,
    }[pred]()
    return S(e, 1, 0, 1, dd)


def _icmp_c(pred, x, y, w):
    if pred in _SGN:
        x, y = sext_int(x, w), sext_int(y, w)
        pred = "u" + pred[1:]
    return int({"eq": x == y, "ne": x != y, "ult": x < y, "ule": x <= y, "ugt": x > y,
                "uge": x >= y}[pred])


def ite(c, a, b, w):
    """select on integers (c is an i1 value)."""
    if c.__class__ is not S:
        return a if c & 1 else b
    if a.__class__ is not S and b.__class__ is not S and a == b:
        return a
    alo, ahi = rng(a, w)
    blo, bhi = rng(b, w)
    dd = c.dd or (a.__class__ is S and a.dd) or (b.__class__ is S and b.dd)
    return mk(bv.If(c.e, z(a, w), z(b, w)), w, min(alo, blo), max(ahi, bhi), dd)


def umin(a, b, w):
    return ite(icmp("ule", a, b, w), a, b, w)


def umax(a, b, w):
    return ite(icmp("uge", a, b, w), a, b, w)


def smin(a, b, w):
    return ite(icmp("sle", a, b, w), a, b, w)


def smax(a, b, w):
    return ite(icmp("sge", a, b, w), a, b, w)
