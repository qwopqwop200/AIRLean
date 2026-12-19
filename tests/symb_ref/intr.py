"""`air.*` / `llvm.*` intrinsics for the symbolic executor.

Integer / conversion / min-max-clamp intrinsics are modelled exactly (bit-vectors); float
intrinsics are evaluated concretely when every input is concrete and the interpreter's value
is the GPU's (sem_ref.intrinsics exact_air_float / exact_llvm_float), otherwise they
return an unknown float. Collectives (simd_*, quad_*) and simdgroup matrix
multiplies return fresh data-dependent values; simdgroup_matrix loads/stores and atomics
check the addresses they touch. Unknown intrinsics without pointer arguments return a fresh
value; with pointer arguments the path is abandoned (verdict incomplete).
"""
from __future__ import annotations

import math
from types import SimpleNamespace

from air_ref.ast import FloatType, IntType, VecType, VoidType
from sem_ref import fp
from sem_ref.intrinsics import exact_air_float, exact_llvm_float, narrow_operand

from airlean.hazard.assumptions import SIMD_WIDTH as SIMD
from airlean.symb import bv

from . import values as V
from .engine import PathAbort, pmerge
from .values import FUNK, FSym, Ptr, PtrUnknown, S, mask


def _elem(t):
    return t.elem if isinstance(t, VecType) else t


def _lift(fn, args, t):
    """Apply a scalar fn lane-wise when the result type is a vector."""
    if isinstance(t, VecType):
        n = t.n
        cols = [a if a.__class__ is tuple else (a,) * n for a in args]
        return tuple(fn(*[c[k] for c in cols]) for k in range(n))
    return fn(*args)


def _allp(eng, evs):
    p = None
    for _, q in evs:
        if q:
            p = pmerge(eng, p, q)
    return p


def call_intrinsic(eng, st, fr, ins, name, evs, stack):
    L = eng.L
    rt = L.resolve(ins.ty) if ins.ty is not None else VoidType()
    args = [v for v, _ in evs]
    poi = _allp(eng, evs)
    parts = name.split(".")
    line = ins.line
    if name.startswith("llvm."):
        return _llvm(eng, st, ins, name, parts, args, evs, rt, poi)
    if not name.startswith("air."):
        return _unknown(eng, name, args, rt)
    fam = parts[1]
    if fam in ("wg", "simdgroup") and len(parts) > 2 and parts[2] == "barrier":
        return None
    if fam in ("mem_barrier",) or (fam == "atomic" and len(parts) > 2 and parts[2] == "fence"):
        return None
    if fam.startswith("simdgroup_matrix_8x8_"):
        return _sgmatrix(eng, st, ins, fam[len("simdgroup_matrix_8x8_"):], args, evs, rt)
    if fam.startswith("simd_") or fam.startswith("quad_"):
        eng.stats["collectives"] += 1
        return eng.fresh(rt, True, "coll"), None
    if fam == "atomic":
        pv, pp = evs[0]
        if pv.__class__ is not Ptr:
            raise PathAbort(f"atomic through unknown pointer (line {line})")
        vt = L.resolve(L.resolve(ins.args[0].ty).pointee)
        op = parts[3] if len(parts) > 3 else ""
        eng.access(st, pv, pp, L.size(vt), op != "load", line)
        if st.mem.get(pv.uid) is not None and op != "load":
            eng.store_value(st, pv, vt, eng.fresh(vt), None, None)
        if isinstance(rt, VoidType):
            return None
        return eng.fresh(rt, True, "atomic"), None
    if fam in ("load", "store") and "system_coherent" in parts:
        if fam == "load":
            pv, pp = evs[0]
            if pv.__class__ is not Ptr:
                raise PathAbort("coherent load through unknown pointer")
            eng.access(st, pv, pp, L.size(rt), False, line)
            return eng.fresh(rt, True), None
        pv, pp = evs[1]
        if pv.__class__ is not Ptr:
            raise PathAbort("coherent store through unknown pointer")
        eng.access(st, pv, pp, L.size(L.resolve(ins.args[0].ty)), True, line)
        return None
    if fam == "convert":
        return _convert(eng, parts, args, ins, rt), poi
    if fam == "is_uniform":
        return 1, None
    if fam in ("get_simdgroup_size", "get_threads_per_simdgroup"):
        return SIMD, None
    if fam == "get_thread_index_in_simdgroup":
        return V.resize(eng.lane, 32, rt.bits), None
    if fam == "normalize_function_constant_predicate":
        x, at = args[0], L.resolve(ins.args[0].ty)
        if isinstance(at, IntType) and at.bits > 1:
            x = V.icmp("ne", x, 0, at.bits)
        return x, None
    nm = fam.split("_", 1)[1] if fam.startswith(("fast_", "precise_")) else fam
    if nm in ("sincos", "frexp") and len(evs) == 2:
        # returns sin(x) / the mantissa; stores cos(x) / the exponent through the pointer
        pv, pp = evs[1]
        if pv.__class__ is not Ptr:
            raise PathAbort(f"{name} through unknown pointer (line {line})")
        vt = L.resolve(L.resolve(ins.args[1].ty).pointee)
        eng.access(st, pv, pp, L.size(vt), True, line)
        eng.store_value(st, pv, vt, eng.fresh(vt), None, None)
        return eng.fresh(rt), None
    et = L.resolve(_elem(rt)) if not isinstance(rt, VoidType) else None
    if isinstance(et, IntType):
        r = _air_int(eng, fam, parts, args, rt, et.bits)
        if r is not None:
            return r, poi
        if any(a.__class__ in (Ptr, PtrUnknown) for a in args):
            raise PathAbort(f"unmodelled intrinsic {name} with pointer argument")
        eng.stats["unmodelled:" + name] += 1
        return eng.fresh(rt, True, "intr"), None
    if isinstance(et, FloatType):
        if any(a.__class__ is Ptr and a.uid in st.mem for a in args):
            # it may write thread memory, whose contents are tracked (texture reads pass handles)
            raise PathAbort(f"unmodelled intrinsic {name} with a pointer to thread memory")
        exact = exact_air_float(fam, et.kind)
        if exact and nm in ("sqrt", "rsqrt") and et.kind == "float" and _narrow(eng, fr, ins.args[0]):
            exact = False       # sqrt(float(h)) is not correctly rounded (sem _air_float)
        return _air_float(eng, fam, args, rt, et.kind, exact), poi
    return _unknown(eng, name, args, rt)


def _narrow(eng, fr, v):
    """`v` holds a half or bfloat converted to float (sem_ref.intrinsics narrow_operand)."""
    fi = fr.fi
    c = getattr(fi, "narrow_ctx", None)
    if c is None:
        c = fi.narrow_ctx = SimpleNamespace(fn=fi.fn, L=eng.L)    # narrow_operand caches on it
    return narrow_operand(c, v)


def _unknown(eng, name, args, rt):
    if any(a.__class__ in (Ptr, PtrUnknown) for a in args):
        raise PathAbort(f"unmodelled call {name} with pointer argument")
    eng.stats["unmodelled:" + name] += 1
    if isinstance(rt, VoidType):
        return None
    return eng.fresh(rt, True, "intr"), None


# =========================================================================== llvm.*

def _llvm(eng, st, ins, name, parts, args, evs, rt, poi):
    base = parts[1]
    L = eng.L
    line = ins.line
    if base == "lifetime":
        return None
    if base in ("memset", "memcpy", "memmove"):
        return _memops(eng, st, ins, base, args, evs)
    if base == "assume":
        c = args[0]
        if c.__class__ is S:
            r, m = eng.sat_model(st, c.e)
            if r == "sat":
                st.assume(c.e, m)
        return None
    if base == "expect":
        return args[0], poi
    et = L.resolve(_elem(rt)) if not isinstance(rt, VoidType) else None
    if base in ("smax", "smin", "umax", "umin"):
        w = et.bits
        f = {"smax": V.smax, "smin": V.smin, "umax": V.umax, "umin": V.umin}[base]
        return _lift(lambda a, b: f(a, b, w), args[:2], rt), poi
    if base == "abs":
        w = et.bits
        int_min_poison = len(args) > 1 and args[1] == 1

        def ab(x):
            neg = V.icmp("slt", x, 0, w)
            return V.ite(neg, V.binop("sub", 0, x, w), x, w)
        r = _lift(ab, args[:1], rt)
        if int_min_poison:
            xs = args[0] if args[0].__class__ is tuple else (args[0],)
            cs = [x.e == (1 << (w - 1)) if x.__class__ is S else x == 1 << (w - 1) for x in xs]
            if any(c is True for c in cs):
                poi = pmerge(eng, poi, {line: (True, "llvm.abs of INT_MIN")})
            elif any(c is not False for c in cs):
                c = bv.Or(*[c for c in cs if c is not False])
                poi = pmerge(eng, poi, {line: (c, "llvm.abs of INT_MIN")})
        return r, poi
    if base in ("ctpop", "ctlz", "cttz", "bitreverse", "bswap", "fshl", "fshr"):
        w = et.bits
        if all(a.__class__ is int for a in args):
            return _conc_bitop(base, w, args), poi
        return eng.fresh(rt, V.dd_of(*args), "bit"), poi
    if base in ("fmuladd", "fma"):
        kind = et.kind

        def g(a, b, c):
            if all(x.__class__ is float for x in (a, b, c)):
                a, b, c = (eng.fz(kind, x) for x in (a, b, c))
                return eng.fround(kind, fp.fma_round(a, b, c, eng.frnd(kind)))
            return FSym(V.dd_of(a, b, c) or True)
        return _lift(g, args[:3], rt), poi
    if isinstance(et, FloatType):
        nm = {"minnum": "fmin", "maxnum": "fmax", "minimum": "fmin", "maximum": "fmax"}.get(base,
                                                                                           base)
        return _air_float(eng, nm, args, rt, et.kind, exact_llvm_float(base)), poi
    return _unknown(eng, name, args, rt)


def _conc_bitop(base, w, args):
    x = args[0]
    m = mask(w)
    if base == "ctpop":
        return bin(x).count("1")
    if base == "ctlz":
        return w - x.bit_length()
    if base == "cttz":
        return ((x & -x).bit_length() - 1) if x else w
    if base == "bitreverse":
        return int(format(x, f"0{w}b")[::-1], 2)
    if base == "bswap":
        n = w // 8
        return int.from_bytes(x.to_bytes(n, "little"), "big")
    a, b, c = args[:3]
    s = c % w
    if base == "fshl":
        return ((((a << w) | b) << s) >> w) & m
    return (((a << w) | b) >> s) & m


def _memops(eng, st, ins, base, args, evs):
    line = ins.line
    L = eng.L
    if base == "memset":
        (dv, dp), (vv, _), (nv, np_) = evs[:3]
        if dv.__class__ is not Ptr:
            raise PathAbort("memset through unknown pointer")
        nl = V.resize(nv, L.resolve(ins.args[2].ty).bits, 64)
        if nl.__class__ is int and nl == 0:
            return None
        if np_:
            eng.poison_use(st, np_, line, "memset length")
        eng.access(st, dv, dp, nl, True, line)
        m = st.mem.get(dv.uid)
        if m is not None:
            if dv.off.__class__ is int and nl.__class__ is int and vv.__class__ is int:
                o = V.sext_int(dv.off, 64)
                m.cut(o, o + nl)
                m.fills.append((o, o + nl, vv & 0xFF))
            else:
                m.cells.clear()
                m.fills = []
        return None
    (dv, dp), (sv, sp), (nv, np_) = evs[:3]
    if dv.__class__ is not Ptr or sv.__class__ is not Ptr:
        raise PathAbort(f"{base} through unknown pointer")
    nl = V.resize(nv, L.resolve(ins.args[2].ty).bits, 64)
    if nl.__class__ is int and nl == 0:
        return None
    if np_:
        eng.poison_use(st, np_, line, f"{base} length")
    eng.access(st, sv, sp, nl, False, line)
    eng.access(st, dv, dp, nl, True, line)
    m = st.mem.get(dv.uid)
    if m is not None:
        src = st.mem.get(sv.uid)
        if dv.off.__class__ is int and sv.off.__class__ is int and nl.__class__ is int:
            do, so = V.sext_int(dv.off, 64), V.sext_int(sv.off, 64)
            # the source as it was before the copy: a memmove may overlap it with the target
            cells = list(src.cells.items()) if src is not None else ()
            fills = list(src.fills) if src is not None else ()
            m.cut(do, do + nl)
            for o, c in cells:
                if so <= o and o + c[0] <= so + nl:
                    m.cells[o - so + do] = c
            for a, b, byte in fills:
                lo, hi = max(a, so), min(b, so + nl)
                if lo < hi:
                    m.fills.append((lo - so + do, hi - so + do, byte))
        else:
            m.cells.clear()
            m.fills = []
    return None


# =========================================================================== air int / float

def _air_int(eng, fam, parts, args, rt, w):
    signed = "s" in parts[2:-1]

    def lt(a, b):
        return V.icmp("slt" if signed else "ult", a, b, w)

    def mx(a, b):
        return V.ite(lt(a, b), b, a, w)

    def mn(a, b):
        return V.ite(lt(b, a), b, a, w)
    if fam == "max":
        return _lift(mx, args[:2], rt)
    if fam == "min":
        return _lift(mn, args[:2], rt)
    if fam == "max3":
        return _lift(lambda a, b, c: mx(mx(a, b), c), args[:3], rt)
    if fam == "min3":
        return _lift(lambda a, b, c: mn(mn(a, b), c), args[:3], rt)
    if fam == "median3":
        return _lift(lambda a, b, c: mx(mn(a, b), mn(mx(a, b), c)), args[:3], rt)
    if fam == "clamp":
        return _lift(lambda x, a, b: mn(mx(x, a), b), args[:3], rt)
    if fam == "abs":
        return _lift(lambda x: V.ite(V.icmp("slt", x, 0, w), V.binop("sub", 0, x, w), x, w),
                     args[:1], rt)
    if fam == "abs_diff":
        return _lift(lambda a, b: V.ite(lt(a, b), V.binop("sub", b, a, w),
                                        V.binop("sub", a, b, w), w), args[:2], rt)
    if fam == "mul_hi":
        def mh(a, b):
            if a.__class__ is int and b.__class__ is int:
                x = V.sext_int(a, w) if signed else a
                y = V.sext_int(b, w) if signed else b
                return ((x * y) >> w) & mask(w)
            ext = (bv.SignExt if signed else bv.ZeroExt)
            e = bv.Extract(2 * w - 1, w, ext(w, V.z(a, w)) * ext(w, V.z(b, w)))
            return S(e, w, 0, mask(w), V.dd_of(a, b))
        return _lift(mh, args[:2], rt)
    if fam in ("popcount", "clz", "ctz", "reverse_bits", "rotate", "add_sat", "sub_sat",
               "mad_sat", "hadd", "rhadd", "mul24", "mad24", "extract_bits", "insert_bits"):
        if all(a.__class__ is int for a in args):
            return _conc_air_int(fam, w, signed, args)
        r = eng.fresh(rt, V.dd_of(*args), "aint")
        return r
    return None


def _conc_air_int(fam, w, signed, args):
    m = mask(w)

    def sv(x):
        return V.sext_int(x, w) if signed else x
    lo, hi = ((-(1 << (w - 1)), (1 << (w - 1)) - 1) if signed else (0, m))

    def sat(v):
        return (lo if v < lo else hi if v > hi else v) & m
    a = args
    if fam == "popcount":
        return bin(a[0]).count("1")
    if fam == "clz":
        return w - a[0].bit_length()
    if fam == "ctz":
        return ((a[0] & -a[0]).bit_length() - 1) if a[0] else w
    if fam == "reverse_bits":
        return int(format(a[0], f"0{w}b")[::-1], 2)
    if fam == "rotate":
        s = a[1] % w
        return ((a[0] << s) | (a[0] >> ((w - s) % w))) & m
    if fam == "add_sat":
        return sat(sv(a[0]) + sv(a[1]))
    if fam == "sub_sat":
        return sat(sv(a[0]) - sv(a[1]))
    if fam == "mad_sat":
        return sat(sv(a[0]) * sv(a[1]) + sv(a[2]))
    if fam == "hadd":
        return ((sv(a[0]) + sv(a[1])) >> 1) & m
    if fam == "rhadd":
        return ((sv(a[0]) + sv(a[1]) + 1) >> 1) & m
    if fam in ("mul24", "mad24"):
        x = V.sext_int(a[0] & 0xFFFFFF, 24) if signed else a[0] & 0xFFFFFF
        y = V.sext_int(a[1] & 0xFFFFFF, 24) if signed else a[1] & 0xFFFFFF
        return (x * y + (a[2] if fam == "mad24" else 0)) & m
    if fam == "extract_bits":
        x, off, bits = a[:3]
        if bits == 0:
            return 0
        v = (x >> off) & ((1 << bits) - 1)
        return (V.sext_int(v, bits) & m) if signed else v
    if fam == "insert_bits":
        b, i, off, bits = a[:4]
        mk = ((1 << bits) - 1) << off
        return ((b & ~mk) | ((i << off) & mk)) & m
    raise PathAbort(fam)


def _exact_operands(eng, kind, xs):
    """None of the operands is a NaN or (with fp32 flushing) a denormal, and no two of them are
    equal with different bits (+0 / -0, a denormal and a zero): the operand-dependent APPROX
    cases of the exact functions in the interpreter (_folded_ties, _saturate_nest, _copysign),
    widened to need no data flow analysis."""
    z = fp.ftz32 if eng.ftz and kind == "float" else (lambda v: v)
    for i, x in enumerate(xs):
        if x != x or z(x) != x:
            return False
        for y in xs[i + 1:]:
            if z(x) == z(y) and math.copysign(1.0, x) != math.copysign(1.0, y):
                return False
    return True


def _air_float(eng, fam, args, rt, kind, exact):
    """A float function: computed when its operands are known and the interpreter's value of
    it is the GPU's (`exact`, sem_ref.intrinsics exact_air_float), else unknown."""
    nm = fam.removeprefix("fast_").removeprefix("precise_")
    f1 = fp.MATH1.get(nm)
    f2 = fp.MATH2.get(nm)
    n = len(args)

    def g(*xs):
        if not all(x.__class__ is float for x in xs):
            return FSym(V.dd_of(*xs) or True)
        if not exact or not _exact_operands(eng, kind, xs):
            return FSym(True)
        xs = [eng.fz(kind, x) for x in xs]
        try:
            if n == 1 and f1 is not None:
                return eng.fround(kind, f1(xs[0]))
            if n == 2 and f2 is not None:
                return eng.fround(kind, f2(xs[0], xs[1]))
            if nm == "fma" and n == 3:
                return eng.fround(kind, fp.fma_round(xs[0], xs[1], xs[2], eng.frnd(kind)))
            if nm == "divide" and n == 2:
                return eng.frnd(kind)(fp.fdiv64(xs[0], xs[1]))
            if nm == "clamp" and n == 3:
                return eng.fround(kind, fp._fmin(fp._fmax(xs[0], xs[1]), xs[2]))
        except Exception:  # noqa: BLE001 - math domain etc.: unknown
            return FSym(False)
        return FSym(False)
    if any(isinstance(a, tuple) for a in args) or isinstance(rt, VecType):
        return _lift(g, args, rt)
    return g(*args)


# =========================================================================== conversions

def _ctype(tok):
    i = 0
    if tok.startswith("v"):
        i = 1
        while tok[i].isdigit():
            i += 1
    return tok[i:]


def _convert(eng, parts, args, ins, rt):
    p = parts[2:]
    sat = False
    if p and p[0] == "sat":
        sat = True
        p = p[1:]
    if len(p) != 4:
        return eng.fresh(rt, True)
    dk, dt, sk, stt = p
    dt, stt = _ctype(dt), _ctype(stt)
    kinds = {"f32": "float", "f16": "half", "bf16": "bfloat", "f64": "double"}

    def bits(t):
        return int(t[1:])

    def g(x):
        if dk == "f":
            k = kinds.get(dt)
            if k is None:
                return FUNK
            if sk == "f":
                if x.__class__ is not float:
                    return x
                return eng.fround(k, eng.fz(kinds.get(stt, "float"), x))
            if x.__class__ is S:
                return FSym(x.dd)
            w = bits(stt)
            v = V.sext_int(x, w) if sk == "s" else x
            return eng.fz(k, fp.int_to_float(v, k))
        if sk == "f":
            w = bits(dt)
            if x.__class__ is not float:
                return V.fresh_int(w, "cvt", getattr(x, "dd", True))
            x = eng.fz(kinds.get(stt, "float"), x)
            if w == 1:
                return 0 if x == 0.0 else 1
            return fp.air_float_to_int(x, w, dk == "s")
        w1, w2 = bits(stt), bits(dt)
        if not sat:
            return V.resize(x, w1, w2, signed=(sk == "s"))
        lo, hi = ((-(1 << (w2 - 1)), (1 << (w2 - 1)) - 1) if dk == "s" else (0, mask(w2)))
        if x.__class__ is int:
            v = V.sext_int(x, w1) if sk == "s" else x
            return (lo if v < lo else hi if v > hi else v) & mask(w2)
        ww = max(w1, w2) + 2
        xe = V.resize(x, w1, ww, signed=(sk == "s"))
        lo_v, hi_v = lo & mask(ww), hi & mask(ww)
        c = V.ite(V.icmp("slt", xe, lo_v, ww), lo_v,
                  V.ite(V.icmp("sgt", xe, hi_v, ww), hi_v, xe, ww), ww)
        return V.trunc(c, ww, w2)
    return _lift(g, args[:1], rt)


# =========================================================================== simdgroup matrix

def _sgmatrix(eng, st, ins, op, args, evs, rt):
    L = eng.L
    if op == "init_filled":
        return tuple([args[0]] * rt.n), None
    if op in ("load", "store"):
        load = op == "load"
        if load:
            (pv, pp), rest = evs[0], args[1:]
            vt = rt
        else:
            (pv, pp), rest = evs[1], args[2:]
            vt = L.resolve(ins.args[0].ty)
        if pv.__class__ is not Ptr:
            raise PathAbort("simdgroup_matrix access through unknown pointer")
        et = L.resolve(vt.elem)
        esz = L.size(et)
        rest_ty = [L.resolve(a.ty) for a in (ins.args[1:] if load else ins.args[2:])]
        if isinstance(rest_ty[0], IntType):
            epr, org, tr = rest[:3]
            if tr.__class__ is not int:
                raise PathAbort("simdgroup_matrix with symbolic transpose flag")
            if tr:
                if any(x.__class__ is not int or x for x in org):
                    raise PathAbort("transposed simdgroup_matrix access with origin")
                stv = (epr, 1)
            else:
                stv = (1, epr)
        else:
            _, stv, org = rest[:3]
        # lane -> fragment coordinates (MLX steel BaseMMAFrag layout), see sem/intrinsics.py
        lane = V.resize(eng.lane, 32, 64)
        b = V.binop
        qid = b("udiv", lane, 4, 64)
        r = b("add", b("and", qid, 4, 64), b("urem", b("udiv", lane, 2, 64), 4, 64), 64)
        c = b("add", b("mul", b("and", qid, 2, 64), 2, 64), b("mul", b("urem", lane, 2, 64), 2,
                                                              64), 64)
        for k in range(2):
            idx = b("add", b("mul", b("add", b("add", c, k, 64), org[0], 64), stv[0], 64),
                    b("mul", b("add", r, org[1], 64), stv[1], 64), 64)
            off = b("add", pv.off, b("mul", idx, esz, 64), 64)
            eng.access(st, Ptr(pv.uid, off), pp, esz, not load, ins.line)
        if load:
            return eng.fresh(rt, True, "sgm"), None
        return None
    if op == "multiply_accumulate":
        return eng.fresh(rt, True, "sgm"), None
    if isinstance(rt, VoidType):
        return None
    return eng.fresh(rt, True, "sgm"), None
