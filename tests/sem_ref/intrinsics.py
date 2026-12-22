"""Semantics of llvm.* and air.* intrinsics (by family) and of SIMD-group collectives.

Every intrinsic not matched here compiles to a closure that stops the dispatch with
`SemResult.unsupported = <name>` when (and only when) it is executed: never guess silently.
"""
from __future__ import annotations

import functools
import math

from air_ref.ast import INDIRECT_CALLEE, ConstExpr, FloatType, GlobalRef, IntType, Local, Unsupported, VecType
from tables_ref import STOP as TABLE_STOP

from airlean.hazard.assumptions import SIMD_WIDTH as SIMD

from . import fp, tensorops, texture
from .compile import sext
from .layout import FLOAT_FROM_BITS, FLOAT_TO_BITS, NaNBits
from .state import (
    YIELD,
    Bad,
    approx_shadow,
    comb,
    first_bad,
    is_tainted,
    lane,
    mul_shadow,
    pack_lanes,
    summarize,
    taint_shadow,
)

# =========================================================================== helpers

def _ty(C, t):
    return C.L.resolve(t)


def _comb_all(shs):
    out = 0
    for s in shs:
        if s:
            out = comb(out, summarize(s) if s.__class__ is tuple else s)
    return out


def make_pure(C, ins, d, fn, nargs, line_poison=None):
    """Element-wise pure intrinsic. fn(*scalars) -> value (or (value, msg) if line_poison)."""
    regs = [C.reg(a) for a in ins.args[:nargs]]
    rty = _ty(C, ins.ty)
    M = C.M
    line = ins.line
    if not isinstance(rty, VecType):
        if nargs == 1 and not line_poison:
            a, = regs

            def f(fr):
                fr.R[d] = fn(fr.R[a])
                fr.S[d] = fr.S[a]
            return f
        if nargs == 2 and not line_poison:
            a, b = regs

            def f(fr):
                R, S = fr.R, fr.S
                R[d] = fn(R[a], R[b])
                sa, sb = S[a], S[b]
                S[d] = (sa or sb) if not (sa and sb) else comb(sa, sb)
            return f

        def f(fr):
            R, S = fr.R, fr.S
            r = fn(*[R[x] for x in regs])
            sh = _comb_all([S[x] for x in regs])
            if line_poison:
                r, msg = r
                if msg is not None and sh.__class__ is not Bad:
                    sh = Bad("int-overflow", line, is_tainted(sh), msg, M.tid_of(fr))
            R[d] = r
            S[d] = sh
        return f
    n = rty.n
    isvec = [isinstance(_ty(C, a.ty), VecType) for a in ins.args[:nargs]]

    def f(fr):
        R, S = fr.R, fr.S
        vals = [R[x] for x in regs]
        shs = [S[x] for x in regs]
        out, osh = [], []
        for i in range(n):
            args = [v[i] if iv else v for v, iv in zip(vals, isvec)]
            r = fn(*args)
            sh = _comb_all([lane(s, i) if iv else s for s, iv in zip(shs, isvec)])
            if line_poison:
                r, msg = r
                if msg is not None and sh.__class__ is not Bad:
                    sh = Bad("int-overflow", line, is_tainted(sh), msg, M.tid_of(fr))
            out.append(r)
            osh.append(sh)
        R[d] = tuple(out)
        S[d] = pack_lanes(osh)
    return f


def _scalar_elem(C, t):
    t = _ty(C, t)
    if isinstance(t, VecType):
        return _ty(C, t.elem)
    return t


def _float_wrap(C, kind, f64fn, nargs):
    rnd = fp.ROUND[kind]
    if C.M.ftz and kind == "float":
        z = fp.ftz32
        if nargs == 1:
            return lambda x: z(rnd(f64fn(z(x))))
        if nargs == 2:
            return lambda x, y: z(rnd(f64fn(z(x), z(y))))
        return lambda *a: z(rnd(f64fn(*[z(x) for x in a])))
    if nargs == 1:
        return lambda x: rnd(f64fn(x))
    if nargs == 2:
        return lambda x, y: rnd(f64fn(x, y))
    return lambda *a: rnd(f64fn(*a))


def _hw_minmax(C, ins, kind, is_max):
    """fmin / fmax as Apple GPUs compute them (MEASURED on M4 Pro, docs/apple-gpu.md, probe
    eval/research/probes/fp.py and tests/sem/test_sem_hw.py): a NaN operand loses; fp32 operands are
    compared after flushing denormals (the compare honours FTZ) but the selected operand is
    returned unchanged (no flush of the result); on a tie (equal after the flush, including
    +0 / -0) the second operand is returned. The GPU back end moves a constant first operand
    into the second position, so a constant wins ties against a non-constant."""
    z = fp.ftz32 if (C.M.ftz and kind == "float") else None
    a0, a1 = ins.args[0], ins.args[1]
    swap = not isinstance(a0, Local) and isinstance(a1, Local)

    def g(a, b):
        if swap:
            a, b = b, a
        if a != a:
            return b
        if b != b:
            return a
        ka, kb = (z(a), z(b)) if z else (a, b)
        if is_max:
            return a if ka > kb else b
        return a if ka < kb else b
    return g


def _folded_ties(C, ins, d, kind, f, n=2):
    """Which fmin / fmax operand wins a tie depends on which one the back end sees as a
    constant (_hw_minmax), and it folds more than the AIR shows: fmin(rint(fmax(0, 0.5)), x)
    returns the folded +0 for x = -0 (MEASURED, airsmith; docs/apple-gpu.md 4.4). Unless both
    operands are constants, loads or arguments (which do not fold further), a tie between
    operands with different bits (+0 / -0, a denormal and a zero) gives an APPROX result.
    clamp (n = 3): a constant x also wins the tie with hi (MEASURED: clamp(0.0f, -2.5f, x) is
    +0 for x = -0), so x must be a load or an argument as well."""
    args = ins.args[:n]
    if d < 0 or (all(not isinstance(v, Local) or loaded(C, v) for v in args)
                 and (n == 2 or loaded(C, args[0]))):
        return f
    rs = [C.reg(v) for v in args]
    z = fp.ftz32 if (C.M.ftz and kind == "float") else (lambda v: v)

    def tie(x, y):
        return (x.__class__ is float and y.__class__ is float and z(x) == z(y)
                and (x != y or math.copysign(1.0, x) != math.copysign(1.0, y)))

    def g(fr):
        f(fr)
        vs = [fr.R[r] for r in rs]
        w = next((len(v) for v in vs if v.__class__ is tuple), 0)
        lanes = zip(*(v if v.__class__ is tuple else (v,) * w for v in vs)) if w else [vs]
        if any(tie(p[i], p[j]) for p in lanes for i in range(n) for j in range(i + 1, n)):
            fr.S[d] = approx_shadow(fr.S[d])
    return g


_PTR_MOVES = ("getelementptr", "bitcast", "addrspacecast")


def loaded(C, v, depth=8) -> bool:
    """`v` is a function argument or a value loaded from a buffer or threadgroup memory, also
    through private variables (allocas, as at -O0): a value the back end cannot fold to a
    constant. Not a load of a function constant or other program-scope constant."""
    if not isinstance(v, Local):
        return False
    ins = C.defs.get(v.name, (None,))[0]
    if ins is None:
        return True
    if ins.op != "load" or depth == 0:
        return False
    key = ("loaded", v.name, depth)
    r = C.folds_memo.get(key)
    if r is None:
        p, pins, _ = _mem_root(C, ins.args[0])
        if pins is not None and pins.op == "alloca":
            vs = _alloca_stores(C).get(pins.res)
            r = bool(vs) and all(loaded(C, x, depth - 1) for x in vs)
        elif isinstance(p, GlobalRef):
            r = _space(C, p) == 3           # threadgroup memory
        else:
            r = not folds(C, p, depth - 1)
        C.folds_memo[key] = r
    return r


def folds(C, v, depth=8) -> bool:
    """`v` is computed from constants only (a select also when just both arms are), so the
    back end may fold it to a constant the AIR does not show. Function constants and other
    program-scope constants count as constants, and so does a private variable (an alloca, as
    at -O0) into which such a value may be stored."""
    if not isinstance(v, Local):
        return True
    key = (v.name, depth)
    r = C.folds_memo.get(key)      # shared operands would make the walk exponential
    if r is None:
        ins = C.defs.get(v.name, (None,))[0]
        if ins is None or depth == 0 or ins.op in ("phi", "alloca"):
            r = False
        elif _defined_call(C, ins):
            r = True                # a function not inlined (-O0): not followed
        elif ins.op == "load":
            p, pins, idx = _mem_root(C, ins.args[0])
            if pins is not None and pins.op == "alloca":
                vs = _alloca_stores(C).get(pins.res)
                r = vs is None or any(folds(C, x, depth - 1) for x in vs)
            elif isinstance(p, GlobalRef):
                r = _space(C, p) != 3 and all(folds(C, x, depth - 1) for x in idx)
            else:                   # a pointer read from memory: a constant one may fold
                r = pins is not None and pins.op == "load" and folds(C, p, depth - 1)
        else:
            a = ins.args[1:3] if ins.op == "select" else ins.args
            r = bool(a) and all(folds(C, x, depth - 1) for x in a)
        C.folds_memo[key] = r
    return r


def _mem_root(C, p):
    """(root, its defining instruction or None, getelementptr indices on the way) of the
    pointer p, followed through getelementptr, bitcast and addrspacecast."""
    idx = []
    for _ in range(32):
        if isinstance(p, ConstExpr) and p.op in _PTR_MOVES:
            idx += p.args[1:]
            p = p.args[0]
            continue
        ins = C.defs.get(p.name, (None,))[0] if isinstance(p, Local) else None
        if ins is None or ins.op not in _PTR_MOVES:
            return p, ins, idx
        idx += ins.args[1:]
        p = ins.args[0]
    return p, None, idx


def _space(C, g):
    """Address space of the global g (2: constant, which holds the function constants; 3:
    threadgroup)."""
    return getattr(C.M.module.globals.get(g.name), "addrspace", None)


def _defined_call(C, ins) -> bool:
    """ins calls a function defined in the module (not inlined, as at -O0)."""
    fn = C.M.module.functions.get(ins.extra.get("callee")) if ins.op == "call" else None
    return fn is not None and not fn.is_decl


def _alloca_stores(C):
    """alloca name -> the values stored into it (also through getelementptr, bitcast and
    addrspacecast), or None when it may be written otherwise (its address is passed to a call,
    stored or merged), for C's function. Built on first use."""
    m = getattr(C, "alloca_stores", None)
    if m is not None:
        return m
    instrs = [i for b in C.fn.blocks for i in b.instrs]
    root = {i.res: i.res for i in instrs if i.op == "alloca"}
    m = {r: [] for r in root}
    changed = True
    while changed:              # block order need not follow dominance: iterate to a fixpoint
        changed = False
        for i in instrs:
            if i.op in _PTR_MOVES and i.res not in root and isinstance(i.args[0], Local) \
                    and i.args[0].name in root:
                root[i.res] = root[i.args[0].name]
                changed = True
    for i in instrs:
        callee = (i.extra.get("callee") or "") if i.op == "call" else ""
        for k, v in list(enumerate(i.args)) + [(-1, v) for v, _ in i.extra.get("incoming", ())]:
            r = root.get(v.name) if isinstance(v, Local) else None
            if r is None or m[r] is None:
                continue
            if i.op == "store" and k == 1:
                m[r].append(i.args[0])
            elif not (i.op == "load" or (i.op in _PTR_MOVES and k == 0)
                      or callee.startswith("llvm.lifetime.")):
                m[r] = None
    C.alloca_stores = m
    return m


def approx_when(f, d, r, pred):
    """f, with an APPROX result when a lane of register r satisfies pred."""
    def g(fr):
        f(fr)
        x = fr.R[r]
        if any(pred(e) for e in (x if x.__class__ is tuple else (x,))):
            fr.S[d] = approx_shadow(fr.S[d])
    return g


def _popcount(C, ins, d, w, f):
    """popcount(c ? -1 : 0) is half the width on Apple's back end (MEASURED: 16 for uint, 32
    for ulong; docs/apple-gpu.md 4.12): the count of a computed all-ones value is APPROX."""
    v = ins.args[0]
    if d < 0 or not isinstance(v, Local) or loaded(C, v):
        return f
    m = (1 << w) - 1
    return approx_when(f, d, C.reg(v), lambda x: x == m)


def _madsat(C, ins, d, w, f):
    """madsat(a, b, c) of 16- or 32-bit integers is 0, not c, when the back end knows that a
    multiplicand is 0 (MEASURED: a literal, a folded value, `mul24(0, x)`; docs/apple-gpu.md
    4.15): APPROX when a multiplicand that is not a load or an argument is 0."""
    if d < 0 or w not in (16, 32):
        return f
    for v in ins.args[:2]:
        if not loaded(C, v):
            f = approx_when(f, d, C.reg(v), lambda x: x == 0)
    return f


def _minmax_parts(C, ins, kind):
    """(constant operands, other operands) of an fmin / fmax / clamp / minnum / maxnum call."""
    p = (ins.extra.get("callee") or "").split(".") if ins is not None and ins.op == "call" else []
    nm = p[1] if len(p) > 1 else ""
    for pre in ("fast_", "precise_"):
        nm = nm.removeprefix(pre)
    if not ((p[0:1] == ["air"] and nm in ("fmin", "fmax", "clamp"))
            or (p[0:1] == ["llvm"] and nm in ("minnum", "maxnum"))):
        return None
    cs = [_const_float(C, a, kind) for a in ins.args]
    return [c for c in cs if c is not None], [a for a, c in zip(ins.args, cs) if c is None]


def _saturate_nest(C, ins, d, kind, f):
    """fmax(fmin(x, 1), 0), fmin(fmax(x, 0), 1) and clamp(fmin(x, 1), 0, hi) are compiled to
    a saturate, as clamp(x, 0, 1) is (MEASURED: x = NaN gives +0, not 1; docs/apple-gpu.md
    4.4): when x is NaN, a zero or a denormal, the result is APPROX."""
    o = _minmax_parts(C, ins, kind) if d >= 0 else None
    for v in (o[1] if o and o[0] else ()):
        i = _minmax_parts(C, C.defs.get(v.name, (None,))[0], kind) if isinstance(v, Local) else None
        if i and i[0] and 0.0 in o[0] + i[0] and 1.0 in o[0] + i[0]:
            z = fp.ftz32 if (C.M.ftz and kind == "float") else (lambda e: e)
            for x in i[1]:
                f = approx_when(f, d, C.reg(x), lambda e: e != e or z(e) == 0.0)
            return f
    return f


def _hw_minmax2(C, kind, is_max, tie_first=False):
    """_hw_minmax for operands that are not instruction arguments (fmax3, clamp): no
    constant-operand swap. tie_first: a tie returns the first operand (fmedian3)."""
    z = fp.ftz32 if (C.M.ftz and kind == "float") else None

    def g(a, b):
        if a != a:
            return b
        if b != b:
            return a
        ka, kb = (z(a), z(b)) if z else (a, b)
        if ka == kb:
            return a if tie_first else b
        if is_max:
            return a if ka > kb else b
        return a if ka < kb else b
    return g


def _const_float(C, v, kind):
    """Value of a scalar float constant, or of a vector constant whose elements are equal."""
    from air_ref.ast import ConstAgg, ConstFloat
    if isinstance(v, ConstFloat):
        return FLOAT_FROM_BITS[kind](v.bits)
    if isinstance(v, ConstAgg) and v.elems and all(isinstance(e, ConstFloat) and
                                                   e.bits == v.elems[0].bits for e in v.elems):
        return FLOAT_FROM_BITS[kind](v.elems[0].bits)
    return None


def _is_saturate_clamp(C, ins, kind):
    if len(ins.args) != 3:
        return False
    lo, hi = _const_float(C, ins.args[1], kind), _const_float(C, ins.args[2], kind)
    return lo is not None and hi is not None and lo == 0.0 and hi == 1.0


def _hw_signbit_op(name, kind):
    """fabs / copysign are sign-bit operations on the GPU (MEASURED): never flushed, and a
    NaN keeps its payload (only the sign bit changes). Half fabs / fneg of a NaN depend on
    the back end (stand-alone: canonical 0x7e00; folded as a source modifier: sign only);
    not modelled."""
    sb = {"float": 1 << 31, "half": 1 << 15, "bfloat": 1 << 15, "double": 1 << 63}[kind]

    def neg(y):
        if type(y) is NaNBits:
            return bool(y.bits & sb)
        return math.copysign(1.0, y) < 0

    def setsign(x, n):
        if type(x) is NaNBits:
            return NaNBits((x.bits | sb) if n else (x.bits & ~sb))
        return math.copysign(x, -1.0 if n else 1.0)
    if name == "fabs":
        return lambda x: setsign(x, False)
    return lambda x, y: setsign(x, neg(y))


def _copysign(C, ins, d, kind):
    """copysign(x, y): APPROX when y is an arithmetic NaN, whose sign is not known (fp.arith_nan)."""
    return approx_when(make_pure(C, ins, d, _hw_signbit_op("copysign", kind), 2), d, C.reg(ins.args[1]),
                       fp.arith_nan)


def _unsupported(C, name):
    M = C.M
    line = C.cur_line
    what = f"intrinsic {name}" if name.startswith(("air.", "llvm.")) else \
        "indirect call (a function pointer the recording does not resolve)" if name == INDIRECT_CALLEE else \
        "a visible function table entry the recording has not set, or an index outside the table" \
        if name == TABLE_STOP else (
        f"external function {name}, defined outside the kernel's AIR (a dynamic library or a linked "
        "function the recorder did not record)")
    M.unsupported_sites.append(what)

    def f(fr):
        M.stop_unsupported(f"{what} (line {line})")
    return f


# =========================================================================== entry

def make_intrinsic(C, ins, name, d):
    try:
        f = _make(C, ins, name, d)
    except Unsupported:
        raise
    if f is None:
        return _unsupported(C, name)
    return f


def _make(C, ins, name, d):
    parts = name.split(".")
    if name.startswith("llvm."):
        return _llvm(C, ins, name, parts, d)
    if name.startswith(tensorops.PREFIXES):
        return tensorops.make(C, ins, name, d)
    if name.startswith("___metal_frexp_") and len(ins.args) == 2:
        rel = _scalar_elem(C, ins.ty)
        if isinstance(rel, FloatType):
            return _frexp(C, ins, d, rel.kind)
    if not name.startswith("air."):
        return None
    fam = parts[1]
    if "_texture_" in fam or "_depth_" in fam or fam == "get_read_sampler":
        return texture.make(C, ins, name, d)
    # ---------------------------------------------------------------- sync points
    if fam == "wg" and parts[2] == "barrier":
        return _barrier(C, ins)
    if fam == "simdgroup" and parts[2] == "barrier":
        return _collective(C, ins, d, _coll_noop, "sgbar")
    if fam.startswith("simd_") or fam.startswith("quad_"):
        impl = _collective_impl(C, ins, name, parts)
        if impl is None:
            return None
        return _collective(C, ins, d, impl, "coll")
    if fam.startswith("simdgroup_matrix_8x8_"):
        return _simdgroup_matrix(C, ins, name, parts, d)
    # ---------------------------------------------------------------- memory
    if fam == "atomic":
        return _air_atomic(C, ins, name, parts, d)
    if fam in ("load", "store") and ("system_coherent" in parts or "device_coherent" in parts):
        return _coherent(C, ins, fam, d)
    # ---------------------------------------------------------------- conversions
    if fam == "convert":
        f = _convert(C, ins, name, parts, d)
        if f is not None and len(parts) == 6 and parts[2] == parts[4] == "f" \
                and parts[3].endswith("f16") and not parts[3].endswith("bf16") \
                and parts[5].endswith("f32") and minmax_const_operand(C, ins.args[0]):
            return approx(f, d)       # half4(min(float4(c), x)): docs/apple-gpu.md 4.1
        return f
    # ---------------------------------------------------------------- misc
    if fam == "is_uniform":
        # used as __builtin_assume(is_uniform(x)); modelled as "true" (no check)
        def f(fr):
            fr.R[d] = 1
            fr.S[d] = 0
        return f
    if fam == "get_simdgroup_size" or fam == "get_threads_per_simdgroup":
        def f(fr):
            fr.R[d] = SIMD
            fr.S[d] = 0
        return f
    if fam == "get_thread_index_in_simdgroup":
        def f(fr):
            fr.R[d] = fr.th.lane
            fr.S[d] = 0
        return f
    if fam == "normalize_function_constant_predicate":
        return make_pure(C, ins, d, lambda x: 1 if x else 0, 1)
    if fam in ("all", "any") and len(parts) == 3 and parts[2].endswith("i1") \
            and isinstance(_ty(C, ins.args[0].ty), VecType):
        # all / any of a bool vector (MEASURED exact: tests/sem/test_sem_intrinsics_hw.py)
        red = all if fam == "all" else any
        a = C.reg(ins.args[0])

        def f(fr):
            fr.R[d] = int(red(fr.R[a]))
            fr.S[d] = _comb_all([fr.S[a]])
        return f
    if fam == "dot":
        # the forward fma chain, MEASURED bit-exact for float and half vectors of 2 to 4
        # elements in safe and fast math, specials included (docs/apple-gpu.md 4.14); other
        # element types are not measured: approximate
        t = _ty(C, ins.args[0].ty)
        exact = _ty(C, ins.ty).kind in ("float", "half") and 2 <= t.n <= 4
        return _dot(C, ins, d) if exact else approx(_dot(C, ins, d), d)
    rel = _scalar_elem(C, ins.ty) if ins.ty is not None else None
    # ---------------------------------------------------------------- integer families
    if isinstance(rel, IntType):
        return _air_int(C, ins, fam, parts, d, rel.bits)
    # ---------------------------------------------------------------- float families
    if isinstance(rel, FloatType):
        return _air_float(C, ins, fam, parts, d, rel.kind)
    return None


# =========================================================================== llvm.*

def _llvm(C, ins, name, parts, d):
    M = C.M
    base = parts[1]
    rel = _scalar_elem(C, ins.ty) if ins.ty is not None and not _is_void(ins.ty) else None
    line = ins.line
    if base == "lifetime":
        sz = C.reg(ins.args[0])
        p = C.reg(ins.args[1])
        start = parts[2] == "start"

        def f(fr):
            M.lifetime(fr, fr.R[p], fr.R[sz], start, line)
        return f
    if base in ("memcpy", "memmove"):
        dst, src, ln = (C.reg(a) for a in ins.args[:3])

        def f(fr):
            M.memcpy(fr, fr.R[dst], fr.S[dst], fr.R[src], fr.S[src], fr.R[ln], fr.S[ln], line)
        return f
    if base == "memset":
        dst, val, ln = (C.reg(a) for a in ins.args[:3])

        def f(fr):
            M.memset(fr, fr.R[dst], fr.S[dst], fr.R[val], fr.S[val], fr.R[ln], fr.S[ln], line)
        return f
    if base == "fmuladd" or base == "fma":
        kind = rel.kind
        return _fma(C, ins, d, kind)
    if base in ("smax", "smin", "umax", "umin"):
        w = rel.bits
        sg = base[0] == "s"
        mx = base[1:] == "max"

        def g(x, y):
            a, b = (sext(x, w), sext(y, w)) if sg else (x, y)
            return x if ((a >= b) if mx else (a <= b)) else y
        return make_pure(C, ins, d, g, 2)
    if base == "abs":
        w = rel.bits
        m = (1 << w) - 1
        poison_min = len(ins.args) > 1 and getattr(ins.args[1], "value", 0) == 1

        def g(x):
            v = sext(x, w)
            if v == -(1 << (w - 1)):
                return x, ("llvm.abs of INT_MIN" if poison_min else None)
            return abs(v) & m, None
        return make_pure(C, ins, d, g, 1, line_poison=True)
    if base == "assume":
        c = C.reg(ins.args[0])

        def f(fr):
            if not fr.R[c] and not first_bad(fr.S[c]):
                M.add_finding("undef-use", "suspect", line,
                              "llvm.assume(false): an assumption the compiler relies on is "
                              "violated", th=fr.th.wit)
        return f
    if base == "expect":
        return make_pure(C, ins, d, lambda x, y: x, 2)
    if base in ("ctpop", "ctlz", "cttz", "bitreverse", "bswap"):
        w = rel.bits
        zp = len(ins.args) > 1 and getattr(ins.args[1], "value", 0) == 1
        g = _bitop(base, w, zp)
        f = make_pure(C, ins, d, g, 1, line_poison=True)
        return _popcount(C, ins, d, w, f) if base == "ctpop" else f
    if parts[2:4] == ["with", "overflow"] and base in ("sadd", "uadd", "ssub", "usub", "smul", "umul"):
        t = _ty(C, ins.args[0].ty)
        if not isinstance(t, IntType):
            raise Unsupported(f"intrinsic {name} on vectors")
        w, m = t.bits, (1 << t.bits) - 1
        op = {"add": lambda x, y: x + y, "sub": lambda x, y: x - y, "mul": lambda x, y: x * y}[base[1:]]
        signed = base[0] == "s"
        a, b = C.reg(ins.args[0]), C.reg(ins.args[1])

        def f(fr):
            R, S = fr.R, fr.S
            x, y = R[a], R[b]
            r = op(sext(x, w), sext(y, w)) if signed else op(x, y)
            R[d] = (r & m, int(r != (sext(r & m, w) if signed else r & m)))
            sa, sb = S[a], S[b]
            S[d] = (sa or sb) if not (sa and sb) else comb(sa, sb)
        return f
    if base in ("fshl", "fshr"):
        w = rel.bits
        m = (1 << w) - 1
        left = base == "fshl"

        def g(a, b, c):
            s = c % w
            if left:
                return ((((a << w) | b) << s) >> w) & m
            return (((a << w) | b) >> s) & m
        return make_pure(C, ins, d, g, 3)
    if base in ("sadd", "uadd", "ssub", "usub") and len(parts) > 2 and parts[2] == "sat":
        w = rel.bits
        m = (1 << w) - 1
        add = base[1:] == "add"
        if base[0] == "u":
            def g(a, b):
                r = a + b if add else a - b
                return m if r > m else (0 if r < 0 else r)
        else:
            lo, hi = -(1 << (w - 1)), (1 << (w - 1)) - 1

            def g(a, b):
                a, b = sext(a, w), sext(b, w)
                r = a + b if add else a - b
                return max(lo, min(hi, r)) & m
        return make_pure(C, ins, d, g, 2)
    if base in ("minnum", "maxnum"):
        f = make_pure(C, ins, d, _hw_minmax(C, ins, rel.kind, base == "maxnum"), 2)
        return _saturate_nest(C, ins, d, rel.kind, _folded_ties(C, ins, d, rel.kind, f))
    if base == "fabs":
        return make_pure(C, ins, d, _hw_signbit_op(base, rel.kind), 1)
    if base == "copysign":
        return _copysign(C, ins, d, rel.kind)
    if base == "vector" and len(parts) >= 4 and parts[2] == "reduce":
        return _llvm_vector_reduce(C, ins, parts[3], d)
    if base == "powi" and len(ins.args) == 2 and isinstance(rel, FloatType):
        return _llvm_powi(C, ins, d, rel.kind)
    if base in ("minimum", "maximum") and len(ins.args) == 2 and isinstance(rel, FloatType):
        kind = rel.kind
        mx = base == "maximum"
        fz = C.M.ftz and kind == "float"

        def _mm_nan(a, b):
            if fz:
                a, b = fp.ftz32(a), fp.ftz32(b)
            if a != a or b != b:
                return float("nan")
            if a == 0.0 and b == 0.0:
                sa, sb = math.copysign(1.0, a) < 0, math.copysign(1.0, b) < 0
                if mx:
                    return -0.0 if (sa and sb) else 0.0
                return -0.0 if (sa or sb) else 0.0
            return a if (a > b if mx else a < b) else b

        return approx(make_pure(C, ins, d, _mm_nan, 2), d)
    if base in ("minnum", "maxnum", "minimum", "maximum", "copysign", "fabs", "sqrt",
                "floor", "ceil", "trunc", "rint", "round", "nearbyint", "roundeven",
                "pow", "exp", "exp2", "log", "log2", "log10", "sin", "cos"):
        kind = rel.kind
        nm = {"minnum": "fmin", "maxnum": "fmax", "fabs": "fabs",
              "nearbyint": "rint", "roundeven": "rint"}.get(base, base)
        ex = exact_llvm_float(base)
        if nm in fp.MATH1:
            f = make_pure(C, ins, d, _float_wrap(C, kind, fp.MATH1[nm], 1), 1)
            return f if ex else approx(f, d)
        if nm in fp.MATH2:
            f = make_pure(C, ins, d, _float_wrap(C, kind, fp.MATH2[nm], 2), 2)
            return f if ex else approx(f, d)
        return None
    return None


def _llvm_powi(C, ins, d, kind):
    """llvm.powi(x, int n) on scalar or vector float: approximate x**n."""
    rt = _ty(C, ins.ty)
    is_vec = isinstance(rt, VecType)
    ew = _ty(C, ins.args[1].ty).bits
    a_r, e_r = C.reg(ins.args[0]), C.reg(ins.args[1])
    rnd = fp.ROUND[kind]
    fz = C.M.ftz and kind == "float"

    def _one(x, e):
        if fz:
            x = fp.ftz32(x)
        if e == 0:
            r = 1.0
        else:
            neg = e < 0
            k = abs(e)
            if k > 100000:
                if x == 1.0:
                    r = 1.0
                elif x == -1.0:
                    r = 1.0 if k % 2 == 0 else -1.0
                else:
                    try:
                        r = x ** k
                    except OverflowError:
                        r = math.copysign(math.inf, x) if (k % 2 == 1 and x < 0) else math.inf
            else:
                base, acc = x, 1.0
                while k > 0:
                    if k & 1:
                        acc = acc * base
                    k >>= 1
                    if k > 0:
                        base = base * base
                r = acc
            if neg:
                r = math.copysign(math.inf, r) if r == 0.0 else 1.0 / r
        r = rnd(r)
        return fp.ftz32(r) if fz else r

    def f(fr):
        R, S = fr.R, fr.S
        e = sext(R[e_r], ew)
        av = R[a_r]
        R[d] = tuple(_one(el, e) for el in av) if is_vec else _one(av, e)
        S[d] = approx_shadow(_comb_all([S[a_r], S[e_r]]))
    return f


def _llvm_vector_reduce(C, ins, op, d):
    """llvm.vector.reduce.<op> for integer (exact) and float (approximate) vectors."""
    rt = _ty(C, ins.ty)
    if isinstance(rt, IntType):
        w = rt.bits
        m = (1 << w) - 1
        vr = C.reg(ins.args[0])
        ops = {
            "add": lambda a, b: (a + b) & m,
            "mul": lambda a, b: (a * b) & m,
            "and": lambda a, b: (a & b) & m,
            "or": lambda a, b: (a | b) & m,
            "xor": lambda a, b: (a ^ b) & m,
            "smin": lambda a, b: a if sext(a, w) <= sext(b, w) else b,
            "smax": lambda a, b: a if sext(a, w) >= sext(b, w) else b,
            "umin": lambda a, b: a if (a & m) <= (b & m) else b,
            "umax": lambda a, b: a if (a & m) >= (b & m) else b,
        }
        fn = ops.get(op)
        if fn is None:
            return None

        def f_int(fr):
            xs = fr.R[vr]
            acc = xs[0] & m
            for el in xs[1:]:
                acc = fn(acc, el & m)
            fr.R[d] = acc
            fr.S[d] = _comb_all([fr.S[vr]])
        return f_int

    if isinstance(rt, FloatType):
        kind = rt.kind
        fz = C.M.ftz and kind == "float"
        rnd = fp.ROUND[kind]
        if op in ("fadd", "fmul"):
            sr, vr = C.reg(ins.args[0]), C.reg(ins.args[1])
            binop = (lambda a, b: a + b) if op == "fadd" else (lambda a, b: a * b)

            def f_flt2(fr):
                acc = fr.R[sr]
                for el in fr.R[vr]:
                    a0, b0 = (fp.ftz32(acc), fp.ftz32(el)) if fz else (acc, el)
                    acc = rnd(binop(a0, b0))
                    if fz:
                        acc = fp.ftz32(acc)
                fr.R[d] = acc
                fr.S[d] = approx_shadow(_comb_all([fr.S[sr], fr.S[vr]]))
            return f_flt2

        if op in ("fmin", "fmax", "fminimum", "fmaximum"):
            vr = C.reg(ins.args[0])
            mx = op in ("fmax", "fmaximum")
            prop_nan = op in ("fminimum", "fmaximum")

            def _step(a, b):
                if fz:
                    a, b = fp.ftz32(a), fp.ftz32(b)
                if prop_nan:
                    if a != a or b != b:
                        return float("nan")
                    if a == 0.0 and b == 0.0:
                        sa, sb = math.copysign(1.0, a) < 0, math.copysign(1.0, b) < 0
                        return (-0.0 if (sa and sb) else 0.0) if mx else (-0.0 if (sa or sb) else 0.0)
                    return a if (a > b if mx else a < b) else b
                if a != a:
                    return b
                if b != b:
                    return a
                return a if (a > b if mx else a < b) else b

            def f_flt1(fr):
                xs = fr.R[vr]
                acc = xs[0]
                for el in xs[1:]:
                    acc = _step(acc, el)
                fr.R[d] = acc
                fr.S[d] = approx_shadow(_comb_all([fr.S[vr]]))
            return f_flt1
    return None


def _is_void(t):
    from air_ref.ast import VoidType
    return isinstance(t, VoidType)


def _bitop(base, w, zero_poison):
    if base == "ctpop":
        return lambda x: (bin(x).count("1"), None)
    if base == "ctlz":
        return lambda x: ((w - x.bit_length()), ("ctlz(0) is poison" if (zero_poison and x == 0)
                                                 else None))
    if base == "cttz":
        def g(x):
            if x == 0:
                return w, ("cttz(0) is poison" if zero_poison else None)
            return (x & -x).bit_length() - 1, None
        return g
    if base == "bitreverse":
        return lambda x: (int(format(x, f"0{w}b")[::-1], 2), None)
    if base == "bswap":
        n = w // 8
        return lambda x: (int.from_bytes(x.to_bytes(n, "little"), "big"), None)
    raise Unsupported(base)


def _fma(C, ins, d, kind):
    rnd = fp.ROUND[kind]
    fz = C.M.ftz and kind in ("float", "bfloat")
    z = fp.ftz32
    fr_ = fp.fma_round
    if fz:
        r = fp.rz32 if kind == "float" else rnd     # flushed on the exact value

        def g(a, b, c):
            return fr_(z(a), z(b), z(c), r)
    else:
        def g(a, b, c):
            return fr_(a, b, c, rnd)
    a, b, c = (C.reg(x) for x in ins.args[:3])
    if not isinstance(_ty(C, ins.ty), VecType):
        def f(fr):
            R, S = fr.R, fr.S
            x, y = R[a], R[b]
            R[d] = g(x, y, R[c])
            sa, sb, sc = S[a], S[b], S[c]
            S[d] = comb(mul_shadow(x, sa, y, sb), sc) if (sa or sb or sc) else 0
        return f
    pure = make_pure(C, ins, d, g, 3)

    def fv(fr):
        pure(fr)
        R, S = fr.R, fr.S
        sa, sb = S[a], S[b]
        if sa or sb:   # lane-wise products (mul_shadow); fma operands all have the result type
            xs, ys, sc = R[a], R[b], S[c]
            S[d] = pack_lanes([comb(mul_shadow(xs[i], lane(sa, i), ys[i], lane(sb, i)), lane(sc, i))
                               for i in range(len(xs))])
    return fv


# =========================================================================== air int/float

def _air_int(C, ins, fam, parts, d, w):
    m = (1 << w) - 1
    signed = "s" in parts[2:-1]

    def sv(x):
        return sext(x, w) if signed else x
    lo, hi = ((-(1 << (w - 1)), (1 << (w - 1)) - 1) if signed else (0, m))

    def sat(v):
        return (lo if v < lo else hi if v > hi else v) & m
    if fam in ("max", "min"):
        mx = fam == "max"
        return make_pure(C, ins, d, lambda x, y: x if ((sv(x) >= sv(y)) if mx
                                                        else (sv(x) <= sv(y))) else y, 2)
    if fam in ("max3", "min3"):
        f = max if fam == "max3" else min
        return make_pure(C, ins, d, lambda x, y, z: f((x, y, z), key=sv), 3)
    if fam == "median3":
        return make_pure(C, ins, d, lambda x, y, z: sorted((x, y, z), key=sv)[1], 3)
    if fam == "clamp":
        return make_pure(C, ins, d, lambda x, a, b: (min(max(sv(x), sv(a)), sv(b))) & m, 3)
    if fam == "abs":
        return make_pure(C, ins, d, lambda x: abs(sv(x)) & m, 1)
    if fam == "abs_diff":
        return make_pure(C, ins, d, lambda x, y: abs(sv(x) - sv(y)) & m, 2)
    if fam == "popcount":
        return _popcount(C, ins, d, w, make_pure(C, ins, d, lambda x: bin(x).count("1"), 1))
    if fam == "clz":
        return make_pure(C, ins, d, lambda x, *_: w - x.bit_length(), len(ins.args))
    if fam == "ctz":
        return make_pure(C, ins, d, lambda x, *_: ((x & -x).bit_length() - 1) if x else w,
                         len(ins.args))
    if fam == "reverse_bits":
        return make_pure(C, ins, d, lambda x: int(format(x, f"0{w}b")[::-1], 2), 1)
    if fam == "mul_hi":
        return make_pure(C, ins, d, lambda x, y: ((sv(x) * sv(y)) >> w) & m, 2)
    if fam == "mad_hi":
        return make_pure(C, ins, d, lambda x, y, z: (((sv(x) * sv(y)) >> w) + z) & m, 3)
    if fam == "add_sat":
        return make_pure(C, ins, d, lambda x, y: sat(sv(x) + sv(y)), 2)
    if fam == "sub_sat":
        return make_pure(C, ins, d, lambda x, y: sat(sv(x) - sv(y)), 2)
    if fam == "mad_sat":
        return _madsat(C, ins, d, w, make_pure(C, ins, d, lambda x, y, z: sat(sv(x) * sv(y) + sv(z)), 3))
    if fam == "hadd":
        return make_pure(C, ins, d, lambda x, y: ((sv(x) + sv(y)) >> 1) & m, 2)
    if fam == "rhadd":
        return make_pure(C, ins, d, lambda x, y: ((sv(x) + sv(y) + 1) >> 1) & m, 2)
    if fam == "rotate":
        return make_pure(C, ins, d, lambda x, s: (((x << (s % w)) | (x >> ((w - s % w) % w)))
                                                  & m), 2)
    if fam == "mul24":
        def g(x, y):
            a, b = sext(x & 0xFFFFFF, 24) if signed else x & 0xFFFFFF, \
                sext(y & 0xFFFFFF, 24) if signed else y & 0xFFFFFF
            return (a * b) & m
        return make_pure(C, ins, d, g, 2)
    if fam == "mad24":
        def g(x, y, z):
            a, b = sext(x & 0xFFFFFF, 24) if signed else x & 0xFFFFFF, \
                sext(y & 0xFFFFFF, 24) if signed else y & 0xFFFFFF
            return (a * b + z) & m
        return make_pure(C, ins, d, g, 3)
    if fam == "extract_bits":
        def g(x, off, bits):
            if bits == 0:
                return 0
            v = (x >> off) & ((1 << bits) - 1)
            return (sext(v, bits) & m) if signed else v
        return make_pure(C, ins, d, g, 3)
    if fam == "insert_bits":
        def g(base, ins_, off, bits):
            mask = ((1 << bits) - 1) << off
            return ((base & ~mask) | ((ins_ << off) & mask)) & m
        return make_pure(C, ins, d, g, 4)
    return None


def approx(f, d):
    """C6: the result register of f holds an approximate value (see state.APPROX)."""
    if d < 0:
        return f

    def g(fr):
        r = f(fr)
        fr.S[d] = approx_shadow(fr.S[d])
        return r
    return g


# air.* float functions whose interpreter result is bit-exact on the GPU (MEASURED or exact by
# construction: sign-bit, min/max, rounding to integer, fma, ldexp, comparisons). Everything
# else (exp, log, sin, pow, tanh, ...) is an accuracy model in fp.py, and so are the fast_
# variants of the functions that are correctly rounded only in precise mode.
_EXACT_AIR = (fp.EXACT1 | fp.EXACT2 | {"fabs", "copysign", "fmax", "fmin", "fma", "ldexp",
                                       "fmax3", "fmin3", "fmedian3", "clamp", "saturate",
                                       "step", "sqrt", "rsqrt", "divide", "frexp", "nextafter",
                                       "fract", "mix"})
_CR_PRECISE_ONLY = {"sqrt", "rsqrt", "divide", "fmod", "fract"}


def exact_air_float(fam, kind) -> bool:
    """The interpreter's result of `air.<fam>` on `kind` is the GPU's, apart from the
    operand-dependent cases (_air_float, _folded_ties, _saturate_nest, _copysign)."""
    nm = fam.removeprefix("fast_").removeprefix("precise_")
    if nm not in _EXACT_AIR:
        return False
    # fast sqrt 1.76 ulp, fast rsqrt 0.65 ulp, a*rcp(b) division
    return not (fam.startswith("fast_") and nm in _CR_PRECISE_ONLY and kind != "half")


def exact_llvm_float(base) -> bool:
    """Like exact_air_float, for the float intrinsic `llvm.<base>`."""
    nm = {"minnum": "fmin", "maxnum": "fmax", "nearbyint": "rint", "roundeven": "rint"}.get(base, base)
    return nm in fp.EXACT1 and nm != "sqrt" or nm in fp.EXACT2


def _narrow_values(C):
    """Names of the float values of C's function that hold a half or bfloat converted to
    float (fpext, air.convert), directly or through fneg, fabs and vector lane moves. Apple's
    back end folds such a conversion into the operand of the next instruction, and fp32
    precise sqrt / rsqrt / 1.0 / x then return a result that is not correctly rounded
    (docs/apple-gpu.md 4.1). Computed once per function, on first use."""
    s = getattr(C, "narrow_values", None)
    if s is not None:
        return s
    s = set()
    instrs = [i for b in C.fn.blocks for i in b.instrs if i.res is not None]
    changed = True
    while changed:              # block order need not follow dominance: iterate to a fixpoint
        changed = False
        for ins in instrs:
            if ins.res not in s and _narrow_def(C, ins, s):
                s.add(ins.res)
                changed = True
    C.narrow_values = s
    return s


def _narrow_def(C, ins, s):
    op, a = ins.op, ins.args

    def n(v):
        return isinstance(v, Local) and v.name in s
    if op == "fpext":
        t = _scalar_elem(C, a[0].ty)
        return isinstance(t, FloatType) and t.kind in ("half", "bfloat")
    if op in ("fneg", "extractelement"):
        return n(a[0])
    if op == "phi":             # the back end merges the conversions of the incoming values
        return any(n(v) for v, _ in ins.extra["incoming"])
    if op in ("insertelement", "shufflevector"):
        return n(a[0]) or n(a[1])
    if op == "call":
        p = (ins.extra.get("callee") or "").split(".")
        if p[:3] == ["air", "convert", "f"] and len(p) == 6 and p[4] == "f":
            return p[3].endswith("f32") and p[5].endswith(("f16", "bf16"))
        return (p[0] in ("air", "llvm") and len(p) > 1
                and p[1] in ("fabs", "rint", "floor", "ceil", "trunc", "round") and bool(a) and n(a[0]))
    return False


def narrow_operand(C, v) -> bool:
    """True when the operand `v` holds a half or bfloat converted to float (_narrow_values)."""
    return isinstance(v, Local) and v.name in _narrow_values(C)


def _half_inexact(C, v) -> bool:
    """`v` is a float constant (or a constant vector) with a lane that half cannot represent,
    or a value the back end may fold to one (folds: its value is not known here)."""
    if not isinstance(_scalar_elem(C, v.ty), FloatType):
        return False
    if isinstance(v, Local):
        return folds(C, v)
    x = C.M.const_value(v)[0]
    return any(e == e and fp.r16(e) != e for e in (x if isinstance(x, tuple) else (x,)))


def _int_half_inexact(C, v) -> bool:
    """`v` is an integer constant above 2048 in magnitude (half need not represent it), or a
    value the back end may fold to one."""
    if isinstance(v, Local):
        return folds(C, v)
    x = C.M.const_value(v)[0]
    return any(isinstance(e, int) and 2048 < e < (1 << 64) - 2048 for e in (x if isinstance(x, tuple) else (x,)))


def _arms(C, v, depth):
    """The values `v` may take as the arm of a select or phi, or as the value stored into the
    private variable (alloca, as at -O0) it is loaded from, followed `depth` levels; else [v].
    None when such a variable may also be written otherwise (by a function not inlined)."""
    ins = C.defs.get(v.name, (None,))[0] if isinstance(v, Local) else None
    arms = None
    if ins is None or depth == 0:
        pass
    elif ins.op == "select":
        arms = ins.args[1:3]
    elif ins.op == "phi":
        arms = [x for x, _ in ins.extra["incoming"]]
    elif ins.op == "load":
        _, pins, _ = _mem_root(C, ins.args[0])
        if pins is not None and pins.op == "alloca":
            arms = _alloca_stores(C).get(pins.res)
            if arms is None:
                return None
    if not arms:
        return [v]
    out = []
    for x in arms:
        y = _arms(C, x, depth - 1)
        if y is None:
            return None
        out += y
    return out


def minmax_const_operand(C, v, depth=4) -> bool:
    """`v`, the float operand of a conversion to half, is (a lane of) a min or max with a float
    constant that half cannot represent: `air.[fast_]fmin` / `fmax` with such an operand, the
    upper bound of `air.[fast_]clamp`, or a `select` or `phi` with such an arm (or such a min /
    max as an arm, or an integer select converted to float: half(float(c ? u : 326006236u)) gives
    65504), also through private variables (_arms: at -O0 every value passes through one); the
    result of a function not inlined (-O0) counts too.
    Apple's back end narrows the operation to half and rounds the constant toward zero, not to
    nearest (MEASURED, docs/apple-gpu.md 4.1)."""
    ins = C.defs.get(v.name, (None,))[0] if isinstance(v, Local) else None
    if ins is not None and ins.op == "extractelement" and isinstance(ins.args[0], Local):
        v = ins.args[0]
        ins = C.defs.get(v.name, (None,))[0]
    if ins is None or depth == 0:
        return False
    if _defined_call(C, ins):
        return True                 # a function not inlined (-O0): not followed
    p = (ins.extra.get("callee") or "").split(".") if ins.op == "call" else []
    if ins.op in ("uitofp", "sitofp") or p[:3] == ["air", "convert", "f"]:
        arms = _arms(C, ins.args[0], depth)
        return arms is None or any(_int_half_inexact(C, a) for a in arms)
    arms = _arms(C, v, 1)
    if arms is None:
        return True
    if arms != [v]:
        return any(_half_inexact(C, a) or minmax_const_operand(C, a, depth - 1) for a in arms)
    if p[:1] != ["air"] or len(p) < 2:
        return False
    if p[1] in ("fmin", "fmax", "fast_fmin", "fast_fmax"):
        return any(_half_inexact(C, a) for a in ins.args)
    return p[1] in ("clamp", "fast_clamp") and len(ins.args) == 3 and _half_inexact(C, ins.args[2])


# float math functions the back end may rewrite together under fast math (exp(a) * exp(b),
# sqrt(x) * sqrt(x), b / sqrt(a), ...)
_MATH_FAMS = frozenset({"exp", "exp2", "exp10", "log", "log2", "log10", "sin", "cos", "tan",
                        "asin", "acos", "atan", "sinh", "cosh", "tanh", "asinh", "acosh", "atanh",
                        "sinpi", "cospi", "tanpi", "sqrt", "rsqrt", "pow", "powr", "atan2",
                        "sincos"})


def _math_call(C, ins) -> bool:
    """ins calls a float math function (`air.*` / `llvm.*` of `_MATH_FAMS`) or a defined one."""
    if ins is None or ins.op != "call":
        return False
    p = (ins.extra.get("callee") or "").split(".")
    return _defined_call(C, ins) or (p[0] in ("air", "llvm") and len(p) > 1 and
                                      p[1].removeprefix("fast_").removeprefix("precise_") in _MATH_FAMS)


def _mul_tree(C, v, depth=4) -> bool:
    """v is, or sums, a product, quotient or fma (through fneg, fadd, fsub and select), or a phi:
    a fast-math exp may fold a constant factor into its own multiplication by log2(e)."""
    if not isinstance(v, Local):
        return False
    ins = C.defs.get(v.name, (None,))[0]
    if ins is None:
        return False
    if ins.op == "phi" or depth == 0:
        return True
    if ins.op in ("fmul", "fdiv", "frem"):
        return True
    if ins.op == "call":
        p = (ins.extra.get("callee") or "").split(".")
        return len(p) > 1 and p[1].removeprefix("fast_").removeprefix("precise_") in ("fma", "fmuladd")
    if ins.op in ("fneg", "fadd", "fsub", "select"):
        return any(_mul_tree(C, a, depth - 1) for a in (ins.args[1:3] if ins.op == "select" else ins.args))
    return False


def _rewritable_use(C, name, depth=4) -> bool:
    """A use of `name` the back end may rewrite with it: a division, a fast or reassociable
    product, a math function, a phi, a store to private memory (an alloca, as at -O0); followed
    through fneg, freeze, select and vector lane moves."""
    for u in C.users_of().get(name, ()):
        op = u.op
        if op in ("fdiv", "frem", "phi") or _math_call(C, u) or \
                (op == "fmul" and ("fast" in u.flags or "reassoc" in u.flags)):
            return True
        if op == "store" and getattr(_mem_root(C, u.args[1])[1], "op", None) == "alloca":
            return True
        if op in ("fneg", "freeze", "select", "extractelement", "insertelement", "shufflevector"):
            if depth == 0 or _rewritable_use(C, u.res, depth - 1):
                return True
    return False


def _tab_exact(C, ins, nm) -> bool:
    """The GPU computes this call of a tabled function (`mathtab`) as the table says: its operand
    is not one the back end may fold or rewrite with it, and no use is (MEASURED on M4 Pro,
    docs/apple-gpu.md 4.6: exp(a * 0.3f), exp(a) * exp(b), sqrt(x) * sqrt(x) and b / sqrt(a) are
    rewritten under fast math). Lean's `MathTab.exactAt` is the same rule."""
    a = ins.args[0]
    if not isinstance(a, Local) or folds(C, a):
        return False
    x = C.defs.get(a.name, (None,))[0]
    for _ in range(8):
        if x is None or x.op != "fneg" or not isinstance(x.args[0], Local):
            break
        x = C.defs.get(x.args[0].name, (None,))[0]
    if _math_call(C, x) or (nm in ("exp", "exp10", "fast_exp", "fast_exp10") and _mul_tree(C, a)):
        return False
    if nm in ("fast_sqrt", "fast_rsqrt") and narrow_operand(C, a):
        return False        # as for precise sqrt of a converted half (docs/apple-gpu.md 4.1)
    return not _rewritable_use(C, ins.res)


def _air_float(C, ins, fam, parts, d, kind):
    from . import mathtab
    g = mathtab.model(fam, kind, C.M.ftz) if len(ins.args) == 1 else None
    if g is not None:
        f = make_pure(C, ins, d, g, 1)
        return f if _tab_exact(C, ins, fam) else approx(f, d)
    f = _air_float_impl(C, ins, fam, parts, d, kind)
    if f is None:
        return None
    nm = fam.removeprefix("fast_").removeprefix("precise_")
    exact = exact_air_float(fam, kind)
    if exact and nm in ("sqrt", "rsqrt") and kind == "float" and narrow_operand(C, ins.args[0]):
        exact = False           # sqrt(float(h)): 27.6% of halfs 1 ulp off, rsqrt 4.0%
    if nm in ("fmin", "fmax", "clamp"):
        f = _saturate_nest(C, ins, d, kind, f)
    return f if exact else approx(f, d)


def _frexp(C, ins, d, kind):
    """air.frexp.f*(x, i32* e) (scalar or vector): x = m * 2**e with 0.5 <= |m| < 1, the exponent
    stored through e. Exact for zero and normal inputs. Infinity / NaN (exponent unspecified) and
    denormals (may be flushed on the GPU) get an approximate shadow on both results."""
    from air_ref.ast import IntType, VecType
    M = C.M
    x, p = C.reg(ins.args[0]), C.reg(ins.args[1])
    rt = _ty(C, ins.ty)
    is_vec = isinstance(rt, VecType)
    ecodec = M.codec(VecType(rt.n, IntType(32)) if is_vec else IntType(32))
    line = ins.line
    tiny = {"float": 2.0 ** -126, "half": 2.0 ** -14}.get(kind, 0.0)

    def _one(v):
        if v != v or v in (math.inf, -math.inf):
            return v, 0, False
        mv, ev = math.frexp(v)
        return mv, ev & 0xFFFFFFFF, (v == 0.0 or abs(v) >= tiny)

    def f(fr):
        v, s = fr.R[x], fr.S[x]
        if is_vec:
            triples = [_one(el) for el in v]
            mv = tuple(t[0] for t in triples)
            ev = tuple(t[1] for t in triples)
            ok = all(t[2] for t in triples)
        else:
            mv, ev, ok = _one(v)
        sh = s if ok else approx_shadow(s)
        M.store_slow(fr, fr.R[p], fr.S[p], ecodec, ev, sh, ecodec.size, line)
        fr.R[d] = mv
        fr.S[d] = sh
    return f


def _nextafter(kind):
    """nextafter(x, y) on the bit pattern, never flushed (MEASURED on M4 for fp32 and half,
    safe and fast math, all pairs of edge values, tests/sem/test_sem_hw.py): a NaN y is returned
    as it is, then a NaN x; x == y (+0 == -0) returns y; from a zero the step is the smallest
    denormal with the sign of y."""
    bits, from_bits = FLOAT_TO_BITS[kind], FLOAT_FROM_BITS[kind]
    sign = 1 << (31 if kind == "float" else 15)

    def g(x, y):
        if y != y:
            return y
        if x != x:
            return x
        if x == y:
            return y
        b = bits(x)
        if x == 0.0:
            return from_bits((bits(y) & sign) | 1)
        return from_bits(b + 1 if (x < y) == (x > 0.0) else b - 1)
    return g


def _fmod(C, kind):
    """fmod as the GPU computes it (MEASURED, tests/sem/test_sem_intrinsics_hw.py): fp32 flushes
    denormals except that a denormal x with a normal or infinite y is returned as it is; a
    half result that is zero is +0 unless x is a zero."""
    g = _float_wrap(C, kind, fp.MATH2["fmod"], 2)
    if kind == "half":
        def h(x, y):
            r = g(x, y)
            return r if r or x == 0.0 else 0.0
        return h
    if kind == "float" and C.M.ftz:
        def h(x, y):
            if x != 0.0 and -fp.FLT_MIN < x < fp.FLT_MIN and abs(y) >= fp.FLT_MIN:
                return x
            return g(x, y)
        return h
    return g


def _ldexp(C, kind):
    """ldexp(x, e) (MEASURED, tests/sem/test_sem_intrinsics_hw.py): fp32 flushes a denormal x and
    every result below FLT_MIN before rounding (an exponent step, no rounding up into the normal
    range), and returns a NaN x as it is (payload and sign kept); half keeps denormals and
    returns the canonical NaN."""
    rnd = fp.ROUND[kind]
    if kind != "float" or not C.M.ftz:
        return lambda x, e: rnd(fp._ldexp(x, sext(e, 32)))

    def g(x, e):
        if x != x:
            return x
        return rnd(fp.ftz32(fp._ldexp(fp.ftz32(x), sext(e, 32))))
    return g


def _sincos(C, ins, d, kind):
    """air.sincos(x, T* c) (scalar or vector): returns sin(x) and stores cos(x) through c
    (a checked store); both are the accuracy model of sin and cos (APPROX)."""
    M = C.M
    x, p = C.reg(ins.args[0]), C.reg(ins.args[1])
    rt = _ty(C, ins.ty)
    is_vec = isinstance(rt, VecType)
    codec = M.codec(rt)
    sin, cos = (_float_wrap(C, kind, fp.MATH1[n], 1) for n in ("sin", "cos"))
    line = ins.line

    def f(fr):
        v, sh = fr.R[x], approx_shadow(fr.S[x])
        cv = tuple(cos(el) for el in v) if is_vec else cos(v)
        sv = tuple(sin(el) for el in v) if is_vec else sin(v)
        M.store_slow(fr, fr.R[p], fr.S[p], codec, cv, sh, codec.size, line)
        fr.R[d] = sv
        fr.S[d] = sh
    return f


def _air_float_impl(C, ins, fam, parts, d, kind):
    nm = fam
    for pre in ("fast_", "precise_"):
        if nm.startswith(pre):
            nm = nm[len(pre):]
    if nm in ("fmax", "fmin") and len(ins.args) == 2:
        return _folded_ties(C, ins, d, kind, make_pure(C, ins, d, _hw_minmax(C, ins, kind, nm == "fmax"), 2))
    if nm == "fabs" and len(ins.args) == 1:
        return make_pure(C, ins, d, _hw_signbit_op("fabs", kind), 1)
    if nm == "copysign" and len(ins.args) == 2:
        return _copysign(C, ins, d, kind)
    if nm == "round" and len(ins.args) == 1:
        g = _float_wrap(C, kind, fp.MATH1["round"], 1)
        # MEASURED (fp32, half): a NaN is returned as it is, payload and sign kept
        return make_pure(C, ins, d, lambda x: x if x != x else g(x), 1)
    if nm == "fmod" and len(ins.args) == 2:
        return make_pure(C, ins, d, _fmod(C, kind), 2)
    if nm == "fract" and len(ins.args) == 1:
        g = _float_wrap(C, kind, fp.fract(kind), 1)
        if kind == "double":
            return approx(make_pure(C, ins, d, g, 1), d)
        if kind == "half":
            x = C.reg(ins.args[0])
            def f_fract_h(fr):
                v = fr.R[x]
                fr.R[d] = g(v)
                fr.S[d] = approx_shadow(fr.S[x]) if (v != v or math.isinf(v)) else fr.S[x]
            return f_fract_h
        return make_pure(C, ins, d, g, 1)
    if nm in fp.MATH1 and len(ins.args) == 1:
        return make_pure(C, ins, d, _float_wrap(C, kind, fp.MATH1[nm], 1), 1)
    if nm in fp.MATH2 and len(ins.args) == 2:
        return make_pure(C, ins, d, _float_wrap(C, kind, fp.MATH2[nm], 2), 2)
    if nm == "fma":
        return _fma(C, ins, d, kind)
    if nm == "nextafter" and kind in ("float", "half"):
        return make_pure(C, ins, d, _nextafter(kind), 2)
    if nm == "sincos" and len(ins.args) == 2:
        return _sincos(C, ins, d, kind)
    if nm == "divide":
        if C.M.ftz and kind == "float":     # as fdiv: flushed on the exact value
            z = fp.ftz32
            return make_pure(C, ins, d, lambda x, y: fp.rz32(fp.fdiv64(z(x), z(y))), 2)
        return make_pure(C, ins, d, _float_wrap(C, kind, fp.fdiv64, 2), 2)
    if nm == "ldexp":
        return make_pure(C, ins, d, _ldexp(C, kind), 2)
    if nm == "frexp" and len(ins.args) == 2:
        return _frexp(C, ins, d, kind)
    if nm in ("fmax3", "fmin3"):
        g = _hw_minmax2(C, kind, nm == "fmax3")
        return make_pure(C, ins, d, lambda a, b, c: g(g(a, b), c), 3)
    if nm == "fmedian3":
        # MEASURED on all 1000 triples over {+-1, +-0, +-denormals, 2.5, NaN}, fp32 and half
        # (docs/apple-gpu.md 4.4): fmin(fmax(x, y), fmax(fmin(x, y), z)) where the inner
        # fmax/fmin return the second operand on a tie and the outer ones the first. The
        # result is never flushed. As for fmin/fmax, the back end moves a constant first
        # operand to the second position. fp32 fmedian3(NaN, NaN, z) depends on the back end
        # (NaN as a stand-alone instruction, z next to other min/max of the same operands).
        mx2, mn2 = _hw_minmax2(C, kind, True), _hw_minmax2(C, kind, False)
        mx1, mn1 = _hw_minmax2(C, kind, True, tie_first=True), \
            _hw_minmax2(C, kind, False, tie_first=True)
        swap = not isinstance(ins.args[0], Local) and isinstance(ins.args[1], Local)

        def med(a, b, c):
            if swap:
                a, b = b, a
            return mn1(mx2(a, b), mx1(mn2(a, b), c))
        return make_pure(C, ins, d, med, 3)
    if nm == "saturate" or (nm == "clamp" and _is_saturate_clamp(C, ins, kind)):
        # MEASURED: NaN -> +0, fp32 denormals flushed, anything <= 0 (incl. -0) -> +0.
        # clamp(x, -0.0 or 0.0, 1.0) with constant bounds is compiled to the same saturate
        # (its results differ from fmin(fmax(x, -0.0), 1.0) on -0 and denormals)
        z = fp.ftz32 if (C.M.ftz and kind == "float") else (lambda v: v)
        sat = (lambda x: (0.0 if (x != x or z(x) <= 0.0) else min(z(x), 1.0)))
        if nm == "clamp":
            return make_pure(C, ins, d, lambda x, a, b: sat(x), 3)
        return make_pure(C, ins, d, sat, 1)
    if nm == "clamp":
        mx, mn = _hw_minmax2(C, kind, True), _hw_minmax2(C, kind, False)
        return _folded_ties(C, ins, d, kind, make_pure(C, ins, d, lambda x, a, b: mn(mx(x, a), b), 3), 3)
    if nm == "mix":
        if kind == "double":
            return approx(make_pure(C, ins, d, _float_wrap(C, kind, lambda x, y, a: x + (y - x) * a, 3), 3), d)
        rnd = fp.ROUND[kind]
        fz = C.M.ftz and kind in ("float", "bfloat")
        z = fp.ftz32
        r = fp.rz32 if (fz and kind == "float") else rnd
        def _mix(x, y, a):
            if fz:
                x, y, a = z(x), z(y), z(a)
            t = fp.fma_round(-a, x, x, r)
            return fp.fma_round(a, y, t, r)
        return make_pure(C, ins, d, _mix, 3)
    if nm == "step":
        return make_pure(C, ins, d, _float_wrap(C, kind, lambda e, x: 0.0 if x < e else 1.0,
                                                2), 2)
    return None


def _dot(C, ins, d):
    a, b = C.reg(ins.args[0]), C.reg(ins.args[1])
    kind = _ty(C, ins.ty).kind
    rnd = fp.ROUND[kind]
    fz = C.M.ftz and kind == "float"
    z = fp.ftz32

    def f(fr):
        R, S = fr.R, fr.S
        x, y = R[a], R[b]
        if fz:              # every step flushes (MEASURED: a denormal x[0] * y[0] is dropped)
            x = [z(v) for v in x]
            y = [z(v) for v in y]
            acc = fp.rz32(x[0] * y[0])        # flushed on the exact value
            for i in range(1, len(x)):
                acc = fp.fma_round(x[i], y[i], acc, fp.rz32)
        else:
            acc = rnd(x[0] * y[0])
            for i in range(1, len(x)):
                acc = fp.fma_round(x[i], y[i], acc, rnd)
        R[d] = acc
        S[d] = _comb_all([S[a], S[b]])
    return f


# =========================================================================== conversions

def _parse_conv_type(tok):
    # 'f32', 'f16', 'bf16', 'i32', 'v4f32', 'v2i16' ...
    n = None
    if tok.startswith("v"):
        i = 1
        while tok[i].isdigit():
            i += 1
        n = int(tok[1:i])
        tok = tok[i:]
    return n, tok


def _convert(C, ins, name, parts, d):
    # air.convert[.sat].<dk>.<dt>.<sk>.<st>
    p = parts[2:]
    sat = False
    if p and p[0] == "sat":
        sat = True
        p = p[1:]
    if len(p) != 4:
        return None
    dk, dt, sk, st = p
    _, dt = _parse_conv_type(dt)
    _, st = _parse_conv_type(st)
    M = C.M
    ftz = M.ftz
    kinds = {"f32": "float", "f16": "half", "bf16": "bfloat", "f64": "double"}

    def bits(t):
        return int(t[1:])
    if dk == "f":
        rnd = fp.ROUND[kinds[dt]]
        fzo = ftz and kinds[dt] == "float"
        if sk == "f":
            fzi = ftz and kinds[st] == "float"

            def g(x):
                if fzi:
                    x = fp.ftz32(x)
                r = rnd(x)
                return fp.ftz32(r) if fzo else r
        elif sk in ("s", "u"):
            w = bits(st)
            signed = sk == "s"
            k = kinds[dt]

            if signed and w == 64 and k == "half":
                def g(x):
                    return fp.s64_to_half(sext(x, 64))
                return approx_when(make_pure(C, ins, d, g, 1), d, C.reg(ins.args[0]),
                                   lambda x: fp.s64_half_inf(sext(x, 64)))

            def g(x):
                r = fp.int_to_float(sext(x, w) if signed else x, k)
                return fp.ftz32(r) if fzo else r
        else:
            return None
        return make_pure(C, ins, d, g, 1)
    if dk in ("s", "u") and sk == "f":
        w = bits(dt)
        fzi = ftz and kinds[st] == "float"
        if w == 1:
            # conversion to bool: x != 0 (NaN -> true, as C++ bool(float))
            if fzi:
                return make_pure(C, ins, d, lambda x: 0 if fp.ftz32(x) == 0.0 else 1, 1)
            return make_pure(C, ins, d, lambda x: 0 if x == 0.0 else 1, 1)
        signed = dk == "s"

        def g(x):
            if fzi:
                x = fp.ftz32(x)
            return fp.air_float_to_int(x, w, signed)
        return make_pure(C, ins, d, g, 1)
    if dk in ("s", "u") and sk in ("s", "u"):
        w2 = bits(dt)
        w1 = bits(st)
        m = (1 << w2) - 1
        ssrc = sk == "s"
        sdst = dk == "s"

        def g(x):
            v = sext(x, w1) if ssrc else x
            if sat:
                lo, hi = ((-(1 << (w2 - 1)), (1 << (w2 - 1)) - 1) if sdst else (0, m))
                v = lo if v < lo else hi if v > hi else v
            return v & m
        return make_pure(C, ins, d, g, 1)
    return None


# =========================================================================== atomics

_RMW = {
    "add": lambda o, v, w, s, f: (o + v) if not f else None,
    "sub": lambda o, v, w, s, f: (o - v) if not f else None,
    "and": lambda o, v, w, s, f: o & v,
    "or": lambda o, v, w, s, f: o | v,
    "xor": lambda o, v, w, s, f: o ^ v,
    "xchg": lambda o, v, w, s, f: v,
    "min": lambda o, v, w, s, f: (o if (sext(o, w) <= sext(v, w) if s else o <= v) else v),
    "max": lambda o, v, w, s, f: (o if (sext(o, w) >= sext(v, w) if s else o >= v) else v),
}


def _float_add(kind, sub):
    """A float atomic add (sub): the fp32 add with FTZ, denormal operands and results flushed
    (sign kept), in either math mode (MEASURED on device atomics, docs/apple-gpu.md section 5;
    threadgroup and `atomicrmw` atomics are taken to use the same unit). Other formats: RNE."""
    rnd = fp.ROUND[kind]
    if kind != "float":
        return (lambda o, v: rnd(o - v)) if sub else (lambda o, v: rnd(o + v))
    z = fp.ftz32

    def g(o, v):
        return z(rnd(z(o) - z(v) if sub else z(o) + z(v)))
    return g


def _cint(v):
    x = getattr(v, "value", None)
    return x if isinstance(x, int) else None


# unknown ordering arguments: assume acq_rel at the weak ("maybe") level only, so that a pair
# it orders is reported as SUSPECT and never DEFINITE (machine.py, happens-before)
_SEM_UNKNOWN = (4, 1, 0, True)


def _atomic_sem(ins, i_order, i_scope, i_flags):
    """(memory order, scope, mem_flags, from_llvm) of an air.atomic.* call. AIR layout (Metal
    3.x and 4.x): load(p, order, scope, flags, volatile), store/rmw(p, v, order, scope, flags,
    volatile), cmpxchg(p, expected*, desired, order_ok, order_fail, scope, flags, volatile)."""
    try:
        o, sc, fl = (_cint(ins.args[i]) for i in (i_order, i_scope, i_flags))
    except IndexError:
        return _SEM_UNKNOWN
    if o is None or sc is None or fl is None:
        return _SEM_UNKNOWN
    return (o, sc, fl, False)


_LLVM_ORD = {"unordered": 0, "monotonic": 0, "acquire": 2, "release": 3, "acq_rel": 4,
             "seq_cst": 5}


def _llvm_sem(ins):
    """LLVM IR atomics / fences: ordering from the instruction, scope and covered memory are
    not Metal's: at most the weak level."""
    o = ins.extra.get("ordering")
    if isinstance(o, tuple):
        o = o[0]
    return (_LLVM_ORD.get(o, 4), 3, 3, True)


def _air_atomic(C, ins, name, parts, d):
    M = C.M
    line = ins.line
    if parts[2] == "fence":
        # air.atomic.fence(mem_flags, order, scope)
        fl, o, sc = (_cint(a) for a in (list(ins.args) + [None] * 3)[:3])
        llvm = fl is None or o is None or sc is None
        if llvm:
            fl, o, sc = 0, 4, 1

        def f(fr):
            M.sync_fence(fr.th, fl, o, sc, llvm)
        return f
    # air.atomic.<global|local>.<op>[.weak|.strong][.s|.u].<ty>
    op = parts[3]
    signed = "s" in parts[4:-1]
    ptr_ty = _ty(C, ins.args[0].ty)
    vt = _ty(C, ptr_ty.pointee)
    codec = M.codec(vt)
    is_vec = isinstance(vt, VecType)
    et = vt.elem if is_vec else vt
    isf = isinstance(et, FloatType)
    w = et.bits
    m = (1 << w) - 1
    pr = C.reg(ins.args[0])
    if op == "load":
        sem = _atomic_sem(ins, 1, 2, 3)

        def f(fr):
            v, s = M.atomic_access(fr, fr.R[pr], fr.S[pr], codec, line, None, sem=sem)
            fr.R[d] = v
            fr.S[d] = s
            if fr.th.wait is not None:
                return YIELD
        return f
    if op == "store":
        vr = C.reg(ins.args[1])
        sem = _atomic_sem(ins, 2, 3, 4)

        def f(fr):
            M.atomic_access(fr, fr.R[pr], fr.S[pr], codec, line,
                            lambda old: (fr.R[vr], fr.S[vr]), store_only=True, sem=sem)
        return f
    if op == "cmpxchg":
        er = C.reg(ins.args[1])
        vr = C.reg(ins.args[2])
        ecodec = M.codec(vt)
        sem = _atomic_sem(ins, 3, 5, 6)
        to_bits = FLOAT_TO_BITS[vt.kind] if isf else None

        def f(fr):
            exp_v, exp_s = M.load_slow(fr, fr.R[er], fr.S[er], ecodec, 1, line)
            exp_k = to_bits(exp_v) if to_bits is not None else exp_v
            res = []

            def upd(old):
                res.append(old)
                old_k = to_bits(old) if to_bits is not None else old
                if old_k == exp_k:
                    return fr.R[vr], comb(fr.S[vr], exp_s)
                return None
            v, s = M.atomic_access(fr, fr.R[pr], fr.S[pr], codec, line, upd, sem=sem,
                                   cmp_sh=exp_s)
            v_k = to_bits(v) if to_bits is not None else v
            if v_k != exp_k:
                M.store_slow(fr, fr.R[er], fr.S[er], ecodec, v, s, 1, line)
            fr.R[d] = v
            fr.S[d] = s
            if fr.th.wait is not None:
                return YIELD
        return f
    fn = _RMW.get(op)
    if fn is None:
        return None
    vr = C.reg(ins.args[1])
    sem = _atomic_sem(ins, 2, 3, 4)
    add32 = op == "add" and not isf and w == 32 and parts[2] == "global"
    fadd = _float_add(et.kind, op == "sub") if isf and op in ("add", "sub") else None

    def f(fr):
        val = fr.R[vr]
        sval = fr.S[vr]

        def _upd_one(old_v, new_v):
            if isf:
                if op in ("add", "sub"):
                    return fadd(old_v, new_v)
                if op == "xchg":
                    return new_v
                if op in ("min", "max"):
                    return (fp._fmin if op == "min" else fp._fmax)(old_v, new_v)
                M.stop_unsupported(f"float atomic {op}")
            return fn(old_v, new_v, w, signed, False) & m

        def upd(old):
            if is_vec:
                return tuple(_upd_one(o, v) for o, v in zip(old, val, strict=True)), sval
            return _upd_one(old, val), sval
        v, s = M.atomic_access(fr, fr.R[pr], fr.S[pr], codec, line, upd, sem=sem)
        if d >= 0:
            fr.R[d] = v
            fr.S[d] = s
        if add32:
            M.note_add32(fr.th, fr.R[pr], line)
        if fr.th.wait is not None:
            return YIELD
    return f


def _coherent(C, ins, fam, d):
    M = C.M
    line = ins.line
    if fam == "load":
        pr = C.reg(ins.args[0])
        codec = M.codec(_ty(C, ins.ty))

        def f(fr):
            fr.R[d], fr.S[d] = M.atomic_access(fr, fr.R[pr], fr.S[pr], codec, line, None)
            if fr.th.wait is not None:
                return YIELD
        return f
    vr, pr = C.reg(ins.args[0]), C.reg(ins.args[1])
    codec = M.codec(_ty(C, ins.args[0].ty))

    def f(fr):
        M.atomic_access(fr, fr.R[pr], fr.S[pr], codec, line,
                        lambda old: (fr.R[vr], fr.S[vr]), store_only=True)
    return f


def make_llvm_atomicrmw(C, ins):
    M = C.M
    line = ins.line
    op = ins.extra.get("op")
    pr, vr = C.reg(ins.args[0]), C.reg(ins.args[1])
    vt = _ty(C, ins.args[1].ty)
    codec = M.codec(vt)
    d = C.dst(ins)
    w = vt.bits
    m = (1 << w) - 1
    table = {"add": "add", "sub": "sub", "and": "and", "or": "or", "xor": "xor",
             "xchg": "xchg", "max": "max", "min": "min", "umax": "max", "umin": "min"}
    if op in ("fadd", "fsub"):
        g = _float_add(vt.kind, op == "fsub")
    elif op in ("fmin", "fmax"):
        g = fp._fmin if op == "fmin" else fp._fmax
    elif op == "xchg" and isinstance(vt, FloatType):
        g = lambda o, v: v
    elif op in table:
        base = _RMW[table[op]]
        sgn = op in ("max", "min")
        g = lambda o, v: base(o, v, w, sgn, False) & m
    else:
        raise Unsupported(f"atomicrmw {op}")

    sem = _llvm_sem(ins)

    def f(fr):
        val, sval = fr.R[vr], fr.S[vr]
        fr.R[d], fr.S[d] = M.atomic_access(fr, fr.R[pr], fr.S[pr], codec, line,
                                           lambda old: (g(old, val), sval), sem=sem)
        if fr.th.wait is not None:
            return YIELD
    return f


def make_llvm_cmpxchg(C, ins):
    M = C.M
    line = ins.line
    pr, cr, nr = (C.reg(a) for a in ins.args[:3])
    vt = _ty(C, ins.args[1].ty)
    codec = M.codec(vt)
    d = C.dst(ins)
    sem = _llvm_sem(ins)

    to_bits = FLOAT_TO_BITS[vt.kind] if isinstance(vt, FloatType) else None

    def f(fr):
        cmpv = fr.R[cr]
        cmpk = to_bits(cmpv) if to_bits is not None else cmpv
        ok = []

        def upd(old):
            oldk = to_bits(old) if to_bits is not None else old
            if oldk == cmpk:
                ok.append(1)
                return fr.R[nr], fr.S[nr]
            return None
        v, s = M.atomic_access(fr, fr.R[pr], fr.S[pr], codec, line, upd, sem=sem,
                               cmp_sh=fr.S[cr])
        fr.R[d] = (v, 1 if ok else 0)
        fr.S[d] = s
        if fr.th.wait is not None:
            return YIELD
    return f


# =========================================================================== sync points

def _site(C, ins):
    return (C.fn.name, ins.line)


def _barrier(C, ins):
    flags_v = ins.args[0]
    flags = getattr(flags_v, "value", 3)
    if not hasattr(flags_v, "value"):
        flags = 3
    site = _site(C, ins)
    line = ins.line

    def f(fr):
        th = fr.th
        blk = fr.blk
        th.wait = ("bar", site, (blk.fn.rpo.get(blk, 0), line), th.pt, line, flags)
        return YIELD
    return f


def _collective(C, ins, d, impl, kind):
    regs = [C.reg(a) for a in ins.args]
    site = _site(C, ins)
    line = ins.line

    def f(fr):
        th = fr.th
        blk = fr.blk
        R, S = fr.R, fr.S
        th.wait = (kind, site, (blk.fn.rpo.get(blk, 0), line), th.pt, line, impl,
                   [R[r] for r in regs], [S[r] for r in regs], d, fr)
        return YIELD
    return f


def fire_collective(M, tgs, lanes_):
    w0 = lanes_[0].wait
    impl = w0[5]
    outs = impl(M, tgs, lanes_)
    if outs is None:
        return
    for th, (v, s) in zip(lanes_, outs):
        w = th.wait
        dd, fr = w[8], w[9]
        if dd >= 0:
            fr.R[dd] = v
            fr.S[dd] = taint_shadow(s) if th.pt else s


def _coll_noop(M, tgs, lanes_):
    return None


def _inactive(line, th, what):
    return Bad("inactive", line, False,
               f"{what} reads from an inactive SIMD lane", th.wit)


@functools.cache
def _sklansky_steps(n):
    """Per distance k = 1, 2, 4, ...: (lane, source lane) of the lanes that combine."""
    out = []
    k = 1
    while k < n:
        out.append(tuple((i, (i // (2 * k)) * 2 * k + k - 1) for i in range(n) if (i // k) & 1))
        k *= 2
    return out


def _sklansky(g, slots):
    """Inclusive Sklansky (divide-and-conquer) scan: at distance k, every lane in the upper
    half of a block of 2k lanes combines the last lane of the lower half with its own value.
    A source lane is in a lower half, which that step does not change: updates in place."""
    v = list(slots)
    for step in _sklansky_steps(len(v)):
        for i, j in step:
            v[i] = g(v[j], v[i])
    return v


def _flushed_op(rnd, mul):
    """(a, b) -> rnd(ftz32(ftz32(a) * ftz32(b))), or with +: fp.ftz32 inlined (a SIMD sum
    calls it 160 times); the result is flushed on its binary64 value, before rounding
    (fp.rz32). Flushing a zero to a zero of its sign changes nothing."""
    lo, cs = fp.FLT_MIN, math.copysign

    def g(a, b):
        if -lo < a < lo:
            a = cs(0.0, a)
        if -lo < b < lo:
            b = cs(0.0, b)
        r = a * b if mul else a + b
        return cs(0.0, r) if -lo < r < lo else rnd(r)
    return g


def _float_prefix(g, idn, mode, width, group_of, vec, flush=lambda v: v):
    """Float simd/quad prefix sums as the GPU computes them (MEASURED bit-exact on M4 Pro,
    fp32 and half, docs/apple-gpu.md 4.9): exclusive[i] is lane i-1 of a Sklansky inclusive
    scan (exclusive[0] = the identity -0.0), inclusive[i] = exclusive[i] + x[i]. Inactive lanes
    contribute the identity. With FTZ every result is flushed (an exclusive result that is a
    lane's raw input is still flushed on the GPU)."""
    def scan(vals):
        sk = _sklansky(g, vals)
        excl = [idn] + [flush(v) for v in sk[:-1]]
        if mode == "exclusive":
            return excl
        return [g(e, x) for e, x in zip(excl, vals)]

    def impl(M, tgs, ls):
        groups = {}
        for t in ls:
            groups.setdefault(group_of(t), []).append(t)
        res = {}
        for gb, gl in groups.items():
            gl = sorted(gl, key=lambda t: t.lane)
            if vec:
                n = len(gl[0].wait[6][0])
                cols = []
                for k in range(n):
                    slots = [idn] * width
                    for t in gl:
                        slots[t.lane - gb] = t.wait[6][0][k]
                    cols.append(scan(slots))
                outs = {t: tuple(cols[k][t.lane - gb] for k in range(n)) for t in gl}
            else:
                slots = [idn] * width
                for t in gl:
                    slots[t.lane - gb] = t.wait[6][0]
                sc = scan(slots)
                outs = {t: sc[t.lane - gb] for t in gl}
            acc_sh = 0
            for t in gl:
                s = t.wait[7][0]
                excl_sh = acc_sh      # exclusive result: lanes below this one only
                acc_sh = comb(acc_sh, summarize(s) if s.__class__ is tuple else s)
                res[t] = (outs[t], acc_sh if mode == "inclusive" else excl_sh)
        return [res[t] for t in ls]
    return impl


def _collective_impl(C, ins, name, parts):
    fam = parts[1]
    grp, op = fam.split("_", 1)
    quad = grp == "quad"
    rest = parts[2:]
    signed = bool(rest) and rest[0] == "s"
    rty = _ty(C, ins.ty) if ins.ty is not None else None
    et = _scalar_elem(C, ins.ty) if rty is not None and not _is_void(ins.ty) else None
    line = ins.line
    M = C.M
    width = 4 if quad else SIMD

    def group_of(th):
        return (th.lane // 4) * 4 if quad else 0

    # ---------------------------------------------------------------- reductions
    red = {"sum", "product", "min", "max", "and", "or", "xor"}
    if op in red or op.startswith("prefix_"):
        if et is None:
            return None
        isf = isinstance(et, FloatType)
        vec = isinstance(rty, VecType)
        if isf:
            rnd = fp.ROUND[et.kind]
            fz = M.ftz and et.kind in ("float", "bfloat")
            z = fp.ftz32
            ident = {"sum": -0.0, "product": 1.0, "min": fp.NAN, "max": fp.NAN}
            if fz:
                bop = {"sum": _flushed_op(rnd, False), "product": _flushed_op(rnd, True)}
            else:
                bop = {"sum": lambda a, b: rnd(a + b), "product": lambda a, b: rnd(a * b)}
            # min / max (MEASURED, docs/apple-gpu.md 4.4): NaN lanes lose, fp32 compares
            # flush denormals, the result is a lane's operand unchanged, and among equal
            # candidates (+0 / -0, flushed denormals) the lowest lane wins
            key = z if fz else (lambda v: v)

            def _lin(gt):
                def red(vals):
                    best = None
                    for v in vals:
                        if v != v:
                            continue
                        if best is None or gt(key(v), key(best)):
                            best = v
                    return fp.NAN if best is None else best
                return red
            lin = {"max": _lin(lambda a, b: a > b), "min": _lin(lambda a, b: a < b)}
            bop["min"] = lambda a, b: lin["min"]((a, b))
            bop["max"] = lambda a, b: lin["max"]((a, b))
        else:
            w = et.bits
            m = (1 << w) - 1
            ident = {"sum": 0, "product": 1, "and": m, "or": 0, "xor": 0,
                     "min": ((1 << (w - 1)) - 1) if signed else m,
                     "max": (1 << (w - 1)) if signed else 0}
            sv = (lambda x: sext(x, w)) if signed else (lambda x: x)
            bop = {"sum": lambda a, b: (a + b) & m, "product": lambda a, b: (a * b) & m,
                   "and": lambda a, b: a & b, "or": lambda a, b: a | b,
                   "xor": lambda a, b: a ^ b,
                   "min": lambda a, b: a if sv(a) <= sv(b) else b,
                   "max": lambda a, b: a if sv(a) >= sv(b) else b}
        if op.startswith("prefix_"):
            _, mode, rop = op.split("_", 2)
            if rop not in bop:
                return None
            g = bop[rop]
            idn = ident[rop]
            if isf:
                return _float_prefix(g, idn, mode, width, group_of, vec,
                                     flush=fp.ftz32 if fz else (lambda v: v))

            def impl(M, tgs, ls):
                groups = {}
                for t in ls:
                    groups.setdefault(group_of(t), []).append(t)
                res = {}
                for gl in groups.values():
                    accs = None
                    acc_sh = 0
                    for t in gl:
                        v = t.wait[6][0]
                        s = t.wait[7][0]
                        if vec:
                            if accs is None:
                                accs = [idn] * len(v)
                            excl = tuple(accs)
                            accs = [g(a, b) for a, b in zip(accs, v)]
                            incl = tuple(accs)
                        else:
                            if accs is None:
                                accs = idn
                            excl = accs
                            accs = g(accs, v)
                            incl = accs
                        excl_sh = acc_sh      # exclusive result: lanes below this one only
                        acc_sh = comb(acc_sh, summarize(s) if s.__class__ is tuple else s)
                        res[t] = (incl, acc_sh) if mode == "inclusive" else (excl, excl_sh)
                return [res[t] for t in ls]
            return impl
        g = bop.get(op)
        if g is None:
            return None
        idn = ident[op]

        if isf and op in ("min", "max"):
            red_ = lin[op]

            def reduce_vals(vals):
                return red_(vals)
        else:
            def reduce_vals(vals):
                # butterfly over the full width, distances 1, 2, 4, 8, 16 (MEASURED bit-exact
                # for float simd_sum / simd_product / quad_sum; inactive lanes contribute the
                # identity)
                slots = vals
                off = 1
                while off < width:
                    slots = [g(slots[i], slots[i ^ off]) for i in range(width)]
                    off *= 2
                return slots[0]

        def impl(M, tgs, ls):
            groups = {}
            for t in ls:
                groups.setdefault(group_of(t), []).append(t)
            res = {}
            for gb, gl in groups.items():
                sh = _comb_all([t.wait[7][0] for t in gl])
                if vec:
                    n = len(gl[0].wait[6][0])
                    r = []
                    for k in range(n):
                        slots = [idn] * width
                        for t in gl:
                            slots[t.lane - gb] = t.wait[6][0][k]
                        r.append(reduce_vals(slots))
                    r = tuple(r)
                else:
                    slots = [idn] * width
                    for t in gl:
                        slots[t.lane - gb] = t.wait[6][0]
                    r = reduce_vals(slots)
                for t in gl:
                    res[t] = (r, sh)
            return [res[t] for t in ls]
        return impl
    # ---------------------------------------------------------------- votes
    if op in ("any", "all"):
        def impl(M, tgs, ls):
            groups = {}
            for t in ls:
                groups.setdefault(group_of(t), []).append(t)
            res = {}
            for gl in groups.values():
                vals = [t.wait[6][0] for t in gl]
                r = (1 if any(vals) else 0) if op == "any" else (1 if all(vals) else 0)
                sh = _comb_all([t.wait[7][0] for t in gl])
                for t in gl:
                    res[t] = (r, sh)
            return [res[t] for t in ls]
        return impl
    if op in ("ballot", "active_threads_mask"):
        def impl(M, tgs, ls):
            groups = {}
            for t in ls:
                groups.setdefault(group_of(t), []).append(t)
            res = {}
            for gb, gl in groups.items():
                bits = 0
                for t in gl:
                    if op == "active_threads_mask" or t.wait[6][0]:
                        bits |= 1 << (t.lane - gb)
                sh = _comb_all([t.wait[7][0] for t in gl]) if op == "ballot" else 0
                for t in gl:
                    res[t] = (bits, sh)
            return [res[t] for t in ls]
        return impl
    if op == "is_first":
        def impl(M, tgs, ls):
            first = {}
            for t in ls:
                g = group_of(t)
                if g not in first or t.lane < first[g]:
                    first[g] = t.lane
            return [(1 if t.lane == first[group_of(t)] else 0, 0) for t in ls]
        return impl
    # ---------------------------------------------------------------- data movement
    if op in ("shuffle", "broadcast", "shuffle_down", "shuffle_up", "shuffle_xor",
              "shuffle_rotate_down", "shuffle_rotate_up", "broadcast_first",
              "shuffle_and_fill_up", "shuffle_and_fill_down"):
        def src_of(t, w):
            """(source lane in group-relative index, use_filling, out_of_range_keep_own)"""
            j = t.lane - group_of(t)
            args = w[6]
            if op in ("shuffle", "broadcast"):
                return args[1], False, False
            if op == "shuffle_down":
                s = j + args[1]
                return (s, False, False) if s < width else (j, False, True)
            if op == "shuffle_up":
                s = j - args[1]
                return (s, False, False) if s >= 0 else (j, False, True)
            if op == "shuffle_xor":
                return j ^ args[1], False, False
            if op == "shuffle_rotate_down":
                return (j + args[1]) % width, False, False
            if op == "shuffle_rotate_up":
                return (j - args[1]) % width, False, False
            if op == "shuffle_and_fill_up":
                delta, mod = args[2], (args[3] if len(args) > 3 else width) or width
                base = (j // mod) * mod
                k = j - base
                if k >= delta:
                    return base + k - delta, False, False
                return base + k - delta + mod, True, False
            if op == "shuffle_and_fill_down":
                delta, mod = args[2], (args[3] if len(args) > 3 else width) or width
                base = (j // mod) * mod
                k = j - base
                if k + delta < mod:
                    return base + k + delta, False, False
                return base + k + delta - mod, True, False
            raise Unsupported(op)

        const_fill = op in ("shuffle_and_fill_up", "shuffle_and_fill_down") and \
            len(ins.args) > 1 and not isinstance(ins.args[1], Local)

        def impl(M, tgs, ls):
            by = {}
            for t in ls:
                by[(group_of(t), t.lane - group_of(t))] = t
            out = []
            first = {}
            for t in ls:
                g = group_of(t)
                if g not in first or t.lane < first[g]:
                    first[g] = t.lane - g
            for t in ls:
                w = t.wait
                g = group_of(t)
                if op == "broadcast_first":
                    src = by[(g, first[g])]
                    out.append((src.wait[6][0], src.wait[7][0]))
                    continue
                s_idx, fill, keep = src_of(t, w)
                ish = 0
                if op not in ("shuffle_and_fill_up", "shuffle_and_fill_down"):
                    ish = w[7][1]
                else:
                    ish = comb(w[7][2], w[7][3] if len(w[7]) > 3 else 0)
                if keep:
                    out.append((w[6][0], comb(w[7][0], ish) if ish else w[7][0]))
                    continue
                src = by.get((g, s_idx)) if 0 <= s_idx < width else None
                if src is None:
                    b = _inactive(line, t, f"{name}")
                    if is_tainted(ish) or t.pt or (fill and const_fill):
                        # a constant filling operand is the same in every lane; whether an
                        # inactive lane supplies it is not established (torch nonzero's
                        # fill_up scan over a partial simdgroup computes correct results)
                        b = b.tainted()
                    # a constant filling operand: its value (the one every lane holds), as on M4
                    v = w[6][1] if fill and const_fill else w[6][0]
                    if isinstance(rty, VecType):
                        out.append((v, tuple([b] * rty.n)))
                    else:
                        out.append((v, b))
                    continue
                k = 1 if fill else 0
                v = src.wait[6][k]
                s = src.wait[7][k]
                out.append((v, comb(s, ish) if ish else s))
            return out
        return impl
    return None


# =========================================================================== simdgroup_matrix

def _frag_coords(lane_):
    """(row, col) of the two elements a lane holds in an 8x8 simdgroup_matrix
    (layout used by MLX's steel BaseMMAFrag; elements (r, c) and (r, c+1))."""
    qid = lane_ // 4
    fm = (qid & 4) + ((lane_ // 2) % 4)
    fn = (qid & 2) * 2 + (lane_ % 2) * 2
    return fm, fn


#: per lane, the row-major index of the first of its two elements
_FRAG_AT = [r * 8 + c for r, c in map(_frag_coords, range(SIMD))]


def _simdgroup_matrix(C, ins, name, parts, d):
    M = C.M
    op = parts[1][len("simdgroup_matrix_8x8_"):]
    line = ins.line
    if op == "init_filled":
        a = C.reg(ins.args[0])
        n = _ty(C, ins.ty).n

        def f(fr):
            fr.R[d] = tuple([fr.R[a]] * n)
            s = fr.S[a]
            fr.S[d] = tuple([s] * n) if s else 0
        return f
    if op in ("init_diag", "init_diagonal"):
        a = C.reg(ins.args[0])
        n = _ty(C, ins.ty).n

        def f(fr):
            r, c = _frag_coords(fr.th.lane)
            v = fr.R[a]
            vals = [0.0] * n
            vals[0] = v if r == c else 0.0
            vals[1] = v if r == c + 1 else 0.0
            fr.R[d] = tuple(vals)
            fr.S[d] = fr.S[a]
        return f
    if op == "multiply_accumulate":
        # D[i][j] = fma chain over k ascending from C[i][j] (MEASURED, tests/sem/test_sem_gpu.py and
        # tests/sem/test_sem_intrinsics_hw.py): fp32 and bfloat results accumulate in fp32 with
        # denormals flushed (bfloat rounded once at the end), half results round every step
        rty = _ty(C, ins.ty)
        kind = _ty(C, rty.elem).kind
        half = kind == "half"
        ftz = M.ftz and not half
        n = rty.n

        def impl(M, tgs, ls):
            if len(ls) != SIMD:
                outs = []
                for t in ls:
                    b = _inactive(line, t, "simdgroup_matrix multiply_accumulate")
                    outs.append((t.wait[6][2], tuple([b] * n)))
                return outs
            A, B, Cm = [0.0] * 64, [0.0] * 64, [0.0] * 64
            sh = 0
            for t in ls:
                i = _FRAG_AT[t.lane]
                a, b, cc = t.wait[6]
                A[i], A[i + 1] = a[0], a[1]
                B[i], B[i + 1] = b[0], b[1]
                Cm[i], Cm[i + 1] = cc[0], cc[1]
                for s in t.wait[7]:
                    if s:
                        for x in (s[:2] if s.__class__ is tuple else (s, s)):
                            if x:
                                sh = comb(sh, summarize(x))
            D = tensorops.mma8(A, B, Cm, half, ftz)
            if kind == "bfloat":
                D = [fp.rbf16(v) for v in D]
            und = Bad("undef", line, False, "simdgroup_matrix lanes beyond thread_elements")
            vtail = (0.0,) * (n - 2)
            stail = (sh, sh) + (und,) * (n - 2)
            outs = []
            for t in ls:
                i = _FRAG_AT[t.lane]
                outs.append(((D[i], D[i + 1]) + vtail, stail))
            return outs
        return _collective(C, ins, d, impl, "coll")
    if op in ("load", "store"):
        # air.simdgroup_matrix_8x8_load(ptr, <2 x i64> extent, <2 x i64> stride,
        #                               <2 x i64> origin) -> each lane accesses its own two
        # elements (r, c), (r, c+1) at ptr + (c + o0) * stride0 + (r + o1) * stride1.
        # MEASURED (docs/apple-gpu.md 4.17): origin and stride are signed 64-bit values, and
        # the extent is ignored (no element is clipped).
        load = op == "load"
        if load:
            pr = C.reg(ins.args[0])
            rest = ins.args[1:]
            vt = _ty(C, ins.ty)
        else:
            vr = C.reg(ins.args[0])
            pr = C.reg(ins.args[1])
            rest = ins.args[2:]
            vt = _ty(C, ins.args[0].ty)
        et = _ty(C, vt.elem)
        codec = M.codec(et)
        esz = codec.size
        n = vt.n
        und = Bad("undef", line, False, "simdgroup_matrix lanes beyond thread_elements")
        # Two AIR forms exist:
        #   (ptr, <2 x i64> extent, <2 x i64> stride, <2 x i64> origin)          (MLX)
        #   (ptr, i64 elements_per_row, <2 x i64> origin, i1 transpose)          (PyTorch)
        # The second maps onto the first with stride (1, epr), or (epr, 1) with swapped origin
        # (origin[1], origin[0]) when transposed (MEASURED on M4 Pro: origin always indexes
        # non-transposed memory (x, y) while the 8x8 tile is transposed).
        epr_form = isinstance(rest[0].ty, IntType)
        if epr_form:
            eprr, orr, trr = (C.reg(a) for a in rest[:3])
            sr = eprr                       # the strides come from elements_per_row

            def strides(R):
                epr = sext(R[eprr], 64)
                org = R[orr]
                org = (sext(org[0], 64), sext(org[1], 64))
                tr = R[trr]
                if tr:
                    return (epr, 1), (org[1], org[0])
                return (1, epr), org
        else:
            sr, orr = C.reg(rest[1]), C.reg(rest[2])     # rest[0], the extent, is ignored

            def strides(R):
                s, o = R[sr], R[orr]
                return (sext(s[0], 64), sext(s[1], 64)), (sext(o[0], 64), sext(o[1], 64))

        def f(fr):
            R, S = fr.R, fr.S
            p = R[pr]
            st, org = strides(R)
            r, c = _frag_coords(fr.th.lane)
            ash = _comb_all([S[pr], S[orr], S[sr]])
            if load:
                vals = [0.0] * n
                shs = [und] * n
            else:
                v = R[vr]
                sv = S[vr]
            for k in range(2):
                addr = p + ((c + k + org[0]) * st[0] + (r + org[1]) * st[1]) * esz
                if load:
                    vals[k], shs[k] = M.load_slow(fr, addr, ash, codec, esz, line)
                else:
                    M.store_slow(fr, addr, ash, codec, v[k], lane(sv, k), esz, line)
            if load:
                R[d] = tuple(vals)
                S[d] = tuple(shs)
        return f
    return None
