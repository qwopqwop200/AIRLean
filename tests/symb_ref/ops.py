"""Instruction semantics of the symbolic executor (see engine.py for the model)."""
from __future__ import annotations

from air_ref.ast import FloatType, IntType, Local, PtrType, VecType
from sem_ref import fp
from sem_ref.compile import CONTRACT, inexact_reciprocal, rcp_division

from airlean.symb import bv

from . import values as V
from .engine import AMem, Frame, PathAbort, pguard, pmerge
from .values import FSym, Ptr, PtrUnknown, S, mask

DIVS = {"udiv", "sdiv", "urem", "srem"}
FBIN = {"fadd", "fsub", "fmul", "fdiv", "frem"}
_fbin_cache = {}
_fcmp_cache = {}


def execute(eng, st, stack):
    H = HANDLERS
    limit = eng.max_path_steps
    while True:
        fr = st.frames[-1]
        ins = fr.blk.instrs[fr.ip]
        fr.ip += 1
        st.steps += 1
        if not st.steps & 1023:
            eng.stats["steps"] += 1024
            eng.check_budget()
            if st.steps > limit:
                raise PathAbort("path step budget")
        h = H.get(ins.op)
        if h is None:
            raise PathAbort(f"instruction {ins.op}")
        if h(eng, st, fr, ins, stack):
            return


# --------------------------------------------------------------------------- control flow

def goto(eng, st, fr, label):
    fi = fr.fi
    src = fr.blk.label
    blk = fi.blocks[label]
    body = fi.body.get(label)
    if body is not None and src not in body and fr.iters:
        fr.iters = {k: v for k, v in fr.iters.items() if k[0] != label}
    k = fi.nphi[label]
    if k:
        vals = []
        for phi in blk.instrs[:k]:
            for v, l in phi.extra["incoming"]:
                if l == src:
                    vals.append((phi.res, eng.ev(fr, v)))
                    break
            else:
                raise PathAbort(f"phi at line {phi.line} has no incoming value for %{src}")
        for r, v in vals:
            fr.regs[r] = v
    fr.blk = blk
    fr.ip = k


def fork2(eng, st, stack, ce, dd):
    """split st on Boolean ce. Returns (state_true, state_false); either may be None when
    infeasible. The false state (if both) is a clone; the caller pushes it."""
    ok_t, ok_f, mt, mf = eng.split(st, ce)
    if not ok_t:
        return None, st
    if not ok_f:
        return st, None
    st2 = st.clone()
    st.assume(ce, mt)
    st2.assume(bv.Not(ce), mf)
    if dd:
        st.pc_dd = st2.pc_dd = True
    eng.stats["forks"] += 1
    return st, st2


def h_br(eng, st, fr, ins, stack):
    goto(eng, st, fr, ins.extra["target"])


def h_condbr(eng, st, fr, ins, stack):
    c, p = eng.ev(fr, ins.args[0])
    if p:
        eng.poison_use(st, p, ins.line, "branch condition")
    t, f = ins.extra["true"], ins.extra["false"]
    if c.__class__ is not S:
        goto(eng, st, fr, t if c & 1 else f)
        return
    ce = c.e
    ok_t, ok_f, mt, mf = eng.split(st, ce)
    if not ok_t:
        goto(eng, st, fr, f)
        return
    if not ok_f:
        goto(eng, st, fr, t)
        return
    if c.dd and try_merge(eng, st, fr, c, t, f):
        return
    label = fr.blk.label
    h = fr.fi.header_of.get(label)
    if h is not None:
        body = fr.fi.body[h]
        exits = [s for s in (t, f) if s not in body]
        if len(exits) == 1:
            key = (h, label)
            cnt = fr.iters.get(key, 0) + 1
            fr.iters[key] = cnt
            if cnt > eng.unroll:
                eng.mark("loop unroll bound reached")
                ex = exits[0]
                if ex == t:
                    st.assume(ce, mt)
                else:
                    st.assume(bv.Not(ce), mf)
                if c.dd:
                    st.pc_dd = True
                goto(eng, st, fr, ex)
                return
    st2 = st.clone()
    st.assume(ce, mt)
    st2.assume(bv.Not(ce), mf)
    if c.dd:
        st.pc_dd = st2.pc_dd = True
    eng.stats["forks"] += 1
    goto(eng, st2, st2.frames[-1], f)
    stack.append(st2)
    goto(eng, st, fr, t)


_PURE_OPS = {"add", "sub", "mul", "sdiv", "udiv", "srem", "urem", "shl", "lshr", "ashr", "and",
             "or", "xor", "fadd", "fsub", "fmul", "fdiv", "frem", "fneg", "icmp", "fcmp",
             "select", "freeze", "getelementptr", "load", "store", "extractelement",
             "insertelement", "shufflevector", "extractvalue", "insertvalue", "zext", "sext",
             "trunc", "fpext", "fptrunc", "bitcast", "addrspacecast", "fptosi", "fptoui",
             "sitofp", "uitofp", "ptrtoint", "inttoptr", "call"}
_IMPURE_CALLS = ("llvm.memset", "llvm.memcpy", "llvm.memmove", "llvm.assume", "air.atomic", "airlean.",
                 "air.wg.barrier", "air.simdgroup_matrix", "air.store", "air.load")
MERGE_MAX_STATES = 16
MERGE_MAX_BLOCKS = 64


class _NoMerge(Exception):
    pass


class _NoForkStack(list):
    """The path stack inside a merged region: an instruction that would fork refuses the merge."""

    def append(self, st):
        raise _NoMerge()


_NO_FORK = _NoForkStack()


def try_merge(eng, st, fr, c, t, f):
    """Path merging for a branch on unknown data: explore the region between the branch and
    its immediate post-dominator P for both sides (no calls to defined functions, no memory
    intrinsics, atomics or barriers, no loops, no new allocas, no instruction that forks),
    then continue with ONE state whose phis at P and thread memory are if-then-else over the
    sub-paths' guards. Checks inside the region see the sub-paths' own path conditions.
    Avoids exponential path growth on data-dependent branches (argmax, sorting networks ...)."""
    fi = fr.fi
    P = fi.ipdom(fr.blk.label)
    if P is None:
        return False
    base_len = len(st.pc)
    done = []
    work = []
    for label, guard in ((t, c.e), (f, bv.Not(c.e))):
        s2 = st.clone()
        s2.assume(guard, None)
        s2.pc_dd = True                       # c is data-dependent: so are the sub-paths
        work.append((s2, label, 0))
    try:
        while work:
            s2, label, nb = work.pop()
            f2 = s2.frames[-1]
            if label == P:
                done.append((s2, f2.blk.label))
                continue
            if nb > MERGE_MAX_BLOCKS or (label in fi.body and f2.blk.label in fi.body[label]):
                raise _NoMerge()                  # too long, or a loop's back edge
            goto(eng, s2, f2, label)
            blk = f2.blk
            for ins in blk.instrs[f2.ip:-1]:
                if ins.op not in _PURE_OPS:
                    raise _NoMerge()
                if ins.op == "call":
                    cal = ins.extra.get("callee") or ""
                    fn = eng.mod.functions.get(cal)
                    if (fn is not None and not fn.is_decl) or cal.startswith(_IMPURE_CALLS):
                        raise _NoMerge()
                if ins.op == "store":
                    pv, _ = eng.ev(f2, ins.args[1])
                    if pv.__class__ is not Ptr:
                        raise _NoMerge()
                HANDLERS[ins.op](eng, s2, f2, ins, _NO_FORK)
            term = blk.instrs[-1]
            if term.op == "br":
                work.append((s2, term.extra["target"], nb + 1))
            elif term.op == "condbr":
                cv, cp = eng.ev(f2, term.args[0])
                if cp:
                    eng.poison_use(s2, cp, term.line, "branch condition")
                tt, ff = term.extra["true"], term.extra["false"]
                if cv.__class__ is not S:
                    work.append((s2, tt if cv & 1 else ff, nb + 1))
                    continue
                ok_t, ok_f, mt, mf = eng.split(s2, cv.e)
                if ok_t and ok_f:
                    s3 = s2.clone()
                    s2.assume(cv.e, mt)
                    s3.assume(bv.Not(cv.e), mf)
                    work.append((s3, ff, nb + 1))
                    work.append((s2, tt, nb + 1))
                    if len(work) + len(done) > MERGE_MAX_STATES:
                        raise _NoMerge()
                else:
                    work.append((s2, tt if ok_t else ff, nb + 1))
            else:
                raise _NoMerge()
        if not done:
            raise _NoMerge()
        nphi = fi.nphi[P]
        out = []
        for phi in fi.blocks[P].instrs[:nphi]:
            inc = {l: v for v, l in phi.extra["incoming"]}
            acc = None
            for s2, src in reversed(done):
                v = inc.get(src)
                if v is None:
                    raise _NoMerge()
                val, poi = eng.ev(s2.frames[-1], v)
                g = s2.pc[base_len:]
                ge = bv.And(*g) if len(g) > 1 else (g[0] if g else bv.BoolVal(True))
                if acc is None:
                    acc = (val, poi)
                    continue
                gS = S(ge, 1, 0, 1, True)
                try:
                    mv = _sel1(eng, gS, val, acc[0], phi.ty)
                except _NeedFork:
                    raise _NoMerge() from None
                acc = (mv, pmerge(eng, pguard(poi, ge), pguard(acc[1], bv.Not(ge))))
            out.append((phi.res, acc))
        if any(s2.next_uid != st.next_uid for s2, _ in done):
            raise _NoMerge()                  # allocas created inside the region
        guards = []
        for s2, _ in done:
            g = s2.pc[base_len:]
            guards.append(bv.And(*g) if len(g) > 1 else (g[0] if g else bv.BoolVal(True)))
        newmem = {uid: _merge_mem(eng, [s2.mem[uid] for s2, _ in done], guards)
                  for uid in st.mem}
    except _NoMerge:
        eng.stats["merge-refused"] += 1
        return False
    for r, v in out:
        fr.regs[r] = v
    st.mem = newmem
    fr.blk = fi.blocks[P]
    fr.ip = fi.nphi[P]
    st.pc_dd = True
    eng.stats["merged-regions"] += 1
    return True


def _merge_mem(eng, mems, guards):
    m0 = mems[0]
    if all(m is m0 for m in mems[1:]):
        return m0
    out = m0.clone()
    out.cells = {}
    offs = set()
    for m in mems:
        offs.update(m.cells)
    for o in offs:
        cs = [m.cells.get(o) for m in mems]
        c0 = cs[0]
        if all(c is c0 for c in cs[1:]):
            out.cells[o] = c0
            continue
        if any(c is None or c[0] != c0[0] or eng._leaf_kind(c[1]) != eng._leaf_kind(c0[1])
               for c in cs):
            continue                          # differs in shape: unknown (fresh on load)
        val, poi = cs[-1][2], cs[-1][3]
        for c, g in zip(reversed(cs[:-1]), reversed(guards[:-1])):
            try:
                val = _sel1(eng, S(g, 1, 0, 1, True), c[2], val, c0[1])
            except _NeedFork:
                val = None
                break
            poi = pmerge(eng, pguard(c[3], g), pguard(poi, bv.Not(g)))
        if val is not None:
            out.cells[o] = (c0[0], c0[1], val, poi)
    if not all(m.fills == m0.fills for m in mems[1:]):
        out.fills = []
    return out


def h_switch(eng, st, fr, ins, stack):
    c, p = eng.ev(fr, ins.args[0])
    if p:
        eng.poison_use(st, p, ins.line, "switch condition")
    w = eng.L.resolve(ins.args[0].ty).bits
    cases = [(v & mask(w), l) for v, l in ins.extra["cases"]]
    dflt = ins.extra["default"]
    if c.__class__ is not S:
        for v, l in cases:
            if v == c:
                goto(eng, st, fr, l)
                return
        goto(eng, st, fr, dflt)
        return
    conds = {}
    for v, l in cases:
        e = c.e == V.z(v, w)
        conds[l] = bv.Or(conds[l], e) if l in conds else e
    nd = bv.And(*[c.e != V.z(v, w) for v, _ in cases]) if cases else bv.BoolVal(True)
    conds[dflt] = bv.Or(conds[dflt], nd) if dflt in conds else nd
    feas = [(l, e) for l, e in conds.items() if eng.feasible(st, e)]
    if not feas:
        return True
    if len(feas) == 1:
        goto(eng, st, fr, feas[0][0])
        return
    eng.stats["forks"] += len(feas) - 1
    for l, e in feas[1:]:
        s2 = st.clone()
        s2.assume(e)
        s2.model = None
        s2.pc_dd = s2.pc_dd or c.dd
        goto(eng, s2, s2.frames[-1], l)
        stack.append(s2)
    st.assume(feas[0][1])
    st.model = None
    st.pc_dd = st.pc_dd or c.dd
    goto(eng, st, fr, feas[0][0])


def h_ret(eng, st, fr, ins, stack):
    v = eng.ev(fr, ins.args[0]) if ins.args else None
    st.frames.pop()
    if not st.frames:
        eng.stats["paths-completed"] += 1
        return True
    if fr.ret_dst is not None and v is not None:
        st.frames[-1].regs[fr.ret_dst] = v


def h_unreachable(eng, st, fr, ins, stack):
    eng.check(st, "undef-use", ins.line, True, False, "executed 'unreachable'")
    return True


def h_phi(eng, st, fr, ins, stack):
    raise PathAbort(f"phi executed out of block entry (line {ins.line})")


# --------------------------------------------------------------------------- arithmetic

def int_op(eng, st, ins, a, b, pb, w):
    op = ins.op
    line = ins.line
    if op in DIVS:
        if pb:
            eng.poison_use(st, pb, line, "divisor")
        signed = op in ("sdiv", "srem")
        cond = False
        if b.__class__ is not S:
            if b == 0:
                cond = True
            elif signed and b == mask(w):     # i1 too: -1 / -1 overflows (LangRef)
                mn = 1 << (w - 1)
                if a.__class__ is not S:
                    cond = a == mn
                elif a.lo <= mn <= a.hi:
                    cond = a.e == mn
        else:
            eb = V.zbv(b, w)        # i1 values are 1-bit vectors
            if b.lo == 0:
                cond = eb == 0
            if signed and b.hi == mask(w):
                ov = bv.And(V.zbv(a, w) == (1 << (w - 1)), eb == mask(w))
                cond = ov if cond is False else bv.Or(cond, ov)
        if cond is not False:
            eng.check(st, "div-by-zero", line, cond, V.dd_of(a, b),
                      f"{op} by zero" + (" or INT_MIN / -1" if signed else ""))
    r = V.binop(op, a, b, w)
    oc = V.overflow_cond(op, ins.flags, a, b, w)
    if oc is None or oc is False:
        return r, None
    fl = "/".join(f for f in ("nsw", "nuw", "exact") if f in ins.flags)
    return r, {line: (oc, f"{op} {fl} overflow".replace("  ", " ") if fl else
                      f"{op} by an amount >= {w}")}


def float_op(eng, op, kind, a, b):
    if a.__class__ is float and b.__class__ is float:
        k = (op, kind, eng.ftz)
        f = _fbin_cache.get(k)
        if f is None:
            from sem_ref.compile import make_float_scalar_fn
            f = _fbin_cache[k] = make_float_scalar_fn(op, kind, eng.ftz)
        return f(a, b)[0]
    return FSym(V.dd_of(a, b) or True)


_F64 = {"fadd": lambda x, y: x + y, "fsub": lambda x, y: x - y, "fmul": lambda x, y: x * y}


def _contract_source(fi, v):
    """The fmul / fdiv with fast-math flags whose result `v` is, also through fneg (as
    sem_ref.compile _contract_source)."""
    for _ in range(4):
        ins = fi.defs.get(v.name) if isinstance(v, Local) else None
        if ins is None or ins.op not in ("fneg", "fmul", "fdiv"):
            return None
        if ins.op != "fneg":
            return ins if CONTRACT & set(ins.flags or ()) else None
        v = ins.args[0]
    return None


def _approx_fbin(eng, fr, ins, kind, a, b):
    """The GPU's result of this float binop may differ from the correctly rounded one: the
    interpreter's APPROX cases (sem_ref.compile c_fadd, _contracted), some widened to need
    no data flow analysis. a*rcp(b) division; a half division by a value whose reciprocal is
    inexact; with fp32 flushing, a denormal operand or unflushed result (a constant operand the
    back end folds keeps it); an add of a fused multiply with an inexact product, or of a
    fused division."""
    op = ins.op
    if rcp_division(op, ins.flags, kind):
        return True
    xs, ys = (a, b) if a.__class__ is tuple else ((a,), (b,))
    if op == "fdiv" and kind == "half" and any(y.__class__ is float and inexact_reciprocal(y)
                                               for y in ys):
        return True
    if eng.ftz and kind == "float":
        h = _F64.get(op, lambda x, y: 0.0)
        for x, y in zip(xs, ys):
            if x.__class__ is float and y.__class__ is float and any(
                    v != 0.0 and fp.ftz32(v) == 0.0 for v in (x, y, h(x, y))):
                return True
    if op in ("fadd", "fsub") and CONTRACT & set(ins.flags or ()):
        rnd = fp.ROUND[kind]
        z = fp.ftz32 if eng.ftz and kind in ("float", "bfloat") else (lambda v: v)
        for v in ins.args[:2]:
            src = _contract_source(fr.fi, v)
            if src is None:
                continue
            if src.op == "fdiv":
                return True
            u, w = eng.ev(fr, src.args[0])[0], eng.ev(fr, src.args[1])[0]
            for x, y in zip(*((u, w) if u.__class__ is tuple else ((u,), (w,)))):
                if x.__class__ is float and y.__class__ is float:
                    q = z(x) * z(y)
                    if q == q and z(rnd(q)) != q:
                        return True
    return False


def h_binop(eng, st, fr, ins, stack):
    a, pa = eng.ev(fr, ins.args[0])
    b, pb = eng.ev(fr, ins.args[1])
    t = eng.L.resolve(ins.ty)
    op = ins.op
    p = pmerge(eng, pa, pb) if (pa or pb) else None
    if op in FBIN:
        kind = eng.L.resolve(t.elem).kind if isinstance(t, VecType) else t.kind
        if a.__class__ is tuple:
            r = tuple(float_op(eng, op, kind, x, y) for x, y in zip(a, b))
            if any(x.__class__ is float for x in r) and _approx_fbin(eng, fr, ins, kind, a, b):
                r = tuple(FSym(True) for _ in r)
        else:
            r = float_op(eng, op, kind, a, b)
            if r.__class__ is float and _approx_fbin(eng, fr, ins, kind, a, b):
                r = FSym(True)
        fr.regs[ins.res] = (r, p)
        return
    if isinstance(t, VecType):
        et = eng.L.resolve(t.elem)
        out = []
        for x, y in zip(a, b):
            r, q = int_op(eng, st, ins, x, y, pb, et.bits)
            out.append(r)
            if q:
                p = pmerge(eng, p, q)
        fr.regs[ins.res] = (tuple(out), p)
        return
    r, q = int_op(eng, st, ins, a, b, pb, t.bits)
    if q:
        p = pmerge(eng, p, q)
    fr.regs[ins.res] = (r, p)


def h_fneg(eng, st, fr, ins, stack):
    a, pa = eng.ev(fr, ins.args[0])

    def neg(x):
        return -x if x.__class__ is float else x
    fr.regs[ins.res] = ((tuple(neg(x) for x in a) if a.__class__ is tuple else neg(a)), pa)


def _icmp1(eng, pred, x, y, t):
    if isinstance(t, PtrType):
        if x.__class__ is Ptr and y.__class__ is Ptr:
            if x.uid == y.uid:
                return V.icmp(pred, x.off, y.off, 64)
            if pred == "eq":
                return 0
            if pred == "ne":
                return 1
        return V.fresh_int(1, "pcmp", True)
    return V.icmp(pred, x, y, t.bits)


def h_icmp(eng, st, fr, ins, stack):
    a, pa = eng.ev(fr, ins.args[0])
    b, pb = eng.ev(fr, ins.args[1])
    t = eng.L.resolve(ins.args[0].ty)
    p = pmerge(eng, pa, pb) if (pa or pb) else None
    if isinstance(t, VecType):
        et = eng.L.resolve(t.elem)
        fr.regs[ins.res] = (tuple(_icmp1(eng, ins.pred, x, y, et) for x, y in zip(a, b)), p)
    else:
        fr.regs[ins.res] = (_icmp1(eng, ins.pred, a, b, t), p)


def _fcmp1(eng, pred, x, y):
    if pred == "true":
        return 1
    if pred == "false":
        return 0
    if x.__class__ is float and y.__class__ is float:
        f = _fcmp_cache.get((pred, eng.ftz))
        if f is None:
            from sem_ref.compile import make_fcmp_fn
            f = _fcmp_cache[pred, eng.ftz] = make_fcmp_fn(pred, eng.ftz)
        return f(x, y)
    return V.fresh_int(1, "fcmp", V.dd_of(x, y) or True)


def h_fcmp(eng, st, fr, ins, stack):
    a, pa = eng.ev(fr, ins.args[0])
    b, pb = eng.ev(fr, ins.args[1])
    p = pmerge(eng, pa, pb) if (pa or pb) else None
    if a.__class__ is tuple:
        fr.regs[ins.res] = (tuple(_fcmp1(eng, ins.pred, x, y) for x, y in zip(a, b)), p)
    else:
        fr.regs[ins.res] = (_fcmp1(eng, ins.pred, a, b), p)


def _sel1(eng, c, x, y, t):
    """select on one scalar; returns a value or raises _NeedFork for different pointers."""
    if c.__class__ is not S:
        return x if c & 1 else y
    t = eng.L.resolve(t)
    if isinstance(t, IntType):
        return V.ite(c, x, y, t.bits)
    if isinstance(t, FloatType):
        if x.__class__ is float and y.__class__ is float and repr(x) == repr(y):
            return x
        return FSym(c.dd or V.dd_of(x, y) or True)
    if isinstance(t, PtrType):
        if x.__class__ is Ptr and y.__class__ is Ptr and x.uid == y.uid:
            return Ptr(x.uid, V.ite(c, x.off, y.off, 64))
        raise _NeedFork()
    if isinstance(t, (VecType,)) or x.__class__ is tuple:
        et = t.elem if isinstance(t, VecType) else None
        if et is None:
            raise _NeedFork()
        return tuple(_sel1(eng, c, a, b, et) for a, b in zip(x, y))
    raise _NeedFork()


class _NeedFork(Exception):
    pass


def h_select(eng, st, fr, ins, stack):
    c, pc_ = eng.ev(fr, ins.args[0])
    x, px = eng.ev(fr, ins.args[1])
    y, py = eng.ev(fr, ins.args[2])
    t = eng.L.resolve(ins.ty)
    if c.__class__ is tuple:
        try:
            out = [_sel1(eng, ci, xi, yi, t.elem) for ci, xi, yi in zip(c, x, y)]
        except _NeedFork:
            raise PathAbort(f"vector select of pointers into different allocations "
                            f"(line {ins.line})") from None
        p = pmerge(eng, pc_, pmerge(eng, px, py))
        fr.regs[ins.res] = (tuple(out), p)
        return
    if c.__class__ is not S:
        v, p = (x, px) if c & 1 else (y, py)
        fr.regs[ins.res] = (v, pmerge(eng, pc_, p))
        return
    try:
        v = _sel1(eng, c, x, y, t)
        p = pmerge(eng, pc_, pmerge(eng, pguard(px, c.e), pguard(py, bv.Not(c.e))))
        fr.regs[ins.res] = (v, p)
        return
    except _NeedFork:
        pass
    s_t, s_f = fork2(eng, st, stack, c.e, c.dd)
    if s_f is not None and s_f is not st:
        s_f.frames[-1].regs[ins.res] = (y, pmerge(eng, pc_, py))
        stack.append(s_f)
    if s_t is st:
        fr.regs[ins.res] = (x, pmerge(eng, pc_, px))
    else:
        fr.regs[ins.res] = (y, pmerge(eng, pc_, py))


def h_cast(eng, st, fr, ins, stack):
    x, px = eng.ev(fr, ins.args[0])
    v, p = eng.cast(ins.op, x, eng.L.resolve(ins.args[0].ty), eng.L.resolve(ins.ty), ins.line)
    fr.regs[ins.res] = (v, pmerge(eng, px, p) if p else px)


def h_freeze(eng, st, fr, ins, stack):
    x, _ = eng.ev(fr, ins.args[0])
    fr.regs[ins.res] = (x, None)


# --------------------------------------------------------------------------- memory

def h_gep(eng, st, fr, ins, stack):
    base, pb = eng.ev(fr, ins.args[0])
    evs = [eng.ev(fr, a) for a in ins.args[1:]]
    v, p = eng.gep_value(base, ins.extra["src_ty"], ins.args[1:], evs, ins.line)
    fr.regs[ins.res] = (v, pmerge(eng, pb, p) if p else pb)


def _ptr_or_abort(pv, line):
    if pv.__class__ is not Ptr:
        why = pv.why if pv.__class__ is PtrUnknown else "non-pointer"
        raise PathAbort(f"memory access through unknown pointer at line {line} ({why})")


def h_load(eng, st, fr, ins, stack):
    pv, pp = eng.ev(fr, ins.args[0])
    _ptr_or_abort(pv, ins.line)
    t = eng.L.resolve(ins.ty)
    eng.access(st, pv, pp, eng.L.size(t), False, ins.line)
    fr.regs[ins.res] = eng.load_value(st, pv, t, ins.extra.get("align"))


def h_store(eng, st, fr, ins, stack):
    v, vp = eng.ev(fr, ins.args[0])
    pv, pp = eng.ev(fr, ins.args[1])
    _ptr_or_abort(pv, ins.line)
    t = eng.L.resolve(ins.args[0].ty)
    eng.access(st, pv, pp, eng.L.size(t), True, ins.line)
    eng.store_value(st, pv, t, v, vp, ins.extra.get("align"))


def h_alloca(eng, st, fr, ins, stack):
    aty = ins.extra["alloc_ty"]
    sz = eng.L.alloc_size(aty)
    if ins.args:
        c, _ = eng.ev(fr, ins.args[0])
        if c.__class__ is S:
            raise PathAbort("alloca with symbolic count")
        sz *= c
    uid = st.next_uid
    st.next_uid += 1
    st.mem[uid] = AMem(sz, f"alloca %{ins.res} ({aty}) in {fr.fi.fn.name}")
    fr.regs[ins.res] = (Ptr(uid, 0), None)


def h_atomicrmw(eng, st, fr, ins, stack):
    pv, pp = eng.ev(fr, ins.args[0])
    _ptr_or_abort(pv, ins.line)
    t = eng.L.resolve(ins.args[1].ty)
    eng.access(st, pv, pp, eng.L.size(t), True, ins.line)
    if st.mem.get(pv.uid) is not None:
        eng.store_value(st, pv, t, eng.fresh(t), None, None)
    fr.regs[ins.res] = (eng.fresh(t), None)


def h_cmpxchg(eng, st, fr, ins, stack):
    pv, pp = eng.ev(fr, ins.args[0])
    _ptr_or_abort(pv, ins.line)
    t = eng.L.resolve(ins.args[1].ty)
    eng.access(st, pv, pp, eng.L.size(t), True, ins.line)
    if st.mem.get(pv.uid) is not None:
        eng.store_value(st, pv, t, eng.fresh(t), None, None)
    fr.regs[ins.res] = ((eng.fresh(t), V.fresh_int(1, "cx")), None)


def h_fence(eng, st, fr, ins, stack):
    return None


# --------------------------------------------------------------------------- vectors / aggs

def h_extractelement(eng, st, fr, ins, stack):
    vec, pv = eng.ev(fr, ins.args[0])
    i, pi = eng.ev(fr, ins.args[1])
    p = pmerge(eng, pv, pi) if (pv or pi) else None
    t = eng.L.resolve(ins.ty)
    if i.__class__ is not S:
        v = vec[i] if i < len(vec) else eng.fresh(t)
    elif isinstance(t, IntType):
        w = eng.L.resolve(ins.args[1].ty).bits
        v = eng.fresh(t)
        for k in range(len(vec) - 1, -1, -1):
            v = V.ite(V.icmp("eq", i, k, w), vec[k], v, t.bits)
    else:
        v = eng.fresh(t)
    fr.regs[ins.res] = (v, p)


def h_insertelement(eng, st, fr, ins, stack):
    vec, pv = eng.ev(fr, ins.args[0])
    e, pe = eng.ev(fr, ins.args[1])
    i, pi = eng.ev(fr, ins.args[2])
    p = pmerge(eng, pv, pmerge(eng, pe, pi))
    t = eng.L.resolve(ins.ty)
    et = eng.L.resolve(t.elem)
    if i.__class__ is not S:
        lst = list(vec)
        if i < len(lst):
            lst[i] = e
        fr.regs[ins.res] = (tuple(lst), p)
        return
    w = eng.L.resolve(ins.args[2].ty).bits
    out = []
    for k, old in enumerate(vec):
        c = V.icmp("eq", i, k, w)
        try:
            out.append(_sel1(eng, c, e, old, et))
        except _NeedFork:
            out.append(eng.fresh(et))
    fr.regs[ins.res] = (tuple(out), p)


def h_shufflevector(eng, st, fr, ins, stack):
    a, pa = eng.ev(fr, ins.args[0])
    b, pb = eng.ev(fr, ins.args[1])
    allv = tuple(a) + tuple(b)
    et = eng.L.resolve(ins.ty).elem
    out = tuple(allv[k] if 0 <= k < len(allv) else eng.zero(et) for k in ins.extra["mask"])
    fr.regs[ins.res] = (out, pmerge(eng, pa, pb) if (pa or pb) else None)


def h_extractvalue(eng, st, fr, ins, stack):
    a, pa = eng.ev(fr, ins.args[0])
    for k in ins.extra["indices"]:
        a = a[k]
    fr.regs[ins.res] = (a, pa)


def _ins_path(agg, path, v):
    if not path:
        return v
    lst = list(agg)
    lst[path[0]] = _ins_path(lst[path[0]], path[1:], v)
    return tuple(lst)


def h_insertvalue(eng, st, fr, ins, stack):
    a, pa = eng.ev(fr, ins.args[0])
    e, pe = eng.ev(fr, ins.args[1])
    fr.regs[ins.res] = (_ins_path(a, list(ins.extra["indices"]), e),
                        pmerge(eng, pa, pe) if (pa or pe) else None)


# --------------------------------------------------------------------------- calls

def h_call(eng, st, fr, ins, stack):
    callee = ins.extra.get("callee")
    if callee is None or callee.startswith("airlean."):     # an indirect call, an unset table entry
        raise PathAbort("indirect call")
    evs = [eng.ev(fr, a) for a in ins.args]
    fn = eng.mod.functions.get(callee)
    if fn is not None and not fn.is_decl:
        if len(st.frames) > 64:
            raise PathAbort("call depth > 64")
        fi = eng.fi(callee)
        regs = {p.name: ev for p, ev in zip(fn.params, evs)}
        st.frames.append(Frame(fi, regs, ins.res))
        return
    from .intr import call_intrinsic
    r = call_intrinsic(eng, st, fr, ins, callee, evs, stack)
    if ins.res is not None:
        if r is None:
            r = (eng.fresh(ins.ty), None)
        fr.regs[ins.res] = r


HANDLERS = {
    "br": h_br, "condbr": h_condbr, "switch": h_switch, "ret": h_ret,
    "unreachable": h_unreachable, "phi": h_phi,
    "fneg": h_fneg, "icmp": h_icmp, "fcmp": h_fcmp, "select": h_select, "freeze": h_freeze,
    "getelementptr": h_gep, "load": h_load, "store": h_store, "alloca": h_alloca,
    "atomicrmw": h_atomicrmw, "cmpxchg": h_cmpxchg, "fence": h_fence,
    "extractelement": h_extractelement, "insertelement": h_insertelement,
    "shufflevector": h_shufflevector, "extractvalue": h_extractvalue,
    "insertvalue": h_insertvalue, "call": h_call,
}
for _op in ("add", "sub", "mul", "sdiv", "udiv", "srem", "urem", "shl", "lshr", "ashr", "and",
            "or", "xor", "fadd", "fsub", "fmul", "fdiv", "frem"):
    HANDLERS[_op] = h_binop
for _op in ("zext", "sext", "trunc", "fpext", "fptrunc", "bitcast", "addrspacecast", "fptosi",
            "fptoui", "sitofp", "uitofp", "ptrtoint", "inttoptr"):
    HANDLERS[_op] = h_cast
