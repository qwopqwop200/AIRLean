"""Pre-decoding of AIR functions into Python closures.

Each Function becomes a CFunc: a register file template (params, SSA results and
materialised constants all live in numbered registers) and a list of CBlocks whose `code`
is a list of closures `f(frame) -> None | CBlock | signal`.  Phi nodes are compiled into
per-edge parallel moves executed by the branch closures.

Closure contract: read operands from fr.R / fr.S (value / shadow, see state.py), write the
result register, return None to continue, a CBlock to jump, or CALL/RET/YIELD/EXIT.
"""
from __future__ import annotations

import math
import re
from operator import itemgetter

from air_ref.ast import (
    ConstAgg,
    ConstInt,
    FloatType,
    IntType,
    Local,
    PtrType,
    StructType,
    Unsupported,
    VecType,
    VoidType,
)

from airlean.hazard.assumptions import UDIV_CONST_WRONG_FROM

from . import fp
from .layout import NaNBits, zero_value
from .state import (
    BUF_ALIGN,
    EXIT,
    PTR_SHIFT,
    RAW_LO,
    RAW_UIDS,
    WILD,
    Bad,
    approx_shadow,
    comb,
    div_tainted,
    is_tainted,
    lane,
    lanes,
    mul_shadow,
    pack_lanes,
    summarize,
    taint_shadow,
)

M64 = (1 << 64) - 1
_EXP_BITS = {"float": 0x7F800000, "half": 0x7C00, "bfloat": 0x7F80}    # exponent field
_A32 = fp._A32
FLT_MIN = fp.FLT_MIN
NAN = fp.NAN
_copysign = math.copysign


class CBlock:
    __slots__ = ("label", "id", "code", "dsts", "n", "phi_moves", "ipdom", "fn", "first_line",
                 "ctl_dev_store", "ctl_sync", "mw", "rr")

    def __init__(self, label, bid, fn):
        self.label = label
        self.id = bid
        self.code = []
        self.dsts = []
        self.n = 0
        self.phi_moves = {}     # pred label -> list[(dst, src)]
        self.ipdom = None       # CBlock or None (function exit)
        self.ctl_dev_store = False  # a branch here controls a region that may write device memory
        self.ctl_sync = False   # ... a region with a barrier, fence or atomic (Machine.branch_shadow)
        self.mw = None          # may-write set of that region (FnCompiler.region_writes), lazy
        self.rr = None          # registers that region defines (FnCompiler.region_regs), lazy
        self.fn = fn
        self.first_line = 0

    def __repr__(self):
        return f"<CBlock {self.fn.name}:{self.label}>"


class CFunc:
    def __init__(self, name):
        self.name = name
        self.init_R = []
        self.init_S = []
        self.params = []
        self.blocks = []
        self.entry = None
        self.ret_ty = None
        self.rpo = {}           # CBlock -> reverse-post-order index
        self.dom = {}           # block label -> set of dominating block labels
        self.comp = None        # the FnCompiler (may-write sets are computed on first use)
        self._reach = {}        # block label -> labels reachable without a back edge (lazy)

    def reach(self, label):
        """Labels reachable from block `label` without a back edge (an edge to a dominator)."""
        r = self._reach.get(label)
        if r is None:
            succ, dom = self.comp.succ, self.dom
            r, work = set(), [label]
            while work:
                x = work.pop()
                for y in succ.get(x, ()):
                    if y not in r and y not in dom.get(x, ()):
                        r.add(y)
                        work.append(y)
            self._reach[label] = r
        return r


def sext(v, w):
    return v - ((v >> (w - 1)) << w)


def _shuffle_runs(idx, n1, n2):
    """A shufflevector mask (`idx`, undef lanes as n1 + n2) as runs (src, lo, hi) of
    consecutive lanes: src 0 takes lanes lo:hi of the first operand, 1 of the second, 2 is
    hi - lo undef lanes (lo = 0)."""
    runs = []
    for m in idx:
        src, p = (2, 0) if m >= n1 + n2 else (1, m - n1) if m >= n1 else (0, m)
        if runs and runs[-1][0] == src and (src == 2 or runs[-1][2] == p):
            runs[-1][2] += 1
        else:
            runs.append([src, p, p + 1])
    return [tuple(r) for r in runs]


def _fragment_shuffle(runs, a, b, d, zt, ut):
    """The shufflevector closure, without a loop over runs, for the shapes the
    simdgroup_matrix fragments take (<2> <- <64>, <64> <- <2> + undef lanes, <64> <- 2 lanes
    of one + 62 of the other): one run of an operand, one followed by undef lanes, or two
    runs of operands; None for other masks. Same values and shadows as the general closure."""
    regs = (a, b)
    if len(runs) == 1 and runs[0][0] != 2:
        (src, lo, hi), = runs
        x, k = regs[src], hi - lo

        def f(fr):
            R, S = fr.R, fr.S
            R[d] = R[x][lo:hi]
            s = S[x]
            if not s:
                S[d] = 0
            elif s.__class__ is tuple:
                t = s[lo:hi]
                S[d] = t if any(t) else 0
            else:
                S[d] = (s,) * k
        return f
    if len(runs) != 2 or runs[0][0] == 2:
        return None
    (s1, lo1, hi1), (s2, lo2, hi2) = runs
    x, k1 = regs[s1], hi1 - lo1
    if s2 == 2:
        tv, ts = zt * hi2, ut * hi2
        zero = (0,) * k1 + ts

        def f(fr):
            R, S = fr.R, fr.S
            R[d] = R[x][lo1:hi1] + tv
            s = S[x]
            S[d] = (zero if not s else s[lo1:hi1] + ts if s.__class__ is tuple
                    else (s,) * k1 + ts)
        return f
    y, k2 = regs[s2], hi2 - lo2

    def f(fr):
        R, S = fr.R, fr.S
        R[d] = R[x][lo1:hi1] + R[y][lo2:hi2]
        sx, sy = S[x], S[y]
        if not sx and not sy:
            S[d] = 0
            return
        sh = ((sx[lo1:hi1] if sx.__class__ is tuple else (sx,) * k1)
              + (sy[lo2:hi2] if sy.__class__ is tuple else (sy,) * k2))
        S[d] = sh if any(sh) else 0
    return f


def _denormal32(x) -> bool:
    return x != 0.0 and abs(x) < 2.0 ** -126


_F64 = {"fadd": lambda x, y: x + y, "fsub": lambda x, y: x - y, "fmul": lambda x, y: x * y,
        "fdiv": lambda x, y: x / y if y else 0.0}


def _unflushed(f, d, a, b, op):
    """f, with an APPROX result when an fp32 operand or the unflushed result is denormal."""
    h = _F64.get(op, lambda x, y: 0.0)

    def g(fr):
        f(fr)
        x, y = fr.R[a], fr.R[b]
        xs, ys = (x, y) if x.__class__ is tuple else ((x,), (y,))
        if any(_denormal32(p) or _denormal32(q) or _denormal32(h(p, q)) for p, q in zip(xs, ys)):
            fr.S[d] = approx_shadow(fr.S[d])
    return g


def rcp_division(op, flags, kind) -> bool:
    """An fp32 / bfloat fdiv or frem with fast-math flags: a*rcp(b) on the GPU (c_fadd)."""
    return op in ("fdiv", "frem") and kind in ("float", "bfloat") \
        and bool({"fast", "arcp", "afn"} & set(flags or ()))


def inexact_reciprocal(y) -> bool:
    """y is finite, non-zero and not a representable-reciprocal half power of two."""
    return (
        y.__class__ is float
        and 0.0 != y
        and not math.isinf(y)
        and (math.frexp(abs(y))[0] != 0.5 or abs(y) < 2.0**-15)
    )


def _ftz_needed(M, kind):
    return M.ftz and kind == "float"


# =========================================================================== compiler

def reaches_exit(succ):
    """Labels of the blocks from which a path reaches a block without successors."""
    pred = {}
    for lab, ss in succ.items():
        for t in ss:
            pred.setdefault(t, []).append(lab)
    work = [lab for lab, ss in succ.items() if not ss]
    seen = set(work)
    while work:
        for p in pred.get(work.pop(), ()):
            if p not in seen:
                seen.add(p)
                work.append(p)
    return seen


class FnCompiler:
    def __init__(self, M, fn):
        self.M = M
        self.fn = fn
        self.L = M.layout
        self.cf = CFunc(fn.name)
        self.regs = {}
        self.const_regs = {}
        self.cur_line = 0
        self.defs = {}          # local name -> (defining Instr, block label)
        self.folds_memo = {}    # (local name, depth) -> intrinsics.folds result
        self.closure = {}       # local name -> compiled closure of its defining instruction

    # ----------------------------------------------------------------- registers
    def new_reg(self, v=0, s=0):
        self.cf.init_R.append(v)
        self.cf.init_S.append(s)
        return len(self.cf.init_R) - 1

    def reg(self, val):
        """Register index holding operand `val` (constants are materialised once)."""
        if isinstance(val, Local):
            r = self.regs.get(val.name)
            if r is None:
                raise Unsupported(f"use of undefined local %{val.name} in {self.fn.name}")
            return r
        key = val
        try:
            r = self.const_regs.get(key)
        except TypeError:
            key = repr(val)
            r = self.const_regs.get(key)
        if r is not None:
            return r
        v, s = self.M.const_value(val)
        r = self.new_reg(v, s)
        self.const_regs[key] = r
        return r

    # ----------------------------------------------------------------- driver
    def compile(self):
        fn, cf = self.fn, self.cf
        cf.ret_ty = fn.ret
        cf.comp = self
        for p in fn.params:
            r = self.new_reg()
            self.regs[p.name] = r
            cf.params.append(r)
        for b in fn.blocks:
            for ins in b.instrs:
                if ins.res is not None:
                    self.regs[ins.res] = self.new_reg()
                    self.defs[ins.res] = (ins, b.label)
        blocks = {}
        for i, b in enumerate(fn.blocks):
            cb = CBlock(b.label, i, cf)
            blocks[b.label] = cb
            cf.blocks.append(cb)
        self.blocks = blocks
        cf.entry = cf.blocks[0]
        # phis
        for b in fn.blocks:
            cb = blocks[b.label]
            for ins in b.instrs:
                if ins.op != "phi":
                    break
                d = self.regs[ins.res]
                for val, lab in ins.extra["incoming"]:
                    self.cur_line = ins.line
                    cb.phi_moves.setdefault(lab, []).append((d, self.reg(val)))
        # bodies
        for b in fn.blocks:
            cb = blocks[b.label]
            body = [ins for ins in b.instrs if ins.op != "phi"]
            cb.first_line = body[0].line if body else 0
            line_blk = self.M.line_blk
            for ins in body:
                self.cur_line = ins.line
                line_blk[ins.line] = cb
                try:
                    f = self.compile_instr(ins, cb)
                except Unsupported as e:
                    f = self.unsupported_closure(str(e))
                cb.code.append(f)
                if ins.res is not None:
                    self.closure[ins.res] = f
                d = self.regs.get(ins.res, -1) if ins.res is not None else -1
                cb.dsts.append(d)
            cb.n = len(cb.code)
        self.compute_ipdom()
        return cf

    def unsupported_closure(self, msg):
        M = self.M
        line = self.cur_line
        M.unsupported_sites.append(msg)

        def f(fr):
            M.stop_unsupported(f"{msg} (line {line})")
        return f

    # ----------------------------------------------------------------- CFG analysis
    def succs(self, b):
        t = b.instrs[-1]
        if t.op == "br":
            return [t.extra["target"]]
        if t.op == "condbr":
            return [t.extra["true"], t.extra["false"]]
        if t.op == "switch":
            return [t.extra["default"]] + [lab for _, lab in t.extra["cases"]]
        return []

    def compute_ipdom(self):
        fn = self.fn
        labels = [b.label for b in fn.blocks]
        succ = {b.label: self.succs(b) for b in fn.blocks}
        # RPO numbering (used by the collective scheduling heuristic)
        seen, order = set(), []
        stack = [(labels[0], iter(succ[labels[0]]))]
        seen.add(labels[0])
        while stack:
            n, it = stack[-1]
            for s in it:
                if s not in seen:
                    seen.add(s)
                    stack.append((s, iter(succ[s])))
                    break
            else:
                order.append(n)
                stack.pop()
        order.reverse()
        for i, lab in enumerate(order):
            self.cf.rpo[self.blocks[lab]] = i
        # dominators (used to tell convergent from divergent same-simdgroup conflicts)
        pred = {lab: [] for lab in labels}
        for lab in labels:
            for s_ in succ[lab]:
                if s_ in pred:
                    pred[s_].append(lab)
        allset = set(order)
        dom = {lab: set(allset) for lab in order}
        dom[order[0]] = {order[0]}
        changed = True
        while changed:
            changed = False
            for lab in order[1:]:
                ps = [dom[q] for q in pred[lab] if q in dom]
                new = set.intersection(*ps) if ps else set()
                new = new | {lab}
                if new != dom[lab]:
                    dom[lab] = new
                    changed = True
        self.cf.dom = dom
        # post-dominators (iterative dataflow on a virtual exit)
        EXITN = "__exit__"
        allnodes = labels + [EXITN]
        succ2 = {lab: (succ[lab] or [EXITN]) for lab in labels}
        succ2[EXITN] = []
        pdom = {lab: set(allnodes) for lab in labels}
        pdom[EXITN] = {EXITN}
        changed = True
        while changed:
            changed = False
            for lab in reversed(order + [x for x in labels if x not in seen]):
                ss = succ2[lab]
                new = set(allnodes)
                for s in ss:
                    new &= pdom[s]
                new = new | {lab}
                if new != pdom[lab]:
                    pdom[lab] = new
                    changed = True
        live = reaches_exit(succ)
        for lab in labels:
            # A block that cannot reach the exit is post-dominated by every block: it has no
            # junction, and its region (without a `ret`) runs to the end (IR/CFG.lean ipdoms).
            cands = pdom[lab] - {lab} if lab in live else ()
            # immediate post-dominator: the candidate post-dominated by all others
            ip = None
            for c in cands:
                # pdom[c] holds c, so it must have at least len(cands) elements (cheap filter)
                if len(pdom[c]) >= len(cands) and all(o == c or o in pdom[c] for o in cands):
                    ip = c
                    break
            self.blocks[lab].ipdom = self.blocks.get(ip) if ip and ip != EXITN else None
        self.compute_controlled_stores(succ)
        self.M.flag_reads.update(_flag_reads(self.fn))

    @staticmethod
    def _may_write_device(ins) -> bool:
        if ins.op in ("store", "atomicrmw", "cmpxchg"):
            ptr = ins.args[1] if ins.op == "store" else ins.args[0]
            t = getattr(ptr, "ty", None)
            return getattr(t, "addrspace", None) in (1, None)
        if ins.op == "call":
            name = ins.extra.get("callee", "") or ""
            if not name.startswith(("air.", "llvm.")):
                return True                     # defined helper: assume it may write
            if name.startswith(("air.atomic.global", "air.atomic.generic")):
                return True
            if ("memcpy" in name or "memmove" in name or "memset" in name) and ".p1" in name:
                return True
            if "simdgroup_matrix" in name and "store" in name and ".p1" in name:
                return True
            if "texture" in name and not _TEX_READ.match(name):
                return True                     # a texture write (device memory)
        return False

    @staticmethod
    def _may_sync(ins) -> bool:
        """Can `ins` order memory accesses of other threads: a threadgroup barrier, a fence,
        an atomic (with fences it may carry a release / acquire), or a defined helper?"""
        if ins.op in ("fence", "atomicrmw", "cmpxchg"):
            return True
        if ins.op == "call":
            name = ins.extra.get("callee", "") or ""
            return not name.startswith(("air.", "llvm.")) or name.startswith(
                ("air.wg.barrier", "air.atomic.", "air.load.system_coherent",
                 "air.store.system_coherent", "air.load.device_coherent",
                 "air.store.device_coherent"))
        return False

    def _is_poll(self, b) -> bool:
        """Is block `b` a spin-wait: it loops to itself, its only synchronisations are atomic
        loads, and its branch decides on a value they read? The interpreter models a spin-wait
        by the read that ends it (Machine.note_poll), whatever the number of iterations."""
        t = b.instrs[-1]
        if t.op != "condbr" or b.label not in (t.extra["true"], t.extra["false"]):
            return False
        loads, defs = set(), {}
        for i in b.instrs:
            if self._may_sync(i):
                name = i.extra.get("callee") or ""
                if i.op != "call" or not _ATOMIC_LOAD.match(name):
                    return False
                loads.add(i.res)
            if i.res is not None:
                defs[i.res] = i
        work, seen = [t.args[0]], set()
        while work:
            v = work.pop()
            if not isinstance(v, Local) or v.name in seen or v.name not in defs:
                continue
            if v.name in loads:
                return True
            seen.add(v.name)
            work.extend(defs[v.name].args)
        return False

    def region(self, label):
        """Yield the labels of the blocks between the successors of block `label` and its
        immediate post-dominator: the code a branch at the end of `label` controls."""
        cb = self.blocks[label]
        stop = cb.ipdom.label if cb.ipdom is not None else None
        seen, work = set(), [x for x in self.succ[label] if x != stop]
        while work:
            x = work.pop()
            if x in seen or x == stop:
                continue
            seen.add(x)
            yield x
            work.extend(self.succ.get(x, ()))

    def compute_controlled_stores(self, succ):
        """For each branching block: does any block between its successors and its immediate
        post-dominator contain a possible device-memory write? A synchronisation?"""
        self.succ = succ
        writes = {b.label: any(self._may_write_device(i) for i in b.instrs) for b in self.fn.blocks}
        syncs = {b.label for b in self.fn.blocks if any(self._may_sync(i) for i in b.instrs)}
        for b in self.fn.blocks:
            if len(succ[b.label]) >= 2:
                cb = self.blocks[b.label]
                region = list(self.region(b.label))
                cb.ctl_dev_store = any(writes.get(x) for x in region)
                cb.ctl_sync = not syncs.isdisjoint(region) and not (
                    region == [b.label] and self._is_poll(b))

    def region_regs(self, cb):
        """Registers defined in the region a branch at the end of `cb` controls. In a loop the
        region holds the loop, and a value it defines is used after it: when the GPU leaves
        the loop on another iteration, that value differs, so a tainted branch taints them."""
        if cb.rr is None:
            out = set()
            for x in self.region(cb.label):
                b = self.blocks[x]
                out.update(r for r in b.dsts if r >= 0)
                out.update(m[0] for ms in b.phi_moves.values() for m in ms)
            cb.rr = tuple(sorted(out))
        return cb.rr

    # ----------------------------------------------------------------- may-write sets
    def region_writes(self, cb):
        """May-write set of the region a tainted branch at the end of `cb` controls: every
        write in it, taken arm or not, as (exact, roots, n) (see write_desc). Computed on the
        first tainted branch there and cached; Machine.taint_writes applies it."""
        if cb.mw is None:
            region = set(self.region(cb.label))
            out = {}
            for b in self.fn.blocks:
                if b.label in region:
                    for ins in b.instrs:
                        for ptr, n in self.write_targets(ins):
                            out[self.write_desc(ptr, n, region)] = None
            cb.mw = tuple(out)
        return cb.mw

    def write_targets(self, ins):
        """(pointer operand, bytes) of each memory write `ins` may make; bytes None: unknown
        extent. (None, None): a call to a defined function or of an unknown one (airlean.*: an
        indirect call, an unset table entry), which may write anywhere."""
        op = ins.op
        if op == "store":
            return [(ins.args[1], self._size(ins.args[0].ty))]
        if op in ("atomicrmw", "cmpxchg"):
            return [(ins.args[0], self._size(ins.args[1].ty))]
        if op != "call":
            return []
        name = ins.extra.get("callee") or ""
        fn = self.M.module.functions.get(name)
        if (fn is not None and not fn.is_decl) or name.startswith("airlean."):
            return [(None, None)]
        if name.startswith("llvm.lifetime") or _READ_ONLY.search(name) or _TEX_READ.match(name):
            return []
        if name.startswith(("llvm.memcpy", "llvm.memmove", "llvm.memset")):
            n = ins.args[2]
            return [(ins.args[0], n.value if isinstance(n, ConstInt) else None)]
        ptrs = [a for a in ins.args if isinstance(self.L.resolve(a.ty), PtrType)]
        if name.startswith("air.atomic.") and ptrs:
            t = ins.ty if ins.ty is not None and not isinstance(self.L.resolve(ins.ty), VoidType) \
                else ins.args[1].ty
            return [(ptrs[0], self._size(t))] + [(p, None) for p in ptrs[1:]]
        return [(p, None) for p in ptrs]

    def _size(self, t):
        try:
            return self.M.codec(self.L.resolve(t)).size
        except Unsupported:
            return None

    def write_desc(self, ptr, n, region):
        """(exact, roots, n) for a write of n bytes through `ptr` inside `region`.
        exact = (closures, reg): the address is register `reg` after running `closures` (the
        region's own pure instructions that compute it, in order) on a copy of the frame; the
        other registers they read are defined before the region, so at the branch they hold the
        values the write would use. None: the address depends on other values of the region
        (a phi, a load). roots: registers of the parameters, globals and allocas the pointer
        may be based on; None when unknown (loaded, inttoptr, a call)."""
        if ptr is None:
            return None, None, None
        ex = None
        chain = self._chain(ptr, region) if n is not None else None
        r = self._known_reg(ptr)
        if chain is not None and r is not None:
            ex = (chain, r)
        return ex, self.roots(ptr), n

    def _known_reg(self, v):
        """Register of operand v; None for a constant never materialised (no new registers
        after compilation: frames already copied the register file)."""
        if isinstance(v, Local):
            return self.regs.get(v.name)
        try:
            return self.const_regs.get(v)
        except TypeError:
            return self.const_regs.get(repr(v))

    def _chain(self, v, region):
        """Closures of the region instructions value v depends on, in execution order; None if
        one of them is not a pure address computation (or there are more than 1024)."""
        out, seen, stack = [], set(), [(v, False)]
        while stack:
            x, done = stack.pop()
            if done:
                out.append(self.closure[x.name])
                continue
            d = self.defs.get(x.name) if isinstance(x, Local) else None
            if d is None or d[1] not in region or x.name in seen:
                continue
            if d[0].op not in _PURE or len(seen) >= 1024:
                return None
            seen.add(x.name)
            stack.append((x, True))
            stack.extend((a, False) for a in reversed(d[0].args))
        return tuple(out)

    def roots(self, v):
        """Registers of the parameters, globals and allocas pointer v may be based on, through
        GEPs, casts, selects and phis; None if it may come from anything else."""
        out, seen, stack = {}, set(), [v]
        while stack:
            x = stack.pop()
            d = self.defs.get(x.name) if isinstance(x, Local) else None
            if d is None:               # parameter or constant (global address, null)
                r = self._known_reg(x)
                if r is None:
                    return None
                out[r] = None
                continue
            ins = d[0]
            if ins.op == "alloca":
                out[self.regs[ins.res]] = None
            elif ins.res in seen:
                continue
            elif ins.op in ("getelementptr", "bitcast", "addrspacecast"):
                stack.append(ins.args[0])
            elif ins.op == "select":
                stack.extend(ins.args[1:3])
            elif ins.op == "phi":
                stack.extend(val for val, _ in ins.extra["incoming"])
            else:
                return None
            seen.add(ins.res)
        return tuple(out)

    def line_roots(self, cb, line):
        """Roots (see write_desc) of every pointer the write at IR line `line` of block `cb`
        goes through; None when unknown."""
        out = ()
        for ins in self.fn.blocks[cb.id].instrs:
            if ins.line == line:
                for ptr, _n in self.write_targets(ins):
                    r = self.roots(ptr) if ptr is not None else None
                    if r is None:
                        return None
                    out += r
                return out
        return None

    # ----------------------------------------------------------------- dispatch
    def compile_instr(self, ins, cb):
        op = ins.op
        m = getattr(self, "c_" + op, None)
        if m is None:
            raise Unsupported(f"instruction '{op}'")
        return m(ins, cb)

    def dst(self, ins):
        return self.regs[ins.res]


    # =================================================================== integer binops
    def c_add(self, ins, cb):
        return self.int_binop(ins)

    c_sub = c_mul = c_and = c_or = c_xor = c_shl = c_lshr = c_ashr = c_add
    c_udiv = c_sdiv = c_urem = c_srem = c_add

    def int_binop(self, ins):
        ty = self.L.resolve(ins.ty)
        a, b = self.reg(ins.args[0]), self.reg(ins.args[1])
        d = self.dst(ins)
        if isinstance(ty, VecType):
            w = self.L.resolve(ty.elem).bits
            fn = make_int_scalar_fn(ins.op, ins.flags, w)
            f = self.vec_binop(fn, a, b, d, ty.n, ins)
        else:
            w = ty.bits
            po = self._part_op(ins)
            if po is not None and self._exact_part(ins.args[0]):
                f = make_part_binop(ins.op, w, a, d, po)
            else:
                f = make_int_binop_closure(self.M, ins.op, ins.flags, w, a, b, d, ins.line)
            if ins.op in ("and", "sub"):
                f = self._addr_bits(ins, f, d)
        if w in (32, 64) and ins.op in ("udiv", "urem"):
            # Apple's back end computes udiv / urem with a constant dividend in [2^32 - 128,
            # 2^32) wrongly for some small divisors (MEASURED: 0xFFFFFFFF / 3 gives 3579139454;
            # docs/apple-gpu.md 4.10), also one it folds (max(x, 0xFFFFFFFF) % d, a function
            # constant, a constant in a private variable at -O0) and a 64-bit one it narrows to
            # 32 bits: unless the dividend is an argument or loaded at run time
            # (intrinsics.loaded), such a quotient is APPROX
            from .intrinsics import approx_when, loaded
            if not loaded(self, ins.args[0]):
                return approx_when(f, d, a, lambda x: UDIV_CONST_WRONG_FROM <= x < 1 << 32)
        return f

    def _addr_bits(self, ins, f, d):
        """Address bits the GPU shares with the interpreter's address layout: the low bits of
        a pointer into an MTLBuffer below its base alignment (`and` with a constant mask) and
        the distance of two pointers into one allocation (`sub`). Their result has the shadow
        of the pointers instead of the taint of the ptrtoint."""
        x, y = ins.args[:2]
        pa = self._ptrtoint_src(x)
        if pa is None:
            return f
        allocs = self.M.allocs
        if ins.op == "and":
            if not (isinstance(y, ConstInt) and 0 <= y.value < BUF_ALIGN):
                return f
            mask = y.value

            def g(fr):
                f(fr)
                R, S = fr.R, fr.S
                p = R[pa]
                u = p >> PTR_SHIFT
                if RAW_UIDS <= u < len(allocs) and S[d].__class__ is not Bad:
                    al = allocs[u]
                    if al.kind == "buffer":
                        R[d] = (p - al.base + al.abase) & mask
                        S[d] = S[pa]
            return g
        pb = self._ptrtoint_src(y)
        if pb is None:
            return f

        def g(fr):
            f(fr)
            R, S = fr.R, fr.S
            if R[pa] >> PTR_SHIFT == R[pb] >> PTR_SHIFT >= RAW_UIDS and S[d].__class__ is not Bad:
                S[d] = comb(S[pa], S[pb])
        return g

    def vec_binop(self, fn, a, b, d, n, ins):
        M = self.M
        line = ins.line
        div = ins.op in ("udiv", "sdiv", "urem", "srem")

        def f(fr):
            R, S = fr.R, fr.S
            xs, ys = R[a], R[b]
            sa, sb = S[a], S[b]
            out = []
            sh = []
            for i in range(n):
                s = comb(lane(sa, i), lane(sb, i))
                if div:
                    yb = lane(sb, i)
                    if yb.__class__ is Bad:
                        M.report_bad(fr, yb, line, "divisor")
                        out.append(0)
                        sh.append(1)
                        continue
                r, msg = fn(xs[i], ys[i])
                if msg is not None:
                    if msg.startswith("div"):
                        M.report_div(fr, line, msg[5:], div_tainted(s, msg))
                        s = 1
                    elif s.__class__ is not Bad:
                        s = Bad("int-overflow", line, is_tainted(s), msg, M.tid_of(fr))
                out.append(r)
                sh.append(s)
            R[d] = tuple(out)
            S[d] = pack_lanes(sh)
        return f

    # =================================================================== float binops
    def c_fadd(self, ins, cb):
        ty = self.L.resolve(ins.ty)
        a, b = self.reg(ins.args[0]), self.reg(ins.args[1])
        d = self.dst(ins)
        kind = (self.L.resolve(ty.elem) if isinstance(ty, VecType) else ty).kind
        if isinstance(ty, VecType):
            sfn = make_float_scalar_fn(ins.op, kind, self.M.ftz)
            f = vec_map2(sfn, a, b, d, ty.n, ins.op == "fmul")
        else:
            f = make_float_binop_closure(ins.op, ty.kind, self.M.ftz, a, b, d)
        if rcp_division(ins.op, ins.flags, kind):
            # C6: fast-math division is a*rcp(b) on the GPU (MEASURED: up to 1.74 ulp, 28% of
            # results differ from the correctly rounded quotient the interpreter computes).
            # On an index path the GPU's `fdiv fast` quotient (MEASURED; `arcp` alone is not)
            # is modelled exactly when the reciprocal table of this GPU is known (fastdiv);
            # elsewhere it stays APPROX, and so does a divisor the back end may
            # fold (its reciprocal is then computed by the compiler, not measured).
            from .intrinsics import approx, folds
            if ins.op == "fdiv" and kind == "float" and self.M.ftz and "fast" in ins.flags and \
                    isinstance(ins.args[1], Local) and not folds(self, ins.args[1]) and \
                    self.index_path(ins.res):
                from .fastdiv import fast_div
                g = fast_div()
                if g is not None:
                    if isinstance(ty, VecType):
                        return vec_map2(lambda x, y: (g(x, y), None), a, b, d, ty.n)
                    return _scalar_map2(g, a, b, d)
            return approx(f, d)
        if ins.op == "fdiv" and kind == "float":
            from .intrinsics import approx, folds, narrow_operand
            # 1.0 / x, also with a 1.0 the back end folds (rint(float(1u)))
            one = self._one(ins.args[0]) or (isinstance(ins.args[0], Local) and folds(self, ins.args[0]))
            if one and narrow_operand(self, ins.args[1]):
                return approx(f, d)    # 1.0 / float(h): 7.6% of halfs 1 ulp off (MEASURED)
        if ins.op == "fdiv" and kind == "half":
            from .intrinsics import approx_when, folds
            if folds(self, ins.args[1]):
                # x / c with a c the back end knows is x * half(1 / c), rounded once from fp32
                # (MEASURED: about 30% of halfs differ for c = 3; airsmith seed 300117,
                # docs/apple-gpu.md 4.1): APPROX unless 1 / c is exact
                f = approx_when(f, d, b, inexact_reciprocal)
        if kind == "float" and self.M.ftz:
            from .intrinsics import approx_when, folds
            k = [isinstance(v, Local) and folds(self, v) for v in ins.args[:2]]
            if any(k) and all(folds(self, v) for v in ins.args[:2]):
                # computed from constants only: the back end folds it and keeps a denormal
                # (MEASURED: sqrt(fmod(1e-30f, 8.5f)) * 1e-30f is 0x1; airsmith seed 202058)
                f = _unflushed(f, d, a, b, ins.op)
            else:
                # x / c, x * c, x - c with a c the back end folds (fabs(floor(1.0f)), a function
                # constant): it drops an identity (c = 1, -1, 0), so a denormal x is not flushed
                # (MEASURED, airsmith seed 3200; docs/apple-gpu.md 4.11)
                for folded, x in zip(k, (b, a)):
                    if folded:
                        f = approx_when(f, d, x, _denormal32)
        if ins.op in ("fadd", "fsub"):
            f = self._contracted(ins, f, d, kind)
        return f

    def _contracted(self, ins, f, d, kind):
        """With fast-math flags the back end fuses an fmul into the fadd / fsub that uses it
        (fma, one rounding) and an fdiv into x * rcp(y) + z (MEASURED for fp32, half and
        bfloat; fp32 pinned by tests/sem/test_sem_intrinsics_hw.py), not always (not when the
        product has another use): the sum is APPROX when an operand is such a product and that product is inexact,
        or such a quotient."""
        if not CONTRACT & set(ins.flags or ()):
            return f
        srcs = [s for s in map(self._contract_source, ins.args[:2]) if s is not None]
        if not srcs:
            return f
        from .intrinsics import approx
        if any(s.op == "fdiv" for s in srcs):
            return approx(f, d)
        rnd = fp.ROUND[kind]
        z = fp.ftz32 if self.M.ftz and kind in ("float", "bfloat") else (lambda v: v)
        pairs = [(self.reg(s.args[0]), self.reg(s.args[1])) for s in srcs]

        def inexact(x, y):
            p = z(x) * z(y)
            return p == p and z(rnd(p)) != p

        def g(fr):
            f(fr)
            R = fr.R
            for ra, rb in pairs:
                x, y = R[ra], R[rb]
                if x.__class__ is tuple:
                    hit = any(inexact(u, v) for u, v in zip(x, y))
                else:
                    hit = inexact(x, y)
                if hit:
                    fr.S[d] = approx_shadow(fr.S[d])
                    return
        return g

    def _contract_source(self, v):
        """The fmul / fdiv with fast-math flags whose result `v` is (also through fneg)."""
        for _ in range(4):
            ins = self.defs.get(v.name, (None,))[0] if isinstance(v, Local) else None
            if ins is None or ins.op not in ("fneg", "fmul", "fdiv"):
                return None
            if ins.op != "fneg":
                return ins if CONTRACT & set(ins.flags or ()) else None
            v = ins.args[0]
        return None

    def index_path(self, name, limit=64):
        """The value `name` reaches, through at most `limit` instructions of this function, an
        address (getelementptr), a branch or a conversion to an integer: an index path."""
        users = self.users_of()
        seen, todo = set(), [name]
        while todo and len(seen) < limit:
            for u in users.get(todo.pop(), ()):
                callee = (u.extra.get("callee") or "") if u.op == "call" else ""
                if u.op in ("getelementptr", "condbr", "switch", "fptosi", "fptoui") or \
                        (callee.startswith("air.convert.") and ".i" in callee.split(".f.")[0]):
                    return True
                if u.res is not None and u.res not in seen:
                    seen.add(u.res)
                    todo.append(u.res)
        return False

    def users_of(self):
        """local name -> the instructions of this function that use it (built on first use)."""
        users = getattr(self, "users", None)
        if users is None:
            users = self.users = {}
            for b in self.fn.blocks:
                for ins in b.instrs:
                    vals = list(ins.args) + [v for v, _ in ins.extra.get("incoming", ())]
                    for v in vals:
                        if isinstance(v, Local):
                            users.setdefault(v.name, []).append(ins)
        return users

    def _nan_tests_only(self, name, kind, w):
        """Every use of `name`, the bits of a float of `kind` as a w-bit integer, is an `and`
        with a constant whose uses all compare it with a constant, with the same answer for
        every NaN, whatever its sign and payload (isnan, isinf, isfinite, isnormal as
        metal_stdlib writes them)."""
        e, full = _EXP_BITS.get(kind), (1 << w) - 1
        users = self.users_of()
        for u in users.get(name, ()):
            m = _int_splat(u.args[1]) if u.op == "and" else None
            if e is None or m is None or m & e != e:
                return False
            man = ((1 << (w - 1)) - 1) & ~e
            lo, hi = e | (m & man == man), m & full     # (b & m) of every NaN b is in [lo, hi]
            signed_ok = not m >> (w - 1)
            for c in users.get(u.res, ()):
                k = _int_splat(c.args[1]) if c.op == "icmp" else None
                if k is None or getattr(c.args[0], "name", None) != u.res or (c.pred[0] == "s" and not signed_ok):
                    return False
                k &= full
                if c.pred in ("eq", "ne"):
                    if lo <= k <= hi and lo != hi:
                        return False
                elif make_icmp_fn(c.pred, w)(lo, k) != make_icmp_fn(c.pred, w)(hi, k):
                    return False
        return True

    def _one(self, v):
        """`v` is the constant +1.0 (scalar or every vector lane)."""
        if isinstance(v, Local):
            return False
        x = self.M.const_value(v)[0]
        return x == 1.0 or (isinstance(x, tuple) and all(e == 1.0 for e in x))

    c_fsub = c_fmul = c_fdiv = c_frem = c_fadd

    def c_fneg(self, ins, cb):
        ty = self.L.resolve(ins.ty)
        a, d = self.reg(ins.args[0]), self.dst(ins)
        kind = (self.L.resolve(ty.elem) if isinstance(ty, VecType) else ty).kind
        sbit = {"float": 31, "half": 15, "bfloat": 15, "double": 63}[kind]

        # A sign-bit flip that keeps a NaN payload (MEASURED for fp32). For half NaNs the GPU
        # result depends on the back end: a stand-alone fneg returns the canonical 0x7e00, an
        # fneg folded into another instruction as a source modifier flips the sign only
        # (docs/apple-gpu.md 4.5); not modelled.
        def neg(x):
            if type(x) is NaNBits:
                return NaNBits(x.bits ^ (1 << sbit))
            return -x
        if isinstance(ty, VecType):
            def f(fr):
                fr.R[d] = tuple(neg(x) for x in fr.R[a])
                fr.S[d] = fr.S[a]
        else:
            def f(fr):
                fr.R[d] = neg(fr.R[a])
                fr.S[d] = fr.S[a]
        return f

    # =================================================================== compares
    def c_icmp(self, ins, cb):
        aty = self.L.resolve(ins.args[0].ty)
        a, b = self.reg(ins.args[0]), self.reg(ins.args[1])
        d = self.dst(ins)
        pred = ins.pred
        if isinstance(aty, VecType):
            et = self.L.resolve(aty.elem)
            w = et.bits if isinstance(et, IntType) else 64
            cmp = make_icmp_fn(pred, w)
            f = vec_map2(lambda x, y: (cmp(x, y), None), a, b, d, aty.n)
            if not isinstance(et, PtrType):
                return f

            def g(fr):          # interpreter addresses (_addr_exact not applied per lane)
                f(fr)
                fr.S[d] = taint_shadow(fr.S[d])
            return g
        w = aty.bits if isinstance(aty, IntType) else 64
        f = self._icmp_scalar(pred, w, a, b, d)
        src = self._addr_operands(ins.args[:2], isinstance(aty, PtrType))
        if src is None:
            return f
        pa, pb = src
        allocs = self.M.allocs
        unbound = self.M.unbound
        cmp = make_icmp_fn(pred, w)
        eq = pred in ("eq", "ne")

        def g(fr):
            f(fr)
            S = fr.S
            s = comb(S[pa], S[pb])
            R = fr.R
            x, y = R[pa], R[pb]
            if unbound:     # the GPU compares an unbound buffer's address 0, not ours
                x2, y2 = _gpu_addr(unbound, allocs, x), _gpu_addr(unbound, allocs, y)
                if x2 != x or y2 != y:
                    x, y = x2, y2
                    R[d] = cmp(x, y)
            S[d] = s if _addr_exact(allocs, x, y, eq) else taint_shadow(s)
        return g

    def _addr_operands(self, args, ptrs):
        """Registers of the two pointers an icmp compares (directly or through a full-width
        ptrtoint, one side may be an integer constant), else None."""
        if ptrs:
            return self.reg(args[0]), self.reg(args[1])
        rs = [self._ptrtoint_src(v, 64) if isinstance(v, Local) else
              self.reg(v) if isinstance(v, ConstInt) else None for v in args]
        if None in rs or not any(isinstance(v, Local) for v in args):
            return None
        return rs

    @staticmethod
    def _icmp_scalar(pred, w, a, b, d):
        if pred == "eq":
            def f(fr):
                R, S = fr.R, fr.S
                R[d] = 1 if R[a] == R[b] else 0
                sa, sb = S[a], S[b]
                S[d] = (sa or sb) if not (sa and sb) else comb(sa, sb)
        elif pred == "ne":
            def f(fr):
                R, S = fr.R, fr.S
                R[d] = 1 if R[a] != R[b] else 0
                sa, sb = S[a], S[b]
                S[d] = (sa or sb) if not (sa and sb) else comb(sa, sb)
        elif pred == "ult":
            def f(fr):
                R, S = fr.R, fr.S
                R[d] = 1 if R[a] < R[b] else 0
                sa, sb = S[a], S[b]
                S[d] = (sa or sb) if not (sa and sb) else comb(sa, sb)
        elif pred == "slt":
            w1 = w - 1
            ww = 1 << w

            def f(fr):
                R, S = fr.R, fr.S
                x, y = R[a], R[b]
                if x >> w1:
                    x -= ww
                if y >> w1:
                    y -= ww
                R[d] = 1 if x < y else 0
                sa, sb = S[a], S[b]
                S[d] = (sa or sb) if not (sa and sb) else comb(sa, sb)
        else:
            cmp = make_icmp_fn(pred, w)

            def f(fr):
                R, S = fr.R, fr.S
                R[d] = cmp(R[a], R[b])
                sa, sb = S[a], S[b]
                S[d] = (sa or sb) if not (sa and sb) else comb(sa, sb)
        return f

    def c_fcmp(self, ins, cb):
        aty = self.L.resolve(ins.args[0].ty)
        a, b = self.reg(ins.args[0]), self.reg(ins.args[1])
        d = self.dst(ins)
        kind = (self.L.resolve(aty.elem) if isinstance(aty, VecType) else aty).kind
        cmp = make_fcmp_fn(ins.pred, _ftz_needed(self.M, kind))
        if isinstance(aty, VecType):
            return vec_map2(lambda x, y: (cmp(x, y), None), a, b, d, aty.n)

        def f(fr):
            R, S = fr.R, fr.S
            R[d] = cmp(R[a], R[b])
            sa, sb = S[a], S[b]
            S[d] = (sa or sb) if not (sa and sb) else comb(sa, sb)
        return f

    # =================================================================== select / phi-like
    def c_select(self, ins, cb):
        c, a, b = (self.reg(x) for x in ins.args)
        d = self.dst(ins)
        cty = self.L.resolve(ins.args[0].ty)
        if isinstance(cty, VecType):
            n = cty.n

            def f(fr):
                R, S = fr.R, fr.S
                cs, xs, ys = R[c], R[a], R[b]
                sc, sa, sb = S[c], S[a], S[b]
                out, sh = [], []
                for i in range(n):
                    ci = cs[i]
                    s = lane(sc, i)
                    if s.__class__ is Bad:
                        out.append(xs[i] if ci else ys[i])
                        sh.append(s)
                        continue
                    out.append(xs[i] if ci else ys[i])
                    sv = lane(sa, i) if ci else lane(sb, i)
                    sh.append(comb(sv, s) if s else sv)
                R[d] = tuple(out)
                S[d] = pack_lanes(sh)
            return f

        def f(fr):
            R, S = fr.R, fr.S
            sc = S[c]
            if R[c]:
                R[d] = R[a]
                sv = S[a]
            else:
                R[d] = R[b]
                sv = S[b]
            if sc:
                if sc.__class__ is Bad:
                    sv = sc
                elif sv.__class__ is tuple:
                    sv = taint_shadow(sv)
                else:
                    sv = comb(sv, sc)
            S[d] = sv
        return f

    def c_freeze(self, ins, cb):
        a, d = self.reg(ins.args[0]), self.dst(ins)

        def f(fr):
            fr.R[d] = fr.R[a]
            s = fr.S[a]
            if s:
                s = _freeze_shadow(s)
            fr.S[d] = s
        return f

    # =================================================================== casts
    def c_zext(self, ins, cb):
        a, d = self.reg(ins.args[0]), self.dst(ins)

        def f(fr):
            fr.R[d] = fr.R[a]
            fr.S[d] = fr.S[a]
        return f

    def c_sext(self, ins, cb):
        a, d = self.reg(ins.args[0]), self.dst(ins)
        sty = self.L.resolve(ins.args[0].ty)
        dty = self.L.resolve(ins.ty)
        if isinstance(sty, VecType):
            w1 = self.L.resolve(sty.elem).bits
            w2 = self.L.resolve(dty.elem).bits
            ext = ((1 << w2) - 1) ^ ((1 << w1) - 1)
            hb = w1 - 1

            def f(fr):
                fr.R[d] = tuple((x | ext) if x >> hb else x for x in fr.R[a])
                fr.S[d] = fr.S[a]
            return f
        w1, w2 = sty.bits, dty.bits
        ext = ((1 << w2) - 1) ^ ((1 << w1) - 1)
        hb = w1 - 1

        def f(fr):
            x = fr.R[a]
            fr.R[d] = (x | ext) if x >> hb else x
            fr.S[d] = fr.S[a]
        return f

    def c_trunc(self, ins, cb):
        a, d = self.reg(ins.args[0]), self.dst(ins)
        dty = self.L.resolve(ins.ty)
        if isinstance(dty, VecType):
            m = (1 << self.L.resolve(dty.elem).bits) - 1

            def f(fr):
                fr.R[d] = tuple(x & m for x in fr.R[a])
                fr.S[d] = fr.S[a]
            return f
        m = (1 << dty.bits) - 1
        po = self._part_op(ins)
        if po is not None and self._exact_part(ins.args[0]):
            def f(fr):
                fr.R[d] = fr.R[a] & m
                s = fr.S[a]
                fr.S[d] = part_shadow(s, *po) if s.__class__ is Bad else s
            return f

        def f(fr):
            fr.R[d] = fr.R[a] & m
            fr.S[d] = fr.S[a]
        return f

    def _part_op(self, ins):
        """(keep, shift, fill, sign) for part_shadow when `ins` is a scalar trunc, or an and /
        lshr / ashr with a constant that does not make it poison; else None."""
        op = ins.op
        if op not in ("trunc", "and", "lshr", "ashr") or ins.flags:
            return None
        ty = self.L.resolve(ins.ty)
        if not isinstance(ty, IntType):
            return None
        w = ty.bits
        m = (1 << w) - 1
        if op == "trunc":
            return m, 0, 0, 0
        k = _int_splat(ins.args[1])
        if k is None:
            return None
        k &= m
        if op == "and":
            return k, 0, 0, 0
        if k >= w:
            return None
        return m & ~((1 << k) - 1), k, m & ~((1 << (w - k)) - 1) if op == "ashr" else 0, w - 1

    def _exact_part(self, v):
        """The Bad.part in v's register is exact: v is an integer load, or a zext or a
        _part_op instruction (each compiled to update the part) of such a value."""
        while isinstance(v, Local):
            d = self.defs.get(v.name)
            if d is None:
                return False
            ins = d[0]
            if ins.op == "load":
                return isinstance(self.L.resolve(ins.ty), IntType)
            if ins.op == "zext":
                if ins.flags or not isinstance(self.L.resolve(ins.ty), IntType):
                    return False
            elif self._part_op(ins) is None:
                return False
            v = ins.args[0]
        return False

    def c_ptrtoint(self, ins, cb):
        dty = self.L.resolve(ins.ty)
        if isinstance(dty, VecType):
            raise Unsupported("vector ptrtoint")
        a, d = self.reg(ins.args[0]), self.dst(ins)
        m = (1 << dty.bits) - 1

        def f(fr):
            p = fr.R[a]
            fr.R[d] = p & m
            s = fr.S[a]
            if p >> PTR_SHIFT >= RAW_UIDS:      # an interpreter address, not the GPU's
                s = taint_shadow(s)
            fr.S[d] = s
        return f

    def _ptrtoint_src(self, v, bits=0):
        """Register of the pointer that operand v is the ptrtoint of (to at least `bits`
        bits), else None."""
        d = self.defs.get(v.name) if isinstance(v, Local) else None
        if d is None or d[0].op != "ptrtoint" or self.L.resolve(d[0].ty).bits < bits:
            return None
        return self.reg(d[0].args[0])

    def c_inttoptr(self, ins, cb):
        return self.c_zext(ins, cb)

    def c_addrspacecast(self, ins, cb):
        return self.c_zext(ins, cb)

    def c_bitcast(self, ins, cb):
        sty = self.L.resolve(ins.args[0].ty)
        dty = self.L.resolve(ins.ty)
        a, d = self.reg(ins.args[0]), self.dst(ins)
        if isinstance(sty, PtrType) and isinstance(dty, PtrType):
            return self.c_zext(ins, cb)
        if sty == dty:
            return self.c_zext(ins, cb)
        # reinterpretation through bytes
        sc, dc = self.M.codec(sty), self.M.codec(dty)
        if sc.size != dc.size:
            raise Unsupported(f"bitcast {sty} -> {dty} with different sizes")
        for a_t, b_t in ((sty, dty), (dty, sty)):
            if isinstance(a_t, VecType) and isinstance(b_t, IntType):
                ae = self.L.resolve(a_t.elem)
                if isinstance(ae, IntType) and ae.bits == 1 and a_t.n != b_t.bits:
                    raise Unsupported(f"bitcast {sty} -> {dty} with different bit sizes")
        n = sc.size
        dvec = isinstance(dty, VecType)
        dn = dty.n if dvec else 1
        svec = isinstance(sty, VecType)
        sn = sty.n if svec else 1

        # the bits of an arithmetic NaN are APPROX (fp.arith_nan), unless only NaN tests see them
        se, de = (self.L.resolve(t.elem) if isinstance(t, VecType) else t for t in (sty, dty))
        nan = isinstance(se, FloatType) and not (
            isinstance(de, IntType) and de.bits == se.bits and self._nan_tests_only(ins.res, se.kind, de.bits))

        if dvec and isinstance(sty, IntType) and isinstance(de, IntType) and self._exact_part(ins.args[0]):
            eb = de.bits
            pos = [(((1 << eb) - 1) << i * eb, i * eb, 0, 0) for i in range(dn)]

            def f(fr):
                buf = bytearray(n)
                sc.encode(fr.R[a], buf, 0)
                fr.R[d] = dc.decode(buf, 0)
                s = fr.S[a]
                if s.__class__ is Bad and s.part is not None:   # lanes of initialised bits
                    s = pack_lanes([part_shadow(s, *po) for po in pos])
                fr.S[d] = s
            return f

        def f(fr):
            buf = bytearray(n)
            x = fr.R[a]
            sc.encode(x, buf, 0)
            fr.R[d] = dc.decode(buf, 0)
            s = fr.S[a]
            if nan and fp.arith_nan(x):
                s = approx_shadow(s)
            if s:
                if s.__class__ is tuple:
                    if dvec and sn == dn:
                        pass
                    elif dvec and dn % sn == 0:
                        k = dn // sn
                        s = tuple(s[i // k] for i in range(dn))
                    elif dvec and sn % dn == 0:
                        k = sn // dn
                        s = pack_lanes([summarize(tuple(s[i * k:(i + 1) * k])) for i in range(dn)])
                    else:
                        s = summarize(s)
            fr.S[d] = s
        return f

    def _float_cast(self, ins, conv):
        sty = self.L.resolve(ins.args[0].ty)
        dty = self.L.resolve(ins.ty)
        a, d = self.reg(ins.args[0]), self.dst(ins)
        if isinstance(sty, VecType):
            sfn = conv(self.L.resolve(sty.elem), self.L.resolve(dty.elem))
            M = self.M
            line = ins.line

            def f(fr):
                out, sh = [], []
                s0 = fr.S[a]
                for i, x in enumerate(fr.R[a]):
                    r, msg = sfn(x)
                    s = lane(s0, i)
                    if msg is not None and s.__class__ is not Bad:
                        s = Bad("int-overflow", line, is_tainted(s), msg, M.tid_of(fr))
                    out.append(r)
                    sh.append(s)
                fr.R[d] = tuple(out)
                fr.S[d] = pack_lanes(sh)
            return f
        sfn = conv(sty, dty)
        M = self.M
        line = ins.line

        def f(fr):
            r, msg = sfn(fr.R[a])
            fr.R[d] = r
            s = fr.S[a]
            if msg is not None and s.__class__ is not Bad:
                s = Bad("int-overflow", line, is_tainted(s), msg, M.tid_of(fr))
            fr.S[d] = s
        return f

    def c_fpext(self, ins, cb):
        ftz = self.M.ftz

        cn = fp.canon

        def conv(st, dt):
            if ftz and st.kind == "float":
                return lambda x: (cn(float(fp.ftz32(x))), None)
            return lambda x: (cn(float(x)), None)
        return self._float_cast(ins, conv)

    def c_fptrunc(self, ins, cb):
        ftz = self.M.ftz

        def conv(st, dt):
            rnd = fp.ROUND[dt.kind]
            fzi = ftz and st.kind == "float"
            fzo = ftz and dt.kind == "float"
            z = fp.ftz32
            if fzi or fzo:
                return lambda x: ((z(rnd(z(x) if fzi else x)) if fzo else rnd(z(x) if fzi else x)),
                                  None)
            return lambda x: (rnd(x), None)
        f = self._float_cast(ins, conv)
        from .intrinsics import approx, minmax_const_operand
        t = self.L.resolve(ins.ty)
        t = self.L.resolve(t.elem) if isinstance(t, VecType) else t
        if getattr(t, "kind", None) == "half" and minmax_const_operand(self, ins.args[0]):
            return approx(f, self.dst(ins))     # half(min(c, x)): docs/apple-gpu.md 4.1
        return f

    def c_sitofp(self, ins, cb):
        def conv(st, dt):
            w, k = st.bits, dt.kind
            if w == 64 and k == "half":
                return lambda x: (fp.s64_to_half(sext(x, 64)), None)
            return lambda x: (fp.int_to_float(sext(x, w), k), None)
        f = self._float_cast(ins, conv)
        L = self.L

        def elem(ty):
            t = L.resolve(ty)
            return L.resolve(t.elem) if isinstance(t, VecType) else t
        if elem(ins.ty).kind == "half" and elem(ins.args[0].ty).bits == 64:
            from .intrinsics import approx_when  # docs/apple-gpu.md 4.7
            f = approx_when(f, self.dst(ins), self.reg(ins.args[0]),
                            lambda x: fp.s64_half_inf(sext(x, 64)))
        return f

    def c_uitofp(self, ins, cb):
        def conv(st, dt):
            k = dt.kind
            return lambda x: (fp.int_to_float(x, k), None)
        return self._float_cast(ins, conv)

    def c_fptosi(self, ins, cb):
        def conv(st, dt):
            w = dt.bits
            lo, hi = -(1 << (w - 1)), (1 << (w - 1)) - 1
            m = (1 << w) - 1

            def g(x):
                v = fp.float_to_int_exact(x)
                if v is None or v < lo or v > hi:
                    return (v & m if v is not None else 0), "fptosi out of range"
                return v & m, None
            return g
        return self._float_cast(ins, conv)

    def c_fptoui(self, ins, cb):
        def conv(st, dt):
            w = dt.bits
            m = (1 << w) - 1

            def g(x):
                v = fp.float_to_int_exact(x)
                if v is None or v < 0 or v > m:
                    return (v & m if v is not None else 0), "fptoui out of range"
                return v, None
            return g
        return self._float_cast(ins, conv)

    # =================================================================== GEP
    def c_getelementptr(self, ins, cb):
        M = self.M
        L = self.L
        base = self.reg(ins.args[0])
        d = self.dst(ins)
        bty = L.resolve(ins.args[0].ty)
        if isinstance(bty, VecType):
            raise Unsupported("vector getelementptr")
        const_off, var = self.M.gep_terms(ins.extra["src_ty"], ins.args[1:], self)
        inb = "inbounds" in ins.flags
        line = ins.line
        allocs = M.allocs
        nvar = len(var)
        if nvar == 1:
            (r1, w1, sc1) = var[0]
            hb1 = w1 - 1
            ww1 = 1 << w1

            def f(fr):
                R, S = fr.R, fr.S
                x = R[r1]
                if x >> hb1:
                    x -= ww1
                bv = R[base]
                q = bv + const_off + x * sc1
                sa, sb = S[base], S[r1]
                sh = (sa or sb) if not (sa and sb) else comb(sa, sb)
                if (q ^ bv) >> 40:
                    q, sh = _gep_far(bv, q, sh)
                R[d] = q
                if inb:
                    try:
                        al = allocs[q >> 40]
                        o = q - al.base
                        ok = 0 <= o <= al.size and q > 0
                    except IndexError:
                        ok = False
                    if not ok and sh.__class__ is not Bad:
                        sh = M.gep_oob(fr, q, line, sh)
                S[d] = sh
            return f

        def f(fr):
            R, S = fr.R, fr.S
            bv = R[base]
            q = bv + const_off
            sh = S[base]
            for (r, w, sc) in var:
                x = R[r]
                if x >> (w - 1):
                    x -= 1 << w
                q += x * sc
                s2 = S[r]
                if s2:
                    sh = comb(sh, s2)
            if (q ^ bv) >> 40:
                q, sh = _gep_far(bv, q, sh)
            R[d] = q
            if inb and nvar or (inb and const_off):
                try:
                    al = allocs[q >> 40]
                    o = q - al.base
                    ok = 0 <= o <= al.size and q > 0
                except IndexError:
                    ok = False
                if not ok and sh.__class__ is not Bad:
                    sh = M.gep_oob(fr, q, line, sh)
            S[d] = sh
        return f

    # =================================================================== memory
    def c_alloca(self, ins, cb):
        M = self.M
        aty = ins.extra["alloc_ty"]
        sz = self.L.alloc_size(aty)
        d = self.dst(ins)
        cnt = self.reg(ins.args[0]) if ins.args else None
        name = f"alloca %{ins.res} ({aty}) in {self.fn.name}"
        align = ins.extra.get("align") or 1

        def f(fr):
            n = sz
            if cnt is not None:
                n = sz * fr.R[cnt]
            a = M.new_alloca(n, name, align)
            if fr.allocas is None:
                fr.allocas = []
            fr.allocas.append(a)
            fr.R[d] = a.base
            fr.S[d] = 0
        return f

    def c_load(self, ins, cb):
        return self.M.make_load(self, ins)

    def c_store(self, ins, cb):
        return self.M.make_store(self, ins)

    # =================================================================== vectors / aggregates
    def c_extractelement(self, ins, cb):
        v, ix, d = self.reg(ins.args[0]), self.reg(ins.args[1]), self.dst(ins)
        n = self.L.resolve(ins.args[0].ty).n
        line = ins.line

        def f(fr):
            R, S = fr.R, fr.S
            i = R[ix]
            si = S[ix]
            if i >= n:
                R[d] = 0
                S[d] = Bad("undef", line, is_tainted(si), "extractelement index out of range")
                return
            R[d] = R[v][i]
            s = lane(S[v], i)
            if si:
                s = comb(s, si)
            S[d] = s
        return f

    def c_insertelement(self, ins, cb):
        v = self.reg(ins.args[0])
        e = self.reg(ins.args[1])
        ix = self.reg(ins.args[2])
        d = self.dst(ins)
        n = self.L.resolve(ins.args[0].ty).n
        line = ins.line

        def f(fr):
            R, S = fr.R, fr.S
            i = R[ix]
            si = S[ix]
            if i >= n:
                R[d] = R[v]
                S[d] = tuple([Bad("undef", line, is_tainted(si), "insertelement index OOB")] * n)
                return
            t = list(R[v])
            t[i] = R[e]
            R[d] = tuple(t)
            sv = S[v]
            se = S[e]
            if si:
                se = comb(se, si)
            if not sv and not se:
                S[d] = 0
            else:
                ls = lanes(sv, n)
                ls[i] = se
                S[d] = pack_lanes(ls)
        return f

    def c_shufflevector(self, ins, cb):
        a, b, d = self.reg(ins.args[0]), self.reg(ins.args[1]), self.dst(ins)
        n1 = self.L.resolve(ins.args[0].ty).n
        n2 = self.L.resolve(ins.args[1].ty).n
        mask = list(ins.extra["mask"])
        line = ins.line
        und = Bad("undef", line, False, "undef shufflevector lane")
        ety = self.L.resolve(ins.args[0].ty).elem
        z = zero_value(self.L, ety)
        idx = [m if m >= 0 else n1 + n2 for m in mask]
        has_undef = any(m < 0 for m in mask)
        if len(idx) == 1:
            i0 = idx[0]

            def get(t):
                return (t[i0],)
        else:
            get = itemgetter(*idx)
        zt = (z,)
        ut = (und,)
        runs = _shuffle_runs(idx, n1, n2)
        f = _fragment_shuffle(runs, a, b, d, zt, ut)
        if f is not None:
            return f
        if len(runs) <= 4:
            # few runs (e.g. the simdgroup_matrix fragment shuffles <64> <- <2>, <2> <- <64>,
            # and <64> <- 2 lanes of one + 62 of the other): tuple slices, no 129-lane concat
            zf, uf = zt * len(idx), ut * len(idx)

            def f(fr):
                R, S = fr.R, fr.S
                va, vb = R[a], R[b]
                out = ()
                for src, lo, hi in runs:
                    out += va[lo:hi] if src == 0 else vb[lo:hi] if src == 1 else zf[lo:hi]
                R[d] = out
                sa, sb = S[a], S[b]
                if not sa and not sb and not has_undef:
                    S[d] = 0
                    return
                sh = ()
                for src, lo, hi in runs:
                    if src == 2:
                        sh += uf[lo:hi]
                        continue
                    s = sa if src == 0 else sb
                    sh += s[lo:hi] if s.__class__ is tuple else (s,) * (hi - lo)
                S[d] = sh if (has_undef or any(sh)) else 0
            return f

        def f(fr):
            R, S = fr.R, fr.S
            R[d] = get(R[a] + R[b] + zt)
            sa, sb = S[a], S[b]
            if not sa and not sb and not has_undef:
                S[d] = 0
                return
            la = sa if sa.__class__ is tuple else (sa,) * n1
            lb = sb if sb.__class__ is tuple else (sb,) * n2
            sh = get(la + lb + ut)
            S[d] = sh if (has_undef or any(sh)) else 0
        return f

    def c_extractvalue(self, ins, cb):
        a, d = self.reg(ins.args[0]), self.dst(ins)
        idx = list(ins.extra["indices"])

        def f(fr):
            v = fr.R[a]
            s = fr.S[a]
            for i in idx:
                v = v[i]
                s = lane(s, i)
            fr.R[d] = v
            fr.S[d] = s
        return f

    def c_insertvalue(self, ins, cb):
        a, e, d = self.reg(ins.args[0]), self.reg(ins.args[1]), self.dst(ins)
        idx = list(ins.extra["indices"])
        aty = self.L.resolve(ins.args[0].ty)
        L = self.L

        def nfields(t):
            t = L.resolve(t)
            return len(t.fields) if isinstance(t, StructType) else t.n

        def sub(t, i):
            t = L.resolve(t)
            return t.fields[i] if isinstance(t, StructType) else t.elem

        def ins_rec(v, s, t, path, ev, es):
            i = path[0]
            n = nfields(t)
            vl = list(v)
            sl = lanes(s, n)
            if len(path) == 1:
                vl[i] = ev
                sl[i] = es
            else:
                vl[i], sl[i] = ins_rec(v[i], sl[i], sub(t, i), path[1:], ev, es)
            return tuple(vl), pack_lanes(sl)

        def f(fr):
            fr.R[d], fr.S[d] = ins_rec(fr.R[a], fr.S[a], aty, idx, fr.R[e], fr.S[e])
        return f

    # =================================================================== control flow
    def edge(self, src_cb, label):
        """Return (target CBlock, moves) for the edge src -> label."""
        tgt = self.blocks[label]
        moves = tgt.phi_moves.get(src_cb.label, [])
        return tgt, moves

    def make_jump(self, src_cb, label):
        tgt, moves = self.edge(src_cb, label)
        if not moves:
            return tgt, None
        if len(moves) == 1:
            (md, ms), = moves

            def mv(fr):
                fr.R[md] = fr.R[ms]
                s = fr.S[ms]
                if fr.th.pt:
                    s = taint_shadow(s)
                fr.S[md] = s
            return tgt, mv
        ds = [m[0] for m in moves]
        ss = [m[1] for m in moves]
        if ds == list(range(ds[0], ds[0] + len(ds))):
            # the phis of a block have consecutive registers: one slice assignment each for
            # values and shadows (the sources are all read first: a parallel move)
            lo, hi = ds[0], ds[0] + len(ds)
            get = itemgetter(*ss)

            def mv(fr):
                R, S = fr.R, fr.S
                R[lo:hi] = get(R)
                if fr.th.pt:
                    S[lo:hi] = [taint_shadow(s) for s in get(S)]
                else:
                    S[lo:hi] = get(S)
            return tgt, mv

        def mv(fr):
            R, S = fr.R, fr.S
            vals = [R[s] for s in ss]
            shs = [S[s] for s in ss]
            if fr.th.pt:
                shs = [taint_shadow(s) for s in shs]
            for dd, v, s in zip(ds, vals, shs):
                R[dd] = v
                S[dd] = s
        return tgt, mv

    def c_br(self, ins, cb):
        tgt, mv = self.make_jump(cb, ins.extra["target"])
        if mv is None:
            return lambda fr: tgt

        def f(fr):
            mv(fr)
            return tgt
        return f

    def c_condbr(self, ins, cb):
        c = self.reg(ins.args[0])
        t, mt = self.make_jump(cb, ins.extra["true"])
        e, me = self.make_jump(cb, ins.extra["false"])
        M = self.M
        line = ins.line

        def f(fr):
            sc = fr.S[c]
            if sc:
                M.branch_shadow(fr, sc, line, cb)
            if fr.R[c]:
                if mt is not None:
                    mt(fr)
                return t
            if me is not None:
                me(fr)
            return e
        return f

    def c_switch(self, ins, cb):
        c = self.reg(ins.args[0])
        dflt = self.make_jump(cb, ins.extra["default"])
        w = self.L.resolve(ins.args[0].ty).bits
        m = (1 << w) - 1
        table = {}
        for val, lab in ins.extra["cases"]:
            table.setdefault(val & m, self.make_jump(cb, lab))
        M = self.M
        line = ins.line

        def f(fr):
            sc = fr.S[c]
            if sc:
                M.branch_shadow(fr, sc, line, cb)
            tgt, mv = table.get(fr.R[c], dflt)
            if mv is not None:
                mv(fr)
            return tgt
        return f

    def c_ret(self, ins, cb):
        r = self.reg(ins.args[0]) if ins.args else None
        M = self.M

        def f(fr):
            return M.do_ret(fr, r)
        return f

    def c_unreachable(self, ins, cb):
        M = self.M
        line = ins.line

        def f(fr):
            M.report_unreachable(fr, line)
            return EXIT
        return f

    # =================================================================== calls
    def c_call(self, ins, cb):
        callee = ins.extra.get("callee")
        if callee is None:
            raise Unsupported("indirect call")
        fn = self.M.module.functions.get(callee)
        d = self.regs.get(ins.res, -1) if ins.res is not None else -1
        if fn is not None and not fn.is_decl:
            M = self.M
            argregs = [self.reg(a) for a in ins.args]

            def f(fr):
                return M.do_call(fr, callee, argregs, d)
            return f
        from .intrinsics import make_intrinsic
        return make_intrinsic(self, ins, callee, d)

    # LLVM atomics (not used by MLX AIR, kept minimal)
    def c_fence(self, ins, cb):
        from .intrinsics import _llvm_sem
        M = self.M
        o = _llvm_sem(ins)[0]

        def f(fr):
            M.sync_fence(fr.th, 3, o, 3, True)
        return f

    def c_atomicrmw(self, ins, cb):
        from .intrinsics import make_llvm_atomicrmw
        return make_llvm_atomicrmw(self, ins)

    def c_cmpxchg(self, ins, cb):
        from .intrinsics import make_llvm_cmpxchg
        return make_llvm_cmpxchg(self, ins)


# =========================================================================== helpers

CONTRACT = frozenset(("contract", "fast"))     # fast-math flags that let the back end fuse
_STORE_CALL = re.compile(r"air\.atomic\.(global|local)\.store\.i(8|16|32)$")


def _flag_reads(fn):
    """Test-and-set of a flag: `if (flag[i] == C) store(flag[i], K)` with K a constant and
    nothing else under the branch (PyTorch nightly isin_mark_sorted). A plain read of at most
    4 aligned bytes there races only harmlessly with the same store of another thread: every
    store writes K and the read only decides whether to store K again. Returns {load line:
    store line} (Machine._conflict reports such a pair SUSPECT)."""
    uses, blocks = {}, {b.label: b for b in fn.blocks}
    for b in fn.blocks:
        for i in b.instrs:
            vals = list(i.args) + [v for v, _ in i.extra.get("incoming", ())]
            for v in vals:
                if isinstance(v, Local):
                    uses[v.name] = uses.get(v.name, 0) + 1
    out = {}
    for b in fn.blocks:
        t = b.instrs[-1]
        if t.op != "condbr" or not isinstance(t.args[0], Local) or uses.get(t.args[0].name) != 1:
            continue
        defs = {i.res: i for i in b.instrs if i.res is not None}
        c = defs.get(t.args[0].name)
        if c is None or c.op != "icmp" or c.pred not in ("eq", "ne"):
            continue
        ld = next((defs.get(v.name) for v in c.args if isinstance(v, Local)), None)
        if (ld is None or ld.op != "load" or "volatile" in ld.flags or uses.get(ld.res) != 1
                or not any(isinstance(v, ConstInt) for v in c.args)
                or not isinstance(ld.ty, IntType) or ld.ty.bits > 32
                or (ld.extra.get("align") or 0) * 8 < ld.ty.bits):
            continue
        ptr = ld.args[0]
        for side, other in ((t.extra["true"], t.extra["false"]), (t.extra["false"], t.extra["true"])):
            sb = blocks.get(side)
            if sb is None or len(sb.instrs) != 2:
                continue
            st, br = sb.instrs
            if br.op != "br" or br.extra.get("target") != other:
                continue
            if st.op == "call" and _STORE_CALL.match(st.extra.get("callee") or ""):
                p, v = st.args[0], st.args[1]
            elif st.op == "store" and "volatile" not in st.flags:
                v, p = st.args[0], st.args[1]
            else:
                continue
            if p == ptr and isinstance(v, ConstInt) and v.ty == ld.ty:
                out[ld.line] = st.line
    return out


_ATOMIC_LOAD = re.compile(r"air\.(atomic\.\w+\.load|load\.(?:system|device)_coherent)")
_READ_ONLY = re.compile(r"(^|[._])load([._]|$)")    # intrinsics whose pointer arguments are read
_TEX_READ = re.compile(
    r"air\.(read|sample|sample_compare|gather|gather_compare|get_\w+|is_null|fence|atomic_load_explicit)_(?:texture|depth)"
)  # no texture write
# instructions without side effects whose closures may run on a copy of a frame (address
# computations of may-write sets; division is left out: it reports a zero divisor)
_PURE = frozenset(("getelementptr", "bitcast", "addrspacecast", "ptrtoint", "inttoptr", "zext",
                   "sext", "trunc", "add", "sub", "mul", "shl", "lshr", "ashr", "and", "or",
                   "xor", "icmp", "select"))


_GARBAGE_THROUGH_FREEZE = ("inactive", "stale", "race")


def _gep_far(b, q, sh):
    """Address q = b + offset of a GEP that left the 2^40-byte window of its base address b.
    The GPU adds modulo 2^64. Leaving (or entering) the window of a modelled allocation gives
    WILD with a tainted shadow: the GPU address is far outside the base's allocation and not
    inside the allocation of a neighbouring uid; where it points is unknown."""
    q = b + ((q - b + (1 << 63)) & M64) - (1 << 63)
    ub, uq = b >> PTR_SHIFT, q >> PTR_SHIFT
    if ub == uq or (0 <= ub < RAW_UIDS and 0 <= uq < RAW_UIDS):    # raw addresses are exact
        return q, sh
    return WILD, taint_shadow(sh)


def _gpu_addr(unbound, allocs, p):
    """Address p as the GPU sees it when p points into an unbound buffer argument: Metal passes
    address 0 for a buffer index nothing was bound to, so p is its offset from 0 (a raw address).
    Kernels test `ptr == nullptr` for optional buffers (PyTorch layer_norm backward's `part`)."""
    u = p >> PTR_SHIFT
    if u in unbound:
        return p - allocs[u].base
    return p


def _addr_exact(allocs, p, q, eq):
    """True if comparing addresses p and q (eq: for equality only) gives the GPU's answer
    whatever the GPU addresses of the allocations: both in one allocation, both raw values
    (not interpreter addresses), a small integer (null) against a pointer into a buffer, or,
    for equality, pointers strictly inside two different allocations."""
    up, uq = p >> PTR_SHIFT, q >> PTR_SHIFT
    if up > uq:
        p, q, up, uq = q, p, uq, up
    if up < 0:
        return False                    # WILD
    if uq < RAW_UIDS or up == uq:
        return True
    try:
        b = allocs[uq]
    except IndexError:
        return False
    ob = q - b.base
    if up < RAW_UIDS:
        return p < RAW_LO and b.kind in ("buffer", "bytes", "global") and b.space in (1, 2) \
            and 0 <= ob <= b.size
    a = allocs[up]
    return eq and a.store_id != b.store_id and 0 <= p - a.base < a.size and 0 <= ob < b.size


def _freeze_shadow(s):
    """`freeze` stops LLVM poison/undef (it picks an arbitrary but fixed value), so those Bad
    kinds become plain taint. A value read from an inactive SIMD lane, or from MTLBuffer bytes
    outside the bound tensor, is not LLVM poison but garbage the hardware returns: freezing it
    keeps the garbage, so the Bad survives (PyTorch Inductor's emulated 64-bit
    simd_prod/simd_max freeze the accumulator at the top of every shuffle iteration; dropping
    the Bad there hid pytorch/pytorch#207536). So does the value of a racing read."""
    c = s.__class__
    if c is Bad:
        return s if s.kind in _GARBAGE_THROUGH_FREEZE else 1
    if c is tuple:
        return pack_lanes([_freeze_shadow(x) if x else 0 for x in s])
    return s


def _scalar_map2(g, a, b, d):
    """Binary op without poison generation on scalars: g(x, y) -> value."""
    def f(fr):
        R, S = fr.R, fr.S
        R[d] = g(R[a], R[b])
        sa, sb = S[a], S[b]
        S[d] = (sa or sb) if not (sa and sb) else comb(sa, sb)
    return f


def vec_map2(fn, a, b, d, n, mul=False):
    """Lane-wise binary op without poison generation (fn returns (value, msg)); `mul`: a float
    product, whose shadow is mul_shadow."""
    def f(fr):
        R, S = fr.R, fr.S
        xs, ys = R[a], R[b]
        R[d] = tuple(fn(xs[i], ys[i])[0] for i in range(n))
        sa, sb = S[a], S[b]
        if not sa and not sb:
            S[d] = 0
        elif mul:
            S[d] = pack_lanes([mul_shadow(xs[i], lane(sa, i), ys[i], lane(sb, i)) for i in range(n)])
        elif sa.__class__ is not tuple and sb.__class__ is not tuple:
            S[d] = comb(sa, sb)
        else:
            S[d] = pack_lanes([comb(lane(sa, i), lane(sb, i)) for i in range(n)])
    return f


def part_shadow(s, keep, shift, fill, sign):
    """Shadow of ((x & keep) >> shift) | (fill if bit `sign` of x is set) (trunc, and, lshr,
    ashr) for a value x of shadow s whose Bad.part is exact: no Bad when every bit it keeps
    was initialised (LangRef: only the uninitialised bits of a load are undefined)."""
    if s.part is None:
        return s
    u, t = s.part
    nu, nt = (u & keep) >> shift, (t & keep) >> shift
    if fill:
        if u >> sign & 1:
            nu |= fill
        if t >> sign & 1:
            nt |= fill
    if not nu:
        return 1 if s.taint or nt else 0
    if nu == u and nt == t:
        return s
    return Bad(s.kind, s.line, s.taint, s.msg, s.th, s.addr, s.loc, (nu, nt), bool(nt))


def make_part_binop(op, w, a, d, po):
    """Closure of a plain and / lshr / ashr with the constant of po (FnCompiler._part_op) whose
    first operand's Bad.part is exact; it keeps the result's part exact."""
    keep, k = po[0], po[1]
    if op == "and":
        def f(fr):
            R, S = fr.R, fr.S
            R[d] = R[a] & keep
            s = S[a]
            S[d] = part_shadow(s, *po) if s.__class__ is Bad else s
    elif op == "lshr":
        def f(fr):
            R, S = fr.R, fr.S
            R[d] = R[a] >> k
            s = S[a]
            S[d] = part_shadow(s, *po) if s.__class__ is Bad else s
    else:
        m = (1 << w) - 1
        sb = 1 << (w - 1)

        def f(fr):
            R, S = fr.R, fr.S
            x = R[a]
            R[d] = ((x - (sb << 1) if x & sb else x) >> k) & m
            s = S[a]
            S[d] = part_shadow(s, *po) if s.__class__ is Bad else s
    return f


def _int_splat(v):
    """Value of an integer constant, or of a vector constant whose elements are equal."""
    if isinstance(v, ConstAgg) and v.elems and all(e == v.elems[0] for e in v.elems):
        v = v.elems[0]
    return v.value if isinstance(v, ConstInt) else None


def make_icmp_fn(pred, w):
    w1 = w - 1
    ww = 1 << w

    def s(x):
        return x - ww if x >> w1 else x
    return {
        "eq": lambda x, y: 1 if x == y else 0,
        "ne": lambda x, y: 1 if x != y else 0,
        "ugt": lambda x, y: 1 if x > y else 0,
        "uge": lambda x, y: 1 if x >= y else 0,
        "ult": lambda x, y: 1 if x < y else 0,
        "ule": lambda x, y: 1 if x <= y else 0,
        "sgt": lambda x, y: 1 if s(x) > s(y) else 0,
        "sge": lambda x, y: 1 if s(x) >= s(y) else 0,
        "slt": lambda x, y: 1 if s(x) < s(y) else 0,
        "sle": lambda x, y: 1 if s(x) <= s(y) else 0,
    }[pred]


def make_fcmp_fn(pred, ftz):
    base = {
        "false": lambda x, y: 0,
        "true": lambda x, y: 1,
        "oeq": lambda x, y: 1 if x == y else 0,
        "ogt": lambda x, y: 1 if x > y else 0,
        "oge": lambda x, y: 1 if x >= y else 0,
        "olt": lambda x, y: 1 if x < y else 0,
        "ole": lambda x, y: 1 if x <= y else 0,
        "one": lambda x, y: 1 if (x < y or x > y) else 0,
        "ord": lambda x, y: 1 if (x == x and y == y) else 0,
        "ueq": lambda x, y: 0 if (x < y or x > y) else 1,
        "ugt": lambda x, y: 0 if x <= y else 1,
        "uge": lambda x, y: 0 if x < y else 1,
        "ult": lambda x, y: 0 if x >= y else 1,
        "ule": lambda x, y: 0 if x > y else 1,
        "une": lambda x, y: 1 if x != y else 0,
        "uno": lambda x, y: 1 if (x != x or y != y) else 0,
    }[pred]
    if ftz:
        f32 = fp.ftz32
        return lambda x, y: base(f32(x), f32(y))
    return base


def make_int_scalar_fn(op, flags, w):
    """Pure scalar int op: (x, y) -> (result, poison_msg|None). Division by zero returns
    msg starting with 'div'."""
    m = (1 << w) - 1
    w1 = w - 1
    ww = 1 << w
    nsw = "nsw" in flags
    nuw = "nuw" in flags
    exact = "exact" in flags

    def s(x):
        return x - ww if x >> w1 else x

    if op == "add":
        def g(x, y):
            r = (x + y) & m
            if nuw and x + y > m:
                return r, "add nuw overflow"
            if nsw and ((x ^ r) & (y ^ r)) >> w1:
                return r, "add nsw overflow"
            return r, None
    elif op == "sub":
        def g(x, y):
            r = (x - y) & m
            if nuw and x < y:
                return r, "sub nuw overflow"
            if nsw and ((x ^ y) & (x ^ r)) >> w1:
                return r, "sub nsw overflow"
            return r, None
    elif op == "mul":
        def g(x, y):
            r = (x * y) & m
            if nuw and x * y > m:
                return r, "mul nuw overflow"
            if nsw:
                p = s(x) * s(y)
                if p < -(1 << w1) or p >= (1 << w1):
                    return r, "mul nsw overflow"
            return r, None
    elif op == "and":
        def g(x, y):
            return x & y, None
    elif op == "or":
        def g(x, y):
            return x | y, None
    elif op == "xor":
        def g(x, y):
            return x ^ y, None
    elif op == "shl":
        def g(x, y):
            if y >= w:
                return 0, f"shl by {y} >= {w}"
            r = (x << y) & m
            if nuw and (x << y) >> w:
                return r, "shl nuw overflow"
            if nsw and (s(r) >> y) != s(x):
                return r, "shl nsw overflow"
            return r, None
    elif op == "lshr":
        def g(x, y):
            if y >= w:
                return 0, f"lshr by {y} >= {w}"
            r = x >> y
            if exact and (r << y) != x:
                return r, "lshr exact lost bits"
            return r, None
    elif op == "ashr":
        def g(x, y):
            if y >= w:
                return 0, f"ashr by {y} >= {w}"
            r = (s(x) >> y) & m
            if exact and x & ((1 << y) - 1):
                return r, "ashr exact lost bits"
            return r, None
    elif op == "udiv":
        def g(x, y):
            if y == 0:
                return 0, "div: udiv by zero"
            r = x // y
            if exact and r * y != x:
                return r, "udiv exact has remainder"
            return r, None
    elif op == "urem":
        def g(x, y):
            if y == 0:
                return 0, "div: urem by zero"
            return x % y, None
    elif op == "sdiv":
        def g(x, y):
            if y == 0:
                return 0, "div: sdiv by zero"
            a, b = s(x), s(y)
            if a == -(1 << w1) and b == -1:
                return x, "div: sdiv INT_MIN / -1 overflows"
            q = abs(a) // abs(b)
            if (a < 0) != (b < 0):
                q = -q
            if exact and q * b != a:
                return q & m, "sdiv exact has remainder"
            return q & m, None
    elif op == "srem":
        def g(x, y):
            if y == 0:
                return 0, "div: srem by zero"
            a, b = s(x), s(y)
            if a == -(1 << w1) and b == -1:
                return 0, "div: srem INT_MIN % -1 overflows"
            r = abs(a) % abs(b)
            if a < 0:
                r = -r
            return r & m, None
    else:
        raise Unsupported(f"int op {op}")
    return g


def make_int_binop_closure(M, op, flags, w, a, b, d, line):
    m = (1 << w) - 1
    w1 = w - 1
    nsw = "nsw" in flags
    nuw = "nuw" in flags
    plain = not (nsw or nuw or "exact" in flags)
    if plain and op in ("add", "sub", "mul", "and", "or", "xor"):
        if op == "add":
            def f(fr):
                R, S = fr.R, fr.S
                R[d] = (R[a] + R[b]) & m
                sa, sb = S[a], S[b]
                S[d] = (sa or sb) if not (sa and sb) else comb(sa, sb)
        elif op == "sub":
            def f(fr):
                R, S = fr.R, fr.S
                R[d] = (R[a] - R[b]) & m
                sa, sb = S[a], S[b]
                S[d] = (sa or sb) if not (sa and sb) else comb(sa, sb)
        elif op == "mul":
            def f(fr):
                R, S = fr.R, fr.S
                R[d] = (R[a] * R[b]) & m
                sa, sb = S[a], S[b]
                S[d] = (sa or sb) if not (sa and sb) else comb(sa, sb)
        elif op == "and":
            def f(fr):
                R, S = fr.R, fr.S
                R[d] = R[a] & R[b]
                sa, sb = S[a], S[b]
                S[d] = (sa or sb) if not (sa and sb) else comb(sa, sb)
        elif op == "or":
            def f(fr):
                R, S = fr.R, fr.S
                R[d] = R[a] | R[b]
                sa, sb = S[a], S[b]
                S[d] = (sa or sb) if not (sa and sb) else comb(sa, sb)
        else:
            def f(fr):
                R, S = fr.R, fr.S
                R[d] = R[a] ^ R[b]
                sa, sb = S[a], S[b]
                S[d] = (sa or sb) if not (sa and sb) else comb(sa, sb)
        return f
    if op == "add" and not nsw and nuw:
        def f(fr):
            R, S = fr.R, fr.S
            x = R[a] + R[b]
            r = x & m
            R[d] = r
            sa, sb = S[a], S[b]
            sh = (sa or sb) if not (sa and sb) else comb(sa, sb)
            if x != r and sh.__class__ is not Bad:
                sh = Bad("int-overflow", line, is_tainted(sh), "add nuw overflow", M.tid_of(fr))
            S[d] = sh
        return f
    if op == "add" and nsw:
        def f(fr):
            R, S = fr.R, fr.S
            x, y = R[a], R[b]
            r = (x + y) & m
            R[d] = r
            sa, sb = S[a], S[b]
            sh = (sa or sb) if not (sa and sb) else comb(sa, sb)
            if (((x ^ r) & (y ^ r)) >> w1 or (nuw and x + y > m)) and sh.__class__ is not Bad:
                sh = Bad("int-overflow", line, is_tainted(sh), "add nsw/nuw overflow",
                         M.tid_of(fr))
            S[d] = sh
        return f
    g = make_int_scalar_fn(op, flags, w)
    if op in ("udiv", "sdiv", "urem", "srem"):
        def f(fr):
            R, S = fr.R, fr.S
            sa, sb = S[a], S[b]
            if sb.__class__ is Bad:
                M.report_bad(fr, sb, line, "divisor")
                R[d] = 0
                S[d] = 1
                return
            sh = (sa or sb) if not (sa and sb) else comb(sa, sb)
            r, msg = g(R[a], R[b])
            if msg is not None:
                if msg.startswith("div"):
                    M.report_div(fr, line, msg[5:], div_tainted(sh, msg))
                    sh = 1
                elif sh.__class__ is not Bad:
                    sh = Bad("int-overflow", line, is_tainted(sh), msg, M.tid_of(fr))
            R[d] = r
            S[d] = sh
        return f

    def f(fr):
        R, S = fr.R, fr.S
        r, msg = g(R[a], R[b])
        R[d] = r
        sa, sb = S[a], S[b]
        sh = (sa or sb) if not (sa and sb) else comb(sa, sb)
        if msg is not None and sh.__class__ is not Bad:
            sh = Bad("int-overflow", line, is_tainted(sh), msg, M.tid_of(fr))
        S[d] = sh
    return f


def make_float_scalar_fn(op, kind, ftz):
    rnd = fp.ROUND[kind]
    # bfloat arithmetic is fp32 arithmetic on the GPU: denormal inputs are flushed as well
    # (MEASURED, docs/apple-gpu.md 4.3)
    fz = ftz and kind in ("float", "bfloat")
    f32 = fp.ftz32
    if fz and kind == "float":
        rnd = fp.rz32       # flushed on the exact value (fp.rz32)
    if op == "fadd":
        def h(x, y):
            return rnd(x + y)
    elif op == "fsub":
        def h(x, y):
            return rnd(x - y)
    elif op == "fmul":
        def h(x, y):
            return rnd(x * y)
    elif op == "fdiv":
        def h(x, y):
            return rnd(fp.fdiv64(x, y))
    elif op == "frem":
        def h(x, y):
            return rnd(fp.frem64(x, y))
    else:
        raise Unsupported(op)
    if fz:
        return lambda x, y: (f32(h(f32(x), f32(y))), None)
    return lambda x, y: (h(x, y), None)


def make_float_binop_closure(op, kind, ftz, a, b, d):
    if kind == "float" and op in ("fadd", "fsub", "fmul"):
        A = _A32
        fz = ftz
        cs = _copysign
        FM = FLT_MIN
        if op == "fadd":
            if fz:
                def f(fr):
                    R, S = fr.R, fr.S
                    x, y = R[a], R[b]
                    if -FM < x < FM:
                        x = cs(0.0, x)
                    if -FM < y < FM:
                        y = cs(0.0, y)
                    A[0] = x + y
                    r = A[0]
                    if -FM < r < FM:
                        r = cs(0.0, r)
                    elif r != r:
                        r = NAN
                    R[d] = r
                    sa, sb = S[a], S[b]
                    S[d] = (sa or sb) if not (sa and sb) else comb(sa, sb)
            else:
                def f(fr):
                    R, S = fr.R, fr.S
                    A[0] = R[a] + R[b]
                    r = A[0]
                    R[d] = r if r == r else NAN
                    sa, sb = S[a], S[b]
                    S[d] = (sa or sb) if not (sa and sb) else comb(sa, sb)
            return f
        if op == "fmul":
            if fz:
                def f(fr):
                    R, S = fr.R, fr.S
                    x, y = R[a], R[b]
                    if -FM < x < FM:
                        x = cs(0.0, x)
                    if -FM < y < FM:
                        y = cs(0.0, y)
                    r = x * y         # exact: flushed before rounding (fp.rz32)
                    if -FM < r < FM:
                        r = cs(0.0, r)
                    else:
                        A[0] = r
                        r = A[0]
                        if r != r:
                            r = NAN
                    R[d] = r
                    sa, sb = S[a], S[b]
                    S[d] = mul_shadow(x, sa, y, sb) if (sa or sb) else 0
            else:
                def f(fr):
                    R, S = fr.R, fr.S
                    x, y = R[a], R[b]
                    A[0] = x * y
                    r = A[0]
                    R[d] = r if r == r else NAN
                    sa, sb = S[a], S[b]
                    S[d] = mul_shadow(x, sa, y, sb) if (sa or sb) else 0
            return f
    h = make_float_scalar_fn(op, kind, ftz)
    if op == "fmul":
        def f(fr):
            R, S = fr.R, fr.S
            x, y = R[a], R[b]
            R[d] = h(x, y)[0]
            sa, sb = S[a], S[b]
            S[d] = mul_shadow(x, sa, y, sb) if (sa or sb) else 0
        return f

    def f(fr):
        R, S = fr.R, fr.S
        R[d] = h(R[a], R[b])[0]
        sa, sb = S[a], S[b]
        S[d] = (sa or sb) if not (sa and sb) else comb(sa, sb)
    return f
