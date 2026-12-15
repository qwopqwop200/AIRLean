"""The Python overflow search, as `airlean/overflow.py` ran it until 2026-12-15: the reference
`tests/test_overflow.py` compares the Lean search (`lake exe overflowcheck`, `search` requests;
lean/AIRLean/Overflow/Search.lean) with. Not used by the tool.

The same terms (`airlean.symb.bv`) in the same order as the Lean port, so the same queries to
`symbcheck` and the same reports; see docs/overflow.md for the method. One change from the
production copy: operations of the offset are visited by (line, id, guards), not (line, id) in
the order of a Python set, so that a wrap reachable under two phi choices is queried under the
same one as in Lean (the order of a set of tuples has no counterpart there).
"""
from __future__ import annotations

import mmap
import random
import re
import time
from dataclasses import dataclass
from typing import Optional

from air_ref.ast import (ArrType, ConstAgg, ConstExpr, ConstInt, ConstNull, GlobalRef, IntType, Local, Poison,
                             PtrType, StructType, Undef, Unsupported, VecType, VoidType, ZeroInit)
from airlean.errors import ToolError
from airlean.overflow import KernelResult, lean_definite, lean_run
from sem_ref.layout import Layout
from airlean.symb import bv
from airlean.symb import solver as symb_solver

EXW = 128                       # width of the "exact" bit-vectors (no overflow for the sizes
                                # that can occur: products of three 32-bit values, k * step)
DEFAULT_CAP = 64 << 30          # largest buffer considered (bytes)
# Work limits count solver work, not wall clocks, so a query gives the same answer on a busy
# machine: CaDiCaL's conflicts per query, and per access and per kernel the work symbcheck's
# answers report (airlean.symb.solver: estimated nanoseconds from the CNF size and the
# conflicts a query was allowed when it stopped).
DEFAULT_CONFLICTS = 50_000      # first query of an access (a few seconds)
STEP_CONFLICTS = 20_000         # each query of the minimisation
MIN_WORK = 20_000_000_000       # whole minimisation of one access (about 20 s)
KERNEL_WORK = 150_000_000_000   # one kernel: no new access is started past it (2-3 min)
WALL_CAP_S = 600.0              # one kernel, wall clock: a safety cap only (machine load)
TWO32 = 1 << 32
GROW = ("mul", "shl", "trunc")  # what grows an index past 2^31: named first as the culprit


def _symbcheck(queries, conflicts):
    """symbcheck's answers (lean/SymbCheck.lean) to search queries: exit 4 without a current
    symbcheck and CaDiCaL."""
    from airlean import leanexe
    from airlean.symb import lean
    leanexe.require("symbcheck", "the overflow search (python -m airlean.overflow)")
    if not leanexe.cadical():
        raise ToolError(f"the overflow search needs CaDiCaL: `elan which cadical` failed in lean/ "
                        f"(run `{leanexe.FIX}`)")
    return lean.run(queries, args=("--conflicts", conflicts))


def _signed(x: int, w: int) -> int:
    return x - (1 << w) if x >> (w - 1) & 1 else x

# --------------------------------------------------------------------------- symbolic values


class Meta:
    """What a value depends on: leaves, loop counters, side constraints, narrow ops; under: a
    narrow accumulator followed for one iteration only (no report is not a clean access)."""
    __slots__ = ("leaves", "loops", "side", "ops", "data", "wide", "under")

    def __init__(self, leaves=frozenset(), loops=frozenset(), side=frozenset(),
                 ops=frozenset(), data=False, wide=False, under=False):
        self.leaves, self.loops, self.side, self.ops = leaves, loops, side, ops
        self.data, self.wide, self.under = data, wide, under

    @staticmethod
    def merge(*ms):
        ms = [m for m in ms if m is not None]
        if not ms:
            return EMPTY
        if len(ms) == 1:
            return ms[0]
        return Meta(frozenset().union(*(m.leaves for m in ms)),
                    frozenset().union(*(m.loops for m in ms)),
                    frozenset().union(*(m.side for m in ms)),
                    frozenset().union(*(m.ops for m in ms)),
                    any(m.data for m in ms), any(m.wide for m in ms), any(m.under for m in ms))

    def plus(self, *, leaves=(), loops=(), side=(), ops=(), data=False, wide=False, under=False):
        """side / ops are ids; they are stored as (id, guard ids) pairs."""
        return Meta(self.leaves.union(leaves), self.loops.union(loops),
                    self.side.union((x, NOG) for x in side),
                    self.ops.union((x, NOG) for x in ops), self.data or data,
                    self.wide or wide, self.under or under)

    def guarded(self, gid):
        """The same dependencies, valid only where guard `gid` holds (one arm of a choice)."""
        if not self.side and not self.ops:
            return self
        return Meta(self.leaves, self.loops,
                    frozenset((i, g | {gid}) for i, g in self.side),
                    frozenset((i, g | {gid}) for i, g in self.ops), self.data, self.wide,
                    self.under)


EMPTY = Meta()
NOG = frozenset()


class IntV:
    """W: the IR value (w-bit), E: the exact value (EXW-bit); eb: |E| fits in eb signed
    bits (used to multiply at the smallest width that cannot overflow)."""
    __slots__ = ("W", "E", "w", "meta", "eb", "lw", "ext")

    def __init__(self, W, E, w, meta=EMPTY, eb=EXW, lw=False, ext=None):
        self.W, self.E, self.w, self.meta, self.eb = W, E, w, meta, min(eb, EXW)
        # lw: W is structurally the low w bits of E (ring operations only), so the solver
        # shares one multiplier between both; ext: E == sext(W) ('s') / zext(W) ('z')
        self.lw, self.ext = lw, ext


class BoolV:
    """B: the condition on IR values; X: the same condition on exact values.  A guard must
    hold both ways: a kernel's own bounds check passing only because its operands wrapped
    means a launch far larger than the sizes it was given (not the bug class sought)."""
    __slots__ = ("B", "meta", "X")

    def __init__(self, B, meta=EMPTY, X=None):
        self.B, self.meta = B, meta
        self.X = B if X is None else X

    def both(self):
        return self.B if self.X is self.B else bv.And(self.B, self.X)

    def neg(self):
        return BoolV(bv.Not(self.B), self.meta, None if self.X is self.B else bv.Not(self.X))


class VecV:
    __slots__ = ("lanes",)

    def __init__(self, lanes):
        self.lanes = list(lanes)


class PtrV:
    """root: param index (or a tag); off: byte offset from the root; terms: the summands of
    `off` as built by GEPs (pure 64-bit summands are abstracted by the query)."""
    __slots__ = ("root", "off", "space", "terms")

    def __init__(self, root, off, space, terms=None):
        self.root, self.off, self.space = root, off, space
        self.terms = tuple(terms) if terms is not None else (off,)


def _sx(x, w):
    return bv.SignExt(EXW - w, x) if w < EXW else x


def _zx(x, w):
    return bv.ZeroExt(EXW - w, x) if w < EXW else x


def _cint(v, w):
    return IntV(bv.BitVecVal(v, w), bv.BitVecVal(v, EXW), w, EMPTY, abs(v).bit_length() + 1,
                True, "s")


def _mul_exact(a, b):
    """Exact product of two exact values at the narrowest safe width."""
    m = a.eb + b.eb
    if m >= EXW:
        if m > EXW:
            raise _Bail("exact product too wide")
        return a.E * b.E, m
    m = max(m, 2)
    p = bv.Extract(m - 1, 0, a.E) * bv.Extract(m - 1, 0, b.E)
    return bv.SignExt(EXW - m, p), m


def _scale_exact(a, c):
    """Exact a * c for a Python int c."""
    return a.E * c, a.eb + abs(c).bit_length()


def _is_zero(iv):
    return _is_const(iv) and _const_val(iv) == 0


def _is_const(iv):
    return isinstance(iv, IntV) and not iv.meta.leaves and not iv.meta.loops and \
        bv.is_bv_value(iv.W)


def _const_val(iv):
    return _signed(iv.W.p, iv.W.w)


@dataclass
class Leaf:
    key: str
    desc: str
    kind: str          # builtin | const | fc | data | call | free
    w: int
    signed: bool
    var: object
    recorded: Optional[int] = None


@dataclass
class Loop:
    header: str
    body: set
    latches: list


_BUILTIN_SHORT = {
    "air.thread_position_in_grid": "tid", "air.threadgroup_position_in_grid": "tgid",
    "air.thread_position_in_threadgroup": "lid", "air.threads_per_threadgroup": "tptg",
    "air.threadgroups_per_grid": "tgpg", "air.threads_per_grid": "tpg",
    "air.thread_index_in_threadgroup": "lindex", "air.thread_index_in_simdgroup": "lane",
    "air.simdgroup_index_in_threadgroup": "sgid", "air.simdgroups_per_threadgroup": "sgptg",
    "air.threads_per_simdgroup": "tpsg", "air.thread_execution_width": "tew",
    "air.thread_index_in_quadgroup": "qlane", "air.quadgroup_index_in_threadgroup": "qgid",
    "air.quadgroups_per_threadgroup": "qgptg",
    "air.dispatch_threads_per_threadgroup": "dtptg",
    "air.dispatch_simdgroups_per_threadgroup": "dsgptg",
    "air.dispatch_quadgroups_per_threadgroup": "dqgptg",
    "air.dispatch_threadgroups_per_grid": "dtgpg", "air.grid_size": "gsize",
    "air.grid_origin": "gorigin",
}
_AXES = "xyz"
_UNSIGNED_TYPES = re.compile(r"^(u|unsigned|size_t|bool)")
_MINMAX = re.compile(r"^(?:llvm\.([us])(min|max)|air\.(min|max)\.([us]))\.")


class _Bail(Exception):
    pass


# --------------------------------------------------------------------------- per-function


class FnAnalysis:
    """Builds W/E expressions for one kernel function and checks each buffer access."""

    def __init__(self, module, kname, *, cap=DEFAULT_CAP, conflicts=DEFAULT_CONFLICTS,
                 recorded=None, fc_values=None, dbg=None, min_work=MIN_WORK, retries=2):
        self.m = module
        self.retries = retries
        self.op_flags = {}
        self._leafside = {}
        self.fn = module.functions[kname]
        self.kinfo = module.kernels[kname]
        self.cap = cap
        self.conflicts = conflicts
        self.min_work = min_work
        self.sv = symb_solver.Solver(conflicts, _symbcheck)    # its work: of all queries so far
        self.recorded = recorded or {}       # (param index, byte offset, width) -> int
        self.fc_values = fc_values or {}     # function-constant global name -> int
        self.dbg = dbg
        self.L = Layout(module)
        self.blocks = {b.label: b for b in self.fn.blocks}
        self.order = [b.label for b in self.fn.blocks]
        self.defs = {}
        self.block_of = {}
        for b in self.fn.blocks:
            for ins in b.instrs:
                if ins.res is not None:
                    self.defs[ins.res] = ins
                    self.block_of[ins.res] = b.label
        self.params = {p.name: i for i, p in enumerate(self.fn.params)}
        self._cfg()
        self.leaves: dict[str, Leaf] = {}
        self.side: dict[int, object] = {}
        self.ops: dict[int, tuple] = {}
        self.guards: dict[int, object] = {}
        self.selectors: list = []
        self.kvars: dict[str, object] = {}
        self.acc_steps: list = []   # (steps taken j, iterations k) of each `acc += c ? a : b`
        self._ksid: dict[str, int] = {}
        self.memo = {}
        self._fresh = 0
        self._loopcond_memo = {}

    # ------------------------------------------------------------------ CFG
    def _cfg(self):
        succ = {}
        for b in self.fn.blocks:
            t = b.instrs[-1]
            s = []
            if t.op == "br":
                s = [t.extra["target"]]
            elif t.op == "condbr":
                s = [t.extra["true"], t.extra["false"]]
            elif t.op == "switch":
                s = [t.extra["default"]] + [lbl for _, lbl in t.extra["cases"]]
            succ[b.label] = list(dict.fromkeys(s))
        pred = {lbl: [] for lbl in succ}
        for a, ss in succ.items():
            for x in ss:
                pred.setdefault(x, []).append(a)
        self.succ, self.pred = succ, pred
        entry = self.order[0]
        # reverse post order
        seen, post = set(), []
        stack = [(entry, iter(succ[entry]))]
        seen.add(entry)
        while stack:
            n, it = stack[-1]
            for x in it:
                if x not in seen:
                    seen.add(x)
                    stack.append((x, iter(succ.get(x, []))))
                    break
            else:
                post.append(n)
                stack.pop()
        rpo = post[::-1]
        self.reach = set(rpo)
        num = {n: i for i, n in enumerate(rpo)}
        idom = {entry: entry}
        changed = True
        while changed:
            changed = False
            for n in rpo[1:]:
                ps = [p for p in pred[n] if p in idom]
                if not ps:
                    continue
                new = ps[0]
                for p in ps[1:]:
                    a, b = p, new
                    while a != b:
                        while num[a] > num[b]:
                            a = idom[a]
                        while num[b] > num[a]:
                            b = idom[b]
                    new = a
                if idom.get(n) != new:
                    idom[n] = new
                    changed = True
        self.idom = idom
        # natural loops
        loops: dict[str, Loop] = {}
        for b in rpo:
            for h in succ[b]:
                if h in idom and self.dominates(h, b):
                    lp = loops.setdefault(h, Loop(h, {h}, []))
                    lp.latches.append(b)
                    work = [b]
                    while work:
                        x = work.pop()
                        if x in lp.body:
                            continue
                        lp.body.add(x)
                        work.extend(p for p in pred[x] if p in self.reach)
        self.loops = loops
        self.loops_of = {}
        for h, lp in loops.items():
            for x in lp.body:
                self.loops_of.setdefault(x, []).append(h)
        for x, hs in self.loops_of.items():
            hs.sort(key=lambda h: len(loops[h].body), reverse=True)   # outermost first

    def dominates(self, a, b):
        if a not in self.idom or b not in self.idom:
            return False
        while True:
            if a == b:
                return True
            nb = self.idom[b]
            if nb == b:
                return False
            b = nb

    def edge_dominates(self, d, t, a):
        if not self.dominates(t, a):
            return False
        return all(p == d or self.dominates(t, p) for p in self.pred.get(t, []))

    # ------------------------------------------------------------------ leaves
    def _leaf(self, key, desc, kind, w, signed, data=False, recorded=None):
        lf = self.leaves.get(key)
        if lf is None:
            lf = Leaf(key, desc, kind, w, signed, bv.BitVec(key, w), recorded)
            self.leaves[key] = lf
        E = _sx(lf.var, w) if signed else _zx(lf.var, w)
        sides = self._leafside.get(key)
        if sides is None:
            sides = []
            if signed and kind in ("const", "fc") or (kind == "free" and key.startswith("p:")):
                # realism: sizes, strides and offsets passed by the host are non-negative
                # (negative strides exist but are not needed to reach a wrap)
                sides.append(self._side(E >= 0))
            if w > 40:
                # realism: a 64-bit size, stride or offset is below 2^40 in magnitude
                # (1 TiB of elements); this keeps the exact products narrow
                sides.append(self._side(bv.And(E >= -(1 << 40), E < (1 << 40))))
            self._leafside[key] = sides
        if w > 40:
            return IntV(lf.var, E, w, Meta(leaves=frozenset([key]), data=data).plus(side=sides),
                        41, True, "s" if signed else "z")
        return IntV(lf.var, E, w, Meta(leaves=frozenset([key]), data=data).plus(side=sides),
                    w if signed else w + 1, True, "s" if signed else "z")

    def _fresh_leaf(self, prefix, w, signed=True, data=False, kind="free", desc=None):
        self._fresh += 1
        key = f"{prefix}#{self._fresh}"
        return self._leaf(key, desc or key, kind, w, signed, data=data)

    def _guard(self, expr):
        i = len(self.guards)
        self.guards[i] = expr
        return i

    def _guard_expr(self, gids):
        return bv.And(*[self.guards[g] for g in gids]) if gids else None

    def _side(self, expr):
        i = len(self.side)
        self.side[i] = expr
        return i

    def _op(self, ins, E, W, w, what, operands=()):
        """A candidate wrap site; `operands` are the IntVs it was computed from (a wrap is
        attributed to an op whose operands are still exact)."""
        i = len(self.ops)
        self.ops[i] = (ins.line, (ins.extra.get("md") or {}).get("dbg"), what, E, W, w,
                       tuple((o.E, o.W) for o in operands if not _is_const(o)))
        self.op_flags[i] = sorted(f for f in (ins.flags or ()) if f in ("nsw", "nuw"))
        return i

    def _param_value(self, idx, ty):
        ka = self.kinfo.args[idx] if idx < len(self.kinfo.args) else None
        if isinstance(ty, PtrType):
            return PtrV(idx, _cint(0, 64), ty.addrspace)
        if ka is not None and ka.kind == "builtin":
            short = _BUILTIN_SHORT.get(ka.builtin, ka.builtin.replace("air.", ""))
            if isinstance(ty, VecType):
                lanes = []
                for i in range(ty.n):
                    w = ty.elem.bits
                    lanes.append(self._leaf(f"{short}.{_AXES[i]}", f"{short}.{_AXES[i]}",
                                            "builtin", w, False))
                return VecV(lanes)
            if isinstance(ty, IntType):
                return self._leaf(f"{short}.x", f"{short}.x" if short in (
                    "tid", "tgid", "lid", "tptg", "tgpg", "tpg") else short, "builtin",
                                  ty.bits, False)
        if isinstance(ty, IntType):
            nm = ka.name if ka and ka.name else f"arg{idx}"
            return self._leaf(f"p:{nm}", nm, "free", ty.bits,
                              not _UNSIGNED_TYPES.match((ka.type_name if ka else "") or ""))
        return None

    # ------------------------------------------------------------------ values
    def v(self, val, env=()):
        if isinstance(val, _GepStep):
            x = self.v(val.idx, env)
            if not isinstance(x, IntV):
                return None
            if x.w < 64:
                x = IntV(bv.SignExt(64 - x.w, x.W), x.E, 64, x.meta, x.eb)
            E, eb = _scale_exact(x, val.size)
            return IntV(x.W * val.size, E, 64, x.meta, eb)
        if isinstance(val, ConstInt):
            if val.ty.bits == 1:
                return BoolV(bv.BoolVal(bool(val.value)))
            return _cint(val.value, val.ty.bits)
        if isinstance(val, Local):
            if val.name in self.params:
                key = ("param", val.name)
                r = self.memo.get(key)
                if r is None:
                    r = self._param_value(self.params[val.name], val.ty)
                    self.memo[key] = r
                return r
            ins = self.defs.get(val.name)
            if ins is None:
                raise _Bail(f"undefined %{val.name}")
            key = (val.name, env)
            if key in self.memo:
                r = self.memo[key]
                if r is _INPROGRESS:
                    raise _Bail("cyclic value")
                return r
            self.memo[key] = _INPROGRESS
            try:
                r = self._instr(ins, env)
            except _Bail:
                self.memo.pop(key, None)
                raise
            self.memo[key] = r
            return r
        if isinstance(val, (Undef, Poison)):
            if isinstance(val.ty, IntType):
                return self._fresh_leaf("undef", val.ty.bits)
            return None
        if isinstance(val, ZeroInit):
            if isinstance(val.ty, VecType) and isinstance(val.ty.elem, IntType):
                return VecV([_cint(0, val.ty.elem.bits)] * val.ty.n)
            return None
        if isinstance(val, ConstAgg):
            if isinstance(val.ty, VecType):
                return VecV([self.v(e, env) for e in val.elems])
            return None
        if isinstance(val, ConstNull):
            return PtrV(None, _cint(0, 64), getattr(val.ty, "addrspace", 0))
        if isinstance(val, GlobalRef):
            sp = val.ty.addrspace if isinstance(val.ty, PtrType) else 0
            return PtrV(("global", val.name), _cint(0, 64), sp)
        if isinstance(val, ConstExpr):
            return self._constexpr(val, env)
        return None

    def _constexpr(self, ce, env):
        if ce.op in ("bitcast", "addrspacecast"):
            b = self.v(ce.args[0], env)
            if isinstance(b, PtrV) and isinstance(ce.ty, PtrType):
                return PtrV(b.root, b.off, ce.ty.addrspace, b.terms)
            return b
        if ce.op == "getelementptr":
            src = dict(ce.extra).get("src_ty")
            return self._gep(ce.args[0], ce.args[1:], src, env, None)
        return None

    # helpers -------------------------------------------------------------
    def _choice(self, vals):
        if any(x is None for x in vals):
            return None
        if len(vals) == 1:
            return vals[0]
        kinds = {type(x) for x in vals}
        if len(kinds) != 1:
            return None
        k = kinds.pop()
        if k in (IntV, BoolV):
            self._fresh += 1
            sels = [bv.Bool(f"sel#{self._fresh}_{i}") for i in range(len(vals) - 1)]
            self.selectors.extend(sels)
            gids = []
            for i in range(len(vals)):
                lits = [bv.Not(x) for x in sels[:i]] + ([sels[i]] if i < len(sels) else [])
                gids.append(self._guard(bv.And(*lits)))
            metas = [x.meta.guarded(g) for x, g in zip(vals, gids)]
        if k is IntV:
            W, E = vals[-1].W, vals[-1].E
            for s, x in zip(reversed(sels), reversed(vals[:-1])):
                W, E = bv.If(s, x.W, W), bv.If(s, x.E, E)
            return IntV(W, E, vals[0].w, Meta.merge(*metas), max(x.eb for x in vals))
        if k is BoolV:
            B, X = vals[-1].B, vals[-1].X
            for s, x in zip(reversed(sels), reversed(vals[:-1])):
                B, X = bv.If(s, x.B, B), bv.If(s, x.X, X)
            return BoolV(B, Meta.merge(*metas), X)
        if k is PtrV:
            roots = {x.root for x in vals}
            if len(roots) != 1:
                return PtrV(None, _cint(0, 64), vals[0].space)
            off = self._choice([x.off for x in vals])
            return PtrV(vals[0].root, off, vals[0].space)
        if k is VecV:
            n = len(vals[0].lanes)
            if any(len(x.lanes) != n for x in vals):
                return None
            return VecV([self._choice([x.lanes[i] for x in vals]) for i in range(n)])
        return None

    def _kvar(self, h, env):
        envd = dict(env)
        if envd.get(h) == "init":
            return bv.BitVecVal(0, EXW), frozenset()
        k = self.kvars.get(h)
        if k is None:
            k = bv.BitVec(f"k_{h}", EXW)
            self.kvars[h] = k
            self._ksid[h] = self._side(bv.And(k >= 0, k < TWO32))
        sid = self._ksid[h]
        if envd.get(h) == "prev":
            return k - 1, frozenset([sid])
        return k, frozenset([sid])

    def _binop_int(self, op, a, b, w, ins, flags=frozenset()):
        Wa, Wb, Ea, Eb = a.W, b.W, a.E, b.E
        meta = Meta.merge(a.meta, b.meta)
        narrow = w <= 32
        eb = max(a.eb, b.eb) + 1
        if op == "add":
            W, E = Wa + Wb, Ea + Eb
        elif op == "sub":
            W, E = Wa - Wb, Ea - Eb
        elif op == "mul":
            W = Wa * Wb
            if _is_const(b):
                E, eb = _scale_exact(a, _const_val(b))
            elif _is_const(a):
                E, eb = _scale_exact(b, _const_val(a))
            else:
                E, eb = _mul_exact(a, b)
        elif op == "shl":
            W = Wa << Wb
            if _is_const(b):
                c = _const_val(b)
                if not 0 <= c < w:
                    raise _Bail("shift amount")
                E, eb = _scale_exact(a, 1 << c)
            else:
                E, eb = Ea << _zx(Wb, w), EXW
        elif op in ("udiv", "urem", "sdiv", "srem"):
            fz = {"udiv": bv.UDiv, "urem": bv.URem, "sdiv": lambda x, y: x / y,
                  "srem": bv.SRem}[op]
            W = fz(Wa, Wb)
            if not meta.ops:
                # no wrap upstream: the exact result is the IR result (cheap, w-bit division)
                E = _zx(W, w) if op in ("udiv", "urem") else _sx(W, w)
                return IntV(W, E, w, meta, w + 1, True, "z" if op in ("udiv", "urem") else "s")
            E = bv.If(Eb == 0, bv.BitVecVal(0, EXW), fz(Ea, Eb))
            if op in ("udiv", "urem"):
                # exact unsigned division only makes sense on non-negative exact values
                E = bv.If(bv.Or(Ea < 0, Eb < 0), _zx(W, w), E)
            return IntV(W, E, w, meta, max(a.eb, w + 1) + 1)
        elif op in ("lshr", "ashr"):
            W = bv.LShR(Wa, Wb) if op == "lshr" else Wa >> Wb
            if not meta.ops:
                return IntV(W, _zx(W, w) if op == "lshr" else _sx(W, w), w, meta, w + 1, True,
                            "z" if op == "lshr" else "s")
            E = Ea >> _zx(Wb, w)
            if op == "lshr":
                E = bv.If(Ea < 0, _zx(W, w), E)
            return IntV(W, E, w, meta, max(a.eb, w + 1))
        elif op in ("and", "or", "xor"):
            fz = {"and": lambda x, y: x & y, "or": lambda x, y: x | y,
                  "xor": lambda x, y: x ^ y}[op]
            W, E = fz(Wa, Wb), fz(Ea, Eb)
            return IntV(W, E, w, meta, max(a.eb, b.eb))
        else:
            raise _Bail(f"binop {op}")
        lw = a.lw and b.lw
        if lw:
            # the IR value is the low w bits of the exact value: one multiplier, and the
            # solver sees a wrap as the exact value leaving the w-bit range (as a second
            # circuit, a wrap below a bound is a multiplier equivalence CDCL proves slowly)
            W = bv.Extract(w - 1, 0, E)
        if w >= 64:
            sid = self._side(bv.And(E >= -(1 << 63), E < (1 << 63)))
            wide = not (_is_const(a) or _is_const(b)) or meta.wide
            return IntV(W, E, w, meta.plus(side=[sid], wide=wide), min(eb, 65), lw)
        if narrow and (meta.leaves or meta.loops):
            oid = self._op(ins, E, W, w, op, (a, b))
            meta = meta.plus(ops=[oid])
            if op in ("mul", "shl") and not any(_is_const(x) and _const_val(x) < 0
                                                for x in ((a, b) if op == "mul" else (a,))):
                # realism: a scaled index (position * stride) is non-negative; the mirror
                # case with a negative stride needs the same magnitudes. Not for a negative
                # constant of the kernel's own (`-1 << n`, a mask): that product is negative
                meta = meta.plus(side=[self._side(E >= 0)])
        return IntV(W, E, w, meta, eb, lw)

    def _icmp(self, pred, a, b):
        x, y = a.W, b.W
        f = {"eq": lambda: x == y, "ne": lambda: x != y,
             "slt": lambda: x < y, "sle": lambda: x <= y, "sgt": lambda: x > y,
             "sge": lambda: x >= y, "ult": lambda: bv.ULT(x, y), "ule": lambda: bv.ULE(x, y),
             "ugt": lambda: bv.UGT(x, y), "uge": lambda: bv.UGE(x, y)}.get(pred)
        if f is None:
            raise _Bail(f"icmp {pred}")
        ex, ey = a.E, b.E
        fx = {"eq": lambda: ex == ey, "ne": lambda: ex != ey}.get(pred)
        if fx is None:
            fx = {"l": lambda: ex < ey, "g": lambda: ex > ey}[pred[1]] if pred[2:] == "t" else \
                {"l": lambda: ex <= ey, "g": lambda: ex >= ey}[pred[1]]
        X = fx()
        if not (a.meta.ops or b.meta.ops):
            X = None        # nothing can wrap on either side: same as the IR compare
        return BoolV(f(), Meta.merge(a.meta, b.meta), X)

    def _lanewise(self, a, b, fn):
        if isinstance(a, VecV) or isinstance(b, VecV):
            la = a.lanes if isinstance(a, VecV) else None
            lb = b.lanes if isinstance(b, VecV) else None
            if la is None or lb is None or len(la) != len(lb):
                return None
            out = []
            for x, y in zip(la, lb):
                out.append(None if x is None or y is None else fn(x, y))
            return VecV(out)
        if a is None or b is None:
            return None
        return fn(a, b)

    def _shift_pair(self, ins, env, k, w):
        """`(x << k) >> k`: the sign/zero extension of a (w-k)-bit value (C `short`/`char`
        arithmetic). Modelled as a narrowing cast of x, not as a wrapping shift."""
        src = ins.args[0]
        d = self.defs.get(src.name) if isinstance(src, Local) else None
        if d is None or d.op != "shl" or not 0 < k < w:
            return None
        kb = self.v(d.args[1], env)
        if not (isinstance(kb, IntV) and _is_const(kb) and _const_val(kb) == k):
            return None
        x = self.v(d.args[0], env)
        if not isinstance(x, IntV) or x.w != w:
            return None
        nb = w - k
        T = bv.Extract(nb - 1, 0, x.W)
        signed = ins.op == "ashr"
        W = bv.SignExt(k, T) if signed else bv.ZeroExt(k, T)
        meta = x.meta
        if x.meta.leaves or x.meta.loops:
            meta = meta.plus(ops=[self._op(ins, x.E, T, nb, "trunc", (x,))])
        return IntV(W, x.E, w, meta, x.eb, False)

    # instructions --------------------------------------------------------
    def _instr(self, ins, env):
        op = ins.op
        ty = ins.ty
        if op in ("add", "sub", "mul", "shl", "udiv", "urem", "sdiv", "srem", "lshr", "ashr",
                  "and", "or", "xor"):
            a, b = self.v(ins.args[0], env), self.v(ins.args[1], env)
            et = ty.elem if isinstance(ty, VecType) else ty
            if not isinstance(et, IntType):
                return None
            if et.bits == 1:
                fb = {"and": bv.And, "or": bv.Or, "xor": bv.Xor}.get(op)
                if fb is None:
                    return None
                return self._lanewise(a, b, lambda x, y: BoolV(fb(x.B, y.B),
                                                             Meta.merge(x.meta, y.meta),
                                                             fb(x.X, y.X))
                                      if isinstance(x, BoolV) and isinstance(y, BoolV) else None)
            if op == "or" and isinstance(a, IntV) and isinstance(b, IntV) and \
                    self._disjoint_or(ins, a, b):
                op = "add"
            if op in ("ashr", "lshr") and isinstance(b, IntV) and _is_const(b):
                r = self._shift_pair(ins, env, _const_val(b), et.bits)
                if r is not None:
                    return r
            return self._lanewise(a, b, lambda x, y: self._binop_int(op, x, y, et.bits, ins))
        if op == "icmp":
            a, b = self.v(ins.args[0], env), self.v(ins.args[1], env)
            if isinstance(a, PtrV) or isinstance(b, PtrV):
                return self._fresh_bool()
            return self._lanewise(a, b, lambda x, y: self._icmp(ins.pred, x, y)
                                  if isinstance(x, IntV) and isinstance(y, IntV) else None)
        if op == "fcmp":
            return self._fresh_bool(data=True)
        if op == "select":
            c = self.v(ins.args[0], env)
            t, f = self.v(ins.args[1], env), self.v(ins.args[2], env)
            return self._select(c, t, f)
        if op in ("zext", "sext", "trunc"):
            a = self.v(ins.args[0], env)
            dt = ty.elem if isinstance(ty, VecType) else ty
            if isinstance(a, VecV):
                return VecV([self._cast(op, x, dt, ins) for x in a.lanes])
            return self._cast(op, a, dt, ins)
        if op in ("bitcast", "addrspacecast"):
            a = self.v(ins.args[0], env)
            if isinstance(a, PtrV) and isinstance(ty, PtrType):
                return PtrV(a.root, a.off, ty.addrspace, a.terms)
            if isinstance(a, IntV) and isinstance(ty, IntType) and ty.bits == a.w:
                return a
            return None if not isinstance(ty, IntType) else self._fresh_leaf(
                "bitcast", ty.bits, data=True, kind="data")
        if op == "freeze":
            return self.v(ins.args[0], env)
        if op == "phi":
            return self._phi(ins, env)
        if op == "getelementptr":
            return self._gep(ins.args[0], ins.args[1:], ins.extra.get("src_ty"), env, ins)
        if op == "load":
            return self._load(ins, env)
        if op == "call":
            return self._call(ins, env)
        if op == "extractelement":
            vec, idx = self.v(ins.args[0], env), self.v(ins.args[1], env)
            if isinstance(vec, VecV) and _is_const(idx):
                i = _const_val(idx)
                if 0 <= i < len(vec.lanes):
                    return vec.lanes[i]
            return self._opaque(ty)
        if op == "insertelement":
            vec, elt, idx = (self.v(x, env) for x in ins.args)
            if isinstance(vec, VecV) and _is_const(idx):
                lanes = list(vec.lanes)
                i = _const_val(idx)
                if 0 <= i < len(lanes):
                    lanes[i] = elt
                    return VecV(lanes)
            return self._opaque(ty)
        if op == "shufflevector":
            a, b = self.v(ins.args[0], env), self.v(ins.args[1], env)
            if isinstance(a, VecV) and isinstance(b, VecV):
                both = a.lanes + b.lanes
                return VecV([both[i] if 0 <= i < len(both) else None
                             for i in ins.extra["mask"]])
            return self._opaque(ty)
        if op == "alloca":
            return PtrV(("alloca", ins.res), _cint(0, 64), 0)
        if op in ("fptosi", "fptoui"):
            return self._opaque(ty, data=True)
        if op in ("inttoptr",):
            return PtrV(None, _cint(0, 64), getattr(ty, "addrspace", 0))
        return self._opaque(ty)

    def _opaque(self, ty, data=False):
        if isinstance(ty, IntType):
            if ty.bits == 1:
                return self._fresh_bool(data=data)
            return self._fresh_leaf("v", ty.bits, data=data, kind="data" if data else "call")
        if isinstance(ty, VecType) and isinstance(ty.elem, IntType):
            return VecV([self._opaque(ty.elem, data) for _ in range(ty.n)])
        if isinstance(ty, PtrType):
            return PtrV(None, _cint(0, 64), ty.addrspace)
        return None

    def _fresh_bool(self, data=False):
        self._fresh += 1
        return BoolV(bv.Bool(f"b#{self._fresh}"), Meta(data=data))

    def _disjoint_or(self, ins, a, b):
        """`or x, C` where x has enough known trailing zeros is an add (LLVM's disjoint or)."""
        x, c = (a, b) if _is_const(b) else (b, a) if _is_const(a) else (None, None)
        if x is None:
            return False
        cv = _const_val(c)
        if cv < 0:
            return False
        tz = self._trailing_zeros(ins.args[0] if c is b else ins.args[1])
        return cv < (1 << tz)

    def _trailing_zeros(self, val, depth=0):
        if isinstance(val, ConstInt):
            v = val.value
            if v == 0:
                return 64
            n = 0
            while not (v >> n) & 1:
                n += 1
            return n
        if not isinstance(val, Local) or depth > 4:
            return 0
        ins = self.defs.get(val.name)
        if ins is None:
            return 0
        if ins.op == "shl" and isinstance(ins.args[1], ConstInt):
            return ins.args[1].value + self._trailing_zeros(ins.args[0], depth + 1)
        if ins.op == "mul":
            return self._trailing_zeros(ins.args[0], depth + 1) + \
                self._trailing_zeros(ins.args[1], depth + 1)
        if ins.op == "and":
            return max(self._trailing_zeros(ins.args[0], depth + 1),
                       self._trailing_zeros(ins.args[1], depth + 1))
        if ins.op in ("zext", "sext"):
            return self._trailing_zeros(ins.args[0], depth + 1)
        return 0

    def _select(self, c, t, f):
        if isinstance(c, VecV) or isinstance(t, VecV) or isinstance(f, VecV):
            if not (isinstance(t, VecV) and isinstance(f, VecV)):
                return None
            cl = c.lanes if isinstance(c, VecV) else [c] * len(t.lanes)
            return VecV([self._select(x, y, z) for x, y, z in zip(cl, t.lanes, f.lanes)])
        if not isinstance(c, BoolV) or t is None or f is None:
            return self._choice([t, f])
        if isinstance(t, IntV) and isinstance(f, IntV):
            gt, gf = self._guard(c.B), self._guard(bv.Not(c.B))
            return IntV(bv.If(c.B, t.W, f.W), bv.If(c.B, t.E, f.E), t.w,
                        Meta.merge(c.meta, t.meta.guarded(gt), f.meta.guarded(gf)),
                        max(t.eb, f.eb))
        if isinstance(t, BoolV) and isinstance(f, BoolV):
            return BoolV(bv.If(c.B, t.B, f.B), Meta.merge(c.meta, t.meta, f.meta),
                         bv.If(c.X, t.X, f.X))
        if isinstance(t, PtrV) and isinstance(f, PtrV):
            if t.root != f.root:
                return PtrV(None, _cint(0, 64), t.space)
            off = self._select(c, t.off, f.off)
            return PtrV(t.root, off, t.space)
        return None

    def _cast(self, op, a, dt, ins):
        if a is None or not isinstance(dt, IntType):
            return None
        if isinstance(a, BoolV):
            one = 1 if op == "zext" else -1
            return IntV(bv.If(a.B, bv.BitVecVal(one, dt.bits), bv.BitVecVal(0, dt.bits)),
                        bv.If(a.B, bv.BitVecVal(one, EXW), bv.BitVecVal(0, EXW)),
                        dt.bits, a.meta, 2)
        if not isinstance(a, IntV):
            return None
        if op == "trunc":
            if dt.bits == 1:
                return BoolV(bv.Extract(0, 0, a.W) == 1, a.meta)
            W = bv.Extract(dt.bits - 1, 0, a.W)
            meta = a.meta
            if a.meta.leaves or a.meta.loops:
                meta = meta.plus(ops=[self._op(ins, a.E, W, dt.bits, "trunc", (a,))])
            return IntV(W, a.E, dt.bits, meta, a.eb, a.lw)
        if op == "zext":
            W = bv.ZeroExt(dt.bits - a.w, a.W)
            meta = a.meta
            if a.w <= 32 and (a.meta.ops or a.meta.loops):
                # a zero-extended exact value is meant to be non-negative: a negative exact
                # value here is a sign confusion, not an overflow
                meta = meta.plus(side=[self._side(a.E >= 0)])
            ok = a.ext == "z" or (a.ext == "s" and bv.is_bv_value(a.W) and
                                  _const_val(a) >= 0)
            return IntV(W, a.E, dt.bits, meta, a.eb, ok, "z" if ok else None)
        W = bv.SignExt(dt.bits - a.w, a.W)
        ok = a.ext == "s"
        return IntV(W, a.E, dt.bits, a.meta, a.eb, ok, "s" if ok else None)

    def _phi(self, ins, env):
        lbl = self.block_of[ins.res]
        inc = ins.extra["incoming"]
        lp = self.loops.get(lbl)
        if lp is None:
            return self._choice([self.v(v, env) for v, _ in inc])
        envd = dict(env)
        outside = [v for v, p in inc if p not in lp.body]
        back = [(v, p) for v, p in inc if p in lp.body]
        if envd.get(lbl) == "init" or not back:
            return self._choice([self.v(v, env) for v in outside])
        step = self._iv_step(ins, back, lp)
        if step is not None:
            sval, neg = step
            init = self._choice([self.v(v, env) for v in outside])
            st = self.v(sval, env)
            k, sids = self._kvar(lbl, env)
            if isinstance(init, IntV) and isinstance(st, IntV):
                w = init.w
                kw = bv.Extract(w - 1, 0, k)
                kE, keb = _mul_exact(IntV(None, k, 64, EMPTY, 34), st)
                if neg:
                    W, E = init.W - kw * st.W, init.E - kE
                else:
                    W, E = init.W + kw * st.W, init.E + kE
                if init.lw and st.lw:
                    W = bv.Extract(w - 1, 0, E)
                # The induction variable itself is assumed not to wrap (a loop counter that
                # runs past its type's range is a different bug class, and a latch test can
                # only be checked for the previous iteration, not for all of them).
                if self._iv_signed(ins, lp):
                    rng = bv.And(E >= -(1 << (w - 1)), E < (1 << (w - 1)))
                else:
                    rng = bv.And(E >= 0, E < (1 << w))
                meta = Meta.merge(init.meta, st.meta).plus(loops=[lbl],
                                                           side=set(sids) | {self._side(rng)})
                return IntV(W, E, w, meta, max(init.eb, keb) + 1, init.lw and st.lw)
            if isinstance(init, PtrV) and isinstance(st, IntV):
                o = init.off
                kE, keb = _mul_exact(IntV(None, k, 64, EMPTY, 34), st)
                W, E = o.W + bv.Extract(63, 0, k) * st.W, o.E + kE
                meta = Meta.merge(o.meta, st.meta).plus(
                    loops=[lbl], side=set(sids) | {self._side(
                        bv.And(E >= -(1 << 63), E < (1 << 63)))}, wide=True)
                return PtrV(init.root, IntV(W, E, 64, meta, max(o.eb, keb) + 1), init.space)
            return self._opaque(ins.ty)
        # an accumulator.  In branch conditions it is opaque: there an under-approximation
        # could make a reachable access look unreachable.
        if "#cond" in envd:
            return self._opaque(ins.ty)
        acc = self._acc_select(ins, back, outside, lp, lbl, env)
        if acc is not None:
            return acc
        # other accumulators: the value on loop entry or after one iteration (an
        # under-approximation, so an access without a report is undecided: Meta.under)
        if len([h for h, _ in env if not h.startswith("#")]) >= 3:
            r = self._opaque(ins.ty)
        else:
            first = self._choice([self.v(v, env) for v in outside])
            env1 = tuple(sorted(dict(env, **{lbl: "init"}).items()))
            r = self._choice([first, self._choice([self.v(v, env1) for v, _ in back])])
        if isinstance(r, IntV) and r.w <= 32 and any(
                isinstance(v, Local) and getattr(self.defs.get(v.name), "op", None) in
                ("add", "sub", "mul", "shl") for v, _ in back):
            r = IntV(r.W, r.E, r.w, r.meta.plus(under=True), r.eb, r.lw, r.ext)
        return r

    def _acc_select(self, phi, back, outside, lp, lbl, env):
        """An accumulator `acc += c ? a : b` (or `-=`; a, b loop-invariant, as MLX's
        `rhs_mask_offset += k_factor_cnt == 0 ? rhs_mask_step : 0`) after k iterations:
        init + j * a + (k - j) * b for some 0 <= j <= k, j the iterations that took `a`. None
        for other accumulators."""
        if len({str(v) for v, _ in back}) != 1 or not isinstance(back[0][0], Local):
            return None
        d = self.defs.get(back[0][0].name)
        if d is None or d.op not in ("add", "sub") or len(d.args) != 2:
            return None
        x, y = d.args
        if d.op == "add" and isinstance(y, Local) and y.name == phi.res:
            x, y = y, x
        sel = self.defs.get(y.name) if isinstance(y, Local) else None
        if not (isinstance(x, Local) and x.name == phi.res and sel is not None and
                sel.op == "select" and all(self._invariant(a, lp) for a in sel.args[1:])):
            return None
        init = self._choice([self.v(v, env) for v in outside])
        a, b = self.v(sel.args[1], env), self.v(sel.args[2], env)
        if not all(isinstance(t, IntV) and t.w == init.w for t in (init, a, b)):
            return None
        w = init.w
        k, sids = self._kvar(lbl, env)
        j = self._fresh_leaf("acc", 32, signed=False, kind="acc",
                             desc=f"steps taken by accumulator %{phi.res}")
        ja, eba = _mul_exact(IntV(None, j.E, 64, EMPTY, 34), a)
        kb, ebb = _mul_exact(IntV(None, k - j.E, 64, EMPTY, 34), b)
        jw, kw = bv.Extract(w - 1, 0, j.E), bv.Extract(w - 1, 0, k)
        self.acc_steps.append((j.E, k))
        sW, sE = jw * a.W + (kw - jw) * b.W, ja + kb
        W, E = (init.W - sW, init.E - sE) if d.op == "sub" else (init.W + sW, init.E + sE)
        meta = Meta.merge(init.meta, a.meta, b.meta, j.meta).plus(
            loops=[lbl], side=set(sids) | {self._side(j.E <= k)})
        if w >= 64:
            meta = meta.plus(side=[self._side(bv.And(E >= -(1 << 63), E < (1 << 63)))], wide=True)
        else:
            meta = meta.plus(ops=[self._op(d, E, W, w, d.op, (init, a, b))])
        return IntV(W, E, w, meta, max(init.eb, eba, ebb) + 2)

    def _iv_step(self, phi, back, lp):
        """(step value, negated) if every back-edge value is phi +/- a loop-invariant."""
        steps = []
        for v, _ in back:
            if not isinstance(v, Local) or v.name not in self.defs:
                return None
            d = self.defs[v.name]
            if d.op in ("add", "sub") and len(d.args) == 2:
                a, b = d.args
                if isinstance(a, Local) and a.name == phi.res and self._invariant(b, lp):
                    steps.append((b, d.op == "sub"))
                    continue
                if d.op == "add" and isinstance(b, Local) and b.name == phi.res and \
                        self._invariant(a, lp):
                    steps.append((a, False))
                    continue
                return None
            if d.op == "getelementptr" and isinstance(d.args[0], Local) and \
                    d.args[0].name == phi.res and len(d.args) == 2 and \
                    self._invariant(d.args[1], lp):
                steps.append(("gep", d))
                continue
            return None
        if not steps:
            return None
        first = steps[0]
        if first[0] == "gep":
            d = first[1]
            if any(s[0] != "gep" or s[1].args[1] != d.args[1] for s in steps):
                return None
            size = self.L.alloc_size(d.extra["src_ty"])
            return _GepStep(d.args[1], size), False
        if any(s != first for s in steps):
            return None
        return first

    def _iv_signed(self, phi, lp):
        """Signed range if the increment is nsw or the IV feeds a sext / signed compare."""
        users = [i for b in lp.body for i in self.blocks[b].instrs]
        names = {phi.res}
        for v, p in phi.extra["incoming"]:
            if p in lp.body and isinstance(v, Local):
                d = self.defs.get(v.name)
                if d is not None:
                    if "nsw" in d.flags:
                        return True
                    if "nuw" in d.flags:
                        return False
                    names.add(v.name)
        for i in users:
            if any(isinstance(a, Local) and a.name in names for a in i.args):
                if i.op == "sext" or (i.op == "icmp" and i.pred in ("slt", "sle", "sgt", "sge")):
                    return True
        return False

    def _invariant(self, val, lp):
        if isinstance(val, ConstInt):
            return True
        if isinstance(val, Local):
            if val.name in self.params:
                return True
            b = self.block_of.get(val.name)
            return b is not None and b not in lp.body
        return False

    def _gep(self, base_val, idxs, src_ty, env, ins):
        base = self.v(base_val, env)
        if not isinstance(base, PtrV):
            return None
        off = base.off
        t = src_ty
        terms = []
        base_terms = [x for x in base.terms if not _is_zero(x)]
        for n, iv in enumerate(idxs):
            if n == 0:
                size = self.L.alloc_size(t)
            else:
                rt = self.L.resolve(t)
                if isinstance(rt, StructType):
                    if not isinstance(iv, ConstInt):
                        raise _Bail("struct gep")
                    terms.append(_cint(self.L.field_offsets(rt)[iv.value], 64))
                    t = rt.fields[iv.value]
                    continue
                if isinstance(rt, (ArrType, VecType)):
                    t = rt.elem
                    size = self.L.alloc_size(t) if isinstance(rt, ArrType) else self.L.info(t)[0]
                else:
                    raise _Bail("gep type")
            x = self.v(iv, env)
            if isinstance(x, VecV) or x is None:
                raise _Bail("vector gep")
            if x.w < 64:
                x = IntV(bv.SignExt(64 - x.w, x.W), x.E, 64, x.meta, x.eb, x.ext == "s")
            if size != 1:
                c = _cint(size, 64)
                E, eb = _scale_exact(x, size)
                W = bv.Extract(63, 0, E) if x.lw else x.W * c.W
                x = IntV(W, E, 64, x.meta.plus(
                    side=[self._side(bv.And(E >= -(1 << 63), E < (1 << 63)))]), min(eb, 65),
                    x.lw)
            terms.append(x)
        for x in terms:
            lw = off.lw and x.lw
            E = off.E + x.E
            off = IntV(bv.Extract(63, 0, E) if lw else off.W + x.W, E, 64,
                       Meta.merge(off.meta, x.meta).plus(
                wide=not (_is_const(off) or _is_const(x)) or off.meta.wide or x.meta.wide),
                min(max(off.eb, x.eb) + 1, 66), lw)
        return PtrV(base.root, off, base.space,
                    base_terms + [x for x in terms if not _is_zero(x)] or [off])

    def _load(self, ins, env):
        ty = ins.ty
        p = self.v(ins.args[0], env)
        if isinstance(ty, PtrType):
            return PtrV(None, _cint(0, 64), ty.addrspace)
        if isinstance(p, PtrV) and isinstance(p.root, int) and p.space == 2 and \
                _is_const(p.off):
            off = _const_val(p.off)
            return self._const_load(p.root, off, ty)
        if isinstance(p, PtrV) and isinstance(p.root, tuple) and p.root[0] == "global":
            g = self.m.globals.get(p.root[1])
            fc = {e.get("global") for e in (self.m.function_constants or [])
                  if isinstance(e, dict)}
            if g is not None and (g.name in fc or g.externally_initialized) and \
                    isinstance(ty, IntType):
                if ty.bits == 1:
                    rv = self.fc_values.get(g.name)
                    if rv is not None:
                        return BoolV(bv.BoolVal(bool(rv)))
                    return BoolV(bv.Bool(f"fc:{g.name}"))
                rv = self.fc_values.get(g.name)
                if rv is not None:
                    return _cint(rv, ty.bits)
                return self._leaf(f"fc:{g.name}", f"function constant {g.name}", "fc",
                                  ty.bits, True)
        data = not (isinstance(p, PtrV) and p.space == 2)
        return self._opaque(ty, data=data)

    def _const_load(self, root, off, ty):
        ka = self.kinfo.args[root] if root < len(self.kinfo.args) else None
        nm = (ka.name if ka and ka.name else f"buffer{root}")
        signed = not _UNSIGNED_TYPES.match((ka.type_name if ka else "") or "")
        tsz = (ka.type_size if ka and ka.type_size else None)
        if isinstance(ty, IntType):
            if ty.bits == 1:
                return BoolV(bv.Bool(f"c:{nm}+{off}"))
            esz = max(1, ty.bits // 8)
            if tsz == esz and off % esz == 0:
                desc = f"{nm}[{off // esz}]" if off else nm
            elif off == 0 and tsz == esz:
                desc = nm
            else:
                desc = f"{nm}+{off}B"
            rec = self.recorded.get((root, off, ty.bits))
            return self._leaf(f"c:{nm}+{off}:{ty.bits}", desc, "const", ty.bits, signed,
                              recorded=rec)
        if isinstance(ty, VecType) and isinstance(ty.elem, IntType):
            esz = max(1, ty.elem.bits // 8)
            return VecV([self._const_load(root, off + i * esz, ty.elem) for i in range(ty.n)])
        return None

    def _call(self, ins, env):
        name = ins.extra.get("callee", "")
        ty = ins.ty
        m = _MINMAX.match(name)
        if m and len(ins.args) == 2 and isinstance(ty, IntType):
            a, b = self.v(ins.args[0], env), self.v(ins.args[1], env)
            if isinstance(a, IntV) and isinstance(b, IntV):
                signed = (m.group(1) or m.group(4)) == "s"
                ismin = (m.group(2) or m.group(3)) == "min"
                cw = (a.W < b.W) if signed else bv.ULT(a.W, b.W)
                ce = a.E < b.E
                if ismin:
                    return IntV(bv.If(cw, a.W, b.W), bv.If(ce, a.E, b.E), a.w,
                                Meta.merge(a.meta, b.meta), max(a.eb, b.eb))
                return IntV(bv.If(cw, b.W, a.W), bv.If(ce, b.E, a.E), a.w,
                            Meta.merge(a.meta, b.meta), max(a.eb, b.eb))
        if isinstance(ty, VoidType) or ty is None:
            return None
        return self._opaque(ty)

    # ------------------------------------------------------------------ conditions
    def path_conds(self, lbl, env=(), within=None):
        out = []
        a = lbl
        d = self.idom.get(a)
        while d is not None and d != a:
            if within is None or d in within:
                t = self.blocks[d].instrs[-1]
                if t.op == "condbr":
                    tl, fl = t.extra["true"], t.extra["false"]
                    if tl != fl:
                        if self.edge_dominates(d, tl, lbl):
                            c = self._cond(t.args[0], env)
                            if c is not None:
                                out.append(c)
                        elif self.edge_dominates(d, fl, lbl):
                            c = self._cond(t.args[0], env)
                            if c is not None:
                                out.append(c.neg())
                elif t.op == "switch":
                    x = self._safe(t.args[0], tuple(sorted(dict(env, **{"#cond": "1"}).items())))
                    if isinstance(x, IntV):
                        for cv, cl in t.extra["cases"]:
                            if sum(1 for _, l2 in t.extra["cases"] if l2 == cl) == 1 and \
                                    cl != t.extra["default"] and self.edge_dominates(d, cl, lbl):
                                out.append(BoolV(x.W == bv.BitVecVal(cv, x.w), x.meta,
                                                 x.E == cv))
            a, d = d, self.idom.get(d)
        return out

    def _safe(self, val, env):
        try:
            return self.v(val, env)
        except (_Bail, Unsupported, TypeError):
            return None

    def _cond(self, val, env):
        env = tuple(sorted(dict(env, **{"#cond": "1"}).items()))
        c = self._safe(val, env)
        return c if isinstance(c, BoolV) else None

    def loop_cond(self, h):
        """k_h == 0, or the loop went around once more from iteration k_h - 1."""
        if h in self._loopcond_memo:
            return self._loopcond_memo[h]
        self._loopcond_memo[h] = None
        lp = self.loops[h]
        k, _ = self._kvar(h, ())
        env = ((h, "prev"),)
        alts, metas = [], []
        for latch in lp.latches:
            conds = self.path_conds(latch, env, within=lp.body)
            t = self.blocks[latch].instrs[-1]
            if t.op == "condbr":
                cont_if_true = t.extra["true"] == h
                c = self._ordered_exit(t.args[0], h, env, cont_if_true)
                if c is None:
                    c = self._cond(t.args[0], env)
                    if c is not None and not cont_if_true:
                        c = c.neg()
                if c is not None:
                    conds.append(c)
            alts.append(bv.And(*[c.both() for c in conds]) if conds else bv.BoolVal(True))
            metas.extend(c.meta for c in conds)
        r = BoolV(bv.Or(k == 0, *alts), Meta.merge(*metas).plus(loops=[h]))
        self._loopcond_memo[h] = r
        return r

    def _ordered_exit(self, cond, h, env, cont_if_true):
        """A latch that loops while `x != y` (x moving with the loop counter, y invariant)
        has passed every earlier iteration too, so x has not yet reached y: strengthen the
        test of iteration k-1 to "x is still on its starting side of y" (exact values)."""
        if not isinstance(cond, Local):
            return None
        ins = self.defs.get(cond.name)
        if ins is None or ins.op != "icmp" or ins.pred not in ("eq", "ne"):
            return None
        if (ins.pred == "ne") != cont_if_true:
            return None          # loops while equal: nothing to strengthen
        envc = tuple(sorted(dict(env, **{"#cond": "1"}).items()))
        try:
            xp, yp = self.v(ins.args[0], envc), self.v(ins.args[1], envc)
            xn, yn = self.v(ins.args[0], (("#cond", "1"),)), self.v(ins.args[1], (("#cond", "1"),))
        except (_Bail, Unsupported, TypeError):
            return None
        if not all(isinstance(q, IntV) for q in (xp, yp, xn, yn)):
            return None
        dx, dy = h in xp.meta.loops, h in yp.meta.loops
        if dx and not dy:
            X, Y, Xn = xp, yp, xn
        elif dy and not dx:
            X, Y, Xn = yp, xp, yn
        else:
            return None
        up, down = Xn.E > X.E, Xn.E < X.E
        c = bv.Or(bv.And(up, X.E < Y.E), bv.And(down, X.E > Y.E),
                  bv.And(bv.Not(up), bv.Not(down), X.W != Y.W))
        return BoolV(c, Meta.merge(X.meta, Y.meta, Xn.meta))

    # ------------------------------------------------------------------ accesses
    def accesses(self):
        out = []
        for b in self.fn.blocks:
            if b.label not in self.reach:
                continue
            for ins in b.instrs:
                if ins.op == "load":
                    out.append((ins, ins.args[0], self._size(ins.ty), "load", b.label))
                elif ins.op == "store":
                    out.append((ins, ins.args[1], self._size(ins.args[0].ty), "store",
                                b.label))
                elif ins.op in ("atomicrmw", "cmpxchg"):
                    out.append((ins, ins.args[0], self._size(ins.args[-1].ty), ins.op,
                                b.label))
                elif ins.op == "call":
                    nm = ins.extra.get("callee", "")
                    if nm.startswith(("llvm.lifetime", "llvm.dbg", "llvm.assume",
                                      "air.is_uniform")):
                        continue
                    for a in ins.args:
                        t = getattr(a, "ty", None)
                        if isinstance(t, PtrType) and t.addrspace in (1, 2):
                            out.append((ins, a, self._size(t.pointee), "call " + nm, b.label))
        return out

    def _size(self, t):
        try:
            return max(1, self.L.info(t)[0])
        except Exception:  # noqa: BLE001
            return 1

    def _builtin_constraints(self, keys):
        cs = []
        lv = self.leaves

        def var(nm):
            lf = lv.get(nm)
            return _zx(lf.var, lf.w) if lf is not None else None
        for key in sorted(keys):
            lf = lv.get(key)
            if lf is None or lf.kind != "builtin":
                continue
            x = _zx(lf.var, lf.w)
            base = key.split(".")[0]
            if base in ("lane", "qlane"):
                cs.append(x < (32 if base == "lane" else 4))
            elif base in ("sgid", "qgid"):
                cs.append(x < (32 if base == "sgid" else 256))
            elif base == "lindex":
                cs.append(x < 1024)
            elif base in ("tpsg", "tew", "sgptg", "dsgptg", "qgptg", "dqgptg", "tptg", "dtptg"):
                cs.append(bv.And(x >= 1, x <= 1024))
            elif base in ("tgpg", "tpg", "dtgpg", "gsize"):
                cs.append(x >= 1)
        for ax in _AXES:
            tid, tgid, lid = var(f"tid.{ax}"), var(f"tgid.{ax}"), var(f"lid.{ax}")
            tptg, tgpg, tpg = var(f"tptg.{ax}"), var(f"tgpg.{ax}"), var(f"tpg.{ax}")
            if lid is not None:
                cs.append(lid < 1024)
                if tptg is not None:
                    cs.append(lid < tptg)
            # realism: fewer than 2^31 threads along one grid dimension (hosts pass grid
            # sizes through int)
            for g in (tid, tgid, tpg, tgpg):
                if g is not None:
                    cs.append(g < (1 << 31))
            if tgid is not None and tgpg is not None:
                cs.append(tgid < tgpg)
            if tid is not None and tpg is not None:
                cs.append(tid < tpg)
            if tid is not None and tgid is not None and lid is not None and tptg is not None:
                cs.append(tid == tgid * tptg + lid)
            if tgid is not None and tptg is not None:
                cs.append(tgid * tptg < TWO32)
        tps = [var(f"tptg.{a}") for a in _AXES]
        if all(t is not None for t in tps):
            cs.append(tps[0] * tps[1] * tps[2] <= 1024)
        # realism: the launch is not larger than the memory it works on -- at most `cap`
        # threads in all (a lower bound of the thread count per axis is used)
        per_axis = []
        for ax in _AXES:
            tid, tgid, lid = var(f"tid.{ax}"), var(f"tgid.{ax}"), var(f"lid.{ax}")
            tptg, tgpg, tpg = var(f"tptg.{ax}"), var(f"tgpg.{ax}"), var(f"tpg.{ax}")
            n = tpg if tpg is not None else (tid + 1 if tid is not None else None)
            if n is None:
                g = tgpg if tgpg is not None else (tgid + 1 if tgid is not None else None)
                if g is not None:
                    n = g * tptg if tptg is not None else g
            if n is not None:
                per_axis.append(n)
        if len(per_axis) >= 2:
            prod = per_axis[0]
            for n in per_axis[1:]:
                prod = prod * n
            cs.append(prod <= self.cap)
        return cs

    def check_access(self, ins, ptrval, size, kind, lbl):
        q = self.query(ptrval, size, lbl)
        if q is None or isinstance(q, dict):
            return q
        ka, off, allm, base, rest, under = q
        r = self.solve_access(ins, kind, ka, size, off, allm, base, rest)
        # an accumulator followed for one iteration only: no report proves nothing
        return {"status": "unknown"} if r is None and under else r

    def path_key(self, lbl):
        """What query() takes from block lbl: its path conditions (terms are hash-consed and
        kept for the whole kernel: equal conditions have one id) and the loops it is in."""
        return (tuple(sorted(c.both().id for c in self.path_conds(lbl))),
                tuple(sorted(self.loops_of.get(lbl, []))))

    def _sides(self, m):
        """The side constraints of meta `m`, each under its guards."""
        out = []
        for sid, g in sorted(m.side, key=lambda x: (x[0], sorted(x[1]))):
            ge = self._guard_expr(sorted(g))
            out.append(self.side[sid] if ge is None else bv.Implies(ge, self.side[sid]))
        return out

    def query(self, ptrval, size, lbl):
        """(arg, offset value, merged meta, base constraints, rest, under) or None if nothing
        can wrap; rest: None, or (R, the summands R stands for); under: the offset follows an
        accumulator for one iteration only ({"status": "unknown"} when nothing else wraps)."""
        p = self.v(ptrval, ())
        if not isinstance(p, PtrV) or not isinstance(p.root, int):
            return None
        ka = self.kinfo.args[p.root] if p.root < len(self.kinfo.args) else None
        if ka is None or ka.kind != "buffer" or (ka.buffer_size is not None and
                                                 ka.buffer_size < (1 << 20)):
            return None
        under = any(t.meta.under for t in p.terms)
        if not p.off.meta.ops:
            return {"status": "unknown"} if under else None
        # Summands of the offset that cannot wrap (no narrow arithmetic) only shift the
        # address: abstract them as one non-negative value R (0 for the smallest buffer).
        # The wrapping summands are kept exactly; each is a non-negative offset.
        narrow = [t for t in p.terms if t.meta.ops]
        pure = [t for t in p.terms if not t.meta.ops]
        side, rest = [], None
        if pure:
            self._fresh += 1
            R = bv.BitVec(f"rest#{self._fresh}", EXW)
            side.append(bv.And(R >= 0, R < self.cap))
            rest = (R, IntV(sum(t.W for t in pure), sum(t.E for t in pure), 64,
                            Meta.merge(*(t.meta for t in pure))))
        E = W = None
        eb = 2
        for t in narrow:
            side.append(t.E >= 0)
            E = t.E if E is None else E + t.E
            W = t.W if W is None else W + t.W
            eb = max(eb, t.eb) + 1
        if pure:
            E = E + R
            W = W + bv.Extract(63, 0, R)
        off = IntV(W, E, 64, Meta.merge(*(t.meta for t in narrow)), eb)
        conds = self.path_conds(lbl)
        metas = [off.meta] + [c.meta for c in conds]
        loops_done = set()
        loopcs = []
        for _ in range(8):
            loops = set().union(*(m.loops for m in metas)) - loops_done
            loops |= set(self.loops_of.get(lbl, [])) - loops_done
            if not loops:
                break
            for h in sorted(loops):
                loops_done.add(h)
                c = self.loop_cond(h)
                if c is not None:
                    loopcs.append(c)
                    metas.append(c.meta)
        allm = Meta.merge(*metas)
        base = [*self._sides(allm), *side, *(c.both() for c in conds + loopcs),
                *self._builtin_constraints(allm.leaves)]
        Eoff = off.E
        Wext = _sx(off.W, 64)
        base += [Eoff >= 0, Eoff + size <= self.cap, Wext != Eoff]
        # An index that grows past 2^(w-1) with non-negative scales puts the exact address at
        # >= 2^(w-1) bytes.  Smaller exact addresses need huge intermediates that cancel
        # (e.g. a wrapped product minus a large offset): not the bug class sought.
        wmax = max((self.ops[i][5] for i, _ in off.meta.ops), default=32)
        base.append(Eoff + size > (1 << (min(wmax, 32) - 1)))
        seen, uniq = set(), []
        for b in base:          # terms are hash-consed: equal constraints share an id
            if b.id not in seen:
                seen.add(b.id)
                uniq.append(b)
        return ka, off, allm, uniq, rest, under

    def solve_access(self, ins, kind, ka, size, off, allm, base, rest=None):
        Eend = off.E + size

        def solve(extra, conflicts=STEP_CONFLICTS, seed=0, fixed=None):
            """('sat', model) / ('unsat', None) / ('unknown', None) of base and extra with the
            inputs of `fixed` (input -> int) set to their values: a model maps inputs to ints
            (a missing one is 0, bv.value). The values are substituted, not asserted: a product
            with a known factor is then a sum of shifts, not a multiplier for the solver."""
            cs = list(base) + list(extra)
            if seed:
                # CaDiCaL's search depends on the order of the clauses: a reordering is the
                # cheapest diversification
                random.Random(seed).shuffle(cs)
            fixed = fixed or {}
            if fixed:
                c = bv.substitute(bv.And(*cs), *((x, bv.BitVecVal(v, x.w)) for x, v in fixed.items()))
                if bv.is_bv_value(c):
                    return ("sat", dict(fixed)) if c.p else ("unsat", None)
                cs = [c]
            self.sv.conflicts = conflicts
            r, m = self.sv.symbcheck(cs)
            return r, (None if m is None else {**fixed, **m})

        def val(m, e):
            return _signed(bv.value(e, m), e.w)

        t0 = time.time()
        r, model = solve([], self.conflicts)
        for seed in range(1, self.retries + 1):
            if r != "unknown":
                break
            r, model = solve([], max(5_000, self.conflicts // 3), seed=seed)
        if r != "sat":
            return {"status": "unknown", "time": time.time() - t0} if r == "unknown" else None
        best = val(model, Eend)
        # Smallest buffer: the search cannot bisect the end address directly (finding a product
        # of two unknowns inside a narrow range is factoring-hard for bit-blasting), so do a
        # coordinate descent: free one source value at a time, keep the others at the
        # current model (the problem is then linear) and bisect.  The result is the
        # smallest trigger found, not a proved minimum.
        coords = [self.leaves[k].var for k in sorted(allm.leaves) if k in self.leaves]
        coords += [self.kvars[h] for h in sorted(allm.loops) if h in self.kvars]
        budget = self.sv.work + self.min_work
        for _restart in range(2):
            for _round in range(3):
                improved = False
                for v in coords:
                    if self.sv.work > budget:
                        break
                    fix = {x: bv.value(x, model) for x in coords + self.selectors if x is not v}
                    lo, hi, steps = 1, best, 0
                    while hi - lo > max(1, hi >> 12) and steps < 40 and self.sv.work <= budget:
                        steps += 1
                        mid = (lo + hi) // 2
                        rr, m2 = solve([Eend <= mid], fixed=fix)
                        if rr == "sat":
                            model = m2
                            hi = val(model, Eend)
                        elif rr == "unsat":
                            lo = mid + 1
                        else:
                            break
                    if hi < best:
                        best, improved = hi, True
                if not improved:
                    break
            if self.sv.work > budget:
                break
            # another combination of choices (phi incomings) with a smaller buffer?
            fixed = [x == bv.value(x, model) for x in self.selectors]
            if not fixed:
                break
            rr, m2 = solve([Eend < best, bv.Not(bv.And(*fixed))])
            if rr != "sat":
                break
            model, best = m2, val(m2, Eend)
        rr, _ = solve([Eend < best])
        lo = best if rr == "unsat" else 1
        grow = [(oid, g) for oid, g in sorted(off.meta.ops, key=lambda i: (self.ops[i[0]][0], i[0], sorted(i[1])))
                if self.ops[oid][2] in GROW]
        culprit, _ = self._culprit(off, model)
        if grow and culprit is not None and culprit["op"] not in GROW:
            # the culprit named first is a product or narrowing cast that wraps as the culprit
            # does (both ways, or signed), when one does in some model of this size
            wraps = []
            for oid, g in grow:
                _, _, _, E, W, w, _ = self.ops[oid]
                ge = self._guard_expr(sorted(g))
                both = [E != _zx(W, w)] if culprit["wraps"] == "both" else []
                wraps.append(bv.And(E != _sx(W, w), *both, *([] if ge is None else [ge])))
            rr, m2 = solve([Eend <= best, bv.Or(*wraps)])
            if rr == "sat":
                model, best = m2, val(m2, Eend)
        # j steps of `acc += c ? a : b` in k iterations, any j <= k: a model with k much larger
        # than j is a thread for any pattern of c that takes a often enough (j = k is one only
        # when c always holds), and few steps keep the loop short; ask for one, at the same size
        taken = [(j, k) for j, k in self.acc_steps if bv.value(j, model) > 0]
        for cap, f in ((16, 1024), (None, 1024), (None, 2)) if taken else ():
            few = [j <= cap for j, _ in taken] if cap else []
            rr, m2 = solve([Eend <= best, *few, *(k >= j * f for j, k in taken)])
            if rr == "sat":
                model, best = m2, val(m2, Eend)
                break
        if rest is not None:
            # R stands for the summands that cannot wrap: give them values a thread has, so
            # the offsets reported are a thread's (R alone may be, say, 2 mod 4 for a float)
            R, P = rest
            loopcs = [c for h in sorted(P.meta.loops - allm.loops)
                      if (c := self.loop_cond(h)) is not None]
            pm = Meta.merge(allm, P.meta, *(c.meta for c in loopcs))
            fix = {x: bv.value(x, model) for x in coords + self.selectors}
            cs = [R == P.E, *self._sides(pm), *self._builtin_constraints(pm.leaves),
                  *(c.both() for c in loopcs)]
            rr, m2 = solve(cs + [Eend <= best], fixed=fix)
            if rr != "sat":
                rr, m2 = solve(cs, fixed=fix)
            if rr != "sat":
                # no thread found with these values: undecided rather than a witness no
                # thread produces
                return {"status": "unknown", "time": time.time() - t0}
            model, allm = m2, pm
            best = max(best, val(model, Eend))
        rep = self._report(ins, kind, ka, size, off, model, best, allm, lo)
        if rep is None:
            return None
        # other products on this address that can wrap too (each its own witness)
        seen = {(rep["culprit"] or {}).get("air_line")}
        also = []
        for oid, g in sorted(off.meta.ops, key=lambda i: (self.ops[i[0]][0], i[0], sorted(i[1]))):
            line, dbg, what, E, W, w, _ = self.ops[oid]
            if what not in ("mul", "shl", "trunc") or line in seen or len(seen) > 6:
                continue
            seen.add(line)
            ge = self._guard_expr(sorted(g))
            wrap = bv.And(E != _sx(W, w), E != _zx(W, w))
            rr, m3 = solve([wrap] + ([ge] if ge is not None else []))
            if rr == "sat":
                also.append({"air_line": line, "op": what,
                             "src": self.dbg.loc(dbg) if (self.dbg and dbg) else None,
                             "bytes": val(m3, Eend)})
        rep["also"] = also
        return rep

    def _culprit(self, off, model):
        """(culprit, narrow_only) of a model: the operation of the offset that wraps although
        its operands are still exact (None if none does), and whether every such operation is
        narrower than 32 bits."""
        def ev(e):
            return bv.value(e, model)

        def sev(e):
            return _signed(bv.value(e, model), e.w)
        culprit = None
        cands = []
        for oid, g in sorted(off.meta.ops, key=lambda i: (self.ops[i[0]][0], i[0], sorted(i[1]))):
            ge = self._guard_expr(sorted(g))
            if ge is not None and not ev(ge):
                continue
            line, dbg, what, E, W, w, opnds = self.ops[oid]
            e = sev(E)
            ws, wu = sev(W), ev(W)
            if any(sev(oE) not in (sev(oW), ev(oW)) for oE, oW in opnds):
                continue        # an operand already differs: the wrap happened upstream
            # products and narrowing casts first: they are what grows an index past 2^31
            grow = 0 if what in GROW else 1
            if e != ws and e != wu:
                cands.append((0, grow, line, dbg, what, w, e, oid))
            elif e != ws:
                cands.append((1, grow, line, dbg, what, w, e, oid))
        narrow_only = bool(cands) and all(c[5] < 32 for c in cands)
        if cands:
            cands.sort(key=lambda c: (c[0], c[1], c[2]))
            cands = [(c[0],) + c[2:] for c in cands]
            pr, line, dbg, what, w, e, oid = cands[0]
            culprit = {"air_line": line, "op": what, "bits": w, "exact": e,
                       "flags": self.op_flags.get(oid, []),
                       "src": self.dbg.loc(dbg) if (self.dbg and dbg) else None,
                       "wraps": "both" if pr == 0 else "signed"}
        return culprit, narrow_only

    def _report(self, ins, kind, ka, size, off, model, best, allm, lo):
        """The report for a model (None if no narrow operation wraps in it: the difference
        then comes from something outside the bug class, e.g. an unmodelled value)."""
        culprit, narrow_only = self._culprit(off, model)
        if culprit is None:
            return None

        def ev(e):
            return bv.value(e, model)

        def sev(e):
            return _signed(bv.value(e, model), e.w)
        trig, leaves = {}, {}
        for key in sorted(allm.leaves):
            lf = self.leaves.get(key)
            if lf is None or lf.kind == "data" or key.startswith(("v#", "undef#", "bitcast#")):
                continue
            item = {"value": sev(lf.var) if lf.signed else ev(lf.var)}
            if lf.kind != "acc":
                leaves[key] = item["value"]     # the leaves a thread of the Lean model has
            if lf.recorded is not None:
                item["recorded"] = lf.recorded
            trig[lf.desc] = item
        for h in sorted(allm.loops):
            if h in self.kvars:
                trig[f"iteration of loop %{h}"] = {"value": sev(self.kvars[h])}
        loc = (ins.extra.get("md") or {}).get("dbg")
        return {
            "status": "sat",
            "access": kind, "arg": ka.name or f"buffer{ka.index}",
            "arg_index": ka.location_index, "elem_size": size,
            "air_line": ins.line, "src": self.dbg.loc(loc) if (self.dbg and loc) else None,
            "min_bytes": best, "min_bytes_lower": lo,
            "exact_offset": sev(off.E),
            "wrapped_offset": sev(off.W),
            "culprit": culprit, "trigger": trig, "model": leaves,
            "data_dependent": allm.data,
            "narrow_only": narrow_only,
            "mixed_width": bool(off.meta.wide),
        }


class _GepStep:
    """Loop-invariant element step of a pointer induction variable (behaves like a Value)."""

    def __init__(self, idx, size):
        self.idx, self.size = idx, size

    def __eq__(self, o):
        return isinstance(o, _GepStep) and o.idx == self.idx and o.size == self.size

    def __hash__(self):
        return hash(("gs", str(self.idx), self.size))


_INPROGRESS = object()


# --------------------------------------------------------------------------- debug info


class DbgResolver:
    """Resolves `!dbg !N` attachments to `file:line` (innermost inlined location)."""

    def __init__(self, ll_path):
        self._cache = {}
        self.ok = False
        try:
            from air_ref.parse import _md_text, build_index
            self.idx = build_index(str(ll_path))
            self._md_text = _md_text
            with open(ll_path, "rb") as fh:
                self.mm = mmap.mmap(fh.fileno(), 0, access=mmap.ACCESS_READ)
            self.ok = True
        except Exception:  # noqa: BLE001
            pass

    def text(self, ref):
        r = int(str(ref).lstrip("!"))
        t = self._cache.get(r)
        if t is None:
            t = self._md_text(self.mm, self.idx, r)
            self._cache[r] = t
        return t

    def loc(self, ref):
        if not self.ok or not ref:
            return None
        try:
            t = self.text(ref)
            m = re.search(r"DILocation\(line: (\d+)(?:, column: \d+)?, scope: (!\d+)", t)
            if not m:
                return None
            line, scope = int(m.group(1)), m.group(2)
            for _ in range(32):
                st = self.text(scope)
                fm = re.search(r"\bfile: (!\d+)", st)
                if fm:
                    ft = self.text(fm.group(1))
                    nm = re.search(r'filename: "([^"]*)"', ft)
                    return f"{nm.group(1) if nm else '?'}:{line}"
                sm = re.search(r"\bscope: (!\d+)", st)
                if not sm:
                    break
                scope = sm.group(1)
            return f"?:{line}"
        except Exception:  # noqa: BLE001
            return None


def lean_request(module, kname, **kw):
    """`overflow.lean_request` for a parsed module: its AIR file and Lean's reading of it."""
    from air_ref import air_file

    from airlean import airinfo, overflow
    ll = air_file(module)
    return overflow.lean_request(ll, kname, airinfo.kernel(ll, kname), **kw)


@bv.fresh_context()
def analyze_module(module, kname, *, ll_path="", cap=DEFAULT_CAP, conflicts=DEFAULT_CONFLICTS,
                   recorded=None, fc_values=None, dbg=None, kernel_work=KERNEL_WORK,
                   budget_s=WALL_CAP_S, launch=None) -> KernelResult:
    """The accesses of one kernel. No access is started once the kernel's queries did
    kernel_work units of work (the same in every run), or, as a safety cap that depends on
    machine load, budget_s seconds: either sets `error`, and the accesses left are not analysed.

    Lean decides first (`lean_run`): an access it proves clean is clean and gets no search;
    with a recorded `launch` a wrap in one of its threads is DEFINITE (`lean_definite`)."""
    t0 = time.time()
    kr = KernelResult(kname, str(ll_path))
    try:
        fa = FnAnalysis(module, kname, cap=cap, conflicts=conflicts, recorded=recorded,
                         fc_values=fc_values, dbg=dbg)
    except Exception as e:  # noqa: BLE001
        kr.error = f"setup: {type(e).__name__}: {e}"
        return kr
    clean, definite = set(), set()
    # Lean first: accesses it proves clean need no search; with a recorded launch it also
    # runs the corner threads of that launch
    reqs = [lean_request(module, kname, cap=cap, fc_values=fc_values)]
    if launch is not None:
        reqs.append(lean_request(module, kname, cap=cap, fc_values=fc_values, launch=launch))
    ans = lean_run(reqs)
    kr.lean_error = ans[0].get("error")
    if ans[0].get("checked"):
        accs = ans[0]["accesses"]
        clean = {(a["line"], a["kind"]) for a in accs if a["verdict"] == "clean"} - \
            {(a["line"], a["kind"]) for a in accs if a["verdict"] != "clean"}
    if len(ans) > 1:
        kr.lean_definite = lean_definite(ans[1])
        # a wrap at the recorded sizes says more than a model of free sizes
        definite = {(a["line"], a["kind"]) for a in kr.lean_definite}
    seen = set()
    for ins, ptr, size, kind, lbl in fa.accesses():
        kr.accesses += 1
        try:
            # one SSA pointer is one offset expression; what else the query depends on is
            # the access's block (its path conditions and loops)
            key = (getattr(ptr, "name", None) or str(ptr), size, fa.path_key(lbl))
            if key in seen:
                continue
            seen.add(key)
            if (ins.line, kind) in definite:
                continue
            if (ins.line, kind) in clean:
                kr.lean_clean += 1
                continue
            if fa.sv.work > kernel_work:
                kr.error = f"kernel work {kernel_work} exceeded"
                break
            if time.time() - t0 > budget_s:
                kr.error = f"wall-clock cap {budget_s:.0f}s exceeded"
                break
            r = fa.check_access(ins, ptr, size, kind, lbl)
        except (_Bail, Unsupported):
            r = {"status": "unknown"}
        except TypeError as e:          # terms of other widths (bv._bin)
            r = {"status": "unknown"}
            kr.error = f"terms: {e}"
        except RecursionError:
            r = {"status": "unknown"}
        if r is None:
            continue
        if r.get("status") == "unknown":
            kr.unknown += 1
            kr.undecided.append((ins.line, kind))
            continue
        kr.narrow_accesses += 1
        r["kernel"] = kname
        kr.reports.append(r)
    kr.seconds = time.time() - t0
    return kr


def analyze_ll(ll_path, kernels=None, **kw) -> list:
    from air_ref.parse import list_kernels, load_kernel
    ll_path = str(ll_path)
    names = kernels if kernels is not None else list_kernels(ll_path)
    dbg = DbgResolver(ll_path)
    out = []
    for k in names:
        try:
            m = load_kernel(ll_path, k)
        except Exception as e:  # noqa: BLE001
            out.append(KernelResult(k, ll_path, error=f"parse: {type(e).__name__}: {e}"))
            continue
        out.append(analyze_module(m, k, ll_path=ll_path, dbg=dbg if dbg.ok else None, **kw))
    return out
