"""Path-sensitive symbolic executor for one AIR kernel and one launch ("one symbolic thread").

The executor runs the kernel once for a *symbolic* thread: thread_position_in_threadgroup
and threadgroup_position_in_grid are bit-vector inputs (bv.py) constrained to the real ranges of the
launch (including the partial edge threadgroups of dispatchThreads launches), every other
input is concrete (setBytes data, buffer lengths, function constants) unless the caller
made it symbolic (symbolic-size mode, see check.py).

Memory model
  * device / constant buffers, setBytes, globals: the allocations of sem_ref's
    Machine.setup() (same sizes, same whole-MTLBuffer modelling). A load returns the
    recorded bytes only if the snapshot is valid, the buffer is never written by this
    launch (no writable view of the same MTLBuffer) and the address is concrete (or has a
    small symbolic range: if-then-else over the candidates); otherwise a fresh symbolic
    value marked "data-dependent". Stores to them are checked and otherwise ignored.
  * threadgroup memory: checked; loads are fresh values (other threads write it).
  * thread memory (alloca): precise per-path cell map (leaf values at byte offsets).
Barriers are no-ops; SIMD/quad collectives return fresh (data-dependent) values.

Checks (each one is a solver query "path condition AND violation" (solver.py), unless
intervals already decide it):
  * every load/store/atomic/memset/memcpy/simdgroup_matrix access: offset in bounds
    -> oob-read / oob-write at the access line
  * poison (nsw/nuw/exact, shift >= width, fptoi out of range) reaching a memory address,
    a branch/switch condition or a divisor -> int-overflow at the line that made it
  * integer division / remainder by zero (or INT_MIN / -1) -> div-by-zero
  * executing `unreachable` -> undef-use
Every satisfiable check becomes a Candidate with its full formula; check.py turns
candidates into findings only after the concrete interpreter reproduced them.
"""
from __future__ import annotations

import itertools
import os
import time
from collections import Counter


from air_ref.ast import (ArrType, ConstAgg, ConstExpr, ConstFloat, ConstInt, ConstNull,
                               FloatType, GlobalRef, IntType, Local, MetadataValue,
                               Poison, PtrType, StructType, Undef, Unsupported, VecType,
                               VoidType, ZeroInit)
from sem_ref import fp
from sem_ref.compile import reaches_exit
from sem_ref.layout import FLOAT_FROM_BITS, Codec, Layout
from sem_ref.state import PTR_CENTER, PTR_SHIFT

from airlean.symb import bv, solver
from . import values as V
from .values import FUNK, S, FSym, Ptr, PtrUnknown, mask

from airlean.assumptions import SIMD_WIDTH as SIMD
ALLOCA_UID0 = 1 << 20
POISON_CAP = 24
# A query that symbcheck decides stops after QUERY_CONFLICTS conflicts of CaDiCaL: a limit on
# solver work, not a wall clock, so the answer does not depend on machine load.
QUERY_CONFLICTS = solver.CONFLICTS
# The exploration budget (budget_s) is deterministic work, in estimated nanoseconds of CPU
# (WORK_PER_S per second of budget): the solver's (solver.py) and STEP_WORK per interpreted
# instruction (a step took 40-50 us of CPU on MLX layer_norm, rader_fft and
# implicit_gemm_conv_2d, under load). The wall clock only stops a run at WALL_CAP times the
# budget (a safety cap: the run is then incomplete, a decided answer is never changed by it).
WORK_PER_S = 1_000_000_000
STEP_WORK = 45_000
WALL_CAP = 4
# AIRLEAN_SYMB_DUMP=DIR writes every solver query as a symbcheck query into DIR, with the
# answer and time in its first line (docs/analyses.md#symbolic-execution-stage-c-airleansymb).
DUMP_DIR = os.environ.get("AIRLEAN_SYMB_DUMP")
_dumped = itertools.count()


def _dump(cs, r, dt):
    path = os.path.join(DUMP_DIR, f"q{os.getpid()}-{next(_dumped)}.q")
    with open(path, "w") as f:
        f.write(f"# {r} {dt:.6f}\n{bv.to_query(cs)}")


class PathAbort(Exception):
    """Stop exploring the current path (unsupported construct, budget): verdict incomplete."""


class Budget(Exception):
    """Global work / path budget or the wall-clock cap exhausted."""


class Candidate:
    __slots__ = ("kind", "line", "msg", "formula", "dd", "region")

    def __init__(self, kind, line, msg, formula, dd, region=None):
        self.kind = kind
        self.line = line
        self.msg = msg
        self.formula = formula
        self.dd = dd
        self.region = region


# --------------------------------------------------------------------------- CFG info

class FnInfo:
    def __init__(self, fn):
        self.fn = fn
        self.blocks = {b.label: b for b in fn.blocks}
        self.defs = {i.res: i for b in fn.blocks for i in b.instrs if i.res is not None}
        self.entry = fn.blocks[0]
        succ = {}
        for b in fn.blocks:
            t = b.instrs[-1]
            if t.op == "br":
                succ[b.label] = [t.extra["target"]]
            elif t.op == "condbr":
                succ[b.label] = [t.extra["true"], t.extra["false"]]
            elif t.op == "switch":
                succ[b.label] = [t.extra["default"]] + [l for _, l in t.extra["cases"]]
            else:
                succ[b.label] = []
        self.succ = succ
        preds = {b.label: [] for b in fn.blocks}
        for u, ss in succ.items():
            for v in ss:
                preds.setdefault(v, []).append(u)
        color = {self.entry.label: 1}
        back = []
        stack = [(self.entry.label, iter(succ[self.entry.label]))]
        while stack:
            node, it = stack[-1]
            nxt = next(it, None)
            if nxt is None:
                color[node] = 2
                stack.pop()
                continue
            c = color.get(nxt)
            if c is None:
                color[nxt] = 1
                stack.append((nxt, iter(succ.get(nxt, []))))
            elif c == 1:
                back.append((node, nxt))
        self.body = {}
        for u, h in back:
            body = self.body.setdefault(h, {h})
            work = [u]
            while work:
                x = work.pop()
                if x in body:
                    continue
                body.add(x)
                work.extend(preds.get(x, []))
        self.header_of = {}
        for h, body in sorted(self.body.items(), key=lambda kv: -len(kv[1])):
            for b in body:
                self.header_of[b] = h          # smaller (inner) loops overwrite
        self.preds = preds
        self._ipdom = None
        self.nphi = {}
        for b in fn.blocks:
            k = 0
            while k < len(b.instrs) and b.instrs[k].op == "phi":
                k += 1
            self.nphi[b.label] = k


    def ipdom(self, label):
        """Immediate post-dominator (None if the block only reaches the exit, or cannot reach it)."""
        if self._ipdom is None:
            labels = list(self.blocks)
            EXIT = "\0exit"
            allset = frozenset(labels) | {EXIT}
            pdom = {l: allset for l in labels}
            pdom[EXIT] = frozenset([EXIT])
            changed = True
            while changed:
                changed = False
                for l in reversed(labels):
                    ss = self.succ[l] or [EXIT]
                    new = None
                    for x in ss:
                        px = pdom.get(x, allset)
                        new = px if new is None else (new & px)
                    new = (new or frozenset()) | {l}
                    if new != pdom[l]:
                        pdom[l] = new
                        changed = True
            ip = {}
            live = reaches_exit(self.succ)
            for l in labels:
                cands = pdom[l] - {l} if l in live else ()   # no path to the exit: no junction
                # the immediate one is post-dominated by all the others
                best = None
                for c in cands:
                    if all(o == c or o in pdom.get(c, ()) for o in cands):
                        best = c
                        break
                ip[l] = None if best in (None, EXIT) else best
            self._ipdom = ip
        return self._ipdom.get(label)


# --------------------------------------------------------------------------- state

class Frame:
    __slots__ = ("fi", "blk", "ip", "regs", "ret_dst", "iters")

    def __init__(self, fi, regs, ret_dst=None):
        self.fi = fi
        self.blk = fi.entry
        self.ip = 0
        self.regs = regs
        self.ret_dst = ret_dst
        self.iters = {}

    def clone(self):
        f = Frame.__new__(Frame)
        f.fi, f.blk, f.ip, f.ret_dst = self.fi, self.blk, self.ip, self.ret_dst
        f.regs = dict(self.regs)
        f.iters = dict(self.iters)
        return f


class AMem:
    """Thread-private memory of one alloca: leaf cells {offset: (nbytes, leaf_ty, val, poi)}
    plus byte fills [(lo, hi, byte)] from memset. Bytes with neither are unknown (undef)."""
    __slots__ = ("size", "cells", "fills", "name")

    def __init__(self, size, name):
        self.size = size
        self.cells = {}
        self.fills = []
        self.name = name

    def clone(self):
        m = AMem.__new__(AMem)
        m.size, m.name = self.size, self.name
        m.cells = dict(self.cells)
        m.fills = list(self.fills)
        return m

    def cut(self, lo, hi):
        if self.cells:
            for o in [o for o, c in self.cells.items() if o < hi and o + c[0] > lo]:
                del self.cells[o]
        if self.fills:
            nf = []
            for a, b, v in self.fills:
                if b <= lo or a >= hi:
                    nf.append((a, b, v))
                else:
                    if a < lo:
                        nf.append((a, lo, v))
                    if b > hi:
                        nf.append((hi, b, v))
            self.fills = nf


class State:
    """One path. `known` maps the term ids of conditions already decided on this path
    (True: implied by the path condition, False: unsatisfiable with it); `model` is a model
    of the path condition (lets the executor decide one side of a branch without a query)."""
    __slots__ = ("frames", "pc", "mem", "steps", "pc_dd", "next_uid", "known", "model")

    def __init__(self):
        self.frames = []
        self.pc = ()
        self.mem = {}
        self.steps = 0
        self.pc_dd = False
        self.next_uid = ALLOCA_UID0
        self.known = {}
        self.model = None

    def clone(self):
        s = State.__new__(State)
        s.frames = [f.clone() for f in self.frames]
        s.pc = self.pc
        s.mem = {k: m.clone() for k, m in self.mem.items()}
        s.steps = self.steps
        s.pc_dd = self.pc_dd
        s.next_uid = self.next_uid
        s.known = dict(self.known)
        s.model = self.model
        return s

    def assume(self, c, model=None):
        """Extend the path condition with Boolean c (known feasible)."""
        self.pc = self.pc + (c,)
        nc = bv.Not(c)
        self.known[c.get_id()] = (True, c)       # keep the AST alive: ids are reused
        self.known[nc.get_id()] = (False, nc)
        self.model = model


# --------------------------------------------------------------------------- poison helpers

def pmerge(eng, a, b):
    if not a:
        return b
    if not b:
        return a
    out = dict(a)
    for ln, (c, m) in b.items():
        o = out.get(ln)
        if o is None:
            out[ln] = (c, m)
        elif o[0] is True or c is True:
            out[ln] = (True, o[1])
        elif o[0] is not c:
            out[ln] = (bv.Or(o[0], c), o[1])
    if len(out) > POISON_CAP:
        eng.mark("poison-set-cap")
        out = dict(list(out.items())[:POISON_CAP])
    return out


def pguard(p, c):
    """Poison entries that only apply when Boolean c holds."""
    if not p:
        return p
    return {ln: (c if cond is True else bv.And(c, cond), m) for ln, (cond, m) in p.items()}


# =========================================================================== engine

def _symbcheck(queries, conflicts):
    """symbcheck's answers to search queries (solver.py): exit 4 without a current symbcheck."""
    from . import lean
    lean.require()
    return lean.run(queries, args=("--conflicts", conflicts))


def _thread_var(name, hi):
    """(input, its 32-bit value) of a thread coordinate at most hi: the input has the bits hi
    needs (the launch bounds the coordinate below hi + 1 <= 2^bits: no value is lost), so
    products of coordinates and sizes stay narrow (bv._narrow)."""
    hi = max(hi, 0)         # a size bounded by 0: no thread, the launch constraint is false
    var = bv.BitVec(name, max(1, hi.bit_length()), hi)
    return var, bv.ZeroExt(32 - var.w, var)


class Engine:
    def __init__(self, module, d, machine, *, budget_s=30.0, unroll=64,
                 query_conflicts=QUERY_CONFLICTS,
                 max_path_steps=3_000_000, max_paths=20000, max_cands_per_line=4,
                 sym=None, work=None, wall_s=None):
        """budget_s: WORK_PER_S * budget_s units of work (`work` overrides it) and a wall-clock
        cap of WALL_CAP * budget_s seconds (`wall_s` overrides it)."""
        self.mod = module
        self.d = d
        self.M = machine
        self.L = Layout(module)
        self.work_limit = int(budget_s * WORK_PER_S) if work is None else int(work)
        self.wall_s = WALL_CAP * budget_s if wall_s is None else wall_s
        self.unroll = unroll
        self.max_path_steps = max_path_steps
        self.max_paths = max_paths
        self.max_cands = max_cands_per_line
        self.t0 = time.time()
        self.exploring = False
        self.solver = solver.Solver(int(query_conflicts), _symbcheck)
        self.asserted = []
        self.base = []
        self.cands = {}
        self.incomplete = Counter()
        self.stats = Counter()
        self.fninfo = {}
        self.codecs = {}
        self.flat_cache = {}
        self.const_cache = {}
        self.ftz = "air.compile.denorms_disable" in set(module.compile_options or [])
        self.sym = sym          # SymSpec or None
        self._setup_regions()
        self._setup_threads()

    # ------------------------------------------------------------------ bookkeeping
    def mark(self, reason):
        self.incomplete[reason] += 1

    def elapsed(self):
        return time.time() - self.t0

    def work(self):
        """Work done so far (deterministic): the solver's and STEP_WORK per step."""
        return self.solver.work + STEP_WORK * self.stats["steps"]

    def check_budget(self):
        if self.work() > self.work_limit:
            raise Budget("work budget")
        if self.elapsed() > self.wall_s:
            raise Budget(f"wall-clock cap ({self.wall_s:.0f} s)")

    def codec(self, t):
        c = self.codecs.get(t)
        if c is None:
            c = self.codecs[t] = Codec(self.L, t)
        return c

    def fi(self, name):
        f = self.fninfo.get(name)
        if f is None:
            fn = self.mod.functions.get(name)
            if fn is None or fn.is_decl:
                raise PathAbort(f"call to undefined function {name}")
            f = self.fninfo[name] = FnInfo(fn)
        return f

    # ------------------------------------------------------------------ regions
    def _setup_regions(self):
        M = self.M
        self.conc_ok = {}
        self.sym_size = {}
        for g in self.mod.globals.values():
            uid = M.global_uid.get(g.name)
            if uid is None or g.addrspace == 3:
                continue
            self.conc_ok[uid] = bool(g.is_const or g.addrspace == 2)
        for idx, (a, b, wflag) in M.buffer_views.items():
            self.conc_ok[a.uid] = (not wflag[0]) and self.sym is None
        for a in M.allocs:
            if a.kind == "bytes":
                self.conc_ok[a.uid] = True
        for uid, size in (getattr(M, "size_override", None) or {}).items():
            self.sym_size[uid] = size          # buffer set up without bytes (too large)
            self.conc_ok[uid] = False
        if self.sym is not None:
            self.sym.bind(self)

    def size_of(self, st, uid):
        m = st.mem.get(uid)
        if m is not None:
            return m.size
        s = self.sym_size.get(uid)
        if s is not None:
            return s
        if uid >= len(self.M.allocs):
            raise PathAbort(f"access through an invalid address (allocation {uid})")
        return self.M.allocs[uid].size

    def region_name(self, st, uid):
        m = st.mem.get(uid)
        if m is not None:
            return m.name
        return self.M.allocs[uid].name if uid < len(self.M.allocs) else f"#{uid}"

    def ptr_from_int(self, p):
        if p.__class__ is S:
            if (p.lo >> PTR_SHIFT) != (p.hi >> PTR_SHIFT) or p.lo == 0:
                return PtrUnknown("integer converted to pointer")
            uid = p.lo >> PTR_SHIFT
        elif p == 0:
            return Ptr(0, 0)
        else:
            uid = p >> PTR_SHIFT
        if len(self.M.allocs) <= uid < ALLOCA_UID0:
            return PtrUnknown(f"invalid address 0x{p.lo if p.__class__ is S else p:x}")
        return Ptr(uid, V.binop("sub", p, (uid << PTR_SHIFT) + PTR_CENTER, 64))

    def ptr_to_int(self, p):
        if p.__class__ is not Ptr:
            raise PathAbort("ptrtoint of unknown pointer")
        if p.uid == 0:
            return p.off
        base = (p.uid << PTR_SHIFT) + PTR_CENTER
        return V.binop("add", p.off, base, 64)

    # ------------------------------------------------------------------ threads
    def _setup_threads(self):
        d = self.d
        sym = self.sym
        T = [int(x) for x in (list(d.threads_per_threadgroup) + [1, 1, 1])[:3]]
        G = [int(x) for x in (list(d.grid) + [1, 1, 1])[:3]]
        kind = d.dispatch_kind
        Tv = [sym.launch("tptg", k, T[k]) if sym else T[k] for k in range(3)]
        Gv = [sym.launch("grid", k, G[k]) if sym else G[k] for k in range(3)]
        self.tg_vars, self.lid_vars = [], []
        tg, lid, tsz, tpg, gsz = [], [], [], [], []
        for k in range(3):
            Tk, Gk = Tv[k], Gv[k]
            if kind == "threads":
                # ceil(G / T) in 64 bits: G + T - 1 can wrap in 32
                G64, T64 = V.resize(Gk, 32, 64), V.resize(Tk, 32, 64)
                n = V.binop("add", G64, V.binop("sub", T64, 1, 64), 64)  # T - 1: folded
                tpgk = V.trunc(V.binop("udiv", n, T64, 64), 64, 32)
                gk = Gk
            else:
                tpgk = Gk
                gk = V.binop("mul", Gk, Tk, 32)
            # threadgroup coordinate
            if tpgk.__class__ is not S and tpgk <= 1:
                tgk = 0
            else:
                hi = (tpgk.hi if tpgk.__class__ is S else tpgk) - 1     # S.hi: an upper bound
                var, e = _thread_var(f"tg{k}", hi)
                tgk = S(e, 32, 0, hi)
                self.tg_vars.append((k, var))
                self.base.append(bv.ULT(e, V.z(tpgk, 32)))
            # actual threadgroup size (partial edge threadgroups for dispatchThreads)
            if kind == "threads":
                if Tk.__class__ is not S and Gk.__class__ is not S and Gk % Tk == 0:
                    tszk = Tk
                else:
                    rem = V.binop("sub", Gk, V.binop("mul", tgk, Tk, 32), 32)
                    tszk = V.umin(Tk, rem, 32)
            else:
                tszk = Tk
            if Tk.__class__ is not S and Tk <= 1:
                lidk = 0
            else:
                hi = (Tk.hi if Tk.__class__ is S else Tk) - 1
                var, e = _thread_var(f"lid{k}", hi)
                lidk = S(e, 32, 0, hi)
                self.lid_vars.append((k, var))
                self.base.append(bv.ULT(e, V.z(tszk, 32)))
            tg.append(tgk)
            lid.append(lidk)
            tsz.append(tszk)
            tpg.append(tpgk)
            gsz.append(gk)
        b = V.binop
        tidx = b("add", lid[0], b("mul", tsz[0], b("add", lid[1], b("mul", tsz[1], lid[2], 32),
                                                   32), 32), 32)
        nthr = b("mul", b("mul", tsz[0], tsz[1], 32), tsz[2], 32)
        dthr = b("mul", b("mul", Tv[0], Tv[1], 32), Tv[2], 32)
        self.lane = b("urem", tidx, SIMD, 32)
        self.bi3 = {
            "thread_position_in_grid": tuple(b("add", b("mul", tg[k], Tv[k], 32), lid[k], 32)
                                             for k in range(3)),
            "thread_position_in_threadgroup": tuple(lid),
            "threadgroup_position_in_grid": tuple(tg),
            "threads_per_threadgroup": tuple(tsz),
            "dispatch_threads_per_threadgroup": tuple(Tv),
            "threadgroups_per_grid": tuple(tpg),
            "threads_per_grid": tuple(gsz),
            "grid_origin": (0, 0, 0),
            "grid_size": tuple(gsz),
        }
        self.bi1 = {
            "thread_index_in_threadgroup": tidx,
            "thread_index_in_simdgroup": self.lane,
            "simdgroup_index_in_threadgroup": b("udiv", tidx, SIMD, 32),
            "simdgroups_per_threadgroup": b("udiv", b("add", nthr, SIMD - 1, 32), SIMD, 32),
            "dispatch_simdgroups_per_threadgroup": b("udiv", b("add", dthr, SIMD - 1, 32),
                                                     SIMD, 32),
            "threads_per_simdgroup": SIMD,
            "thread_execution_width": SIMD,
            "thread_index_in_quadgroup": b("urem", tidx, 4, 32),
            "quadgroup_index_in_threadgroup": b("udiv", tidx, 4, 32),
            "quadgroups_per_threadgroup": b("udiv", b("add", nthr, 3, 32), 4, 32),
            "dispatch_quadgroups_per_threadgroup": b("udiv", b("add", dthr, 3, 32), 4, 32),
        }
        if sym is not None:
            self.base.extend(sym.constraints())
        for c in self.base:
            self.solver.push(c)

    def builtin(self, name, pty):
        nm = name[4:] if name.startswith("air.") else name
        v3 = self.bi3.get(nm)
        if v3 is None:
            sc = self.bi1.get(nm)
            if sc is None:
                raise PathAbort(f"unsupported builtin {name}")
            v3 = (sc, 0, 0)
        t = self.L.resolve(pty)
        if isinstance(t, IntType):
            return V.resize(v3[0], 32, t.bits)
        if isinstance(t, VecType):
            et = self.L.resolve(t.elem)
            return tuple(V.resize(v3[k], 32, et.bits) for k in range(t.n))
        raise PathAbort(f"builtin {name} of type {t}")

    def witness(self, model):
        tg = [0, 0, 0]
        lid = [0, 0, 0]
        for k, var in self.tg_vars:
            tg[k] = model.get(var, 0)
        for k, var in self.lid_vars:
            lid[k] = model.get(var, 0)
        w = {"tg": tuple(tg), "lid": tuple(lid)}
        if self.sym is not None:
            w["sym"] = self.sym.values(model)
        return w

    # ------------------------------------------------------------------ solver
    def sync(self, pc):
        a = self.asserted
        k = 0
        n = min(len(a), len(pc))
        while k < n and a[k] is pc[k]:
            k += 1
        if len(a) > k:
            self.solver.pop(len(a) - k)
            del a[k:]
        for e in pc[k:]:
            self.solver.push(e)
            a.append(e)

    def query(self, pc, extra):
        """'sat' / 'unsat' / 'unknown' and the model ({var: int})."""
        if self.exploring:
            self.check_budget()
        self.sync(pc)
        self.stats["queries"] += 1
        t = time.perf_counter()
        r, m = self.solver.check(None if extra is True else extra)
        if DUMP_DIR:
            _dump(self.solver.cs + ([] if extra is True else [extra]), r,
                  time.perf_counter() - t)
        if r == "unknown":
            self.stats["unknown"] += 1
        return r, m

    def sat_model(self, st, c):
        """(verdict, model) for path condition AND c, using the path's known facts and its
        model before calling the solver. verdict: 'sat' / 'unsat' / 'unknown'."""
        cid = c.get_id()
        k = st.known.get(cid)
        if k is not None:
            if k[0] is False:
                return "unsat", None
            return "sat", st.model
        m = st.model
        if m is not None and bv.value(c, m) == 1:
            self.stats["model-hits"] += 1
            return "sat", m
        r, m2 = self.query(st.pc, c)
        if r == "unsat":
            st.known[cid] = (False, c)
        elif r == "sat" and st.model is None:
            st.model = m2
        return r, m2

    def feasible(self, st, c):
        r, _ = self.sat_model(st, c)
        if r == "unknown":
            self.mark("solver-unknown (branch)")
            return True
        return r == "sat"

    def split(self, st, c):
        """(true side feasible, false side feasible, model of the true side, model of the false
        side) for a branch on c; a model may be None. A side the solver cannot decide
        ('unknown') counts as feasible and marks the result incomplete."""
        rt, mt = self.sat_model(st, c)
        nc = bv.Not(c)
        if rt == "unsat":
            return False, True, None, st.model
        rf, mf = self.sat_model(st, nc)
        if rt == "unknown":
            self.mark("solver-unknown (branch)")
        if rf == "unknown":
            self.mark("solver-unknown (branch)")
        if rf == "unsat":
            return True, False, mt, None
        return True, True, mt, mf

    # ------------------------------------------------------------------ checks
    def check(self, st, kind, line, cond, cond_dd, msg, region=None):
        key = (kind, line)
        lst = self.cands.get(key)
        if lst is not None and len(lst) >= self.max_cands:
            self.stats["checks-skipped"] += 1
            return
        if cond is False:
            return
        self.stats["checks"] += 1
        if cond is True:
            r = "sat"
        else:
            r, _ = self.sat_model(st, cond)
        if r == "unsat":
            return
        if r == "unknown":
            self.mark(f"solver-unknown ({kind})")
            return
        parts = list(st.pc) + ([] if cond is True else [cond])
        f = bv.And(*parts) if parts else bv.BoolVal(True)
        self.cands.setdefault(key, []).append(Candidate(kind, line, msg, f, st.pc_dd or cond_dd,
                                                        region))

    def poison_use(self, st, p, use_line, use):
        live = [(ln, cm) for ln, cm in p.items()
                if cm[0] is True or (st.known.get(cm[0].get_id()) or (None,))[0] is not False]
        if not live:
            return
        if len(live) > 1 and all(cm[0] is not True for _, cm in live):
            if len(self.cands.get(("int-overflow", live[0][0]), ())) < self.max_cands:
                r, _ = self.sat_model(st, bv.Or(*[cm[0] for _, cm in live]))
                if r == "unsat":
                    for _, cm in live:
                        st.known[cm[0].get_id()] = (False, cm[0])
                    return
        for ln, (c, m) in live:
            self.check(st, "int-overflow", ln, c, self.expr_dd(c),
                       f"{m} (line {ln}); the value is used as {use} (line {use_line})")

    def expr_dd(self, e):
        """Does Boolean e mention a variable other than the thread position / symbolic-size
        variables (i.e. a fresh value standing for unknown data)?"""
        if e is True or e is False:
            return False
        known = self.__dict__.get("_own_vars")
        if known is None:
            known = {v for _, v in self.tg_vars + self.lid_vars}
            if self.sym is not None:
                known |= set(self.sym.inputs().values())
            self._own_vars = known
        return not bv.free_vars(e) <= known

    def access(self, st, pv, pp, n, write, line):
        """Check one memory access of n bytes (n: int or 64-bit value)."""
        if pp:
            self.poison_use(st, pp, line, "memory address")
        if pv.__class__ is not Ptr:
            raise PathAbort(f"access through unknown pointer at line {line}")
        kind = "oob-write" if write else "oob-read"
        uid, off = pv.uid, pv.off
        name = self.region_name(st, uid) if uid else "null pointer"
        if uid == 0:
            self.check(st, kind, line, True, False, "access through null pointer", region=name)
            return
        size = self.size_of(st, uid)
        msg = f"{'write' if write else 'read'} of {n if n.__class__ is int else '?'} bytes " \
              f"outside {name}"
        if size.__class__ is int and n.__class__ is int:
            if size < n:
                self.check(st, kind, line, True, False, msg, region=name)
                return
            lim = size - n
            if off.__class__ is not S:
                o = V.sext_int(off, 64)
                if not (0 <= o <= lim):
                    self.check(st, kind, line, True, False, msg, region=name)
                return
            if off.hi <= lim:
                return
            self.check(st, kind, line, bv.UGT(off.e, lim), off.dd, msg, region=name)
            return
        zs = size if size.__class__ is not int else bv.BitVecVal(size, 64)
        zn = V.z(n, 64)
        zo = V.z(off, 64)
        cond = bv.Or(bv.ULT(zs, zn), bv.UGT(zo, zs - zn))
        self.check(st, kind, line, cond, V.dd_of(off, n), msg, region=name)

    # ------------------------------------------------------------------ types / values
    def flat(self, t):
        """[(offset, leaf type)] of a type."""
        r = self.flat_cache.get(t)
        if r is not None:
            return r
        out = []
        L = self.L

        def rec(t, off):
            t = L.resolve(t)
            if isinstance(t, (VecType, ArrType)):
                fo = L.field_offsets(t)
                for i in range(t.n):
                    rec(t.elem, off + fo[i])
            elif isinstance(t, StructType):
                for fo, ft in zip(L.field_offsets(t), t.fields):
                    rec(ft, off + fo)
            else:
                out.append((off, t))
        rec(t, 0)
        self.flat_cache[t] = out
        return out

    def flat_vals(self, t, v):
        t = self.L.resolve(t)
        if isinstance(t, (VecType, ArrType)):
            out = []
            for e in v:
                out.extend(self.flat_vals(t.elem, e))
            return out
        if isinstance(t, StructType):
            out = []
            for ft, e in zip(t.fields, v):
                out.extend(self.flat_vals(ft, e))
            return out
        return [v]

    def unflat(self, t, it):
        t = self.L.resolve(t)
        if isinstance(t, (VecType, ArrType)):
            return tuple(self.unflat(t.elem, it) for _ in range(t.n))
        if isinstance(t, StructType):
            return tuple(self.unflat(f, it) for f in t.fields)
        return next(it)

    def fresh(self, t, dd=True, tag="d"):
        t = self.L.resolve(t)
        if isinstance(t, IntType):
            return V.fresh_int(t.bits, tag, dd)
        if isinstance(t, FloatType):
            return FUNK if dd else FSym(False)
        if isinstance(t, PtrType):
            return PtrUnknown("pointer value from unknown data")
        if isinstance(t, (VecType, ArrType)):
            return tuple(self.fresh(t.elem, dd, tag) for _ in range(t.n))
        if isinstance(t, StructType):
            return tuple(self.fresh(f, dd, tag) for f in t.fields)
        if isinstance(t, VoidType):
            return None
        raise PathAbort(f"fresh value of type {t}")

    def zero(self, t):
        t = self.L.resolve(t)
        if isinstance(t, IntType):
            return 0
        if isinstance(t, FloatType):
            return 0.0
        if isinstance(t, PtrType):
            return Ptr(0, 0)
        if isinstance(t, (VecType, ArrType)):
            return tuple(self.zero(t.elem) for _ in range(t.n))
        if isinstance(t, StructType):
            return tuple(self.zero(f) for f in t.fields)
        return None

    def from_codec(self, t, v):
        """Concrete codec value -> executor value (pointers become Ptr)."""
        t = self.L.resolve(t)
        if isinstance(t, PtrType):
            return self.ptr_from_int(v)
        if isinstance(t, (VecType, ArrType)):
            return tuple(self.from_codec(t.elem, e) for e in v)
        if isinstance(t, StructType):
            return tuple(self.from_codec(f, e) for f, e in zip(t.fields, v))
        return v

    def to_codec(self, t, v):
        """Executor value -> concrete codec value, or None if not concrete."""
        t = self.L.resolve(t)
        if isinstance(t, (VecType, ArrType)):
            out = []
            for e in v:
                x = self.to_codec(t.elem, e)
                if x is None:
                    return None
                out.append(x)
            return tuple(out)
        if isinstance(t, StructType):
            out = []
            for f, e in zip(t.fields, v):
                x = self.to_codec(f, e)
                if x is None:
                    return None
                out.append(x)
            return tuple(out)
        if isinstance(t, PtrType):
            if v.__class__ is Ptr and v.off.__class__ is not S and v.uid < ALLOCA_UID0:
                x = self.ptr_to_int(v)
                return x if x.__class__ is int else None
            return None
        if v.__class__ in (S, FSym) or v.__class__ is PtrUnknown:
            return None
        return v

    def const(self, v):
        try:
            r = self.const_cache.get(v)
        except TypeError:
            r = None
        if r is not None:
            return r
        r = self._const(v)
        try:
            self.const_cache[v] = r
        except TypeError:
            pass
        return r

    def _const(self, v):
        c = v.__class__
        if c is ConstInt:
            return v.value & mask(v.ty.bits)
        if c is ConstFloat:
            return FLOAT_FROM_BITS[v.ty.kind](v.bits)
        if c is ConstNull:
            return Ptr(0, 0)
        if c in (Undef, Poison, ZeroInit):
            return self.zero(v.ty)
        if c is ConstAgg:
            return tuple(self.const(e) for e in v.elems)
        if c is GlobalRef:
            uid = self.M.global_uid.get(v.name)
            if uid is None:
                return PtrUnknown(f"function pointer @{v.name}")
            return Ptr(uid, 0)
        if c is MetadataValue:
            return None
        if c is ConstExpr:
            ex = dict(v.extra)
            args = [(self.const(a), None) for a in v.args]
            if v.op == "getelementptr":
                return self.gep_value(args[0][0], ex["src_ty"], v.args[1:], args[1:], None)[0]
            if v.op in ("bitcast", "addrspacecast", "ptrtoint", "inttoptr", "zext", "sext",
                        "trunc"):
                return self.cast(v.op, args[0][0], self.L.resolve(v.args[0].ty),
                                 self.L.resolve(v.ty), 0)[0]
            raise PathAbort(f"constant expression {v.op}")
        if c is Local:
            raise PathAbort(f"local %{v.name} as constant")
        raise PathAbort(f"constant {v!r}")

    def ev(self, fr, v):
        if v.__class__ is Local:
            return fr.regs[v.name]
        return self.const(v), None

    # ------------------------------------------------------------------ memory values
    def load_value(self, st, pv, t, align):
        t = self.L.resolve(t)
        uid, off = pv.uid, pv.off
        m = st.mem.get(uid)
        if m is not None:
            return self.amem_load(m, off, t, align)
        if uid == 0 or uid >= len(self.M.allocs):
            return self.fresh(t), None
        a = self.M.allocs[uid]
        if self.sym is not None and a.kind == "bytes":
            r = self.sym.field_load(self, a, off, t)
            if r is not None:
                return r, None
        if not self.conc_ok.get(uid):
            return self.fresh(t), None
        codec = self.codec(t)
        n = codec.size
        if off.__class__ is not S:
            o = V.sext_int(off, 64)
            if 0 <= o and o + n <= a.size:
                so = o + a.sbase
                if bytes(a.state[so:so + n]) == b"\x01" * n:
                    return self.from_codec(t, codec.decode(a.data, so)), None
            return self.fresh(t), None
        # symbolic offset: if-then-else over the (few) aligned candidates
        if isinstance(t, IntType) and t.bits > 1:
            al = max(align or 1, 1)
            lo, hi = off.lo, min(off.hi, a.size - n)
            lo = (lo + al - 1) // al * al
            if lo <= hi and (hi - lo) // al < 64:
                vals = []
                for o in range(lo, hi + 1, al):
                    so = o + a.sbase
                    if bytes(a.state[so:so + n]) != b"\x01" * n:
                        return self.fresh(t), None
                    vals.append((o, codec.decode(a.data, so)))
                r = self.fresh(t)
                e = r.e
                for o, x in vals:
                    e = bv.If(off.e == o, bv.BitVecVal(x, t.bits), e)
                self.stats["ite-loads"] += 1
                return V.S(e, t.bits, 0, mask(t.bits), True), None
            rngv = self.data_range(a, t, n) if al >= n else None
            if rngv is not None:
                # value of some element of a valid read-only buffer: fresh, but within the
                # [min, max] of the buffer's contents (sound bound for the interval checks;
                # only for aligned loads: a misaligned one mixes the bytes of two elements)
                v = V.fresh_int(t.bits, "d", True)
                v.lo, v.hi = rngv
                self.stats["range-loads"] += 1
                return v, None
        return self.fresh(t), None

    def data_range(self, a, t, n):
        """(min, max) of the unsigned elements of a read-only, fully valid allocation."""
        if n not in (1, 2, 4, 8) or t.bits != 8 * n:
            return None
        key = (a.uid, t.bits)
        cache = self.__dict__.setdefault("_ranges", {})
        if key in cache:
            return cache[key]
        r = None
        cnt = a.size // n
        lo = a.sbase
        if cnt > 0 and bytes(a.state[lo:lo + cnt * n]) == b"\x01" * (cnt * n):
            import numpy as np
            vals = np.frombuffer(bytes(a.data[lo:lo + cnt * n]),
                                 dtype={1: "<u1", 2: "<u2", 4: "<u4", 8: "<u8"}[n])
            r = (int(vals.min()), int(vals.max()))
        cache[key] = r
        return r

    def store_value(self, st, pv, t, v, p, align):
        m = st.mem.get(pv.uid)
        if m is None:
            return
        self.amem_store(m, pv.off, self.L.resolve(t), v, p, align)

    def _leaf_kind(self, lt):
        if isinstance(lt, IntType):
            return ("i", lt.bits)
        if isinstance(lt, FloatType):
            return ("f", lt.kind)
        return ("p", 64)

    def amem_get(self, m, o, lt):
        n = self.L.size(lt)
        c = m.cells.get(o)
        if c is not None and c[0] == n:
            if c[1] == lt or self._leaf_kind(c[1]) == self._leaf_kind(lt):
                return c[2], c[3]
            x = self.to_codec(c[1], c[2])
            if x is not None:
                buf = bytearray(n)
                self.codec(c[1]).encode(x, buf, 0)
                return self.from_codec(lt, self.codec(lt).decode(buf, 0)), c[3]
            return self.fresh(lt), c[3]
        if c is None:
            for a, b, byte in m.fills:
                if a <= o and o + n <= b:
                    buf = bytearray([byte & 0xFF]) * n
                    return self.from_codec(lt, self.codec(lt).decode(buf, 0)), None
        return self.fresh(lt), None

    def amem_load(self, m, off, t, align):
        leaves = self.flat(t)
        if off.__class__ is not S:
            o0 = V.sext_int(off, 64)
            vals, poi = [], None
            for lo, lt in leaves:
                v, p = self.amem_get(m, o0 + lo, lt)
                vals.append(v)
                if p:
                    poi = pmerge(self, poi, p)
            return self.unflat(t, iter(vals)), poi
        if len(leaves) == 1:
            lt = leaves[0][1]
            n = self.L.size(lt)
            al = max(align or 1, 1)
            lo, hi = off.lo, min(off.hi, m.size - n)
            lo = (lo + al - 1) // al * al
            if lo <= hi and (hi - lo) // al < 64:
                cands = [(o, self.amem_get(m, o, lt)) for o in range(lo, hi + 1, al)]
                poi = None
                for o, (v, p) in cands:
                    if p:
                        poi = pmerge(self, poi, pguard(p, off.e == o))
                if isinstance(lt, IntType):
                    r = self.fresh(lt)
                    w = lt.bits
                    e = r.e
                    dd = False
                    for o, (v, p) in cands:
                        e = bv.If(off.e == o, V.z(v, w), e)
                        dd = dd or (v.__class__ is S and v.dd)
                    return V.S(e, w, 0, mask(w), True), poi
                if isinstance(lt, FloatType):
                    vs = [v for _, (v, _) in cands]
                    if all(x.__class__ is float for x in vs) and len({repr(x) for x in vs}) == 1:
                        return vs[0], poi
                    return FUNK, poi
        return self.fresh(t), None

    def amem_store(self, m, off, t, v, p, align):
        leaves = self.flat(t)
        vals = self.flat_vals(t, v)
        if off.__class__ is not S:
            o0 = V.sext_int(off, 64)
            for (lo, lt), x in zip(leaves, vals):
                n = self.L.size(lt)
                m.cut(o0 + lo, o0 + lo + n)
                m.cells[o0 + lo] = (n, lt, x, p)
            return
        tot = self.L.size(t)
        lo, hi = off.lo, min(off.hi, m.size - tot)
        al = max(align or 1, 1)
        lo = (lo + al - 1) // al * al
        if len(leaves) == 1 and lo <= hi and (hi - lo) // al < 64:
            lt = leaves[0][1]
            x = vals[0]
            n = self.L.size(lt)
            m.fills = [f for f in m.fills if f[1] <= lo or f[0] >= hi + n]
            for o in range(lo, hi + 1, al):
                c = m.cells.get(o)
                cond = off.e == o
                if c is not None and c[0] == n and isinstance(lt, IntType) \
                        and isinstance(c[1], IntType):
                    w = lt.bits
                    nv = V.ite(S(cond, 1, 0, 1), x, c[2], w)
                    np_ = pmerge(self, pguard(p, cond), pguard(c[3], bv.Not(cond)))
                    m.cells[o] = (n, lt, nv, np_)
                elif c is not None and c[0] == n and c[2].__class__ is float \
                        and x.__class__ is float and repr(c[2]) == repr(x):
                    pass
                else:
                    m.cut(o, o + n)
                    m.cells[o] = (n, lt, self.fresh(lt), pmerge(self, p, c[3] if c else None))
            # partial overlaps with other cells: unknown
            for o in [o for o, c in m.cells.items()
                      if o < hi + n and o + c[0] > lo and (o - lo) % al != 0]:
                del m.cells[o]
            return
        m.cells.clear()
        m.fills = []
        self.stats["alloca-havoc"] += 1

    # ------------------------------------------------------------------ GEP / casts
    def gep_value(self, base, src_ty, idx_vals, idx_evs, line):
        """Returns (pointer, poison)."""
        L = self.L
        poi = None
        if base.__class__ is not Ptr:
            if base.__class__ is PtrUnknown:
                return base, None
            raise PathAbort("vector GEP")
        off = base.off
        t = src_ty
        for k, (ix, (iv, ip)) in enumerate(zip(idx_vals, idx_evs)):
            if ip:
                poi = pmerge(self, poi, ip)
            if k == 0:
                scale = L.alloc_size(t)
            else:
                cur = L.resolve(t)
                if isinstance(cur, StructType):
                    if iv.__class__ is S:
                        raise PathAbort("non-constant struct index")
                    off = V.binop("add", off, L.field_offsets(cur)[iv], 64)
                    t = cur.fields[iv]
                    continue
                if isinstance(cur, (ArrType, VecType)):
                    t = cur.elem
                    scale = L.alloc_size(t) if isinstance(cur, ArrType) else L.size(t)
                else:
                    raise PathAbort(f"GEP into {cur}")
            ity = L.resolve(ix.ty)
            if isinstance(ity, VecType):
                raise PathAbort("vector GEP index")
            x = V.sext(iv, ity.bits, 64) if ity.bits < 64 else iv
            off = V.binop("add", off, V.binop("mul", x, scale & mask(64), 64), 64)
        return Ptr(base.uid, off), poi

    def cast(self, op, x, st_, dt, line):
        """Returns (value, poison)."""
        if isinstance(st_, VecType) and op != "bitcast":
            rs = [self.cast(op, e, self.L.resolve(st_.elem), self.L.resolve(dt.elem), line)
                  for e in x]
            p = None
            for _, q in rs:
                if q:
                    p = pmerge(self, p, q)
            return tuple(r for r, _ in rs), p
        if op == "zext":
            return V.zext(x, st_.bits, dt.bits) if st_.bits != dt.bits else x, None
        if op == "sext":
            return V.sext(x, st_.bits, dt.bits) if st_.bits != dt.bits else x, None
        if op == "trunc":
            return V.trunc(x, st_.bits, dt.bits), None
        if op in ("addrspacecast",):
            return x, None
        if op == "ptrtoint":
            r = self.ptr_to_int(x)
            return V.resize(r, 64, dt.bits), None
        if op == "inttoptr":
            return self.ptr_from_int(V.resize(x, st_.bits, 64)), None
        if op == "bitcast":
            if isinstance(st_, PtrType) and isinstance(dt, PtrType):
                return x, None
            if st_ == dt:
                return x, None
            return self.reinterpret(x, st_, dt), None
        if op in ("fpext", "fptrunc"):
            if x.__class__ is FSym:
                return x, None
            return self.fround(dt.kind, self.fz(st_.kind, x)), None
        if op in ("sitofp", "uitofp"):
            if x.__class__ is S:
                return FSym(x.dd), None
            v = V.sext_int(x, st_.bits) if op == "sitofp" else x
            return self.fz(dt.kind, fp.int_to_float(v, dt.kind)), None
        if op in ("fptosi", "fptoui"):
            w = dt.bits
            if x.__class__ is FSym:
                return V.fresh_int(w, "f", x.dd), None
            xv = self.fz(st_.kind, x)
            v = fp.float_to_int_exact(xv)
            if op == "fptosi":
                lo, hi = -(1 << (w - 1)), (1 << (w - 1)) - 1
            else:
                lo, hi = 0, mask(w)
            if v is None or v < lo or v > hi:
                return (v & mask(w) if v is not None else 0), {line: (True, f"{op} out of range")}
            return v & mask(w), None
        raise PathAbort(f"cast {op}")

    def reinterpret(self, x, st_, dt):
        c = self.to_codec(st_, x)
        if c is not None:
            sc, dc = self.codec(st_), self.codec(dt)
            buf = bytearray(max(sc.size, dc.size))
            sc.encode(c, buf, 0)
            return self.from_codec(dt, dc.decode(buf, 0))
        # symbolic integers <-> integer vectors: concatenate / extract bits
        sl, dl = self.flat(st_), self.flat(dt)
        if all(isinstance(t, IntType) and t.bits > 1 for _, t in sl) and \
                all(isinstance(t, IntType) and t.bits > 1 for _, t in dl):
            xs = self.flat_vals(st_, x)
            parts = [V.z(v, t.bits) for (_, t), v in zip(sl, xs)]
            whole = parts[0] if len(parts) == 1 else bv.Concat(*reversed(parts))
            dd = V.dd_of(*xs)
            outs = []
            pos = 0
            for _, t in dl:
                e = bv.Extract(pos + t.bits - 1, pos, whole)
                outs.append(V.mk(e, t.bits, 0, mask(t.bits), dd) if not bv.is_bv_value(e)
                            else e.as_long())
                pos += t.bits
            return self.unflat(dt, iter(outs))
        return self.fresh(dt, dd=V.dd_of(x) or True)

    def fz(self, kind, x):
        if self.ftz and kind == "float" and x.__class__ is float:
            return fp.ftz32(x)
        return x

    def fround(self, kind, x):
        r = fp.ROUND[kind](x)
        return fp.ftz32(r) if (self.ftz and kind == "float") else r

    def frnd(self, kind):
        """The rounding of a product, quotient or fma: fp32 with FTZ is flushed on the exact
        value (fp.rz32)."""
        return fp.rz32 if (self.ftz and kind == "float") else fp.ROUND[kind]

    # ------------------------------------------------------------------ driver
    def initial_state(self):
        M = self.M
        kfn = self.mod.functions[self.d.kernel]
        fi = self.fi(self.d.kernel)
        regs = {}
        for ka in M.kinfo.args:
            p = kfn.params[ka.index]
            pv = M.arg_values.get(ka.index)
            if pv is None:
                regs[p.name] = (self.fresh(p.ty), None)
            elif pv[0] == "builtin":
                regs[p.name] = (self.builtin(pv[1], p.ty), None)
            else:
                t = self.L.resolve(p.ty)
                if isinstance(t, PtrType):
                    regs[p.name] = (self.ptr_from_int(pv[0]), None)
                else:
                    regs[p.name] = (pv[0], None)
        for p in kfn.params:
            if p.name not in regs:
                regs[p.name] = (self.fresh(p.ty), None)
        st = State()
        st.frames.append(Frame(fi, regs))
        return st

    def run(self):
        from .ops import execute
        try:
            stack = [self.initial_state()]
        except (PathAbort, Unsupported) as e:
            self.mark(f"setup: {e}")
            return
        paths = 0
        self.exploring = True
        try:
            while stack:
                self.check_budget()
                st = stack.pop()
                paths += 1
                if paths > self.max_paths:
                    raise Budget("path budget")
                try:
                    execute(self, st, stack)
                except PathAbort as e:
                    self.mark(f"path abandoned: {e}")
                except Unsupported as e:
                    self.mark(f"path abandoned: unsupported {e}")
        except Budget as e:
            self.mark(str(e))
            self.stats["paths-left"] += len(stack)
        self.exploring = False
        self.sync(())
        self.stats["paths"] = paths
