"""The interpreter / sanitizer for one Dispatch.

Execution model (docs/architecture.md): threadgroups run one after another; inside a threadgroup
every thread runs until it blocks at a sync point (threadgroup barrier, simdgroup barrier,
SIMD/quad collective) or exits. When every live thread is blocked:
  1. SIMD collectives fire first. Per simdgroup, the participating ("active") lanes are those
     waiting at the same collective instruction. If lanes of one simdgroup wait at different
     collectives, the one earliest in reverse-post-order of its function's CFG fires first
     (heuristic modelling SIMT reconvergence: the branch side / loop body that comes first in
     RPO is executed first; the other lanes are inactive for it).
  2. Otherwise all live threads wait at threadgroup barriers: they are released together and
     the barrier epoch advances. Waiting at different barrier instructions is reported as
     barrier-divergence. Exited threads never block barriers (Apple silicon semantics).

Tiers: a finding is DEFINITE only when nothing in its witness is
tainted, i.e. depends on generated/unknown data (buffers without valid data, missing
function constants, values read out of bounds, poison that was already reported, values
computed under a tainted branch until its immediate post-dominator, memory that a write under
such a branch or through a tainted address may write: Machine.taint_writes), and it survives
other fills of the generated data (run_dispatch, _multi_fill). Otherwise SUSPECT.
Always SUSPECT: same-simdgroup races without simdgroup_barrier (lock-step assumption),
benign same-value cross-threadgroup writes, mem_flags-only races (strict_memflags),
accesses through pointers made by an out-of-bounds inbounds GEP that land in bounds,
llvm.assume(false), nonterminating (step budget), unbound buffers.

Poison (nsw/nuw/exact/shift/fptoi, inbounds GEP), undef, uninitialised thread/threadgroup
memory and inactive-lane reads are tracked as shadow values and reported only when they reach
an observable use: memory address, branch/switch condition, value stored to device memory,
divisor. Uninitialised threadgroup reads are decided at the end of the threadgroup: if
another thread wrote those bytes in the same barrier epoch the read is a symptom of a race
(reported as such) and is dropped. So is the value of a load that races with a write another
thread made before it: the race is DEFINITE once that value reaches an observable use, SUSPECT
while it reaches none (Machine._race).
"""
from __future__ import annotations

import collections
import contextlib
import gc
import mmap
import random
import re
import struct
import time

from air_ref.ast import (
    ArrType,
    ConstAgg,
    ConstExpr,
    ConstFloat,
    ConstInt,
    ConstNull,
    FloatType,
    FuncType,
    GlobalRef,
    IntType,
    Local,
    MetadataValue,
    Poison,
    PtrType,
    StructType,
    Undef,
    Unsupported,
    VecType,
    ZeroInit,
)

from airlean.dispatch import DEFINITE, SUSPECT, Finding
from airlean.engine import sampling
from airlean.engine.runopts import BUFFER_MAX, FILLS, PAGE, SPARSE_FROM, SemOptions, SemResult  # noqa: F401 (re-exported)
from airlean.hazard.assumptions import SIMD_WIDTH as SIMD
from airlean.lean.findtext import HB_WEAK as _HB_WEAK
from airlean.lean.findtext import SAME_AREAD as _SAME_AREAD
from airlean.lean.findtext import SYNC_TAINT_NOTE as _SYNC_TAINT_NOTE
from airlean.lean.findtext import UNUSED_READ_NOTE as _UNUSED_READ_NOTE
from airlean.lean.findtext import WW_FULL as _WW_FULL
from airlean.lean.findtext import same_sg_msg

from . import fp, tensorops, texture
from .compile import CBlock, FnCompiler, sext
from .layout import FLOAT_FROM_BITS, Codec, Layout, f16_bits, f32_bits, zero_value
from .state import (
    CALL,
    EXIT,
    PTR_SHIFT,
    RAW_LO,
    RAW_UIDS,
    RET,
    YIELD,
    Alloc,
    Bad,
    Frame,
    StopDispatch,
    approx_shadow,
    comb,
    first_bad,
    is_approx,
    is_tainted,
    lane,
    pack_lanes,
    summarize,
    taint_shadow,
)


class _Run(dict):
    """run[n]: n copies of one byte state, made once per length."""
    __slots__ = ("byte",)

    def __init__(self, state):
        super().__init__()
        self.byte = bytes([state])

    def __missing__(self, n):
        v = self[n] = self.byte * n
        return v


_ONES = _Run(1)
_THREES = _Run(3)       # byte state 3: the value is in Alloc.bad
# may-write taint: byte states 0 (uninitialised), 1 (exact) and 4 (stale) become 2
# (tainted); 3 keeps its Bad, which is tainted separately
_MW_TAINT = bytes(3 if i == 3 else 2 if i in (0, 1, 4) else i for i in range(256))
# a memcpy through a tainted address or under a tainted branch (Machine.memcpy): exact bytes
# become tainted; uninitialised and stale ones become tainted Bads (state 3)
_COPY_TAINT = bytes(2 if i == 1 else 3 if i in (0, 4) else i for i in range(256))
# a freed alloca's uid is reused only after this many later frees: until then an access through
# a dangling pointer to it finds the dead object (a reused uid would make it a live one)
REUSE_AFTER = 64
# bytes an allocation-wide fallback may taint per launch; past it every later DEFINITE is
# SUSPECT ("saturated"), which bounds the time spent re-tainting large buffers
MW_BUDGET = 1 << 28
# The rule every DEFINITE names (details["rule"], passed at the emission site) is an id of Lean's
# table (lean/AIRLean/Verdict/RuleIds.lean `ruleIds`, tests/rule_ids.py).
TOO_LARGE = "buffer too large"
SETUP_TIME = "time limit reached during setup"
# run_thread checks the time limit every TIME_CHECK_STEPS interpreted instructions (tens of
# milliseconds), so a long threadgroup is stopped too (Machine._tick)
TIME_CHECK_STEPS = 1 << 16
NO_CHECK = 1 << 62
# gen-0 threshold of the cyclic garbage collector while a dispatch runs (Machine.run): the
# interpreter allocates and frees many short-lived tuples, and with Python's default of 700
# the young collections took 5-10% of a threadgroup (simdgroup_matrix kernels, scans). The
# older generations keep their ratios, so garbage cycles are still collected.
GC_GEN0 = 10_000


@contextlib.contextmanager
def _gc_gen0(n):
    old = gc.get_threshold()
    if old[0]:                  # 0: automatic collection is off, leave it off
        gc.set_threshold(max(old[0], n), *old[1:])
    try:
        yield
    finally:
        gc.set_threshold(*old)


class _SetupTime(StopDispatch):
    """The time limit ran out while setting up the launch: a run of no threadgroup, cut by
    the time limit (not an unsupported launch)."""


class Sparse:
    """A sparse store: `data` and `state` are anonymous memory maps (the OS backs only the
    pages written), `filled` marks the PAGE-byte pages Machine._fill_page has filled, and
    `gen` / `windows` / `ext` say how: generated ranges, snapshot windows (offset, bytes,
    state) applied in order, the tensor storage extent. Allocations on it are not `fast`:
    every access goes through Machine.check_access, which fills the pages first. Its contents
    are not copied to SemResult.buffers_out."""

    def __init__(self, key, size):
        self.key, self.size = key, size
        self.data, self.state = mmap.mmap(-1, size), mmap.mmap(-1, size)
        self.filled = bytearray((size + PAGE - 1) // PAGE)
        self.gen, self.windows, self.ext = [], [], None
        self.type_name, self.type_size = "", 4


class _Overlay(dict):
    """Writes go to the dict, reads of other keys to the list `base`."""
    __slots__ = ("base",)

    def __init__(self, base):
        super().__init__()
        self.base = base

    def __missing__(self, k):
        return self.base[k]


class _Scratch:
    """Stand-in frame for Machine._scratch_eval."""
    __slots__ = ("R", "S", "th")

    def __init__(self, fr):
        self.R, self.S, self.th = _Overlay(fr.R), _Overlay(fr.S), fr.th


class Thread:
    __slots__ = ("tidx", "lid", "tg", "sg", "lane", "frame", "wait", "exited", "pt",
                 "pstack", "steps", "wit", "tgs",
                 # happens-before through atomics (see "happens-before" below)
                 "clk", "vc", "pacq", "fvc", "rf_relaxed",
                 # spin-wait detection
                 "spin", "spin_off", "spin_budget", "last_add")

    def __init__(self, tidx, lid, tg, tgs):
        self.tidx = tidx
        self.lid = lid
        self.tg = tg
        self.sg = tidx // SIMD
        self.lane = tidx % SIMD
        self.frame = None
        self.wait = None
        self.exited = False
        self.pt = False
        self.pstack = []
        self.steps = 0
        self.wit = (tg, lid)
        self.tgs = tgs
        self.clk = 0
        self.vc = None            # [S-level vector clock, M-level vector clock] (dicts)
        self.pacq = None          # clocks read by relaxed atomics, acquired by a later fence
        self.fvc = None           # clocks published by the last release fence
        self.rf_relaxed = False   # read a value another threadgroup wrote via relaxed atomics
        self.spin = None          # [line, address, bytes, count] of the last polling read
        self.spin_off = False
        self.spin_budget = None
        self.last_add = None      # (address, line) of the last 32-bit atomic add (C10)


# =========================================================================== happens-before
#
# Happens-before through atomics (docs/apple-gpu.md C1). Threadgroups run one after another,
# so a plain access pair from two threadgroups is always "ordered" in the interpreter; it is a
# race unless a synchronises-with chain orders it on the hardware too:
#   release store / RMW (or release fence + later atomic store)  --rf-->
#   acquire load / RMW (or atomic load + later acquire fence)
# plus threadgroup barriers inside each threadgroup. Vector clocks are kept per thread at two
# levels:
#   S ("strong"): only what the Metal memory model guarantees across threadgroups: release /
#      acquire / acq_rel / seq_cst atomics and fences with device (or system) scope whose
#      mem_flags include mem_device; inside a threadgroup only barriers with mem_device.
#      A pair ordered at S is not a race.
#   M ("maybe"): additionally atomics with narrower scopes or mem_flags, fences without
#      mem_device, LLVM IR fences/atomics, and every threadgroup barrier inside a threadgroup.
#      A pair ordered only at M is reported as SUSPECT.
# Not ordering at any level (MEASURED weak outcomes on M4, docs/apple-gpu.md 2): fences with
# thread_scope_threadgroup, and threadgroup_barrier(mem_device) used as a device fence.
# Pairs ordered by neither (e.g. plain data published by a *relaxed* atomic flag) stay races:
# MEASURED 20-31% weak message-passing outcomes on M4.
# A clock maps threadgroup linear index -> frontier (epoch, {thread index: clk}): it covers
# every access of that threadgroup in an earlier barrier epoch (S: barriers with mem_device
# only) and the listed threads' accesses of that epoch with a clock <= clk. Clocks are
# immutable once shared.

_ORD_ACQ = (2, 4, 5)        # memory_order_acquire, acq_rel, seq_cst
_ORD_REL = (3, 4, 5)        # memory_order_release, acq_rel, seq_cst
RELAXED = (0, 2, 0, False)  # (order, scope, mem_flags, from LLVM IR)
SPIN_READS = 64             # identical polling reads before a thread counts as spinning
SPIN_BUDGET = 20000         # extra steps a spinning thread gets once nothing can change


def _unclean(a):
    """Clear the clean flag of allocation a and of the other views of its MTLBuffer."""
    a.clean = False
    for x in a.peers:
        x.clean = False


def _fr_join(g, f):
    if g[0] != f[0]:
        return g if g[0] > f[0] else f
    d = dict(g[1])
    for t, c in f[1].items():
        if d.get(t, -1) < c:
            d[t] = c
    return (g[0], d)


def _vc_join(a, b):
    if not b:
        return a or {}
    if not a:
        return b
    out = dict(a)
    for k, f in b.items():
        g = out.get(k)
        if g is None:
            out[k] = f
        elif g is not f:
            out[k] = _fr_join(g, f)
    return out


def _vc_covers(vc, lin, epoch, tidx, clk):
    f = vc.get(lin)
    if f is None:
        return False
    return epoch < f[0] or (epoch == f[0] and f[1].get(tidx, -1) >= clk)


class TGState:
    def __init__(self, coord, lin, nsg):
        self.coord = coord
        self.lin = lin
        self.epoch = 0
        self.mepoch = {1: 0, 3: 0}
        self.sg_phase = [0] * (nsg + 1)
        self.sg_fired = [[] for _ in range(nsg + 1)]  # per SIMD group: (first phase, lanes)
        self.threads = []
        self.pending_uninit = []
        self.raced = set()
        self.finalizing = False
        self.pending_ww = {}      # (alloc uid, word) -> (alloc, word, epoch, {line: finding
                                  # kwargs}) awaiting epoch end (Machine._defer_ww)
        self.sync_taint = False   # in this barrier interval a tainted branch decided a sync
        self.tex_reads = {}       # (tex_idx, x, y, z, sl, lod) -> (tid, line, wit)
        self.tex_writes = {}      # (tex_idx, x, y, z, sl, lod) -> (tid, line, wit)
        self.tex_samples = {}     # tex_idx -> (tid, line, wit)

    def next_phase(self, sg, lanes):
        """A collective (or simdgroup_barrier) of `lanes` (sorted by lane) of SIMD group sg
        fired. sg_fired keeps the lanes of this barrier interval's collectives, one entry per
        run of equal lane lists; past 1024 runs the oldest are dropped (their pairs stay
        unordered)."""
        self.sg_phase[sg] += 1
        runs = self.sg_fired[sg]
        if not runs or runs[-1][1] != lanes:
            runs.append((self.sg_phase[sg], lanes))
            if len(runs) > 1024:
                del runs[:512]

    def sg_ordered(self, sg, p, q, a, b):
        """Did a collective after phase p, up to phase q, of SIMD group sg include threads a
        and b? Only that orders an access of one before an access of the other: a collective
        that another lane skipped (it returned or waits elsewhere) does not (lean SimdPhases)."""
        end = self.sg_phase[sg]
        for start, lanes in reversed(self.sg_fired[sg]):
            if end <= p:
                return False
            if start <= q and a in lanes and b in lanes:
                return True
            end = start - 1
        return False


class Machine:
    def __init__(self, module, d, options, seed, max_steps):
        self.module = module
        self.d = d
        self.opt = options
        self.seed = seed
        self.max_steps = max_steps
        self.layout = Layout(module)
        self.res = SemResult()
        co = set(module.compile_options or [])
        self.ftz = options.ftz if options.ftz is not None else ("air.compile.denorms_disable" in co)
        self.allocs = []
        self.unbound = set()      # uids of unbound buffer arguments (address 0 on the GPU)
        self.flag_reads = {}      # test-and-set: load line -> store line (compile._flag_reads)
        self.free_uids = collections.deque()   # freed alloca uids, oldest first
        self.codecs = {}
        self.cfuncs = {}
        self.findings = {}
        self.order = []
        self.global_uid = {}
        self.tg_globals = []       # (uid, size, name)
        self.tg_params = []        # (uid, size, name)
        self.total_steps = 0
        self.tgs = None
        self.kernel_name = d.kernel
        self.null = self._mk_alloc(0, 0, "null pointer", "null")
        # placeholders for raw GPU virtual addresses (see state.RAW_UIDS)
        for _ in range(1, RAW_UIDS):
            self._mk_alloc(0, 1, "unresolved GPU address", "gpuva")
        self.dev_acc = {}          # shared race maps per device store
        self.sync = {}             # atomic location -> [S clock, M clock, last writer tg]
        self.has_sync = False      # any atomic / fence executed (enables clock bookkeeping)
        self.aread = False         # an atomic returned a value from shared memory (_same_msg)
        self.sync_taint = False    # a tainted branch decided a sync that may order threadgroups
        self.line_blk = {}         # IR line -> CBlock (filled by the compiler)
        self.tg_extra = None       # adaptive sampling state (tg_list)
        self.emu64 = {}            # 8-byte slot -> threads emulating a 64-bit atomic add on it
        self.awr = {}              # atomic writers per location: [lins, (epoch, tidxs), last lin]
        self.mw_fallback = None    # strongest may-write fallback so far: allocation / all / saturated
        self.mw_bytes = 0          # bytes tainted by allocation-wide fallbacks (MW_BUDGET)
        self.mw_line_roots = {}    # IR line -> roots of a write (tainted-address stores)
        self.fill = None           # None: seeded values; else one of FILLS
        self.generated = False     # some input bytes were generated (_gen_fill)
        self.read_tainted = False  # some load read a tainted byte (_leaf_shadow)
        self.wanted = None         # multi-fill re-run: (kind, line) of DEFINITEs still to see
        self.unsupported_sites = []  # constructs compiled to a stop (coverage --support)
        self.textures = []         # texture.Texture per texture argument (handle TEX_BASE + i)
        # Metal 4 tensor operations (sem/tensorops.py): findings carry source "tensor-op"
        self.tensor_ops = any(n.startswith(tensorops.PREFIXES) for n in module.functions)
        self.dense_bytes = 0       # bytes of the dense bound buffers (_check_dense)
        self.sparse_bytes = 0      # data + state bytes of the filled sparse pages (_fill_page)
        self.next_check = NO_CHECK  # total_steps at the next time-limit check (_tick)
        self.cur_tgs = None        # the threadgroup run_tg is running
        self.t0 = time.time()

    # =================================================================== allocation
    def _via_binding(self, a, o) -> str:
        """For one MTLBuffer bound several times: the binding whose view starts last at or
        before offset `o`, i.e. the one the access most likely went through."""
        if " = " not in a.name:
            return ""
        starts = [(self.view_start[i], i) for i, v in self.buffer_views.items()
                  if v[0] is a and self.view_start.get(i, o + 1) <= o]
        if not starts:
            return ""
        start, idx = max(starts)
        part = next((x for x in a.name.split(" = ") if x.startswith(f"buffer({idx}) ")), None)
        return f"; past {part}, bound at +{start}" if part else ""

    def _mk_alloc(self, size, space, name, kind, data=None, state=None, sbase=0, abase=0):
        uid = len(self.allocs)
        a = Alloc(uid, size, space, name, kind, data, state, sbase, abase)
        self.allocs.append(a)
        return a

    def new_alloca(self, n, name, align):
        if len(self.free_uids) > REUSE_AFTER:
            uid = self.free_uids.popleft()
            a = Alloc(uid, n, 0, name, "alloca")
            self.allocs[uid] = a
        else:
            a = self._mk_alloc(n, 0, name, "alloca")
        return a

    def free_alloca(self, a):
        a.live = a.fast = a.ifast = False
        dead = Alloc(a.uid, a.size, 0, a.name + " (after return)", "alloca")
        dead.live = dead.fast = dead.ifast = False
        self.allocs[a.uid] = dead
        self.free_uids.append(a.uid)

    def codec(self, ty):
        c = self.codecs.get(ty)
        if c is None:
            c = Codec(self.layout, ty)
            self.codecs[ty] = c
        return c

    # =================================================================== constants
    def const_value(self, v):
        L = self.layout
        if isinstance(v, ConstInt):
            return v.value & ((1 << v.ty.bits) - 1), 0
        if isinstance(v, ConstFloat):
            return FLOAT_FROM_BITS[v.ty.kind](v.bits), 0
        if isinstance(v, ConstNull):
            return 0, 0
        if isinstance(v, (Undef, Poison)):
            t = L.resolve(v.ty)
            z = zero_value(L, t)
            b = Bad("undef", 0, False, "undef/poison constant")
            if isinstance(t, (VecType, ArrType)):
                return z, tuple([b] * t.n)
            if isinstance(t, StructType):
                return z, tuple([b] * len(t.fields))
            return z, b
        if isinstance(v, ZeroInit):
            return zero_value(L, v.ty), 0
        if isinstance(v, ConstAgg):
            vals, shs = [], []
            for e in v.elems:
                x, s = self.const_value(e)
                vals.append(x)
                shs.append(s)
            return tuple(vals), pack_lanes(shs)
        if isinstance(v, GlobalRef):
            a = self.global_addr(v.name)
            return a, 0
        if isinstance(v, ConstExpr):
            return self.const_expr(v)
        if isinstance(v, MetadataValue):
            return None, 0
        if isinstance(v, Local):
            raise Unsupported(f"local %{v.name} used as constant")
        raise Unsupported(f"constant {v!r}")

    def const_expr(self, v):
        op = v.op
        if op in ("bitcast", "addrspacecast", "inttoptr", "ptrtoint"):
            x, s = self.const_value(v.args[0])
            st = self.layout.resolve(getattr(v.args[0], "ty", None))
            dt = self.layout.resolve(v.ty)
            if op == "bitcast" and not (isinstance(st, PtrType) and isinstance(dt, PtrType)) \
                    and st != dt:
                sc, dc = self.codec(st), self.codec(dt)
                buf = bytearray(sc.size)
                sc.encode(x, buf, 0)
                return dc.decode(buf, 0), summarize(s) if s.__class__ is tuple else s
            if op == "ptrtoint" and isinstance(dt, IntType):
                if x >> PTR_SHIFT >= RAW_UIDS:      # an interpreter address (compile.c_ptrtoint)
                    s = taint_shadow(s)
                x &= (1 << dt.bits) - 1
            return x, s
        if op == "getelementptr":
            base, s = self.const_value(v.args[0])
            off, _ = self.gep_terms(dict(v.extra)["src_ty"], v.args[1:], None)
            return base + off, s
        raise Unsupported(f"constant expression {op}")

    def gep_terms(self, src_ty, idxs, C):
        L = self.layout
        off = 0
        var = []
        t = src_ty
        for k, ix in enumerate(idxs):
            if k == 0:
                scale = L.alloc_size(t)
            else:
                cur = L.resolve(t)
                if isinstance(cur, StructType):
                    if not isinstance(ix, ConstInt):
                        raise Unsupported("non-constant struct index in GEP")
                    off += L.field_offsets(cur)[ix.value]
                    t = cur.fields[ix.value]
                    continue
                if isinstance(cur, (ArrType, VecType)):
                    t = cur.elem
                    if isinstance(cur, VecType):
                        et = L.resolve(t)
                        if isinstance(et, IntType) and et.bits == 1:
                            raise Unsupported("GEP into bit-packed <n x i1> vector")
                    scale = L.alloc_size(t) if isinstance(cur, ArrType) else L.size(t)
                else:
                    raise Unsupported(f"GEP into non-aggregate {cur}")
            ity = L.resolve(ix.ty)
            if isinstance(ity, VecType):
                raise Unsupported("vector GEP index")
            if isinstance(ix, ConstInt):
                off += sext(ix.value & ((1 << ity.bits) - 1), ity.bits) * scale
            else:
                if C is None:
                    x, s = self.const_value(ix)
                    off += sext(x, ity.bits) * scale
                else:
                    var.append((C.reg(ix), ity.bits, scale))
        return off, var

    def global_addr(self, name):
        uid = self.global_uid.get(name)
        if uid is None:
            fn = self.module.functions.get(name)
            if fn is not None:
                return 0
            raise Unsupported(f"reference to unknown global @{name}")
        return self.allocs[uid].base

    # =================================================================== setup
    def setup(self):
        m, d, L = self.module, self.d, self.layout
        if d.kernel not in m.functions or d.kernel not in m.kernels:
            raise StopDispatch(f"kernel {d.kernel} not in module")
        self.kinfo = m.kernels[d.kernel]
        # clock bookkeeping (barrier joins) is needed only if the code can synchronise
        # through atomics or fences
        self.has_sync = _uses_atomics(m)
        # ---- globals
        fc_by_global = {}
        for e in (m.function_constants or []):
            if isinstance(e, dict) and e.get("global"):
                fc_by_global[e["global"]] = e
        # source order: parse.load_kernel adds globals to the dict in set-iteration order,
        # which depends on the hash seed, and uids (addresses) and notes must not
        gvars = sorted(m.globals.values(), key=lambda g: (g.line, g.name))
        for g in gvars:
            if g.name.startswith("llvm."):
                continue
            if isinstance(L.resolve(g.ty), FuncType):
                continue
            try:
                size = L.alloc_size(g.ty)
            except Unsupported:
                continue
            if g.addrspace == 3:
                a = self._mk_alloc(size, 3, f"threadgroup global @{g.name}", "tg")
                self.global_uid[g.name] = a.uid
                self.tg_globals.append((a.uid, size, a.name))
                continue
            a = self._mk_alloc(size, g.addrspace, f"global @{g.name}", "global")
            self.global_uid[g.name] = a.uid
        # initialisers (after all uids exist: initialisers may reference other globals)
        for g in gvars:
            uid = self.global_uid.get(g.name)
            if uid is None or g.addrspace == 3:
                continue
            a = self.allocs[uid]
            if g.name in fc_by_global or g.externally_initialized:
                self._init_function_constant(a, g, fc_by_global.get(g.name))
            elif g.init is not None:
                self._init_from_const(a, g.ty, g.init)
            a.clean = a.state.count(1) == a.size
        # ---- kernel args
        self._setup_args()
        self._setup_time()

    def _setup_time(self):
        """The time limit covers setup too (filling large buffers takes seconds per GiB)."""
        tl = self.opt.time_limit
        if tl and time.time() - self.t0 > tl:
            raise _SetupTime(f"{SETUP_TIME} ({tl:g} s); no threadgroup ran")

    def _init_from_const(self, a, ty, init):
        v, s = self.const_value(init)
        c = self.codec(ty)
        c.encode(v, a.data, 0)
        a.state[:] = bytes([1]) * a.size
        if s:
            flat_s = self._flat_shadow(c, s)
            for (lo, k, n), sh in zip(c.leaves, flat_s):
                if sh.__class__ is Bad:
                    a.state[lo:lo + n] = bytes(n)

    def _flat_shadow(self, codec, s):
        out = []

        def rec(t, s):
            t = self.layout.resolve(t)
            if isinstance(t, (VecType, ArrType)):
                for i in range(t.n):
                    rec(t.elem, lane(s, i))
            elif isinstance(t, StructType):
                for i, f in enumerate(t.fields):
                    rec(f, lane(s, i))
            else:
                out.append(summarize(s) if s.__class__ is tuple else s)
        rec(codec.t, s)
        return out

    def _fc_arg_disabled(self, ka):
        """True if the argument is guarded by a function constant that is false in this
        dispatch, False if it is guarded by a true one or unguarded, None if unknown."""
        raw = list(ka.raw or ())
        if "air.function_constant" not in raw:
            return False
        try:
            ref = raw[raw.index("air.function_constant") + 1]
            text = (self.module.metadata or {}).get(str(ref), "")
            names = re.findall(r'!"([^"]+)"', text)
            name = names[-1] if names else None
            idx = next((e.get("index") for e in (self.module.function_constants or [])
                        if e.get("name") == name), None)
            fc = (self.d.function_constants or {}).get(str(idx))
            if fc is None:
                return None
            v = fc.get("value")
            return (v is False) or (v == 0)
        except Exception:  # noqa: BLE001
            return None

    def _init_function_constant(self, a, g, entry):
        idx = entry.get("index") if entry else None
        fcs = self.d.function_constants or {}
        val = None
        if idx is not None:
            val = fcs.get(str(idx), fcs.get(idx))
        c = self.codec(g.ty)
        if val is None:
            # not provided by the host: deterministic 0 (or another fill), tainted (unknown)
            a.state[:] = bytes([2]) * a.size
            self.generated = True
            if self.fill is not None:
                self._gen_fill(a.data, None, a.size, None)
            self.res.notes.append(f"function constant {entry and entry.get('name')} "
                                  f"(index {idx}) not provided: using 0 (tainted)")
            return
        if isinstance(val, dict) and val.get("raw") is not None:
            import base64
            raw = val["raw"]
            raw = base64.b64decode(raw) if isinstance(raw, str) else bytes(raw)
            raw = (raw + bytes(a.size))[:a.size]
            a.data[:] = raw
            a.state[:] = bytes([1]) * a.size
            return
        v = val.get("value") if isinstance(val, dict) else val

        def conv(t, v):
            t = self.layout.resolve(t)
            if isinstance(t, IntType):
                return int(bool(v)) if isinstance(v, bool) else int(v) & ((1 << t.bits) - 1)
            if isinstance(t, FloatType):
                return fp.ROUND[t.kind](float(v))
            if isinstance(t, VecType):
                vs = list(v) if isinstance(v, (list, tuple)) else [v] * t.n
                vs = (vs + [0] * t.n)[:t.n]
                return tuple(conv(t.elem, x) for x in vs)
            raise StopDispatch(f"function constant of type {t}")
        c.encode(conv(g.ty, v), a.data, 0)
        a.state[:] = bytes([1]) * a.size

    def _gen_fill(self, data, type_name, elem_size, rng):
        """Deterministic generated data: finite floats in [-1, 1), small non-negative ints; or
        the pattern `self.fill` (FILLS)."""
        n = len(data)
        tn = (type_name or "").strip()
        self.generated = self.generated or n > 0
        if self.fill is not None:
            u = _fill_unit(self.fill, tn, elem_size if elem_size in (1, 2, 4, 8) else 4)
            k = n // len(u)
            data[:k * len(u)] = u * k
            return
        es = elem_size if elem_size in (1, 2, 4, 8) else 4
        # numpy only for large regions: importing it costs ~20 MB once per process
        (_np_gen_fill if n > 1 << 16 else _py_gen_fill)(data, tn, es, rng)

    def _setup_args(self):
        d, L, m = self.d, self.layout, self.module
        kfn = m.functions[d.kernel]
        rng = random.Random(self.seed * 1000003 + 17)
        self.arg_values = {}        # param index -> (value, shadow) or ('builtin', name)
        self.buffer_views = {}      # binding index -> Alloc
        buf_params, tex_params = [], []
        for ka in self.kinfo.args:
            p = kfn.params[ka.index]
            pty = L.resolve(p.ty)
            if ka.kind == "buffer":
                buf_params.append((ka, p, pty))
            elif ka.kind == "threadgroup":
                idx = ka.location_index
                tm = d.threadgroup_memory or {}
                size = tm.get(str(idx), tm.get(idx))
                if size is None:
                    if ka.unused:
                        self.arg_values[ka.index] = (0, 0)
                        continue
                    size = 0
                    self.res.notes.append(f"threadgroup({idx}) length not set: size 0")
                a = self._mk_alloc(int(size), 3, f"threadgroup({idx}) '{ka.name}'", "tg")
                self.tg_params.append((a.uid, int(size), a.name))
                self.arg_values[ka.index] = (a.base, 0)
            elif ka.kind == "builtin":
                self.arg_values[ka.index] = ("builtin", ka.builtin)
            elif ka.kind == "texture":
                tex_params.append(ka)
            elif ka.kind == "sampler":
                self.arg_values[ka.index] = (0, 0)     # sampler state: not recorded, not needed
            else:
                if ka.unused:
                    self.arg_values[ka.index] = (0, 0)
                    continue
                raise StopDispatch(f"kernel argument kind '{ka.kind}' ({ka.name}) unsupported")
        # group device buffers by underlying MTLBuffer (aliasing)
        stores = {}
        for ka, p, pty in buf_params:
            idx = ka.location_index
            b = d.buffer(idx)
            if b is not None and b.buffer_id:
                stores.setdefault(b.buffer_id, []).append(b)
        self.view_start = {}
        whole = {}   # buffer_id -> True when bindings are modelled as the whole MTLBuffer
        whole_allocs = {}   # (buffer_id, address space) -> the shared whole-buffer Alloc
        prefilled = set()
        ext_info = {}   # buffer_id -> (input extent, any extent, source) of the tensor storage
        bytes_allocs = {}   # setBytes index -> Alloc (pointer fixups may land in them)
        exact_windows = []  # (store data, store state, lo, hi, snapshot bytes, Sparse or None)
        spans = {}
        for bid, bs in stores.items():
            ext_info[bid] = _storage_extent(bs)
            if all(b.logical_length is None for b in bs):
                # The hardware bound is the MTLBuffer, not the binding: kernels legitimately
                # address bytes before the binding offset (e.g. negative strides bind the
                # last element). Model the whole allocation [0, alloc_length).
                lo = 0
                hi = max(max(b.alloc_length or 0, b.offset + max(b.length, len(b.data or b"")))
                         for b in bs)
                whole[bid] = True
            else:
                lo = min(b.offset for b in bs)
                hi = max(b.offset + max(b.length, len(b.data or b"")) for b in bs)
            spans[bid] = (lo, hi)
        # what the loops below allocate: each MTLBuffer once, a binding without an id alone;
        # from SPARSE_FROM bytes on only the pages a launch touches (Sparse)
        need = {f"buffer({bs[0].index})": spans[bid][1] - spans[bid][0] for bid, bs in stores.items()}
        for ka, _p, _t in buf_params:
            b = d.buffer(ka.location_index)
            if b is not None and not b.buffer_id:
                need[f"buffer({b.index})"] = max(b.length, len(b.data or b""))
        self._check_dense({k: v for k, v in need.items() if v < SPARSE_FROM})
        store_objs = {}
        for bid, (lo, hi) in spans.items():
            sp = Sparse(bid, hi - lo) if hi - lo >= SPARSE_FROM else None
            store_objs[bid] = ((lo, bytearray(hi - lo), bytearray(hi - lo), {}, [False], None)
                               if sp is None else (lo, sp.data, sp.state, {}, [False], sp))
        self.holder_types = {}   # binding index -> element type name (pointer-fixup holders)
        for ka, p, pty in buf_params:
            self._setup_time()         # before each binding's copies and fills
            idx = ka.location_index
            self.holder_types[idx] = holder_type(L, ka.type_name, pty)
            space = pty.addrspace if isinstance(pty, PtrType) else (ka.address_space or 1)
            b = d.buffer(idx)
            fc_off = self._fc_arg_disabled(ka)
            if fc_off:
                # [[function_constant(x)]] argument whose constant is false: whatever is bound
                # at this index is a stale binding left on the encoder by an earlier dispatch
                # (Metal keeps encoder state), not an input of this kernel.
                b = None
            if b is None:
                byts = None if fc_off else d.bytes_at(idx)
                if byts is not None:
                    a = self._mk_alloc(len(byts), 2, f"setBytes({idx}) '{ka.name}'", "bytes",
                                       data=bytearray(byts), state=bytearray([1]) * len(byts))
                    a.clean = True
                    a.index = idx
                    bytes_allocs[idx] = a
                    self.arg_values[ka.index] = (a.base, 0)
                    continue
                if ka.unused:
                    self.arg_values[ka.index] = (0, 0)
                    continue
                if "air.function_constant" in (ka.raw or ()):
                    # argument guarded by a function constant ([[function_constant(x)]]):
                    # absent when the constant is false. The compiler may still speculate
                    # loads from it (it is `dereferenceable`), so model it as present with
                    # unknown (generated, tainted) contents and never report reads of it.
                    size = _deref_size(p.attrs) or ka.buffer_size or 4096
                    data = bytearray(size)
                    self._gen_fill(data, ka.type_name, ka.type_size, rng)
                    a = self._mk_alloc(size, space, f"absent buffer({idx}) '{ka.name}'", "absent",
                                       data=data, state=bytearray([2]) * size)
                    self.res.notes.append(f"buffer({idx}) '{ka.name}' (function-constant "
                                          f"argument) not bound: contents unknown")
                    self.arg_values[ka.index] = (a.base, 0)
                    continue
                if idx in d.nil_buffers:
                    # setBuffer:nil: the kernel sees a null pointer (and may test for it)
                    self.arg_values[ka.index] = (0, 0)
                    self.res.notes.append(f"buffer({idx}) '{ka.name}' is bound to nil")
                    continue
                a = self._mk_alloc(0, space, f"unbound buffer({idx}) '{ka.name}'", "unbound")
                self.unbound.add(a.uid)
                self.res.notes.append(f"buffer({idx}) '{ka.name}' is not bound")
                self.arg_values[ka.index] = (a.base, 0)
                continue
            phys = max(b.length, len(b.data or b""))
            bound = b.logical_length if b.logical_length is not None else b.length
            if b.buffer_id and b.buffer_id in store_objs:
                lo, data, state, acc, wflag, sp = store_objs[b.buffer_id]
                sbase = b.offset - lo
            elif phys < SPARSE_FROM:
                lo, data, state, acc, wflag, sp = 0, bytearray(phys), bytearray(phys), {}, [False], None
                sbase = 0
            else:
                sp = Sparse(f"#{idx}", phys)
                lo, data, state, acc, wflag = 0, sp.data, sp.state, {}, [False]
                sbase = 0
            is_whole = bool(b.buffer_id and whole.get(b.buffer_id))
            gen = not (b.data_valid and b.data is not None)
            if sp is not None:
                # nothing is filled now: Machine._fill_page replays these steps per page
                gen = True
                if not sp.gen:
                    sp.type_name, sp.type_size = ka.type_name, ka.type_size
                sp.gen.append((0, sp.size) if is_whole else (sbase, sbase + phys))
                if b.data is not None:
                    snap = b.data[:phys]
                    sp.windows.append((sbase, snap, 1 if b.data_valid else 2))
                    if b.data_valid:
                        exact_windows.append((data, state, sbase, sbase + len(snap), snap, sp))
            else:
                if is_whole and b.buffer_id not in prefilled:
                    prefilled.add(b.buffer_id)
                    # bytes outside every snapshot: unknown contents (generated, tainted);
                    # filled in place, `data` is still all zero
                    self._gen_fill(data, ka.type_name, ka.type_size, rng)
                    state[:] = bytes([2]) * len(state)
                if is_whole and b.data_before is not None and sbase:
                    # the recorded bytes before the binding offset (a negative stride reads
                    # them): as exact as the binding's own snapshot
                    n0 = min(len(b.data_before), sbase)
                    data[:n0] = b.data_before[:n0]
                    if b.data_valid:
                        exact_windows.append((data, state, 0, n0, b.data_before[:n0], None))
                if b.data is not None:
                    data[sbase:sbase + len(b.data)] = b.data
                    if len(b.data) < phys:
                        # a snapshot window (the recorder copies [offset, offset + cap) of an
                        # MTLBuffer larger than its cap): the bytes after it are unknown
                        sub = bytearray(phys - len(b.data))
                        self._gen_fill(sub, ka.type_name, ka.type_size, rng)
                        data[sbase + len(b.data):sbase + phys] = sub
                        gen = True
                    if b.data_valid:
                        nd = min(len(b.data), phys)
                        exact_windows.append((data, state, sbase, sbase + nd, b.data[:nd], None))
                else:
                    sub = bytearray(phys)
                    self._gen_fill(sub, ka.type_name, ka.type_size, rng)
                    data[sbase:sbase + phys] = sub
                state[sbase:sbase + phys] = (bytes([2]) if gen else bytes([1])) * phys
            name = f"buffer({idx}) '{ka.name}'"
            if not (("readonly" in p.attrs) or ka.access == "read" or space == 2):
                wflag[0] = True
            shared = whole_allocs.get((b.buffer_id, space)) if is_whole else None
            if shared is not None:
                # Another binding of the same MTLBuffer: one allocation, one base address, so
                # pointers into it compare and subtract like GPU addresses (ggml passes src0
                # again for an absent src2 and tests `src2 != src0`).
                a = shared
                a.name = f"{a.name} = {name}"
                a.clean = a.clean and not gen
                self.buffer_views[idx] = (a, b, wflag)
                self.view_start[idx] = b.offset
                self.arg_values[ka.index] = (a.base + b.offset, 0)
                continue
            if is_whole:
                a = self._mk_alloc(len(data), space, name, "buffer", data=data, state=state,
                                   sbase=0, abase=0)
                whole_allocs[(b.buffer_id, space)] = a
            else:
                a = self._mk_alloc(bound, space, name, "buffer", data=data, state=state,
                                   sbase=sbase, abase=b.offset)
            a.index = idx
            a.clean = not gen
            a.sparse = sp
            a.fast = a.ifast = sp is None
            a.acc = acc
            a.store_id = b.buffer_id or f"#{a.uid}"
            a.trk_w = space == 1
            self.buffer_views[idx] = (a, b, wflag)
            self.view_start[idx] = b.offset if is_whole else a.sbase
            self.arg_values[ka.index] = (a.base + (b.offset if is_whole else 0), 0)
        # Bytes covered by a valid snapshot of any binding are exact, whatever another binding
        # of the same MTLBuffer (no snapshot, or a window that ends earlier) filled in above.
        for data, state, lo, hi, snap, sp in exact_windows:
            if sp is not None:
                sp.windows.append((lo, snap, 1))
            elif hi > lo:
                data[lo:hi] = snap
                state[lo:hi] = bytes([1]) * (hi - lo)
        for (bid, _sp), a in whole_allocs.items():
            if a.clean and a.sparse is None:
                # a.clean came from the bindings' own snapshots; the rest of the MTLBuffer may
                # hold generated bytes, and a clean allocation's loads skip their taint
                a.clean = a.state.count(1) == a.size
            self._apply_extent(a, *ext_info.get(bid, (None, None, None)))
        for idx, (a, b, wflag) in self.buffer_views.items():
            a.trk_r = (a.space == 1) and wflag[0]
            if not self.opt.races:
                a.trk_r = a.trk_w = False
        self._setup_pointer_targets(whole_allocs, bytes_allocs, rng)
        self._link_views()
        for ka in tex_params:
            self.arg_values[ka.index] = (texture.setup(self, ka, d), 0)

    def _link_views(self):
        """Views of one MTLBuffer (an Alloc per address space it is bound in, or per binding
        when bindings have logical lengths) share its bytes and byte states, so they share the
        load fast path's flags too: a view is clean only while all are (_unclean clears them
        together), a NaN stored through one makes all of them take the slow load path, and a
        Bad stored through one is read back through the others (Alloc.bad is keyed by store
        offset)."""
        views = {}
        for a, b, _w in self.buffer_views.values():
            if b.buffer_id:
                vs = views.setdefault(b.buffer_id, [])
                if all(x is not a for x in vs):
                    vs.append(a)
        for vs in views.values():
            if len(vs) > 1:
                clean = all(x.clean for x in vs)
                bad = {}
                for x in vs:
                    bad.update(x.bad)
                for x in vs:
                    x.clean, x.bad = clean, bad
                    x.peers = tuple(y for y in vs if y is not x)

    def _check_dense(self, need):
        """Refuse the launch before allocating when its bound buffers (`need`: binding name ->
        bytes modelled) need more than opt.max_buffer_bytes."""
        total, cap = sum(need.values()), self.opt.max_buffer_bytes
        self.dense_bytes = total
        if total > cap:
            big = max(need, key=need.get)
            raise StopDispatch(f"{TOO_LARGE}: the bound buffers need {total / 2**30:.2f} GiB "
                               f"({big}: {need[big] / 2**30:.2f} GiB), above the interpreter's "
                               f"cap of {cap / 2**30:.2f} GiB")

    def touch(self, sp, lo, hi):
        """Fill the pages of sparse store sp that bytes [lo, hi) lie on, if not yet filled."""
        f = sp.filled
        for k in range(lo // PAGE, (hi - 1) // PAGE + 1):
            if not f[k]:
                self._fill_page(sp, k)
                f[k] = 1

    def _fill_page(self, sp, k):
        """Page k of sparse store sp, as the dense setup fills those bytes: generated values
        (state 2) where the store is generated, the snapshot windows over them, then state 4
        outside the tensor's storage. Generated values come from a generator seeded by the
        launch seed, the store and the page, so a page does not depend on which pages were
        filled before it."""
        self.sparse_bytes += 2 * PAGE
        cap = self.opt.max_buffer_bytes
        if self.sparse_bytes + self.dense_bytes > cap:
            raise StopDispatch(f"{TOO_LARGE}: the bound buffers and the touched pages of the "
                               f"sparse ones need more than the interpreter's cap of "
                               f"{cap / 2**30:.2f} GiB")
        lo = k * PAGE
        hi = min(lo + PAGE, sp.size)
        n = hi - lo
        data, state = bytearray(n), bytearray(n)
        rng = random.Random(f"{self.seed}:{sp.key}:{k}")
        filled = False
        for g0, g1 in sp.gen:
            a0, a1 = max(lo, g0), min(hi, g1)
            if a0 < a1:
                if not filled:
                    self._gen_fill(data, sp.type_name, sp.type_size, rng)
                    filled = True
                state[a0 - lo:a1 - lo] = bytes([2]) * (a1 - a0)
        for w0, snap, st in sp.windows:
            a0, a1 = max(lo, w0), min(hi, w0 + len(snap))
            if a0 < a1:
                data[a0 - lo:a1 - lo] = snap[a0 - w0:a1 - w0]
                state[a0 - lo:a1 - lo] = bytes([st]) * (a1 - a0)
        if sp.ext is not None:
            e0, e1 = sp.ext
            if lo < e0:
                state[:min(e0, hi) - lo] = bytes([4]) * (min(e0, hi) - lo)
            if hi > e1:
                a0 = max(lo, e1)
                state[a0 - lo:] = bytes([4]) * (hi - a0)
        sp.data[lo:hi] = data
        sp.state[lo:hi] = state

    def _setup_pointer_targets(self, whole_allocs, bytes_allocs, rng):
        """GPU pointers the host stored in memory (argument buffers such as PyTorch's
        `pointerArgs` / IndexAB, 8-byte device addresses passed with setBytes). The recorder
        lists the buffers they point into (`Dispatch.resources`: made resident with
        useResource(s) or found by the pointer scan) and where each pointer sits
        (`Dispatch.pointer_fixups`). Each such buffer becomes a whole-MTLBuffer allocation (the
        one of a bound binding when it is also bound), and each recorded pointer is rewritten to
        the interpreter address of its target, keeping the byte state of the holder (a pointer
        inside an exact snapshot is exact). A stored GPU address without a fixup stays a raw
        value in the reserved range (state.RAW_UIDS): accesses through it are SUSPECT
        'unresolved-pointer', never DEFINITE."""
        d = self.d
        targets = {}    # buffer_id -> (Alloc, MTLBuffer offset of the allocation's byte 0)
        self.resource_allocs = {}
        for idx, (a, b, _w) in self.buffer_views.items():
            if b.buffer_id and b.buffer_id not in targets:
                whole = whole_allocs.get((b.buffer_id, a.space)) is a
                targets[b.buffer_id] = (a, 0 if whole else a.abase)
        for (bid, _sp), a in whole_allocs.items():
            targets.setdefault(bid, (a, 0))
        # The recorder lists every aligned 8-byte value that falls inside a registered
        # MTLBuffer's GPU address range. In numeric data that is a coincidence (two uint32
        # indices such as [5, 300], or a denormal float pair): rewriting it would change exact
        # data. Only holders whose element type can store a pointer get rewritten; a pointer in
        # any other holder stays a raw address (SUSPECT 'unresolved-pointer' when dereferenced).
        # Byte buffers (`device uchar* args`, tinygrad master's argument buffer; ggml binds
        # every tensor, index data included, as `device const char*`) are rewritten, but the 8
        # rewritten bytes become tainted: whatever goes through them is at most SUSPECT.
        fixups = applied_fixups(getattr(d, "pointer_fixups", None), self.holder_types)
        wanted = {f.get("target") for f, _how in fixups}
        self.nonres = []    # (lo, hi, buffer id) of GPU address ranges of non-resident buffers
        for r in (getattr(d, "resources", None) or ()):
            bid = r.buffer_id
            if not bid or bid in targets or bid not in wanted:
                continue                     # not reachable through a recorded pointer
            if r.extra.get("resident") == "none" and r.gpu_address:
                # not made resident for this launch: its pointers stay raw GPU
                # addresses, an access is reported by report_unresolved
                size = max(r.alloc_length or 0, r.offset + r.length)
                self.nonres.append((r.gpu_address - r.offset, r.gpu_address - r.offset + size, bid))
                continue
            size = max(r.alloc_length or 0, r.offset + max(r.length, len(r.data or b"")), 0)
            if size > RESOURCE_MAX:
                continue                     # too large to model: its pointers stay unresolved
            data = bytearray(size)
            if size <= (1 << 20):
                self._gen_fill(data, None, 4, rng)
            state = bytearray([2]) * size
            if r.data_before is not None and r.offset:
                n0 = min(len(r.data_before), r.offset)
                data[:n0] = r.data_before[:n0]
                if r.data_valid:
                    state[:n0] = bytes([1]) * n0
            if r.data is not None:
                n1 = min(len(r.data), size - r.offset)
                data[r.offset:r.offset + n1] = r.data[:n1]
                if r.data_valid:
                    state[r.offset:r.offset + n1] = bytes([1]) * n1
            a = self._mk_alloc(size, 1, f"resource {bid}", "buffer", data=data, state=state)
            a.clean = state.count(1) == size
            a.acc = {}
            a.store_id = bid
            a.index = -1
            a.trk_r = a.trk_w = bool(self.opt.races)
            targets[bid] = (a, 0)
            self.resource_allocs[bid] = a
        # GPU address ranges of the recorded MTLBuffers (record-time gpuAddress)
        self.ga_table = []
        seen = set()
        for b in list(d.buffers) + list(getattr(d, "resources", None) or ()):
            ga, bid = getattr(b, "gpu_address", None), b.buffer_id
            if not ga or not bid or bid in seen or bid not in targets:
                continue
            seen.add(bid)
            base = ga - b.offset
            size = max(b.alloc_length or 0, b.offset + b.length)
            ta, start = targets[bid]
            self.ga_table.append((base, base + size, ta, start))
        for f, how in fixups:
            try:
                tgt = targets.get(f["target"])
                idx, off = int(f["index"]), int(f["offset"])
                if tgt is None:
                    continue
                ta, start = tgt
                if how == "raw":
                    continue
                addr = (ta.base + int(f["target_offset"]) - start) & ((1 << 64) - 1)
                if f.get("in") == "bytes":
                    ha = bytes_allocs.get(idx)
                    pos = off
                else:
                    v = self.buffer_views.get(idx)
                    ha = v[0] if v is not None else None
                    pos = self.view_start.get(idx, 0) + off
                if ha is None or pos < 0 or pos < ha.sbase or pos + 8 > len(ha.data):
                    continue
                if ha.sparse is not None:
                    self.touch(ha.sparse, pos, pos + 8)
                ha.data[pos:pos + 8] = struct.pack("<Q", addr)
                for a, _b, wf in self.buffer_views.values():
                    if a.data is ta.data:
                        wf[0] = True
                        if self.opt.races and a.space == 1:
                            a.trk_r = True
                if how == "taint":
                    for i in range(pos, pos + 8):
                        if ha.state[i] == 1:
                            ha.state[i] = 2
                    ha.clean = False
            except (KeyError, TypeError, ValueError):
                continue

    def _apply_extent(self, a, ext_in, ext_any, src):
        """Tensor extents (recorded by the host, airlean/record/torch_extents.py) on a
        whole-MTLBuffer allocation. Bytes outside a read-only input's storage get state 4: the
        kernel may address them (they are inside the MTLBuffer, so neither shader validation nor
        the whole-buffer bound sees anything), and what it reads there is whatever the
        allocator's slack holds, a Bad of kind 'stale' reported as `oob-tensor` when it reaches
        an observable use (like uninitialised / inactive-lane data). Reading padding and
        discarding it (masked vector tails) is not reported."""
        a.ext_any, a.ext_src = ext_any, src
        if ext_in is None:
            return
        lo, hi = ext_in
        if not (0 <= lo <= hi <= a.size) or (lo == 0 and hi == a.size):
            return
        a.ext_in = (lo, hi)
        a.clean = False
        if a.sparse is not None:
            a.sparse.ext = (lo, hi)
            return
        a.state[:lo] = bytes([4]) * lo
        a.state[hi:a.size] = bytes([4]) * (a.size - hi)

    def _reportable_bad(self, a, o, n, codec, sv):
        """(Bad, destination) to report for a store of shadow sv at store offset o of device
        memory `a`, or (None, None). Stale (out-of-tensor) leaves count only where they land
        inside a tensor's storage ('in') or where the destination's extent is unknown."""
        if sv.__class__ is tuple and codec.kind in ("vec", "agg"):
            parts = [(fl, o + lo, ln)
                     for (lo, _k, ln), fl in zip(codec.leaves, self._flat_shadow(codec, sv))]
        else:
            parts = [(sv, o, n)]
        unknown = None
        for s, oo, nn in parts:
            bb = first_bad(s)
            if bb is None:
                continue
            if bb.kind != "stale":
                return bb, None
            dest = self._ext_dest(a, oo, nn)
            if dest == "in":
                return bb, dest
            if dest == "unknown" and unknown is None:
                unknown = bb
        return (unknown, "unknown") if unknown is not None else (None, None)

    def _ext_dest(self, a, o, n):
        """Where a store of n bytes at store offset o of `a` lands relative to the storage of
        the tensor bound there: 'in', 'out' (only allocator slack) or 'unknown'."""
        e = a.ext_any
        if e is None or a.space != 1:
            return "unknown"
        o -= a.sbase
        if o >= e[1] or o + n <= e[0]:
            return "out"
        return "in"

    # =================================================================== compiled code
    def get_cfunc(self, name):
        cf = self.cfuncs.get(name)
        if cf is None:
            fn = self.module.functions.get(name)
            if fn is None or fn.is_decl:
                raise StopDispatch(f"call to undefined function {name}")
            cf = FnCompiler(self, fn).compile()
            self.cfuncs[name] = cf
        return cf

    # =================================================================== findings
    def tid_of(self, fr):
        return fr.th.wit

    def add_finding(self, kind, tier, line, msg, th=None, other=None, address=None,
                    details=None, rule=None):
        """rule: the rule id the finding rests on (tests/rule_ids.py); every site that can report DEFINITE
        passes one (tests/sem/test_finding_rules.py)."""
        if kind == "race" and not (details or {}).get("benign"):
            self._unbenign(line)
        if self._repeat(kind, tier, line):
            return
        if rule is not None:
            details = dict(details or {}, rule=rule)
        if self.tensor_ops and "source" not in (details or {}):
            details = dict(details or {}, source="tensor-op")
        if self.mw_fallback is not None:
            if tier == DEFINITE and self.mw_fallback == "saturated":
                tier = SUSPECT
            if tier == SUSPECT:
                details = dict(details or {}, taint_fallback=self.mw_fallback)
        key = (kind, self.kernel_name, line)
        f = self.findings.get(key)
        if f is not None:
            # a SUSPECT that becomes DEFINITE
            cnt = f.details.get("count", 1) + 1
            f.tier, f.message, f.thread, f.other_thread, f.address = \
                tier, msg, th, other, address
            f.details = dict(details or {})
            f.details["count"] = cnt
        else:
            det = dict(details or {})
            det["count"] = 1
            f = Finding(kind=kind, tier=tier, kernel=self.kernel_name, message=msg, line=line,
                        thread=th, other_thread=other, address=address,
                        dispatch_origin=getattr(self.d, "origin", ""), details=det)
            self.findings[key] = f
            self.order.append(key)
        if self.wanted and tier == DEFINITE:
            self.wanted.discard((kind, line))
            if not self.wanted:
                raise _Reproduced()

    def _unbenign(self, line):
        """A race at `line` that is not benign replaces a benign one there: at the same tier
        _repeat would only count it, and triage dismisses the benign one."""
        key = ("race", self.kernel_name, line)
        f = self.findings.get(key)
        if f is not None and f.details.get("benign"):
            del self.findings[key]
            self.order.remove(key)

    def _repeat(self, kind, tier, line):
        """True when add_finding(kind, tier, line, ...) has nothing new to record: a SUSPECT
        that is not reported, or a repeat of a finding that it does not upgrade from SUSPECT to
        DEFINITE (only the count goes up, done here). Callers that format a costly message ask
        first (_race)."""
        if tier == DEFINITE and self.mw_fallback == "saturated":
            tier = SUSPECT
        if tier == SUSPECT and not self.opt.report_suspect:
            return True
        f = self.findings.get((kind, self.kernel_name, line))
        if f is None or (f.tier == SUSPECT and tier == DEFINITE):
            return False
        f.details["count"] = f.details.get("count", 1) + 1
        if self.wanted and tier == DEFINITE:
            self.wanted.discard((kind, line))
            if not self.wanted:
                raise _Reproduced()
        return True

    def tier(self, *taints):
        return SUSPECT if any(taints) else DEFINITE

    BAD_KIND = {"int-overflow": "int-overflow", "undef": "undef-use", "uninit": "uninit-read",
                "inactive": "inactive-lane-read", "gep-oob": "undef-use", "stale": "oob-tensor"}
    BAD_RULE = {"int-overflow": "poison-use", "undef": "poison-use", "gep-oob": "poison-use",
                "uninit": "uninit-use", "inactive": "inactive-lane-use",
                "stale": "stale-tensor-use"}

    def report_bad(self, fr, b, line, use, suspect_note=None):
        """A Bad (poison-like) value reached an observable use."""
        th = fr.th
        if b.kind == "race":
            # the value of a racing read (_race): the race is DEFINITE now, unless the use
            # itself depends on unknown data
            msg, a, w, r, rth, write, atomic, rline, extra = b.loc
            f = self.findings.get(("race", self.kernel_name, rline))
            if f is not None and f.tier == DEFINITE:
                return          # counted at the read
            use = use.replace("{", "{{").replace("}", "}}")
            self._race(SUSPECT if (th.pt or suspect_note) else DEFINITE,
                       f"{msg}; the value read is used as {use} (line {line})", a, w, r, rth,
                       write, atomic, rline, extra)
            return
        if b.kind == "uninit" and b.loc is not None and b.loc[0].space == 3 \
                and not th.tgs.finalizing:
            # threadgroup memory: decide at the end of the threadgroup whether the bytes were
            # written by another thread in the same epoch (then this is a symptom of a race,
            # which is reported on its own) or never (a genuine uninitialised read). The path
            # taint is the use's, not the one at the end of the threadgroup.
            th.tgs.pending_uninit.append((fr, b.tainted() if th.pt else b, line, use,
                                          suspect_note))
            return
        kind = self.BAD_KIND.get(b.kind, "undef-use")
        annotated = b.kind == "stale" and b.loc is not None and b.loc[0].ext_src == "annotation"
        if annotated:
            kind = "oob-annotated"      # the extent is the program's word (airlean.client.extent)
        tier = self.tier(b.taint, th.pt)
        if b.kind == "gep-oob":
            tier = SUSPECT
        if kind == "int-overflow" and use.startswith("value stored"):
            # Overflowing *data* (e.g. an integer reduction over extreme values) only wraps on
            # the GPU, which is what users of wrapping integer semantics expect. The bug pattern
            # that matters is overflow reaching an address, a branch or a divisor.
            tier = SUSPECT
            use = use + " (data only: wraps on hardware)"
        if b.kind in ("int-overflow", "uninit", "inactive", "stale") and b.line:
            fline = b.line
            msg = f"{b.msg}; the resulting value is used as {use} (line {line})"
            if b.kind == "uninit" and b.loc is not None and b.loc[0].space in (0, 3):
                # C4 (MEASURED, docs/apple-gpu.md 3.3); the tier stays: UB, other GPUs differ
                msg += ("; note: on Apple M4 / macOS 27 uninitialised threadgroup and thread "
                        "memory reads as 0, so a repro there is usually silent; other GPUs or OS "
                        "versions may expose stale data")
        else:
            fline = line
            msg = f"{b.msg or b.kind} value used as {use}"
            if b.line:
                msg += f" (created at line {b.line})"
        det = {"use_line": line, "use": use, "origin_line": b.line}
        if b.kind == "stale" and b.loc is not None and b.loc[0].ext_in is not None:
            sa = b.loc[0]
            det.update(extent=list(sa.ext_in), extent_src=sa.ext_src, alloc_length=sa.size,
                       offset=b.loc[1] - sa.sbase, bytes=b.loc[2])
        if suspect_note:
            tier = SUSPECT
            msg += suspect_note
        if annotated:
            msg += " (outside the byte range the program declared for this binding: per the program's annotation)"
        self.add_finding(kind, tier, fline, msg, th=th.wit, address=b.addr, details=det,
                         rule=self.BAD_RULE.get(b.kind, "poison-use"))

    def report_div(self, fr, line, msg, tainted):
        self.add_finding("div-by-zero", self.tier(tainted, fr.th.pt), line, msg,
                         th=fr.th.wit, rule="sdiv-overflow" if "overflows" in msg else "div-by-zero")

    def report_unreachable(self, fr, line):
        self.add_finding("undef-use", self.tier(fr.th.pt), line,
                         "executed 'unreachable'", th=fr.th.wit, rule="unreachable")
        fr.th.exited = True

    def gep_oob(self, fr, q, line, sh):
        if q > 0 and self.is_raw_gpu_address(self.lookup(q), q):
            # arithmetic on an unresolved GPU address: unknown, never 'left its allocation';
            # exact inside a recorded buffer that was not made resident (report_unresolved) or
            # one `ga_table` maps (check_access follows it there)
            if (any(lo <= q < hi for lo, hi, _ in getattr(self, "nonres", ()))
                    or self.translate_gpu_address(q) is not None):
                return sh
            return taint_shadow(sh)
        return Bad("gep-oob", line, is_tainted(sh) or fr.th.pt,
                   f"inbounds GEP at line {line} left its allocation", fr.th.wit,
                   self.describe_ptr(q))

    def _tg_window_note(self, a, o):
        """C5: threadgroup memory is one window per threadgroup; the validation layer checks
        only the whole allocation (MEASURED, docs/apple-gpu.md 3.2)."""
        total = sum(sz for _, sz, _ in self.tg_globals) + sum(sz for _, sz, _ in self.tg_params)
        if o < total:
            return (f"; this probably stays inside the threadgroup's total allocation (~{total} bytes): "
                    f"GPU shader validation does not report it (it checks only the whole "
                    f"allocation), so a GPU replay cannot CONFIRM it; on Apple GPUs a write "
                    f"lands in a neighbouring threadgroup variable")
        return ("; beyond the threadgroup's total allocation: on Apple M4 loads there return 0 "
                "and stores are dropped")

    def describe_ptr(self, p):
        try:
            a = self.allocs[p >> PTR_SHIFT] if p > 0 else self.null
        except IndexError:
            return f"invalid address 0x{p:x}"
        o = p - a.base
        return f"{a.name} offset {o} (size {a.size})"

    def stop_unsupported(self, msg):
        raise StopDispatch(msg)

    # =================================================================== branches / calls
    def branch_shadow(self, fr, sc, line, cb):
        th = fr.th
        b = first_bad(sc)
        if b is not None:
            if b.kind in ("uninit", "inactive", "stale"):
                # Garbage (not LLVM poison) deciding a branch matters only if the region it
                # controls may write device memory: e.g. MLX scans run a simd scan over all 32
                # slots of a partially filled threadgroup array and discard the unused lanes.
                # Decided statically, because the garbage value we pick is arbitrary.
                if cb.ctl_dev_store:
                    self.report_bad(fr, b, line, "branch condition controlling device-memory writes")
            else:
                self.report_bad(fr, b, line, "branch condition")
        # tainted (or bad) condition: path taint until the immediate post-dominator, and the
        # memory the region may write (either arm) becomes tainted
        ip = cb.ipdom
        if not any(e[0] is fr and e[1] is ip for e in th.pstack):
            # (frame, ipdom, branch block, total_steps at entry); a nested tainted branch with
            # the same ipdom lies inside this region, which already covers it
            th.pstack.append((fr, ip, cb, self.total_steps))
            self.taint_region(fr, cb)
            S = fr.S
            for r in cb.rr if cb.rr is not None else cb.fn.comp.region_regs(cb):
                S[r] = taint_shadow(S[r])
        if cb.ctl_sync:
            # a barrier, fence or atomic in the region ran or not depending on unknown data:
            # with other data it may order two accesses we see unordered (_conflict). Until the
            # next barrier for the threadgroup; for the whole dispatch if atomics can order
            # threadgroups.
            th.tgs.sync_taint = True
            if self.has_sync:
                self.sync_taint = True
        th.pt = True

    def do_call(self, fr, callee, argregs, d):
        cf = self.get_cfunc(callee)
        th = fr.th
        nf = Frame(cf, th, fr)
        R, S = fr.R, fr.S
        for p, a in zip(cf.params, argregs):
            nf.R[p] = R[a]
            nf.S[p] = S[a]
        nf.ret_dst = d
        th.frame = nf
        return CALL

    def do_ret(self, fr, r):
        th = fr.th
        if fr.allocas:
            for a in fr.allocas:
                self.free_alloca(a)
        # a region of this frame that lasts until the return: another path returns another value
        pt = th.pt
        if th.pstack:
            for e in th.pstack:
                if e[0] is fr:
                    self.region_end(fr, e)
            th.pstack = [e for e in th.pstack if e[0] is not fr]
            th.pt = bool(th.pstack)
        caller = fr.caller
        if caller is None:
            th.exited = True
            th.frame = None
            return EXIT
        if fr.ret_dst >= 0 and r is not None:
            caller.R[fr.ret_dst] = fr.R[r]
            s = fr.S[r]
            caller.S[fr.ret_dst] = taint_shadow(s) if pt else s
        th.frame = caller
        return RET

    # =================================================================== may-write taint
    # A purely dynamic taint misses memory that a store on the untaken arm of a tainted branch
    # would have written, and memory a store through a tainted address left alone (Russo and
    # Sabelfeld, CSF 2010). Both get their may-write set tainted: the exact bytes when the
    # address does not depend on the region or on unknown data, otherwise the whole allocation
    # the pointer is based on, otherwise every writable allocation.
    def taint_region(self, fr, cb):
        """Entry of the region a tainted branch at the end of `cb` controls."""
        mw = cb.mw if cb.mw is not None else cb.fn.comp.region_writes(cb)
        if mw:
            self.taint_writes(fr, mw)

    def region_end(self, fr, e):
        """Pstack entry `e` of frame `fr` ends. If other threads ran meanwhile (the thread
        yielded inside the region), they may have overwritten the set with exact data while the
        untaken writes would come later: taint it again (the registers it uses did not change,
        the region does not define them)."""
        if e[3] != self.total_steps:
            self.taint_region(fr, e[2])

    def taint_line_writes(self, fr, line):
        """A write at `line` through a tainted address."""
        roots = self.mw_line_roots.get(line, False)
        if roots is False:
            cb = self.line_blk.get(line)
            roots = cb.fn.comp.line_roots(cb, line) if cb is not None else None
            self.mw_line_roots[line] = roots
        self.taint_writes(fr, ((None, roots, None),))

    def taint_writes(self, fr, descs):
        """Taint the bytes the writes `descs` ((exact, roots, n), see FnCompiler.write_desc)
        may write in frame `fr`."""
        if self.mw_fallback == "saturated":
            return
        R, S = fr.R, fr.S
        spans = {}          # Alloc -> [(lo, hi)] offsets inside it
        whole = {}          # Alloc -> None (ordered set)
        for ex, roots, n in descs:
            if ex is not None:
                chain, r = ex
                if chain:
                    p, sp = self._scratch_eval(fr, chain, r)
                else:
                    p, sp = R[r], S[r]
                a = self.lookup(p)
                if not sp and self.is_raw_gpu_address(a, p):
                    q = self.translate_gpu_address(p)
                    sp = q is None          # unresolved: the target is unknown
                    if q is not None:
                        p, a = q, self.lookup(q)
                if not sp:
                    if self._writable(a):
                        o = p - a.base
                        lo, hi = max(o, 0), min(o + n, a.size)
                        if lo < hi:
                            spans.setdefault(a, []).append((lo, hi))
                    continue
            if roots is None or any(S[r] for r in roots):
                self._taint_all()
                return
            for r in roots:
                tex = texture.of_handle(self, R[r]) if self.textures else None
                if tex is not None:
                    tex.taint_all(self)         # a texture write: its texels and backing bytes
                    continue
                a = self.lookup(R[r])
                if self._writable(a):
                    whole[a] = None
        for a in whole:
            self._taint_whole(a)
            if self.mw_fallback == "saturated":
                return
        for a, xs in spans.items():
            if a in whole:
                continue
            xs.sort()
            lo, hi = xs[0]
            for x0, x1 in xs[1:]:
                if x0 > hi:
                    self._taint_bytes(a, lo, hi)
                    lo = x0
                hi = max(hi, x1)
            self._taint_bytes(a, lo, hi)

    @staticmethod
    def _scratch_eval(fr, chain, r):
        """Value and shadow of register r after running the pure closures `chain` on an overlay
        of frame fr (the frame itself is not changed)."""
        sf = _Scratch(fr)
        try:
            for f in chain:
                f(sf)
        except Exception:   # noqa: BLE001 - e.g. an unsupported instruction: no exact address
            return 0, 1
        return sf.R[r], sf.S[r]

    @staticmethod
    def _writable(a):
        # constant address space (setBytes, constant buffers) cannot be written
        return a.uid != 0 and a.live and a.size > 0 and a.space != 2 \
            and a.kind not in ("null", "gpuva")

    def _taint_all(self):
        """A write whose target is unknown: every writable allocation."""
        for a in list(self.allocs):
            if self._writable(a):
                self._taint_whole(a)
                if self.mw_fallback == "saturated":
                    return
        self.mw_fallback = "all"

    def _taint_whole(self, a):
        self.res.taint_fallback += 1
        self.mw_bytes += a.size
        if self.mw_bytes > MW_BUDGET:
            self.mw_fallback = "saturated"
            self.res.notes.append(f"may-write taint budget ({MW_BUDGET} bytes) exhausted: later "
                                  f"findings are SUSPECT")
            return
        if self.mw_fallback is None:
            self.mw_fallback = "allocation"
        self._taint_bytes(a, 0, a.size)

    def _taint_bytes(self, a, lo, hi):
        """Taint bytes [lo, hi) of allocation a (offsets inside it), in chunks of at most
        1 MiB (no copy of a large buffer's whole state)."""
        if a.clean:
            _unclean(a)
        if a.sparse is not None:
            self.touch(a.sparse, lo + a.sbase, hi + a.sbase)
        st, bad = a.state, a.bad
        for c0 in range(lo + a.sbase, hi + a.sbase, 1 << 20):
            c1 = min(c0 + (1 << 20), hi + a.sbase)
            seg = st[c0:c1]
            st[c0:c1] = seg.translate(_MW_TAINT)
            if bad and 3 in seg:
                for i in range(c0, c1):
                    b = bad.get(i)
                    if b is not None and not b.taint:
                        bad[i] = b.tainted()

    # =================================================================== memory access
    def lookup(self, p):
        if p <= 0:
            return self.null
        try:
            return self.allocs[p >> PTR_SHIFT]
        except IndexError:
            return self.null

    @staticmethod
    def is_raw_gpu_address(a, p):
        """True if p is a GPU virtual address that maps to no modelled allocation: one of the
        reserved placeholder ranges, or a large value in the null region (which no interpreter
        pointer can reach from a real allocation)."""
        return a.kind == "gpuva" or (a.kind == "null" and RAW_LO <= p < (1 << PTR_SHIFT))

    def translate_gpu_address(self, p):
        """Interpreter address of GPU address p when it lies inside an MTLBuffer recorded in
        this dispatch (`gpu_address` of a binding / resource at record time), else None. Covers
        stored pointers the recorder did not list as fixups (e.g. past its scan window)."""
        for lo, hi, a, start in getattr(self, "ga_table", ()):
            if lo <= p < hi:
                return a.base + (p - lo) - start
        return None

    def report_unresolved(self, fr, p, n, write, line, taint=True):
        """An access through a GPU address the host stored in memory (an argument buffer, a
        setBytes blob) that the recording could not map to a recorded MTLBuffer. Which buffer it
        points into is unknown, so the access is not checked: SUSPECT, the load yields unknown
        (tainted) data and the store is dropped. Into a buffer the recorder saw was not made
        resident (self.nonres): SUSPECT `non-resident`, made DEFINITE by apicheck.promote_residency
        when the address is exact and the recording's residency information complete."""
        for lo, hi, bid in getattr(self, "nonres", ()):
            if lo <= p < hi:
                self.add_finding(
                    "non-resident", SUSPECT, line,
                    f"{'write' if write else 'read'} of {n} bytes at offset {p - lo} of MTLBuffer "
                    f"{bid}, reached through a GPU address, but the buffer was not made resident "
                    f"for this launch (no useResource, useHeap or residency set)", th=fr.th.wit,
                    address=f"buffer {bid}+{p - lo}",
                    details={"buffer": bid, "offset": p - lo, "bytes": n, "exact_address": not taint})
                return
        self.add_finding(
            "unresolved-pointer", SUSPECT, line,
            f"{'write' if write else 'read'} of {n} bytes through GPU address "
            f"0x{p & ((1 << 64) - 1):x}, which the recording does not map to a recorded "
            f"MTLBuffer (a device pointer stored in memory by the host without a pointer "
            f"fixup): not checked", th=fr.th.wit, address="unresolved GPU address",
            details={"address": p & ((1 << 64) - 1), "bytes": n})

    def check_access(self, fr, p, sp, n, align, write, line, elem=None):
        """Slow path for every access: returns (alloc, store_offset, taint) or None if the
        access must be dropped (reported)."""
        th = fr.th
        taint = th.pt
        badp = None
        if sp:
            badp = first_bad(sp)
            if badp is None:
                taint = True
            if write and not th.pt and (badp is None or badp.kind != "gep-oob" or is_tainted(badp)):
                # the address depends on unknown data: another value would write elsewhere
                # (inside a tainted region the region's may-write set covers it); also when it
                # left its allocation, as another value may land inside it (imp_gep_oob)
                self.taint_line_writes(fr, line)
        a = self.lookup(p)
        o = p - a.base
        kind = "oob-write" if write else "oob-read"
        if self.is_raw_gpu_address(a, p):
            q = self.translate_gpu_address(p)
            if q is None:
                self.report_unresolved(fr, p, n, write, line, taint or badp is not None)
                return None
            p, a = q, self.lookup(q)
            o = p - a.base
        if badp is not None and badp.kind != "gep-oob":
            self.report_bad(fr, badp, line, "memory address")
            taint = True
        inb = a.uid != 0 and 0 <= o and o + n <= a.size
        if not inb or not a.live:
            if a.uid == 0 or a.kind == "null":
                msg = f"{'write' if write else 'read'} of {n} bytes through null/invalid " \
                      f"pointer (address 0x{p & ((1 << 64) - 1):x})"
                where, rule = "null", "null-access"
            elif not a.live:
                msg = f"{'write' if write else 'read'} of {n} bytes of dead {a.name} at +{o}"
                where, rule = a.describe(o, n), "dead-object"
            else:
                msg = (f"{'write' if write else 'read'} of {n} bytes at offset {o} of "
                       f"{a.name}, size {a.size}{self._via_binding(a, o)}")
                where, rule = a.describe(o, n), "out-of-bounds"
            tier = self.tier(taint, badp is not None and is_tainted(badp))
            if a.kind == "unbound":
                tier = SUSPECT
            det = {"alloc": a.name, "size": a.size, "offset": o, "bytes": n}
            if not a.live:
                det["dead"] = True
            if badp is not None and badp.kind == "gep-oob":
                det["gep_line"] = badp.line
            if sp and is_approx(sp):
                det["approximate"] = True
                msg += (" (the address depends on an approximate fast-math / transcendental "
                        "result: the GPU may compute a different value)")
            if tier == DEFINITE and a.space == 3 and a.kind == "tg" and 0 <= o:
                msg += self._tg_window_note(a, o)
            self.add_finding(kind, tier, line, msg, th=th.wit, address=where, details=det,
                             rule=rule)
            return None
        if write and a.space == 2 and th.tgs.lin != -1:
            tier = self.tier(taint, badp is not None and is_tainted(badp))
            msg = f"write of {n} bytes to read-only constant memory {a.name} at offset {o}"
            det = {"alloc": a.name, "size": a.size, "offset": o, "bytes": n}
            if badp is not None and badp.kind == "gep-oob":
                det["gep_line"] = badp.line
            if sp and is_approx(sp):
                det["approximate"] = True
                msg += (" (the address depends on an approximate fast-math / transcendental "
                        "result: the GPU may compute a different value)")
            self.add_finding("oob-write", tier, line, msg, th=th.wit, address=a.describe(o, n),
                             details=det, rule="constant-write")
            return None
        if badp is not None and badp.kind == "gep-oob":
            self.add_finding(kind, SUSPECT, line,
                             f"access through a pointer formed by an out-of-bounds inbounds "
                             f"GEP (line {badp.line}); the access itself is in bounds of "
                             f"{a.name}: pointer arithmetic that leaves the object and comes "
                             f"back (p + a - b), undefined in C++ and LLVM IR", th=th.wit,
                             address=a.describe(o, n), details={"gep_line": badp.line},
                             rule="gep-roundtrip")
            taint = True
        if align and (o + a.abase) % align:
            tier = self.tier(taint)
            msg = f"{n}-byte access with align {align} at offset {o + a.abase} of {a.name}"
            det = {"align": align, "offset": o + a.abase}
            if elem and elem < align and (o + a.abase) % elem == 0:
                # Only the IR's alignment claim for the whole vector/aggregate is violated;
                # every element is at its natural alignment. Apple GPUs align vector accesses
                # per element (MEASURED, docs/apple-gpu.md 3.4: a float4 at +4 reads +4..+19),
                # so the intended bytes are accessed. Seen in an MPS convolution-gradient kernel:
                # 8-byte float-pair loads of the rows of a simdgroup-matrix tile whose rows hold an
                # odd number of floats; the MSL spec puts no alignment rule on elements_per_row.
                tier = SUSPECT
                det["element_aligned"] = elem
                msg += (f" (each {elem}-byte element is naturally aligned: UB at the IR level, "
                        f"but Apple GPUs access the intended bytes)")
            self.add_finding("misaligned", tier, line, msg, th=th.wit,
                             address=a.describe(o, n), details=det, rule="misaligned")
        if a.sparse is not None:
            self.touch(a.sparse, o + a.sbase, o + a.sbase + n)
        return a, o + a.sbase, taint

    def state_shadow(self, a, o, n, st, codec, line, fr, ld_taint=False):
        """Shadow of a load of `codec` at store offset o given the byte states."""
        if codec.nleaves == 1 or codec.kind not in ("vec", "agg"):
            return self._leaf_shadow(a, o, n, st, line, fr)
        if codec.kind == "vec":
            # One scalar shadow per element. Clean and Bad elements (all of a simdgroup_matrix
            # fragment: 2 owned elements, 62 undef ones) are decided here, without a call.
            ln = codec.leaves[0][2]         # the elements of a vector have one size
            one = _ONES[ln]
            if not st.translate(None, b"\1\2"):
                # only exact and tainted bytes (generated inputs): what _leaf_shadow gives,
                # an element is 0 when all its bytes are exact, else 1 (tainted)
                if 2 not in st:
                    return 0
                self.read_tainted = True
                if 1 not in st:
                    return (1,) * len(codec.leaves)
                return tuple([0 if st[lo:lo + ln] == one else 1 for lo, _, _ in codec.leaves])
            bad = a.bad
            three = _THREES[ln]
            if not st.translate(None, b"\1\3"):
                # exact and Bad bytes only (a simdgroup_matrix fragment): the same states
                # recur, so which elements are exact and which wholly Bad is decided once
                memo = codec.states
                key = bytes(st)
                cls = memo.get(key, False)
                if cls is False:
                    if len(memo) >= 1024:
                        memo.clear()
                    cls = memo[key] = _bad_runs(st, codec.leaves, ln)
                if cls is not None:
                    runs, los = cls
                    if not los:
                        return 0
                    # each Bad element's own Bad (at its first byte), as in the loop below
                    bs = list(map(bad.get, map(o.__add__, los)))
                    if None not in bs:
                        if len(los) == len(codec.leaves):
                            return tuple(bs)
                        out = [0] * len(codec.leaves)
                        j = 0
                        for s, e in runs:
                            out[s:e] = bs[j:j + e - s]
                            j += e - s
                        return tuple(out)
            out = [0 if (s := st[lo:lo + ln]) == one else
                   b if s == three and (b := bad.get(o + lo)) is not None else
                   self._leaf_shadow(a, o + lo, ln, s, line, fr)
                   for lo, _, _ in codec.leaves]
            return tuple(out) if any(out) else 0
        out = [self._leaf_shadow(a, o + lo, ln, st[lo:lo + ln], line, fr)
               for lo, k, ln in codec.leaves]
        if not any(out):
            return 0
        return self._shape_shadow(codec, out)

    def _shape_shadow(self, codec, flat):
        it = iter(flat)
        L = self.layout

        def rec(t):
            t = L.resolve(t)
            if isinstance(t, (VecType, ArrType)):
                return pack_lanes([rec(t.elem) for _ in range(t.n)])
            if isinstance(t, StructType):
                return pack_lanes([rec(f) for f in t.fields])
            return next(it)
        return rec(codec.t)

    def _leaf_shadow(self, a, o, n, st, line, fr):
        if st == _ONES[n]:
            return 0
        gen = 2 in st          # some bits are generated: the value's level is not exact
        if gen and not self.read_tainted:
            self.read_tainted = True
        if 3 in st:
            # the first poison-like byte's value; its bits are not exact when another byte is
            # generated or holds a tainted Bad (Lean MemSh.load)
            b = None
            bad = a.bad
            for i in range(n):
                if st[i] == 3:
                    x = bad.get(o + i)
                    if b is None:
                        b = x
                    elif x is not b and not gen and x is not None and is_tainted(x):
                        gen = True
            if b is not None:
                # its part need not be this load's bits
                if b.part is not None or (gen and not is_tainted(b)):
                    b = Bad(b.kind, b.line, b.taint, b.msg, b.th, b.addr, b.loc, gen=gen or b.gen)
                return b
        if 4 in st:
            off = o - a.sbase
            if a.ext_in is not None:
                lo, hi = a.ext_in
                what = (f"read of {n} bytes at offset {off} of {a.name}, outside the bound "
                        f"tensor's storage (bytes [{lo}, {hi}) of the {a.size}-byte MTLBuffer): "
                        f"inside the MTLBuffer, so shader validation cannot see it, and the "
                        f"value is whatever the allocator left in the slack")
            else:
                what = (f"read of {n} bytes at offset {off} of {a.name}: bytes copied from "
                        f"outside a tensor's storage")
            return Bad("stale", line, fr.th.pt, what, fr.th.wit, a.describe(off, n), (a, o, n),
                       gen=gen)
        if 0 in st:
            part = None
            if any(st) and 3 not in st:     # partly initialised: uninit, tainted bits
                u = t = 0
                for i, x in enumerate(st):
                    if x == 0:
                        u |= 0xFF << 8 * i
                    elif x == 2:
                        t |= 0xFF << 8 * i
                part = (u, t)
            return Bad("uninit", line, fr.th.pt,
                       f"read of uninitialized {a.name} at offset {o - a.sbase}", fr.th.wit,
                       a.describe(o - a.sbase, n), (a, o, n), part, gen)
        return 1

    def write_state(self, a, o, n, codec, sv):
        """Update byte states for a store of a value with shadow sv (non-zero)."""
        if sv.__class__ is not tuple:
            self._write_leaf_state(a, o, n, sv)
        elif codec.kind == "vec":
            # One shadow per element, and the elements are contiguous: a run of the same
            # shadow (the 62 undef lanes of a simdgroup_matrix fragment) is one update.
            leaves = codec.leaves
            n_ = len(sv)
            i = 0
            while i < n_:
                x = sv[i]
                j = i + 1
                while j < n_ and sv[j] is x:
                    j += 1
                lo = leaves[i][0]
                hi = leaves[j - 1][0] + leaves[j - 1][2]
                self._write_leaf_state(a, o + lo, hi - lo, summarize(x))
                i = j
        else:
            flat = self._flat_shadow(codec, sv)
            for (lo, k, ln), s in zip(codec.leaves, flat):
                self._write_leaf_state(a, o + lo, ln, s)

    def _write_leaf_state(self, a, o, n, s):
        if not s:
            a.state[o:o + n] = _ONES[n]
            if a.bad:
                for i in range(n):
                    a.bad.pop(o + i, None)
            return
        if a.clean:
            _unclean(a)
        if s.__class__ is Bad:
            if s.kind == "uninit" and s.part is not None and n <= 8:
                u, t = s.part
                b_byte = Bad(s.kind, s.line, s.taint, s.msg, s.th, s.addr, s.loc, None, s.gen)
                for i in range(n):
                    mask = 0xFF << (8 * i)
                    if u & mask:
                        a.state[o + i] = 3
                        a.bad[o + i] = b_byte
                    else:
                        a.state[o + i] = 2 if ((t & mask) or s.taint) else 1
                        a.bad.pop(o + i, None)
            else:
                a.state[o:o + n] = bytes([3]) * n
                a.bad.update(dict.fromkeys(range(o, o + n), s))
        else:
            a.state[o:o + n] = bytes([2]) * n
            if a.bad:
                for i in range(n):
                    a.bad.pop(o + i, None)

    def load_slow(self, fr, p, sp, codec, align, line):
        n = codec.size
        r = self.check_access(fr, p, sp, n, align, False, line, _elem_size(codec))
        if r is None:
            return zero_value(self.layout, codec.t), 1
        a, o, taint = r
        v = codec.decode(a.data, o)
        st = a.state[o:o + n]
        sh = 0 if st == _ONES[n] else self.state_shadow(a, o, n, st, codec, line, fr)
        if a.nan and _reads_nan_bits(a.data, o, codec):
            sh = approx_shadow(sh)
        if taint:
            sh = taint_shadow(sh)
        if a.trk_r:
            s = self.rec(a, o, n, False, fr.th, line, taint, sh=sh)
            if s is not None:
                sh = s
        return v, sh

    def store_slow(self, fr, p, sp, codec, v, sv, align, line):
        n = codec.size
        r = self.check_access(fr, p, sp, n, align, True, line, _elem_size(codec))
        if r is None:
            return
        a, o, taint = r
        if taint:
            sv = taint_shadow(sv)
        self.store_value(fr, a, o, n, codec, v, sv, line)
        if a.trk_w:
            self.rec(a, o, n, True, fr.th, line, taint)

    def nan_stored(self, a):
        """An arithmetic NaN was stored into `a` as a float: its loads take the slow path, which
        makes integer loads of its bytes APPROX (fp.arith_nan)."""
        a.nan = True
        a.ifast = False
        for x in a.peers:
            x.nan = True
            x.ifast = False

    def store_value(self, fr, a, o, n, codec, v, sv, line, pack=None):
        if pack is not None:
            pack(a.data, o, v)
        else:
            codec.encode(v, a.data, o)
        if not sv:
            if fp.arith_nan(v):
                self.nan_stored(a)
            if not a.clean:
                a.state[o:o + n] = _ONES[n]
                if a.bad:
                    for i in range(n):
                        a.bad.pop(o + i, None)
            return
        b = first_bad(sv)
        if b is not None and a.space in (1, 2):
            # poison / uninitialised / inactive-lane data written to device memory
            b, dest = self._reportable_bad(a, o, n, codec, sv)
            if b is None:
                # only slack copied to slack (e.g. a vector tail): no tensor sees it; keep the
                # Bad in case the kernel reads it back
                self.write_state(a, o, n, codec, sv)
                return
            self.report_bad(fr, b, line, f"value stored to {a.name}",
                            suspect_note=None if dest != "unknown" else (
                                "; SUSPECT: the destination tensor's extent is unknown, so "
                                "the value may land in allocator slack only"))
            sv = 1
        self.write_state(a, o, n, codec, sv)

    # fast-path factories -------------------------------------------------------------
    def make_load(self, C, ins):
        M = self
        L = self.layout
        ty = L.resolve(ins.ty)
        pr = C.reg(ins.args[0])
        d = C.dst(ins)
        codec = self.codec(ty)
        n = codec.size
        align = ins.extra.get("align") or 1
        am = align - 1 if align & (align - 1) == 0 else None
        if am is None:
            raise Unsupported(f"non power-of-two alignment {align}")
        line = ins.line
        allocs = self.allocs
        ones = _ONES[n]
        unpack = _fast_unpacker(codec)
        if unpack is None:
            def unpack(data, o):
                return codec.decode(data, o)

        def f(fr):
            R, S = fr.R, fr.S
            p = R[pr]
            sp = S[pr]
            try:
                a = allocs[p >> 40]
            except IndexError:
                a = allocs[0]
            o = p - a.base
            if sp or o < 0 or o + n > a.size or (o + a.abase) & am or not a.ifast or p <= 0:
                R[d], S[d] = M.load_slow(fr, p, sp, codec, align, line)
                return
            o += a.sbase
            R[d] = unpack(a.data, o)
            if a.clean:
                S[d] = 0
            else:
                st = a.state[o:o + n]
                S[d] = 0 if st == ones else M.state_shadow(a, o, n, st, codec, line, fr)
            if a.trk_r:
                s = M.rec(a, o, n, False, fr.th, line, fr.th.pt, sh=S[d])
                if s is not None:
                    S[d] = s
            if fr.th.pt:
                S[d] = taint_shadow(S[d])
        if "volatile" not in (ins.flags or ()):
            return f
        inner = f

        def f(fr):
            # volatile loads may poll memory written by other threads (spin-wait detection)
            inner(fr)
            th = fr.th
            if th.spin_off:
                return
            p = fr.R[pr]
            a = M.lookup(p)
            o = p - a.base
            if a.space in (1, 3) and a.live and 0 <= o and o + n <= a.size:
                so = o + a.sbase
                M.note_poll(th, a, so, n, line, p, bytes(a.data[so:so + n]))
                if th.wait is not None:
                    return YIELD
        return f

    def make_store(self, C, ins):
        M = self
        L = self.layout
        vty = L.resolve(ins.args[0].ty)
        vr = C.reg(ins.args[0])
        pr = C.reg(ins.args[1])
        codec = self.codec(vty)
        n = codec.size
        align = ins.extra.get("align") or 1
        am = align - 1
        line = ins.line
        allocs = self.allocs
        ones = _ONES[n]
        pack = _fast_packer(codec)

        def f(fr):
            R, S = fr.R, fr.S
            p = R[pr]
            sp = S[pr]
            try:
                a = allocs[p >> 40]
            except IndexError:
                a = allocs[0]
            o = p - a.base
            th = fr.th
            sv = S[vr]
            if sp or o < 0 or o + n > a.size or (o + a.abase) & am or not a.fast or p <= 0:
                M.store_slow(fr, p, sp, codec, R[vr], taint_shadow(sv) if th.pt else sv,
                             align, line)
                return
            o += a.sbase
            if th.pt:
                sv = taint_shadow(sv)
            if sv:
                M.store_value(fr, a, o, n, codec, R[vr], sv, line, pack)
            else:
                v = R[vr]
                if pack is not None:
                    if pack(a.data, o, v):          # float packers: an arithmetic NaN
                        M.nan_stored(a)
                else:
                    codec.encode(v, a.data, o)
                    if fp.arith_nan(v):
                        M.nan_stored(a)
                if not a.clean:
                    a.state[o:o + n] = ones
                    if a.bad:
                        for i in range(n):
                            a.bad.pop(o + i, None)
            if a.trk_w:
                M.rec(a, o, n, True, th, line, th.pt)
        return f

    # =================================================================== memory intrinsics
    def lifetime(self, fr, p, sz, start, line):
        a = self.lookup(p)
        if a.kind != "alloca":
            return
        o = p - a.base
        if start:
            a.live = a.fast = a.ifast = True
            n = a.size - o if sz >= (1 << 63) else sz
            if 0 <= o and o + n <= a.size:
                a.state[o:o + n] = bytes(n)
                a.clean = False
                if a.bad:
                    for i in range(o, o + n):
                        a.bad.pop(i, None)
        else:
            a.live = a.fast = a.ifast = False

    def memcpy(self, fr, dst, sdst, src, ssrc, n, sn, line):
        if n == 0:
            return
        if n >= (1 << 40):
            self.add_finding("oob-read", self.tier(is_tainted(sn), fr.th.pt), line,
                             f"memcpy of {n} bytes", th=fr.th.wit, rule="out-of-bounds")
            return
        rs = self.check_access(fr, src, comb(ssrc, sn), n, 1, False, line)
        rd = self.check_access(fr, dst, comb(sdst, sn), n, 1, True, line)
        if rs is None and rd is not None:
            # the source was not readable (reported, or an unresolved GPU address): what lands
            # in the destination is unknown
            a2, o2, _t2 = rd
            a2.state[o2:o2 + n] = bytes([2]) * n
            if a2.clean:
                _unclean(a2)
            if a2.bad:
                for i in range(n):
                    a2.bad.pop(o2 + i, None)
            return
        if rs is None or rd is None:
            return
        a1, o1, t1 = rs
        a2, o2, t2 = rd
        a2.data[o2:o2 + n] = a1.data[o1:o1 + n]
        if a1.nan:
            self.nan_stored(a2)
        st = a1.state[o1:o1 + n]
        # taken before the destination's are dropped: memmove ranges may overlap
        bads = {i: a1.bad.get(o1 + i) for i in range(n) if st[i] == 3} if 3 in st else {}
        taint = t1 or t2
        if taint:
            # another address or path may copy other bytes: exact ones become tainted, and
            # uninitialised (0) / stale (4) ones the tainted Bad a load of them gives
            for k in (0, 4):
                if k in st:
                    b = self._leaf_shadow(a1, o1, n, bytes([k]), line, fr).tainted()
                    bads.update((i, b) for i in range(n) if st[i] == k)
            st = st.translate(_COPY_TAINT)
        a2.state[o2:o2 + n] = st
        if a2.clean and st.count(1) != n:
            _unclean(a2)
        if a2.bad:
            for i in range(n):
                a2.bad.pop(o2 + i, None)
        for i, b in bads.items():
            if b is not None:
                a2.bad[o2 + i] = b.tainted() if taint else b
        if a1.trk_r:
            self.rec(a1, o1, n, False, fr.th, line, taint)
        if a2.trk_w:
            self.rec(a2, o2, n, True, fr.th, line, taint)

    def memset(self, fr, dst, sdst, val, sval, n, sn, line):
        if n == 0:
            return
        rd = self.check_access(fr, dst, comb(sdst, sn), n, 1, True, line)
        if rd is None:
            return
        a, o, taint = rd
        a.data[o:o + n] = bytes([val & 0xFF]) * n
        s = comb(sval, 1 if taint else 0)
        b = first_bad(s)
        if b is not None:
            if a.space in (1, 2):
                self.report_bad(fr, b, line, f"memset value for {a.name}")
            a.state[o:o + n] = bytes([2]) * n
            if a.clean:
                _unclean(a)
        elif s:
            a.state[o:o + n] = bytes([2]) * n
            if a.clean:
                _unclean(a)
        else:
            a.state[o:o + n] = bytes([1]) * n
        if a.bad:
            for i in range(n):
                a.bad.pop(o + i, None)
        if a.trk_w:
            self.rec(a, o, n, True, fr.th, line, taint)

    def atomic_access(self, fr, p, sp, codec, line, upd, store_only=False, sem=None,
                      cmp_sh=None):
        """sem = (memory order, scope, mem_flags, from_llvm) of the operation (None: relaxed).
        cmp_sh: a compare-exchange (upd returns None when it fails), with the shadow of its
        expected value.
        After the call, fr.th.wait is set if the thread is polling an unchanged location
        (the caller then yields)."""
        n = codec.size
        r = self.check_access(fr, p, sp, n, n, upd is not None, line)
        if r is None:
            return zero_value(self.layout, codec.t), 1
        a, o, taint = r
        old = codec.decode(a.data, o)
        st = a.state[o:o + n]
        osh = 0 if st == _ONES[n] else self.state_shadow(a, o, n, st, codec, line, fr)
        kind = "store" if store_only else "load"
        before = bytes(a.data[o:o + n])
        wrote = False
        if upd is not None:
            res = upd(old)
            if res is not None:
                wrote = True
                if not store_only:
                    kind = "rmw"
                nv, ns = res
                if osh and not store_only:
                    # the new value of a read-modify-write (add/min/max/..., cmpxchg's
                    # decision) depends on the old one: carry its taint / badness along,
                    # otherwise e.g. a tile counter claimed from an unknown (generated) value
                    # turns "clean" after the first fetch_add
                    ns = comb(ns, osh)
                if taint or fr.th.pt:
                    ns = taint_shadow(ns)
                self.store_value(fr, a, o, n, codec, nv, ns, line)
        th = fr.th
        sched = False
        if a.space != 0:
            self.sync_atomic(th, a, o, kind, sem or RELAXED)
            if kind != "store":
                self.aread = True
            if kind != "store" and not th.spin_off and a.data[o:o + n] == before:
                self.note_poll(th, a, o, n, line, p, before)
            sched = self._schedule_dependent(th, a, o, kind)
        if a.trk_w or a.trk_r:
            # A failed compare-exchange only read (a read races in every schedule, so this
            # loses nothing that is sure). Whether one succeeds depends on the old and expected
            # values: if either is not exactly known, the write may not happen on the GPU.
            dep = cmp_sh is not None and wrote and bool(osh or cmp_sh)
            self.rec(a, o, n, wrote, th, line, taint or th.pt or dep, atomic=True)
        if taint or sched:
            osh = taint_shadow(osh)
        return old, osh

    def _schedule_dependent(self, th, a, o, kind):
        """Is the value an atomic operation on shared memory returns one of several the hardware
        could return (another thread's interleaving)? Then it is tainted like unknown data, so
        that findings depending on it stay SUSPECT. RMW / exchange / compare-exchange: always
        (which thread gets which old value is the schedule's choice, also for the first thread
        to arrive). Load: when another thread wrote the location atomically and that write is
        not ordered before the load by a threadgroup barrier (another threadgroup, or the same
        barrier interval). Not covered: a load that precedes, in the interpreter's order, a
        write that another schedule could put before it."""
        tgs = th.tgs
        key = (tgs.lin, a.uid, o) if a.space == 3 else (id(a.data), o)
        w = self.awr.get(key)
        dep = kind == "rmw"
        if kind == "load" and w is not None:
            if len(w[0]) > 1 or tgs.lin not in w[0]:
                dep = True
            else:
                ep, tids = w[1]
                dep = ep == tgs.epoch and any(t != th.tidx for t in tids)
        if kind != "load":
            if w is None:
                w = self.awr[key] = [set(), (tgs.epoch, ())]
            if len(w[0]) < 2:
                w[0].add(tgs.lin)
            ep, tids = w[1]
            if ep != tgs.epoch or w[2:] != [tgs.lin]:
                tids = ()
            if th.tidx not in tids and len(tids) < 2:
                tids = tids + (th.tidx,)
            w[1] = (tgs.epoch, tids)
            del w[2:]
            w.append(tgs.lin)
        return dep

    # =================================================================== happens-before
    def _own_clock(self, th, lv):
        tgs = th.tgs
        e = tgs.mepoch.get(1, 0) if lv == 0 else tgs.epoch
        return {tgs.lin: (e, {th.tidx: th.clk})}

    def _thread_clocks(self, th):
        if th.vc is None:
            th.vc = [{}, {}]
            th.pacq = [{}, {}]
            th.fvc = [None, None]

    def sync_atomic(self, th, a, o, kind, sem):
        """Clock bookkeeping of one atomic operation (kind: load | store | rmw)."""
        order, scope, flags, llvm = sem
        self.has_sync = True
        self._thread_clocks(th)
        key = ("tg", th.tgs.lin, a.uid, o) if a.space == 3 else ("d", id(a.data), o)
        ent = self.sync.get(key)
        strong = scope in (2, 3) and (flags & 1) and not llvm
        if kind != "store" and ent is not None:
            acq = order in _ORD_ACQ
            if not acq and ent[2] is not None and ent[2] != th.tgs.lin:
                th.rf_relaxed = True
            for lv in (0, 1):
                L = ent[lv]
                if not L:
                    continue
                if acq and (lv == 1 or strong):
                    th.vc[lv] = _vc_join(th.vc[lv], L)
                else:
                    th.pacq[lv] = _vc_join(th.pacq[lv], L)
        if kind == "load":
            return
        if ent is None:
            ent = self.sync[key] = [{}, {}, None]
        rel = order in _ORD_REL
        for lv in (0, 1):
            if rel and (lv == 1 or strong):
                R = _vc_join(th.vc[lv], self._own_clock(th, lv))
            else:
                R = th.fvc[lv]          # release fence earlier in this thread, or None
            if kind == "store":
                ent[lv] = R or {}
            elif R:
                ent[lv] = _vc_join(ent[lv], R)
        ent[2] = th.tgs.lin
        if rel:
            th.clk += 1

    def sync_fence(self, th, flags, order, scope, llvm=False):
        """atomic_thread_fence / LLVM fence."""
        self.has_sync = True
        self._thread_clocks(th)
        if scope == 1 and not llvm:
            # thread_scope_threadgroup: no order across threadgroups at any level (MEASURED:
            # message passing with seq_cst threadgroup-scope fences on both sides was weak in
            # 49,346 of 163,840 trials, like no fence at all; docs/apple-gpu.md 2)
            return
        strong = scope in (2, 3) and (flags & 1) and not llvm
        rel = order in _ORD_REL
        for lv in (0, 1):
            if lv == 0 and not strong:
                continue
            if order in _ORD_ACQ and th.pacq[lv]:
                th.vc[lv] = _vc_join(th.vc[lv], th.pacq[lv])
            if rel:
                th.fvc[lv] = _vc_join(th.vc[lv], self._own_clock(th, lv))
        if rel:
            th.clk += 1

    def barrier_sync(self, ths, flags):
        """Clock join of the threads released together by a threadgroup barrier (called after
        the epoch counters advanced). A threadgroup barrier is not a device-scope fence: it
        does not turn relaxed atomics into release / acquire (MEASURED: message passing with
        a relaxed flag and threadgroup_barrier(mem_device) on both sides was weak in 3,338 of
        163,840 trials; docs/apple-gpu.md 2)."""
        dev = flags & 1
        for th in ths:
            self._thread_clocks(th)
        for lv in ((0, 1) if dev else (1,)):
            J = {}
            for th in ths:
                if th.vc[lv]:
                    J = _vc_join(J, th.vc[lv])
            if J:
                for th in ths:
                    th.vc[lv] = J

    def hb_level(self, r, th):
        """0 if the recorded access r happens-before th's current access at level S,
        1 if only at level M, None if unordered."""
        vc = th.vc
        if not vc:
            return None
        rth = r[0]
        lin = rth.tgs.lin
        if _vc_covers(vc[0], lin, r[2], rth.tidx, r[10]):
            return 0
        if _vc_covers(vc[1], lin, r[1], rth.tidx, r[10]):
            return 1
        return None

    def note_add32(self, th, p, line):
        """C10: a 32-bit atomic add on the high word right after one on the low word of the
        same 8-byte slot is PyTorch's two-word int64 atomic-add emulation. When two threads do
        it on the same slot the 64-bit update is not atomic as a whole."""
        last = th.last_add
        th.last_add = (p, line)
        if last is None or last[0] != p - 4:
            return
        a = self.lookup(p)
        o = p - a.base - 4
        if (o + a.abase) % 8 or a.space != 1:
            return
        key = (id(a.data), o + a.sbase)
        seen = self.emu64.setdefault(key, [])
        if th.wit in seen:
            return
        seen.append(th.wit)
        if len(seen) == 2:
            self.add_finding(
                "atomic64-emulation", SUSPECT, line,
                f"threads {seen[0]} and {seen[1]} both add to the 64-bit value at "
                f"{a.describe(o, 8)} with two separate 32-bit atomic adds (low word, then high "
                f"word plus carry: PyTorch c10::metal AtomicType<long>): the final sum is "
                f"correct, but the 64-bit update is not atomic, so any concurrent read of the "
                f"value can see a torn (half-updated) result",
                th=th.wit, other=seen[0], address=a.describe(o, 8),
                details={"low_line": last[1]})

    # =================================================================== spin-waits
    def note_poll(self, th, a, o, n, line, p, val):
        """A read (atomic, coherent or volatile) that saw the location unchanged. After
        SPIN_READS identical reads at the same instruction the thread is treated as spinning:
        it yields (th.wait = ('spin', ...)) so that the scheduler can run the threads or
        threadgroups that may change the location."""
        sp = th.spin
        if sp is not None and sp[0] == line and sp[1] == p and sp[2] == val:
            sp[3] += 1
            if sp[3] >= SPIN_READS:
                sp[3] = 0
                th.wait = ("spin", a, o, n, val, line)
        else:
            th.spin = [line, p, val, 1]

    # =================================================================== race detection
    def rec(self, a, o, n, write, th, line, taint, atomic=False, sh=None):
        """Record an access at store offset o (n bytes) for race detection. sh: the shadow of
        the value a plain load read (None for other accesses). If the load races with another
        thread's write, returns the shadow to give the loaded value instead (_race)."""
        acc = a.acc
        if acc is None:
            return None
        w = o >> 2
        b = o & 3
        if b + n <= 4:
            # one word (nearly every access); its first access has nothing to compare with
            ent = acc.get(w)
            if ent is None:
                tgs = th.tgs
                acc[w] = [[th, tgs.epoch, tgs.mepoch.get(a.space, 0), ((1 << n) - 1) << b,
                           write, atomic, line, taint, tgs.sg_phase[th.sg],
                           bytes(a.data[o - b:o - b + 4]) if write else None, th.clk]]
                return None
            return self._rec_word(a, ent, w, ((1 << n) - 1) << b, write, th, line, taint,
                                  atomic, sh)
        racy = None
        for w in range(o >> 2, ((o + n - 1) >> 2) + 1):
            lo = o if o > w * 4 else w * 4
            hi = o + n if o + n < w * 4 + 4 else w * 4 + 4
            ent = acc.get(w)
            if ent is None:
                ent = acc[w] = []
            r = self._rec_word(a, ent, w, ((1 << (hi - lo)) - 1) << (lo - w * 4), write, th,
                               line, taint, atomic, sh)
            if racy is None:
                racy = r
        return racy

    def _rec_word(self, a, ent, w, mask, write, th, line, taint, atomic, sh):
        """rec on word w (`mask`: the bytes accessed) with its record list `ent`: compare
        with the other threads' records, then update this thread's record or add one."""
        tgs = th.tgs
        epoch = tgs.epoch
        mep = tgs.mepoch.get(a.space, 0)
        phase = tgs.sg_phase[th.sg]
        snap = bytes(a.data[w * 4:w * 4 + 4]) if write else None
        racy = mine = None
        for r in ent:
            if r[0] is th:
                if r[4] == write and r[5] == atomic:
                    mine = r
                continue
            if not (r[3] & mask) or not (write or r[4]) or (atomic and r[5]):
                continue
            b = self._conflict(a, w, r, th, epoch, mep, mask, write, atomic, line, taint,
                               phase, snap, sh)
            if b is not None and racy is None:
                racy = b
        # a record of an earlier barrier interval (or earlier release clock / SIMD phase) with
        # bytes this access does not cover stays: other threads may be ordered with it
        if mine is not None and (not (mine[3] & ~mask) or (
                mine[1] == epoch and mine[10] == th.clk and mine[8] == phase)):
            if mine[1] == epoch:
                old = mine[3] & ~mask
                if write and old:
                    # this thread's own last value of the bytes it wrote before, not what
                    # another thread wrote over them since (flush_ww, _same_value)
                    snap = bytes(mine[9][i] if old >> i & 1 else snap[i] for i in range(len(snap)))
                mine[3] |= mask
            else:
                mine[1], mine[2], mine[3] = epoch, mep, mask
            mine[6], mine[7], mine[8], mine[9] = line, taint or mine[7], phase, snap
            mine[10] = th.clk
        elif len(ent) < self.opt.max_records_per_word or not ent:
            ent.append([th, epoch, mep, mask, write, atomic, line, taint, phase, snap, th.clk])
        return racy

    def _conflict(self, a, w, r, th, epoch, mep, mask, write, atomic, line, taint, phase,
                  snap, sh=None):
        rth = r[0]
        tier_t = taint or r[7]
        if rth.tgs is th.tgs:
            if a.space == 3 and r[1] == epoch:
                th.tgs.raced.add((a.uid, w))
            if r[1] != epoch:
                hb_m = self.hb_level(r, th) if (self.has_sync and a.space == 1) else None
                if self.opt.strict_memflags and r[2] == mep and hb_m != 0:
                    self._race(SUSPECT, "{what}: separated by a barrier whose mem_flags do not "
                                        "cover {name}", a, w, r, th, write, atomic, line)
                return
            # Write/write with different values: decided at the end of the epoch, where
            # every writer's *last* value is known (flush_ww: when they are the same, the
            # result does not depend on the interleaving, as per-location coherence orders
            # each thread's own writes)
            ww = write and r[4] and not atomic and not r[5]
            hb = self.hb_level(r, th) if (self.has_sync and a.space == 1) else None
            if hb is not None:
                if hb and ww:
                    self._defer_ww(a, w, r, th, line, SUSPECT, _HB_WEAK, {"hb": "weak"})
                else:
                    self._hb_maybe(hb, a, w, r, th, write, atomic, line)
                return
            if _same_value(r, mask, write, atomic, snap):
                self._race(SUSPECT, "{what} on {name}, same threadgroup" + self._same_msg(),
                           a, w, r, th, write, atomic, line, self._same_extra())
                return
            if rth.sg == th.sg:
                if r[8] != phase and th.tgs.sg_ordered(th.sg, r[8], phase, rth, th):
                    return          # separated by a collective both lanes took part in
                msg = self._same_sg_msg(line, r[6])
                if ww:
                    self._defer_ww(a, w, r, th, line, SUSPECT, msg)
                else:
                    self._race(SUSPECT, msg, a, w, r, th, write, atomic, line)
                return
            if self._flag_set(r, write, atomic, line):
                self._race(SUSPECT, "{what} on {name}, same threadgroup (benign test-and-set: "
                                    "every store writes the same constant)", a, w, r, th,
                           write, atomic, line, {"benign": True})
                return
            msg = "data race on {name}: {what}, same threadgroup, no barrier in between"
            if th.tgs.sync_taint and not tier_t:
                tier_t = True
                msg += _SYNC_TAINT_NOTE
            if ww:
                self._defer_ww(a, w, r, th, line, self.tier(tier_t), msg)
                return
            return self._race(self.tier(tier_t), msg, a, w, r, th, write, atomic, line, sh=sh)
        # different threadgroups (device memory only)
        hb = self.hb_level(r, th) if self.has_sync else None
        if hb is not None:
            self._hb_maybe(hb, a, w, r, th, write, atomic, line)
            return
        if _same_value(r, mask, write, atomic, snap):
            self._race(SUSPECT, "{what} by different threadgroups on {name}" + self._same_msg(),
                       a, w, r, th, write, atomic, line, self._same_extra())
            return
        if self._flag_set(r, write, atomic, line):
            self._race(SUSPECT, "{what} by different threadgroups on {name} (benign "
                                "test-and-set: every store writes the same constant)", a, w, r,
                       th, write, atomic, line, {"benign": True})
            return
        msg = ("data race on {name}: {what} by different threadgroups (no synchronisation "
               "across threadgroups)")
        if self.sync_taint and not tier_t:
            tier_t = True
            msg += _SYNC_TAINT_NOTE
        if th.rf_relaxed or rth.rf_relaxed:
            msg += ("; the threadgroups communicate only through relaxed atomics (no "
                    "release/acquire order, no fence), which does not order the plain "
                    "accesses: weak message-passing outcomes measured on Apple M4 (20-31%)")
            return self._race(self.tier(tier_t), msg, a, w, r, th, write, atomic, line,
                              {"relaxed_only": True}, sh)
        return self._race(self.tier(tier_t), msg, a, w, r, th, write, atomic, line, sh=sh)

    def _defer_ww(self, a, w, r, th, line, tier, msg, extra=None):
        """A write/write race of one threadgroup on word w, for flush_ww at the end of the
        epoch: one per word and line, the first pair (a DEFINITE one replaces a SUSPECT)."""
        tgs = th.tgs
        p = tgs.pending_ww.get((a.uid, w))
        if p is None:
            p = tgs.pending_ww[(a.uid, w)] = (a, w, tgs.epoch, {})
        old = p[3].get(line)
        if old is not None and (old["tier"] == DEFINITE or tier == SUSPECT):
            return
        off = w * 4 - a.sbase
        p[3][line] = dict(tier=tier, line=line, rule="race-threadgroup",
                          msg=msg.format(what=_race_what(r, True, False, line), name=a.name),
                          th=th.wit, other=r[0].wit, address=a.describe(off),
                          details={"other_line": r[6], "word_offset": off,
                                   "access_kind": "WAW" if r[4] else "WAR", **(extra or {})})

    def _same_msg(self):
        """Writes of identical bytes are benign only if no value of the run may depend on
        the schedule: an atomic that returned a value (a load or read-modify-write on shared
        memory) may return another one in another schedule, also when the interpreter did not
        taint it (_schedule_dependent: a load before a write that another schedule could put
        first), and the writes then store different values."""
        return _SAME_AREAD if self.aread else " (benign same-value writes)"

    def _same_extra(self):
        return None if self.aread else {"benign": True}

    def _flag_set(self, r, write, atomic, line):
        """The read of a test-and-set against its store (compile._flag_reads), either order."""
        fl = self.flag_reads
        if not fl:
            return False
        if not write and not atomic:
            return fl.get(line) == r[6] and r[4]
        return write and not r[4] and not r[5] and fl.get(r[6]) == line

    def _race(self, tier, msg, a, w, r, th, write, atomic, line, extra=None, sh=None):
        """add_finding for th's access at `line` racing with the recorded access r on word w.
        `msg` is a template with {what} and {name}, filled in only when the finding is new or
        upgraded: on race-heavy kernels nearly every call is a repeat that only counts.
        sh: the shadow of the value a plain load at `line` read. A DEFINITE race of such a read
        is deferred like an uninitialised read: it is SUSPECT now and returns the loaded value's
        new shadow, a Bad 'race' that makes it DEFINITE once the value reaches an observable
        use (report_bad: a store to device memory, an address, a branch, a divisor). A read
        whose value is discarded cannot change any output (PyTorch's in-place FFT: surplus
        threads clamped to row 0 read it while its owner writes it, their stores gated off).
        The read that comes first in the interpreter's order (the write's conflict) stays
        DEFINITE: its value was used before the race was known. The value read is the
        schedule's choice, so findings that depend on it are SUSPECT, as for atomics
        (_schedule_dependent)."""
        if not (extra and extra.get("benign")):
            self._unbenign(line)
        if sh is not None and tier == DEFINITE and first_bad(sh) is None:
            f = self.findings.get(("race", self.kernel_name, line))
            if f is not None and f.tier == DEFINITE:
                self._repeat("race", tier, line)        # counts it
            else:
                self._race(SUSPECT, msg + _UNUSED_READ_NOTE, a, w, r, th, write, atomic, line,
                           dict(extra or {}, unused_read=True))
            b = Bad("race", line, False, "", th.wit, None,
                    (msg, a, w, tuple(r), th, write, atomic, line, extra))
            return _racy_shadow(sh, b)
        if self._repeat("race", tier, line):
            return None
        off = w * 4 - a.sbase
        extra = extra or {}
        rule = ("race-relaxed-flag" if extra.get("relaxed_only") else
                "race-threadgroup" if r[0].tgs is th.tgs else "race-device")
        access_kind = "WAW" if (r[4] and write) else ("RAW" if r[4] else "WAR")
        self.add_finding("race", tier, line,
                         msg.format(what=_race_what(r, write, atomic, line), name=a.name),
                         th=th.wit, other=r[0].wit, address=a.describe(off),
                         details={"other_line": r[6], "word_offset": off,
                                  "access_kind": access_kind, **extra}, rule=rule)
        return None

    def _hb_maybe(self, hb, a, w, r, th, write, atomic, line):
        """A conflicting pair ordered by atomics/fences: nothing at level S, SUSPECT at M."""
        if hb == 0:
            return
        self._race(SUSPECT, _HB_WEAK, a, w, r, th, write, atomic, line, {"hb": "weak"})

    def divergent_lines(self, l1, l2):
        """True if the instructions at IR lines l1 and l2 lie in blocks of one function
        neither of which reaches the other without a back edge: different arms of a branch
        (lean SimdOrder.arms_both_orders); otherwise ordered under lock-step (before_ordered)."""
        b1, b2 = self.line_blk.get(l1), self.line_blk.get(l2)
        if b1 is None or b2 is None or b1.fn is not b2.fn or b1 is b2:
            return False
        fn = b1.fn
        return b2.label not in fn.reach(b1.label) and b1.label not in fn.reach(b2.label)

    def _same_sg_msg(self, line, other_line):
        return same_sg_msg(self.divergent_lines(line, other_line))

    # =================================================================== execution
    def run_thread(self, th):
        fr = th.frame
        if fr is None:
            return
        blk = fr.blk
        code = blk.code
        dsts = blk.dsts
        i = fr.ip
        start = i
        pt = th.pt
        steps = 0
        limit = self._step_room(th)
        if self.next_check - self.total_steps < limit:
            limit = self.next_check - self.total_steps
        while True:
            # th.pt changes only at block ends, calls and returns: one loop for each value
            if pt:
                while True:
                    r = code[i](fr)
                    dd = dsts[i]
                    if dd >= 0:
                        fr.S[dd] = taint_shadow(fr.S[dd])
                    i += 1
                    if r is not None:
                        break
            else:
                while True:
                    r = code[i](fr)
                    i += 1
                    if r is not None:
                        break
            steps += i - start
            if r.__class__ is CBlock:
                if steps > limit:
                    th.steps += steps
                    self.total_steps += steps
                    steps = 0
                    limit = self._step_room(th)
                    if limit < 0:
                        if th.spin_budget is not None and th.steps < self.max_steps:
                            raise _SpinStuck(th)
                        self._nonterminating(th, r)
                        return
                    if self.total_steps >= self.next_check:
                        self._tick()
                    if self.next_check - self.total_steps < limit:
                        limit = self.next_check - self.total_steps
                fr.blk = r
                code = r.code
                dsts = r.dsts
                i = start = 0
                pt = th.pt
                if pt:
                    ps = th.pstack
                    while ps and ps[-1][0] is fr and ps[-1][1] is r:
                        self.region_end(fr, ps.pop())
                    if not ps:
                        th.pt = pt = False
                continue
            if r is CALL:
                fr.ip = i
                fr = th.frame
                code = fr.blk.code
                dsts = fr.blk.dsts
                i = start = 0
                continue
            if r is RET:
                fr = th.frame
                code = fr.blk.code
                dsts = fr.blk.dsts
                i = start = fr.ip
                pt = th.pt
                continue
            if r is YIELD:
                fr.ip = i
                break
            if r is EXIT:
                th.exited = True
                th.frame = None
                break
            raise StopDispatch(f"bad signal {r!r}")
        th.steps += steps
        self.total_steps += steps
        mts = self.opt.max_total_steps
        if mts is not None and self.total_steps > mts:
            raise StopDispatch(f"global step budget {mts} exhausted")
        if self.total_steps >= self.next_check:
            self._tick()

    def _step_room(self, th):
        """Steps th may still run before its step budget (max_steps, or the spin budget of
        _finish_stuck) is exceeded; negative once it is."""
        room = self.max_steps - th.steps
        if th.spin_budget is not None and th.spin_budget - th.steps < room:
            room = th.spin_budget - th.steps
        return room

    def _tick(self):
        """Every TIME_CHECK_STEPS interpreted instructions (run_thread): stop the run when the
        time limit has passed, also in the middle of a threadgroup (Machine.run)."""
        self.next_check = self.total_steps + TIME_CHECK_STEPS
        if self._over_time():
            raise _TimeCut()

    def _over_time(self):
        tl = self.opt.time_limit
        return bool(tl) and time.time() - self.t0 > tl

    def _nonterminating(self, th, blk):
        from .loops import prove_cycle
        cyc = prove_cycle(self, th, blk)
        if cyc is not None:
            self.add_finding("infinite-loop", DEFINITE, blk.first_line,
                             f"the thread never terminates: its registers repeat every "
                             f"{cyc['steps']} instructions ({cyc['period']} blocks, lines "
                             f"{', '.join(map(str, cyc['lines'][:8]))}) and the loop reads only "
                             f"memory that nothing writes while it runs", th=th.wit,
                             details=cyc, rule="infinite-loop")
        else:
            self.add_finding("nonterminating", SUSPECT, blk.first_line,
                             f"thread exceeded {self.max_steps} interpreted instructions (possible "
                             f"infinite loop; budget max_steps_per_thread)", th=th.wit)
        raise _NonTerm()

    # =================================================================== threadgroups
    def tg_list(self, tg_sample):
        """The threadgroups to run (`sampling.tg_list`); the adaptive sampling's state in
        tg_extra."""
        out, self.tg_extra = sampling.tg_list(self.d, self.opt, self.seed, tg_sample)
        return out

    def builtin_value(self, name, th, tsz, ptype):
        T, tpg, G = self.dims
        tg, lid = th.tg, th.lid
        nthreads = tsz[0] * tsz[1] * tsz[2]
        nm = name[4:] if name.startswith("air.") else name
        v3 = {
            "thread_position_in_grid": tuple(tg[k] * T[k] + lid[k] for k in range(3)),
            "thread_position_in_threadgroup": lid,
            "threadgroup_position_in_grid": tg,
            "threads_per_threadgroup": tsz,
            "dispatch_threads_per_threadgroup": T,
            "threadgroups_per_grid": tpg,
            "threads_per_grid": G,
            "grid_origin": (0, 0, 0),
            "grid_size": G,
        }.get(nm)
        if v3 is None:
            sc = {
                "thread_index_in_threadgroup": th.tidx,
                "thread_index_in_simdgroup": th.lane,
                "simdgroup_index_in_threadgroup": th.sg,
                "simdgroups_per_threadgroup": (nthreads + SIMD - 1) // SIMD,
                "dispatch_simdgroups_per_threadgroup": (T[0] * T[1] * T[2] + SIMD - 1) // SIMD,
                "threads_per_simdgroup": SIMD,
                "thread_execution_width": SIMD,
                "thread_index_in_quadgroup": th.tidx % 4,
                "quadgroup_index_in_threadgroup": th.tidx // 4,
                "quadgroups_per_threadgroup": (nthreads + 3) // 4,
                "dispatch_quadgroups_per_threadgroup": (T[0] * T[1] * T[2] + 3) // 4,
            }.get(nm)
            if sc is None:
                raise StopDispatch(f"unsupported builtin {name}")
            v3 = (sc, 0, 0)
        t = self.layout.resolve(ptype)
        if isinstance(t, IntType):
            return v3[0] & ((1 << t.bits) - 1)
        if isinstance(t, VecType):
            et = self.layout.resolve(t.elem)
            m = (1 << et.bits) - 1
            return tuple(v3[k] & m for k in range(t.n))
        raise StopDispatch(f"builtin {name} with parameter type {t}")

    def run_static_inits(self):
        for name in self.module.static_inits or []:
            fn = self.module.functions.get(name)
            if fn is None or fn.is_decl:
                continue
            cf = self.get_cfunc(name)
            tgs = TGState((0, 0, 0), -1, 1)
            th = Thread(0, (0, 0, 0), (0, 0, 0), tgs)
            th.frame = Frame(cf, th, None)
            self.run_thread(th)
            if not th.exited:
                raise StopDispatch(f"static initializer {name} did not finish")

    def run(self, tg_sample):
        with _gc_gen0(GC_GEN0):
            self._run(tg_sample)

    def _run(self, tg_sample):
        d = self.d
        kcf = self.get_cfunc(d.kernel)
        kfn = self.module.functions[d.kernel]
        T = tuple((list(d.threads_per_threadgroup) + [1, 1, 1])[:3])
        G = tuple((list(d.threads_per_grid()) + [1, 1, 1])[:3])
        parked = []
        tpg = tuple((list(d.threadgroups_per_grid()) + [1, 1, 1])[:3])
        self.dims = (T, tpg, G)
        if 0 in T or 0 in G:
            self.res.notes.append("the launch has no threads (a grid or threadgroup size of 0): "
                                  "nothing runs")
            return

        def run_one(tgc):
            if d.dispatch_kind == "threads":
                tsz = tuple(max(0, min(T[k], G[k] - tgc[k] * T[k])) for k in range(3))
            else:
                tsz = T
            n = tsz[0] * tsz[1] * tsz[2]
            if n == 0:
                return
            self.res.threadgroups_run.append(tgc)
            lin = tgc[0] + tpg[0] * (tgc[1] + tpg[1] * tgc[2])
            tgs = TGState(tgc, lin, (n + SIMD - 1) // SIMD)
            # fresh threadgroup memory
            for uid, size, name in self.tg_globals + self.tg_params:
                a = Alloc(uid, size, 3, name, "tg")
                a.trk_r = a.trk_w = self.opt.races
                a.acc = {}
                self.allocs[uid] = a
            tgs.tg_allocs = [self.allocs[u] for u, _, _ in self.tg_globals + self.tg_params]
            threads = []
            for t in range(n):
                lid = (t % tsz[0], (t // tsz[0]) % tsz[1], t // (tsz[0] * tsz[1]))
                th = Thread(t, lid, tgc, tgs)
                fr = Frame(kcf, th, None)
                for ka_idx, pv in self.arg_values.items():
                    reg = kcf.params[ka_idx]
                    if pv[0] == "builtin":
                        fr.R[reg] = self.builtin_value(pv[1], th, tsz, kfn.params[ka_idx].ty)
                        fr.S[reg] = 0
                    else:
                        fr.R[reg], fr.S[reg] = pv
                th.frame = fr
                threads.append(th)
            tgs.threads = threads
            if not self.run_tg(tgs, threads):
                parked.append(tgs)
            if parked:
                self._resume_parked(parked)

        if self.opt.time_limit:
            self.next_check = self.total_steps + TIME_CHECK_STEPS
        try:
            for tgc in self.tg_list(tg_sample):
                if self._over_time():
                    self.res.notes.append("time limit reached; remaining threadgroups skipped")
                    self.tg_extra = None
                    break
                run_one(tgc)
            self._run_extra(parked, run_one)
            if parked:
                self._resume_parked(parked)
                for tgs in parked:
                    self._finish_stuck(tgs)
        except _TimeCut:
            cut = self._cut(parked)
            self.res.notes.append(f"time limit reached inside threadgroup {cut}, which ran in "
                                  f"part; remaining threadgroups skipped")
        except _NonTerm:
            self._cut(parked)       # the note: run_dispatch
            raise

    def _cut(self, parked):
        """The time limit ran out, or a thread exceeded its step budget, inside a threadgroup.
        Neither it nor a parked threadgroup ran whole: they leave threadgroups_run (coverage
        counts the launch as cut by the time or step limit, diffexec and the hazard checker
        see an incomplete run); res.cut_threadgroup keeps the cut one for the multi-fill
        re-runs. Its findings so far stand: each is reported when it happens, and the checks
        a threadgroup's end decides (write/write races, uninitialised threadgroup reads) are
        not made. Returns the cut threadgroup."""
        cut = self.cur_tgs.coord if self.cur_tgs is not None else None
        part = {cut} | {tgs.coord for tgs in parked}
        self.res.threadgroups_run = [c for c in self.res.threadgroups_run if c not in part]
        self.res.cut_threadgroup = cut
        return cut

    def _run_extra(self, parked, run_one):
        """Adaptive sampling: more seeded random threadgroups while the time budget allows."""
        if self.tg_extra is None:
            return
        rng, (X, Y, Z), done = self.tg_extra
        spent = time.time() - self.t0
        budget = min(self.opt.tg_extra_time, self.opt.tg_extra_factor * spent)
        t1 = time.time()
        total = X * Y * Z
        added = 0
        while added < self.opt.max_extra_threadgroups and len(done) < total \
                and time.time() - t1 < budget:
            if self._over_time():
                break
            c = (rng.randrange(X), rng.randrange(Y), rng.randrange(Z))
            if c in done:
                continue
            done.add(c)
            added += 1
            run_one(c)
        if added:
            self.res.notes.append(f"adaptive sampling: {added} extra random threadgroups")

    # ------------------------------------------------------------- spin-waits / parking
    # A thread that keeps polling an unchanged location yields with wait = ('spin', ...).
    # When no thread of its threadgroup can change the location, the threadgroup is parked
    # and the following threadgroups run; a parked threadgroup resumes as soon as one of its
    # polled locations changes. If the location was changed by a threadgroup launched after
    # it, the kernel relies on the two threadgroups being co-resident: Apple GPUs give no
    # forward-progress guarantee across threadgroups (docs/apple-gpu.md 1.3, MEASURED: early
    # threadgroups spinning on the last one gave up / hung) -> SUSPECT 'occupancy-hang' (C8).
    @staticmethod
    def _spin_changed(th):
        w = th.wait
        a, o, n, val = w[1], w[2], w[3], w[4]
        return bytes(a.data[o:o + n]) != val

    def _restore_tg(self, tgs):
        for a in tgs.tg_allocs:
            self.allocs[a.uid] = a

    def _resume_parked(self, parked):
        progress = True
        while progress:
            progress = False
            for tgs in list(parked):
                woken = [th for th in tgs.threads if not th.exited and th.wait is not None
                         and th.wait[0] == "spin" and self._spin_changed(th)]
                if not woken:
                    continue
                for th in woken:
                    w = th.wait
                    a = w[1]
                    key = ("tg", tgs.lin, a.uid, w[2]) if a.space == 3 else ("d", id(a.data), w[2])
                    ent = self.sync.get(key)
                    if ent is not None and ent[2] is not None and ent[2] < tgs.lin:
                        continue        # released by an earlier threadgroup: launch order is fine
                    self.add_finding(
                        "occupancy-hang", SUSPECT, w[5],
                        f"threadgroup {tgs.coord} spin-waits on {w[1].describe(w[2] - w[1].sbase, w[3])} "
                        f"until a threadgroup launched after it writes it: Apple GPUs give no "
                        f"forward-progress guarantee across threadgroups beyond co-residency, so "
                        f"this hangs (or times out) when the grid does not fit on the GPU at once "
                        f"(MEASURED on M4: early threadgroups waiting for the last one never saw "
                        f"its write)", th=th.wit, details={"spin_line": w[5]})
                parked.remove(tgs)
                progress = True
                self._restore_tg(tgs)
                if not self.run_tg(tgs, tgs.threads, ready=woken):
                    parked.append(tgs)

    def _finish_stuck(self, tgs):
        """Nothing left in the dispatch can change what the threadgroup polls: let the spinning
        threads go on for SPIN_BUDGET more steps (a polling loop that is not a wait finishes),
        then give up on the threadgroup."""
        self._restore_tg(tgs)
        spinners = [th for th in tgs.threads if not th.exited and th.wait is not None
                    and th.wait[0] == "spin"]
        info = {id(th): th.wait for th in spinners}
        for th in spinners:
            th.spin_off = True
            th.spin_budget = th.steps + SPIN_BUDGET
            th.wait = None
        try:
            self.run_tg(tgs, tgs.threads, ready=spinners)
        except _SpinStuck as e:
            w = info.get(id(e.th)) or next(iter(info.values()))
            a = w[1]
            if a.space == 3:
                why = ("no other thread of the threadgroup can change it (they wait at a barrier "
                       "or have exited): deadlock")
            else:
                sampled = len(self.res.threadgroups_run) < self._tg_total()
                why = ("no thread of this dispatch writes it (the host, another dispatch, or a "
                       "threadgroup that was not sampled must)" if sampled else
                       "no thread of this dispatch writes it (the host or another dispatch must)")
            self.add_finding("nonterminating", SUSPECT, w[5],
                             f"threadgroup {tgs.coord} spin-waits on "
                             f"{a.describe(w[2] - a.sbase, w[3])}: {why}", th=e.th.wit,
                             details={"spin_line": w[5]})
            self.flush_ww(tgs)

    def _tg_total(self):
        tpg = (list(self.d.threadgroups_per_grid()) + [1, 1, 1])[:3]
        return tpg[0] * tpg[1] * tpg[2]

    def run_tg(self, tgs, threads, ready=None):
        """Run a threadgroup until it finishes (True) or every live thread is blocked on a
        spin-wait that only another threadgroup can release (False: parked)."""
        from .intrinsics import fire_collective
        ready = list(threads) if ready is None else list(ready)
        self.cur_tgs = tgs
        while True:
            for th in ready:
                if not th.exited:
                    self.run_thread(th)
            ready = []
            waiting = [th for th in threads if not th.exited and th.wait is not None]
            if not waiting:
                live = [th for th in threads if not th.exited]
                if live:
                    raise StopDispatch("scheduler: live threads neither waiting nor exited")
                self.flush_ww(tgs)
                self.finalize_uninit(tgs)
                return True
            spinning = [th for th in waiting if th.wait[0] == "spin"]
            if spinning:
                woken = [th for th in spinning if self._spin_changed(th)]
                if woken:
                    for th in woken:
                        th.wait = None
                    ready = woken
                    continue
                waiting = [th for th in waiting if th.wait[0] != "spin"]
            # 1. SIMD-group collectives / simdgroup barriers
            coll = [th for th in waiting if th.wait[0] not in ("bar", "tgcoll")]
            if coll:
                by_sg = {}
                for th in coll:
                    by_sg.setdefault(th.sg, []).append(th)
                for sg, ths in sorted(by_sg.items()):
                    best = min(ths, key=lambda t: t.wait[2])
                    key = best.wait[1]
                    lanes_ = sorted((t for t in ths if t.wait[1] == key), key=lambda t: t.lane)
                    fire_collective(self, tgs, lanes_)
                    tgs.next_phase(sg, lanes_)
                    for t in lanes_:
                        t.wait = None
                    ready.extend(lanes_)
                continue
            # 1b. threadgroup-scope tensor operations (sem/tensorops.py): the threads at the
            # first such site run it; the run checks that its whole scope is there
            coll = [th for th in waiting if th.wait[0] == "tgcoll"]
            if coll:
                key = min(coll, key=lambda t: t.wait[2]).wait[1]
                ths = sorted((t for t in coll if t.wait[1] == key), key=lambda t: t.tidx)
                fire_collective(self, tgs, ths)
                for sg in {t.sg for t in ths}:
                    tgs.next_phase(sg, [t for t in ths if t.sg == sg])
                for t in ths:
                    t.wait = None
                ready = ths
                continue
            if spinning:
                # every other live thread waits at a barrier (or none is left): nothing in this
                # threadgroup can change the polled locations
                if any(self._spin_changed(th) for th in spinning):
                    continue
                return False
            # 2. threadgroup barrier
            keys = {}
            for th in waiting:
                keys.setdefault(th.wait[1], []).append(th)
            if len(keys) > 1:
                groups = sorted(keys.values(), key=lambda g: g[0].wait[2])
                g0, g1 = groups[0], groups[1]
                t0, t1 = g0[0], g1[0]
                tainted = any(t.wait[3] for t in waiting)
                self.add_finding(
                    "barrier-divergence", self.tier(tainted), t1.wait[4],
                    f"threads of threadgroup {tgs.coord} wait at different barriers: "
                    f"{len(g0)} thread(s) at line {t0.wait[4]}, {len(g1)} thread(s) at line "
                    f"{t1.wait[4]}" + (f" (+{len(groups) - 2} more)" if len(groups) > 2 else ""),
                    th=t1.wit, other=t0.wit,
                    details={"lines": sorted({g[0].wait[4] for g in groups})},
                    rule="barrier-divergence")
            if self.opt.exit_before_barrier:
                gone = [th for th in threads if th.exited]
                if gone:
                    w0 = waiting[0]
                    self.add_finding(
                        "barrier-divergence", SUSPECT, w0.wait[4],
                        f"{len(gone)} thread(s) of threadgroup {tgs.coord} returned before the "
                        f"threadgroup barrier at line {w0.wait[4]} that {len(waiting)} other "
                        f"thread(s) execute: UB per the Metal spec; completes on Apple GPUs "
                        f"(exited threads do not block a barrier there)",
                        th=w0.wit, other=gone[0].wit,
                        details={"exited": len(gone), "waiting": len(waiting),
                                 "exit_before_barrier": True})
            flags = waiting[0].wait[5]
            self.flush_ww(tgs)
            tgs.epoch += 1
            tgs.sync_taint = False
            for runs in tgs.sg_fired:
                runs.clear()
            if flags & 1:
                tgs.mepoch[1] = tgs.mepoch.get(1, 0) + 1
            if flags & 2:
                tgs.mepoch[3] = tgs.mepoch.get(3, 0) + 1
            if flags & 4:
                tgs.tex_reads.clear()
                tgs.tex_writes.clear()
                tgs.tex_samples.clear()
            if not self.opt.strict_memflags:
                for a in tgs.tg_allocs:
                    if a.acc:
                        a.acc = {}
            if self.has_sync:
                fl = flags
                for th in waiting:
                    fl &= th.wait[5]
                self.barrier_sync(waiting, fl)
            for th in waiting:
                th.wait = None
            ready = waiting

    def flush_ww(self, tgs):
        """Classify deferred write/write races of the epoch that is ending (_defer_ww)."""
        for a, w, epoch, kws in tgs.pending_ww.values():
            ent = (a.acc or {}).get(w) or []
            # benign when the writers' last values agree byte by byte (a byte one writer
            # does not write does not matter: BenignRaces.flush_sound)
            last, n, same = {}, 0, True
            for r in ent:
                if r[4] and not r[5] and r[1] == epoch and r[0].tgs is tgs and r[9] is not None:
                    n += 1
                    for i in range(4):
                        if r[3] >> i & 1 and last.setdefault(i, r[9][i]) != r[9][i]:
                            same = False
            same = same and n > 1
            full = len(ent) >= self.opt.max_records_per_word
            for kw in kws.values():
                if same and (full or self.aread):
                    # the full record list may have dropped a writer whose last value differs;
                    # values may depend on the schedule (_same_msg)
                    self.add_finding("race", SUSPECT, kw["line"],
                                     kw["msg"] + (_WW_FULL if full else _SAME_AREAD),
                                     th=kw["th"], other=kw["other"], address=kw["address"],
                                     details=kw["details"], rule=kw["rule"])
                elif same:
                    self.add_finding("race", SUSPECT, kw["line"],
                                     kw["msg"].replace("data race on", "write/write overlap on")
                                     + " (benign: every writer's last value is identical)",
                                     th=kw["th"], other=kw["other"], address=kw["address"],
                                     details=dict(kw["details"], benign=True))
                else:
                    self.add_finding("race", kw["tier"], kw["line"], kw["msg"], th=kw["th"],
                                     other=kw["other"], address=kw["address"],
                                     details=kw["details"], rule=kw["rule"])
        tgs.pending_ww = {}

    def finalize_uninit(self, tgs):
        tgs.finalizing = True
        for fr, b, line, use, note in tgs.pending_uninit:
            a, o, n = b.loc
            if any((a.uid, w) in tgs.raced for w in range(o >> 2, ((o + n - 1) >> 2) + 1)):
                continue
            self.report_bad(fr, b, line, use, note)
        tgs.pending_uninit = []

    # =================================================================== results
    def collect(self):
        res = self.res
        res.findings = [self.findings[k] for k in self.order]
        for idx, (a, b, wflag) in self.buffer_views.items():
            if a.sparse is not None:
                continue            # sparse: its contents are not copied out (see Sparse)
            start = self.view_start.get(idx, a.sbase)
            res.buffers_out[idx] = bytes(a.data[start:start + b.length])
        for bid, a in getattr(self, "resource_allocs", {}).items():
            res.resources_out[bid] = bytes(a.data)
        res.steps = self.total_steps
        return res




def _bad_runs(st, leaves, ln):
    """Vector load byte states `st` of exact (1) and Bad (3) bytes only: the elements that are
    wholly Bad as (runs of their indices (start, end), their offsets), or None when an
    element mixes the two states (Machine.state_shadow)."""
    one, three = _ONES[ln], _THREES[ln]
    runs, los = [], []
    for i, (lo, _, _) in enumerate(leaves):
        s = st[lo:lo + ln]
        if s == one:
            continue
        if s != three:
            return None
        if runs and runs[-1][1] == i:
            runs[-1] = (runs[-1][0], i + 1)
        else:
            runs.append((i, i + 1))
        los.append(lo)
    return tuple(runs), tuple(los)


def _uses_atomics(m):
    for fn in m.functions.values():
        if fn.is_decl:
            if fn.name.startswith(("air.atomic.", "air.load.system_coherent",
                                   "air.store.system_coherent", "air.load.device_coherent",
                                   "air.store.device_coherent")):
                return True
            continue
        for b in fn.blocks:
            for ins in b.instrs:
                if ins.op in ("atomicrmw", "cmpxchg", "fence"):
                    return True
    return False


# extent sources that hold for every byte the dispatch reads: a read-only input of an aten op
# ("torch-input"), an array passed to a custom kernel ("kernel-arg", airlean/record/reader.py), a
# range the program declared (airlean.client.extent: "annotation", reported as oob-annotated)
EXACT_EXTENTS = ("torch-input", "kernel-arg", "annotation")


def _storage_extent(bs):
    """(input extent, any extent, source) of the tensor storage held by one MTLBuffer, from the
    `extent` of its bindings in a dispatch (union over bindings; None when unknown)."""
    ext_in = ext_any = src = None
    for b in bs:
        e = getattr(b, "extent", None)
        if not e:
            continue
        lo, hi = int(e[0]), int(e[1])
        if lo < 0 or hi < lo:
            continue
        ext_any = (lo, hi) if ext_any is None else (min(lo, ext_any[0]), max(hi, ext_any[1]))
        if b.extent_src in EXACT_EXTENTS:
            ext_in = (lo, hi) if ext_in is None else (min(lo, ext_in[0]), max(hi, ext_in[1]))
            src = src if src == "annotation" else b.extent_src     # the weaker claim names it
        elif src is None:
            src = b.extent_src
    return ext_in, ext_any, src


RESOURCE_MAX = 256 << 20     # pointer-target buffers larger than this are not modelled

_NUMERIC_NARROW = re.compile(r"(?:atomic_)?(float|half|bfloat|bool|u?char|u?short|u?int|u?int(8|16|32)_t|"
                             r"packed_\w+)\d*")


def _int_or_none(x):
    try:
        return int(x)
    except (TypeError, ValueError):
        return None


_BYTES = re.compile(r"(u?char|u?int8_t|void|)")
_INT64 = re.compile(r"(?:atomic_)?(u?long|u?int64_t|size_t|ptrdiff_t|u?intptr_t)\d*")


NARROW_STRUCT = "<struct of numbers narrower than a pointer>"


def holder_type(layout, type_name, pty):
    """The pointer-fixup holder type of a buffer argument whose (resolved) parameter type is
    `pty`: its metadata `type_name`, or NARROW_STRUCT when it points to a struct or array whose
    every scalar is a number narrower than 8 bytes, not all single bytes (PyTorch's
    `CatInputParams`: int32 sizes and strides), which cannot hold a pointer whatever its name."""
    t = pty.pointee if isinstance(pty, PtrType) else None
    if t is None:
        return type_name
    try:
        c = Codec(layout, t)
    except Exception:  # noqa: BLE001 - an unknown layout keeps the name's rule
        return type_name
    if (c.kind == "agg" and c.leaves and all(k != "ptr" and n < 8 for _o, k, n in c.leaves)
            and any(n > 1 for _o, _k, n in c.leaves)):     # not a byte array (an argument buffer)
        return NARROW_STRUCT
    return type_name


def _pointer_holder(type_name):
    """How a recorded pointer inside a binding / setBytes argument of this element type is
    applied: None (floats, halves, bools, integers of 2 or 4 bytes, their vectors and
    NARROW_STRUCT cannot hold a pointer: an 8-byte pattern there that looks like a device
    address is data), "taint" (byte buffers and unknown types: may be an argument buffer or
    plain data), "raw" (8-byte integers: the kernel reads the number the host stored, so it stays
    the GPU address, which `ga_table` follows when it is used as one) or "exact" (pointers, other
    structs)."""
    tn = (type_name or "").strip()
    if tn == NARROW_STRUCT:
        return None
    if _BYTES.fullmatch(tn):
        return "taint"
    if _INT64.fullmatch(tn):
        return "raw"
    if _NUMERIC_NARROW.fullmatch(tn):
        return None
    return "exact"


def applied_fixups(fixups, holder_types: dict) -> list:
    """(fixup, how) for each recorded pointer fixup the interpreter applies (_pointer_holder of
    the element type of the binding or setBytes argument holding it; holder_types: buffer
    location index -> type name). The others are data that only looks like a GPU address."""
    out = []
    for f in fixups or ():
        how = _pointer_holder(holder_types.get(_int_or_none(f.get("index"))))
        if how:
            out.append((f, how))
    return out


def _elem_size(codec):
    """Natural alignment of the scalar elements of a loaded/stored type (its largest leaf;
    a pointer counts as 8 bytes)."""
    leaves = codec.leaves
    if not leaves:
        return codec.size
    return max(ln for _lo, _k, ln in leaves)


def _deref_size(attrs):
    for a in attrs or ():
        if isinstance(a, str) and a.startswith("dereferenceable(") and a.endswith(")"):
            try:
                return int(a[len("dereferenceable("):-1])
            except ValueError:
                return None
    return None


class _NonTerm(Exception):
    pass


class _TimeCut(Exception):
    """The time limit ran out in the middle of a threadgroup (Machine._tick)."""


class _Reproduced(Exception):
    """A multi-fill re-run saw every DEFINITE it looks for (Machine.wanted)."""


class _SpinStuck(Exception):
    def __init__(self, th):
        super().__init__("spin budget exhausted")
        self.th = th


# --------------------------------------------------------------------------- fast codecs

def _fast_unpacker(codec):
    k = codec.kind
    t = codec.t
    from .layout import bf16_from_bits, f16_from_bits, f32_from_bits
    if k == "int":
        if t.bits == 1:
            def u(data, o):
                return data[o] & 1
            return u
        fmt = {1: "<B", 2: "<H", 4: "<I", 8: "<Q"}.get(codec.size)
        if fmt is None:
            return None
        s = struct.Struct(fmt)
        uf = s.unpack_from
        m = (1 << t.bits) - 1
        if t.bits == codec.size * 8:
            return lambda data, o: uf(data, o)[0]
        return lambda data, o: uf(data, o)[0] & m
    if k == "ptr":
        uf = struct.Struct("<Q").unpack_from
        return lambda data, o: uf(data, o)[0]
    if k == "float":
        uf = struct.Struct("<f").unpack_from
        ui = struct.Struct("<I").unpack_from

        def u(data, o):
            v = uf(data, o)[0]
            if v != v:
                return f32_from_bits(ui(data, o)[0])
            return v
        return u
    if k == "half":
        uf = struct.Struct("<e").unpack_from
        ui = struct.Struct("<H").unpack_from

        def u(data, o):
            v = uf(data, o)[0]
            if v != v:
                return f16_from_bits(ui(data, o)[0])
            return v
        return u
    if k == "bfloat":
        ui = struct.Struct("<H").unpack_from
        return lambda data, o: bf16_from_bits(ui(data, o)[0])
    if k == "vec":
        et = codec.layout.resolve(t.elem)
        if isinstance(et, FloatType) and et.kind in ("float", "half"):
            ch = "f" if et.kind == "float" else "e"
            s = struct.Struct(f"<{t.n}{ch}")
            uf = s.unpack_from

            def u(data, o):
                v = uf(data, o)
                x = sum(v)
                if x != x:      # NaN (or inf-inf) present: exact slow path
                    return codec.decode(data, o)
                return v
            return u
        if isinstance(et, IntType) and et.bits in (8, 16, 32, 64):
            ch = {8: "B", 16: "H", 32: "I", 64: "Q"}[et.bits]
            uf = struct.Struct(f"<{t.n}{ch}").unpack_from
            return lambda data, o: uf(data, o)
    return None


# the canonical NaNs the interpreter stores for an arithmetic NaN (float, half, bfloat; either sign)
_NAN_BYTES = (b"\x00\x00\xc0\x7f", b"\x00\x00\xc0\xff", b"\x00\x7e", b"\x00\xfe", b"\xc0\x7f", b"\xc0\xff")


def _reads_nan_bits(data, o, codec):
    """A non-float leaf of a load at o overlaps the bytes of a canonical NaN."""
    for lo, k, ln in codec.leaves:
        if k in fp.ROUND:
            continue
        s, e = o + lo, o + lo + ln
        w0 = max(s - 3, 0)
        w = bytes(data[w0:e + 3])
        for pat in _NAN_BYTES:
            i = w.find(pat)
            while i >= 0:
                if w0 + i < e and w0 + i + len(pat) > s:
                    return True
                i = w.find(pat, i + 1)
    return False


def _fast_packer(codec):
    k = codec.kind
    t = codec.t
    if k == "int":
        if t.bits == 1:
            def p(data, o, v):
                data[o] = v & 1
            return p
        fmt = {1: "<B", 2: "<H", 4: "<I", 8: "<Q"}.get(codec.size)
        if fmt is None or t.bits != codec.size * 8:
            return None
        pk = struct.Struct(fmt).pack_into
        return pk
    if k == "ptr":
        pk = struct.Struct("<Q").pack_into
        M64 = (1 << 64) - 1
        return lambda data, o, v: pk(data, o, v & M64)
    if k == "float":
        pk = struct.Struct("<f").pack_into
        pi = struct.Struct("<I").pack_into

        def p(data, o, v):
            if v != v:
                pi(data, o, f32_bits(v))
                return v.__class__ is float         # an arithmetic NaN (fp.arith_nan)
            pk(data, o, v)
        return p
    if k == "half":
        pk = struct.Struct("<e").pack_into
        pi = struct.Struct("<H").pack_into

        def p(data, o, v):
            if v != v:
                pi(data, o, f16_bits(v))
                return v.__class__ is float
            pk(data, o, v)
        return p
    if k == "vec":
        et = codec.layout.resolve(t.elem)
        if isinstance(et, FloatType) and et.kind in ("float", "half"):
            pk = struct.Struct(f"<{t.n}{'f' if et.kind == 'float' else 'e'}").pack_into

            def p(data, o, v):
                x = sum(v)
                if x != x:
                    codec.encode(v, data, o)
                    return fp.arith_nan(v)
                pk(data, o, *v)
            return p
        if isinstance(et, IntType) and et.bits in (8, 16, 32, 64):
            ch = {8: "B", 16: "H", 32: "I", 64: "Q"}[et.bits]
            pk = struct.Struct(f"<{t.n}{ch}").pack_into
            return lambda data, o, v: pk(data, o, *v)
    return None


# =========================================================================== entry point

def run_dispatch(module, d, *, tg_sample="auto", max_steps_per_thread=2_000_000, seed=0,
                 options=None):
    opt = options or SemOptions()
    res, generated = _run_once(module, d, tg_sample, max_steps_per_thread, seed, opt)
    if opt.fills and generated and res.definite():
        _multi_fill(module, d, res, max_steps_per_thread, seed, opt)
    return res


def _run_once(module, d, tg_sample, max_steps, seed, opt, fill=None, wanted=None):
    M = Machine(module, d, opt, seed, max_steps)
    M.fill, M.wanted = fill, wanted
    t0 = time.time()
    try:
        M.setup()
        M.run_static_inits()
        M.run(tg_sample)
    except _SetupTime as e:
        M.res.notes.append(e.reason)
    except StopDispatch as e:
        M.res.unsupported = e.reason
    except _NonTerm:
        M.res.notes.append("dispatch stopped after a nonterminating thread")
    except _Reproduced:
        pass
    except Unsupported as e:
        M.res.unsupported = str(e)
    res = M.collect() if hasattr(M, "buffer_views") else M.res
    if not hasattr(M, "buffer_views"):
        res.findings = [M.findings[k] for k in M.order]
        res.steps = M.total_steps
    res.elapsed = time.time() - t0
    # a run that never read a tainted byte cannot depend on the generated ones
    return res, M.generated and M.read_tainted


def _py_gen_fill(data, tn, es, rng):
    """Generated values, one Python random call per element (`es`: integer element size)."""
    n = len(data)
    if tn.startswith("float"):
        cnt = n // 4
        vals = [fp.r32(rng.uniform(-1.0, 1.0)) for _ in range(cnt)]
        struct.pack_into(f"<{cnt}f", data, 0, *vals)
    elif tn.startswith("half"):
        cnt = n // 2
        vals = [fp.r16(rng.uniform(-1.0, 1.0)) for _ in range(cnt)]
        struct.pack_into(f"<{cnt}e", data, 0, *vals)
    elif tn.startswith("bfloat"):
        cnt = n // 2
        for i in range(cnt):
            b = f32_bits(fp.rbf16(rng.uniform(-1.0, 1.0))) >> 16
            data[2 * i:2 * i + 2] = b.to_bytes(2, "little")
    elif tn == "bool":
        for i in range(n):
            data[i] = rng.randint(0, 1)
    else:
        for i in range(0, n - es + 1, es):
            data[i:i + es] = rng.randint(0, 7).to_bytes(es, "little")




def _racy_shadow(sh, b):
    """The shadow of a value read by a racing load (Machine._race): the Bad `b`, tainted where
    the value already was (sh, which holds no Bad)."""
    if not sh:
        return b
    bt = b.tainted()
    if sh.__class__ is tuple:
        return tuple(bt if x else b for x in sh)
    return bt


def _race_what(r, write, atomic, line):
    """The two accesses of a race: this one (at `line`) and the recorded one r."""
    return (f"{'write' if write else 'read'}{' (atomic)' if atomic else ''} at line {line} vs "
            f"{'write' if r[4] else 'read'}{' (atomic)' if r[5] else ''} at line {r[6]}")


def _same_value(r, mask, write, atomic, snap):
    """Two plain writes of identical bytes (e.g. clamped indices that make surplus threads
    rewrite the last element) cannot change the result under any interleaving: benign."""
    if not (write and r[4] and not atomic and not r[5]) or snap is None or r[9] is None:
        return False
    m = r[3] & mask
    if m == 15:
        return snap == r[9]
    return all((m >> i) & 1 == 0 or snap[i] == r[9][i] for i in range(4))


_NP_CHUNK = 1 << 18      # elements per numpy step of _np_gen_fill (bounds its memory)


def _np_gen_fill(data, tn, es, rng):
    """_py_gen_fill for a large region, computed with numpy from the same Mersenne Twister
    stream: the same bytes, and `rng` is left in the same state. CPython's random() takes two
    32-bit words (a >> 5, b >> 6); randint(0, m - 1) takes the top bits of one word and
    rejects values >= m (_randbelow)."""
    import numpy as np
    ver, st, gauss = rng.getstate()
    mt = np.random.MT19937()
    mt.state = {"bit_generator": "MT19937",
                "state": {"key": np.array(st[:-1], np.uint32), "pos": st[-1]}}
    n = len(data)
    if tn.startswith("float"):
        es, kind = 4, "float"
    elif tn.startswith("half"):
        es, kind = 2, "half"
    elif tn.startswith("bfloat"):
        es, kind = 2, "bfloat"
    elif tn == "bool":
        es, kind = 1, "bool"
    else:
        kind = "int"
    cnt = n // es
    for i in range(0, cnt, _NP_CHUNK):
        m = min(_NP_CHUNK, cnt - i)
        if kind in ("bool", "int"):
            v = _np_randbelow(mt, m, 2 if kind == "bool" else 8).astype(f"<u{es}")
        else:
            w = mt.random_raw(2 * m)
            x = ((w[0::2] >> 5) * 67108864.0 + (w[1::2] >> 6)) * (1.0 / 9007199254740992.0)
            x = -1.0 + 2.0 * x                       # rng.uniform(-1.0, 1.0), exact
            if kind == "float":
                v = x.astype("<f4")
            elif kind == "half":
                v = x.astype("<f2")
            else:
                # bfloat: round to nearest even from binary64 (fp.rbf16; no denormals here)
                b = x.view("<u8")
                b = b + ((1 << 44) - 1) + ((b >> 45) & 1)
                b &= np.uint64(0xFFFF_E000_0000_0000)   # sign, exponent, 7 fraction bits
                v = (b.view("<f8").astype("<f4").view("<u4") >> 16).astype("<u2")
        data[i * es:(i + m) * es] = v.tobytes()
    s = mt.state["state"]
    rng.setstate((ver, tuple(s["key"].tolist()) + (s["pos"],), gauss))


def _np_randbelow(mt, cnt, m):
    """`cnt` results of Python's rng.randrange(m) from the MT19937 stream `mt`. Each round draws
    only as many words as values are still missing, so no word after the last one used is
    drawn."""
    import numpy as np
    k = m.bit_length()
    out = []
    while cnt > 0:
        v = mt.random_raw(cnt) >> (32 - k)
        v = v[v < m]
        out.append(v)
        cnt -= len(v)
    return np.concatenate(out)


def _fill_unit(fill, type_name, size):
    """One element of the fill pattern `fill` ("zero", "ones" or "max") for an element of
    `type_name` (`size` bytes when the type is not a float or bool)."""
    if fill == "zero":
        return b"\0"
    if fill == "ones":
        return b"\xff"                       # -1 / all bits for integers, NaN for floats
    if type_name.startswith("float"):
        return struct.pack("<I", 0x7F7FFFFF)  # largest finite float
    if type_name.startswith("half"):
        return struct.pack("<H", 0x7BFF)      # 65504
    if type_name.startswith("bfloat"):
        return struct.pack("<H", 0x7F7F)
    if type_name == "bool":
        return b"\x01"
    return ((1 << (8 * size - 1)) - 1).to_bytes(size, "little")   # largest signed integer


def _multi_fill(module, d, res, max_steps, seed, opt, run_once=None):
    """The multi-fill net, `leanstageb.multi_fill`, with the interpreter's run."""
    from airlean.lean.stageb import multi_fill
    multi_fill(module, d, res, max_steps, seed, opt, run_once=run_once or _run_once)
