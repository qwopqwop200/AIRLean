"""Runtime state shared by the compiler (compile.py) and scheduler (machine.py).

Shadow values
-------------
Every register has a value R[i] and a shadow S[i]:
  0          clean (fully determined by host-provided data)
  1          tainted (depends on generated / unknown data)
  Bad(...)   poison / undef / uninitialised / inactive-lane value. Carries its origin
             (kind, IR line) and its own taint bit. The concrete value in R[i] is still
             meaningful (wrapped result, value read from memory ...) so that execution can
             continue after a report.
  2 (APPROX) tainted because the value comes from an approximate operation (fast-math
             division, air.fast_* / transcendental math functions, ...): the interpreter's
             result is an accuracy model, the GPU may compute a different value (C6). Behaves
             exactly like 1; kept distinct only so that reports can say why.
  tuple      per-element shadows of a vector / aggregate (each 0, 1, 2 or Bad)

Memory byte states (Alloc.state bytearray):
  0 uninitialised, 1 initialised, 2 initialised with tainted data,
  3 holds (part of) a Bad value; the Bad is in Alloc.bad[byte_offset]
  4 inside the MTLBuffer but outside the bound tensor's storage (Alloc.ext_in): a load
    there yields a Bad of kind 'stale' (whatever the allocator's slack holds)
"""
from __future__ import annotations

from airlean.engine.runopts import PTR_CENTER, PTR_SHIFT  # noqa: F401 (re-exported)
from airlean.lean.findtext import ZERO_NOTE  # noqa: F401 (re-exported)


class Bad:
    """Poison-like shadow. kind is one of:
       'int-overflow' (nsw/nuw/exact/shift/fptoi poison), 'gep-oob' (inbounds GEP left its
       allocation), 'undef' (undef/poison constant), 'uninit' (read of uninitialised
       thread/threadgroup memory), 'inactive' (collective read from an inactive lane),
       'stale' (read of MTLBuffer bytes outside the bound tensor's storage), 'race' (a load
       that races with another thread's write: the race is DEFINITE only once the value
       reaches an observable use, Machine._race; `loc` holds the deferred report).
    Garbage kinds ('uninit', 'inactive', 'stale') are real data the hardware returns, not LLVM
    poison: `freeze` keeps 'inactive', 'stale' and 'race' (see compile._freeze_shadow).
    `part` is None or, for an integer read of partly initialised bytes, (uninit bits, tainted
    bits) of the value: compile.part_shadow drops the Bad when only initialised bits are kept.
    It is exact only in a register written by a load or by an op that updates it
    (compile.FnCompiler._exact_part); everywhere else it is stale and must be ignored.
    `taint` says whether the value being poison-like depends on unknown data or the path (it
    decides the tier of the Bad's own use, report_bad); `gen` says that some of its bits are
    generated or approximate although it is poison-like in every run (a load mixing a stored
    Bad, stale or uninitialised bytes with generated ones; Lean Sh.lvl). is_tainted counts
    both, so a check that the value's bits decide (an oob address, a divisor) is SUSPECT.
    """
    __slots__ = ("kind", "line", "taint", "msg", "th", "addr", "loc", "part", "gen")

    def __init__(self, kind, line, taint, msg="", th=None, addr=None, loc=None, part=None,
                 gen=False):
        self.kind = kind
        self.line = line
        self.taint = taint
        self.msg = msg
        self.th = th          # witness thread (tuple) where the bad value was created
        self.addr = addr      # address description (for uninit)
        self.loc = loc        # (Alloc, store offset, nbytes) for uninit reads; _race args for race
        self.part = part
        self.gen = gen

    def tainted(self):
        if self.taint:
            return self
        return Bad(self.kind, self.line, True, self.msg, self.th, self.addr, self.loc, self.part)

    def __repr__(self):
        return f"Bad({self.kind}@{self.line}{' T' if self.taint else ''}{' G' if self.gen else ''})"


APPROX = 2


def approx_shadow(s):
    """Shadow of the result of an approximate operation with input shadow s."""
    if not s:
        return APPROX
    c = s.__class__
    if c is int:
        return s
    if c is Bad:
        return s.tainted()
    if c is tuple:
        return tuple(approx_shadow(x) for x in s)
    return 1


def is_approx(s) -> bool:
    """True if a (tainted) shadow is tainted only because of approximate operations."""
    if s.__class__ is tuple:
        xs = [x for x in s if x]
        return bool(xs) and all(is_approx(x) for x in xs)
    return s.__class__ is int and s == APPROX


def is_tainted(s) -> bool:
    if not s:
        return False
    if s.__class__ is int or s is True:
        return True
    c = s.__class__
    if c is Bad:
        return s.taint or s.gen
    if c is tuple:
        return any(is_tainted(x) for x in s)
    return bool(s)


def first_bad(s):
    """Return the first Bad in a shadow (scalar or tuple), else None."""
    if not s or s.__class__ is int:
        return None
    c = s.__class__
    if c is Bad:
        return s
    if c is tuple:
        for x in s:
            b = first_bad(x)
            if b is not None:
                return b
    return None


# Kinds whose bits differ between runs: garbage the hardware returns and LLVM undef. A check that
# reads the bits of a value holding one is SUSPECT (Lean `Kind.varies`, `Sh.bitsExact`).
VARYING = ("undef", "uninit", "inactive", "stale", "race")


def comb(a, b):
    """Combine two shadows (non-tuple fast path; tuple shadows are summarised)."""
    if not a:
        return b
    if not b:
        return a
    ca = a.__class__
    cb = b.__class__
    if ca is tuple:
        a = summarize(a)
        ca = a.__class__
        if not a:
            return summarize(b) if b.__class__ is tuple else b
    if cb is tuple:
        b = summarize(b)
        cb = b.__class__
        if not b:
            return a
    if ca is Bad:
        if cb is Bad and b.kind in VARYING and a.kind not in VARYING and not (a.taint or a.gen):
            # b's bits reach the result and differ between runs; a names the result (Lean Sh.join)
            a = Bad(a.kind, a.line, False, a.msg, a.th, a.addr, a.loc, a.part, gen=True)
        return a if (a.taint or not is_tainted(b)) else a.tainted()
    if cb is Bad:
        return b if (b.taint or not is_tainted(a)) else b.tainted()
    return APPROX if (a == APPROX and b == APPROX) else 1


def div_tainted(s, msg) -> bool:
    """Taint of a division fault with operand shadow `s` (`comb` of both; the divisor holds no
    Bad): INT_MIN / -1 is decided by the dividend's bits too, which a VARYING Bad leaves open
    (Lean `Rules.divOverflowTier`)."""
    return is_tainted(s) or ("overflows" in msg and s.__class__ is Bad and s.kind in VARYING)


GARBAGE = ("uninit", "inactive", "stale")


def mul_shadow(x, sx, y, sy):
    """Shadow of the scalar product x * y. Garbage (uninitialised, inactive-lane or stale
    bytes) times a clean exact zero is a zero unless the garbage is inf or NaN: the garbage
    stays a Bad, tainted, so its use is SUSPECT, not DEFINITE (MLX affine_qvm on a vector
    shorter than 32: the lanes past its end multiply weights they never loaded by scale 0)."""
    if not sx:
        if sy.__class__ is Bad and x == 0 and not sy.taint and sy.kind in GARBAGE:
            return Bad(sy.kind, sy.line, True, sy.msg + ZERO_NOTE, sy.th, sy.addr, sy.loc)
        return sy
    if not sy:
        if sx.__class__ is Bad and y == 0 and not sx.taint and sx.kind in GARBAGE:
            return Bad(sx.kind, sx.line, True, sx.msg + ZERO_NOTE, sx.th, sx.addr, sx.loc)
        return sx
    return comb(sx, sy)


def summarize(s):
    """Collapse a tuple shadow into a scalar shadow."""
    if s.__class__ is not tuple:
        return s
    out = 0
    for x in s:
        if x:
            out = comb(out, summarize(x) if x.__class__ is tuple else x)
    return out


def taint_shadow(s):
    """Shadow with the taint bit forced on."""
    if not s or s.__class__ is int:     # fast path: clean, tainted or APPROX scalar
        return 1
    c = s.__class__
    if c is Bad:
        return s.tainted()
    if c is tuple:
        return tuple(taint_shadow(x) for x in s)
    return 1


def lane(s, i):
    if s.__class__ is tuple:
        return s[i]
    return s


def lanes(s, n):
    if s.__class__ is tuple:
        return list(s)
    return [s] * n


def pack_lanes(ls):
    for x in ls:
        if x:
            return tuple(ls)
    return 0


# --------------------------------------------------------------------------- allocations

# Interpreter addresses are (uid << PTR_SHIFT) + PTR_CENTER + offset. Uids 1 .. RAW_UIDS-1 are
# reserved placeholders (kind 'gpuva'): their address range [2^40, 2^48) is where real Apple GPU
# virtual addresses live (MTLBuffer.gpuAddress is ~0x100_0000_0000 on M-series). A GPU address
# that the host stored into a buffer or setBytes blob and that the recording could not map back
# to a recorded MTLBuffer (no pointer fixup) therefore never aliases a modelled allocation: an
# access through it is reported as SUSPECT 'unresolved-pointer', never as a DEFINITE oob.
RAW_UIDS = 256
RAW_LO = 1 << 32          # values in [RAW_LO, RAW_UIDS << PTR_SHIFT) that hit no allocation are
                          # treated as raw GPU addresses (also inside the null region below 2^40)
# A GEP that moves a pointer out of its allocation's window (an offset of 2^39 bytes or more)
# yields WILD (plus any later in-window offset): it hits no allocation, so an access through it
# is reported instead of landing inside the allocation of the next uid.
WILD = -(1 << 63)
# The interpreter's addresses are not the GPU's: ptrtoint of one is tainted, except the bits an
# MTLBuffer base address shares with it (below BUF_ALIGN) and differences and compares that do
# not depend on where the allocations are (compile._addr_exact).
BUF_ALIGN = 16


class Alloc:
    __slots__ = ("uid", "base", "size", "space", "name", "data", "state", "bad", "sbase",
                 "live", "fast", "abase", "clean", "trk_r", "trk_w", "store_id", "kind", "index",
                 "acc", "ext_in", "ext_any", "ext_src", "sparse", "nan",
                 "ifast", "peers")

    def __init__(self, uid, size, space, name, kind, data=None, state=None, sbase=0, abase=0):
        self.uid = uid
        self.base = (uid << PTR_SHIFT) + PTR_CENTER
        self.size = size
        self.space = space        # 0 thread, 1 device, 2 constant, 3 threadgroup
        self.name = name
        self.kind = kind          # 'buffer' | 'bytes' | 'tg' | 'alloca' | 'global' | 'null'
        self.data = data if data is not None else bytearray(size)
        self.state = state if state is not None else bytearray(size)
        self.bad = {}
        self.sbase = sbase        # offset of this view inside the (possibly shared) store
        self.abase = abase        # absolute alignment base (binding offset)
        self.live = True
        self.fast = True          # live and dense: the load / store fast paths may access it
        self.ifast = True         # fast, and the load fast path may access it (not after nan)
        self.sparse = None        # machine.Sparse: pages filled on first access
        self.clean = False        # True if every byte state is 1 (fast path)
        self.trk_r = False        # record reads for race detection
        self.trk_w = False        # record writes for race detection
        self.store_id = uid
        self.index = None         # binding index for buffers
        self.acc = None           # race-detection access map (shared between aliasing views)
        self.ext_in = None        # (lo, hi): bytes holding a read-only input tensor's storage
                                  # (exact); bytes outside it have state 4 ('stale' when read)
        self.ext_any = None       # (lo, hi): storage extent from inputs or op results (where a
                                  # stored value lands inside a tensor)
        self.ext_src = None
        self.nan = False          # holds an arithmetic NaN stored as a float (Machine.nan_stored)
        self.peers = ()           # the other views of the same MTLBuffer: they share clean, nan
                                  # and ifast (machine._unclean, Machine.nan_stored) and bad

    def describe(self, off=None, n=None):
        s = f"{self.name} (size {self.size})"
        if off is not None:
            s += f" +{off}"
            if n is not None:
                s += f" [{n} bytes]"
        return s


class StopDispatch(Exception):
    """Raised to abort the whole dispatch (unsupported construct, global budget...)."""

    def __init__(self, reason):
        super().__init__(reason)
        self.reason = reason


# sentinels returned by instruction closures to the executor
class _Sig:
    __slots__ = ("name",)

    def __init__(self, name):
        self.name = name

    def __repr__(self):
        return self.name


CALL = _Sig("CALL")
RET = _Sig("RET")
YIELD = _Sig("YIELD")
EXIT = _Sig("EXIT")


class Frame:
    __slots__ = ("R", "S", "blk", "ip", "th", "fn", "ret_dst", "caller", "allocas")

    def __init__(self, fn, th, caller):
        self.fn = fn
        self.R = fn.init_R[:]
        self.S = fn.init_S[:]
        self.blk = fn.entry
        self.ip = 0
        self.th = th
        self.caller = caller
        self.ret_dst = -1
        self.allocas = None
