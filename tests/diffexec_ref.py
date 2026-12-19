"""The interpreter side of stage D before it moved to Lean: the Python
interpreter (`sem_ref`) with stage D's hooks, as `airlean/diffexec.py` ran it. Production
runs Lean (`diffexec.lean_run`, lean/AIRLean/Sem/DiffExec.lean); this is the reference the
differential test (tests/lean/test_diffexec_lean.py) compares Lean with, and the byte classification
the interpreter's own APPROX tests read (`ref_run`).

`ref_run` modes: 'strict' (approximate operations tainted), 'noapprox' (nothing tainted as
approximate), 'mc' (strict + Monte-Carlo perturbation of approximate results); byte states are
the interpreter's (0 uninitialised, 1 exact, 2 tainted, 3 poison-like, 4 stale).
"""
from __future__ import annotations

import math
import random
import time
from dataclasses import dataclass
from typing import Optional

from airlean.diffexec import DiffOptions
from airlean.dispatch import Dispatch

_FMF = frozenset(("fast", "reassoc", "contract", "nsz", "nnan", "ninf", "arcp", "afn"))
_FLOAT_BIN = frozenset(("fadd", "fsub", "fmul", "fdiv", "frem"))
_TRIG = ("sin", "cos", "tan")
_LOGS = ("log",)


def _import_sem():
    from sem_ref import compile as c
    from sem_ref import fp
    from sem_ref import intrinsics as i
    from sem_ref import machine as m
    from sem_ref import state as s
    return m, c, i, s, fp


def _nonfinite(x) -> bool:
    if isinstance(x, tuple):
        return any(_nonfinite(v) for v in x)
    if isinstance(x, float):
        return x != x or x in (math.inf, -math.inf)
    return False


def _haszero(x) -> bool:
    if isinstance(x, tuple):
        return any(_haszero(v) for v in x)
    return isinstance(x, float) and x == 0.0


def _fusion_visible(a, b, kind, rnd) -> bool:
    """Fusing a * b into an add may change the result: the product of some lane is inexact in
    `kind` (rnd rounds to it), or an fp32 denormal that unfused arithmetic flushes (4.3)."""
    for x, y in zip(_lanes(a), _lanes(b)):
        if not (isinstance(x, float) and isinstance(y, float)):
            return True
        p = x * y
        if p == p and (rnd(p) != p or (kind != "half" and 0.0 < abs(p) < 2.0 ** -126)):
            return True
    return False


def _lanes(x) -> tuple:
    return x if isinstance(x, tuple) else (x,)


def _bit_tie(x, y, z) -> bool:
    """x and y compare equal after flushing (z) but have different bits: +0 / -0, a denormal
    and a zero (an fmin / fmax tie whose winner is visible)."""
    return (isinstance(x, float) and isinstance(y, float) and z(x) == z(y)
            and (x != y or math.copysign(1.0, x) != math.copysign(1.0, y)))


def _float_kind(L, ty):
    from air_ref.ast import FloatType, VecType
    t = L.resolve(ty) if ty is not None else None
    if isinstance(t, VecType):
        t = L.resolve(t.elem)
    return t.kind if isinstance(t, FloatType) else None


def _clean_approx(s, APPROX):
    """Shadow with pure-APPROX components removed (for the 'noapprox' run)."""
    if s.__class__ is int:
        return 0 if s == APPROX else s
    if s.__class__ is tuple:
        out = tuple(_clean_approx(x, APPROX) for x in s)
        return out if any(out) else 0
    return s


def _make_classes():
    """Machine / FnCompiler subclasses (built lazily so that importing this module does not
    import the interpreter)."""
    from air_ref.ast import Local
    m, c, intr, st, fp = _import_sem()
    APPROX, approx_shadow, is_approx = st.APPROX, st.approx_shadow, st.is_approx

    class Probe:
        def __init__(self):
            self.branches = []      # (line, function, approx_only, controls_device_store)
            self.tainted_dst = []   # (line, approx_only)
            self.atomics = 0
            self.rounded = 0        # misaligned loads moved by the rounding model
            self.round_failed = 0   # ... that would have left their allocation (not modelled)

    def perturb(M, v, kind, absol):
        rnd = fp.ROUND.get(kind)
        if rnd is None:
            return v
        rng = M.dx_rng

        def one(x):
            if not isinstance(x, float) or x != x or x in (math.inf, -math.inf):
                return x
            y = x * (1.0 + M.dx_opts.mc_rel * (2.0 * rng.random() - 1.0))
            if absol:
                y += absol * (2.0 * rng.random() - 1.0)
            try:
                return rnd(y)
            except OverflowError:
                return x
        if isinstance(v, tuple):
            return tuple(one(x) for x in v)
        return one(v)

    class DiffCompiler(c.FnCompiler):
        def compile_instr(self, ins, cb):
            f = super().compile_instr(ins, cb)
            op = ins.op
            d = self.regs.get(ins.res, -1) if ins.res is not None else -1
            if op == "call":
                return self._dx_call(ins, self._dx_backend(ins, f, d), d)
            if op == "fneg":
                return self._dx_backend(ins, f, d)
            if op in _FLOAT_BIN or op == "fcmp" or (op == "select" and (ins.flags & _FMF)):
                return self._dx_fp(ins, f, d)
            if op == "fptrunc" and d >= 0 and intr.minmax_const_operand(self, ins.args[0]):
                return self._dx_trunc(ins, f, d)
            return f

        def _dx_backend(self, ins, f, d):
            """Results the back end decides and sem does not model (docs/apple-gpu.md 4.4,
            4.5), approximate here: half -h / abs(h) of a NaN (canonical 0x7e00 stand-alone,
            a sign flip when folded), fp32 fmedian3 with two NaN operands, and an fmin / fmax
            tie between different bits when the function also has the call with its operands
            swapped (the back end merges the two: the second returns the first's winner)."""
            if d < 0 or self.M.dx_mode == "noapprox":
                return f
            kind = _float_kind(self.L, ins.ty)
            fam = "fneg"
            if ins.op == "call":
                parts = (ins.extra.get("callee") or "").split(".")
                fam = parts[1].removeprefix("fast_").removeprefix("precise_") \
                    if len(parts) > 1 else ""
            if fam in ("fneg", "fabs") and kind == "half":
                def hit(x):
                    return any(v != v for v in _lanes(x))
            elif fam == "fmedian3" and kind == "float":
                def hit(x, y, z):
                    return any((a != a) + (b != b) + (c != c) >= 2
                               for a, b, c in zip(_lanes(x), _lanes(y), _lanes(z)))
            elif fam in ("fmin", "fmax", "minnum", "maxnum") and self._dx_twin(ins):
                z = fp.ftz32 if (self.M.ftz and kind == "float") else (lambda v: v)

                def hit(x, y):
                    return any(_bit_tie(a, b, z) for a, b in zip(_lanes(x), _lanes(y)))
            else:
                return f
            regs = [self.reg(a) for a in ins.args]

            def g(fr):
                r = f(fr)
                if hit(*(fr.R[x] for x in regs)):
                    fr.S[d] = approx_shadow(fr.S[d])
                return r
            return g

        def _dx_twin(self, ins):
            """The function also calls ins's callee with ins's two local operands swapped."""
            if getattr(self, "dx_calls", None) is None:
                self.dx_calls = {(j.extra.get("callee"), *(a.name for a in j.args))
                                 for b in self.fn.blocks for j in b.instrs
                                 if j.op == "call" and len(j.args) == 2
                                 and all(isinstance(a, Local) for a in j.args)}
            a = ins.args
            return (len(a) == 2 and all(isinstance(x, Local) for x in a)
                    and (ins.extra.get("callee"), a[1].name, a[0].name) in self.dx_calls)

        def _dx_trunc(self, ins, f, d):
            """half(min(c, x)) and the like, approximate in sem (docs/apple-gpu.md 4.1): clean
            in the 'noapprox' run, perturbed in the Monte-Carlo runs."""
            M = self.M
            noapx, kind = M.dx_mode == "noapprox", _float_kind(self.L, ins.ty)
            if not noapx and M.dx_mode != "mc":
                return f

            def g(fr):
                r = f(fr)
                if noapx:
                    fr.S[d] = _clean_approx(fr.S[d], APPROX)
                elif is_approx(fr.S[d]):
                    fr.R[d] = perturb(M, fr.R[d], kind, 0.0)
                return r
            return g

        # ------------------------------------------------------------ float arithmetic
        def _dx_fp(self, ins, f, d):
            M = self.M
            mode = M.dx_mode
            op = ins.op
            if d < 0:
                return f
            if mode == "noapprox":
                if op in ("fdiv", "frem", "fadd", "fsub"):     # sem's fast-math APPROX labels
                    def g(fr):
                        r = f(fr)
                        fr.S[d] = _clean_approx(fr.S[d], APPROX)
                        return r
                    return g
                return f
            flags = ins.flags & _FMF
            kind = _float_kind(self.L, ins.args[0].ty if op == "fcmp" else
                               (ins.args[1].ty if op == "select" else ins.ty))
            regs = [self.reg(a) for a in (ins.args[1:] if op == "select" else ins.args)]
            if op == "fcmp":            # a compare result is a bool: only NaN / Inf matter
                flags = flags & {"fast", "nnan", "ninf"}
            always = op != "fcmp" and bool(flags & {"fast", "reassoc", "afn", "arcp"})
            nonfin = bool(flags & {"nnan", "ninf", "fast"})
            nsz = "nsz" in flags
            contract = "contract" in flags and op == "fmul" and kind in fp.ROUND
            rnd = fp.ROUND.get(kind)
            mc = mode == "mc" and op != "fcmp" and kind is not None

            def inexact(fr):
                if always:
                    return True
                R = fr.R
                vals = [R[r] for r in regs]
                res = R[d]
                if nonfin and (_nonfinite(res) or any(_nonfinite(v) for v in vals)):
                    return True
                if nsz and (_haszero(res) or any(_haszero(v) for v in vals)):
                    return True
                return contract and _fusion_visible(vals[0], vals[1], kind, rnd)
            check = bool(flags)
            if not check and not mc:
                return f

            def g(fr):
                r = f(fr)
                if check and inexact(fr):
                    fr.S[d] = approx_shadow(fr.S[d])
                if mc and is_approx(fr.S[d]):
                    fr.R[d] = perturb(M, fr.R[d], kind, 0.0)
                return r
            return g

        # ------------------------------------------------------------ calls
        def _dx_call(self, ins, f, d):
            M = self.M
            mode = M.dx_mode
            name = ins.extra.get("callee", "") or ""
            parts = name.split(".")
            fam = parts[1] if len(parts) > 1 else ""
            kind = _float_kind(self.L, ins.ty)
            coll_float = kind is not None and (
                ((fam.startswith("simd_") or fam.startswith("quad_"))
                 and any(k in fam for k in ("sum", "product")))
                or (fam.startswith("simdgroup_matrix_8x8_") and "multiply" in fam))
            if coll_float:
                if mode == "noapprox":
                    return f
                return self._dx_coll(f, kind)
            if mode == "noapprox":
                if d < 0:
                    return f

                def g(fr):
                    r = f(fr)
                    fr.S[d] = _clean_approx(fr.S[d], APPROX)
                    return r
                return g
            fmuladd = name.startswith("llvm.fmuladd")
            flags = ins.flags & _FMF
            if d < 0 or (not fmuladd and not flags and not (mode == "mc" and kind)):
                return f
            regs = [self.reg(a) for a in ins.args]
            rnd = fp.ROUND.get(kind)
            base = fam.removeprefix("fast_").removeprefix("precise_")
            trig = any(base.startswith(t) or base.startswith("a" + t) for t in _TRIG)
            logf = base.startswith(_LOGS)
            fast = fam.startswith("fast_") or bool(flags & {"fast", "afn"})

            def mc_abs(fr):
                if trig:
                    if fast:
                        x = fr.R[regs[0]] if regs else 0.0
                        big = any(abs(v) > math.pi for v in (x if isinstance(x, tuple) else (x,))
                                  if isinstance(v, float) and v == v)
                        return 2.0 if big or _nonfinite(x) else 2.0 ** -10
                    return 2.0 ** -20
                if logf:
                    return 2.0 ** -16 if fast else 2.0 ** -20
                return 2.0 ** -12 if fast else 0.0

            def inexact(fr):
                R = fr.R
                vals = [R[r] for r in regs]
                if fmuladd and rnd is not None and _fusion_visible(vals[0], vals[1], kind, rnd):
                    return True
                if flags & {"nnan", "ninf", "fast"} and (
                        _nonfinite(R[d]) or any(_nonfinite(v) for v in vals)):
                    return True
                if flags & {"nsz", "fast"} and (_haszero(R[d]) or any(_haszero(v) for v in vals)):
                    return True
                return False
            mc = mode == "mc" and kind is not None

            def g(fr):
                r = f(fr)
                if r is not None:
                    return r            # call into a defined function / yield: no value yet
                if (fmuladd or flags) and inexact(fr):
                    fr.S[d] = approx_shadow(fr.S[d])
                if mc and is_approx(fr.S[d]):
                    fr.R[d] = perturb(M, fr.R[d], kind, mc_abs(fr))
                return r
            return g

        def _dx_coll(self, f, kind):
            """Float SIMD/quad reductions, prefix scans and simdgroup_matrix MMA: the GPU's
            accumulation order is not specified, so the result is approximate."""
            M = self.M
            mc = M.dx_mode == "mc"
            wrapped = {}

            def wrap_impl(impl):
                w = wrapped.get(id(impl))
                if w is not None:
                    return w

                def impl2(M_, tgs, ls):
                    outs = impl(M_, tgs, ls)
                    if outs is None:
                        return outs
                    res = []
                    for v, s in outs:
                        s2 = approx_shadow(s)
                        if mc and is_approx(s2):
                            v = perturb(M, v, kind, 0.0)
                        res.append((v, s2))
                    return res
                wrapped[id(impl)] = impl2
                return impl2

            def g(fr):
                r = f(fr)
                w = fr.th.wait
                if w is not None and len(w) > 5 and callable(w[5]):
                    fr.th.wait = w[:5] + (wrap_impl(w[5]),) + w[6:]
                return r
            return g

    elem_size = m._elem_size     # noqa: SLF001 - natural alignment of a codec's elements

    class DiffMachine(m.Machine):
        def __init__(self, module, d, options, seed, max_steps, mode, opts, mc_seed=0,
                     misaligned_round=0):
            super().__init__(module, d, options, seed, max_steps)
            self.dx_mode = mode
            self.dx_opts = opts
            self.dx_rng = random.Random(mc_seed)
            self.dx_probe = Probe()
            self.dx_round = misaligned_round

        def load_slow(self, fr, p, sp, codec, align, line):
            """Misaligned-load model (docs/apple-gpu.md 3.4): with `dx_round` = R, a load whose
            elements are naturally aligned but whose vector is not (a half4 at +2) reads from
            its address rounded down to min(R, align) bytes, as a load merged by Apple's back
            end does. Default (R = 0): the per-element value, the programmer's intent."""
            R = self.dx_round
            if R and align and not sp:
                a = self.lookup(p)
                o = p - a.base
                n = codec.size
                if a.uid != 0 and a.live and 0 <= o and o + n <= a.size:
                    addr = o + a.abase
                    elem = elem_size(codec)
                    if addr % align and elem < align and addr % elem == 0:
                        sh = addr % min(R, align)
                        if sh and o - sh >= 0:
                            self.dx_probe.rounded += 1
                            p -= sh
                        elif sh:
                            self.dx_probe.round_failed += 1
            return super().load_slow(fr, p, sp, codec, align, line)

        def get_cfunc(self, name):
            cf = self.cfuncs.get(name)
            if cf is None:
                fn = self.module.functions.get(name)
                if fn is None or fn.is_decl:
                    raise st.StopDispatch(f"call to undefined function {name}")
                cf = DiffCompiler(self, fn).compile()
                self.cfuncs[name] = cf
            return cf

        def branch_shadow(self, fr, sc, line, cb):
            in_kernel = fr.caller is None
            self.dx_probe.branches.append(
                (line, getattr(fr.fn, "name", "?"), is_approx(sc),
                 bool(cb.ctl_dev_store) or not in_kernel))
            return super().branch_shadow(fr, sc, line, cb)

        def store_slow(self, fr, p, sp, codec, v, sv, align, line):
            if sp:
                self.dx_probe.tainted_dst.append((line, is_approx(sp)))
            if self.dx_mode == "noapprox" and sv:
                sv = _clean_approx(sv, APPROX)
            return super().store_slow(fr, p, sp, codec, v, sv, align, line)

        def memcpy(self, fr, dst, sdst, src, ssrc, n, sn, line):
            if sdst or sn:
                self.dx_probe.tainted_dst.append((line, is_approx(sdst or sn)))
            return super().memcpy(fr, dst, sdst, src, ssrc, n, sn, line)

        def memset(self, fr, dst, sdst, val, sval, n, sn, line):
            if sdst or sn:
                self.dx_probe.tainted_dst.append((line, is_approx(sdst or sn)))
            return super().memset(fr, dst, sdst, val, sval, n, sn, line)

        def atomic_access(self, fr, p, sp, codec, line, upd, *a, **k):
            self.dx_probe.atomics += 1
            if sp:
                self.dx_probe.tainted_dst.append((line, is_approx(sp)))
            return super().atomic_access(fr, p, sp, codec, line, upd, *a, **k)

    return DiffMachine


_CLASSES = {}


def _diff_machine():
    if "M" not in _CLASSES:
        _CLASSES["M"] = _make_classes()
    return _CLASSES["M"]


def _fix_clean_flags(M) -> int:
    """Work around an interpreter setup issue: a whole-MTLBuffer allocation gets
    `Alloc.clean = True` when its binding's snapshot is valid, although the bytes outside the
    snapshot (e.g. before the binding offset when `data_before` was not recorded) hold generated
    data with byte state 2. The fast load path trusts `clean` and returns those generated bytes
    with a clean shadow (seen with MLX g1_copy, negative stride, binding offset 8). Clear the flag
    wherever some byte is not clean. Returns the number of allocations fixed."""
    n = 0
    allocs = [a for a, _b, _w in getattr(M, "buffer_views", {}).values()]
    allocs += list(getattr(M, "resource_allocs", {}).values())
    for a in allocs:
        if a.clean and a.state.count(1) != len(a.state):
            a.clean = False
            n += 1
    return n


@dataclass
class View:
    """Final interpreter view of one binding."""
    data: bytes
    state: bytes
    written: bytearray              # 1 = the interpreter stored to this byte
    writers: dict                   # binding-relative byte offset of a written 4-byte word
                                    # (not 4-aligned when the binding offset is not) -> set
                                    # of writer tg coords


@dataclass
class InterpRun:
    mode: str
    views: dict                     # binding index -> View
    findings: list
    unsupported: Optional[str]
    notes: list
    tgs_run: list
    total_tgs: int
    elapsed: float
    steps: int
    branches: list
    tainted_dst: list
    atomics: int
    nonterminating: bool = False
    rounded: int = 0                # loads moved by the misaligned-load model
    round_failed: int = 0
    tensor_ops: bool = False        # Metal 4 tensor operations (preview model, sem/tensorops.py)

    @property
    def full(self) -> bool:
        return len(set(self.tgs_run)) >= self.total_tgs


def ref_run(module, d: Dispatch, mode: str = "strict", *, tg_sample="auto",
               time_limit: Optional[float] = None, opts: Optional[DiffOptions] = None,
               mc_seed: int = 0, max_steps_per_thread: int = 2_000_000,
               misaligned_round: int = 0, ftz: Optional[bool] = None) -> InterpRun:
    """Run `d` in the interpreter with this stage's hooks. mode: 'strict' (approximate
    operations as described in the module docstring are tainted), 'noapprox' (nothing is
    tainted as approximate), 'mc' (strict + Monte-Carlo perturbation of approximate results).
    misaligned_round: 0 = element-aligned misaligned loads give the per-element value; R > 0 =
    they read from the address rounded down to min(R, vector alignment) bytes. ftz: flush fp32
    denormals (None: as the module's compile options say)."""
    from air_ref.ast import Unsupported
    from sem_ref import SemOptions
    m, *_ = _import_sem()
    opts = opts or DiffOptions()
    DM = _diff_machine()
    so = SemOptions(time_limit=time_limit, tg_extra_time=0.0 if mode != "strict" else 5.0, ftz=ftz)
    M = DM(module, d, so, 0, max_steps_per_thread, mode, opts, mc_seed, misaligned_round)
    t0 = time.time()
    nonterm = False
    try:
        M.setup()
        _fix_clean_flags(M)
        M.run_static_inits()
        # the time limit is for running threadgroups: setting up large (whole-MTLBuffer)
        # allocations must not use it up before the first threadgroup
        M.t0 = time.time()
        M.run(tg_sample)
    except m.StopDispatch as e:
        M.res.unsupported = e.reason
    except m._NonTerm:              # noqa: SLF001 - same handling as sem.run_dispatch
        nonterm = True
        M.res.notes.append("dispatch stopped after a nonterminating thread")
    except Unsupported as e:
        M.res.unsupported = str(e)
    res = M.collect() if hasattr(M, "buffer_views") else M.res
    if not hasattr(M, "buffer_views"):
        res.findings = [M.findings[k] for k in M.order]
    views = {}
    # a threadgroup the time or step limit cut part-way (sem Machine._cut) may have left values
    # it would overwrite later: none of the words it wrote counts as written
    cut = res.cut_threadgroup
    for idx, (a, b, _w) in getattr(M, "buffer_views", {}).items():
        if a.sparse is not None:     # filled only where touched: not copied, not compared
            res.unsupported = res.unsupported or f"buffer({idx}) is sparse: not compared"
            continue
        start = M.view_start.get(idx, a.sbase)
        n = b.length
        written = bytearray(n)
        writers: dict = {}
        for w, ent in (a.acc or {}).items():
            lo = w * 4 - start
            if lo + 4 <= 0 or lo >= n:
                continue
            if cut is not None and any(r[4] and tuple(r[0].tg) == cut for r in ent):
                continue
            mask = 0
            for r in ent:
                if r[4]:
                    mask |= r[3]
                    writers.setdefault(lo, set()).add(tuple(r[0].tg))
            for i in range(4):
                if (mask >> i) & 1 and 0 <= lo + i < n:
                    written[lo + i] = 1
        views[idx] = View(bytes(a.data[start:start + n]), bytes(a.state[start:start + n]),
                          written, writers)
    tpg = (list(d.threadgroups_per_grid()) + [1, 1, 1])[:3]
    total = tpg[0] * tpg[1] * tpg[2]
    p = M.dx_probe
    return InterpRun(mode, views, list(res.findings), res.unsupported, list(res.notes),
                     list(res.threadgroups_run), total, time.time() - t0, res.steps,
                     p.branches, p.tainted_dst, p.atomics, nonterm, p.rounded,
                     p.round_failed, M.tensor_ops)
