"""The interpreter's hooked run (tests/sem_ref), formerly `airlean.report.explain.run_hooked`: the reference
of the Lean witness trace (tests/lean/test_explain_lean.py, lean/AIRLean/Sem/WitTrace.lean) and of the
NaN and precision searches (tests/nan_search_reference.py). AIRLean does not use it."""
from __future__ import annotations

import collections
import time
from collections.abc import Callable

from airlean.dispatch import Dispatch

TIME_LIMIT = 60.0   # seconds for one hooked run


class StopRun(Exception):
    """Raised by a run_hooked hook to end the run early."""


def run_hooked(module, d: Dispatch, tgs, want: Callable, after: Callable, *,
               found: Callable | None = None, time_limit: float = TIME_LIMIT) -> list:
    """Run dispatch `d` in the interpreter on threadgroups `tgs` ("auto", "all" or a list).
    Every compiled instruction `ins` for which want(ins) holds calls after(fr, ins, dst,
    operand registers, r) once it ran (r: its signal; not None for a call into a defined
    function, whose value is not ready yet). found(kind, line, thread), if given, sees every
    finding as it is reported; it may raise StopRun. Returns the run's notes."""
    from air_ref.ast import Unsupported
    from sem_ref import compile as c
    from sem_ref import machine as m

    from airlean.engine.runopts import SemOptions

    class Compiler(c.FnCompiler):
        def compile_instr(self, ins, cb):
            f = super().compile_instr(ins, cb)
            if not want(ins):
                return f
            dst = self.regs.get(ins.res, -1) if ins.res is not None else -1
            ops = []
            for a in ins.args:
                try:
                    ops.append(self.reg(a))
                except Exception:  # noqa: BLE001 - not a value (a label, metadata): no operand
                    pass

            def hooked(fr):
                r = f(fr)
                after(fr, ins, dst, ops, r)
                return r
            return hooked

    class Hooked(m.Machine):
        def get_cfunc(self, name):
            cf = self.cfuncs.get(name)
            if cf is None:
                fn = self.module.functions.get(name)
                if fn is None or fn.is_decl:
                    raise m.StopDispatch(f"call to undefined function {name}")
                cf = self.cfuncs[name] = Compiler(self, fn).compile()
            return cf

        def add_finding(self, kind, tier, line, msg, th=None, *a, **k):
            if found is not None:
                found(kind, line, th)
            return super().add_finding(kind, tier, line, msg, th, *a, **k)

    M = Hooked(module, d, SemOptions(time_limit=time_limit, tg_extra_time=0.0), 0, 2_000_000)
    notes = []
    try:
        M.setup()
        M.run_static_inits()
        M.t0 = time.time()
        M.run(tgs)
    except StopRun:
        pass
    except m.StopDispatch as e:
        notes.append(f"the run stopped: {e.reason}")
    except m._NonTerm:              # noqa: SLF001 - as sem.run_dispatch
        notes.append("the run stopped at a nonterminating thread")
    except Unsupported as e:
        notes.append(f"the run stopped: {e}")
    return notes + list(M.res.notes)


def trace(module, d: Dispatch, f, last: int) -> tuple:
    """(steps [(AIR line, value or None)], hit): the former `explain`'s trace of finding `f`'s
    witness thread on its threadgroups (and the partner's), up to the finding."""
    wit = (tuple(f.thread[0]), tuple(f.thread[1]))
    tgs = [wit[0]]
    if f.other_thread and tuple(f.other_thread[0]) != wit[0]:
        tgs.append(tuple(f.other_thread[0]))
    steps: collections.deque = collections.deque(maxlen=last)
    hit = []

    def after(fr, ins, dst, ops, r):
        if fr.th.wit == wit:
            steps.append((ins.line, fr.R[dst] if dst >= 0 and r is None else None))

    def found(kind, line, th):
        if kind == f.kind and line == f.line and th == wit:
            hit.append(line)
            raise StopRun

    run_hooked(module, d, tgs, lambda ins: True, after, found=found)
    return list(steps), bool(hit)
