"""Hand-written mutants of the interpreter's taint propagation.

Taint keeps a finding that depends on generated or approximate data at SUSPECT; a site that
drops it can turn such a finding into a false DEFINITE. Each mutant below drops taint at one
propagation site (the result of a select, a load, a cast, a phi move, a call return, the path
taint of a branch, ...). Every mutant must make the taint tests fail; a mutant that survives is
a site no test covers.

    python tests/taint_mutants.py [NAME ...]      # every mutant: prints the survivors, exit 1 if any
    python tests/taint_mutants.py --run NAME      # pytest TESTS with one mutant applied

tests/test_taint_mutants.py runs it (slow).
"""
from __future__ import annotations

import os
import subprocess
import sys
from pathlib import Path

TESTS = Path(__file__).resolve().parent
# the tests a mutant must break: GPU-free, about 30 s together
TARGETS = ["test_sem_ir.py", "test_taint_memory.py", "test_sem_tiers.py", "test_sem_control.py",
           "test_regression_fp.py", "test_sem_sync.py", "test_sem_fill.py", "test_sem_triage.py"]


def scrub(s):
    """s without plain taint (Bad values, which are poison or garbage, stay)."""
    from sem_ref.state import Bad
    if s.__class__ is tuple:
        return tuple(scrub(x) for x in s)
    return s if s.__class__ is Bad else 0


def _result(method):
    """FnCompiler.<method>, with the shadow of the instruction's result dropped."""
    from sem_ref.compile import FnCompiler
    orig = getattr(FnCompiler, method)

    def mutant(self, ins, *rest):
        f = orig(self, ins, *rest)
        d = self.regs.get(ins.res, -1) if ins.res is not None else -1
        if f is None or d < 0:
            return f

        def g(fr):
            r = f(fr)
            fr.S[d] = scrub(fr.S[d])
            return r
        return g
    setattr(FnCompiler, method, mutant)


def _results(*methods):
    def apply():
        for m in methods:
            _result(m)
    return apply


def _store_value():
    from sem_ref.machine import Machine
    orig = Machine.make_store

    def mutant(self, C, ins):
        f = orig(self, C, ins)
        v = C.reg(ins.args[0])

        def g(fr):
            s = fr.S[v]
            fr.S[v] = scrub(s)
            try:
                return f(fr)
            finally:
                fr.S[v] = s
        return g
    Machine.make_store = mutant


def _phi_moves():
    from sem_ref.compile import FnCompiler
    orig = FnCompiler.make_jump

    def mutant(self, src_cb, label):
        tgt, mv = orig(self, src_cb, label)
        if mv is None:
            return tgt, mv
        ds = [m[0] for m in self.edge(src_cb, label)[1]]

        def g(fr):
            mv(fr)
            for d in ds:
                fr.S[d] = scrub(fr.S[d])
        return tgt, g
    FnCompiler.make_jump = mutant


def _call_return():
    from sem_ref.machine import Machine
    from sem_ref.state import RET
    orig = Machine.do_ret

    def mutant(self, fr, r):
        k = orig(self, fr, r)
        if k == RET and fr.ret_dst >= 0:
            fr.caller.S[fr.ret_dst] = scrub(fr.caller.S[fr.ret_dst])
        return k
    Machine.do_ret = mutant


def _call_args():
    from sem_ref.machine import Machine
    orig = Machine.do_call

    def mutant(self, fr, callee, argregs, d):
        k = orig(self, fr, callee, argregs, d)
        nf = fr.th.frame
        for p in nf.fn.params:
            nf.S[p] = scrub(nf.S[p])
        return k
    Machine.do_call = mutant


def _noop(cls_path, name):
    def apply():
        import importlib
        mod, cls = cls_path.rsplit(".", 1)
        setattr(getattr(importlib.import_module(mod), cls), name, lambda *a, **k: None)
    return apply


def _no_multi_fill():
    import sem_ref.machine as m
    m._multi_fill = lambda *a, **k: None


MUTANTS = {
    "int-arith": _results("c_add"),
    "float-arith": _results("c_fadd", "c_fneg"),
    "compare": _results("c_icmp", "c_fcmp"),
    "select": _results("c_select"),
    "cast": _results("c_zext", "c_sext", "c_trunc", "c_bitcast", "c_ptrtoint", "c_inttoptr",
                     "c_fptosi", "c_fptoui", "c_sitofp", "c_uitofp", "c_fpext", "c_fptrunc"),
    "gep": _results("c_getelementptr"),
    "load": _results("c_load"),
    "vector": _results("c_extractelement", "c_insertelement", "c_shufflevector",
                       "c_extractvalue", "c_insertvalue"),
    "intrinsic-result": _results("c_call"),
    "store-value": _store_value,
    "phi": _phi_moves,
    "call-return": _call_return,
    "call-args": _call_args,
    "branch-path-taint": _noop("sem_ref.machine.Machine", "branch_shadow"),
    "region-may-write": _noop("sem_ref.machine.Machine", "taint_region"),
    "tainted-address-store": _noop("sem_ref.machine.Machine", "taint_line_writes"),
    "multi-fill": _no_multi_fill,
}


def run_one(name: str) -> int:
    """pytest TARGETS with mutant `name` applied; pytest's exit status."""
    import pytest
    MUTANTS[name]()
    return pytest.main(["-q", "-x", "-p", "no:cacheprovider", "-m", "not gpu and not slow",
                        *[str(TESTS / t) for t in TARGETS]])


def survivors(names) -> list:
    out = []
    for n in names:
        r = subprocess.run([sys.executable, __file__, "--run", n], capture_output=True, text=True,
                           env=dict(os.environ, PYTHONPATH=os.pathsep.join(
                               [str(TESTS.parent), os.environ.get("PYTHONPATH", "")])))
        if r.returncode == 0:
            out.append(n)
        elif r.returncode != 1:     # 1: tests failed (killed); anything else is an error
            raise RuntimeError(f"mutant {n}: pytest exit {r.returncode}\n{r.stdout[-2000:]}")
    return out


if __name__ == "__main__":
    if sys.argv[1:2] == ["--run"]:
        sys.exit(run_one(sys.argv[2]))
    left = survivors(sys.argv[1:] or list(MUTANTS))
    print("surviving mutants:", ", ".join(left) or "none")
    sys.exit(1 if left else 0)
