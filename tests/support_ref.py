"""The former Python form of `coverage --support` (airlean/coverage.py until 2026-12-15): the
interpreter compiles each function of a kernel's module and lists what it compiles to a stop.
Kept as the reference of tests/test_lean_support.py."""
import re

#: argument kinds stage B sets up (machine.Machine._setup_args); others stop a launch when used
_ARG_KINDS = ("buffer", "threadgroup", "builtin")


def kernel_support(module, kernel: str) -> list:
    """The constructs of `kernel` that stop the interpreter when executed, without their line."""
    from air_ref.ast import Unsupported
    from airlean.dispatch import Dispatch
    from airlean.runopts import SemOptions
    from sem_ref.compile import FnCompiler
    from sem_ref.machine import Machine

    class Stub(Machine):
        def global_addr(self, name):          # globals are not set up: no launch
            return 0
    M = Stub(module, Dispatch(kernel=kernel), SemOptions(), 0, 0)
    out = [f"kernel argument kind '{a.kind}'" for a in module.kernels[kernel].args
           if a.kind not in _ARG_KINDS and not a.unused]
    for fn in module.functions.values():
        if not fn.is_decl:
            try:
                FnCompiler(M, fn).compile()
            except Unsupported as e:
                out.append(str(e))
    out += M.unsupported_sites
    return sorted({re.sub(r" \(line \d+\)$", "", x) for x in out})
