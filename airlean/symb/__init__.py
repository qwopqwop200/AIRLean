"""airlean.symb — symbolic execution of AIR compute kernels (stage C). Lean runs it
(`leaneval --symb`, lean/AIRLean/Symb/); bv.py holds the terms size-mode contracts are written
in, and with solver.py the terms and solver of the Python test references.

    check_all_threads(ll, d, *, budget_s=30, unroll=64) -> SymbResult
        every thread of every threadgroup of the recorded launch, scalar arguments concrete
    check_symbolic_sizes(ll, d, sym, pre, ...) -> SymbResult
        selected setBytes fields / buffer lengths / grid sizes symbolic under a host contract
    symbolic_stage(dispatches, index=None, ...) -> list[Finding]
        pipeline stage over recorded dispatches

SymbResult: findings (DEFINITE = reproduced by Lean's finder on the witness threadgroup and proved,
SUSPECT = symbolic hit not reproduced, with the reason), verdict in
{'violation-confirmed', 'safe-for-this-launch', 'incomplete'}, stats.
See docs/analyses.md#symbolic-execution-stage-c-airleansymb.
"""
from .check import SymbResult, SymSpec, check_all_threads, check_symbolic_sizes, concretize, symbolic_stage

__all__ = ["check_all_threads", "check_symbolic_sizes", "symbolic_stage", "SymbResult",
           "SymSpec", "concretize"]
