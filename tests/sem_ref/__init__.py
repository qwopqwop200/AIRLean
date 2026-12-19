"""The Python AIR interpreter and undefined-behaviour sanitizer (formerly airlean/sem), kept
only as the tests' differential reference of the Lean finder (`leaneval`; docs/developer.md#differential-tests-of-the-lean-evaluator).
Nothing in the airlean package imports it.

    run_dispatch(module, d, *, tg_sample="auto", max_steps_per_thread=2_000_000, seed=0,
                 options=None) -> SemResult

SemResult fields:
    findings        list[Finding], deduplicated by Finding.key(); first witness kept (a
                    DEFINITE witness replaces an earlier SUSPECT one), details['count'] = hits
    buffers_out     dict[int, bytes]: final contents of every bound device/constant buffer
                    (binding index -> MTLBuffer-visible bytes)
    resources_out   dict[str, bytes]: final contents of buffers reached only through pointers
                    stored in memory (Dispatch.resources), by buffer_id
    threadgroups_run list of (x, y, z) threadgroup coordinates that were executed
    steps           interpreted instructions
    unsupported     None, or the reason the dispatch was stopped (unmodelled construct)
    notes           list[str] informational notes (generated data, missing constants ...)
    elapsed         seconds of interpretation

See machine.py (execution model), state.py (shadow / taint model), fp.py (float model).
"""
from .machine import SemOptions, SemResult, run_dispatch

__all__ = ["run_dispatch", "run_dispatch_ll", "SemOptions", "SemResult"]


def run_dispatch_ll(ll, d, **kw):
    """run_dispatch on the AIR file `ll`, as `leanstageb.run_dispatch` is called (the tests that
    put the interpreter in its place)."""
    from air_ref.parse import load_kernel
    return run_dispatch(load_kernel(str(ll), d.kernel), d, **kw)
