"""`airlean-bin symbcheck` (lean/Cmd/SymbCheck.lean) for the Python reference searches
(tests/symb_ref/); stage C itself runs in `leaneval --symb`.

    run(queries, timeout=60) -> list[str]
        one answer line to each query (bv.to_query), from the symbcheck process of the run
        (airlean.lean.exe)
    require()
        ToolError (exit 4) unless leaneval (stage C) is built and current and CaDiCaL is there

`valid` rests on Lean's verified LRAT checker and the proved, simplified encoding with the
proved facts about quotients (`AIRLean.Symb.Prog.holds_of_check_divFacts`); that bv.py's terms
mean what symbcheck's nodes mean is tested in tests/lean/test_lean_symb.py. See docs/analyses.md#symbolic-execution-stage-c-airleansymb.
"""
from __future__ import annotations

import math

from airlean.lean import exe as leanexe

from ..errors import ToolError

EXE = leanexe.path("symbcheck")


class Mismatch(ToolError):
    """symbcheck and the search decide a query differently, symbcheck's model does not satisfy
    the query here, or symbcheck rejects a query: a bug in AIRLean (the engine's terms or the
    Lean model), a tool failure (exit 4)."""


def _mismatch(msg: str):
    raise Mismatch(f"tool bug, please report: {msg}")


def run(queries, timeout=60, exe=EXE, cadical=None, args=()) -> list[str]:
    """Answer lines of symbcheck for `queries` (each a bv.to_query text), in order (timeout:
    CaDiCaL's seconds per query). `cadical` defaults to the one shipped with the project's Lean
    toolchain. ToolError when symbcheck fails (a crash, or a wrong number of answer lines)."""
    cadical = cadical or leanexe.cadical()
    if not cadical:
        raise ToolError("symbcheck needs CaDiCaL (`leanexe.cadical()` returned empty)")
    qs = list(queries)
    t_args: tuple[str, ...] = ()
    if timeout is not None:
        if timeout > 0:
            t_args = ("--timeout", str(max(1, math.ceil(timeout))))
        elif timeout == 0:
            t_args = ("--timeout", "0")
    wall = (max(int(math.ceil(timeout)) * max(1, len(qs)) * 2 + 60, 120)
            if timeout is not None and timeout > 0 else None)
    try:
        return leanexe.run(exe, qs, timeout=wall,
                           args=("--cadical", cadical, *t_args, *args))
    except leanexe.LeanError as e:
        raise ToolError(f"symbcheck failed: {e}") from None


def require() -> None:
    """ToolError (exit 4) unless leaneval (stage C's search, confirmation and proofs,
    `leaneval --symb`) is built from the current sources and the project's CaDiCaL is there."""
    leanexe.require("leaneval", "the symbolic stage (--symbolic)")
    if not leanexe.cadical():
        raise ToolError("a stage-C DEFINITE (--symbolic) needs CaDiCaL: `elan which cadical` "
                        f"failed in lean/ (run `{leanexe.FIX}`)")
