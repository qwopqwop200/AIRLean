"""Lean searches and decides the NaN-origin and shadow-precision rules
(docs/lean.md, "NaN origin and precision rules").

`nancheck` (`airlean-bin`, lean/Cmd/NanCheck.lean, lean/AIRLean/Nan/) decides, from the observations
airlean/checks/nan.py and airlean/checks/precision.py collect, which launch of a process image is the NaN/Inf
origin (`origin`), what made a NaN or Inf at an instruction (`birth`) and whether a precision-loss
site is reported, with its bits and cause (`site`). Python sends one JSON request per line and
reads one answer per line; floats travel as the integers of their binary64 bits.

`observe` runs the searches at instruction level in the Lean evaluator (`leaneval --births`,
`--precision`; lean/AIRLean/Nan/Run.lean, BirthRun.lean, ShadowRun.lean): Python writes the launch
directory, Lean sets the launch up (lean/AIRLean/Rec/FinderCase.lean, as for stage B) and runs it
with an observer on every instruction.

Lean is the only decider: a missing or stale nancheck or leaneval (`airlean setup --lean`), a
crash or an `error` answer is a tool failure (ToolError, exit 4).
"""
from __future__ import annotations

import itertools
import json
import os
import struct
import tempfile
from pathlib import Path

from airlean.errors import ToolError
from airlean.lean import exe as leanexe

_D = struct.Struct("<d")
_Q = struct.Struct("<Q")


def bits(x) -> int | None:
    """The binary64 bits of a float (a NaN keeps its payload), None for anything else."""
    return _Q.unpack(_D.pack(x))[0] if isinstance(x, float) else None


def unbits(b: int) -> float:
    return _D.unpack(_Q.pack(b))[0]


def ask(requests: list) -> list:
    """nancheck's answer to each request; ToolError when it is not built or current, fails or
    answers `error`."""
    if not requests:
        return []
    out = leanexe.ask_json("nancheck", "NaN origin and precision", requests, timeout=600)
    for a, r in zip(out, requests):
        if not isinstance(a, dict):
            raise ToolError(f"nancheck returned non-object JSON: {str(a)[:300]}")
        if "error" in a:
            raise ToolError(f"nancheck failed: {a['error']} (request {json.dumps(r)[:300]})")
    return out


MAX_THREADGROUPS = 4096     # threadgroups one observed run takes (more: the first ones)
MAX_STEPS = 2_000_000       # steps per thread


class NotRun(Exception):
    """The Lean evaluator cannot take the launch (the reason)."""


def observe(ll, d, mode: str, tgs="auto", *, bits: int | None = None,
            time_limit: float = 60.0) -> dict:
    """Launch `d` (with its snapshots) of AIR file `ll` run in `leaneval --births` or
    `--precision` (mode "births" or "precision") on threadgroups `tgs` ("auto", "all" or a list,
    as the interpreter samples them): {"births": [...]} or {"sites": [...]} (nancheck `site`
    requests with their line and thread), "stopped" (why the run ended early, or None) and
    "notes". The launch directory (`monitorlean.write_launch`, with `bits` as a case key) is set
    up by Lean (lean/AIRLean/Rec/FinderCase.lean). NotRun when the evaluator cannot take the
    launch (a sparse buffer among them) or gives no answer within time_limit seconds; ToolError
    when leaneval is not built and current or crashed."""
    from airlean.engine import sampling
    from airlean.engine.runopts import SemOptions
    from airlean.lean import monitor as monitorlean
    from airlean.lean import stageb as leanstageb
    leanexe.require("leaneval", f"the {mode} search")
    opt = SemOptions(time_limit=time_limit, tg_extra_time=0.0)
    notes = []
    empty = 0 in d.threads_per_threadgroup or 0 in d.threads_per_grid()
    run = [] if empty else list(itertools.islice(sampling.tg_list(d, opt, 0, tgs)[0], MAX_THREADGROUPS + 1))
    if len(run) > MAX_THREADGROUPS:
        run = run[:MAX_THREADGROUPS]
        notes.append(f"only the first {MAX_THREADGROUPS} threadgroups ran")
    with tempfile.TemporaryDirectory(prefix="airlean-nan-") as tmp:
        path = Path(tmp)
        monitorlean.write_launch(path, str(ll), d, run, MAX_STEPS, 0,
                                 opt, case={"bits": bits} if bits is not None else None)
        math = leanstageb._math_file(str(ll))
        for again in (True, False):
            rcp = monitorlean.rcp_file()
            args = [f"--{mode}"] + (["--rcp", rcp] if rcp else []) + \
                (["--math", math] if math not in (None, ...) else [])
            try:
                (line,) = leanexe.run("leaneval", [str(path)], args=args, timeout=time_limit + 60.0)
            except leanexe.LeanTimeout as e:
                raise NotRun(str(e)) from None
            except leanexe.LeanError as e:
                raise ToolError(f"leaneval failed ({e})") from None
            try:
                r = json.loads(line)
            except ValueError as e:
                raise ToolError(f"leaneval returned invalid JSON: {line[:120]!r}") from e
            if not isinstance(r, dict):
                raise ToolError(f"leaneval returned non-object JSON: {line[:120]!r}")
            # a fast fp32 division: the GPU's reciprocal table, measured on first use
            reason = r.get("reason")
            reason_str = reason if isinstance(reason, str) else ""
            if not (again and not os.environ.get("AIRLEAN_NO_GPU")
                    and leanstageb.measure_rcp(reason_str)):
                break
    if r.get("status") == "error":
        raise ToolError(f"leaneval failed: {r.get('reason') or 'error'}")
    if r.get("status") != "ok":
        raise NotRun(r.get("reason") or "no answer")
    if r.get("stopped") == FULL:
        r["stopped"] = None
    r["notes"] = notes
    return r


FULL = "observer: enough seen"      # lean/AIRLean/Nan/Run.lean `fullMark`


def value(j):
    """A register value of leaneval's answer (`BirthRun.valJson`): a float, an integer, a tuple
    of lanes, or None."""
    if j is None:
        return None
    if j and isinstance(j[0], str):
        return unbits(j[1]) if j[0] == "f" else j[1]
    return tuple(value(x) for x in j)
