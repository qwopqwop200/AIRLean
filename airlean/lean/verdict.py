"""Lean decides the verdict rules (docs/lean.md, "Verdict rules").

`verdictcheck` (`airlean-bin`, lean/Cmd/VerdictCheck.lean, lean/AIRLean/Verdict/) evaluates the tier
guards, the preview gate and the known-bug labels of airlean/engine/findings.py, stage D's decision
(airlean/gpu/diffexec.py), stage A's rules (airlean/gpu/check.py), the float-CAS lint
(airlean/air/lint.py) and the CONFIRMED verdicts from GPU observations (airlean/lean/observed.py):
Python collects the observations, sends them as JSON lines and reads one answer per line.
There is no Python form of these rules: an executable that is not built or is stale, a crash,
a timeout or an answer that is not JSON is a tool failure (ToolError, exit 4).

AIRLEAN_VERDICT_DUMP=<file> appends every request to <file> (one JSON line each), to collect
the requests of a whole test run.
"""
from __future__ import annotations

import json
import os

from airlean.errors import ToolError
from airlean.lean import exe as leanexe

DUMP = "AIRLEAN_VERDICT_DUMP"


def jsonable(x):
    """x as JSON values: tuples and sets as lists, numpy scalars as numbers, anything else
    unknown as its str. An infinite or NaN float stays one: json.dumps writes it as NaN,
    Infinity or -Infinity, which verdictcheck reads as its str (lean/AIRLean/Verdict/JsonLax.lean)."""
    if x is None or isinstance(x, (bool, int, float, str)):
        return x
    if isinstance(x, dict):
        return {str(k): jsonable(v) for k, v in x.items()}
    if isinstance(x, (list, tuple)):
        return [jsonable(v) for v in x]
    if isinstance(x, (set, frozenset)):
        return sorted((jsonable(v) for v in x), key=repr)
    if hasattr(x, "item"):                  # numpy scalar
        return jsonable(x.item())
    return str(x)


def ask(requests: list) -> list:
    """verdictcheck's answer to each request (a dict; {"error": ...} for a request it rejects).
    ToolError when it is not built or is stale, or when it fails."""
    if not requests:
        return []
    requests = [jsonable(r) for r in requests]
    if dump := os.environ.get(DUMP):
        with open(dump, "a") as fh:
            fh.write("".join(json.dumps(r) + "\n" for r in requests))
    return leanexe.ask_json("verdictcheck", "the verdict rules", requests, timeout=600)


def answers(what: str, requests: list) -> list:
    """ask, where an answer {"error": ...} (a request verdictcheck rejects) is a tool failure
    too; what: what the requests decide, for the message."""
    out = ask(requests)
    for a in out:
        if "error" in a:
            raise ToolError(f"verdictcheck cannot decide {what}: {str(a['error'])[:300]}")
    return out


def decide(what: str, request: dict) -> dict:
    """verdictcheck's answer to one request (answers)."""
    return answers(what, [request])[0]
