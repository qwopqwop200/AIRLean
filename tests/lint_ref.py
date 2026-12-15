"""The former Python scan of the float-CAS lint (airlean/air/lint.py before Lean applied it):
the reference of the differential test (tests/test_air_lint.py) of the rule Lean now applies
(lean/AIRLean/Verdict/Lint.lean `findings`)."""
from __future__ import annotations

import re

_DEF = re.compile(r"^define [^@]*@([\w.$\"]+)\(", re.M)
_CAS = re.compile(r"^\s*(%[\w.]+) = (?:tail |musttail |notail )?call (?:\w+ )*float @air\.atomic\.[\w.]*cmpxchg[\w.]*\.f32\(")
# only an equality test can decide whether the exchange succeeded (`une`/`one`: the loop's
# negated form); an ordering test of the returned value is the loop's own condition
_FCMP = re.compile(r"^\s*(%[\w.]+) = fcmp (?:\w+ )*(oeq|ueq|one|une) float (%[\w.]+|[^,]+), (%[\w.]+|[^,\s]+)"
                   r"(?:, !.*)?\s*$")     # metadata attachments (`, !dbg !12`) are allowed
_BR = re.compile(r"^\s*br i1 (%[\w.]+),")


def _functions(text: str):
    """(name, first line number (1-based), lines) of every function definition."""
    lines = text.split("\n")
    out = []
    cur = None
    for i, l in enumerate(lines):
        m = _DEF.match(l)
        if m:
            cur = [m.group(1).strip('"'), i + 1, []]
            out.append(cur)
        if cur is not None:
            cur[2].append(l)
            if l.startswith("}"):
                cur = None
    return out


def cas_compares(text: str) -> list:
    """(function, fcmp line, predicate, cmpxchg line) of every equality compare of a float
    compare-exchange result that decides a branch, in text order."""
    out = []
    for name, first, body in _functions(text):
        cas = {}
        fc = {}
        for k, l in enumerate(body):
            m = _CAS.match(l)
            if m:
                cas[m.group(1)] = first + k
                continue
            m = _FCMP.match(l)
            if m and (m.group(3) in cas or m.group(4) in cas):
                fc[m.group(1)] = (first + k, m.group(2), cas[m.group(3) if m.group(3) in cas else m.group(4)])
                continue
            m = _BR.match(l)
            if m and m.group(1) in fc:
                out.append((name, *fc[m.group(1)]))
    return out
