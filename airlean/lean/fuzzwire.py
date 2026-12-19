"""Shared wire codec and runner for `fuzzcheck` (`airlean-bin`) (`lean/AIRLean/Fuzz/Check.lean`).

Kept in core `airlean/` so `airlean.opcheck` can call `fuzzcheck` inside a slim wheel install
without bundling the dev fuzzer package (`airlean.fuzz`).
"""
from __future__ import annotations

import struct

import numpy as np

from airlean.errors import ToolError
from airlean.lean import exe as leanexe

MAX_VALUES = 1 << 18   # input values per element (larger elements are not checked)
INTS = ("int8", "int16", "int32", "int64", "uint8", "uint16", "uint32", "uint64")


def hx(v) -> str:
    return struct.pack(">d", float(v)).hex()


def hxs(a) -> str:
    return ",".join(hx(v) for v in np.asarray(a, np.float64).reshape(-1))


def ints(a) -> str:
    return ",".join(str(int(v)) for v in np.asarray(a).reshape(-1))


def run(lines: list) -> list:
    """Answers of fuzzcheck to the request lines: dicts (verdict, why, lo, hi, bound, and cpu,
    the verdict on the CPU's value, when the request has one)."""
    if not lines:
        return []
    out = []
    try:
        for line in leanexe.run("fuzzcheck", lines, timeout=600):
            head, _, why = line.partition(" why=")
            t = head.split()
            if t[1] not in ("confirmed", "within", "unchecked"):
                raise ValueError(f"answer {line[:200]!r}")
            d = {"verdict": t[1], "why": why}
            for kv in t[2:]:
                k, _, v = kv.partition("=")
                if k == "cpu":
                    if v not in ("confirmed", "within", "unchecked"):
                        raise ValueError(f"answer {line[:200]!r}")
                    d[k] = v
                else:
                    d[k] = struct.unpack(">d", bytes.fromhex(v))[0]
            out.append(d)
    except (OSError, leanexe.LeanError, ValueError, IndexError, struct.error) as e:
        raise ToolError(f"fuzzcheck failed ({type(e).__name__}: {e})") from None
    return out
