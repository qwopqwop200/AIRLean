"""Thin persistent JSON-RPC client for `airlean-bin wavecheck` (Waves 1-9).

Routes Wave 1-9 decision, audit, extraction, reduction, and litmus-generation
requests through the persistent compiled native Lean binary (`airlean-bin wavecheck`)
via `airlean.lean.exe.ask_json`, eliminating `lake env lean --stdin` overhead.
"""
from __future__ import annotations

from typing import Any

from airlean.errors import ToolError
from airlean.lean import exe as leanexe

EXE_NAME = "wavecheck"
WHAT = "Wave 1-9 Lean checks"


def _jsonable(x: Any) -> Any:
    """Convert Python values (tuples, sets, numpy scalars) to JSON-serializable objects."""
    if x is None or isinstance(x, (bool, int, float, str)):
        return x
    if isinstance(x, dict):
        return {str(k): _jsonable(v) for k, v in x.items()}
    if isinstance(x, (list, tuple)):
        return [_jsonable(v) for v in x]
    if isinstance(x, (set, frozenset)):
        return sorted((_jsonable(v) for v in x), key=repr)
    if hasattr(x, "item"):
        return _jsonable(x.item())
    return str(x)


def ask_batch(requests: list[dict[str, Any]], *, timeout: float | None = 600, check_error: bool = True) -> list[dict]:
    """Send a batch of JSON requests to persistent `airlean-bin wavecheck`."""
    if not requests:
        return []
    payloads = [_jsonable(r) for r in requests]
    out = leanexe.ask_json(EXE_NAME, WHAT, payloads, timeout=timeout)
    if check_error:
        for req, ans in zip(payloads, out, strict=False):
            if isinstance(ans, dict) and "error" in ans:
                op = req.get("op", "<unknown>")
                raise ToolError(f"wavecheck op {op!r} failed: {str(ans['error'])[:300]}")
    return out


def ask(op: str, *, timeout: float | None = 600, check_error: bool = True, **payload: Any) -> dict[str, Any]:
    """Send one `{"op": op, ...payload}` request to persistent `airlean-bin wavecheck`."""
    req = {"op": op, **payload}
    return ask_batch([req], timeout=timeout, check_error=check_error)[0]


def ping(*, timeout: float | None = 60) -> list[str]:
    """Return the self-discovered list of supported `wavecheck` op names."""
    res = ask("ping", timeout=timeout)
    return list(res.get("ops") or [])
