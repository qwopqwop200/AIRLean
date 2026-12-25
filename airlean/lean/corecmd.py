"""Persistent JSON-RPC client for compiled `airlean-bin` core native subcommands.

Subcommands served natively by compiled Lean 4 (zero interpreted Lean subprocesses, zero ObjC):
- `reportcmd`: SARIF/JUnit/GitHub/Markdown/Xcode/HTML/TOML, OSV, diff, report-lint, diagnostics
- `enginecmd`: shard merge, TOML config, sampling, findings grouping/fingerprinting/telemetry
- `reccmd`: recording-v2 validation, info/kernels/stream, deterministic redaction
- `hazardextcmd`: JSONL trace extraction, Clang ABI parsing, auto-harness/FC matrix
- `explainperfcmd`: CPU-IR normalization, explain causal slice, advisory patch gen, perf diff
- `utilcmd`: project init, mutant generation/classification, cache keys, CLI formatting
"""
from __future__ import annotations

from typing import Any

from airlean.errors import ToolError
from airlean.lean import exe as leanexe

CORE_CMDS = frozenset({
    "reportcmd",
    "enginecmd",
    "reccmd",
    "hazardextcmd",
    "explainperfcmd",
    "utilcmd",
})


def ask(cmd: str, op: str, **payload: Any) -> dict[str, Any]:
    """Send one JSON-RPC request `{"op": op, ...}` to compiled `airlean-bin <cmd>`."""
    if cmd not in CORE_CMDS:
        raise ValueError(f"unknown corecmd '{cmd}' (expected one of {sorted(CORE_CMDS)})")
    req = {"op": op, **payload}
    answers = leanexe.ask_json(cmd, f"{cmd}:{op}", [req])
    if not answers:
        raise ToolError(f"{cmd} returned no answer for op '{op}'")
    ans = answers[0]
    if not isinstance(ans, dict):
        raise ToolError(f"{cmd} returned non-object answer for op '{op}': {ans!r}")
    if "error" in ans and ans.get("ok") is not True:
        raise ToolError(f"{cmd} op '{op}' failed: {ans['error']}")
    return ans


def ask_batch(cmd: str, requests: list[dict[str, Any]]) -> list[dict[str, Any]]:
    """Send a batch of JSON-RPC requests to compiled `airlean-bin <cmd>`."""
    if cmd not in CORE_CMDS:
        raise ValueError(f"unknown corecmd '{cmd}'")
    if not requests:
        return []
    return leanexe.ask_json(cmd, f"{cmd}:batch({len(requests)})", requests)


def ping(cmd: str) -> list[str]:
    """Return the list of ops advertised by compiled `airlean-bin <cmd>`."""
    ans = ask(cmd, "ping")
    ops = ans.get("ops")
    return [str(x) for x in ops] if isinstance(ops, list) else []
