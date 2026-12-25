"""Exit codes of the airlean CLI and errors mapping to them (docs/usage.md#exit-codes)."""
from __future__ import annotations

from collections.abc import Collection, Iterable
from dataclasses import dataclass, field
from typing import Any

CONFIRMED, DEFINITE, SUSPECT = "confirmed", "definite", "suspect"
OK, FINDINGS, USAGE, UNTRUSTED, TOOL = 0, 1, 2, 3, 4
FAIL_ON = frozenset({CONFIRMED, DEFINITE})

__all__ = [
    "FAIL_ON", "FINDINGS", "OK", "RunStatus", "TOOL", "ToolError",
    "UNTRUSTED", "USAGE", "UsageError", "exit_code", "incomplete_stages",
]


class UsageError(Exception):
    """Bad argument or configuration: exit 2."""


class ToolError(Exception):
    """Missing/stale tool or Lean decider error: exit 4."""


@dataclass
class RunStatus:
    """Non-fatal run issues limiting result trust (findings still win with exit 1)."""

    tool_failures: list[str] = field(default_factory=list)
    untrusted: list[str] = field(default_factory=list)
    interrupted: bool = False

    def notes(self) -> list[str]:
        out = [f"tool failure: {r}" for r in self.tool_failures] + [f"run not trustworthy: {r}" for r in self.untrusted]
        if self.interrupted:
            out.append("run not trustworthy: interrupted before analysis finished")
        return out


def incomplete_stages(checks: dict[str, str] | None) -> list[str]:
    return [f"{s}={st}" for s, st in sorted((checks or {}).items()) if st in ("incomplete", "not_run")]


def exit_code(
    findings: Iterable[Any],
    status: RunStatus | None = None,
    fail_on: Collection[str] = FAIL_ON,
    *,
    checks: dict[str, str] | None = None,
    strict_complete: bool = False,
) -> int:
    """Exit code of a finished run: 1, 4, 3, or 0 (first matching wins)."""
    if any(f.tier in fail_on and not (f.details or {}).get("suppressed") for f in findings):
        return FINDINGS
    if status and status.tool_failures:
        return TOOL
    if (status and (status.untrusted or status.interrupted)) or (strict_complete and incomplete_stages(checks)):
        return UNTRUSTED
    return OK
