"""Exit codes of the airlean command line and the errors that map to them (docs/usage.md#exit-codes).

The first matching code wins: 2 usage error, 1 findings at or above the fail-on tiers, 4 AIRLean
could not do its job, 3 the recorded run is not trustworthy, else 0. A usage error stops the run
before anything is analysed, so `cli.main` decides 2 from `UsageError`; `exit_code` decides the
rest from a finished run.
"""
from __future__ import annotations

from collections.abc import Collection, Iterable
from dataclasses import dataclass, field
from typing import Any

CONFIRMED, DEFINITE, SUSPECT = "confirmed", "definite", "suspect"

OK, FINDINGS, USAGE, UNTRUSTED, TOOL = 0, 1, 2, 3, 4

FAIL_ON = frozenset({CONFIRMED, DEFINITE})

__all__ = [
    "FAIL_ON",
    "FINDINGS",
    "Interrupted",
    "OK",
    "RunStatus",
    "TOOL",
    "ToolError",
    "UNTRUSTED",
    "USAGE",
    "Unsupported",
    "UsageError",
    "check_names",
    "exit_code",
    "incomplete_stages",
]


class UsageError(Exception):
    """A bad argument found after parsing, e.g. an unknown name: exit 2."""


class ToolError(Exception):
    """AIRLean could not do its job and stopped, e.g. a needed tool is missing: exit 4."""


class Unsupported(Exception):
    """A kernel or launch outside what AIRLean models (fail closed: not analysed, with the
    reason), e.g. a call through a visible function table entry the recording did not set."""


class Interrupted(BaseException):
    """SIGINT or SIGTERM while `airlean-bin` / the native analysis pipeline runs: analysis stops
    and reports the findings of the launches analysed so far, marked partial (exit 3, unless a
    finding gives 1). Not an Exception: no `except Exception` may swallow it."""


@dataclass
class RunStatus:
    """Problems that do not stop the run but limit what its result means, one reason each.
    Findings at or above the fail-on tiers still win (exit 1): a GPU bug can be what crashed
    the program."""
    tool_failures: list[str] = field(default_factory=list)  # exit 4, e.g. a worker pool died
    untrusted: list[str] = field(default_factory=list)      # exit 3, e.g. the program crashed
    interrupted: bool = False   # the native analysis pipeline was interrupted before completion

    def notes(self) -> list[str]:
        out = ([f"tool failure: {r}" for r in self.tool_failures]
               + [f"run not trustworthy: {r}" for r in self.untrusted])
        if self.interrupted:
            out.append("run not trustworthy: interrupted before analysis finished")
        return out


def incomplete_stages(checks: dict[str, str] | None) -> list[str]:
    """Return sorted `stage=status` labels for any active stage in `checks` whose status is
    `"incomplete"` or `"not_run"` (as opposed to `"passed"`, `"failed"`, or `"not_requested"`)."""
    if not checks:
        return []
    return [f"{stage}={st}" for stage, st in sorted(checks.items()) if st in ("incomplete", "not_run")]


def exit_code(
    findings: Iterable[Any],
    status: RunStatus | None = None,
    fail_on: Collection[str] = FAIL_ON,
    *,
    checks: dict[str, str] | None = None,
    strict_complete: bool = False,
) -> int:
    """Exit code of a finished run: 1, 4, 3 or 0, the first that applies. A finding marked
    suppressed by Lean's suppression rules (`lean/AIRLean/Native/Pipeline.lean`, exposed as
    `details.suppressed`) does not count.

    When `strict_complete=True` and `checks` is provided, any active stage whose status is
    `"incomplete"` or `"not_run"` returns `UNTRUSTED` (3) so incomplete runs cannot exit 0
    silently.
    """
    if any(f.tier in fail_on and not (f.details or {}).get("suppressed") for f in findings):
        return FINDINGS
    if status and status.tool_failures:
        return TOOL
    if status and (status.untrusted or status.interrupted):
        return UNTRUSTED
    if strict_complete and incomplete_stages(checks):
        return UNTRUSTED
    return OK


def check_names(what: str, given, valid, match=None) -> None:
    """Raise UsageError for the names in `given` that are not in `valid` (with `match`: for
    which match(name) is false), listing the valid names. A typo must not give an empty run."""
    bad = [x for x in given if not (match(x) if match else x in valid)]
    if not bad:
        return
    valid = sorted(valid)
    if len(valid) > 30:     # a long list is noise: name the closest ones
        import difflib
        near = sorted({m for x in bad for m in difflib.get_close_matches(x, valid, n=5)})
        listed = (f"did you mean: {', '.join(near)}? " if near else "") + f"({len(valid)} valid names)"
    else:
        listed = "valid: " + ", ".join(valid)
    raise UsageError(f"unknown {what}: {', '.join(bad)}; {listed}")
