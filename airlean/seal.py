"""Verdict seal log (`AIRLEAN_SEAL_LOG`, lean/AIRLean/Verdict/Seal.lean).

Every Lean decider appends a JSON seal record to the file named by `AIRLEAN_SEAL_LOG` whenever
it decides a CONFIRMED or DEFINITE verdict. `analyze.run_pipeline` opens a fresh seal log for
the run (`session()`) and asks `verdictcheck` (`verify_seals`) at the end of the run to verify
that every CONFIRMED/DEFINITE finding in the report has a matching seal record from its
authorized Lean decider. Any unsealed CONFIRMED/DEFINITE finding raises ToolError (exit 4).
"""
from __future__ import annotations

import contextlib
import os
import tempfile
from pathlib import Path
from typing import Optional

from . import leanexe, verdict
from .dispatch import CONFIRMED, DEFINITE
from .errors import ToolError

ENV = "AIRLEAN_SEAL_LOG"


def active() -> Optional[str]:
    """The active seal log path of this run, or None outside a seal session."""
    return os.environ.get(ENV) or None


@contextlib.contextmanager
def session():
    """Create a fresh per-run seal log, export `AIRLEAN_SEAL_LOG` for all child Lean deciders,
    and clean up the temporary file and session-scoped Lean processes on exit."""
    prev = os.environ.get(ENV)
    with tempfile.TemporaryDirectory(prefix="airlean-seal-") as tmp:
        log_path = Path(tmp) / "seals.jsonl"
        log_path.touch()
        os.environ[ENV] = str(log_path)
        try:
            yield log_path
        finally:
            if prev is None:
                os.environ.pop(ENV, None)
            else:
                os.environ[ENV] = prev
            leanexe.close_seal(str(log_path))


def _claim(f) -> dict:
    det = dict(getattr(f, "details", None) or {})
    return {
        "kind": getattr(f, "kind", ""),
        "tier": getattr(f, "tier", ""),
        "kernel": getattr(f, "kernel", ""),
        "line": getattr(f, "line", None),
        "thread": getattr(f, "thread", None),
        "details": det,
    }


def verify_seals(findings: list, seal_log: Path | str) -> None:
    """Verify in Lean (`verdictcheck` `verify_seals`) that every CONFIRMED/DEFINITE finding in
    `findings` is backed by a matching decision record in `seal_log`. Raises ToolError (exit 4)
    if any strong finding is unsealed."""
    strong = [f for f in findings if getattr(f, "tier", None) in (CONFIRMED, DEFINITE)]
    if not strong:
        return
    ans = verdict.decide("the verdict seal log", {
        "op": "verify_seals",
        "seal_log": str(seal_log),
        "findings": [_claim(f) for f in strong],
    })
    if not ans.get("ok"):
        bad = ans.get("unsealed") or []
        desc = ", ".join(
            f"{b.get('tier', '').upper()} {b.get('kind', '')} ({b.get('source', '')}) in "
            f"{b.get('kernel', '')}"
            + (f" line {b['line']}" if b.get("line") is not None else "")
            for b in bad[:5]
        )
        more = f" (+{len(bad) - 5} more)" if len(bad) > 5 else ""
        raise ToolError(
            f"unsealed CONFIRMED/DEFINITE finding(s) have no matching Lean decision record: "
            f"{desc}{more}"
        )
