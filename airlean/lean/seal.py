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

from airlean.dispatch import CONFIRMED, DEFINITE
from airlean.errors import ToolError
from airlean.lean import exe as leanexe
from airlean.lean import verdict

ENV = "AIRLEAN_SEAL_LOG"


def active() -> str | None:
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


@contextlib.contextmanager
def ensure_session():
    """Reuse the active `AIRLEAN_SEAL_LOG` if already inside a `session()`, or open a fresh one.
    Yields `(log_path, owned)` so standalone non-pipeline entry points always verify seals."""
    cur = active()
    if cur:
        yield Path(cur), False
        return
    with session() as log_path:
        yield log_path, True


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


def verify_dict_records(records: list[dict], seal_log: Path | str, *, source: str,
                        kind_fn=None) -> None:
    """Verify in Lean (`verdictcheck` `verify_seals`) that every CONFIRMED/DEFINITE dict record
    from a non-pipeline entry point (`large-stride`, `targets.triage`, `ggml_audit`, `random-ops`)
    has a matching seal record in `seal_log`."""
    claims = []
    for r in records:
        t = str(r.get("tier") or "").lower()
        if t not in (CONFIRMED, DEFINITE):
            continue
        det = dict(r.get("details") or {})
        det.setdefault("source", source)
        det.setdefault("observed", source)
        kind = kind_fn(r) if kind_fn is not None else str(r.get("kind") or source)
        claims.append({
            "kind": kind,
            "tier": t,
            "kernel": str(r.get("kernel") or ""),
            "line": r.get("line"),
            "thread": r.get("thread"),
            "details": det,
        })
    if not claims:
        return
    ans = verdict.decide("the verdict seal log", {
        "op": "verify_seals",
        "seal_log": str(seal_log),
        "findings": claims,
    })
    if not ans.get("ok"):
        bad = ans.get("unsealed") or []
        desc = ", ".join(
            f"{b.get('tier', '').upper()} {b.get('kind', '')} ({b.get('source', '')})"
            for b in bad[:5]
        )
        more = f" (+{len(bad) - 5} more)" if len(bad) > 5 else ""
        raise ToolError(
            f"unsealed CONFIRMED/DEFINITE finding(s) have no matching Lean decision record: "
            f"{desc}{more}"
        )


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
