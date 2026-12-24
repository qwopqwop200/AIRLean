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
from collections.abc import Mapping
from pathlib import Path

from airlean.dispatch import CONFIRMED, DEFINITE
from airlean.errors import ToolError
from airlean.lean import exe as leanexe
from airlean.lean import verdict

ENV = "AIRLEAN_SEAL_LOG"
NONCE_ENV = "AIRLEAN_SEAL_NONCE"
REQUIRE_NONCE_ENV = "AIRLEAN_SEAL_REQUIRE_NONCE"
_TRUTHY = frozenset({"1", "true", "yes", "on"})


def require_session_nonce(env: Mapping[str, str] | None = None) -> bool:
    """True when `AIRLEAN_SEAL_REQUIRE_NONCE` is enabled in `env` (default: `os.environ`)."""
    src = os.environ if env is None else env
    return (src.get(REQUIRE_NONCE_ENV) or "").strip().lower() in _TRUTHY


def active() -> str | None:
    """The active seal log path of this run, or None outside a seal session."""
    return os.environ.get(ENV) or None


def active_nonce() -> str | None:
    """The active seal session nonce (`AIRLEAN_SEAL_NONCE`), or None when unset."""
    return os.environ.get(NONCE_ENV) or None


@contextlib.contextmanager
def session(nonce: str | None = None):
    """Create a fresh per-run seal log, export `AIRLEAN_SEAL_LOG` (and optional
    `AIRLEAN_SEAL_NONCE` when `nonce` is provided) for all child Lean deciders, and clean up the
    temporary file and session-scoped Lean processes on exit.

    When `AIRLEAN_SEAL_REQUIRE_NONCE=1` is set, raises `ToolError` if no non-empty session nonce
    is supplied or inherited via `AIRLEAN_SEAL_NONCE`.
    """
    prev = os.environ.get(ENV)
    prev_nonce = os.environ.get(NONCE_ENV)
    eff_nonce = (nonce if nonce is not None else prev_nonce) or None
    if require_session_nonce() and not eff_nonce:
        raise ToolError(
            f"{REQUIRE_NONCE_ENV} is set, but no seal session nonce ({NONCE_ENV}) was provided"
        )
    with tempfile.TemporaryDirectory(prefix="airlean-seal-") as tmp:
        log_path = Path(tmp) / "seals.jsonl"
        log_path.touch()
        os.environ[ENV] = str(log_path)
        if nonce is not None:
            if nonce:
                os.environ[NONCE_ENV] = nonce
            else:
                os.environ.pop(NONCE_ENV, None)
        try:
            yield log_path
        finally:
            if prev is None:
                os.environ.pop(ENV, None)
            else:
                os.environ[ENV] = prev
            if nonce is not None:
                if prev_nonce is None:
                    os.environ.pop(NONCE_ENV, None)
                else:
                    os.environ[NONCE_ENV] = prev_nonce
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
    out = {
        "kind": getattr(f, "kind", ""),
        "tier": getattr(f, "tier", ""),
        "kernel": getattr(f, "kernel", ""),
        "line": getattr(f, "line", None),
        "thread": getattr(f, "thread", None),
        "details": det,
    }
    nonce = det.get("nonce") or active_nonce()
    if isinstance(nonce, str) and nonce:
        out["nonce"] = nonce
    dk = det.get("dispatch_key")
    if isinstance(dk, str) and dk:
        out["dispatch_key"] = dk
    return out


def verify_dict_records(records: list[dict], seal_log: Path | str, *, source: str,
                        kind_fn=None, nonce: str | None = None) -> None:
    """Verify in Lean (`verdictcheck` `verify_seals`) that every CONFIRMED/DEFINITE dict record
    from a non-pipeline entry point (`large-stride`, `targets.triage`, `ggml_audit`, `random-ops`)
    has a matching seal record in `seal_log`."""
    claims = []
    eff_nonce = nonce if nonce is not None else active_nonce()
    if require_session_nonce() and not eff_nonce:
        raise ToolError(
            f"{REQUIRE_NONCE_ENV} is set, but no seal session nonce ({NONCE_ENV}) is active"
        )
    for r in records:
        t = str(r.get("tier") or "").lower()
        if t not in (CONFIRMED, DEFINITE):
            continue
        det = dict(r.get("details") or {})
        det.setdefault("source", source)
        det.setdefault("observed", source)
        kind = kind_fn(r) if kind_fn is not None else str(r.get("kind") or source)
        claim = {
            "kind": kind,
            "tier": t,
            "kernel": str(r.get("kernel") or ""),
            "line": r.get("line"),
            "thread": r.get("thread"),
            "details": det,
        }
        rec_nonce = r.get("nonce") or det.get("nonce") or eff_nonce
        if isinstance(rec_nonce, str) and rec_nonce:
            claim["nonce"] = rec_nonce
        dk = r.get("dispatch_key") or det.get("dispatch_key")
        if isinstance(dk, str) and dk:
            claim["dispatch_key"] = dk
        claims.append(claim)
    if not claims:
        return
    req = {
        "op": "verify_seals",
        "seal_log": str(seal_log),
        "findings": claims,
    }
    if eff_nonce:
        req["nonce"] = eff_nonce
    ans = verdict.decide("the verdict seal log", req)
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


def verify_seals(findings: list, seal_log: Path | str, *, nonce: str | None = None) -> None:
    """Verify in Lean (`verdictcheck` `verify_seals`) that every CONFIRMED/DEFINITE finding in
    `findings` is backed by a matching decision record in `seal_log`. Raises ToolError (exit 4)
    if any strong finding is unsealed."""
    strong = [f for f in findings if getattr(f, "tier", None) in (CONFIRMED, DEFINITE)]
    if not strong:
        return
    eff_nonce = nonce if nonce is not None else active_nonce()
    if require_session_nonce() and not eff_nonce:
        raise ToolError(
            f"{REQUIRE_NONCE_ENV} is set, but no seal session nonce ({NONCE_ENV}) is active"
        )
    req = {
        "op": "verify_seals",
        "seal_log": str(seal_log),
        "findings": [_claim(f) for f in strong],
    }
    if eff_nonce:
        req["nonce"] = eff_nonce
    ans = verdict.decide("the verdict seal log", req)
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
