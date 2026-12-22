"""Lean decides the CONFIRMED verdicts that rest on GPU observations alone
(docs/lean.md "CONFIRMED from GPU observations").

A GPU-only library error, a worker that dies on a case, a violated metamorphic relation, wrong
replicated rows, a large-stride probe, a large-tensor test and a ggml test-harness outcome are
CONFIRMED by what the GPU did, with no model of the kernel. Each producer sends the observations
its tier rests on to `verdictcheck` (`{"op": "observed", "path": ...}`,
lean/AIRLean/Verdict/Observed.lean), which answers which conditions of the path's rule fail.
The finding stays CONFIRMED only when Lean finds every condition met (details.lean =
"verified: verdictcheck <path>"), else it is SUSPECT. A missing or stale verdictcheck, or one
that fails, is a tool failure (ToolError, exit 4).
"""
from __future__ import annotations

from airlean.lean import verdict


def ggml_obs(rec, tol: float, rowset: bool) -> dict:
    """The observations of one ggml harness record (classify.Record) that its outcome kind, its
    location and whether its case is a large-offset one rest on."""
    return {"timed_out": rec.timed_out, "phase": rec.last_phase, "result": rec.result,
            "abort_msg": rec.abort_msg, "logs": rec.logs, "spec": rec.spec, "crash_sig": rec.crash_sig,
            "returncode": rec.returncode, "cpu_check": rec.cpu_check, "tol": tol, "rowset": rowset}


def decide(path: str, obs: dict) -> tuple:
    """(stays CONFIRMED, details.lean) for a finding its producer made CONFIRMED from the
    observations `obs` of `path`, as verdictcheck decides (ToolError when it cannot)."""
    req = verdict.jsonable(dict(obs, op="observed", path=path))
    got = verdict.decide(f"the {path} observations", req)
    if got.get("confirmed") is True:
        return True, f"verified: verdictcheck {path}"
    return False, f"refuted: {', '.join(got.get('missing') or ['?'])} does not hold"


def check(rec: dict, path: str, obs: dict) -> None:
    """A CONFIRMED record (tier in either case) stays CONFIRMED only when Lean decides it from
    `obs` (decide); otherwise SUSPECT with details.lean and lean_tier."""
    t = str(rec.get("tier", ""))
    if t.lower() != "confirmed":
        return
    ok, text = decide(path, obs)
    rec["details"] = dict(rec.get("details") or {}, lean=text)
    if not ok:
        rec["tier"] = "SUSPECT" if t.isupper() else "suspect"
        rec["details"]["lean_tier"] = t
        rec["reason"] = (rec.get("reason") or "") + f"; SUSPECT: Lean {text}"
