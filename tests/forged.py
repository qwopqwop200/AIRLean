"""Hand-made findings for tests of what comes after the analysis (reports, exit codes,
baselines). A CONFIRMED/DEFINITE finding keeps its tier only when a Lean checker decided it
(airlean.findings.lean_gap): `fault` gives one the evidence of a stage-B fault that airlean-check
replayed (airlean.verify.replayed, lean_replay)."""
from airlean.dispatch import Finding

THREAD = ((0, 0, 0), (1, 0, 0))
RULES = {"race": "race-device"}


def fault(kind: str, tier: str, kernel: str, message: str, **kw) -> Finding:
    """Finding(kind, tier, kernel, message, **kw) as stage B gives it after Lean's replay."""
    kw.setdefault("thread", THREAD)
    kw["details"] = dict(kw.get("details") or {}, rule=RULES.get(kind, "out-of-bounds"),
                         lean="verified: replay (test)")
    return Finding(kind, tier, kernel, message, **kw)
