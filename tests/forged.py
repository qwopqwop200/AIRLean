"""Hand-made findings for tests of what comes after the analysis (reports, exit codes,
baselines). A CONFIRMED/DEFINITE finding keeps its tier only when a Lean checker decided it
(airlean.engine.findings.lean_gap): `fault` gives one the evidence of a stage-B fault that airlean-check
replayed (airlean.engine.verify.replayed, lean_replay)."""
from airlean.dispatch import Finding

THREAD = ((0, 0, 0), (1, 0, 0))
RULES = {"race": "race-device"}


def fault(kind: str, tier: str, kernel: str, message: str, **kw) -> Finding:
    """Finding(kind, tier, kernel, message, **kw) as stage B gives it after Lean's replay."""
    kw.setdefault("thread", THREAD)
    kw["details"] = dict(kw.get("details") or {}, rule=RULES.get(kind, "out-of-bounds"),
                         lean="verified: replay (test)")
    return Finding(kind, tier, kernel, message, **kw)


def allow_forged(monkeypatch) -> None:
    """Allow hand-made `fault()` findings through analyze.run_pipeline's verdict-seal check in
    tests that stub out analyze_dispatches / _sem_one to test downstream reporting or exit codes."""
    from airlean import analyze
    monkeypatch.setattr(analyze, "verify_seals", lambda findings, seal_log: None)
