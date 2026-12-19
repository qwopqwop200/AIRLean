"""The rule ids every DEFINITE and CONFIRMED finding names, with their basis: Lean's table
(lean/AIRLean/Verdict/RuleIds.lean `ruleIds`), read from verdictcheck."""
from __future__ import annotations

import functools


@functools.cache
def rule_ids() -> dict:
    """id -> basis."""
    from airlean.lean import verdict
    return dict(verdict.decide("the rule ids", {"op": "tables"})["rule_ids"])
