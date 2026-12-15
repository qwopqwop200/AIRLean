"""The former Python forms of the candidates and selections Lean now decides
(lean/AIRLean/Verdict/Select.lean): the references of tests/test_select.py."""
from __future__ import annotations

from airlean.dispatch import CONFIRMED, DEFINITE, SUSPECT, finding_order, tier_rank

GRID_AXIS_WRAP = 1 << 32


def grid_losses(grid, tpt, kind) -> list:
    """(axis, threads, threadgroups executed, threadgroups launched) of every grid axis whose
    thread count reaches GRID_AXIS_WRAP (pipeline.grid_losses)."""
    grid, tpt = [int(x) for x in grid], [int(x) for x in tpt]
    tpg = grid if kind == "threads" else [g * t for g, t in zip(grid, tpt)]
    tpt3 = (tpt + [1, 1, 1])[:3]
    return [("xyz"[k], n, -(-(n % GRID_AXIS_WRAP) // max(1, tpt3[k])), -(-n // max(1, tpt3[k])))
            for k, n in enumerate(tpg[:3]) if n >= GRID_AXIS_WRAP]


def merge_findings(findings, key=lambda f: f.key()) -> list:
    """dispatch.merge_findings: one finding per key, the stronger tier wins; among equal tiers
    the witness with the smallest dispatch key. Returned in finding_order."""
    best = {}
    for f in findings:
        k = key(f)
        if k not in best or finding_order(f) < finding_order(best[k]):
            best[k] = f
    return sorted(best.values(), key=finding_order)


def strongest_by_rank(findings, key) -> list:
    """hazard/races.py's merge of the access-set runs' races: the first of the strongest tier."""
    best = {}
    for f in findings:
        k = key(f)
        if k not in best or tier_rank(f.tier) < tier_rank(best[k].tier):
            best[k] = f
    return list(best.values())


def merge_new(old: list, new: list) -> tuple:
    """analyze.run_diffexec's merge of stage D's findings."""
    have: dict = {}
    for f in old:
        have[f.key()] = min(have.get(f.key(), 9), tier_rank(f.tier))
    won = [f for f in merge_findings(new) if tier_rank(f.tier) < have.get(f.key(), 9)]
    beaten = {f.key() for f in won}
    return [f for f in old if f.key() not in beaten], won


def cap_tier(tier: str, capped: bool) -> str:
    """pipeline.cap_apple and analyze._hazard's lost-events cap."""
    return SUSPECT if capped and tier in (CONFIRMED, DEFINITE) else tier


def multi_fill(defs: list, runs: list) -> list:
    """leanstageb.multi_fill's decision: (outcome per fill, tier) of each DEFINITE (kind, line);
    runs: per fill None (the budget was used up) or (stop reason or None, [(kind, line, tier)])."""
    out = []
    for kind, line in defs:
        os = []
        for r in runs:
            if r is None:
                os.append("not reached: time limit")
                continue
            stop, found = r
            t = {(k, ln): tier for k, ln, tier in found}.get((kind, line))
            os.append("same" if t == DEFINITE else f"not reached: {stop}" if stop
                      else "suspect" if t == SUSPECT else "absent")
        out.append((os, DEFINITE if set(os) == {"same"} else SUSPECT))
    return out
