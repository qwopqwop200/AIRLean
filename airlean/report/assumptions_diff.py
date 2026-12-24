"""Dafny-style trust assumption footprint extraction and regression diffing (`--compare-assumptions`).

Extracts per-target `{assumption_id: trigger_state}` footprints from findings documents
(`details.trust.assumption_states` or top-level `assumptions`), compares a current run against a
committed baseline, and flags a regression whenever any new `.triggered` or `.violated` assumption
appears compared to the baseline.
"""
from __future__ import annotations

import json
from pathlib import Path
from typing import Any

from airlean.errors import UsageError

_STATE_RANK = {
    "not_triggered": 0,
    "unknown": 1,
    "triggered": 2,
    "violated": 3,
}


def normalize_trigger_state(raw: Any) -> str:
    """Normalize a JSON/Lean trigger state into `'not_triggered' | 'unknown' | 'triggered' | 'violated'`."""
    if raw is True:
        return "triggered"
    if raw is False:
        return "not_triggered"
    if raw is None:
        return "unknown"
    if isinstance(raw, str):
        s = raw.strip().lower().lstrip(".")
        if s in ("triggered", "true"):
            return "triggered"
        if s in ("not_triggered", "not-triggered", "nottriggered", "not_applicable", "notapplicable", "false"):
            return "not_triggered"
        if s == "violated":
            return "violated"
        if s in ("unknown", "null", ""):
            return "unknown"
        return s
    return "unknown"


def _merge_state(footprint: dict[str, dict[str, str]], target: str, aid: str, state: str) -> None:
    if not aid:
        return
    norm = normalize_trigger_state(state)
    bucket = footprint.setdefault(target, {})
    prev = bucket.get(aid)
    if prev is None or _STATE_RANK.get(norm, 1) > _STATE_RANK.get(prev, 1):
        bucket[aid] = norm


def _ingest_assumption_entry(footprint: dict[str, dict[str, str]], default_target: str, item: Any) -> None:
    if isinstance(item, str):
        _merge_state(footprint, default_target, item.strip(), "triggered")
        return
    if not isinstance(item, dict):
        return
    target = str(item.get("target") or item.get("kernel") or default_target)
    aid = str(item.get("id") or "").strip()
    if not aid:
        return
    if item.get("violated") is True:
        state = "violated"
    elif "state" in item:
        state = normalize_trigger_state(item.get("state"))
    else:
        state = normalize_trigger_state(item.get("triggered"))
    _merge_state(footprint, target, aid, state)


def extract_assumption_footprint(report: dict[str, Any]) -> dict[str, dict[str, str]]:
    """Extract per-target `{assumption_id: trigger_state}` maps from a findings report.

    Reads each finding's `details.trust.assumption_states` (falling back to `details.trust.assumptions`
    when `assumption_states` is absent) as well as any top-level `assumptions` block.
    """
    if not isinstance(report, dict):
        return {}
    footprint: dict[str, dict[str, str]] = {}

    for finding in report.get("findings") or ():
        if not isinstance(finding, dict):
            continue
        target = str(finding.get("kernel") or "<global>")
        details = finding.get("details")
        if not isinstance(details, dict):
            continue
        trust = details.get("trust")
        if not isinstance(trust, dict):
            continue
        states = trust.get("assumption_states")
        if isinstance(states, list):
            for item in states:
                _ingest_assumption_entry(footprint, target, item)
        elif isinstance(states, dict):
            for aid, raw_st in states.items():
                _merge_state(footprint, target, str(aid).strip(), normalize_trigger_state(raw_st))
        else:
            for aid in trust.get("assumptions") or ():
                if isinstance(aid, str) and aid.strip():
                    _merge_state(footprint, target, aid.strip(), "triggered")

    top = report.get("assumptions")
    if isinstance(top, dict):
        for key, val in top.items():
            if isinstance(val, dict):
                for aid, raw_st in val.items():
                    _merge_state(footprint, str(key), str(aid).strip(), normalize_trigger_state(raw_st))
            else:
                _merge_state(footprint, "<global>", str(key).strip(), normalize_trigger_state(val))
    elif isinstance(top, list):
        for item in top:
            _ingest_assumption_entry(footprint, "<global>", item)

    return {target: dict(sorted(amap.items())) for target, amap in sorted(footprint.items())}


def _normalize_footprint(fp: dict[str, Any]) -> dict[str, dict[str, str]]:
    if not isinstance(fp, dict):
        return {}
    if "findings" in fp or ("assumptions" in fp and isinstance(fp.get("assumptions"), (dict, list))):
        return extract_assumption_footprint(fp)
    out: dict[str, dict[str, str]] = {}
    for target, amap in fp.items():
        if not isinstance(amap, dict):
            continue
        for aid, raw_st in amap.items():
            _merge_state(out, str(target), str(aid).strip(), normalize_trigger_state(raw_st))
    return {target: dict(sorted(amap.items())) for target, amap in sorted(out.items())}


def compare_assumption_footprints(
    current: dict[str, Any],
    baseline: dict[str, Any],
) -> dict[str, Any]:
    """Compare current vs baseline per-target assumption footprints.

    Returns `{added_triggered, upgraded_to_triggered, violated, removed, regressed, current, baseline}`.
    `regressed` is True whenever any new `triggered` or `violated` assumption appears compared to
    the baseline (added triggered, upgraded from non-triggered/unknown to triggered, or newly violated).
    """
    cur = _normalize_footprint(current)
    base = _normalize_footprint(baseline)

    added_triggered: list[dict[str, Any]] = []
    upgraded_to_triggered: list[dict[str, Any]] = []
    violated: list[dict[str, Any]] = []
    removed: list[dict[str, Any]] = []

    all_targets = sorted(set(cur) | set(base))
    for target in all_targets:
        c_map = cur.get(target, {})
        b_map = base.get(target, {})
        for aid in sorted(set(c_map) | set(b_map)):
            in_cur = aid in c_map
            in_base = aid in b_map
            if in_cur and not in_base:
                st = c_map[aid]
                if st == "violated":
                    violated.append({"target": target, "id": aid, "from": None, "to": "violated"})
                elif st == "triggered":
                    added_triggered.append({"target": target, "id": aid, "state": "triggered"})
            elif not in_cur and in_base:
                removed.append({"target": target, "id": aid, "baseline_state": b_map[aid]})
            else:
                c_st = c_map[aid]
                b_st = b_map[aid]
                if c_st == "violated" and b_st != "violated":
                    violated.append({"target": target, "id": aid, "from": b_st, "to": "violated"})
                elif c_st == "triggered" and b_st not in ("triggered", "violated"):
                    upgraded_to_triggered.append({"target": target, "id": aid, "from": b_st, "to": "triggered"})

    regressed = bool(added_triggered or upgraded_to_triggered or violated)
    return {
        "added_triggered": added_triggered,
        "upgraded_to_triggered": upgraded_to_triggered,
        "violated": violated,
        "removed": removed,
        "regressed": regressed,
        "current": cur,
        "baseline": base,
    }


def load_assumption_baseline(path: str | Path) -> dict[str, dict[str, str]]:
    """Load an assumption baseline JSON file (either a findings document or a footprint map)."""
    p = Path(path)
    try:
        doc = json.loads(p.read_text(encoding="utf-8"))
    except (OSError, ValueError) as exc:
        raise UsageError(f"--compare-assumptions: cannot read baseline {p}: {exc}") from None
    if not isinstance(doc, dict):
        raise UsageError(f"--compare-assumptions: baseline {p} must be a JSON object")
    return _normalize_footprint(doc)


def format_assumption_diff(diff: dict[str, Any]) -> str:
    """Format a concise CLI summary of an assumption footprint diff."""
    regressed = bool(diff.get("regressed"))
    violated = diff.get("violated") or []
    added = diff.get("added_triggered") or []
    upgraded = diff.get("upgraded_to_triggered") or []
    removed = diff.get("removed") or []

    if not regressed and not removed:
        return "assumptions diff: ok (no new triggered or violated assumptions)"

    status = "REGRESSED" if regressed else "ok"
    lines = [
        f"assumptions diff: {status} "
        f"(violated={len(violated)}, added_triggered={len(added)}, "
        f"upgraded_to_triggered={len(upgraded)}, removed={len(removed)})"
    ]
    for item in violated:
        src = item.get("from") or "absent"
        lines.append(f"  [violated] {item['target']}: {item['id']} ({src} -> violated)")
    for item in added:
        lines.append(f"  [+triggered] {item['target']}: {item['id']}")
    for item in upgraded:
        lines.append(f"  [upgraded] {item['target']}: {item['id']} ({item['from']} -> {item['to']})")
    for item in removed:
        lines.append(f"  [-removed] {item['target']}: {item['id']} (was {item['baseline_state']})")
    return "\n".join(lines)
