"""Dafny-style trust assumption footprint extraction and regression diffing (`--compare-assumptions`).

Delegates footprint extraction, ledger normalization, diffing, and summary formatting to compiled
Lean 4 (`airlean-bin reportcmd`, op `assumptions_diff`).
"""
from __future__ import annotations

import json
from pathlib import Path
from typing import Any

from airlean.errors import UsageError
from airlean.lean import corecmd


def normalize_trigger_state(raw: Any) -> str:
    """Normalize a JSON/Lean trigger state into `'not_triggered' | 'unknown' | 'triggered' | 'violated'`."""
    if isinstance(raw, bool):
        return "triggered" if raw else "not_triggered"
    if not isinstance(raw, str):
        return "unknown"
    s = raw.strip().lower().lstrip(".")
    if s in ("triggered", "true"):
        return "triggered"
    if s in ("not_triggered", "not-triggered", "nottriggered", "not_applicable", "notapplicable", "false"):
        return "not_triggered"
    if s == "violated":
        return "violated"
    return "unknown" if s in ("unknown", "null", "") else s


def extract_assumption_footprint(report: dict[str, Any]) -> dict[str, dict[str, str]]:
    """Extract per-target `{assumption_id: trigger_state}` maps from a findings report."""
    if not isinstance(report, dict) or ("findings" not in report and "assumptions" not in report):
        return {}
    return corecmd.ask("reportcmd", "assumptions_diff", current=report, baseline={})["result"]["current"]


def compare_assumption_footprints(current: dict[str, Any], baseline: dict[str, Any]) -> dict[str, Any]:
    """Compare current vs baseline per-target assumption footprints via Lean `reportcmd`."""
    cur = current if isinstance(current, dict) else {}
    base = baseline if isinstance(baseline, dict) else {}
    return corecmd.ask("reportcmd", "assumptions_diff", current=cur, baseline=base)["result"]


def load_assumption_baseline(path: str | Path) -> dict[str, dict[str, str]]:
    """Load an assumption baseline JSON file (either a findings document or a footprint map)."""
    p = Path(path)
    try:
        doc = json.loads(p.read_text(encoding="utf-8"))
    except (OSError, ValueError) as exc:
        raise UsageError(f"--compare-assumptions: cannot read baseline {p}: {exc}") from None
    if not isinstance(doc, dict):
        raise UsageError(f"--compare-assumptions: baseline {p} must be a JSON object")
    return corecmd.ask("reportcmd", "assumptions_diff", current=doc, baseline={})["result"]["current"]


def format_assumption_diff(diff: dict[str, Any]) -> str:
    """Format a concise CLI summary of an assumption footprint diff."""
    if isinstance(diff.get("summary_text"), str):
        return diff["summary_text"]
    regressed = bool(diff.get("regressed"))
    violated, added = diff.get("violated") or [], diff.get("added_triggered") or []
    upgraded, removed = diff.get("upgraded_to_triggered") or [], diff.get("removed") or []
    if not regressed and not removed:
        return "assumptions diff: ok (no new triggered or violated assumptions)"
    status = "REGRESSED" if regressed else "ok"
    lines = [
        f"assumptions diff: {status} (violated={len(violated)}, added_triggered={len(added)}, "
        f"upgraded_to_triggered={len(upgraded)}, removed={len(removed)})"
    ]
    lines += [f"  [violated] {x['target']}: {x['id']} ({x.get('from') or 'absent'} -> violated)" for x in violated]
    lines += [f"  [+triggered] {x['target']}: {x['id']}" for x in added]
    lines += [f"  [upgraded] {x['target']}: {x['id']} ({x['from']} -> {x['to']})" for x in upgraded]
    lines += [f"  [-removed] {x['target']}: {x['id']} (was {x['baseline_state']})" for x in removed]
    return "\n".join(lines)
