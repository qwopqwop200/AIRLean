"""Compare two saved AIRLean findings documents (`airlean diff A.json B.json`).

Reports added findings, resolved findings, tier changes (upgrades and downgrades),
and coverage deltas between a baseline document A and a newer document B.
"""
from __future__ import annotations

import json
from pathlib import Path
from typing import Any

from .dispatch import tier_rank
from .errors import FAIL_ON, FINDINGS, OK, UNTRUSTED, UsageError
from .output import _fp, _suppressed

_COVERAGE_INT_FIELDS = (
    "launches",
    "full",
    "generated_inputs",
    "represented",
    "from_cache",
    "apple_replayed",
)


def load_findings_doc(path: str | Path) -> dict[str, Any]:
    """Read and validate a schema-v1 `airlean-findings` JSON document."""
    p = Path(path)
    if not p.is_file():
        raise UsageError(f"{path}: file not found")
    try:
        doc = json.loads(p.read_text(encoding="utf-8"))
    except (OSError, ValueError) as exc:
        raise UsageError(f"{path}: cannot read JSON ({exc})") from None
    if not isinstance(doc, dict) or (doc.get("schema"), doc.get("schema_version")) != ("airlean-findings", 1):
        raise UsageError(f"{path}: not an airlean-findings document of schema version 1")
    return doc


def _summary_item(f: dict[str, Any], fp: str) -> dict[str, Any]:
    return {
        "fingerprint": fp,
        "tier": f["tier"],
        "kind": f["kind"],
        "kernel": f["kernel"],
        "src": f.get("src", ""),
        "line": int(f.get("line", 0) or 0),
        "message": f.get("message", ""),
        "suppressed": _suppressed(f),
    }


def _index_findings(doc: dict[str, Any], *, include_suppressed: bool = False) -> dict[str, dict[str, Any]]:
    """Map fingerprint -> strongest-tier finding summary in `doc`."""
    out: dict[str, dict[str, Any]] = {}
    for f in doc.get("findings", []):
        if not include_suppressed and _suppressed(f):
            continue
        fp = _fp(f)
        item = _summary_item(f, fp)
        prev = out.get(fp)
        if prev is None or tier_rank(item["tier"]) < tier_rank(prev["tier"]):
            out[fp] = item
    return out


def _ratio(full: int, launches: int) -> float | None:
    if launches <= 0:
        return None
    return round(full / launches, 6)


def _diff_coverage(old_doc: dict[str, Any], new_doc: dict[str, Any]) -> dict[str, Any]:
    old_c = old_doc.get("coverage") or {}
    new_c = new_doc.get("coverage") or {}

    counters: dict[str, dict[str, int]] = {}
    for key in _COVERAGE_INT_FIELDS:
        if key in old_c or key in new_c:
            a = int(old_c.get(key, 0) or 0)
            b = int(new_c.get(key, 0) or 0)
            counters[key] = {"old": a, "new": b, "delta": b - a}

    for list_key, count_key in (("sampled", "sampled_count"), ("time_limited", "time_limited_count")):
        a = len(old_c.get(list_key) or [])
        b = len(new_c.get(list_key) or [])
        if a or b:
            counters[count_key] = {"old": a, "new": b, "delta": b - a}

    old_na = old_c.get("not_analysed") or {}
    new_na = new_c.get("not_analysed") or {}
    not_analysed: dict[str, dict[str, int]] = {}
    for reason in sorted(set(old_na) | set(new_na)):
        a = int(old_na.get(reason, 0) or 0)
        b = int(new_na.get(reason, 0) or 0)
        if a != b:
            not_analysed[reason] = {"old": a, "new": b, "delta": b - a}

    old_gaps = list(old_c.get("recording") or [])
    new_gaps = list(new_c.get("recording") or [])
    old_gap_set, new_gap_set = set(old_gaps), set(new_gaps)
    recording_gaps = {
        "old": old_gaps,
        "new": new_gaps,
        "added": [g for g in new_gaps if g not in old_gap_set],
        "resolved": [g for g in old_gaps if g not in new_gap_set],
    }

    old_ratio = _ratio(int(old_c.get("full", 0) or 0), int(old_c.get("launches", 0) or 0))
    new_ratio = _ratio(int(new_c.get("full", 0) or 0), int(new_c.get("launches", 0) or 0))
    ratio_delta = round(new_ratio - old_ratio, 6) if (old_ratio is not None and new_ratio is not None) else None

    old_crashed = bool(old_c.get("crashed", False))
    new_crashed = bool(new_c.get("crashed", False))
    old_gpu = str(old_c.get("gpu_validation", ""))
    new_gpu = str(new_c.get("gpu_validation", ""))
    old_inter = str(old_c.get("inter_dispatch", ""))
    new_inter = str(new_c.get("inter_dispatch", ""))
    old_exit = int(old_doc.get("exit_code", 0))
    new_exit = int(new_doc.get("exit_code", 0))

    dropped = False
    if old_ratio is not None and new_ratio is not None and new_ratio < old_ratio:
        dropped = True
    elif old_ratio is not None and new_ratio is None:
        dropped = True
    if recording_gaps["added"]:
        dropped = True
    if new_crashed and not old_crashed:
        dropped = True

    changed = (
        any(v["delta"] != 0 for v in counters.values())
        or bool(not_analysed)
        or bool(recording_gaps["added"])
        or bool(recording_gaps["resolved"])
        or old_crashed != new_crashed
        or old_gpu != new_gpu
        or old_inter != new_inter
        or old_exit != new_exit
    )

    return {
        "changed": changed,
        "dropped": dropped,
        "counters": counters,
        "full_ratio": {"old": old_ratio, "new": new_ratio, "delta": ratio_delta},
        "not_analysed": not_analysed,
        "recording_gaps": recording_gaps,
        "crashed": {"old": old_crashed, "new": new_crashed},
        "gpu_validation": {"old": old_gpu, "new": new_gpu},
        "inter_dispatch": {"old": old_inter, "new": new_inter},
        "exit_code": {"old": old_exit, "new": new_exit},
    }


def diff_documents(
    old_doc: dict[str, Any],
    new_doc: dict[str, Any],
    *,
    include_suppressed: bool = False,
) -> dict[str, Any]:
    """Diff two `airlean-findings` schema-v1 documents."""
    old_map = _index_findings(old_doc, include_suppressed=include_suppressed)
    new_map = _index_findings(new_doc, include_suppressed=include_suppressed)

    added: list[dict[str, Any]] = []
    resolved: list[dict[str, Any]] = []
    tier_changes: list[dict[str, Any]] = []
    unchanged: list[dict[str, Any]] = []

    for fp, item in new_map.items():
        if fp not in old_map:
            added.append(item)
        else:
            old_item = old_map[fp]
            old_rank = tier_rank(old_item["tier"])
            new_rank = tier_rank(item["tier"])
            if old_rank != new_rank:
                tier_changes.append({
                    "fingerprint": fp,
                    "kind": item["kind"],
                    "kernel": item["kernel"],
                    "src": item["src"],
                    "line": item["line"],
                    "message": item["message"],
                    "old_tier": old_item["tier"],
                    "new_tier": item["tier"],
                    "direction": "upgraded" if new_rank < old_rank else "downgraded",
                })
            else:
                unchanged.append(item)

    for fp, item in old_map.items():
        if fp not in new_map:
            resolved.append(item)

    added.sort(key=lambda x: (tier_rank(x["tier"]), x["kind"], x["kernel"], x["fingerprint"]))
    resolved.sort(key=lambda x: (tier_rank(x["tier"]), x["kind"], x["kernel"], x["fingerprint"]))
    tier_changes.sort(key=lambda x: (0 if x["direction"] == "upgraded" else 1, tier_rank(x["new_tier"]),
                                     x["kind"], x["kernel"], x["fingerprint"]))
    unchanged.sort(key=lambda x: (tier_rank(x["tier"]), x["kind"], x["kernel"], x["fingerprint"]))

    return {
        "schema": "airlean-diff",
        "schema_version": 1,
        "summary": {
            "added": len(added),
            "resolved": len(resolved),
            "tier_changed": len(tier_changes),
            "tier_upgraded": sum(1 for t in tier_changes if t["direction"] == "upgraded"),
            "tier_downgraded": sum(1 for t in tier_changes if t["direction"] == "downgraded"),
            "unchanged": len(unchanged),
        },
        "added": added,
        "resolved": resolved,
        "tier_changes": tier_changes,
        "unchanged": unchanged,
        "coverage": _diff_coverage(old_doc, new_doc),
    }


def diff_exit_code(
    result: dict[str, Any],
    *,
    fail_on: frozenset[str] = FAIL_ON,
    fail_on_coverage_drop: bool = False,
) -> int:
    """Exit code for `airlean diff`:
    1 if any added finding or upward tier move lands in `fail_on`;
    3 if `fail_on_coverage_drop` is set and coverage regressed;
    0 otherwise.
    """
    for f in result["added"]:
        if f["tier"] in fail_on:
            return FINDINGS
    for t in result["tier_changes"]:
        if t["direction"] == "upgraded" and t["new_tier"] in fail_on:
            return FINDINGS
    if fail_on_coverage_drop and result["coverage"]["dropped"]:
        return UNTRUSTED
    return OK


def _where(item: dict[str, Any]) -> str:
    if item.get("src"):
        return f" ({item['src']})"
    if item.get("line"):
        return f" (AIR line {item['line']})"
    return ""


def _signed(n: int) -> str:
    return f"+{n}" if n > 0 else str(n)


def format_diff(result: dict[str, Any], old_label: str = "A", new_label: str = "B") -> str:
    """Format a human-readable diff report."""
    s = result["summary"]
    lines = [
        f"diff {old_label} -> {new_label}",
        (
            f"findings: +{s['added']} added, -{s['resolved']} resolved, "
            f"~{s['tier_changed']} tier changed "
            f"({s['tier_upgraded']} upgraded, {s['tier_downgraded']} downgraded), "
            f"={s['unchanged']} unchanged"
        ),
    ]

    if result["added"]:
        lines.append("")
        lines.append("added findings:")
        for f in result["added"]:
            lines.append(
                f"  + [{f['tier'].upper()}] {f['kind']} in {f['kernel']}{_where(f)}: "
                f"{f['message']} [id {f['fingerprint']}]"
            )

    if result["tier_changes"]:
        lines.append("")
        lines.append("tier changes:")
        for t in result["tier_changes"]:
            arrow = f"{t['old_tier'].upper()} -> {t['new_tier'].upper()}"
            lines.append(
                f"  ~ [{arrow}] ({t['direction']}) {t['kind']} in {t['kernel']}{_where(t)}: "
                f"{t['message']} [id {t['fingerprint']}]"
            )

    if result["resolved"]:
        lines.append("")
        lines.append("resolved findings:")
        for f in result["resolved"]:
            lines.append(
                f"  - [{f['tier'].upper()}] {f['kind']} in {f['kernel']}{_where(f)}: "
                f"{f['message']} [id {f['fingerprint']}]"
            )

    cov = result["coverage"]
    lines.append("")
    if not cov["changed"]:
        lines.append("coverage: unchanged")
    else:
        lines.append("coverage changes:" + (" (coverage dropped)" if cov["dropped"] else ""))
        for name, entry in cov["counters"].items():
            if entry["delta"] != 0:
                lines.append(f"  {name}: {entry['old']} -> {entry['new']} ({_signed(entry['delta'])})")
        fr = cov["full_ratio"]
        if fr["old"] != fr["new"]:
            old_s = "n/a" if fr["old"] is None else f"{fr['old'] * 100:.1f}%"
            new_s = "n/a" if fr["new"] is None else f"{fr['new'] * 100:.1f}%"
            lines.append(f"  full_ratio: {old_s} -> {new_s}")
        for reason, entry in cov["not_analysed"].items():
            lines.append(f"  not_analysed[{reason}]: {entry['old']} -> {entry['new']} ({_signed(entry['delta'])})")
        for g in cov["recording_gaps"]["added"]:
            lines.append(f"  recording gap added: {g}")
        for g in cov["recording_gaps"]["resolved"]:
            lines.append(f"  recording gap resolved: {g}")
        if cov["crashed"]["old"] != cov["crashed"]["new"]:
            lines.append(f"  crashed: {cov['crashed']['old']} -> {cov['crashed']['new']}")
        if cov["gpu_validation"]["old"] != cov["gpu_validation"]["new"]:
            lines.append(f"  gpu_validation: {cov['gpu_validation']['old']!r} -> {cov['gpu_validation']['new']!r}")
        if cov["inter_dispatch"]["old"] != cov["inter_dispatch"]["new"]:
            lines.append(f"  inter_dispatch: {cov['inter_dispatch']['old']!r} -> {cov['inter_dispatch']['new']!r}")
        if cov["exit_code"]["old"] != cov["exit_code"]["new"]:
            lines.append(f"  exit_code: {cov['exit_code']['old']} -> {cov['exit_code']['new']}")

    return "\n".join(lines) + "\n"
