"""Deterministic fact-checked report composer and linter (`check_report` pattern).

Delegates ground-truth extraction and deterministic prose linting to compiled Lean 4
(`airlean-bin reportcmd`, op `report_lint`, backed by `AIRLean.Verdict.ReportLint`).
"""
from __future__ import annotations

import re
from typing import Any

from airlean.lean import corecmd
from airlean.report.html import markdown_report

#: Canonical assumption IDs mirroring `AIRLean.Verdict.Assumptions.registry` (25 IDs).
CANONICAL_ASSUMPTION_IDS: frozenset[str] = frozenset({
    "A-MEM", "A-SIMD", "A-CMD", "A-OBS", "A-REPORT", "A-RETAIN", "A-RES", "A-ACCESS",
    "A-OBE", "A-RLX", "A-REPLAY", "A-LLVM14", "A-APPLE-FLOAT", "A-IEEE754", "A-MEASURED",
    "A-LAUNCH-LIMITS", "A-GRID-WRAP", "A-MERGED-LOAD", "A-GPU-VALIDATION",
    "A-DETERMINISTIC-NO-ATOMICS", "A-GPU-OBSERVATION", "A-HOST-CONTRACT", "A-IDEAL-REAL",
    "A-PROVE-DISJOINT-BUFS", "A-OPAQUE-POINTWISE",
})

_FENCED_RE = re.compile(r"```.*?```", re.DOTALL)
_WAS_PAREN_RE = re.compile(r"(?i)\(\s*was\s+(?:CONFIRMED|DEFINITE)[^)\n]*\)")
_OVER_COLON_RE = re.compile(r"\b(CONFIRMED|DEFINITE)\s*:\s*(?!0\b)([^\s,.;)]+)")
_OVER_IS_RE = re.compile(
    r"(?i)\b(?:is|was|were|are|has\s+been|have\s+been)\s+(?!not\b)(?!never\b)(?:a\s+)?(confirmed|definite)\b"
)
_OVER_NOUN_RE = re.compile(
    r"(?i)\b(confirmed|definite)\s+"
    r"(?:bug|bugs|finding|findings|fault|faults|race|races|oob|defect|defects|issue|issues|violation|violations)\b"
)
_NEG_PREFIX_RE = re.compile(r"(?i)\b(?:no|not|never|zero|without|0)(?:\s+(?:a|an|any))?\s+$")
_NON_KERNEL = frozenset({"none", "n/a", "na", "nil", "null", "zero", "no", "yes", "true", "false"})


def _lint_rpc(doc: dict[str, Any], report_text: str) -> dict[str, Any]:
    return corecmd.ask("reportcmd", "report_lint", doc=doc, report=report_text)


def extract_ground_truth(doc: dict[str, Any]) -> dict[str, Any]:
    """Compute exact authoritative grouped counts and metadata from a `findings-v1` document."""
    gt = dict(_lint_rpc(doc, "")["ground_truth"])
    gt["kernels"] = sorted(gt.get("kernels") or [])
    gt["kinds"] = sorted(gt.get("kinds") or [])
    rules: set[str] = set()
    assumptions: set[str] = set()
    has_preview = False
    for f in doc.get("findings") or ():
        det = f.get("details") if isinstance(f, dict) else None
        if not isinstance(det, dict):
            continue
        if isinstance(det.get("rule"), str) and det["rule"]:
            rules.add(det["rule"])
        if det.get("preview"):
            has_preview = True
        trust = det.get("trust")
        if isinstance(trust, dict):
            assumptions.update(a for a in (trust.get("assumptions") or ()) if isinstance(a, str) and a)
            assumptions.update(
                x["id"] for x in (trust.get("assumption_states") or ())
                if isinstance(x, dict) and isinstance(x.get("id"), str) and x["id"]
            )
    gt.update({"rules": sorted(rules), "assumptions": sorted(assumptions), "has_preview": has_preview})
    return gt


def check_report(report_text: str, findings_doc: dict[str, Any]) -> list[dict[str, Any]]:
    """Deterministically lint `report_text` against `findings_doc` via Lean `reportcmd`."""
    ans = _lint_rpc(findings_doc, report_text)
    errors: list[dict[str, Any]] = list(ans.get("errors") or [])
    gt = ans["ground_truth"]
    if gt["confirmed"] + gt["definite"] == 0 and gt["suspect"] > 0:
        cleaned = _WAS_PAREN_RE.sub("", _FENCED_RE.sub("", report_text))
        seen = {e.get("evidence", "") for e in errors if e.get("code") == "overstated-verdict"}
        for pat in (_OVER_COLON_RE, _OVER_IS_RE, _OVER_NOUN_RE):
            for m in pat.finditer(cleaned):
                if pat is _OVER_COLON_RE and m.group(2).strip("`").rstrip(".,;:)").lower() in _NON_KERNEL:
                    continue
                if pat in (_OVER_IS_RE, _OVER_NOUN_RE) and _NEG_PREFIX_RE.search(cleaned[max(0, m.start() - 32):m.start()]):
                    continue
                ev = m.group(0).strip()
                if ev not in seen:
                    seen.add(ev)
                    errors.append({
                        "code": "overstated-verdict",
                        "message": "Report claims a CONFIRMED/DEFINITE verdict when only SUSPECT finding(s) exist.",
                        "evidence": ev,
                    })
    return errors


def compose_checked_markdown(doc: dict[str, Any], **kwargs: Any) -> tuple[str, list[dict[str, Any]]]:
    """Render `airlean.report.html.markdown_report(doc, **kwargs)` and lint it with `check_report`."""
    md = markdown_report(doc, **kwargs)
    return md, check_report(md, doc)
