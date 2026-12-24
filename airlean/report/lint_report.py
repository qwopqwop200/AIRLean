"""Deterministic fact-checked report composer and linter (`check_report` pattern).

Verifies that prose or rendered Markdown reports agree with the authoritative Lean-decided
`airlean-findings` schema-v1 document (`docs/schema/findings-v1.json`). This module NEVER
decides or overrides finding tiers — it only detects factual discrepancies between report
prose and the ground-truth findings document.
"""
from __future__ import annotations

import re
from typing import Any

from airlean.dispatch import CONFIRMED, DEFINITE, SUSPECT
from airlean.report.html import markdown_report
from airlean.report.output import _suppressed, groups

#: Canonical assumption IDs mirroring `AIRLean.Verdict.Assumptions.registry` in
#: `lean/AIRLean/Verdict/Assumptions.lean` (25 IDs).
CANONICAL_ASSUMPTION_IDS: frozenset[str] = frozenset({
    "A-MEM",
    "A-SIMD",
    "A-CMD",
    "A-OBS",
    "A-REPORT",
    "A-RETAIN",
    "A-RES",
    "A-ACCESS",
    "A-OBE",
    "A-RLX",
    "A-REPLAY",
    "A-LLVM14",
    "A-APPLE-FLOAT",
    "A-IEEE754",
    "A-MEASURED",
    "A-LAUNCH-LIMITS",
    "A-GRID-WRAP",
    "A-MERGED-LOAD",
    "A-GPU-VALIDATION",
    "A-DETERMINISTIC-NO-ATOMICS",
    "A-GPU-OBSERVATION",
    "A-HOST-CONTRACT",
    "A-IDEAL-REAL",
    "A-PROVE-DISJOINT-BUFS",
    "A-OPAQUE-POINTWISE",
})

_FENCED_CODE_RE = re.compile(r"```.*?```", re.DOTALL)
_TIER_COUNT_BEFORE_RE = re.compile(r"(?i)\b(\d+)\s+(CONFIRMED|DEFINITE|SUSPECT)\b")
_TIER_COUNT_AFTER_RE = re.compile(r"(?i)\b(CONFIRMED|DEFINITE|SUSPECT)\s*[:=]\s*(\d+)\b(?![A-Za-z0-9_])")
_NO_BUGS_CLAIM_RE = re.compile(
    r"(?i)\b(?:no\s+(?:findings|bugs|defects|issues\s+found)|zero\s+(?:findings|bugs)|all\s+clean)\b"
)
_WAS_TIER_PAREN_RE = re.compile(r"(?i)\(\s*was\s+(?:CONFIRMED|DEFINITE)[^)\n]*\)")
_OVERSTATED_BADGE_RE = re.compile(r"\[(CONFIRMED|DEFINITE)(?:\s*[\[\(]|\])")
_OVERSTATED_COLON_RE = re.compile(r"\b(CONFIRMED|DEFINITE)\s*:\s*(?!0\b)([^\s,.;)]+)")
_OVERSTATED_IS_RE = re.compile(
    r"(?i)\b(?:is|was|were|are|has\s+been|have\s+been)\s+(?!not\b)(?!never\b)(?:a\s+)?(confirmed|definite)\b"
)
_OVERSTATED_NOUN_RE = re.compile(
    r"(?i)\b(confirmed|definite)\s+"
    r"(?:bug|bugs|finding|findings|fault|faults|race|races|oob|defect|defects|issue|issues|violation|violations)\b"
)
_NEGATED_PREFIX_RE = re.compile(r"(?i)\b(?:no|not|never|zero|without|0)(?:\s+(?:a|an|any))?\s+$")
_COVERAGE_OF_RE = re.compile(r"(?i)\b(\d+)\s+(?:of|/)\s+(\d+)\s+launches\b")
_EXIT_CODE_RE = re.compile(r"(?i)\bexit\s+code(?:\*\*|__|\*|_|`)?\s*[:=]\s*`?(\d+)`?")
_ASSUMPTION_ID_RE = re.compile(r"(?<![A-Za-z0-9_-])(A-[A-Z0-9]+(?:-[A-Z0-9]+)*)(?![A-Za-z0-9_-])")
_UNTESTED_HW_RE = re.compile(r"(?i)\buntested[\s_-]+hardware\b")
_CLAIM_COLON_IN_RE = re.compile(
    r"\b(CONFIRMED|DEFINITE)\s*:\s*`?[A-Za-z0-9_.-]+`?\s+in\s+`?([A-Za-z_][A-Za-z0-9_.:<>-]*)`?"
)
_CLAIM_COLON_DIRECT_RE = re.compile(
    r"\b(CONFIRMED|DEFINITE)\s*:\s*`?([A-Za-z_][A-Za-z0-9_.:<>-]*)`?"
)
_CLAIM_BADGE_IN_RE = re.compile(
    r"\[(CONFIRMED|DEFINITE)[^\]]*\]\s+`?[^`\n]+`?\s+in\s+`?([A-Za-z_][A-Za-z0-9_.:<>-]*)`?"
)
_NON_KERNEL_WORDS: frozenset[str] = frozenset({
    "none",
    "n/a",
    "na",
    "nil",
    "null",
    "zero",
    "no",
    "yes",
    "true",
    "false",
})


def _strip_fenced_code(text: str) -> str:
    """Remove fenced code blocks so embedded source/IR excerpts do not trigger prose lint rules."""
    return _FENCED_CODE_RE.sub("", text)


def _norm_ident(raw: str) -> str:
    return raw.strip("`").rstrip(".,;:)")


def extract_ground_truth(doc: dict[str, Any]) -> dict[str, Any]:
    """Compute exact authoritative grouped counts and metadata from a `findings-v1` document."""
    findings = doc.get("findings") or []
    gs = groups({"findings": findings})

    counts = {
        tier: sum(1 for g in gs if g[0].get("tier") == tier and not _suppressed(g[0]))
        for tier in (CONFIRMED, DEFINITE, SUSPECT)
    }
    suppressed = sum(1 for g in gs if _suppressed(g[0]))

    cov = doc.get("coverage") or {}
    env = doc.get("environment") or {}
    hp = env.get("hardware_profile")

    kernels: set[str] = set()
    rules: set[str] = set()
    kinds: set[str] = set()
    assumptions: set[str] = set()
    has_untested_hw = bool(doc.get("untested_hardware") or env.get("untested_hardware"))
    if isinstance(hp, dict) and hp.get("tested") is False:
        has_untested_hw = True
    has_preview = False

    for f in findings:
        if not isinstance(f, dict):
            continue
        k = f.get("kernel")
        if isinstance(k, str) and k:
            kernels.add(k)
        kind = f.get("kind")
        if isinstance(kind, str) and kind:
            kinds.add(kind)
        det = f.get("details") or {}
        if not isinstance(det, dict):
            continue
        rule = det.get("rule")
        if isinstance(rule, str) and rule:
            rules.add(rule)
        if det.get("untested_hardware"):
            has_untested_hw = True
        if det.get("preview"):
            has_preview = True
        trust = det.get("trust")
        if isinstance(trust, dict):
            for aid in trust.get("assumptions") or ():
                if isinstance(aid, str) and aid:
                    assumptions.add(aid)
            for item in trust.get("assumption_states") or ():
                if isinstance(item, dict) and isinstance(item.get("id"), str) and item["id"]:
                    assumptions.add(item["id"])

    return {
        "confirmed": counts[CONFIRMED],
        "definite": counts[DEFINITE],
        "suspect": counts[SUSPECT],
        "suppressed": suppressed,
        "launches": int(cov.get("launches", 0) or 0),
        "full": int(cov.get("full", 0) or 0),
        "exit_code": int(doc.get("exit_code", 0)),
        "kernels": sorted(kernels),
        "rules": sorted(rules),
        "kinds": sorted(kinds),
        "assumptions": sorted(assumptions),
        "has_untested_hardware": has_untested_hw,
        "has_preview": has_preview,
    }


def check_report(report_text: str, findings_doc: dict[str, Any]) -> list[dict[str, Any]]:
    """Deterministically lint `report_text` against the ground truth in `findings_doc`.

    Returns a list of error dicts: `[{"code": ..., "message": ..., "evidence": ...}]`.
    """
    gt = extract_ground_truth(findings_doc)
    prose = _strip_fenced_code(report_text)
    errors: list[dict[str, Any]] = []

    def add(code: str, message: str, evidence: str) -> None:
        errors.append({"code": code, "message": message, "evidence": evidence})

    # 1. tier-count-mismatch
    tier_truth = {
        "confirmed": gt["confirmed"],
        "definite": gt["definite"],
        "suspect": gt["suspect"],
    }
    for m in _TIER_COUNT_BEFORE_RE.finditer(prose):
        claimed = int(m.group(1))
        tier = m.group(2).lower()
        actual = tier_truth[tier]
        if claimed != actual:
            add(
                "tier-count-mismatch",
                f"Report claims {claimed} {tier.upper()} findings, but ground truth has {actual}.",
                m.group(0),
            )
    for m in _TIER_COUNT_AFTER_RE.finditer(prose):
        tier = m.group(1).lower()
        claimed = int(m.group(2))
        actual = tier_truth[tier]
        if claimed != actual:
            add(
                "tier-count-mismatch",
                f"Report claims {tier.upper()}: {claimed}, but ground truth has {actual}.",
                m.group(0),
            )

    # 2. overstated-verdict
    bug_total = gt["confirmed"] + gt["definite"]
    if bug_total > 0:
        for m in _NO_BUGS_CLAIM_RE.finditer(prose):
            add(
                "overstated-verdict",
                f"Report claims {m.group(0)!r} despite {bug_total} CONFIRMED/DEFINITE finding(s).",
                m.group(0),
            )
    elif gt["suspect"] > 0:
        # Remove provenance annotations like `(was DEFINITE)` before checking overstated claims.
        cleaned = _WAS_TIER_PAREN_RE.sub("", prose)
        overstated_seen: set[str] = set()
        for pat in (_OVERSTATED_BADGE_RE, _OVERSTATED_COLON_RE, _OVERSTATED_IS_RE, _OVERSTATED_NOUN_RE):
            for m in pat.finditer(cleaned):
                if pat is _OVERSTATED_COLON_RE:
                    tok = _norm_ident(m.group(2)).lower()
                    if tok in _NON_KERNEL_WORDS:
                        continue
                elif pat in (_OVERSTATED_IS_RE, _OVERSTATED_NOUN_RE):
                    prefix = cleaned[max(0, m.start() - 32):m.start()]
                    if _NEGATED_PREFIX_RE.search(prefix):
                        continue
                ev = m.group(0).strip()
                if ev not in overstated_seen:
                    overstated_seen.add(ev)
                    add(
                        "overstated-verdict",
                        "Report claims a CONFIRMED/DEFINITE verdict when only SUSPECT finding(s) exist.",
                        ev,
                    )

    # 3. coverage-count-mismatch
    for m in _COVERAGE_OF_RE.finditer(prose):
        claimed_full = int(m.group(1))
        claimed_launches = int(m.group(2))
        if claimed_full != gt["full"] or claimed_launches != gt["launches"]:
            add(
                "coverage-count-mismatch",
                (
                    f"Report claims {claimed_full} of {claimed_launches} launches, "
                    f"but ground truth has {gt['full']} of {gt['launches']} launches."
                ),
                m.group(0),
            )

    # 4. exit-code-mismatch
    for m in _EXIT_CODE_RE.finditer(prose):
        claimed_code = int(m.group(1))
        if claimed_code != gt["exit_code"]:
            add(
                "exit-code-mismatch",
                f"Report states exit code {claimed_code}, but ground truth exit_code is {gt['exit_code']}.",
                m.group(0),
            )

    # 5. unknown-assumption-id
    seen_unknown_aids: set[str] = set()
    for m in _ASSUMPTION_ID_RE.finditer(prose):
        aid = m.group(1)
        if aid not in CANONICAL_ASSUMPTION_IDS and aid not in seen_unknown_aids:
            seen_unknown_aids.add(aid)
            add(
                "unknown-assumption-id",
                f"Report cites assumption ID {aid!r}, which is not in CANONICAL_ASSUMPTION_IDS.",
                aid,
            )

    # 6. missing-untested-hardware-caveat
    if gt["has_untested_hardware"] and not _UNTESTED_HW_RE.search(report_text):
        add(
            "missing-untested-hardware-caveat",
            "Findings document flags untested_hardware, but report text omits the untested hardware caveat.",
            "untested_hardware",
        )

    # 7. ungrounded-finding-claim
    known_kernels = set(gt["kernels"])
    known_kinds = set(gt["kinds"])
    seen_ungrounded: set[tuple[str, str]] = set()
    colon_in_spans: list[tuple[int, int]] = []

    for m in _CLAIM_COLON_IN_RE.finditer(prose):
        colon_in_spans.append(m.span())
        tier_lbl = m.group(1).upper()
        kern = _norm_ident(m.group(2))
        if kern and kern.lower() not in _NON_KERNEL_WORDS and kern not in known_kernels:
            key = (tier_lbl, kern)
            if key not in seen_ungrounded:
                seen_ungrounded.add(key)
                add(
                    "ungrounded-finding-claim",
                    f"Report cites {tier_lbl} on kernel {kern!r}, which is not present in any finding.",
                    m.group(0),
                )

    for m in _CLAIM_COLON_DIRECT_RE.finditer(prose):
        if any(s <= m.start() < e for s, e in colon_in_spans):
            continue
        tier_lbl = m.group(1).upper()
        ident = _norm_ident(m.group(2))
        if (
            ident
            and ident.lower() not in _NON_KERNEL_WORDS
            and ident not in known_kernels
            and ident not in known_kinds
        ):
            key = (tier_lbl, ident)
            if key not in seen_ungrounded:
                seen_ungrounded.add(key)
                add(
                    "ungrounded-finding-claim",
                    f"Report cites {tier_lbl} on kernel {ident!r}, which is not present in any finding.",
                    m.group(0),
                )

    for m in _CLAIM_BADGE_IN_RE.finditer(prose):
        tier_lbl = m.group(1).upper()
        kern = _norm_ident(m.group(2))
        if kern and kern.lower() not in _NON_KERNEL_WORDS and kern not in known_kernels:
            key = (tier_lbl, kern)
            if key not in seen_ungrounded:
                seen_ungrounded.add(key)
                add(
                    "ungrounded-finding-claim",
                    f"Report cites [{tier_lbl}] on kernel {kern!r}, which is not present in any finding.",
                    m.group(0),
                )

    return errors


def compose_checked_markdown(
    doc: dict[str, Any],
    **kwargs: Any,
) -> tuple[str, list[dict[str, Any]]]:
    """Render `airlean.report.html.markdown_report(doc, **kwargs)` and lint it with `check_report`."""
    md = markdown_report(doc, **kwargs)
    return md, check_report(md, doc)
