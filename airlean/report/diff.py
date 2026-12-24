"""Compare two saved AIRLean findings documents (`airlean diff A.json B.json`).

Delegates finding indexing, added/resolved/tier-change classification, and regression gating to
compiled Lean 4 (`airlean-bin reportcmd`, op `diff`, backed by `AIRLean.Verdict.DiffCheck`).
"""
from __future__ import annotations

import json
import time
from pathlib import Path
from typing import Any

from airlean.dispatch import tier_rank
from airlean.errors import FAIL_ON, FINDINGS, OK, UNTRUSTED, UsageError
from airlean.lean import corecmd
from airlean.lean.covcheck import UNCHANGED
from airlean.report.output import BASELINE_SUPPRESSED_PREFIX, _fp, _suppressed

_COV_INTS = ("launches", "full", "generated_inputs", "represented", "from_cache", "apple_replayed")
_LEAN_BASE_SUP = "baseline ("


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


def _prep_lean_doc(doc: dict[str, Any]) -> tuple[dict[str, Any], dict[str, Any]]:
    """Normalize fingerprints and map Python baseline-suppression prefix onto Lean's `baseline (`."""
    findings: list[dict[str, Any]] = []
    orig_sup: dict[str, Any] = {}
    for f in doc.get("findings") or ():
        fp = _fp(f)
        sup = _suppressed(f)
        orig_sup.setdefault(fp, sup)
        if sup and str(sup).startswith(BASELINE_SUPPRESSED_PREFIX):
            lean_sup = f"{_LEAN_BASE_SUP}{sup})"
        else:
            lean_sup = str(sup) if sup else ""
        findings.append({
            "fingerprint": fp,
            "tier": f["tier"],
            "kind": f["kind"],
            "kernel": f["kernel"],
            "src": f.get("src") or "",
            "line": int(f.get("line") or 0),
            "message": f.get("message") or "",
            "details": {"suppressed": lean_sup},
        })
    return {
        "schema": "airlean-findings",
        "schema_version": 1,
        "findings": findings,
        "coverage": doc.get("coverage") or {},
        "exit_code": int(doc.get("exit_code") or 0),
    }, orig_sup


def _restore_sup(items: list[dict[str, Any]], orig: dict[str, Any]) -> list[dict[str, Any]]:
    for x in items:
        s = x.get("suppressed") or ""
        if s.startswith(_LEAN_BASE_SUP) and x["fingerprint"] in orig:
            x["suppressed"] = orig[x["fingerprint"]]
        elif s == "":
            x["suppressed"] = orig.get(x["fingerprint"])
    return items


def _ratio(full: int, launches: int) -> float | None:
    return None if launches <= 0 else round(full / launches, 6)


def _diff_coverage(old_doc: dict[str, Any], new_doc: dict[str, Any]) -> dict[str, Any]:
    oc, nc = old_doc.get("coverage") or {}, new_doc.get("coverage") or {}
    counters: dict[str, dict[str, int]] = {}
    for k in _COV_INTS:
        if k in oc or k in nc:
            a, b = int(oc.get(k, 0) or 0), int(nc.get(k, 0) or 0)
            counters[k] = {"old": a, "new": b, "delta": b - a}
    for lk, ck in (("sampled", "sampled_count"), ("time_limited", "time_limited_count")):
        a, b = len(oc.get(lk) or []), len(nc.get(lk) or [])
        if a or b:
            counters[ck] = {"old": a, "new": b, "delta": b - a}

    ona, nna = oc.get("not_analysed") or {}, nc.get("not_analysed") or {}
    not_analysed = {
        r: {"old": a, "new": b, "delta": b - a}
        for r in sorted(set(ona) | set(nna))
        if (a := int(ona.get(r, 0) or 0)) != (b := int(nna.get(r, 0) or 0))
    }
    og, ng = list(oc.get("recording") or []), list(nc.get("recording") or [])
    og_s, ng_s = set(og), set(ng)
    gaps = {"old": og, "new": ng, "added": [g for g in ng if g not in og_s],
            "resolved": [g for g in og if g not in ng_s]}

    ou, nu = int(ona.get(UNCHANGED, 0) or 0), int(nna.get(UNCHANGED, 0) or 0)
    oratio = _ratio(int(oc.get("full", 0) or 0), max(0, int(oc.get("launches", 0) or 0) - ou))
    nratio = _ratio(int(nc.get("full", 0) or 0), max(0, int(nc.get("launches", 0) or 0) - nu))
    rdelta = round(nratio - oratio, 6) if (oratio is not None and nratio is not None) else None

    ocr, ncr = bool(oc.get("crashed", False)), bool(nc.get("crashed", False))
    ogv, ngv = str(oc.get("gpu_validation", "")), str(nc.get("gpu_validation", ""))
    oid, nid = str(oc.get("inter_dispatch", "")), str(nc.get("inter_dispatch", ""))
    oex, nex = int(old_doc.get("exit_code", 0)), int(new_doc.get("exit_code", 0))

    dropped = (
        (oratio is not None and nratio is not None and nratio < oratio)
        or (oratio is not None and nratio is None and nu == 0)
        or bool(gaps["added"])
        or (ncr and not ocr)
    )
    changed = (
        any(v["delta"] != 0 for v in counters.values())
        or bool(not_analysed) or bool(gaps["added"]) or bool(gaps["resolved"])
        or ocr != ncr or ogv != ngv or oid != nid or oex != nex
    )
    return {
        "changed": changed, "dropped": dropped, "counters": counters,
        "full_ratio": {"old": oratio, "new": nratio, "delta": rdelta},
        "not_analysed": not_analysed, "recording_gaps": gaps,
        "crashed": {"old": ocr, "new": ncr}, "gpu_validation": {"old": ogv, "new": ngv},
        "inter_dispatch": {"old": oid, "new": nid}, "exit_code": {"old": oex, "new": nex},
    }


def baseline_warnings(
    old_doc: dict[str, Any],
    new_doc: dict[str, Any],
    *,
    old_path: str | Path | None = None,
    max_age_days: int = 30,
) -> list[str]:
    """Return stale/mismatched baseline warnings for comparing `old_doc` against `new_doc`."""
    warnings: list[str] = []
    ov, nv = old_doc.get("airlean_version"), new_doc.get("airlean_version")
    if ov and nv and ov != nv:
        warnings.append(f"baseline was produced by AIRLean {ov}, current run is {nv}")
    oe = old_doc.get("environment") if isinstance(old_doc.get("environment"), dict) else {}
    ne = new_doc.get("environment") if isinstance(new_doc.get("environment"), dict) else {}
    for k, lbl in (("gpu", "GPU"), ("macos", "macOS")):
        if oe.get(k) and ne.get(k) and oe[k] != ne[k]:
            warnings.append(f"baseline {lbl} ({oe[k]}) differs from current {lbl} ({ne[k]})")
    ol = int((old_doc.get("coverage") or {}).get("launches", 0) or 0)
    nl = int((new_doc.get("coverage") or {}).get("launches", 0) or 0)
    if ol == 0 and nl > 0:
        warnings.append(f"baseline recorded 0 launches while current run recorded {nl}")
    if old_path is not None and max_age_days > 0:
        p = Path(old_path)
        try:
            age = (time.time() - p.stat().st_mtime) / 86400.0
        except OSError:
            age = 0.0
        if age > max_age_days:
            warnings.append(
                f"baseline file {p.name} is {int(age)} days old (threshold: {max_age_days} days); "
                "consider refreshing the baseline"
            )
    return warnings


def diff_documents(
    old_doc: dict[str, Any],
    new_doc: dict[str, Any],
    *,
    include_suppressed: bool = False,
    old_path: str | Path | None = None,
    max_age_days: int = 30,
) -> dict[str, Any]:
    """Diff two `airlean-findings` schema-v1 documents via Lean `reportcmd`."""
    lean_old, old_sup = _prep_lean_doc(old_doc)
    lean_new, new_sup = _prep_lean_doc(new_doc)
    raw = corecmd.ask(
        "reportcmd", "diff", old=lean_old, new=lean_new, include_suppressed=include_suppressed,
    )["diff"]
    added = sorted(_restore_sup(raw["added"], new_sup),
                   key=lambda x: (tier_rank(x["tier"]), x["kind"], x["kernel"], x["fingerprint"]))
    resolved = sorted(_restore_sup(raw["resolved"], old_sup),
                      key=lambda x: (tier_rank(x["tier"]), x["kind"], x["kernel"], x["fingerprint"]))
    tchanges = sorted(_restore_sup(raw["tier_changes"], new_sup),
                      key=lambda x: (0 if x["direction"] == "upgraded" else 1, tier_rank(x["new_tier"]),
                                     x["kind"], x["kernel"], x["fingerprint"]))
    unchanged = sorted(_restore_sup(raw["unchanged"], new_sup),
                       key=lambda x: (tier_rank(x["tier"]), x["kind"], x["kernel"], x["fingerprint"]))
    s = raw["summary"]
    return {
        "schema": "airlean-diff",
        "schema_version": 1,
        "summary": {
            "added": s["added"],
            "resolved": s["resolved"],
            "tier_changed": s["tier_changed"],
            "tier_upgraded": s["escalated"],
            "tier_downgraded": s["demoted"],
            "unchanged": s["unchanged"],
        },
        "added": added,
        "resolved": resolved,
        "tier_changes": tchanges,
        "unchanged": unchanged,
        "coverage": _diff_coverage(old_doc, new_doc),
        "warnings": baseline_warnings(old_doc, new_doc, old_path=old_path, max_age_days=max_age_days),
    }


def _is_user_sup(item: dict[str, Any]) -> bool:
    sup = str(item.get("suppressed") or "")
    return bool(sup) and not sup.startswith(BASELINE_SUPPRESSED_PREFIX)


def diff_exit_code(
    result: dict[str, Any],
    *,
    fail_on: frozenset[str] = FAIL_ON,
    fail_on_coverage_drop: bool = False,
) -> int:
    """Exit code for `airlean diff`: 1 on added/upgraded `fail_on`, 3 on coverage drop, else 0."""
    if any(not _is_user_sup(f) and f["tier"] in fail_on for f in result["added"]):
        return FINDINGS
    if any(not _is_user_sup(t) and t["direction"] == "upgraded" and t["new_tier"] in fail_on
           for t in result["tier_changes"]):
        return FINDINGS
    return UNTRUSTED if (fail_on_coverage_drop and result["coverage"]["dropped"]) else OK


def _where(item: dict[str, Any]) -> str:
    return f" ({item['src']})" if item.get("src") else (f" (AIR line {item['line']})" if item.get("line") else "")


def _signed(n: int) -> str:
    return f"+{n}" if n > 0 else str(n)


def _pct(v: float | None, *, signed: bool = False) -> str:
    if v is None:
        return "n/a"
    return f"{v * 100:+.1f}%" if signed else f"{v * 100:.1f}%"


def format_diff(result: dict[str, Any], old_label: str = "A", new_label: str = "B") -> str:
    """Format a human-readable diff report."""
    s, cov = result["summary"], result["coverage"]
    lines = [
        f"diff {old_label} -> {new_label}",
        f"findings: +{s['added']} added, -{s['resolved']} resolved, ~{s['tier_changed']} tier changed "
        f"({s['tier_upgraded']} upgraded, {s['tier_downgraded']} downgraded), ={s['unchanged']} unchanged",
    ]
    for title, key, sym in (("added findings:", "added", "+"), ("resolved findings:", "resolved", "-")):
        if result[key]:
            lines += ["", title] + [
                f"  {sym} [{f['tier'].upper()}] {f['kind']} in {f['kernel']}{_where(f)}: "
                f"{f['message']} [id {f['fingerprint']}]" for f in result[key]
            ]
    if result["tier_changes"]:
        idx = len(lines) if not result["resolved"] else lines.index("resolved findings:") - 1
        block = ["", "tier changes:"] + [
            f"  ~ [{t['old_tier'].upper()} -> {t['new_tier'].upper()}] ({t['direction']}) "
            f"{t['kind']} in {t['kernel']}{_where(t)}: {t['message']} [id {t['fingerprint']}]"
            for t in result["tier_changes"]
        ]
        lines[idx:idx] = block

    lines.append("")
    if not cov["changed"]:
        lines.append("coverage: unchanged")
    else:
        lines.append("coverage changes:" + (" (coverage dropped)" if cov["dropped"] else ""))
        lines += [f"  {k}: {e['old']} -> {e['new']} ({_signed(e['delta'])})"
                  for k, e in cov["counters"].items() if e["delta"] != 0]
        fr = cov["full_ratio"]
        if fr["old"] != fr["new"]:
            lines.append(f"  full_ratio: {_pct(fr['old'])} -> {_pct(fr['new'])}")
        lines += [f"  not_analysed[{r}]: {e['old']} -> {e['new']} ({_signed(e['delta'])})"
                  for r, e in cov["not_analysed"].items()]
        lines += [f"  recording gap added: {g}" for g in cov["recording_gaps"]["added"]]
        lines += [f"  recording gap resolved: {g}" for g in cov["recording_gaps"]["resolved"]]
        for k, repr_v in (("crashed", False), ("gpu_validation", True), ("inter_dispatch", True), ("exit_code", False)):
            if cov[k]["old"] != cov[k]["new"]:
                a, b = (repr(cov[k]["old"]), repr(cov[k]["new"])) if repr_v else (cov[k]["old"], cov[k]["new"])
                lines.append(f"  {k}: {a} -> {b}")
    if result.get("warnings"):
        lines += ["", "baseline warnings:"] + [f"  ! {w}" for w in result["warnings"]]
    return "\n".join(lines) + "\n"


def _md_esc(text: Any) -> str:
    return str(text).replace("|", "\\|").replace("\r", " ").replace("\n", " ")


def format_diff_markdown(result: dict[str, Any], old_label: str = "baseline", new_label: str = "current") -> str:
    """Format a GitHub PR-ready Markdown summary of `diff_documents()`."""
    s, cov, warnings = result["summary"], result["coverage"], result.get("warnings") or []
    cov_status = "REGRESSED" if cov["dropped"] else ("changed" if cov["changed"] else "unchanged")
    lines = [
        "<!-- airlean-diff -->",
        f"## AIRLean Diff (`{_md_esc(old_label)}` → `{_md_esc(new_label)}`)", "",
        "| Added | Resolved | Tier Upgraded | Tier Downgraded | Unchanged | Coverage |",
        "|---:|---:|---:|---:|---:|---|",
        f"| **{s['added']}** | {s['resolved']} | {s['tier_upgraded']} | "
        f"{s['tier_downgraded']} | {s['unchanged']} | {cov_status} |",
    ]
    if warnings:
        lines += ["", "> [!WARNING]"] + [f"> - Stale/mismatched baseline: {_md_esc(w)}" for w in warnings]
    if cov["dropped"]:
        fr = cov["full_ratio"]
        lines += [
            "", "> [!CAUTION]",
            f"> Coverage regressed (`full_ratio`: {_pct(fr['old'])} → {_pct(fr['new'])}"
            + (f"; new recording gaps: {', '.join(_md_esc(g) for g in cov['recording_gaps']['added'])}"
               if cov["recording_gaps"]["added"] else "")
            + ("; current run crashed" if cov["crashed"]["new"] and not cov["crashed"]["old"] else "") + ").",
        ]
    if result["added"]:
        lines += ["", "### Added findings", "", "| Tier | Kind | Kernel | Where | Fingerprint | Message |",
                  "|---|---|---|---|---|---|"] + [
            f"| `{f['tier'].upper()}` | `{_md_esc(f['kind'])}` | `{_md_esc(f['kernel'])}` | "
            f"`{_md_esc(f.get('src') or (f'AIR line {ln}' if (ln := f.get('line')) else ''))}` | "
            f"`{f['fingerprint']}` | {_md_esc(f['message'])} |" for f in result["added"]
        ]
    if result["tier_changes"]:
        lines += ["", "### Tier changes", "", "| Move | Kind | Kernel | Fingerprint | Message |", "|---|---|---|---|---|"] + [
            f"| `{t['old_tier'].upper()}` → `{t['new_tier'].upper()}` ({t['direction']}) | "
            f"`{_md_esc(t['kind'])}` | `{_md_esc(t['kernel'])}` | `{t['fingerprint']}` | {_md_esc(t['message'])} |"
            for t in result["tier_changes"]
        ]
    if result["resolved"]:
        lines += ["", "<details>", f"<summary>Resolved findings ({len(result['resolved'])})</summary>", "",
                  "| Tier | Kind | Kernel | Fingerprint |", "|---|---|---|---|"] + [
            f"| `{f['tier'].upper()}` | `{_md_esc(f['kind'])}` | `{_md_esc(f['kernel'])}` | `{f['fingerprint']}` |"
            for f in result["resolved"]
        ] + ["", "</details>"]
    if cov["changed"]:
        lines += ["", "### Coverage changes", "", "| Metric | Baseline | Current | Delta |", "|---|---:|---:|---:|"]
        lines += [f"| `{_md_esc(k)}` | {e['old']} | {e['new']} | {_signed(e['delta'])} |"
                  for k, e in cov["counters"].items() if e["delta"] != 0]
        fr = cov["full_ratio"]
        if fr["old"] != fr["new"]:
            lines.append(f"| `full_ratio` | {_pct(fr['old'])} | {_pct(fr['new'])} | {_pct(fr['delta'], signed=True)} |")
        lines += [f"| `not_analysed[{_md_esc(r)}]` | {e['old']} | {e['new']} | {_signed(e['delta'])} |"
                  for r, e in cov["not_analysed"].items()]
    return "\n".join(lines).rstrip() + "\n"
