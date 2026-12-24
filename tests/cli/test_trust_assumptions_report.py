"""Tests for the canonical Lean assumption registry (`Verdict/Assumptions.lean`),
reconciled `Verdict/Trust.lean`, and trust/status/coverage rendering across HTML, Markdown,
SARIF, and Explain reports."""
from __future__ import annotations

import re
from pathlib import Path

from airlean.dispatch import CONFIRMED, DEFINITE, SUSPECT, Finding
from airlean.report import explain, output
from airlean.report.html import _coverage_rows, html_report, markdown_report

ROOT = Path(__file__).resolve().parents[2]
ASSUMPTIONS_LEAN = ROOT / "lean" / "AIRLean" / "Verdict" / "Assumptions.lean"
TRUST_LEAN = ROOT / "lean" / "AIRLean" / "Verdict" / "Trust.lean"
DOCS_LEAN = ROOT / "docs" / "lean.md"

EXPECTED_CANONICAL_IDS = {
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
}


def _registry_ids() -> list[str]:
    text = ASSUMPTIONS_LEAN.read_text(encoding="utf-8")
    return re.findall(r'id\s*:=\s*"(A-[A-Z0-9-]+)"', text)


def test_canonical_assumption_registry_matches_docs_and_trust():
    reg_ids = _registry_ids()
    assert len(reg_ids) == len(set(reg_ids)), f"duplicate IDs in Assumptions.lean: {reg_ids}"
    reg_set = set(reg_ids)
    assert reg_set == EXPECTED_CANONICAL_IDS

    docs_text = DOCS_LEAN.read_text(encoding="utf-8")
    docs_ids = set(re.findall(r"\bA-[A-Z0-9-]+\b", docs_text))
    assert docs_ids <= reg_set, f"docs/lean.md cites unregistered IDs: {sorted(docs_ids - reg_set)}"

    trust_text = TRUST_LEAN.read_text(encoding="utf-8")
    trust_ids = set(re.findall(r'"(A-[A-Z0-9-]+)"', trust_text))
    assert trust_ids <= reg_set, f"Trust.lean cites unregistered IDs: {sorted(trust_ids - reg_set)}"
    assert "A-ORDER" not in trust_text and "A-OVERLAP" not in trust_text
    assert "A-ORDER" not in reg_set and "A-OVERLAP" not in reg_set

    # Reconciled API producers must declare non-empty canonical assumptions
    for arm, required in [
        ("api-lifetime", ("A-OBS", "A-REPORT", "A-RETAIN", "A-ACCESS")),
        ("api-concurrent", ("A-OBS", "A-REPORT")),
        ("api-validation", ("A-OBS", "A-REPORT")),
        ("api-residency", ("A-OBS", "A-RES", "A-ACCESS")),
    ]:
        m = re.search(rf'\|\s*"{re.escape(arm)}"\s*=>.*?(?=\n\s*\|\s*")', trust_text, re.S)
        assert m is not None, f"missing {arm} arm in Trust.lean"
        block = m.group(0)
        for aid in required:
            assert f'"{aid}"' in block, f"{arm} arm missing {aid}"


def _sample_doc() -> dict:
    return {
        "schema": "airlean-findings",
        "schema_version": 1,
        "airlean_version": "1.2.0",
        "environment": {
            "python": "3.12",
            "macos": "27.3",
            "macos_build": "26Z999",
            "gpu": "Apple M5 Pro",
            "hardware_profile": {"id": "apple-m5-pro-untested", "tested": False, "status": "unverified"},
            "untested_hardware": True,
        },
        "cwd": ".",
        "exit_code": 1,
        "notes": [],
        "stats": {},
        "coverage": {
            "launches": 4,
            "full": 2,
            "sampled": [],
            "time_limited": [],
            "generated_inputs": 0,
            "represented": 0,
            "not_analysed": {},
            "inter_dispatch": "checked",
            "gpu_validation": "on",
            "recording": [],
            "recorder": [],
            "recorder_counts": {},
            "crashed": True,
            "lean_cannot_check": {"limit: max-steps": 2, "opaque-call": 1},
        },
        "findings": [
            {
                "group": 1,
                "fingerprint": "1111222233334444",
                "cwe": "CWE-362",
                "kind": "dispatch-race",
                "tier": CONFIRMED,
                "kernel": "gemm_b",
                "message": "unordered RAW between gemm_a and gemm_b",
                "line": 0,
                "src": "",
                "thread": None,
                "other_thread": None,
                "address": "buf0 [0, 64)",
                "dispatch_origin": "test",
                "details": {
                    "source": "hazard",
                    "rule": "dispatch-race",
                    "trust": {
                        "decider": "hazardcheck",
                        "theorems": ["AIRLean.HazardRules.race_definite", "AIRLean.CmdOrder.verdictFast_sound"],
                        "assumptions": ["A-CMD", "A-MEASURED", "A-RLX"],
                        "assumption_states": [
                            {"id": "A-CMD", "triggered": True},
                            {"id": "A-MEASURED", "triggered": False},
                            {"id": "A-RLX", "triggered": None},
                        ],
                    },
                },
            },
            {
                "group": 2,
                "fingerprint": "5555666677778888",
                "kind": "host-race",
                "tier": SUSPECT,
                "kernel": "host_k",
                "message": "CPU read overlapped GPU write",
                "line": 14,
                "src": "",
                "thread": None,
                "other_thread": None,
                "address": "buf1",
                "dispatch_origin": "test",
                "details": {
                    "source": "hazard-host",
                    "preview": True,
                    "preview_tier": DEFINITE,
                    "untested_hardware": True,
                    "untested_tier": DEFINITE,
                },
            },
        ],
        "not_analysed": [],
    }


def test_html_and_markdown_render_trust_badges_and_coverage_gaps():
    doc = _sample_doc()

    rows = dict((k, v) for k, v, _ in _coverage_rows(doc["coverage"]))
    assert rows["Recorded process crashed"] == "yes"
    assert "limit: max-steps: 2" in rows["Lean replay could not check"]
    assert "opaque-call: 1" in rows["Lean replay could not check"]

    h = html_report(doc)
    assert not re.search(r'(?:src|href)\s*=\s*["\'](?:https?:)?//', h, re.I)
    assert not re.search(r"<script[^>]+src=", h, re.I)
    # Trust block with decider, theorems, and tri-state assumptions
    assert "hazardcheck" in h
    assert "AIRLean.HazardRules.race_definite" in h
    assert "<code>A-CMD</code> (triggered)" in h
    assert "<code>A-MEASURED</code> (not triggered)" in h
    assert "<code>A-RLX</code> (unknown)" in h
    # Preview & untested hardware badges and doc-level profile notice
    assert "apple-m5-pro-untested (unverified)" in h
    assert "badge-preview" in h and "PREVIEW" in h
    assert "badge-untested" in h and "UNTESTED HARDWARE" in h
    assert "capped from DEFINITE" in h
    # Coverage crashed + lean_cannot_check
    assert "Recorded process crashed" in h
    assert "Lean replay could not check" in h
    assert "limit: max-steps: 2" in h

    m = markdown_report(doc)
    assert "apple-m5-pro-untested (unverified)" in m
    assert "**Untested hardware**" in m
    assert "decider `hazardcheck`" in m
    assert "`AIRLean.HazardRules.race_definite`" in m
    assert "`A-CMD` (triggered)" in m
    assert "`A-MEASURED` (not triggered)" in m
    assert "`A-RLX` (unknown)" in m
    assert "[PREVIEW, UNTESTED HARDWARE]" in m
    assert "preview checker (was DEFINITE)" in m
    assert "untested hardware (was DEFINITE)" in m
    assert "| Recorded process crashed | yes |" in m
    assert "| Lean replay could not check | limit: max-steps: 2, opaque-call: 1 |" in m


def test_sarif_attaches_trust_and_coverage_status():
    doc = _sample_doc()
    log = output.sarif(doc)
    run = log["runs"][0]
    res = run["results"]
    assert len(res) == 2

    tr = res[0]["properties"]["trust"]
    assert tr["decider"] == "hazardcheck"
    assert tr["theorems"] == ["AIRLean.HazardRules.race_definite", "AIRLean.CmdOrder.verdictFast_sound"]
    assert tr["assumptions"] == ["A-CMD", "A-MEASURED", "A-RLX"]
    assert tr["assumption_states"] == [
        {"id": "A-CMD", "triggered": True},
        {"id": "A-MEASURED", "triggered": False},
        {"id": "A-RLX", "triggered": None},
    ]

    assert "trust" not in res[1]["properties"]
    assert res[1]["properties"]["preview"] is True
    assert res[1]["properties"]["untested_hardware"] is True

    notifs = run["invocations"][0]["toolExecutionNotifications"]
    cov_msg = next(n["message"]["text"] for n in notifs if n.get("descriptor", {}).get("id") == "airlean/coverage")
    assert "recorded process crashed" in cov_msg
    assert "lean cannot check (limit: max-steps: 2, opaque-call: 1)" in cov_msg


def test_explain_displays_trust_for_non_thread_and_thread_findings(tmp_path: Path):
    trust = {
        "decider": "apicheck",
        "theorems": ["AIRLean.ApiRules.definite_sound", "AIRLean.ApiRules.uafRows_sound"],
        "assumptions": ["A-OBS", "A-REPORT", "A-RETAIN", "A-ACCESS"],
        "assumption_states": [
            {"id": "A-OBS", "triggered": True},
            {"id": "A-REPORT", "triggered": True},
            {"id": "A-RETAIN", "triggered": False},
            {"id": "A-ACCESS", "triggered": None},
        ],
    }
    f = Finding(
        kind="use-after-free",
        tier=DEFINITE,
        kernel="attn_fwd",
        message="buffer buf7 freed while cb 3 active",
        details={
            "source": "api-lifetime",
            "buffer": "buf7",
            "how": "released",
            "cb": 3,
            "status": 2,
            "unretained": True,
            "trust": trust,
        },
    )
    rec = tmp_path / "r.jsonl"
    rec.write_text("", encoding="utf-8")

    lines, kd = explain.explain_non_thread(f, rec=rec)
    text = "\n".join(lines)
    assert "trust decider: apicheck" in text
    assert "AIRLean.ApiRules.definite_sound" in text
    assert "A-OBS (triggered)" in text
    assert "A-RETAIN (not triggered)" in text
    assert "A-ACCESS (unknown)" in text
    assert kd["trust"] == trust

    doc = explain.explain_non_thread_data(rec, f, seq=4)
    assert doc["finding"]["trust"] == trust

    # Thread-trace explanation trust helper
    th_lines = "\n".join(explain._format_trust_lines(trust))
    assert "trust:" in th_lines
    assert "decider: apicheck" in th_lines
    assert "theorems: AIRLean.ApiRules.definite_sound, AIRLean.ApiRules.uafRows_sound" in th_lines
    assert "assumptions: A-OBS (triggered), A-REPORT (triggered), A-RETAIN (not triggered), A-ACCESS (unknown)" in th_lines
