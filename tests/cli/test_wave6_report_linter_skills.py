"""Wave 6B tests: deterministic fact-checked report linter (`airlean/report/lint_report.py`)
and self-contained `skills/airlean/` references."""
from __future__ import annotations

import re
from pathlib import Path
from typing import Any
from urllib.parse import unquote

import pytest

from airlean.paths import REPO
from airlean.report.lint_report import (
    CANONICAL_ASSUMPTION_IDS,
    check_report,
    compose_checked_markdown,
    extract_ground_truth,
)

ASSUMPTIONS_LEAN = REPO / "lean" / "AIRLean" / "Verdict" / "Assumptions.lean"
SKILL_DIR = REPO / "skills" / "airlean"
SKILL_FILES = (
    SKILL_DIR / "SKILL.md",
    SKILL_DIR / "references" / "verdict-tiers.md",
    SKILL_DIR / "references" / "cli-and-schemas.md",
    SKILL_DIR / "references" / "prove-and-assumptions.md",
)

_LINK_RE = re.compile(r"!?\[[^\]]*\]\(\s*<?([^)\s>]+)>?(?:\s+\"[^\"]*\")?\s*\)")
_CODE_RE = re.compile(r"```.*?```|`[^`\n]*`", re.S)
_MACHINE_LOCAL_RE = re.compile(r"(?:/Users/[A-Za-z0-9_.-]+|/home/[A-Za-z0-9_.-]+|[A-Za-z]:\\Users\\)")


def _slug(heading: str) -> str:
    text = re.sub(r"[^\w\- ]", "", heading.strip().lower())
    return text.replace(" ", "-")


def _anchors(text: str) -> set[str]:
    out: set[str] = set()
    seen: dict[str, int] = {}
    for h in re.findall(r"^#{1,6}\s+(.*?)\s*#*$", re.sub(r"```.*?```", "", text, flags=re.S), re.M):
        s = _slug(h)
        n = seen.get(s, 0)
        seen[s] = n + 1
        out.add(s if n == 0 else f"{s}-{n}")
    return out


def _base_doc(
    *,
    exit_code: int = 0,
    launches: int = 4,
    full: int = 4,
    findings: list[dict[str, Any]] | None = None,
    environment: dict[str, Any] | None = None,
    untested_hardware: bool = False,
) -> dict[str, Any]:
    env = {
        "python": "3.12.0",
        "macos": "27.2",
        "macos_build": "27C10",
        "machine": "arm64",
        "gpu": "Apple M4 Pro",
        "metal_compiler": "Apple metal version 32023",
        "xcode": "27.2",
        "airlean_commit": "abcdef123456",
        "libraries": [],
        "recorded": [],
    }
    if environment:
        env.update(environment)
    doc: dict[str, Any] = {
        "schema": "airlean-findings",
        "schema_version": 1,
        "airlean_version": "0.9.0",
        "environment": env,
        "cwd": ".",
        "exit_code": exit_code,
        "notes": [],
        "stats": {},
        "coverage": {
            "launches": launches,
            "full": full,
            "sampled": [],
            "time_limited": [],
            "generated_inputs": 0,
            "represented": 0,
            "not_analysed": {},
            "inter_dispatch": "ok",
            "gpu_validation": "ok",
            "recording": [],
            "recorder": [],
            "recorder_counts": {},
        },
        "findings": findings or [],
        "not_analysed": [],
    }
    if untested_hardware:
        doc["untested_hardware"] = True
    return doc


def _sample_confirmed_definite_doc() -> dict[str, Any]:
    return _base_doc(
        exit_code=1,
        launches=5,
        full=4,
        findings=[
            {
                "tier": "confirmed",
                "kind": "oob-write",
                "kernel": "matmul_tiled",
                "src": "kernels/matmul.metal:42",
                "line": 120,
                "group": 1,
                "fingerprint": "aaaa1111bbbb2222",
                "message": "Write 4 bytes at offset 1024 past buffer size 1024.",
                "details": {
                    "source": "gpu-validation",
                    "rule": "out-of-bounds",
                    "trust": {
                        "decider": "verdictcheck",
                        "theorems": ["AIRLean.Verdict.validation_confirmed"],
                        "assumptions": ["A-GPU-VALIDATION"],
                        "assumption_states": [{"id": "A-GPU-VALIDATION", "triggered": True}],
                    },
                },
            },
            {
                "tier": "confirmed",
                "kind": "oob-write",
                "kernel": "matmul_tiled",
                "src": "kernels/matmul.metal:42",
                "line": 120,
                "group": 1,
                "fingerprint": "aaaa1111bbbb2222",
                "message": "Sibling grouped OOB write.",
                "details": {"source": "gpu-validation", "rule": "out-of-bounds"},
            },
            {
                "tier": "definite",
                "kind": "race",
                "kernel": "reduce_sum",
                "src": "kernels/reduce.metal:19",
                "line": 88,
                "group": 2,
                "fingerprint": "cccc3333dddd4444",
                "message": "Threadgroup data race on shared tile.",
                "details": {
                    "source": "sem",
                    "rule": "race-threadgroup",
                    "trust": {
                        "decider": "airlean-check",
                        "theorems": ["AIRLean.Check.Replay.judgeRace_confirmed"],
                        "assumptions": ["A-LLVM14", "A-MEM", "A-REPLAY", "A-RLX", "A-SIMD"],
                        "assumption_states": [
                            {"id": "A-LLVM14", "triggered": True},
                            {"id": "A-MEM", "triggered": True},
                            {"id": "A-REPLAY", "triggered": True},
                            {"id": "A-RLX", "triggered": None},
                            {"id": "A-SIMD", "triggered": None},
                        ],
                    },
                },
            },
            {
                "tier": "definite",
                "kind": "uninit-read",
                "kernel": "legacy_norm",
                "src": "kernels/norm.metal:10",
                "line": 55,
                "group": 3,
                "fingerprint": "eeee5555ffff6666",
                "message": "Suppressed finding.",
                "details": {"source": "sem", "rule": "uninit-read", "suppressed": "accepted in baseline"},
            },
        ],
    )


def _sample_suspect_only_doc(*, untested_hw: bool = False, preview: bool = False) -> dict[str, Any]:
    det: dict[str, Any] = {
        "source": "sem",
        "rule": "race-threadgroup",
        "trust": {
            "decider": "airlean-check",
            "theorems": ["AIRLean.Check.Replay.judgeRace_confirmed"],
            "assumptions": ["A-LLVM14", "A-MEM"],
            "assumption_states": [
                {"id": "A-LLVM14", "triggered": True},
                {"id": "A-MEM", "triggered": True},
            ],
        },
    }
    if untested_hw:
        det["untested_hardware"] = True
        det["untested_tier"] = "definite"
    if preview:
        det["preview"] = True
        det["preview_tier"] = "definite"
    env = (
        {"hardware_profile": {"id": "apple-m9-28.0", "status": "untested", "tested": False}}
        if untested_hw
        else None
    )
    return _base_doc(
        exit_code=0,
        launches=3,
        full=3,
        environment=env,
        findings=[
            {
                "tier": "suspect",
                "kind": "race",
                "kernel": "softmax_fast",
                "src": "kernels/softmax.metal:77",
                "line": 200,
                "group": 1,
                "fingerprint": "1111222233334444",
                "message": "Advisory race lead.",
                "details": det,
            }
        ],
    )


# --------------------------------------------------------------------------- Assumptions parity

def test_canonical_assumption_ids_match_lean_assumptions_registry():
    lean_text = ASSUMPTIONS_LEAN.read_text(encoding="utf-8")
    lean_ids = re.findall(r'id\s*:=\s*"(A-[A-Z0-9-]+)"', lean_text)
    assert len(lean_ids) == 25
    assert len(set(lean_ids)) == 25
    assert set(lean_ids) == CANONICAL_ASSUMPTION_IDS


# --------------------------------------------------------------------------- Ground truth & clean composition

def test_extract_ground_truth_grouped_counts_and_metadata():
    doc = _sample_confirmed_definite_doc()
    gt = extract_ground_truth(doc)
    assert gt["confirmed"] == 1
    assert gt["definite"] == 1
    assert gt["suspect"] == 0
    assert gt["suppressed"] == 1
    assert gt["launches"] == 5
    assert gt["full"] == 4
    assert gt["exit_code"] == 1
    assert gt["kernels"] == ["legacy_norm", "matmul_tiled", "reduce_sum"]
    assert gt["rules"] == ["out-of-bounds", "race-threadgroup", "uninit-read"]
    assert gt["kinds"] == ["oob-write", "race", "uninit-read"]
    assert set(gt["assumptions"]) == {"A-GPU-VALIDATION", "A-LLVM14", "A-MEM", "A-REPLAY", "A-RLX", "A-SIMD"}
    assert gt["has_untested_hardware"] is False
    assert gt["has_preview"] is False

    suspect_doc = _sample_suspect_only_doc(untested_hw=True, preview=True)
    sgt = extract_ground_truth(suspect_doc)
    assert sgt["confirmed"] == 0
    assert sgt["definite"] == 0
    assert sgt["suspect"] == 1
    assert sgt["has_untested_hardware"] is True
    assert sgt["has_preview"] is True


@pytest.mark.parametrize(
    "doc",
    [
        _base_doc(exit_code=0, launches=2, full=2, findings=[]),
        _sample_confirmed_definite_doc(),
        _sample_suspect_only_doc(untested_hw=False, preview=False),
        _sample_suspect_only_doc(untested_hw=False, preview=True),
        _sample_suspect_only_doc(untested_hw=True, preview=False),
        _sample_suspect_only_doc(untested_hw=True, preview=True),
        _base_doc(
            exit_code=0,
            launches=1,
            full=1,
            environment={"untested_hardware": True},
        ),
    ],
    ids=[
        "clean",
        "confirmed-definite-grouped",
        "suspect-only",
        "suspect-preview",
        "suspect-untested-hw",
        "suspect-untested-hw-preview",
        "clean-untested-hw-env",
    ],
)
def test_compose_checked_markdown_passes_with_zero_errors(doc: dict[str, Any]):
    md, errors = compose_checked_markdown(doc)
    assert md.startswith("# AIRLean Report")
    assert errors == []


# --------------------------------------------------------------------------- 7 deterministic lint error codes

def test_lint_tier_count_mismatch():
    doc = _sample_confirmed_definite_doc()
    md, errs = compose_checked_markdown(doc)
    assert errs == []

    tampered = md.replace("1 CONFIRMED, 1 DEFINITE, 0 SUSPECT", "2 CONFIRMED, 0 DEFINITE, 3 SUSPECT")
    got = check_report(tampered, doc)
    codes = [e["code"] for e in got]
    assert codes.count("tier-count-mismatch") == 3

    prose_colon = "Summary: CONFIRMED: 5, DEFINITE: 1, SUSPECT: 0. Exit code: 1. Coverage: 4 of 5 launches."
    got2 = check_report(prose_colon, doc)
    assert any(e["code"] == "tier-count-mismatch" and "CONFIRMED: 5" in e["evidence"] for e in got2)


def test_lint_overstated_verdict_false_clean_and_suspect_promotion():
    # Case 1: claims clean when confirmed + definite > 0
    bug_doc = _sample_confirmed_definite_doc()
    for claim in ("No findings were detected.", "All clean across all kernels.", "Summary: no bugs!"):
        errs = check_report(claim, bug_doc)
        assert any(e["code"] == "overstated-verdict" for e in errs), f"missed {claim!r}"

    # Case 2: claims confirmed/definite when only suspect findings exist
    suspect_doc = _sample_suspect_only_doc()
    for claim in (
        "The race in softmax_fast is confirmed.",
        "Found a definite bug in softmax_fast.",
        "### [CONFIRMED] `race` in `softmax_fast`",
        "CONFIRMED: softmax_fast has a race",
    ):
        errs = check_report(claim, suspect_doc)
        assert any(e["code"] == "overstated-verdict" for e in errs), f"missed {claim!r}"

    # Negated phrasing & provenance annotations must NOT trigger false positives on suspect-only docs.
    safe_prose = (
        "- **Exit code**: `0`\n"
        "- **Findings**: 0 CONFIRMED, 0 DEFINITE, 1 SUSPECT (0 suppressed)\n"
        "- **Coverage**: 3 of 3 launches\n"
        "This lead is not confirmed (was DEFINITE before preview cap); it is not a confirmed bug.\n"
    )
    assert check_report(safe_prose, suspect_doc) == []


def test_lint_coverage_count_mismatch():
    doc = _sample_confirmed_definite_doc()
    md, errs = compose_checked_markdown(doc)
    assert errs == []

    tampered = md.replace("4 of 5 launches", "5 of 5 launches")
    got = check_report(tampered, doc)
    assert [e["code"] for e in got] == ["coverage-count-mismatch"]
    assert "5 of 5 launches" in got[0]["evidence"]


def test_lint_exit_code_mismatch():
    doc = _sample_confirmed_definite_doc()
    md, errs = compose_checked_markdown(doc)
    assert errs == []

    tampered = md.replace("- **Exit code**: `1`", "- **Exit code**: `0`")
    got = check_report(tampered, doc)
    assert [e["code"] for e in got] == ["exit-code-mismatch"]

    prose = "Exit code: 3\n"
    got2 = check_report(prose, doc)
    assert [e["code"] for e in got2] == ["exit-code-mismatch"]


def test_lint_unknown_assumption_id():
    doc = _sample_confirmed_definite_doc()
    md, errs = compose_checked_markdown(doc)
    assert errs == []

    tampered = md + "\n- Extra trust assumption: `A-NONEXISTENT-MODEL` and `A-FAKE-99`.\n"
    got = check_report(tampered, doc)
    assert [e["code"] for e in got] == ["unknown-assumption-id", "unknown-assumption-id"]
    assert {e["evidence"] for e in got} == {"A-NONEXISTENT-MODEL", "A-FAKE-99"}

    # Canonical IDs must pass cleanly.
    valid_extra = md + "\n- Checked under `A-IEEE754` and `A-APPLE-FLOAT`.\n"
    assert check_report(valid_extra, doc) == []


def test_lint_missing_untested_hardware_caveat():
    # Flagged via environment / hardware_profile
    doc_env = _sample_suspect_only_doc(untested_hw=True)
    prose_without_caveat = (
        "# Report\n"
        "- **Exit code**: `0`\n"
        "- **Findings**: 0 CONFIRMED, 0 DEFINITE, 1 SUSPECT\n"
        "- **Coverage**: 3 of 3 launches\n"
    )
    got = check_report(prose_without_caveat, doc_env)
    assert [e["code"] for e in got] == ["missing-untested-hardware-caveat"]

    # Flagged only via finding.details.untested_hardware
    doc_finding = _base_doc(
        exit_code=0,
        launches=2,
        full=2,
        findings=[
            {
                "tier": "suspect",
                "kind": "race",
                "kernel": "k_only_detail",
                "src": "k.metal:1",
                "line": 1,
                "group": 1,
                "message": "Capped on untested chip.",
                "details": {"untested_hardware": True},
            }
        ],
    )
    prose_without_caveat_2 = "Exit code: 0. 0 CONFIRMED, 0 DEFINITE, 1 SUSPECT. 2 of 2 launches."
    got2 = check_report(prose_without_caveat_2, doc_finding)
    assert [e["code"] for e in got2] == ["missing-untested-hardware-caveat"]

    # Adding either `untested hardware` or `untested_hardware` clears the error.
    assert check_report(prose_without_caveat_2 + " Caveat: untested_hardware.", doc_finding) == []


def test_lint_ungrounded_finding_claim():
    doc = _sample_confirmed_definite_doc()

    # Colon form: CONFIRMED: <kernel> and DEFINITE: <kind> in <kernel>
    prose = (
        "Exit code: 1. 1 CONFIRMED, 1 DEFINITE, 0 SUSPECT. 4 of 5 launches.\n"
        "CONFIRMED: phantom_kernel\n"
        "DEFINITE: race in ghost_kernel\n"
    )
    got = check_report(prose, doc)
    assert [e["code"] for e in got] == ["ungrounded-finding-claim", "ungrounded-finding-claim"]
    assert any("phantom_kernel" in e["message"] for e in got)
    assert any("ghost_kernel" in e["message"] for e in got)

    # Markdown heading form tampered with an unknown kernel name
    md, errs = compose_checked_markdown(doc)
    assert errs == []
    tampered = md.replace("### [CONFIRMED] `oob-write` in `matmul_tiled`", "### [CONFIRMED] `oob-write` in `invented_k`")
    got2 = check_report(tampered, doc)
    assert [e["code"] for e in got2] == ["ungrounded-finding-claim"]
    assert "invented_k" in got2[0]["message"]

    # Grounded claims on kernels present in doc pass cleanly.
    grounded = (
        "Exit code: 1. 1 CONFIRMED, 1 DEFINITE, 0 SUSPECT. 4 of 5 launches.\n"
        "CONFIRMED: matmul_tiled\n"
        "DEFINITE: race in reduce_sum\n"
    )
    assert check_report(grounded, doc) == []


# --------------------------------------------------------------------------- Skills & self-contained references

def test_skill_and_references_exist_links_resolve_and_no_machine_paths():
    cache: dict[Path, set[str]] = {}
    broken: list[str] = []

    for path in SKILL_FILES:
        assert path.is_file(), f"missing skill file: {path}"
        text = path.read_text(encoding="utf-8")
        assert len(text.strip()) > 200, f"skill file unexpectedly short: {path}"
        assert not _MACHINE_LOCAL_RE.search(text), f"machine-local path found in {path}"

        for target in _LINK_RE.findall(_CODE_RE.sub("", text)):
            if re.match(r"[a-z][a-z0-9+.-]*:", target):
                continue
            rel_path, _, frag = unquote(target).partition("#")
            dest = (path.parent / rel_path).resolve() if rel_path else path
            if not dest.exists():
                broken.append(f"{path.relative_to(REPO)}: {target} (no such file)")
            elif frag and dest.suffix == ".md":
                if dest not in cache:
                    cache[dest] = _anchors(dest.read_text(encoding="utf-8"))
                if frag not in cache[dest]:
                    broken.append(f"{path.relative_to(REPO)}: {target} (no such heading)")

    assert broken == []

    # Verify SKILL.md links to all 3 local references.
    skill_text = (SKILL_DIR / "SKILL.md").read_text(encoding="utf-8")
    for ref_name in ("verdict-tiers.md", "cli-and-schemas.md", "prove-and-assumptions.md"):
        assert f"references/{ref_name}" in skill_text

    # Verify prove-and-assumptions.md documents all 21 canonical assumption IDs.
    prove_ref = (SKILL_DIR / "references" / "prove-and-assumptions.md").read_text(encoding="utf-8")
    for aid in CANONICAL_ASSUMPTION_IDS:
        assert f"`{aid}`" in prove_ref, f"missing canonical assumption ID {aid} in prove-and-assumptions.md"
