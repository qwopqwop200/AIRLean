"""Tests for `airlean diff A.json B.json` (airlean.report.diff and CLI)."""
from __future__ import annotations

import json
from pathlib import Path

import pytest

from airlean import cli
from airlean.report.diff import diff_documents, diff_exit_code, format_diff, load_findings_doc


def _doc(
    findings: list[dict] | None = None,
    *,
    launches: int = 4,
    full: int = 4,
    not_analysed: dict[str, int] | None = None,
    recording: list[str] | None = None,
    crashed: bool = False,
    gpu_validation: str = "off",
    inter_dispatch: str = "off",
    exit_code: int = 0,
) -> dict:
    return {
        "schema": "airlean-findings",
        "schema_version": 1,
        "airlean_version": "0.1.0",
        "environment": {
            "python": "3.12",
            "macos": "15.0",
            "macos_build": "25A",
            "machine": "arm64",
            "gpu": "Apple M4 Pro",
            "metal_compiler": "metal",
            "xcode": "16.0",
            "airlean_commit": None,
            "libraries": [],
            "recorded": [],
        },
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
            "not_analysed": not_analysed or {},
            "inter_dispatch": inter_dispatch,
            "gpu_validation": gpu_validation,
            "recording": recording or [],
            "crashed": crashed,
            "recorder": [],
            "recorder_counts": {},
        },
        "findings": findings or [],
        "not_analysed": [],
    }


def _finding(
    fp: str,
    tier: str = "definite",
    kind: str = "oob-write",
    kernel: str = "k",
    src: str = "k.metal:10",
    line: int = 42,
    message: str = "out of bounds write",
    suppressed: str | None = None,
) -> dict:
    det = {"suppressed": suppressed} if suppressed else {}
    return {
        "group": 1,
        "fingerprint": fp,
        "kind": kind,
        "tier": tier,
        "kernel": kernel,
        "message": message,
        "line": line,
        "src": src,
        "thread": [[0, 0, 0], [0, 0, 0]],
        "other_thread": None,
        "address": None,
        "dispatch_origin": "direct",
        "details": det,
    }


def test_diff_added_resolved_tier_and_coverage():
    old = _doc(
        [
            _finding("aaaa1111aaaa1111", tier="definite", kind="oob-write", kernel="k_fixed"),
            _finding("bbbb2222bbbb2222", tier="suspect", kind="race", kernel="k_up"),
            _finding("cccc3333cccc3333", tier="definite", kind="oob-read", kernel="k_down"),
            _finding("dddd4444dddd4444", tier="definite", kind="uninit-read", kernel="k_same"),
        ],
        launches=10,
        full=8,
        not_analysed={"unsupported": 2},
        exit_code=1,
    )
    new = _doc(
        [
            _finding("bbbb2222bbbb2222", tier="definite", kind="race", kernel="k_up"),
            _finding("cccc3333cccc3333", tier="suspect", kind="oob-read", kernel="k_down"),
            _finding("dddd4444dddd4444", tier="definite", kind="uninit-read", kernel="k_same"),
            _finding("eeee5555eeee5555", tier="confirmed", kind="oob-write", kernel="k_new"),
        ],
        launches=10,
        full=7,
        not_analysed={"unsupported": 3},
        recording=["unrecorded-child"],
        exit_code=1,
    )

    res = diff_documents(old, new)
    assert res["summary"] == {
        "added": 1,
        "resolved": 1,
        "tier_changed": 2,
        "tier_upgraded": 1,
        "tier_downgraded": 1,
        "unchanged": 1,
    }
    assert [x["fingerprint"] for x in res["added"]] == ["eeee5555eeee5555"]
    assert [x["fingerprint"] for x in res["resolved"]] == ["aaaa1111aaaa1111"]
    moves = {x["fingerprint"]: (x["old_tier"], x["new_tier"], x["direction"]) for x in res["tier_changes"]}
    assert moves == {
        "bbbb2222bbbb2222": ("suspect", "definite", "upgraded"),
        "cccc3333cccc3333": ("definite", "suspect", "downgraded"),
    }
    assert res["coverage"]["changed"] is True
    assert res["coverage"]["dropped"] is True
    assert res["coverage"]["counters"]["full"] == {"old": 8, "new": 7, "delta": -1}
    assert res["coverage"]["not_analysed"]["unsupported"] == {"old": 2, "new": 3, "delta": 1}
    assert res["coverage"]["recording_gaps"]["added"] == ["unrecorded-child"]

    assert diff_exit_code(res) == 1
    txt = format_diff(res, "old.json", "new.json")
    assert "+ [CONFIRMED] oob-write in k_new" in txt
    assert "~ [SUSPECT -> DEFINITE] (upgraded) race in k_up" in txt
    assert "~ [DEFINITE -> SUSPECT] (downgraded) oob-read in k_down" in txt
    assert "- [DEFINITE] oob-write in k_fixed" in txt
    assert "full: 8 -> 7 (-1)" in txt
    assert "not_analysed[unsupported]: 2 -> 3 (+1)" in txt


def test_diff_exit_codes_for_tiers_and_coverage(tmp_path: Path):
    # Only resolved finding -> exit 0
    a = tmp_path / "a.json"
    b = tmp_path / "b.json"
    a.write_text(json.dumps(_doc([_finding("1111222233334444", tier="definite")], launches=4, full=4, exit_code=1)))
    b.write_text(json.dumps(_doc([], launches=4, full=4, exit_code=0)))
    assert cli.main(["diff", str(a), str(b)]) == 0

    # Added SUSPECT only: exit 0 by default, exit 1 with --fail-on confirmed,definite,suspect
    b_susp = tmp_path / "b_susp.json"
    b_susp.write_text(json.dumps(_doc([_finding("9999888877776666", tier="suspect")], launches=4, full=4, exit_code=0)))
    assert cli.main(["diff", str(b), str(b_susp)]) == 0
    assert cli.main(["diff", str(b), str(b_susp), "--fail-on", "confirmed,definite,suspect"]) == 1

    # Upgrade SUSPECT -> DEFINITE triggers exit 1
    b_def = tmp_path / "b_def.json"
    b_def.write_text(json.dumps(_doc([_finding("9999888877776666", tier="definite")], launches=4, full=4, exit_code=1)))
    assert cli.main(["diff", str(b_susp), str(b_def)]) == 1
    # Downgrade DEFINITE -> SUSPECT exits 0
    assert cli.main(["diff", str(b_def), str(b_susp)]) == 0

    # Coverage drop: exit 0 without flag, exit 3 with --fail-on-coverage-drop
    b_drop = tmp_path / "b_drop.json"
    b_drop.write_text(json.dumps(_doc([], launches=4, full=2, not_analysed={"unsupported": 2}, exit_code=0)))
    assert cli.main(["diff", str(b), str(b_drop)]) == 0
    assert cli.main(["diff", str(b), str(b_drop), "--fail-on-coverage-drop"]) == 3


def test_diff_json_and_usage_errors(tmp_path: Path, capsys):
    a = tmp_path / "a.json"
    b = tmp_path / "b.json"
    out = tmp_path / "diff.json"
    a.write_text(json.dumps(_doc([], launches=2, full=2)))
    b.write_text(json.dumps(_doc([_finding("abcdabcdabcdabcd", tier="definite")], launches=2, full=2, exit_code=1)))

    code = cli.main(["diff", str(a), str(b), "--json", str(out)])
    assert code == 1
    data = json.loads(out.read_text())
    assert data["schema"] == "airlean-diff"
    assert data["exit_code"] == 1
    assert data["summary"]["added"] == 1

    # --json - writes pure JSON to stdout
    capsys.readouterr()
    code2 = cli.main(["diff", str(a), str(b), "--json", "-"])
    assert code2 == 1
    captured = capsys.readouterr()
    parsed = json.loads(captured.out)
    assert parsed["summary"]["added"] == 1

    # Bad schema or missing file -> exit 2
    bad = tmp_path / "bad.json"
    bad.write_text(json.dumps({"schema": "other", "schema_version": 1}))
    assert cli.main(["diff", str(bad), str(b)]) == 2
    assert cli.main(["diff", str(tmp_path / "nope.json"), str(b)]) == 2
    from airlean.errors import UsageError
    with pytest.raises(UsageError):
        load_findings_doc(bad)


def test_diff_suppressed_handling():
    old = _doc([_finding("1111111111111111", tier="definite", suppressed="known")])
    new = _doc([])
    assert diff_documents(old, new)["summary"]["resolved"] == 0
    assert diff_documents(old, new, include_suppressed=True)["summary"]["resolved"] == 1


@pytest.mark.toolchain
def test_diff_end_to_end_two_kernel_versions(tmp_path: Path):
    """Run `airlean kernel --json` on buggy and fixed shader versions, then `airlean diff`."""
    ex = Path(__file__).resolve().parents[2] / "examples" / "shader_project"
    bug_json = tmp_path / "bug.json"
    fix_json = tmp_path / "fix.json"

    rc_bug = cli.main(["kernel", "--spec", str(ex / "launch_bug.json"), "--no-gpu", "--json", str(bug_json)])
    rc_fix = cli.main(["kernel", "--spec", str(ex / "launch_fixed.json"), "--no-gpu", "--json", str(fix_json)])
    assert rc_bug == 1
    assert rc_fix == 0

    # Bug -> Fixed: finding resolved, exit 0
    diff_out = tmp_path / "bug_to_fix.json"
    assert cli.main(["diff", str(bug_json), str(fix_json), "--json", str(diff_out)]) == 0
    d1 = json.loads(diff_out.read_text())
    assert d1["summary"]["resolved"] >= 1
    assert d1["summary"]["added"] == 0

    # Fixed -> Bug: finding added, exit 1
    diff_reg = tmp_path / "fix_to_bug.json"
    assert cli.main(["diff", str(fix_json), str(bug_json), "--json", str(diff_reg)]) == 1
    d2 = json.loads(diff_reg.read_text())
    assert d2["summary"]["added"] >= 1
