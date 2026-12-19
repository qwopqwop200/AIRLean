"""SARIF 2.1.0 completion (`codeFlows`, `relatedLocations`, `status:accepted`,
local path normalization, and coverage summary)."""
from __future__ import annotations

from test_output_formats import check_sarif

from airlean.dispatch import CONFIRMED, DEFINITE, SUSPECT
from airlean.report import output


def _doc(findings: list[dict], *, coverage: dict | None = None, notes: list[str] | None = None,
         exit_code: int = 1) -> dict:
    d: dict = {
        "airlean_version": "0.1.0b1",
        "exit_code": exit_code,
        "notes": notes or [],
        "findings": findings,
    }
    if coverage is not None:
        d["coverage"] = coverage
    return d


def test_sarif_code_flows_and_related_locations_for_races_hazards_uaf_and_nan(tmp_path, monkeypatch):
    monkeypatch.chdir(tmp_path)
    (tmp_path / "shaders").mkdir()
    kfile = tmp_path / "shaders" / "gemm.metal"
    kfile.write_text("// stub\n")

    findings = [
        # 1. Intra-kernel race with absolute path under cwd -> normalized relative URI
        {
            "kind": "race",
            "tier": DEFINITE,
            "kernel": "gemm_tile",
            "message": "write at line 42 vs read at line 58 on shared tile",
            "src": f"{kfile}:15",
            "line": 42,
            "address": "tg[0] +4",
            "details": {"other_line": 58, "other_src": "./shaders/gemm.metal:27", "word_offset": 4},
        },
        # 2. Inter-dispatch race
        {
            "kind": "dispatch-race",
            "tier": CONFIRMED,
            "kernel": "reduce_b",
            "message": "unordered RAW on buf0",
            "src": "",
            "line": 0,
            "address": "buf0 [0, 64)",
            "details": {
                "kernel_a": "fill_a",
                "kernel_b": "reduce_b",
                "op_a": "dispatch",
                "op_b": "dispatch",
                "seq_a": 1,
                "seq_b": 2,
                "buffer": "buf0",
                "relation": "concurrent-encoder",
                "directions": ["RAW"],
                "conflict": "RAW",
            },
        },
        # 3. Use-after-free
        {
            "kind": "use-after-free",
            "tier": DEFINITE,
            "kernel": "attn_fwd",
            "message": "buffer buf7 freed while cb 3 in flight",
            "src": "",
            "line": 0,
            "details": {"buffer": "buf7", "how": "released", "cb": 3, "status": 2},
        },
        # 4. NaN lineage
        {
            "kind": "nan-origin",
            "tier": SUSPECT,
            "kernel": "layer_norm",
            "message": "NaN originated in softmax and propagated to layer_norm",
            "src": "shaders/../shaders/gemm.metal:88",
            "line": 99,
            "details": {
                "lineage": [
                    {"kernel": "softmax", "src": "shaders/gemm.metal:40", "message": "0/0 div birth"},
                    {"kernel": "layer_norm", "src": "shaders/gemm.metal:88", "message": "NaN read in output"},
                ],
                "suppressed": "tracked in issue #42",
            },
        },
    ]
    cov = {"launches": 10, "full": 8, "gaps": {"unrecorded-input": 2}, "gpu_validation": "on"}
    log = output.sarif(_doc(findings, coverage=cov, notes=["incomplete run"]))
    check_sarif(log)

    run = log["runs"][0]
    res = run["results"]
    assert len(res) == 4

    # 1. Path normalization + race relatedLocations & codeFlows
    assert res[0]["locations"][0]["physicalLocation"] == {
        "artifactLocation": {"uri": "shaders/gemm.metal"},
        "region": {"startLine": 15},
    }
    assert len(res[0]["relatedLocations"]) == 1
    assert res[0]["relatedLocations"][0]["physicalLocation"] == {
        "artifactLocation": {"uri": "shaders/gemm.metal"},
        "region": {"startLine": 27},
    }
    assert len(res[0]["codeFlows"][0]["threadFlows"][0]["locations"]) == 2

    # 2. Dispatch-race relatedLocations & codeFlows
    assert len(res[1]["relatedLocations"]) == 2
    assert res[1]["codeFlows"][0]["threadFlows"][0]["locations"][0]["location"]["logicalLocations"][0]["name"] == "fill_a"
    assert res[1]["codeFlows"][0]["threadFlows"][0]["locations"][1]["location"]["logicalLocations"][0]["name"] == "reduce_b"

    # 3. UAF codeFlows
    assert len(res[2]["relatedLocations"]) == 1
    assert "buf7" in res[2]["codeFlows"][0]["message"]["text"]

    # 4. NaN lineage + normalized `..` path + `status: accepted` suppression
    assert res[3]["locations"][0]["physicalLocation"] == {
        "artifactLocation": {"uri": "shaders/gemm.metal"},
        "region": {"startLine": 88},
    }
    assert len(res[3]["codeFlows"][0]["threadFlows"][0]["locations"]) == 2
    assert res[3]["suppressions"] == [{
        "kind": "external",
        "status": "accepted",
        "justification": "tracked in issue #42",
    }]

    # 5. Coverage summary in run properties and toolExecutionNotifications
    assert run["properties"]["coverage"] == cov
    notifs = run["invocations"][0]["toolExecutionNotifications"]
    assert any(n.get("level") == "error" and "incomplete run" in n["message"]["text"] for n in notifs)
    assert any(
        n.get("descriptor", {}).get("id") == "airlean/coverage"
        and "8 of 10 launches" in n["message"]["text"]
        and "unrecorded-input: 2" in n["message"]["text"]
        for n in notifs
    )


def test_sarif_rejects_outside_cwd_and_home_paths(tmp_path, monkeypatch):
    monkeypatch.chdir(tmp_path)
    findings = [
        {"kind": "oob-read", "tier": DEFINITE, "kernel": "k1", "message": "m",
         "src": "/etc/secret/kernel.metal:10", "line": 1, "details": {}},
        {"kind": "oob-read", "tier": DEFINITE, "kernel": "k2", "message": "m",
         "src": "~/private/kernel.metal:10", "line": 2, "details": {}},
        {"kind": "oob-read", "tier": DEFINITE, "kernel": "k3", "message": "m",
         "src": "../escape/kernel.metal:10", "line": 3, "details": {}},
    ]
    log = output.sarif(_doc(findings))
    check_sarif(log)
    for r in log["runs"][0]["results"]:
        assert "physicalLocation" not in r["locations"][0]
