"""Held-out historical benchmark (airlean/dev/bench_hist.py): the frozen case table, trigger parsing,
judgement and summary. No GPU, no builds."""
from __future__ import annotations

import os
import re

from airlean.dev import bench_hist as H


def _case(**kw):
    d = dict(id="H-x1", repo="llama.cpp", pr="1", parent="a" * 40, fix="b" * 40, cls="OOB", cwe="125",
             trigger="tbo:fix:ARGMAX:neg_inf=1", kernels="kernel_argmax*", status="run")
    d.update(kw)
    return H.HCase(**d)


def _side(side, cd=(), exit=0, launches=3, verdict="fail", seconds=12.0, notes=()):
    return {"id": "H-x1", "side": side, "oracle": {"verdict": verdict}, "check_s": seconds,
            "check": {"exit": exit, "cd": [dict(tier="DEFINITE", kind=k, kernel=n, message="") for k, n in cd],
                      "suspect": 0, "suspect_kinds": [], "launches": launches, "full": launches,
                      "notes": list(notes)}}


def test_frozen_table_is_well_formed():
    cases = H.load_cases()
    ids = [c.id for c in cases]
    assert len(ids) == len(set(ids)) and len(cases) >= 37
    for c in cases:
        assert c.status == "run" or re.match(r"(excluded|not-run): \S", c.status), c.id
        if c.repo == "llama.cpp":
            assert re.fullmatch(r"[0-9a-f]{40}", c.parent) and re.fullmatch(r"[0-9a-f]{40}", c.fix), c.id
        if c.runs:
            assert c.parent != c.fix and (c.repo == "llama.cpp" or re.fullmatch(r"\w+==[\w.]+", c.fix)), c.id
            t = H.parse_trigger(c.trigger)
            assert t["kind"] in ("tbo", "exe", "harness", "py") and c.kernels != "-", c.id
            if t["kind"] == "py":
                assert (H.TRIGGERS / t["arg"]).is_file(), c.id


def test_parse_trigger():
    assert H.parse_trigger("tbo:fix:FLASH_ATTN_EXT:hsk=64,.*nb=1,") == {
        "kind": "tbo", "testsrc": "fix", "op": "FLASH_ATTN_EXT", "regex": "hsk=64,.*nb=1,"}
    assert H.parse_trigger("tbo:self:L2_NORM")["regex"] == ""
    assert H.parse_trigger("harness:MUL_MAT|q8_0:64x4|f16:64x1") == {"kind": "harness", "arg": "MUL_MAT|q8_0:64x4|f16:64x1"}
    assert H.parse_trigger("exe:test-llama-archs:-s 1 -a x")["args"] == ["-s", "1", "-a", "x"]


def test_oracle_outcome_reads_failing_tests():
    out = "  7/10 tests passed\n\nFailing tests:\n  ARGMAX(type=f32,ne=[1,1,1,1],neg_inf=1)\n  Backend MTL0: FAIL\n"
    o = H.oracle_outcome(1, out)
    assert o["verdict"] == "fail" and o["failed"] == ["ARGMAX(type=f32,ne=[1,1,1,1],neg_inf=1)"]
    assert H.oracle_outcome(0, "ok")["verdict"] == "pass"


def test_check_summary_keeps_confirmed_and_definite_once():
    doc = {"exit_code": 1, "coverage": {"launches": 4, "full": 4},
           "findings": [{"tier": "definite", "kind": "oob-read", "kernel": "k1", "message": "m"},
                        {"tier": "definite", "kind": "oob-read", "kernel": "k1", "message": "m2"},
                        {"tier": "suspect", "kind": "race", "kernel": "k2"}]}
    s = H.check_summary(doc)
    assert [(f["kind"], f["kernel"]) for f in s["cd"]] == [("oob-read", "k1")]
    assert s["suspect"] == 1 and s["launches"] == 4
    doc["not_analysed"] = [{"kernel": "kernel_swiglu_f32", "reason": "ZeroDivisionError"}]
    assert H.check_summary(doc)["not_analysed"] == [["kernel_swiglu_f32", "ZeroDivisionError"]]


def test_judge_detected_missed_not_analysed_and_fix_side():
    c = _case()
    j = H.judge(c, _side("parent", [("oob-read", "kernel_argmax_f32")]), _side("fix"))
    assert j["status"] == H.DETECTED and j["fix"] == "clean"
    # the same finding at the fix is not this bug: missed, and a false-positive candidate at the fix
    both = [("oob-read", "kernel_argmax_f32")]
    j = H.judge(c, _side("parent", both), _side("fix", both))
    assert j["status"] == H.MISSED and j["fix"] == "fp"
    # a finding on a kernel the fix does not touch does not count
    assert H.judge(c, _side("parent", [("race", "kernel_other")]), _side("fix"))["status"] == H.MISSED
    assert H.judge(c, _side("parent", exit=4), _side("fix"))["status"] == H.NOT_ANALYSED
    assert H.judge(c, _side("parent", launches=0), _side("fix"))["status"] == H.NOT_ANALYSED
    # exit 3 only because the trigger failed is a finished analysis; any other reason is not
    failed = "run not trustworthy: the program exited with status 1"
    assert H.judge(c, _side("parent", exit=3, notes=[failed]), _side("fix"))["status"] == H.MISSED
    gap = "run not trustworthy: was stopped at the time limit"
    assert H.judge(c, _side("parent", exit=3, notes=[failed, gap]), _side("fix"))["status"] == H.NOT_ANALYSED
    assert H.judge(c, _side("parent", exit=3), _side("fix"))["status"] == H.NOT_ANALYSED
    assert H.judge(c, _side("parent"), _side("fix", exit=3, notes=[gap]))["fix"] == H.NOT_ANALYSED
    assert H.judge(c, {"id": "H-x1", "side": "parent", "error": "setup: build failed"}, None)["status"] == "not-run"
    assert H.judge(_case(status="excluded: host race"), None, None) == {"status": "excluded", "reason": "host race"}


def test_summarize_recall_classes_and_fp_bound():
    cases = [_case(id="H-a"), _case(id="H-b", cls="RACE"), _case(id="H-c", status="not-run: memory")]
    rows = []
    for cid, cd in (("H-a", [("oob-read", "kernel_argmax_f32")]), ("H-b", [])):
        for side in ("parent", "fix"):
            r = _side(side, cd if side == "parent" else [])
            r["id"] = cid
            rows.append(r)
    s = H.summarize(cases, rows)
    assert (s["detected"], s["run"]) == (1, 2)
    assert s["classes"]["OOB"][:2] == (1, 1) and s["classes"]["RACE"][:2] == (0, 1)
    assert s["fix"] == {"clean": 2, "true": [], "fp_cases": []} and "3/2" in s["fp_bound"]
    assert s["time_to_detect"] == (12.0, 12.0)
    text = H.format_summary(s)
    assert "1/2 detected" in text and "not-run: 1 (H-c)" in text
    assert "| value bug |" in H.markdown_table(cases, s, {"H-b": ("-", "value bug")})
    # a finding at the fix is a false positive unless adjudicated real and unrelated
    rows.append(dict(_side("fix", [("div-by-zero", "kernel_x")]), id="H-b"))
    s = H.summarize(cases, rows)
    assert s["fix"]["fp_cases"] == ["H-b"] and "1/2" in s["fp_bound"]
    s = H.summarize(cases, rows, {"H-b": ("true", "srem by a zero mask size, value unused")})
    assert s["fix"] == {"clean": 1, "true": ["H-b"], "fp_cases": []} and "3/2" in s["fp_bound"]


def test_committed_notes_cover_the_run_cases():
    notes, cases = H.load_notes(), H.load_cases()
    assert set(notes) == {c.id for c in cases if c.runs}
    assert all(adj in ("true", "-") and note.strip() for adj, note in notes.values())


def test_load_notes(tmp_path):
    p = tmp_path / "notes.tsv"
    p.write_text("# id\tfix\tnote\nH-a\t-\tvalue bug, no memory error\nH-b\ttrue\tsrem by zero\tunused\n")
    assert H.load_notes(p) == {"H-a": ("-", "value bug, no memory error"), "H-b": ("true", "srem by zero\tunused")}


def test_trim_deletes_least_recently_used(tmp_path):
    for i, name in enumerate(("old", "mid", "new")):
        d = tmp_path / name
        d.mkdir()
        (d / "f").write_bytes(b"x" * 100)
        os.utime(d, (1000 + i, 1000 + i))
    H.trim(tmp_path, budget=250)
    assert sorted(p.name for p in tmp_path.iterdir()) == ["mid", "new"]
    H.trim(tmp_path, budget=150, keep=tmp_path / "mid")
    assert sorted(p.name for p in tmp_path.iterdir()) == ["mid"]


def test_oracle_outcome_reads_harness_result():
    ok = 'RESULT {"status":"ran","guard_mtl":0,"mtl_vs_cpu":{"nmse":1e-07,"nan_mismatch":0}}\nDONE\n'
    assert H.oracle_outcome(0, ok)["verdict"] == "pass"
    assert H.oracle_outcome(0, ok.replace('"nmse":1e-07', '"nmse":0.01'))["verdict"] == "fail"
    assert H.oracle_outcome(0, ok.replace('"guard_mtl":0', '"guard_mtl":16'))["verdict"] == "fail"
