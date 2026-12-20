"""Regression tests for confirmed bug-audit fixes in fuzz, dev, and hunt modules.

Covers: BUG125, BUG126, BUG127, BUG128, BUG129, BUG130, BUG131, BUG133, BUG134, BUG135, BUG136, BUG237.
"""
from __future__ import annotations

import json
import os
import sys
from pathlib import Path
from types import SimpleNamespace

import numpy as np
import pytest

from airlean.dev import bench, versions
from airlean.dispatch import CONFIRMED, Finding
from airlean.errors import FINDINGS, OK, RunStatus, ToolError, exit_code
from airlean.fuzz import cross_framework as CF
from airlean.fuzz import driver, fused_dag, metamorphic, random_ops, runner, sentinel_variant, tolerance
from airlean.fuzz.core import Case, EvalResult
from airlean.fuzz.tolerance import Mismatch
from airlean.hunt import builds as B
from airlean.hunt import diff as D
from airlean.hunt import report as Hreport
from airlean.hunt import schedule, store
from airlean.lean import observed, seal
from airlean.tools import doctor

pytestmark = pytest.mark.lean

TESTED_BUILD = ("Apple9", "27.2", "26B123", "Apple M4 Pro")
UNTESTED_BUILD = ("Apple99", "99.0", "99Z999", "Apple M99")


# --------------------------------------------------------------------------- BUG125 & BUG126

def test_bug125_bug126_run_fused_dag_status_fresh_and_seal(tmp_path, monkeypatch):
    """run_fused_dag returns RunStatus(), passes --count 1, requires valid fresh JSON + eager==within,
    and runs cap_untested_dict + seal.verify_dict_records."""
    good_res = {
        "status": "mismatch",
        "fuzzcheck": "confirmed",
        "eager": "within",
        "specials": False,
        "detail": "compiled diverged from eager",
    }
    monkeypatch.setattr(fused_dag, "run_mlx_dag", lambda dag, dtype="float32": dict(good_res))

    seen_cmds: list[list[str]] = []

    # 1) Non-zero returncode with crash / bad JSON must NOT count as REPRODUCED
    def fake_run_crash(cmd, **kw):
        seen_cmds.append(cmd)
        return SimpleNamespace(returncode=2, stdout="Traceback: ImportError", stderr="boom")

    monkeypatch.setattr(driver.subprocess, "run", fake_run_crash)
    summary_path, fs, st = driver.run_fused_dag("mlx", seeds=1, dtypes=("float32",), out=str(tmp_path), tag="_crash")
    assert isinstance(st, RunStatus)
    assert Path(summary_path).is_file()
    assert seen_cmds and "--count" in seen_cmds[0] and seen_cmds[0][seen_cmds[0].index("--count") + 1] == "1"
    assert len(fs) == 1
    assert fs[0]["fresh"] == "NOT_REPRODUCED"
    assert fs[0]["tier"] == "suspect"

    # 2) returncode == 1 with wrong seed or eager != "within" must NOT count as REPRODUCED
    def fake_run_wrong_seed(cmd, **kw):
        body = json.dumps({
            "lib": "mlx", "dtype": "float32",
            "results": [{"seed": 999, "status": "mismatch", "fuzzcheck": "confirmed", "eager": "within"}],
        })
        return SimpleNamespace(returncode=1, stdout=body, stderr="")

    monkeypatch.setattr(driver.subprocess, "run", fake_run_wrong_seed)
    _, fs_ws, st_ws = driver.run_fused_dag("mlx", seeds=1, dtypes=("float32",), out=str(tmp_path), tag="_ws")
    assert isinstance(st_ws, RunStatus)
    assert fs_ws[0]["fresh"] == "NOT_REPRODUCED"
    assert fs_ws[0]["tier"] == "suspect"

    # 3) Repeat with eager != "within" must not reach 3/3 reps -> suspect
    calls = {"n": 0}

    def flaky_eager(dag, dtype="float32"):
        calls["n"] += 1
        return dict(good_res, eager="within" if calls["n"] == 1 else "unchecked")

    def fake_run_ok(cmd, **kw):
        body = json.dumps({
            "lib": "mlx", "dtype": "float32",
            "results": [{"seed": 0, "status": "mismatch", "fuzzcheck": "confirmed", "eager": "within"}],
        })
        return SimpleNamespace(returncode=1, stdout=body, stderr="")

    monkeypatch.setattr(fused_dag, "run_mlx_dag", flaky_eager)
    monkeypatch.setattr(driver.subprocess, "run", fake_run_ok)
    _, fs_flaky, _ = driver.run_fused_dag("mlx", seeds=1, dtypes=("float32",), out=str(tmp_path), tag="_flaky")
    assert fs_flaky[0]["reps"] == 1
    assert fs_flaky[0]["tier"] == "suspect"

    # 4) Valid 3/3 + valid fresh JSON confirms and passes Lean seal verification
    monkeypatch.setattr(fused_dag, "run_mlx_dag", lambda dag, dtype="float32": dict(good_res))
    _, fs_ok, st_ok = driver.run_fused_dag("mlx", seeds=1, dtypes=("float32",), out=str(tmp_path), tag="_ok")
    assert isinstance(st_ok, RunStatus)
    assert len(fs_ok) == 1
    assert fs_ok[0]["reps"] == 3
    assert fs_ok[0]["fresh"] == "REPRODUCED"
    assert fs_ok[0]["tier"] == "confirmed"
    assert fs_ok[0]["details"]["lean"] == "verified: verdictcheck fused-dag"

    # 5) Forged record without a Lean seal is rejected by seal.verify_dict_records (exit 4 / ToolError)
    monkeypatch.setattr(observed, "check", lambda rec, path, obs: None)
    with pytest.raises(ToolError, match="unsealed"):
        driver.run_fused_dag("mlx", seeds=1, dtypes=("float32",), out=str(tmp_path), tag="_forged")


# --------------------------------------------------------------------------- BUG237

def test_bug237_run_random_ops_uses_random_invariant_kind_and_source(tmp_path, monkeypatch):
    """run_random_ops emits Finding with kind='random-invariant' and details['source']='random-invariant'."""
    def fake_suite(lib, *, seed=0, fresh=True):
        tier, note = random_ops.judge_violation("range", True, 3, True, "REPRODUCED")
        return [{
            "lib": lib,
            "check": "uniform_f32",
            "invariant": "range",
            "tier": tier,
            "reps": 3,
            "cpu_ok": True,
            "fresh": "REPRODUCED",
            "message": "out of range",
            "lean": note,
        }]

    monkeypatch.setattr(random_ops, "run_suite", fake_suite)
    _, fs, st = driver.run_random_ops("mlx", seed=0, out=str(tmp_path), fresh=True)
    assert isinstance(st, RunStatus)
    assert len(fs) == 1
    assert fs[0].tier == CONFIRMED
    assert fs[0].kind == "random-invariant"
    assert fs[0].details["source"] == "random-invariant"


# --------------------------------------------------------------------------- BUG127 & BUG128

def test_bug127_bug128_cross_framework_uses_run_device_fresh_subprocess_and_seal(tmp_path, monkeypatch):
    """run_cross_framework calls core.run_device, verifies fresh subprocess, seals with source='fuzz',
    and driver.run_cross_framework returns (path, list[Finding], RunStatus)."""
    x = np.array([1.0, 2.0, 3.0, 4.0], dtype=np.float32)
    y = np.array([10.0, 20.0, 30.0, 40.0], dtype=np.float32)
    fixed_case = Case("add", "mlx", "float32", {"x": x, "y": y}, seed=7)
    good = [np.array([11.0, 22.0, 33.0, 44.0], dtype=np.float32)]
    bad = [np.array([11.0, 99.0, 33.0, 44.0], dtype=np.float32)]

    monkeypatch.setattr(CF, "make_case", lambda spec, seed, lib: fixed_case)

    def fake_run_device(spec, case, dev, sentinel_shapes=None):
        if spec.lib == "mlx" and dev == "gpu":
            return bad, None
        return good, None

    monkeypatch.setattr(CF, "run_device", fake_run_device)

    # 1) Fresh subprocess returns CLEAN -> must stay SUSPECT even with 3/3 in-process repeats
    monkeypatch.setattr(
        CF.subprocess, "run",
        lambda cmd, **kw: SimpleNamespace(returncode=0, stdout=json.dumps({"reproduced": False}) + "\n", stderr=""),
    )
    _, fs_clean, _ = CF.run_cross_framework(ops=["add"], seed=7, cases_per_op=1, out=str(tmp_path), tag="_clean")
    assert len(fs_clean) == 1
    assert fs_clean[0]["tier"] == "suspect"

    # 2) Fresh subprocess returns non-zero exit -> ERROR -> stays SUSPECT
    monkeypatch.setattr(
        CF.subprocess, "run",
        lambda cmd, **kw: SimpleNamespace(returncode=1, stdout="", stderr="crash"),
    )
    _, fs_err, _ = CF.run_cross_framework(ops=["add"], seed=7, cases_per_op=1, out=str(tmp_path), tag="_err")
    assert len(fs_err) == 1
    assert fs_err[0]["tier"] == "suspect"

    # 3) Fresh subprocess returns REPRODUCED on tested hardware -> CONFIRMED, sealed with source="fuzz"
    monkeypatch.setattr(doctor, "current_build", lambda: TESTED_BUILD)
    monkeypatch.setattr(
        CF.subprocess, "run",
        lambda cmd, **kw: SimpleNamespace(returncode=0, stdout=json.dumps({"reproduced": True}) + "\n", stderr=""),
    )
    out_path, fs_ok, status_str = CF.run_cross_framework(
        ops=["add"], seed=7, cases_per_op=1, out=str(tmp_path), tag="_ok",
    )
    assert Path(out_path).is_file()
    assert "findings=1" in status_str
    assert len(fs_ok) == 1
    assert fs_ok[0]["tier"] == "confirmed"
    assert fs_ok[0]["details"]["source"] == "fuzz"
    assert fs_ok[0]["details"]["oracle"] == "cross-framework"

    # 4) Untested hardware caps CONFIRMED cross-framework finding to SUSPECT via hw_gate
    monkeypatch.setattr(doctor, "current_build", lambda: UNTESTED_BUILD)
    _, fs_untested, _ = CF.run_cross_framework(
        ops=["add"], seed=7, cases_per_op=1, out=str(tmp_path), tag="_untested",
    )
    assert len(fs_untested) == 1
    assert fs_untested[0]["tier"] == "suspect"
    assert fs_untested[0]["details"].get("untested_hardware") is True

    # 5) driver.run_cross_framework returns (path, list[Finding], RunStatus) compatible with cli._finish/exit_code
    monkeypatch.setattr(doctor, "current_build", lambda: TESTED_BUILD)
    dpath, dfindings, dstatus = driver.run_cross_framework(
        ops="add", seed=7, out=str(tmp_path), tag="_drv", cases_per_op=1,
    )
    assert Path(dpath).is_file()
    assert isinstance(dstatus, RunStatus)
    assert len(dfindings) == 1 and isinstance(dfindings[0], Finding)
    assert dfindings[0].tier == CONFIRMED
    assert exit_code(dfindings, dstatus) == FINDINGS


# --------------------------------------------------------------------------- BUG129

def test_bug129_metamorphic_round_class_and_exact_finalize_seals(tmp_path, monkeypatch):
    """Round-class/variant_error records tagged oracle='metamorphic' (kind_detail != 'metamorphic')
    seal and hw-gate as 'fuzz'; MetaTriage.run records (kind_detail == 'metamorphic') seal as 'metamorphic'."""
    monkeypatch.setattr(doctor, "current_build", lambda: TESTED_BUILD)

    # 1) Round-class / variant_error record: sealed by fuzz gate, tagged with oracle="metamorphic"
    with seal.ensure_session() as (seal_log, _owned):
        ok, note = observed.decide("fuzz", {
            "kind": "value", "dtype": "float32", "reps": 3, "cpu": "pass", "cpu32": None,
            "fresh": "REPRODUCED", "lean": [["confirmed", "within"]],
        })
        assert ok, note
        rec_round = {
            "id": "mlx-add-round", "tier": "confirmed", "kind": "numeric",
            "kind_detail": "value", "oracle": "metamorphic", "relation_class": "round",
            "details": {"lean": note},
        }
        rec_source = "metamorphic" if rec_round.get("kind_detail") == "metamorphic" else "fuzz"
        assert rec_source == "fuzz"
        runner.finalize_fuzz_record(rec_round, seal_log, source=rec_source)
        assert rec_round["tier"] == "confirmed"

    # 2) Same round-class record on untested hardware MUST be capped by measuredSources 'fuzz' gate
    monkeypatch.setattr(doctor, "current_build", lambda: UNTESTED_BUILD)
    with seal.ensure_session() as (seal_log, _owned):
        ok, note = observed.decide("fuzz", {
            "kind": "value", "dtype": "float32", "reps": 3, "cpu": "pass", "cpu32": None,
            "fresh": "REPRODUCED", "lean": [["confirmed", "within"]],
        })
        assert ok
        rec_round2 = {
            "id": "mlx-add-round2", "tier": "confirmed", "kind": "numeric",
            "kind_detail": "value", "oracle": "metamorphic", "relation_class": "round",
            "details": {"lean": note},
        }
        runner.finalize_fuzz_record(rec_round2, seal_log, source="fuzz")
        assert rec_round2["tier"] == "suspect"
        assert rec_round2["details"].get("untested_hardware") is True

    # 3) Exact metamorphic record (kind_detail == "metamorphic") verifies against metamorphic seal
    monkeypatch.setattr(doctor, "current_build", lambda: TESTED_BUILD)
    with seal.ensure_session() as (seal_log, _owned):
        ok, note = observed.decide("metamorphic", {
            "relation_class": "exact", "mismatch_kind": "value", "reps": 3,
            "specials": False, "cpu": "holds", "wrong": [], "fresh": "REPRODUCED",
        })
        assert ok, note
        rec_exact = {
            "id": "mlx-add-exact", "tier": "confirmed", "kind": "numeric",
            "kind_detail": "metamorphic", "oracle": "metamorphic", "relation_class": "exact",
            "details": {"lean": note},
        }
        runner.finalize_fuzz_record(rec_exact, seal_log, source="metamorphic")
        assert rec_exact["tier"] == "confirmed"

    # 4) metamorphic.run end-to-end with a round-class record from Triage.run succeeds (no ToolError: unsealed)
    seen_once = {"done": False}
    real_time = metamorphic.time.time
    t_start = real_time()
    monkeypatch.setattr(metamorphic.time, "time", lambda: t_start if not seen_once["done"] else t_start + 999.0)

    def fake_eval_meta(mc, mt, stats=None, log=print):
        seen_once["done"] = True
        ok2, note2 = observed.decide("fuzz", {
            "kind": "value", "dtype": "float32", "reps": 3, "cpu": "pass", "cpu32": None,
            "fresh": "REPRODUCED", "lean": [["confirmed", "within"]],
        })
        assert ok2
        rec = {
            "id": "mlx-add-round-e2e", "tier": "confirmed", "kind": "numeric",
            "lib": "mlx", "op": "add", "dtype": "float32", "kind_detail": "value",
            "message": "round variant failed", "reason": "3/3", "details": {"lean": note2},
        }
        return metamorphic._tag(rec, mc)

    monkeypatch.setattr(metamorphic, "evaluate_meta", fake_eval_meta)
    metamorphic.run("mlx", ops=["add"], budget_s=10.0, seed=0, outdir=str(tmp_path), tag="_meta", log=lambda _s: None)
    lines = (tmp_path / "findings_meta.jsonl").read_text().splitlines()
    assert len(lines) == 1
    saved = json.loads(lines[0])
    assert saved["tier"] == "confirmed" and saved["oracle"] == "metamorphic"


# --------------------------------------------------------------------------- BUG130

def test_bug130_crash_triage_and_sentinel_variant_seal_and_hw_gate(tmp_path, monkeypatch):
    """driver.crash_triage and sentinel_variant.run_variant_cases both enforce seal verification
    and cap_untested_dict."""
    # 1) crash_triage rejects unsealed CONFIRMED if observed.check is bypassed
    fake_py = tmp_path / "py"
    fake_py.write_text(
        f'#!/bin/sh\nexec "{sys.executable}" -c '
        '"import json, os, signal, sys; a=sys.argv; '
        'print(json.dumps({\'known\': None})) if \'--known\' in a else '
        '(print(\'[metal::Device] Unable to load kernel k\', flush=True), os.kill(os.getpid(), signal.SIGSEGV)) '
        'if a[a.index(\'--dev\')+1]==\'gpu\' else print(json.dumps({\'error\': None}))" "$@"\n'
    )
    fake_py.chmod(0o755)
    cur = {"lib": "mlx", "op": "add", "seed": 1, "oracle": "diff"}
    # Bypassing observed.check leaves tier='confirmed' without a seal -> must fail with ToolError
    monkeypatch.setattr(observed, "check", lambda rec, path, obs: None)
    with pytest.raises(ToolError, match="unsealed"):
        driver.crash_triage(str(fake_py), cur, str(tmp_path), "_t")

    # 2) sentinel_variant.run_variant_cases enforces hardware gate & seals
    lead = SimpleNamespace(kernel="max_f32", details={"rule": "identity-sentinel", "dir": "max", "sentinel": -1e4})
    cases = sentinel_variant.cases_for_lead(lead, lib="mlx", dtype="float32")
    assert cases

    monkeypatch.setattr(
        runner, "evaluate",
        lambda spec, case, **kw: EvalResult(mismatches=[Mismatch("value", ratio=10.0, n_bad=1, n_total=1)]),
    )

    # 2a) Unsealed confirmed record from Triage.run on tested hardware must raise ToolError
    monkeypatch.setattr(doctor, "current_build", lambda: TESTED_BUILD)
    from airlean.fuzz import triage as T
    monkeypatch.setattr(
        T.Triage, "run",
        lambda self, spec, case, res: {"id": "sv1", "tier": "confirmed", "kind": "numeric", "kind_detail": "value"},
    )
    with pytest.raises(ToolError, match="unsealed"):
        sentinel_variant.run_variant_cases(cases, "mlx", str(tmp_path))

    # 2b) Sealed record on untested hardware must be capped to SUSPECT (no hw_gate bypass)
    def sealed_triage_run(self, spec, case, res):
        ok, note = observed.decide("fuzz", {
            "kind": "value", "dtype": "float32", "reps": 3, "cpu": "pass", "cpu32": None,
            "fresh": "REPRODUCED", "lean": [["confirmed", "within"]],
        })
        assert ok
        return {
            "id": "sv2", "tier": "confirmed", "kind": "numeric", "kind_detail": "value",
            "details": {"lean": note},
        }

    monkeypatch.setattr(T.Triage, "run", sealed_triage_run)
    monkeypatch.setattr(doctor, "current_build", lambda: UNTESTED_BUILD)
    recs_untested = sentinel_variant.run_variant_cases(cases, "mlx", str(tmp_path))
    assert len(recs_untested) == 1
    assert recs_untested[0]["tier"] == "suspect"
    assert recs_untested[0]["details"].get("untested_hardware") is True

    # 2c) Sealed record on tested hardware remains confirmed
    monkeypatch.setattr(doctor, "current_build", lambda: TESTED_BUILD)
    recs_tested = sentinel_variant.run_variant_cases(cases, "mlx", str(tmp_path))
    assert len(recs_tested) == 1
    assert recs_tested[0]["tier"] == "confirmed"


# --------------------------------------------------------------------------- BUG131

@pytest.mark.parametrize("dtype", ["float32", "bfloat16"])
def test_bug131_ftz_preserves_signed_zero_for_cmp_exact(dtype):
    """ftz() must preserve the sign of -0.0 and negative subnormals so signed_zero=True catches mismatches."""
    vals = np.array([-0.0, 0.0, -1e-42, 1e-42, -1.0, 1.0], dtype=np.float64)
    flushed = tolerance.ftz(vals, dtype)
    assert list(flushed[:4]) == [0.0, 0.0, 0.0, 0.0]
    assert list(np.signbit(flushed[:4])) == [True, False, True, False]

    # -0.0 vs +0.0 with signed_zero=True must report a mismatch
    ms = tolerance.cmp_exact(np.array([-0.0], np.float32), np.array([0.0], np.float32), signed_zero=True, d=dtype)
    assert len(ms) == 1
    # negative subnormal vs +0.0 with signed_zero=True must report a mismatch
    ms_sub = tolerance.cmp_exact(np.array([-1e-42], np.float64), np.array([0.0], np.float64), signed_zero=True, d=dtype)
    assert len(ms_sub) == 1
    # negative subnormal vs -0.0 with signed_zero=True matches (both flush to -0.0)
    assert tolerance.cmp_exact(np.array([-1e-42], np.float64), np.array([-0.0], np.float64), signed_zero=True, d=dtype) == []
    # signed_zero=False remains unchanged (-0.0 == +0.0)
    assert tolerance.cmp_exact(np.array([-0.0], np.float32), np.array([0.0], np.float32), signed_zero=False, d=dtype) == []


# --------------------------------------------------------------------------- BUG133 & BUG134

def test_bug133_run_target_unlinks_stale_func_jsonl(tmp_path, monkeypatch):
    """run_target must unlink stale func.jsonl before _run so a crash does not read prior rows."""
    monkeypatch.setattr(bench, "SCRATCH", tmp_path)
    ctl = bench.Case("C-stale", "", "control", "", "torch215", "target",
                     dict(target="inductor", only="x", mode="functional", kinds=[]))
    wd = bench._workdir(ctl.id)
    stale = wd / "func.jsonl"
    stale.write_text(json.dumps({"case": "a", "status": "ok"}) + "\n")

    # Simulate target process crashing before writing func.jsonl
    monkeypatch.setattr(bench, "_run", lambda argv, timeout: (-11, "Segmentation fault"))
    r = bench.run_target(ctl, 60, 1)
    assert r.status == bench.ERROR
    assert not stale.exists()


def test_bug134_summarize_tracks_suspect_controls_separately():
    """SUSPECT_ONLY controls must appear under controls['suspect'] and not under controls['not_run']."""
    rows = [
        {"id": "C-clean", "bug": "", "section": "control", "cls": "", "status": bench.CLEAN,
         "labelled_known": None, "input_origin": "auto", "findings": []},
        {"id": "C-sus", "bug": "", "section": "control", "cls": "", "status": bench.SUSPECT_ONLY,
         "labelled_known": None, "input_origin": "auto", "findings": [{"tier": "suspect"}]},
        {"id": "C-err", "bug": "", "section": "control", "cls": "", "status": bench.ERROR,
         "labelled_known": None, "input_origin": "auto", "findings": []},
    ]
    s = bench.summarize(rows)
    c = s["controls"]
    assert c["suspect"] == ["C-sus"]
    assert c["not_run"] == ["C-err"]
    assert "C-sus" not in c["not_run"]
    assert bench.exit_code(s) == OK
    text = bench.format_summary(s)
    assert "suspect: ['C-sus']" in text


# --------------------------------------------------------------------------- BUG135

def test_bug135_ggml_latest_resolution_and_schedule_ordering(tmp_path, monkeypatch):
    """fetch_ggml('latest') resolves upstream tag/commit before _existing(), never stores literal 'latest',
    and schedule.run orders ggml builds cleanly."""
    from airlean.cli import formatting as cli_fmt

    monkeypatch.setattr(B, "ROOT", tmp_path / "hunt")
    monkeypatch.setattr(cli_fmt, "host_environment",
                        lambda: {"macos_build": "25D125", "metal_compiler": "32023", "airlean_commit": "abc"})
    monkeypatch.setattr(store, "results", lambda *p: tmp_path.joinpath("results", *p))
    monkeypatch.setattr(Hreport, "results", lambda *p: tmp_path.joinpath("results", *p))

    # 1) latest_ggml parses tags numerically (b13115 > b9999) and falls back to HEAD commit when no tags
    monkeypatch.setattr(B.shutil, "which", lambda name: f"/usr/bin/{name}")
    monkeypatch.setattr(
        B, "_run",
        lambda argv, env, what, timeout=3600: (
            "1111111111111111111111111111111111111111\trefs/tags/b9999\n"
            "2222222222222222222222222222222222222222\trefs/tags/b13115\n"
            "3333333333333333333333333333333333333333\trefs/tags/not-a-b-tag\n"
        ),
    )
    assert B.latest_ggml() == ("release", "b13115")

    monkeypatch.setattr(
        B, "_run",
        lambda argv, env, what, timeout=3600: (
            "" if "--tags" in argv else "abcdef1234567890abcdef1234567890abcdef12\tHEAD\n"
        ),
    )
    assert B.latest_ggml() == ("commit", "abcdef1234567890abcdef1234567890abcdef12")

    # 2) version_key handles b<N> tags (even 7-char hex-looking b131150) and pure hex commits cleanly
    assert B.version_key("b9999") < B.version_key("b13115") < B.version_key("b131150")
    assert B.version_key("deadbeef1234") == B.version_key("cafe00001234")

    # 3) fetch_ggml("latest") stores resolved tag, reuses when unchanged, and rebuilds when upstream advances
    current_tag = {"tag": "b13115", "sha": "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa"}
    monkeypatch.setattr(B, "latest_ggml", lambda: ("release", current_tag["tag"]))

    def fake_build_run(argv, env, what, timeout=3600):
        if "rev-parse" in argv:
            return current_tag["sha"] + "\n"
        if "--build" in argv:
            bld = Path(argv[argv.index("--build") + 1])
            (bld / "bin").mkdir(parents=True, exist_ok=True)
            tbo = bld / "bin" / "test-backend-ops"
            tbo.write_text(f"#!/bin/sh\necho {current_tag['tag']}\n")
            tbo.chmod(0o755)
        return ""

    monkeypatch.setattr(B, "_run", fake_build_run)
    b1, new1 = B.fetch("ggml", "latest")
    assert new1 and b1["version"] == "b13115" and b1["version"] != "latest"
    assert b1["id"].startswith("ggml-b13115-")

    # Second fetch of same upstream tag returns existing build
    b1_again, new1_again = B.fetch("ggml", "latest")
    assert not new1_again and b1_again["id"] == b1["id"]

    # Upstream advances to b13116 -> fetch("ggml", "latest") builds the new release
    current_tag.update(tag="b13116", sha="bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb")
    b2, new2 = B.fetch("ggml", "latest")
    assert new2 and b2["version"] == "b13116" and b2["id"] != b1["id"]

    # 4) schedule.run selects b1 as prev when b2 is fetched
    diff_calls: list[tuple[str, str, str]] = []
    monkeypatch.setattr(schedule, "verify", lambda lib, bs, **kw: 0)
    monkeypatch.setattr(schedule, "diff_target", lambda target, old, new, **kw: (diff_calls.append((target, old, new)), 0)[1])
    monkeypatch.setattr(Hreport, "write", lambda db=None: str(tmp_path / "index.html"))
    assert schedule.run(["ggml"], db=tmp_path / "hunt.db") == 0
    assert diff_calls == [("ggml", b1["id"], b2["id"])]


# --------------------------------------------------------------------------- BUG136

@pytest.mark.parametrize("exc_cls", [ProcessLookupError, PermissionError])
def test_bug136_killpg_errors_suppressed_on_timeout(tmp_path, monkeypatch, exc_cls):
    """os.killpg raising ProcessLookupError or PermissionError during timeout cleanup must not abort."""
    # 1) airlean/dev/versions.py:run
    repro = tmp_path / "repro.py"
    repro.write_text("import time; time.sleep(10)\n")
    venv = tmp_path / "venv"
    (venv / "bin").mkdir(parents=True)
    py = venv / "bin" / "python"
    py.symlink_to(sys.executable)

    real_killpg = os.killpg

    def raising_killpg(pgid, sig):
        real_killpg(pgid, sig)
        raise exc_cls("already gone / zombie")

    monkeypatch.setattr(versions.os, "killpg", raising_killpg)
    res = versions.run(repro, venv, timeout=0.05)
    assert res["exit"] is None
    assert "timed out" in res["result"]

    # 2) airlean/hunt/diff.py:replay
    class FakeProc:
        def __init__(self, out_path: Path):
            self.pid = 999999
            self.returncode = -9
            self._alive = True
            Path(str(out_path) + ".current").write_text(json.dumps(["add", 0, "diff"]))

        def poll(self):
            return None if self._alive else self.returncode

        def wait(self):
            self._alive = False
            return self.returncode

    out_jsonl = tmp_path / f"diff_{exc_cls.__name__}.jsonl"
    monkeypatch.setattr(D.subprocess, "Popen", lambda *a, **kw: FakeProc(out_jsonl))
    monkeypatch.setattr(D.os, "killpg", lambda pgid, sig: (_ for _ in ()).throw(exc_cls("gone")))
    monkeypatch.setattr(D.time, "sleep", lambda _s: None)
    # Advance time past case_timeout on second poll check
    ticks = iter([0.0, 0.0, 100.0, 100.0])
    monkeypatch.setattr(D.time, "time", lambda: next(ticks, 100.0))

    done = D.replay(venv, "mlx", [["add", 0, "diff"]], out_jsonl, case_timeout=1.0)
    assert "add:0:diff" in done
    assert done["add:0:diff"]["cls"] == "died"
    assert "hang" in done["add:0:diff"]["error"]
