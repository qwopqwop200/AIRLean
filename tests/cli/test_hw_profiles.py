"""Tests for declarative hardware validation profiles (`airlean/hw/profiles/*.json`),
`scripts/sync_hw_profiles.py`, `scripts/hw_profile.py`, and Lean `HwProfiles`/`hwGate` parity."""
from __future__ import annotations

import importlib.util
import json
import subprocess
from pathlib import Path

import jsonschema
import pytest

from airlean.gpu import mathtab
from airlean.hw import registry
from airlean.lean import verdict
from airlean.paths import REPO
from airlean.tools import doctor

SCHEMA_PATH = REPO / "docs" / "schema" / "hw-profile-v1.json"


def _load_script(name: str):
    spec = importlib.util.spec_from_file_location(name, REPO / "scripts" / f"{name}.py")
    assert spec and spec.loader
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def test_committed_profiles_match_schema_and_validator():
    schema = json.loads(SCHEMA_PATH.read_text(encoding="utf-8"))
    validator = jsonschema.Draft202012Validator(schema)
    files = sorted(registry.PROFILES_DIR.glob("*.json"))
    assert files, "at least one hardware profile must be committed"
    for path in files:
        data = json.loads(path.read_text(encoding="utf-8"))
        schema_errs = [e.message for e in validator.iter_errors(data)]
        assert not schema_errs, f"{path.name}: {schema_errs}"
        assert registry.validate_profile(data, filename=path.name) == []


def test_sync_hw_profiles_is_up_to_date():
    sync_mod = _load_script("sync_hw_profiles")
    assert sync_mod.sync(check=True) == 0


def test_registry_matches_doctor_mathtab_and_lean_tables():
    profiles = registry.load_profiles()
    assert doctor.TESTED == {p.build_key for p in profiles}
    assert mathtab.KNOWN == {p.chip: p.mathtab_sha256 for p in profiles if p.mathtab_sha256}

    tables = verdict.decide("tables", {"op": "tables"})
    assert set(tables["measured_rules"]) == set(registry.MEASURED_RULES)
    assert set(tables["measured_sources"]) == set(registry.MEASURED_SOURCES)
    assert {tuple(b) for b in tables["tested_builds"]} == doctor.TESTED

    lean_profs = {p["id"]: p for p in tables["tested_profiles"]}
    assert set(lean_profs) == {p.id for p in profiles}
    for p in profiles:
        lp = lean_profs[p.id]
        assert (lp["family"], lp["macos"], lp["os_build"], lp["chip"]) == p.build_key
        assert lp["verified_rules"] == list(p.verified_rules)
        assert lp["verified_sources"] == list(p.verified_sources)
        assert lp["allows_measured_tags"] is p.allows_measured_tags
        assert lp["limits"]["max_threads_per_threadgroup"] == p.limits.max_threads_per_threadgroup
        assert lp["limits"]["tg_memory_works"] == p.limits.tg_memory_works
        assert lp["limits"]["grid_axis_wrap"] == p.limits.grid_axis_wrap


def test_multi_chip_and_partial_profile_sync_roundtrip(tmp_path: Path):
    """Adding a second Apple Silicon chip (even a partial profile with no math tables) works
    with zero manual edits to Lean or docs."""
    sync_mod = _load_script("sync_hw_profiles")
    pdir = tmp_path / "profiles"
    pdir.mkdir()
    for src in registry.PROFILES_DIR.glob("*.json"):
        (pdir / src.name).write_text(src.read_text(encoding="utf-8"), encoding="utf-8")

    m2 = {
        "schema_version": 1,
        "id": "apple-m2-max-macos-26.2-25c56",
        "chip": "Apple M2 Max",
        "family": "Apple8",
        "macos": "26.2",
        "os_build": "25C56",
        "metal_toolchain": "32023.850",
        "limits": {
            "simd_width": 32,
            "max_threads_per_threadgroup": 1024,
            "tg_memory_api_limit": 32768,
            "tg_memory_works": 65536,
            "grid_axis_wrap": 4294967296,
        },
        "mathtab_sha256": None,
        "verified_rules": ["grid-axis-wrap", "launch-threads", "launch-tg-memory"],
        "verified_sources": [],
        "allows_measured_tags": False,
        "notes": "Partial fast profile on M2 Max.",
    }
    (pdir / f"{m2['id']}.json").write_text(json.dumps(m2, indent=2) + "\n", encoding="utf-8")

    profiles = registry.load_profiles(pdir)
    assert len(profiles) >= 2
    got = registry.profile_for("apple8", "26.2.1", "25c56", "Apple M2 Max", profiles_dir=pdir)
    assert got is not None and not got.is_full and got.mathtab_sha256 is None

    lean_out = tmp_path / "HwProfiles.lean"
    compat_out = tmp_path / "compat.md"
    compat_out.write_text((REPO / "docs" / "compat.md").read_text(encoding="utf-8"), encoding="utf-8")
    assert sync_mod.sync(profiles_dir=pdir, lean_out=lean_out, compat_doc=compat_out, check=False) == 0
    assert sync_mod.sync(profiles_dir=pdir, lean_out=lean_out, compat_doc=compat_out, check=True) == 0

    lean_src = lean_out.read_text(encoding="utf-8")
    assert '"Apple M2 Max"' in lean_src and "allowsMeasuredTags := false" in lean_src
    doc_src = compat_out.read_text(encoding="utf-8")
    assert "Apple M2 Max" in doc_src and "partial (3/9 rules)" in doc_src


def test_hw_profile_derive_from_results_full_and_partial():
    hp = _load_script("hw_profile")
    baseline = json.loads((REPO / "eval" / "research" / "results.json").read_text(encoding="utf-8"))
    full = hp.derive_profile(
        baseline,
        mathtab_sha256="cf56e8762301c7f3c630c91642a60b276870920e49381f64aad1a7f70acb8032",
        canaries_ok=True,
    )
    assert full.is_full
    assert set(full.verified_rules) == set(registry.MEASURED_RULES)
    assert set(full.verified_sources) == set(registry.MEASURED_SOURCES)
    assert full.allows_measured_tags is True

    # Missing mathtab + failed ordering probe conservatively drops dependent rules (no false positives)
    partial_res = dict(baseline)
    partial_res["hazards.ordering"] = {"_error": "timeout"}
    partial_res.pop("memory.message_passing", None)
    partial = hp.derive_profile(
        partial_res,
        chip="Apple M3 Pro",
        family="Apple9",
        macos="26.2",
        os_build="25C56",
        mathtab_sha256=None,
    )
    assert not partial.is_full
    assert "gpu-interp-mismatch" not in partial.verified_rules
    assert "dispatch-race" not in partial.verified_rules
    assert "race-relaxed-flag" not in partial.verified_rules
    assert "diffexec" not in partial.verified_sources
    assert partial.allows_measured_tags is False
    assert "launch-threads" in partial.verified_rules
    assert "launch-tg-memory" in partial.verified_rules
    assert partial.id == "apple-m3-pro-macos-26.2-25c56"

    # M1/M2-style 48 KiB threadgroup memory cliff + gpu_validation_ok without Xcode toolchain:
    # `launch-tg-memory` (fires only > 64 KiB) is sound when 48 KiB works and > 64 KiB fails,
    # while `gpu-interp-mismatch` / `diffexec` / `allows_measured_tags` stay locked.
    m1_like = json.loads(json.dumps(baseline))
    m1_like["hazards.limits"]["tg_fill/dynamic_65536B/1tg"]["mismatches"] = 4
    m1_like["hazards.limits"]["tg_fill/dynamic_65536B/128tg"]["mismatches"] = 512
    m1_like["fp.conversions"]["safe"]["bf16_eq_rne_ftz_input"] = 0.996188
    m1_like["anomalies"]["bf16_uniform_conversion"]["reproduced"] = False
    m1_like["memory.message_passing"]["plain_data+relaxed_atomic_flag"]["weak_flag1_data0"] = 0
    m1_prof = hp.derive_profile(
        m1_like,
        chip="Apple M1",
        family="Apple7",
        macos="26.7",
        os_build="25G342",
        mathtab_sha256=None,
        canaries_ok=False,
        gpu_validation_ok=True,
    )
    assert m1_prof.limits.tg_memory_works == 49152
    assert m1_prof.fp32_ftz is True
    assert m1_prof.tensor_nax is False
    assert set(m1_prof.verified_rules) == {
        "grid-axis-wrap",
        "launch-threads",
        "launch-tg-memory",
        "dispatch-race",
        "dispatch-race-war-waw",
        "misaligned-merged-load",
    }
    assert set(m1_prof.verified_sources) == {"fuzz", "op-cpu-check"}
    assert m1_prof.allows_measured_tags is False

    # M6 (Apple11)-style non-FTZ fp32/bf16 + NAX + skipped >64 KiB panic entries -> full 9/9
    m6_like = json.loads(json.dumps(baseline))
    m6_like["fp.denormals"]["f32_safe"]["x+0"] = "2.15239e-42"
    m6_like["fp.denormals"]["f32_fast"]["x+0"] = "2.15239e-42"
    m6_like["fp.arithmetic"]["f32_safe"]["mul"]["bit_exact_vs_correctly_rounded_no_ftz"] = 1.0
    m6_like["fp.conversions"]["safe"]["bf16_eq_rne_ftz_input"] = 0.996188
    m6_like["fp.conversions"]["safe"]["bf16_eq_rne"] = 1.0
    m6_like["fp.fract_mix_sign"]["safe"]["sign_f32_mismatches"] = 42
    m6_like["fp.fract_mix_sign"]["safe"]["precise_fract_f32_mismatches"] = 42
    m6_like["tensor"]["layout"]["half_half_float_16x32x16_1sg"]["formula_check"]["simdgroup_matrix_mapping_fraction"] = 0.25
    m6_like["hazards.limits"]["tg_fill/dynamic_98304B/1tg"] = {"status": 0, "completed": False, "error": "skipped on Apple11"}
    m6_like["hazards.limits"]["tg_fill/dynamic_98304B/128tg"] = {"status": 0, "completed": False, "error": "skipped on Apple11"}
    m6_like["hazards.limits"]["tg_fill/dynamic_131072B/1tg"] = {"status": 0, "completed": False, "error": "skipped on Apple11"}
    m6_like["hazards.limits"]["tg_fill/dynamic_131072B/128tg"] = {"status": 0, "completed": False, "error": "skipped on Apple11"}
    m6_prof = hp.derive_profile(
        m6_like,
        chip="Apple M6",
        family="Apple11",
        macos="27.2",
        os_build="26B123",
        mathtab_sha256="cf56e8762301c7f3c630c91642a60b276870920e49381f64aad1a7f70acb8032",
        canaries_ok=True,
    )
    assert m6_prof.is_full
    assert m6_prof.fp32_ftz is False
    assert m6_prof.tensor_nax is True
    assert m6_prof.limits.tg_memory_works == 65536


def test_default_ftz_and_nax_helpers():
    assert registry.default_ftz_for(("Apple9", "27.2", "26B123", "Apple M4 Pro")) is None
    assert registry.default_ftz_for(("Apple7", "26.7", "25G342", "Apple M1")) is None
    assert registry.default_ftz_for(("Apple11", "27.2", "26B123", "Apple M6")) is False
    assert registry.default_ftz_for(("Apple12", "28.0", "27A1", "Apple M7")) is False
    assert registry.is_nax_build(("Apple9", "27.2", "26B123", "Apple M4 Pro")) is False
    assert registry.is_nax_build(("Apple11", "27.2", "26B123", "Apple M6")) is True
    assert registry.is_nax_build(("Apple10", "27.2", "26B123", "Apple M5")) is True


def test_nax_layout_verified_hooks_are_conservative_and_fail_closed(tmp_path: Path):
    """Committed M5 Pro (Apple10) profiles unlock NAX layout verification (measured via
    eval/research/probes/tensor.py --nax --full-dump: 27/27 coop + 10/10 conv2d bit-exact);
    M6 (Apple11), non-NAX chips, and unprofiled builds stay strictly false (fail-closed)."""
    m5_verified_ids = {
        "apple-m5-pro-macos-27.3-26c62",
        "apple-m5-pro-macos-27.3-26c91",
    }
    for p in registry.load_profiles():
        if p.id in m5_verified_ids:
            assert p.tensor_nax is True, p.id
            assert p.nax_coop_tensor_layout_verified is True, p.id
            assert p.nax_conv2d_layout_verified is True, p.id
            assert registry.is_nax_coop_tensor_layout_verified(p.build_key) is True
            assert registry.is_nax_conv2d_layout_verified(p.build_key) is True
        else:
            assert p.nax_coop_tensor_layout_verified is False, p.id
            assert p.nax_conv2d_layout_verified is False, p.id
            assert registry.is_nax_coop_tensor_layout_verified(p.build_key) is False
            assert registry.is_nax_conv2d_layout_verified(p.build_key) is False

    # Unprofiled Apple10/Apple11/Apple12 builds must fail closed (unlike is_nax_build)
    for build in (
        ("Apple10", "27.4", "26D1", "Apple M5 Max"),
        ("Apple11", "27.4", "26D1", "Apple M6 Pro"),
        ("Apple12", "28.0", "27A1", "Apple M7"),
        ("", "", "", ""),
    ):
        assert registry.is_nax_coop_tensor_layout_verified(build) is False
        assert registry.is_nax_conv2d_layout_verified(build) is False

    # Validation rejects non-bool values and rejects verified=True when tensor_nax=False
    base_m4 = json.loads(
        (registry.PROFILES_DIR / "apple-m4-pro-macos-27.2-26b123.json").read_text(encoding="utf-8")
    )
    bad_coop = dict(base_m4, nax_coop_tensor_layout_verified=True)
    errs = registry.validate_profile(bad_coop)
    assert any("nax_coop_tensor_layout_verified cannot be true when tensor_nax is false" in e for e in errs)

    bad_conv = dict(base_m4, nax_conv2d_layout_verified=True)
    errs = registry.validate_profile(bad_conv)
    assert any("nax_conv2d_layout_verified cannot be true when tensor_nax is false" in e for e in errs)

    bad_type = dict(base_m4, nax_coop_tensor_layout_verified="yes")
    errs = registry.validate_profile(bad_type)
    assert any("nax_coop_tensor_layout_verified must be a boolean" in e for e in errs)

    # An opt-in NAX profile with explicit verified=True unlocks ONLY its own verified flag(s)
    pdir = tmp_path / "profiles"
    pdir.mkdir()
    m5_verified = json.loads(
        (registry.PROFILES_DIR / "apple-m5-pro-macos-27.3-26c62.json").read_text(encoding="utf-8")
    )
    m5_verified["nax_coop_tensor_layout_verified"] = True
    m5_verified["nax_conv2d_layout_verified"] = False
    assert registry.validate_profile(m5_verified) == []
    (pdir / f"{m5_verified['id']}.json").write_text(json.dumps(m5_verified, indent=2) + "\n", encoding="utf-8")
    registry.load_profiles.cache_clear()
    try:
        key = ("Apple10", "27.3", "26C62", "Apple M5 Pro")
        assert registry.is_nax_coop_tensor_layout_verified(key, profiles_dir=pdir) is True
        assert registry.is_nax_conv2d_layout_verified(key, profiles_dir=pdir) is False
    finally:
        registry.load_profiles.cache_clear()


def test_nax_tensor_probe_non_nax_skip_and_dry_run(tmp_path: Path):
    """Portable NAX probe (`eval/research/probes/tensor.py`) handles non-NAX hosts, missing Metal,
    dry-run, and CLI output cleanly without crashing or claiming verified layouts."""
    from eval.research.probes import tensor as tensor_probe

    non_nax_host = {
        "chip": "Apple M4 Pro",
        "family": "Apple9",
        "family_number": 9,
        "macos": "27.2",
        "os_build": "26B123",
        "is_nax": False,
        "metal_available": True,
    }
    res = tensor_probe.nax_probe(require_nax=True, host=non_nax_host)
    assert res["status"] == "skipped_non_nax"
    assert res["host"] == non_nax_host
    assert res["profile_hooks_recommendation"]["nax_coop_tensor_layout_verified"] is False
    assert res["profile_hooks_recommendation"]["nax_conv2d_layout_verified"] is False

    no_metal = dict(non_nax_host, chip="", family="", family_number=None, metal_available=False)
    res_nm = tensor_probe.nax_probe(require_nax=True, host=no_metal)
    assert res_nm["status"] == "skipped_no_metal"
    assert res_nm["profile_hooks_recommendation"]["tensor_nax"] is False

    dry = tensor_probe.nax_probe(dry_run=True, host=non_nax_host)
    assert dry["status"] == "dry_run"
    shapes = {(tuple(c["shape"]), c["nsg"]) for c in dry["planned_matmul_cases"]}
    for want in (
        ((16, 16), 1),
        ((32, 32), 1),
        ((64, 64), 1),
        ((32, 64), 2),
        ((64, 32), 4),
        ((64, 64), 8),
    ):
        assert want in shapes
    assert {c["nsg"] for c in dry["planned_matmul_cases"]} >= {1, 2, 4, 8}
    assert {c["nsg"] for c in dry["planned_conv2d_cases"]} >= {1, 2, 4, 8}

    out_file = tmp_path / "nax_dry.json"
    assert tensor_probe.main(["--nax", "--dry-run", "-o", str(out_file)]) == 0
    written = json.loads(out_file.read_text(encoding="utf-8"))
    assert written["status"] == "dry_run"
    assert written["profile_hooks_recommendation"]["nax_coop_tensor_layout_verified"] is False
    assert written["profile_hooks_recommendation"]["nax_conv2d_layout_verified"] is False


def test_m1_m2_shipped_profiles_have_airlmt02_and_7of9_rules():
    for macos, build in (("26.7", "25G342"), ("27.2", "26B131")):
        for chip, fam in (("Apple M1", "Apple7"), ("Apple M2", "Apple8")):
            p = registry.profile_for(fam, macos, build, chip)
            assert p is not None
            assert len(p.verified_rules) == 7
            assert "gpu-interp-mismatch" in p.verified_rules
            assert "race-relaxed-flag" not in p.verified_rules
            assert "format-signature" not in p.verified_rules
            assert set(p.verified_sources) == {"fuzz", "op-cpu-check", "diffexec"}
            assert p.mathtab_sha256 == "163c4d59f32c2aaf03c7165ea413daab231f6bf25172bd3150bf4c7eb9bb227c"
            assert p.limits.tg_memory_works == 49152
            assert p.fp32_ftz is True
            assert p.tensor_nax is False

    for build in ("26C62", "26C91"):
        m5 = registry.profile_for("Apple10", "27.3", build, "Apple M5 Pro")
        assert m5 is not None
        assert m5.is_full
        assert m5.fp32_ftz is True
        assert m5.tensor_nax is True
        assert m5.nax_coop_tensor_layout_verified is True
        assert m5.nax_conv2d_layout_verified is True
        assert m5.limits.tg_memory_works == 65536
        assert m5.mathtab_sha256 == "cf56e8762301c7f3c630c91642a60b276870920e49381f64aad1a7f70acb8032"


def test_hw_profile_run_live_probes_uses_args_kwarg(monkeypatch):
    """Regression: `_run_live_probes` must pass probe kwargs via `args=` to `run_isolated`."""
    from eval.research import harness, run_probes

    hp = _load_script("hw_profile")
    seen_calls: list[tuple[str, str, dict | None]] = []

    def fake_run_isolated(mod, fn, *, validation=False, timeout=120, args=None):
        seen_calls.append((mod, fn, args))
        return {"ok": True}

    monkeypatch.setattr(harness, "run_isolated", fake_run_isolated)
    monkeypatch.setattr(run_probes, "PROBES", [("limits", "mod.limits", "run", {"n": 1}, False, 30)])
    monkeypatch.setattr(doctor, "probes", lambda: [doctor.Check(doctor.OK, "probe: GPU validation", "")])
    monkeypatch.setattr(mathtab, "measure", lambda: (_ for _ in ()).throw(RuntimeError("unfit")))

    results, mt_sha, canaries_ok, gpu_val_ok = hp._run_live_probes(fast=True)
    assert seen_calls == [("mod.limits", "run", {"n": 1})]
    assert results == {"limits": {"ok": True}}
    assert mt_sha is None
    assert canaries_ok is True and gpu_val_ok is True


@pytest.mark.lean
def test_lean_partial_profile_caps_unverified_rules_and_passes_verified():
    """Verify Lean's `hwGateWith` directly on a partial profile: verified rule passes,
    unverified measured rule/source/tag caps to SUSPECT, spec-only rule stays DEFINITE."""
    code = """
import AIRLean.Verdict.Guards
open AIRLean.Verdict Lean
def mkF (tier : String) (det : List (String × Json)) : Finding :=
  { kind := "launch-limit", tier, kernel := "k", message := "m", origin := "",
    address := .null, thread := .null, otherThread := .null, details := Json.mkObj det }
def partialProf : HardwareProfile :=
  { id := "test-m2", family := "Apple8", macos := "26.2", osBuild := "25C56", chip := "Apple M2",
    tgMemoryWorks := 49152,
    verifiedRules := ["launch-threads", "launch-tg-memory"], verifiedSources := [], allowsMeasuredTags := false }
def fullM4 : HardwareProfile :=
  { id := "test-m4", family := "Apple9", macos := "27.2", osBuild := "26B123", chip := "Apple M4 Pro",
    tgMemoryWorks := 65536,
    verifiedRules := measuredRules, verifiedSources := measuredSources, allowsMeasuredTags := true }
#eval
  let okVerified := hwGateWith (mkF DEFINITE [("rule", .str "launch-threads")]) (some partialProf) == (false, DEFINITE)
  let capUnverifiedRule := hwGateWith (mkF DEFINITE [("rule", .str "dispatch-race")]) (some partialProf) == (true, SUSPECT)
  let capUnverifiedSrc := hwGateWith (mkF CONFIRMED [("source", .str "diffexec")]) (some partialProf) == (true, SUSPECT)
  let capTag := hwGateWith (mkF DEFINITE [("measured", .bool true)]) (some partialProf) == (true, SUSPECT)
  let okSpecOnly := hwGateWith (mkF DEFINITE [("rule", .str "out-of-bounds")]) (some partialProf) == (false, DEFINITE)
  let tg56k := mkF DEFINITE [("rule", .str "launch-tg-memory"), ("static", .num 0), ("dynamic", .num 57344)]
  let okTgM2 := hwGateWith tg56k (some partialProf) == (false, DEFINITE)
  let capTgM4 := hwGateWith tg56k (some fullM4) == (true, SUSPECT)
  if okVerified && capUnverifiedRule && capUnverifiedSrc && capTag && okSpecOnly && okTgM2 && capTgM4 then "OK" else "FAIL"
"""
    r = subprocess.run(
        ["lake", "env", "lean", "--stdin"],
        cwd=REPO / "lean",
        input=code,
        capture_output=True,
        text=True,
        timeout=120,
    )
    assert r.returncode == 0, r.stderr
    assert '"OK"' in r.stdout, r.stdout
