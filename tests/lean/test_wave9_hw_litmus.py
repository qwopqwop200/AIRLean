"""Wave 9 regression tests for the Hardware Weak Memory Model Litmus Auto-Hunter:
- `lean/AIRLean/Model/Litmus.lean` (7 litmus kinds, MSL & HardwareProfile predicates, theorems)
- `lean/AIRLean/Verdict/LitmusGate.lean` (zero-FP verdict gate & reproducibility theorems)
- `airlean/hw/litmus.py` (wavecheck-backed MSL generation, histogram aggregation, Lean 4 gate & CLI runner)
"""
from __future__ import annotations

import ast
import json
import re
import subprocess
import sys
from pathlib import Path

import pytest

from airlean.hw.litmus import (
    FENCE_KINDS,
    LITMUS_KINDS,
    MEM_ORDERS,
    MEM_SCOPES,
    LitmusHistogram,
    LitmusObservation,
    LitmusSpec,
    canonical_weak_outcome,
    decide_litmus_lean,
    default_litmus_suite,
    detect_host_profile,
    evaluate_histogram,
    generate_litmus_kernel,
    is_weak_outcome,
)
from airlean.hw.litmus import main as litmus_main

REPO_ROOT = Path(__file__).resolve().parents[2]
LEAN_DIR = REPO_ROOT / "lean"
STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

HEADLINE_THEOREMS = (
    "AIRLean.Model.Litmus.corr_never_reorders_under_msl",
    "AIRLean.Model.Litmus.corr_never_reorders_under_profile",
    "AIRLean.Model.Litmus.mp_acqRel_forbids_weak",
    "AIRLean.Model.Litmus.mp_barrier_forbids_weak",
    "AIRLean.Model.Litmus.mp_relaxed_allowed_when_profile_permits",
    "AIRLean.Model.Litmus.litmus_specViolation_implies_not_allowed",
    "AIRLean.Model.Litmus.allowedUnderProfile_implies_msl",
    "AIRLean.Model.Litmus.testedProfiles_m6_allows_relaxed_mp",
    "AIRLean.Model.Litmus.testedProfiles_m1_flags_relaxed_device_mp_drift",
    "AIRLean.Verdict.LitmusGate.litmusGate_zero_fp_allowed",
    "AIRLean.Verdict.LitmusGate.litmusGate_confirmed_requires_repro",
    "AIRLean.Verdict.LitmusGate.litmusGate_single_run_never_confirmed",
    "AIRLean.Verdict.LitmusGate.litmusGate_mslViolation_confirmed",
    "AIRLean.Verdict.LitmusGate.litmusGate_profileDrift_confirmed",
    "AIRLean.Verdict.LitmusGate.litmusGate_corr_weak_confirmed",
)


def _ensure_litmus_lean_built() -> None:
    proc = subprocess.run(
        ["lake", "build", "AIRLean.Model.Litmus", "AIRLean.Verdict.LitmusGate"],
        cwd=LEAN_DIR,
        capture_output=True,
        text=True,
        timeout=300,
        check=False,
    )
    assert proc.returncode == 0, proc.stdout + "\n" + proc.stderr


def _parse_print_axioms(output: str) -> dict[str, set[str]]:
    """Parse Lean `#print axioms` output into `{theorem_name: set_of_axioms}`."""
    result: dict[str, set[str]] = {}
    no_ax = re.compile(r"^'([^']+)' does not depend on any axioms$")
    has_ax = re.compile(r"^'([^']+)' depends on axioms: \[(.*)\]$", re.DOTALL)
    # Collapse multi-line axiom lists into single records starting with `'`.
    records: list[str] = []
    for line in output.splitlines():
        if line.startswith("'"):
            records.append(line.strip())
        elif records and line.strip():
            records[-1] += " " + line.strip()
    for rec in records:
        m0 = no_ax.match(rec)
        if m0:
            result[m0.group(1)] = set()
            continue
        m1 = has_ax.match(rec)
        if m1:
            items = {a.strip() for a in m1.group(2).split(",") if a.strip()}
            result[m1.group(1)] = items
    return result


@pytest.mark.lean
def test_lean_litmus_modules_compile_and_forbidden_clean():
    """Both Lean modules must type-check cleanly, contain zero `partial def`, and pass `lean_forbidden.py`."""
    _ensure_litmus_lean_built()
    for rel in ("AIRLean/Model/Litmus.lean", "AIRLean/Verdict/LitmusGate.lean"):
        proc = subprocess.run(
            ["lake", "env", "lean", rel],
            cwd=LEAN_DIR,
            capture_output=True,
            text=True,
            timeout=180,
            check=False,
        )
        assert proc.returncode == 0, f"{rel} failed:\n{proc.stdout}\n{proc.stderr}"
        src = (LEAN_DIR / rel).read_text(encoding="utf-8")
        assert not re.search(r"\bpartial\s+def\b", src), f"`partial def` found in {rel}"

    forbidden_proc = subprocess.run(
        [sys.executable, str(REPO_ROOT / "scripts" / "lean_forbidden.py"), str(LEAN_DIR)],
        capture_output=True,
        text=True,
        timeout=60,
        check=False,
    )
    assert forbidden_proc.returncode == 0, forbidden_proc.stdout + "\n" + forbidden_proc.stderr


@pytest.mark.lean
def test_lean_litmus_axioms_standard_three_only():
    """Every headline theorem in `Model/Litmus.lean` and `Verdict/LitmusGate.lean` must use only
    the standard 3 Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)."""
    _ensure_litmus_lean_built()
    snippet = "\n".join(
        [
            "import AIRLean.Model.Litmus",
            "import AIRLean.Verdict.LitmusGate",
            *[f"#print axioms {thm}" for thm in HEADLINE_THEOREMS],
        ]
    )
    proc = subprocess.run(
        ["lake", "env", "lean", "--stdin"],
        input=snippet + "\n",
        cwd=LEAN_DIR,
        capture_output=True,
        text=True,
        timeout=180,
        check=False,
    )
    assert proc.returncode == 0, proc.stdout + "\n" + proc.stderr
    parsed = _parse_print_axioms(proc.stdout)
    for thm in HEADLINE_THEOREMS:
        assert thm in parsed, f"missing `#print axioms` output for {thm}:\n{proc.stdout}"
        extra = parsed[thm] - STANDARD_AXIOMS
        assert not extra, f"{thm} depends on non-standard axioms: {extra}"


def test_litmus_kernels_all_seven_kinds_valid_msl():
    """Generator emits well-formed MSL for all 7 litmus kinds across scopes, orders, fences, and thrash modes."""
    for kind in LITMUS_KINDS:
        weak = canonical_weak_outcome(kind)
        assert is_weak_outcome(kind, weak), f"canonical weak outcome not recognized for {kind}"
        for scope in MEM_SCOPES:
            for order in MEM_ORDERS:
                for fence in FENCE_KINDS:
                    for thrash in (True, False):
                        spec = LitmusSpec(
                            kind=kind,
                            scope=scope,
                            order=order,
                            fence=fence,
                            cache_thrash=thrash,
                        )
                        gen = generate_litmus_kernel(spec)
                        src = gen.source
                        assert gen.kernel_name == spec.name
                        assert "#include <metal_stdlib>" in src
                        assert "using namespace metal;" in src
                        assert f"kernel void {gen.kernel_name}(" in src
                        assert src.count("{") == src.count("}"), f"unbalanced braces in {gen.kernel_name}"
                        if thrash:
                            assert "device uint* scratch [[buffer(3)]]" in src
                            assert "scratch_mask" in src
                        else:
                            assert "device uint* scratch" not in src
                        if fence == "tg_barrier":
                            assert "threadgroup_barrier(" in src
                        if fence == "device_barrier":
                            assert "atomic_thread_fence(mem_flags::mem_device" in src
                        if scope == "threadgroup":
                            assert "threadgroup atomic_uint tg_mem[64];" in src
                        else:
                            assert "LITMUS_STRIDE" in src

    suite = default_litmus_suite()
    assert {s.kind for s in suite} == set(LITMUS_KINDS)
    assert {s.scope for s in suite} == set(MEM_SCOPES)

    with pytest.raises(ValueError):
        LitmusSpec(kind="INVALID")
    with pytest.raises(ValueError):
        LitmusSpec(kind="MP", scope="simdgroup")
    with pytest.raises(ValueError):
        LitmusSpec(kind="MP", order="consume")
    with pytest.raises(ValueError):
        LitmusSpec(kind="MP", fence="magic")


def test_litmus_histogram_evaluation_wavecheck():
    """Wavecheck-backed histogram evaluation enforces zero-FP and reproducibility rules."""
    m6 = detect_host_profile(profile_id="apple-m6-macos-27.2-26b123")
    m1 = detect_host_profile(profile_id="apple-m1-macos-27.2-26b131")

    # 1. CoRR violation reproduced on real hardware -> CONFIRMED msl-spec-violation
    corr_spec = LitmusSpec("CoRR", "device", "relaxed", "none")
    corr_hist = LitmusHistogram(
        spec=corr_spec,
        counts={(1, 1, 0, 0): 4090, (2, 2, 0, 0): 4, (2, 1, 0, 0): 2},
        reproducible_runs=3,
        hardware_confirmed=True,
    )
    v_corr = evaluate_histogram(corr_hist, m6)
    assert v_corr.classification == "msl-spec-violation"
    assert v_corr.tier == "confirmed"
    assert v_corr.flagged is True
    assert v_corr.weak_count == 2
    assert v_corr.weak_outcome == (2, 1, 0, 0)

    # 2. Expected weak relaxed MP on M6 -> expected-weak, NEVER flagged
    mp_relaxed = LitmusSpec("MP", "device", "relaxed", "none")
    mp_hist = LitmusHistogram(
        spec=mp_relaxed,
        counts={(1, 1, 0, 0): 3000, (0, 0, 0, 0): 1000, (1, 0, 0, 0): 96},
        reproducible_runs=3,
        hardware_confirmed=True,
    )
    v_m6 = evaluate_histogram(mp_hist, m6)
    assert v_m6.classification == "expected-weak"
    assert v_m6.tier == "none"
    assert v_m6.flagged is False

    # 3. Same relaxed MP weak outcome on M1 (profile expects 0 weak) -> CONFIRMED profile-drift
    v_m1 = evaluate_histogram(mp_hist, m1)
    assert v_m1.classification == "profile-drift"
    assert v_m1.tier == "confirmed"
    assert v_m1.flagged is True

    # 4. Single flaky run on CoRR violation -> SUSPECT (never CONFIRMED)
    flaky_corr = LitmusHistogram(
        spec=corr_spec,
        counts={(2, 2, 0, 0): 4095, (2, 1, 0, 0): 1},
        reproducible_runs=1,
        hardware_confirmed=True,
    )
    v_flaky = evaluate_histogram(flaky_corr, m6)
    assert v_flaky.classification == "msl-spec-violation"
    assert v_flaky.tier == "suspect"
    assert v_flaky.flagged is True

    # 5. Unconfirmed (non-hardware) run -> SUSPECT even with reproducible_runs >= 2
    mock_corr = LitmusHistogram(
        spec=corr_spec,
        counts={(2, 2, 0, 0): 4090, (2, 1, 0, 0): 6},
        reproducible_runs=3,
        hardware_confirmed=False,
    )
    v_mock = evaluate_histogram(mock_corr, m6)
    assert v_mock.classification == "msl-spec-violation"
    assert v_mock.tier == "suspect"
    assert v_mock.flagged is True

    # 6. Zero weak outcomes -> consistent, never flagged
    clean_hist = LitmusHistogram(
        spec=LitmusSpec("MP", "device", "acq_rel", "none"),
        counts={(1, 1, 0, 0): 2048, (0, 0, 0, 0): 2048},
        reproducible_runs=0,
        hardware_confirmed=True,
    )
    v_clean = evaluate_histogram(clean_hist, m6)
    assert v_clean.classification == "consistent"
    assert v_clean.tier == "none"
    assert v_clean.flagged is False


@pytest.mark.lean
def test_litmus_wavecheck_matrix_all_seven_kinds():
    """Compiled Lean `wavecheck litmus_gate` decides all 7 litmus kinds consistently."""
    m6 = detect_host_profile(profile_id="apple-m6-macos-27.2-26b123")
    m1 = detect_host_profile(profile_id="apple-m1-macos-27.2-26b131")

    expected = [
        (LitmusSpec("CoRR", "device", "relaxed", "none"), m6, 5, True, 3, "msl-spec-violation", "confirmed", True),
        (LitmusSpec("CoRR", "threadgroup", "relaxed", "none"), m1, 1, True, 1, "msl-spec-violation", "suspect", True),
        (LitmusSpec("MP", "device", "acq_rel", "none"), m6, 2, True, 2, "msl-spec-violation", "confirmed", True),
        (LitmusSpec("MP", "device", "relaxed", "none"), m6, 40, True, 3, "expected-weak", "none", False),
        (LitmusSpec("MP", "device", "relaxed", "none"), m1, 40, True, 3, "profile-drift", "confirmed", True),
        (LitmusSpec("MP", "threadgroup", "relaxed", "tg_barrier"), m6, 3, True, 2, "msl-spec-violation", "confirmed", True),
        (LitmusSpec("SB", "device", "seq_cst", "none"), m6, 4, True, 2, "msl-spec-violation", "confirmed", True),
        (LitmusSpec("LB", "device", "acq_rel", "none"), m6, 2, True, 2, "msl-spec-violation", "confirmed", True),
        (LitmusSpec("IRIW", "device", "seq_cst", "none"), m6, 2, True, 2, "msl-spec-violation", "confirmed", True),
        (LitmusSpec("WRC", "device", "acq_rel", "none"), m6, 2, True, 2, "msl-spec-violation", "confirmed", True),
        (LitmusSpec("RWC", "device", "relaxed", "device_barrier"), m6, 3, True, 2, "msl-spec-violation", "confirmed", True),
        (LitmusSpec("MP", "device", "acq_rel", "none"), m6, 0, True, 0, "consistent", "none", False),
    ]
    cases = [
        LitmusObservation(spec, prof, 4096, wc, canonical_weak_outcome(spec.kind), hwc, repro)
        for spec, prof, wc, hwc, repro, *_ in expected
    ]
    verdicts = decide_litmus_lean(cases)
    assert len(verdicts) == len(expected)
    for lv, (_, _, _, _, _, cls, tier, flagged) in zip(verdicts, expected, strict=True):
        assert lv.decider == "lean"
        assert lv.classification == cls
        assert lv.tier == tier
        assert lv.flagged is flagged


def test_litmus_cli_from_histogram_json(tmp_path: Path, capsys: pytest.CaptureFixture[str]):
    """CLI `--from-histogram` supports mock JSON histograms and exits 1 only on CONFIRMED findings."""
    expected_weak = LitmusHistogram(
        spec=LitmusSpec("MP", "device", "relaxed", "none"),
        counts={(1, 1, 0, 0): 1000, (1, 0, 0, 0): 24},
        reproducible_runs=3,
        hardware_confirmed=True,
    )
    clean_file = tmp_path / "expected_weak.json"
    clean_file.write_text(json.dumps([expected_weak.to_dict()]), encoding="utf-8")

    rc_clean = litmus_main(["--from-histogram", str(clean_file), "--profile", "apple-m6-macos-27.2-26b123", "--json"])
    assert rc_clean == 0
    payload_clean = json.loads(capsys.readouterr().out)
    assert len(payload_clean) == 1
    assert payload_clean[0]["classification"] == "expected-weak"
    assert payload_clean[0]["flagged"] is False

    corr_bad = LitmusHistogram(
        spec=LitmusSpec("CoRR", "device", "relaxed", "none"),
        counts={(2, 2, 0, 0): 1000, (2, 1, 0, 0): 5},
        reproducible_runs=3,
        hardware_confirmed=True,
    )
    bad_file = tmp_path / "corr_violation.json"
    bad_file.write_text(json.dumps([corr_bad.to_dict()]), encoding="utf-8")

    rc_bad = litmus_main(["--from-histogram", str(bad_file), "--profile", "apple-m6-macos-27.2-26b123", "--json"])
    assert rc_bad == 1
    payload_bad = json.loads(capsys.readouterr().out)
    assert len(payload_bad) == 1
    assert payload_bad[0]["classification"] == "msl-spec-violation"
    assert payload_bad[0]["tier"] == "confirmed"
    assert payload_bad[0]["flagged"] is True


def test_hw_litmus_packaging_and_stdlib_boundaries():
    """Shipped `airlean/hw/litmus.py` must never import dev-only packages."""
    dev_prefixes = ("airlean.dev", "airlean.fuzz", "airlean.hunt", "airlean.targets")
    rel = "airlean/hw/litmus.py"
    assert not (REPO_ROOT / "airlean/hw/litmus_kernels.py").exists()
    tree = ast.parse((REPO_ROOT / rel).read_text(encoding="utf-8"), filename=rel)
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for alias in node.names:
                assert not alias.name.startswith(dev_prefixes), f"forbidden import {alias.name} in {rel}"
        elif isinstance(node, ast.ImportFrom) and node.module:
            assert not node.module.startswith(dev_prefixes), f"forbidden import {node.module} in {rel}"
