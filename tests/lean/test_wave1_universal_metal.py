"""Comprehensive Wave 1 verification tests:
- Pure Lean 4 compilation, zero-forbidden scan, zero-partial-def check, and `#print axioms`
  audit (standard 3 axioms only) for all 7 new Lean modules.
- Kernel-checked Lean buggy vs fixed pairs for AbiLayout, AllocMismatch, FastMathElision,
  CompilerTriangulate, MslUbLint, PartialTg, and PartialTgReduction.
- Unit tests (including buggy vs fixed pairs) for `metallib_audit.py`, `harness.py`, `abi.py`,
  `tg_sweep.py`, and `air_emi.py`, plus shipped-vs-dev import boundary enforcement.
"""
from __future__ import annotations

import ast
import re
import subprocess
import sys
from pathlib import Path

import pytest

from airlean.checks import abi, harness, metallib_audit, tg_sweep
from airlean.checks.kernel import validate_launch_spec
from airlean.dispatch import DEFINITE, SUSPECT, Dispatch, Finding
from airlean.fuzz import air_emi

REPO_ROOT = Path(__file__).resolve().parents[2]
LEAN_DIR = REPO_ROOT / "lean"

NEW_LEAN_MODULES: tuple[str, ...] = (
    "AIRLean.Verdict.AbiLayout",
    "AIRLean.Api.AllocMismatch",
    "AIRLean.Verdict.FastMathElision",
    "AIRLean.Verdict.CompilerTriangulate",
    "AIRLean.Verdict.MslUbLint",
    "AIRLean.Symb.PartialTg",
    "AIRLean.Check.PartialTgReduction",
)

NEW_LEAN_FILES: tuple[Path, ...] = tuple(
    LEAN_DIR / (mod.replace(".", "/") + ".lean") for mod in NEW_LEAN_MODULES
)

ALLOWED_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})

HEADLINE_THEOREMS: tuple[str, ...] = (
    "AIRLean.Verdict.AbiLayout.airStructFromLayout_fields_fit",
    "AIRLean.Verdict.AbiLayout.checkStructAbi_sound",
    "AIRLean.Verdict.AbiLayout.checkStructAbiAll_sound",
    "AIRLean.Verdict.AbiLayout.checkStructAbi_reflexive",
    "AIRLean.Verdict.AbiLayout.dead_field_never_mismatches",
    "AIRLean.Verdict.AbiLayout.dead_trailing_no_stride_skew",
    "AIRLean.Api.AllocMismatch.checkAllocExtent_sound",
    "AIRLean.Api.AllocMismatch.checkAllocExtent_complete",
    "AIRLean.Api.AllocMismatch.checkIndirectRange_sound",
    "AIRLean.Api.AllocMismatch.checkIndirectRange_exact_iff",
    "AIRLean.Api.AllocMismatch.detectWrap32_sound",
    "AIRLean.Api.AllocMismatch.detectWrap32_below_u32_none",
    "AIRLean.Verdict.FastMathElision.strict_site_not_elided",
    "AIRLean.Verdict.FastMathElision.strict_mode_never_elides",
    "AIRLean.Verdict.FastMathElision.checkFastMathElision_definite_sound",
    "AIRLean.Verdict.CompilerTriangulate.triangulate_miscompile_witness",
    "AIRLean.Verdict.CompilerTriangulate.triangulate_agree_iff",
    "AIRLean.Verdict.CompilerTriangulate.triangulate_evaluator_drift_iff",
    "AIRLean.Verdict.CompilerTriangulate.triangulate_disjoint",
    "AIRLean.Verdict.CompilerTriangulate.triangulateFc_miscompile_witness",
    "AIRLean.Verdict.MslUbLint.checkClampInt_sound",
    "AIRLean.Verdict.MslUbLint.checkClampF32_sound",
    "AIRLean.Verdict.MslUbLint.checkSmoothstepInt_sound",
    "AIRLean.Verdict.MslUbLint.checkSmoothstepF32_sound",
    "AIRLean.Verdict.MslUbLint.checkVectorLaneOob_sound",
    "AIRLean.Verdict.MslUbLint.scanVectorLaneOob_sound",
    "AIRLean.Verdict.MslUbLint.checkGridAttrTruncation_sound",
    "AIRLean.Verdict.MslUbLint.checkConstantAddrspace64k_sound",
    "AIRLean.Verdict.MslUbLint.checkMul24Truncation_sound",
    "AIRLean.Verdict.MslUbLint.findCallCycleFrom_sound",
    "AIRLean.Symb.PartialTg.partialTg_witness_oob",
    "AIRLean.Symb.PartialTg.guarded_never_partial_oob",
    "AIRLean.Symb.PartialTg.exact_fit_never_partial_oob",
    "AIRLean.Symb.PartialTg.edgeTgActiveCount_lt_tpt",
    "AIRLean.Check.PartialTgReduction.partialTgRed_lead_sound",
    "AIRLean.Check.PartialTgReduction.partialTgRed_witness_uninit",
    "AIRLean.Check.PartialTgReduction.zeroInitTail_never_uninit",
    "AIRLean.Check.PartialTgReduction.fullTg_never_partial_uninit",
)


# --------------------------------------------------------------------------- Lean 4 verification


@pytest.mark.parametrize("lean_file", NEW_LEAN_FILES, ids=lambda p: p.name)
def test_lean_module_compiles_zero_warnings(lean_file: Path) -> None:
    assert lean_file.is_file(), f"missing Lean file: {lean_file}"
    rel = lean_file.relative_to(LEAN_DIR)
    proc = subprocess.run(
        ["lake", "env", "lean", str(rel)],
        cwd=LEAN_DIR,
        capture_output=True,
        text=True,
        timeout=120,
    )
    assert proc.returncode == 0, f"lean failed on {rel}:\n{proc.stdout}\n{proc.stderr}"
    assert "warning:" not in (proc.stdout + proc.stderr), (
        f"unexpected warning in {rel}:\n{proc.stdout}\n{proc.stderr}"
    )


def test_lean_forbidden_and_zero_partial_defs() -> None:
    proc = subprocess.run(
        [sys.executable, str(REPO_ROOT / "scripts" / "lean_forbidden.py"), str(LEAN_DIR)],
        capture_output=True,
        text=True,
        timeout=60,
    )
    assert proc.returncode == 0, f"lean_forbidden failed:\n{proc.stdout}\n{proc.stderr}"
    for lf in NEW_LEAN_FILES:
        text = lf.read_text(encoding="utf-8")
        assert re.search(r"^\s*partial\s+def\b", text, re.M) is None, (
            f"forbidden `partial def` found in {lf}"
        )


def test_lean_axioms_and_buggy_fixed_decision_pairs(tmp_path: Path) -> None:
    """Verify every headline theorem uses only {propext, Classical.choice, Quot.sound}
    and verify concrete buggy vs fixed pairs in the Lean 4 kernel."""
    imports = "\n".join(f"import {mod}" for mod in NEW_LEAN_MODULES)
    axioms_cmds = "\n".join(f"#print axioms {thm}" for thm in HEADLINE_THEOREMS)

    behavioral_checks = """
open AIRLean.IR AIRLean.Sem
open AIRLean.Verdict.AbiLayout
open AIRLean.Api.AllocMismatch
open AIRLean.Verdict.FastMathElision
open AIRLean.Verdict.CompilerTriangulate
open AIRLean.Verdict.MslUbLint
open AIRLean.Symb.PartialTg
open AIRLean.Check.PartialTgReduction

-- 1. AbiLayout: buggy float3 12B/4B vs AIR 16B/16B, fixed aligned, and dead trailing field
def buggyHost : HostStruct := {
  name := "Params",
  fields := [
    { name := "pos", offset := 0, size := 12, align := 4 },
    { name := "count", offset := 12, size := 4, align := 4 }
  ],
  size := 16, align := 4, stride := 16
}
def airParams : AirStructLayout := {
  name := "Params",
  fields := [
    { index := 0, offset := 0, size := 16, align := 16, alloc := 16 },
    { index := 1, offset := 16, size := 4, align := 4, alloc := 4 }
  ],
  size := 32, align := 16, alloc := 32
}
def fixedHost : HostStruct := {
  name := "Params",
  fields := [
    { name := "pos", offset := 0, size := 16, align := 16 },
    { name := "count", offset := 16, size := 4, align := 4 }
  ],
  size := 32, align := 16, stride := 32
}
def deadTrailingHost : HostStruct := {
  name := "Params",
  fields := [
    { name := "pos", offset := 0, size := 16, align := 16 },
    { name := "count", offset := 16, size := 4, align := 4 },
    { name := "_unused_tail", offset := 20, size := 4, align := 4, isDead := true }
  ],
  size := 24, align := 16, stride := 24
}

example : !(checkStructAbi buggyHost airParams).isEmpty = true := by decide
example : checkStructAbi fixedHost airParams = [] := by decide
example : checkStructAbi deadTrailingHost airParams = [] := by decide

-- 2. AllocMismatch: CWE-190 32-bit wrap buggy vs fixed
example : (detectWrap32 "buf" 4 4 1073741825).isSome = true := by decide
example : detectWrap32 "buf" 4294967300 4 1073741825 = none := by decide
example : (checkAllocExtent {
  bufferName := "buf", allocBytes := 4, offset := 0, elemSize := 4, count := 1073741825, staticExtent := 4
}).isSome = true := by decide
example : checkAllocExtent {
  bufferName := "buf", allocBytes := 4294967300, offset := 0, elemSize := 4, count := 1073741825, staticExtent := 4
} = none := by decide

-- 3. FastMathElision: strict isnan vs fast-math foldedFalse (buggy) vs strict-vs-strict (fixed)
def strictSum : MathSummary := {
  mode := .strictIEEE,
  sites := [{ fnName := "k", line := 12, pred := .uno, flags := [], guardKind := .isnanCheck, selfCompare := true }]
}
def fastBuggySum : MathSummary := {
  mode := .fastMath,
  sites := [{ fnName := "k", line := 12, pred := .uno, flags := ["nnan"], guardKind := .isnanCheck,
              selfCompare := true, folded := .foldedFalse }]
}
example : (checkFastMathElision strictSum fastBuggySum).length = 1 := by decide
example : checkFastMathElision strictSum strictSum = [] := by decide

-- 4. CompilerTriangulate: 3-way miscompile, fc miscompile, evaluator drift, agree, precond fail
def okPre : TriangulatePrecond := { taintFree := true, ubFree := true, deterministic3x := true, exactOutput := true }
def badPre : TriangulatePrecond := { taintFree := false, ubFree := true, deterministic3x := true, exactOutput := true }
example : triangulate { precond := okPre, leanHash := "A", optGpuHash := "B", unoptGpuHash := "A" } = .agxCompilerMiscompile := by decide
example : triangulate { precond := okPre, leanHash := "A", optGpuHash := "B", unoptGpuHash := "B" } = .evaluatorDrift := by decide
example : triangulate { precond := okPre, leanHash := "A", optGpuHash := "A", unoptGpuHash := "A" } = .agree := by decide
example : triangulate { precond := badPre, leanHash := "A", optGpuHash := "B", unoptGpuHash := "A" } = .insufficientPrecond := by decide
example : triangulateFc { precond := okPre, leanHash := "A", fcGpuHash := "C", constGpuHash := "A" } = .fcSpecializationMiscompile := by decide

-- 5. MslUbLint: buggy vs fixed for all 7 rules
example : (checkClampInt "k" 5 10 2).isSome = true := by decide
example : checkClampInt "k" 5 2 10 = none := by decide
example : (checkSmoothstepF32 "k" 6 0x3F800000 0x3F800000).isSome = true := by decide
example : checkSmoothstepF32 "k" 6 0x00000000 0x3F800000 = none := by decide
example : (checkVectorLaneOob "k" 7 4 4).isSome = true := by decide
example : checkVectorLaneOob "k" 7 4 3 = none := by decide
example : (checkGridAttrTruncation "k" 16 70000 1 1).isSome = true := by decide
example : checkGridAttrTruncation "k" 16 65535 1 1 = none := by decide
example : (checkConstantAddrspace64k "c" 2 65537).isSome = true := by decide
example : checkConstantAddrspace64k "c" 2 65536 = none := by decide
example : (checkMul24Truncation "k" 8 true 8388608 1).isSome = true := by decide
example : checkMul24Truncation "k" 8 true 8388607 1 = none := by decide
example : (findCallCycleFrom [("a", ["b"]), ("b", ["a"])] "a").isSome = true := by decide
example : findCallCycleFrom [("a", ["b"]), ("b", ["c"]), ("c", [])] "a" = none := by decide

-- 6. PartialTg: buggy unguarded tail vs fixed guarded
example : checkPartialTg { grid := 4, tpt := 32, bufElems := 100, hasGuard := false } =
  some { tgId := 3, tidInTg := 4, gid := 100, bufElems := 100 } := by decide
example : checkPartialTg { grid := 4, tpt := 32, bufElems := 100, hasGuard := true } = none := by decide

-- 7. PartialTgReduction: buggy partial SIMD reduction vs zero-init fixed & full TG fixed
example : verifyPartialTgRedWitness {
  kernel := "softmax", scope := .simdgroupLevel, dispatchTgSize := 256, actualTgSize := 40,
  simdWidth := 32, readSlots := 8, zeroInitTail := false
} = some {
  kernel := "softmax", scope := .simdgroupLevel, uninitSlot := 2,
  writtenSlots := 2, readSlots := 8, dispatchSlots := 8
} := by decide
example : verifyPartialTgRedWitness {
  kernel := "softmax", scope := .simdgroupLevel, dispatchTgSize := 256, actualTgSize := 40,
  simdWidth := 32, readSlots := 8, zeroInitTail := true
} = none := by decide
example : verifyPartialTgRedWitness {
  kernel := "softmax", scope := .simdgroupLevel, dispatchTgSize := 256, actualTgSize := 256,
  simdWidth := 32, readSlots := 8, zeroInitTail := false
} = none := by decide
"""

    probe = tmp_path / "Wave1Audit.lean"
    probe.write_text(f"{imports}\n\n{behavioral_checks}\n\n{axioms_cmds}\n", encoding="utf-8")

    proc = subprocess.run(
        ["lake", "env", "lean", str(probe)],
        cwd=LEAN_DIR,
        capture_output=True,
        text=True,
        timeout=120,
    )
    assert proc.returncode == 0, f"Wave1Audit failed:\n{proc.stdout}\n{proc.stderr}"

    # Verify every single theorem appeared in `#print axioms` output with only standard axioms.
    # Lean wraps long axiom lists across multiple lines, so parse across the full stdout text.
    seen_theorems: set[str] = set()
    for m_dep in re.finditer(r"'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]", proc.stdout, re.S):
        thm, raw_axs = m_dep.group(1), m_dep.group(2)
        seen_theorems.add(thm)
        axs = {a.strip() for a in raw_axs.split(",") if a.strip()}
        disallowed = axs - ALLOWED_AXIOMS
        assert not disallowed, f"{thm} depends on disallowed axioms: {disallowed}"
    for m_none in re.finditer(r"'([^']+)'\s+does not depend on any axioms", proc.stdout):
        seen_theorems.add(m_none.group(1))

    missing = set(HEADLINE_THEOREMS) - seen_theorems
    assert not missing, f"missing axiom audit lines for: {sorted(missing)}"


# --------------------------------------------------------------------------- Python module tests


def test_shipped_checks_import_isolation() -> None:
    """Shipped `airlean/checks/` modules must never import dev packages."""
    forbidden_prefixes = ("airlean.fuzz", "airlean.dev", "airlean.hunt", "airlean.targets")
    shipped_files = (
        REPO_ROOT / "airlean" / "checks" / "metallib_audit.py",
        REPO_ROOT / "airlean" / "checks" / "harness.py",
        REPO_ROOT / "airlean" / "checks" / "abi.py",
        REPO_ROOT / "airlean" / "checks" / "tg_sweep.py",
    )
    for sf in shipped_files:
        tree = ast.parse(sf.read_text(encoding="utf-8"), filename=str(sf))
        for node in ast.walk(tree):
            if isinstance(node, ast.Import):
                for alias in node.names:
                    assert not alias.name.startswith(forbidden_prefixes), (
                        f"{sf.name} illegally imports {alias.name}"
                    )
            elif isinstance(node, ast.ImportFrom) and node.module:
                assert not node.module.startswith(forbidden_prefixes), (
                    f"{sf.name} illegally imports from {node.module}"
                )


def test_metallib_audit_clean_vs_buggy_and_integrity(tmp_path: Path) -> None:
    dummy = tmp_path / "demo.metallib"
    dummy.write_bytes(b"MTLB" + b"\x00" * 128)

    clean_parsed = {
        "ok": True,
        "format": "metallib",
        "magic": "MTLB",
        "version": "2.6",
        "platform": 1,
        "unique_names": True,
        "all_hashes_verified": True,
        "functions": [
            {"name": "k_matmul", "kind": "kernel", "bc_size": 512, "sha256": "aa", "hash_verified": True},
            {"name": "vs_main", "kind": "vertex", "bc_size": 256, "sha256": "bb", "hash_verified": True},
            {"name": "fs_main", "kind": "fragment", "bc_size": 256, "sha256": "cc", "hash_verified": True},
        ],
    }

    # Fixed/clean archive: zero findings, exit_code 0, valid findings-v1 keys
    doc_clean = metallib_audit.audit_metallib(
        dummy,
        parse_fn=lambda _: clean_parsed,
        disasm_fn=lambda _p, _fn: "; clean AIR",
        lint_fn=lambda _txt, _k: [],
    )
    assert doc_clean["schema"] == "airlean-findings"
    assert doc_clean["schema_version"] == 1
    assert doc_clean["exit_code"] == 0
    assert doc_clean["findings"] == []
    assert doc_clean["metallib"]["kinds"] == {"fragment": 1, "kernel": 1, "vertex": 1}
    assert doc_clean["stats"]["analysed_functions"] == 3

    # Buggy archive: SHA-256 hash mismatch + duplicate names + DEFINITE float-cas-compare finding
    buggy_parsed = {
        "ok": True,
        "format": "metallib",
        "magic": "MTLB",
        "version": "2.6",
        "platform": 1,
        "unique_names": False,
        "all_hashes_verified": False,
        "functions": [
            {"name": "bad_cas", "kind": "kernel", "bc_size": 512, "sha256": "aa", "hash_verified": False},
            {"name": "bad_cas", "kind": "kernel", "bc_size": 0, "sha256": "bb", "hash_verified": True},
        ],
    }

    def fake_lint(_txt: str, kernel: str) -> list[Finding]:
        return [
            Finding(
                kind="float-cas-compare",
                tier=DEFINITE,
                kernel=kernel,
                line=42,
                message="float CAS compared via fcmp oeq",
                details={"source": "lint"},
            )
        ]

    doc_buggy = metallib_audit.audit_metallib(
        dummy,
        kinds=["kernel"],
        parse_fn=lambda _: buggy_parsed,
        disasm_fn=lambda _p, _fn: "; buggy AIR",
        lint_fn=fake_lint,
    )
    assert doc_buggy["exit_code"] == 1
    assert doc_buggy["stats"]["integrity_issues"] == 3  # duplicate + hash mismatch + empty bc_size
    assert doc_buggy["stats"]["definite"] == 2
    assert all(
        f["tier"] == SUSPECT
        for f in doc_buggy["findings"]
        if f["kind"] == "metallib-integrity"
    )


def test_harness_auto_spec_and_fc_matrix(tmp_path: Path) -> None:
    metal_file = tmp_path / "saxpy.metal"
    metal_file.write_text("// stub\n", encoding="utf-8")

    fake_info = {
        "parsed": True,
        "args": [
            {"index": 0, "kind": "buffer", "name": "x", "type_name": "device const float*",
             "address_space": 1, "location_index": 0, "access": "read_only", "unused": False, "elem": "float"},
            {"index": 1, "kind": "buffer", "name": "y", "type_name": "device float3*",
             "address_space": 1, "location_index": 1, "access": "write_only", "unused": False, "elem": "float"},
            {"index": 2, "kind": "buffer", "name": "params", "type_name": "constant Params*",
             "address_space": 2, "location_index": 2, "access": "read_only", "unused": False, "elem": None},
            {"index": 3, "kind": "threadgroup", "name": "scratch", "type_name": "threadgroup float*",
             "address_space": 3, "location_index": 0, "access": "read_write", "unused": False, "elem": "float"},
            {"index": 4, "kind": "texture", "name": "img", "type_name": "texture2d<float>",
             "address_space": None, "location_index": 0, "access": "read_only", "unused": False, "elem": None},
            {"index": 5, "kind": "builtin", "name": "gid", "type_name": "uint",
             "address_space": None, "location_index": None, "access": None, "unused": False, "elem": "int"},
        ],
        "function_constants": [
            {"index": 0, "type": "bool", "name": "USE_BIAS", "global": "fc0"},
            {"index": 1, "type": "uint", "name": "TILE", "global": "fc1"},
        ],
    }

    spec = harness.synthesize_auto_spec(metal_file, "saxpy", kernel_info=fake_info)
    validate_launch_spec(spec)
    assert spec["kernel"] == "saxpy"
    assert len(spec["buffers"]) == 3
    # float3 occupies 4 lanes in MSL memory
    assert spec["buffers"][1]["shape"] == [256 * 4]
    assert spec["buffers"][2]["constant"] is True
    assert "0" in spec["threadgroup_memory"]
    assert len(spec["textures"]) == 1
    assert set(spec["function_constants"].keys()) == {"0", "1"}

    # Full specialization matrix: 2 (bool) * 3 (uint) = 6 combinations
    matrix = harness.build_fc_matrix(fake_info["function_constants"])
    assert len(matrix) == 6
    assert {m["0"]["value"] for m in matrix} == {False, True}
    assert {m["1"]["value"] for m in matrix} == {0, 1, 16}

    # Bounded cap works cleanly
    capped = harness.synthesize_spec_matrix(
        metal_file, "saxpy", kernel_info=fake_info, max_combinations=3
    )
    assert len(capped) == 3
    for s in capped:
        validate_launch_spec(s)


def test_abi_extractor_buggy_vs_fixed_and_clang_parser() -> None:
    air_layout = abi.compute_msl_struct_layout("Params", [("pos", "float3"), ("count", "uint")])
    assert air_layout.size == 32
    assert air_layout.align == 16
    assert air_layout.fields[0].offset == 0 and air_layout.fields[0].size == 16
    assert air_layout.fields[1].offset == 16 and air_layout.fields[1].size == 4

    # Buggy C host struct using 12-byte float[3] instead of 16-byte simd_float3
    buggy_host = abi.extract_from_schema(
        {
            "name": "Params",
            "fields": [
                {"name": "pos", "type": "c_float3"},
                {"name": "count", "type": "uint"},
            ],
        }
    )
    mismatches = abi.check_struct_abi_preview(buggy_host, air_layout)
    kinds = {m.kind for m in mismatches}
    assert {"field-offset-drift", "size-mismatch", "align-mismatch", "stride-skew"} <= kinds
    assert all(m.tier == SUSPECT for m in mismatches)

    # Fixed host struct using MSL-aligned float3
    fixed_host = abi.extract_from_schema(
        {
            "name": "Params",
            "fields": [
                {"name": "pos", "type": "float3"},
                {"name": "count", "type": "uint"},
            ],
        }
    )
    assert abi.check_struct_abi_preview(fixed_host, air_layout) == []

    # Zero-FP: dead trailing field never causes mismatches
    dead_host = abi.extract_from_schema(
        {
            "name": "Params",
            "fields": [
                {"name": "pos", "type": "float3"},
                {"name": "count", "type": "uint"},
                {"name": "_unused", "type": "uint", "is_dead": True},
            ],
            "size": 24,
            "stride": 24,
        }
    )
    assert abi.check_struct_abi_preview(dead_host, air_layout) == []

    # Clang `-fdump-record-layouts-simple` parser (values in bits)
    clang_dump = """
*** Dumping AST Record Layout
Type: struct Params
  FieldOffsets: [0, 96]
  Size: 128
  DataSize: 128
  Alignment: 32
"""
    parsed = abi.parse_clang_record_layouts(clang_dump)
    assert "Params" in parsed
    p = parsed["Params"]
    assert p.size == 16
    assert p.align == 4
    assert [f.offset for f in p.fields] == [0, 12]

    req = abi.to_lean_abi_request(p, air_layout)
    assert req["op"] == "abi_layout"
    assert req["host"]["size"] == 16
    assert req["air"]["alloc"] == 32


def test_tg_sweep_legal_sizes_and_partial_simd_witness(tmp_path: Path) -> None:
    sizes_128 = tg_sweep.legal_tg_sizes(128)
    assert sizes_128 == [(1, 1, 1), (7, 1, 1), (16, 1, 1), (32, 1, 1), (64, 1, 1)]
    sizes_1024 = tg_sweep.legal_tg_sizes(1024)
    assert sizes_1024 == [(1, 1, 1), (7, 1, 1), (16, 1, 1), (32, 1, 1), (64, 1, 1), (256, 1, 1), (1024, 1, 1)]

    base = Dispatch(
        kernel="reduce_kernel",
        grid=(128, 1, 1),
        threads_per_threadgroup=(32, 1, 1),
        dispatch_kind="threads",
    )
    ll = tmp_path / "k.ll"
    ll.write_text("; stub\n", encoding="utf-8")

    # Buggy runner: inactive-lane-read only fires for partial-SIMD sizes (< 32)
    def buggy_runner(d: Dispatch, _ll: Path) -> list[Finding]:
        if d.threads_per_threadgroup[0] < 32:
            return [
                Finding(
                    kind="inactive-lane-read",
                    tier=DEFINITE,
                    kernel=d.kernel,
                    line=19,
                    message="simd_shuffle read inactive lane",
                )
            ]
        return []

    res_buggy = tg_sweep.run_tg_sweep(base, ll, max_total_threads_per_threadgroup=256, runner=buggy_runner)
    assert len(res_buggy.points) == 6
    assert res_buggy.triggered_sizes == [(1, 1, 1), (7, 1, 1), (16, 1, 1)]
    assert len(res_buggy.partial_simd_only_findings) == 3

    # Fixed runner: zero findings across every legal TG size
    res_fixed = tg_sweep.run_tg_sweep(base, ll, max_total_threads_per_threadgroup=256, runner=lambda _d, _ll: [])
    assert res_fixed.all_findings == []
    assert res_fixed.triggered_sizes == []

    # stop_on_first_bug halts immediately on first DEFINITE witness
    res_stop = tg_sweep.run_tg_sweep(
        base, ll, max_total_threads_per_threadgroup=256, runner=buggy_runner, stop_on_first_bug=True
    )
    assert len(res_stop.points) == 1
    assert res_stop.points[0].threadgroup == (1, 1, 1)


def test_air_emi_mutator_strips_fast_math_and_adds_optnone() -> None:
    sample_ll = """
define void @kern(float %a, float %b) #0 {
entry:
  %sum = fadd fast float %a, %b
  %cmp = fcmp nnan ninf uno float %sum, %sum
  %mul = fmul reassoc contract nsz float %sum, %a
  %add = add nsw i32 1, 2
  ret void
}

define internal float @helper(float %x) alwaysinline {
  %r = fdiv nnan float %x, 2.0
  ret float %r
}

attributes #0 = { alwaysinline nounwind "unsafe-fp-math"="true" "no-nans-fp-math"="true" }
!0 = !{!"air.compile.fast_math_enable"}
"""
    stripped, count = air_emi.strip_fast_math_flags(sample_ll)
    assert count >= 8
    assert "fadd float %a, %b" in stripped
    assert "fcmp uno float %sum, %sum" in stripped
    assert "fmul float %sum, %a" in stripped
    assert "fdiv float %x, 2.0" in stripped
    # Integer `nsw` must NOT be touched
    assert "add nsw i32 1, 2" in stripped
    assert "air.compile.fast_math_disable" in stripped
    assert '"unsafe-fp-math"="false"' in stripped
    assert '"no-nans-fp-math"="false"' in stripped

    unopt, meta = air_emi.make_unopt_air(sample_ll, strip_fast_math=True)
    assert meta["attr_changes"] > 0
    assert meta["fast_math_flags_removed"] >= 8
    # Both `#0` group and inline `@helper` must receive optnone + noinline and lose alwaysinline
    assert "alwaysinline" not in unopt
    assert "optnone" in unopt
    assert "noinline" in unopt

    variants = air_emi.generate_emi_variants(sample_ll, target_functions=["kern"])
    assert set(variants.keys()) == {"optnone_noinline", "no_fast_math", "strict_unopt"}
    # Targeted mutation leaves `@helper`'s inline `alwaysinline` untouched
    assert "define internal float @helper(float %x) alwaysinline" in variants["optnone_noinline"][0]
