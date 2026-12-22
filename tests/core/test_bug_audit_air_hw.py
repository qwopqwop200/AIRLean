"""Targeted regression tests for bug-audit fixes BUG085-BUG093 in hw, air, and pipeline."""
from __future__ import annotations

import copy
import importlib.util
import json
import math
import struct
from pathlib import Path

import pytest

from airlean.air import compile as C
from airlean.air import link as L
from airlean.dispatch import Dispatch
from airlean.engine.pipeline import compile_flags_for_options
from airlean.errors import Unsupported
from airlean.hw import registry
from airlean.paths import REPO

BASELINE_RESULTS = REPO / "eval" / "research" / "results.json"
M4_MATHTAB = "cf56e8762301c7f3c630c91642a60b276870920e49381f64aad1a7f70acb8032"


def _load_hw_profile_script():
    spec = importlib.util.spec_from_file_location("hw_profile", REPO / "scripts" / "hw_profile.py")
    assert spec and spec.loader
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


# --------------------------------------------------------------------------- BUG085: scripts/hw_profile.py


def test_bug085_derive_profile_defaults_canaries_false_and_gates_rules_and_sources():
    hp = _load_hw_profile_script()
    baseline = json.loads(BASELINE_RESULTS.read_text(encoding="utf-8"))

    # Default canaries_ok=False must keep canary-dependent rules and sources locked.
    no_canaries = hp.derive_profile(baseline, mathtab_sha256=M4_MATHTAB)
    assert "dispatch-race" not in no_canaries.verified_rules
    assert "dispatch-race-war-waw" not in no_canaries.verified_rules
    assert "gpu-interp-mismatch" not in no_canaries.verified_rules
    assert "diffexec" not in no_canaries.verified_sources
    assert "fuzz" not in no_canaries.verified_sources
    assert "op-cpu-check" not in no_canaries.verified_sources
    assert no_canaries.allows_measured_tags is False

    # Explicit canaries_ok=True unlocks all rules/sources on the committed baseline.
    full = hp.derive_profile(baseline, mathtab_sha256=M4_MATHTAB, canaries_ok=True)
    assert full.is_full
    assert set(full.verified_rules) == set(registry.MEASURED_RULES)
    assert set(full.verified_sources) == set(registry.MEASURED_SOURCES)
    assert full.allows_measured_tags is True


def test_bug085_derive_profile_validates_concrete_probe_invariants_and_tg_limit():
    hp = _load_hw_profile_script()
    baseline = json.loads(BASELINE_RESULTS.read_text(encoding="utf-8"))

    # 1. grid-axis-wrap: non-wrapping grid counts must NOT unlock grid-axis-wrap.
    no_wrap = copy.deepcopy(baseline)
    no_wrap["limits"]["grid"]["67108867x64"]["threadgroups_executed"] = 67108867
    p = hp.derive_profile(no_wrap, mathtab_sha256=M4_MATHTAB, canaries_ok=True)
    assert "grid-axis-wrap" not in p.verified_rules

    # 2. launch-tg-memory: if >65536B succeeds on newer silicon, launch-tg-memory must NOT unlock.
    big_tg = copy.deepcopy(baseline)
    big_tg["hazards.limits"]["tg_fill/dynamic_98304B/1tg"]["mismatches"] = 0
    big_tg["hazards.limits"]["tg_fill/dynamic_98304B/128tg"]["mismatches"] = 0
    p = hp.derive_profile(big_tg, mathtab_sha256=M4_MATHTAB, canaries_ok=True)
    assert p.limits.tg_memory_works == 98304
    assert "launch-tg-memory" not in p.verified_rules

    # 2b. Unmeasured hazards.limits must NOT fabricate tg_memory_works=65536.
    no_hlim = copy.deepcopy(baseline)
    no_hlim.pop("hazards.limits", None)
    p = hp.derive_profile(no_hlim, mathtab_sha256=M4_MATHTAB, canaries_ok=True)
    assert p.limits.tg_memory_works == p.limits.tg_memory_api_limit == 32768
    assert "launch-tg-memory" not in p.verified_rules

    # 2c. Missing >65536B failure probes must NOT unlock launch-tg-memory.
    no_over_64k = copy.deepcopy(baseline)
    for k in list(no_over_64k["hazards.limits"]):
        if "98304B" in k or "131072B" in k:
            no_over_64k["hazards.limits"].pop(k)
    p = hp.derive_profile(no_over_64k, mathtab_sha256=M4_MATHTAB, canaries_ok=True)
    assert "launch-tg-memory" not in p.verified_rules

    # 3. dispatch-race / dispatch-race-war-waw: ordering invariant checks.
    bad_ord = copy.deepcopy(baseline)
    bad_ord["hazards.ordering"]["concurrent/tracked"]["stale_runs"] = 0
    bad_ord["hazards.ordering_war"]["concurrent+barrier/tracked"]["stale_runs"] = 1
    p = hp.derive_profile(bad_ord, mathtab_sha256=M4_MATHTAB, canaries_ok=True)
    assert "dispatch-race" not in p.verified_rules
    assert "dispatch-race-war-waw" not in p.verified_rules

    # 4. format-signature: requires bf16_uniform_conversion.reproduced is True.
    no_bf16 = copy.deepcopy(baseline)
    no_bf16["anomalies"]["bf16_uniform_conversion"]["reproduced"] = False
    p = hp.derive_profile(no_bf16, mathtab_sha256=M4_MATHTAB, canaries_ok=True)
    assert "format-signature" not in p.verified_rules

    # 5. misaligned-merged-load: requires aligned-down mismatch in atomics.misaligned_validation.
    clean_align = copy.deepcopy(baseline)
    clean_align["atomics.misaligned_validation"]["plain_load_offset_1"]["uint"] = (
        clean_align["atomics.misaligned_validation"]["plain_load_offset_1"]["unaligned_expected_uint"]
    )
    p = hp.derive_profile(clean_align, mathtab_sha256=M4_MATHTAB, canaries_ok=True)
    assert "misaligned-merged-load" not in p.verified_rules


def test_bug085_cli_from_results_canaries_ok_flag(capsys):
    hp = _load_hw_profile_script()
    rc = hp.main(["--from-results", str(BASELINE_RESULTS), "--mathtab-sha256", M4_MATHTAB])
    assert rc == 0
    prof_off = json.loads(capsys.readouterr().out)
    assert prof_off["allows_measured_tags"] is False
    assert "dispatch-race-war-waw" not in prof_off["verified_rules"]
    assert "fuzz" not in prof_off["verified_sources"]

    rc = hp.main(["--from-results", str(BASELINE_RESULTS), "--mathtab-sha256", M4_MATHTAB, "--canaries-ok"])
    assert rc == 0
    prof_on = json.loads(capsys.readouterr().out)
    assert prof_on["allows_measured_tags"] is True
    assert set(prof_on["verified_rules"]) == set(registry.MEASURED_RULES)
    assert set(prof_on["verified_sources"]) == set(registry.MEASURED_SOURCES)


# --------------------------------------------------------------------------- BUG086: dotted FC globals


def test_bug086_specialize_linked_ll_does_not_confuse_fc_prefix_with_dotted_name(tmp_path: Path):
    ir = """\
target datalayout = "e-p:64:64:64"
target triple = "air64-apple-macosx15.0.0"

@fc = external addrspace(2) constant i32 undef, section "air.fc_initializer", align 4
@fc.1 = external addrspace(2) constant i32 undef, section "air.fc_initializer", align 4

declare i1 @air.is_function_constant_defined(i8 addrspace(2)*)

define i32 @helper() {
entry:
  %has1 = call i1 @air.is_function_constant_defined(i8 addrspace(2)* bitcast (i32 addrspace(2)* @fc.1 to i8 addrspace(2)*))
  %v0 = load i32, i32 addrspace(2)* @fc, align 4
  ret i32 %v0
}

!air.function_constants = !{!10, !11}
!10 = !{i32 addrspace(2)* @fc, !"int", !"fc0", i32 0}
!11 = !{i32 addrspace(2)* @fc.1, !"int", !"fc1", i32 1}
"""
    src = tmp_path / "dotted_fc.ll"
    src.write_text(ir)

    # @fc is loaded without a guard; @fc.1's guard must NOT satisfy @fc's guard check.
    with pytest.raises(Unsupported, match="requires function constant fc0"):
        L._specialize_linked_ll(src, "helper", "helper", {}, tmp_path / "out1")

    # Providing @fc while leaving @fc.1 unset must fold ONLY @fc.1's guard to false (not true).
    out = L._specialize_linked_ll(src, "helper", "helper", {"0": {"value": 7}}, tmp_path / "out2")
    txt = out.read_text()
    assert "@fc = private unnamed_addr addrspace(2) constant i32 7, align 4" in txt
    assert "and i1 false, false" in txt
    assert "or i1 true, false" not in txt


# --------------------------------------------------------------------------- BUG087: stitched collisions & types


def test_bug087_stitched_collision_renaming_and_named_struct_types(tmp_path: Path, monkeypatch):
    # Component module defines `%struct.Pair` (referencing `%struct.Elem`) and `@comp` (which collides with own).
    comp_ll = tmp_path / "comp.ll"
    comp_ll.write_text(
        '%struct.Elem = type { float }\n'
        '%struct.Pair = type { %struct.Elem, i32 }\n'
        'define %struct.Pair @comp(%struct.Elem %x) {\n'
        'entry:\n'
        '  ret %struct.Pair undef\n'
        '}\n'
    )
    fake_lib = tmp_path / "other.metallib"
    fake_lib.write_bytes(b"MTLB")

    # Kernel's own module ALSO defines both `@fused` (wrapper name) and `@comp` (component name).
    kernel_ll = tmp_path / "kernel.ll"
    kernel_ll.write_text(
        'target datalayout = "e-p:64:64:64"\n'
        'target triple = "air64-apple-macosx15.0.0"\n'
        '%struct.Elem = type { float }\n'
        '%struct.Pair = type { %struct.Elem, i32 }\n'
        'declare %struct.Pair @fused.abc(%struct.Elem) section "air.externally_defined"\n'
        'define %struct.Pair @fused(%struct.Elem %x) {\nentry:\n  ret %struct.Pair undef\n}\n'
        'define %struct.Pair @comp(%struct.Elem %x) {\nentry:\n  ret %struct.Pair undef\n}\n'
        'define void @k(%struct.Elem %e) {\nentry:\n'
        '  %r = call %struct.Pair @fused.abc(%struct.Elem %e)\n'
        '  ret void\n}\n'
    )

    monkeypatch.setenv("AIRLEAN_OUT", str(tmp_path / "out"))
    monkeypatch.setattr(C, "ll_from_metallib", lambda _path, fn, **_kw: comp_ll)

    captured_inputs: dict[str, str] = {}

    def fake_run(tool, args, **_kw):
        assert tool == "metal-link"
        # args: ["-S", src, "--only-needed", *parts, "-o", tmp]
        src_p = Path(args[1])
        out_p = Path(args[-1])
        only_idx = args.index("--only-needed")
        part_paths = [Path(a) for a in args[only_idx + 1 : -2]]
        captured_inputs["src"] = src_p.read_text()
        captured_inputs["parts"] = [p.read_text() for p in part_paths]
        # Verify no symbol collision between kernel module and any linked part!
        kernel_defs = set(L._DEFINED.findall(captured_inputs["src"]))
        part_defs: set[str] = set()
        for pt in captured_inputs["parts"]:
            dset = set(L._DEFINED.findall(pt))
            assert not (dset & kernel_defs), f"collision with kernel: {dset & kernel_defs}"
            assert not (dset & part_defs), f"collision among parts: {dset & part_defs}"
            part_defs |= dset
        out_p.write_text(captured_inputs["src"] + "\n" + "\n".join(captured_inputs["parts"]))

    monkeypatch.setattr(C, "_run", fake_run)

    stitched_entry = {
        "name": "fused",
        "library_origin": "stitched",
        "stitched": {
            "functions": [{"name": "comp", "library_path": str(fake_lib)}],
            "graphs": [{
                "name": "fused",
                "output": 0,
                "nodes": [{"name": "comp", "args": [{"input": 0}], "deps": []}],
            }],
        },
    }
    d = Dispatch(
        kernel="k",
        dispatch_kind="threads",
        grid=(1, 1, 1),
        threads_per_threadgroup=(1, 1, 1),
        source="kernel void k() {}",
        extra={"linked_functions": [stitched_entry]},
    )

    out_ll = L.link_visible(d, kernel_ll)
    assert out_ll.exists()
    wrapper_txt = captured_inputs["parts"][0]
    comp_txt = captured_inputs["parts"][1]
    # Wrapper was renamed to avoid colliding with kernel's @fused, and kernel call was rewritten.
    assert "define %struct.Pair @__airlean_linked_fused(%struct.Elem %in0)" in wrapper_txt
    assert "call %struct.Pair @__airlean_linked_fused(%struct.Elem %e)" in captured_inputs["src"]
    # Component was renamed to avoid colliding with kernel's @comp.
    assert "define %struct.Pair @__airlean_stitched_comp(%struct.Elem %x)" in comp_txt
    assert "call %struct.Pair @__airlean_stitched_comp(%struct.Elem %in0)" in wrapper_txt
    # Named struct type definitions (including transitive %struct.Elem) were emitted in wrapper.
    assert "%struct.Elem = type { float }" in wrapper_txt
    assert "%struct.Pair = type { %struct.Elem, i32 }" in wrapper_txt


# --------------------------------------------------------------------------- BUG088: bool preprocessorMacros


def test_bug088_compile_metal_formats_bool_defines_as_integers(tmp_path: Path, monkeypatch):
    seen_args: list[list[str]] = []

    def fake_run(tool, args, **_kw):
        seen_args.append(list(args))
        Path(args[-1]).write_text("; fake AIR\n")

    monkeypatch.setenv("AIRLEAN_OUT", str(tmp_path / "out"))
    monkeypatch.setattr(C, "_run", fake_run)
    monkeypatch.setattr(C, "toolchain_version", lambda: "fake")

    C.compile_metal(
        text="kernel void k() {}\n",
        defines={"FLAG_ON": True, "FLAG_OFF": False, "EMPTY": None, "NUM": 3},
        out_dir=tmp_path / "d",
    )
    assert seen_args
    flags = seen_args[0]
    assert "-DFLAG_ON=1" in flags
    assert "-DFLAG_OFF=0" in flags
    assert "-DEMPTY" in flags
    assert "-DNUM=3" in flags
    assert "-DFLAG_ON=True" not in flags
    assert "-DFLAG_OFF=False" not in flags


# --------------------------------------------------------------------------- BUG089: bfloat16 RNE + NaN guard


def test_bug089_bfloat_function_constant_rne_and_nan_preservation():
    # Tie with odd LSB (0x3F818000): RNE rounds up to 0x3F82 (truncation wrongly gave 0x3F81).
    tie_odd = struct.unpack("<f", struct.pack("<I", 0x3F818000))[0]
    assert L._fc_scalar_const("bfloat", tie_odd, None) == "0xR3F82"

    # Tie with even LSB (0x3F808000): RNE rounds down to 0x3F80.
    tie_even = struct.unpack("<f", struct.pack("<I", 0x3F808000))[0]
    assert L._fc_scalar_const("bfloat", tie_even, None) == "0xR3F80"

    # FLT_MAX (0x7F7FFFFF): RNE overflows to +inf (0x7F80), not 0x7F7F.
    flt_max = struct.unpack("<f", struct.pack("<I", 0x7F7FFFFF))[0]
    assert L._fc_scalar_const("bfloat", flt_max, None) == "0xR7F80"
    assert L._fc_scalar_const("bfloat", -flt_max, None) == "0xRFF80"

    # Infinities stay exact.
    assert L._fc_scalar_const("bfloat", math.inf, None) == "0xR7F80"
    assert L._fc_scalar_const("bfloat", -math.inf, None) == "0xRFF80"

    # NaN (including low-payload sNaN 0x7F800001) becomes canonical qNaN 0x7FC0, never +inf.
    assert L._fc_scalar_const("bfloat", math.nan, None) == "0xR7FC0"
    low_nan = struct.unpack("<f", struct.pack("<I", 0x7F800001))[0]
    assert L._fc_scalar_const("bfloat", low_nan, None) == "0xR7FC0"


# --------------------------------------------------------------------------- BUG090: _dylib_parts error handling


def test_bug090_dylib_parts_propagates_errors_instead_of_bypassing_duplicate_check(tmp_path: Path, monkeypatch):
    lib1_ll = tmp_path / "lib1.ll"
    lib1_ll.write_text("define i32 @ext_fn(i32 %x) {\nentry:\n  ret i32 %x\n}\n")
    lib1_file = tmp_path / "lib1.metallib"
    lib1_file.write_bytes(b"MTLB")
    missing_file = tmp_path / "missing.metallib"

    kernel_ll = "declare i32 @ext_fn(i32)\ndefine void @k() {\nentry:\n  %v = call i32 @ext_fn(i32 1)\n  ret void\n}\n"

    # Case 1: lib0 fails with Unsupported (missing file) while lib1 defines ext_fn -> must raise Unsupported.
    d_missing = Dispatch(
        kernel="k",
        dispatch_kind="threads",
        grid=(1, 1, 1),
        threads_per_threadgroup=(1, 1, 1),
        extra={"preloaded_libraries": [
            {"library_path": str(missing_file)},
            {"library_path": str(lib1_file)},
        ]},
    )
    monkeypatch.setattr(C, "ll_from_metallib", lambda path, fn, **_kw: lib1_ll if Path(path) == lib1_file else (_ for _ in ()).throw(KeyError(fn)))
    with pytest.raises(Unsupported, match="could not inspect dynamic library for ext_fn"):
        L._dylib_parts(d_missing, kernel_ll, [])

    # Case 2: lib0 fails with CompileError while lib1 defines ext_fn -> must raise Unsupported.
    corrupt_file = tmp_path / "corrupt.metallib"
    corrupt_file.write_bytes(b"MTLB")
    d_corrupt = Dispatch(
        kernel="k",
        dispatch_kind="threads",
        grid=(1, 1, 1),
        threads_per_threadgroup=(1, 1, 1),
        extra={"preloaded_libraries": [
            {"library_path": str(corrupt_file)},
            {"library_path": str(lib1_file)},
        ]},
    )

    def _fake_extract(path, fn, **_kw):
        if Path(path) == corrupt_file:
            raise C.CompileError("bad bitcode")
        return lib1_ll

    monkeypatch.setattr(C, "ll_from_metallib", _fake_extract)
    with pytest.raises(Unsupported, match="could not inspect dynamic library for ext_fn"):
        L._dylib_parts(d_corrupt, kernel_ll, [])

    # Case 3: lib0 cleanly raises KeyError (symbol absent) while lib1 defines ext_fn -> succeeds.
    other_file = tmp_path / "other.metallib"
    other_file.write_bytes(b"MTLB")
    d_ok = Dispatch(
        kernel="k",
        dispatch_kind="threads",
        grid=(1, 1, 1),
        threads_per_threadgroup=(1, 1, 1),
        extra={"preloaded_libraries": [
            {"library_path": str(other_file)},
            {"library_path": str(lib1_file)},
        ]},
    )
    monkeypatch.setattr(
        C,
        "ll_from_metallib",
        lambda path, fn, **_kw: lib1_ll if Path(path) == lib1_file else (_ for _ in ()).throw(KeyError(fn)),
    )
    assert L._dylib_parts(d_ok, kernel_ll, []) == [lib1_ll]

    # Case 4: Apple system dylib confirmed NOT defining ext_fn is skipped cleanly without rejecting dispatch.
    sys_file = tmp_path / "sys.metallib"
    sys_file.write_bytes(b"MTLB")
    d_sys = Dispatch(
        kernel="k",
        dispatch_kind="threads",
        grid=(1, 1, 1),
        threads_per_threadgroup=(1, 1, 1),
        extra={"preloaded_libraries": [
            {"library_path": str(sys_file)},
            {"library_path": str(lib1_file)},
        ]},
    )
    monkeypatch.setattr(L, "_under_system", lambda p: str(p) == str(sys_file))
    monkeypatch.setattr(L, "apple_air", lambda: False)
    monkeypatch.setattr(C, "list_metallib_functions", lambda _p: {"apple_internal_only": object()})
    assert L._dylib_parts(d_sys, kernel_ll, []) == [lib1_ll]

    # Case 5: Apple system dylib that DOES define ext_fn must NOT be skipped -> raises Unsupported.
    monkeypatch.setattr(C, "list_metallib_functions", lambda _p: {"ext_fn": object()})
    with pytest.raises(Unsupported, match="Apple code"):
        L._dylib_parts(d_sys, kernel_ll, [])


# --------------------------------------------------------------------------- BUG091: hw/registry.py validation


def test_bug091_validate_profile_rejects_bool_schema_version_and_trailing_newlines():
    base = {
        "schema_version": 1,
        "id": "apple-m4-pro-macos-27.2-26b123",
        "chip": "Apple M4 Pro",
        "family": "Apple9",
        "macos": "27.2",
        "os_build": "26B123",
        "metal_toolchain": "32023.922",
        "limits": {
            "simd_width": 32,
            "max_threads_per_threadgroup": 1024,
            "tg_memory_api_limit": 32768,
            "tg_memory_works": 65536,
            "grid_axis_wrap": 1 << 32,
        },
        "mathtab_sha256": M4_MATHTAB,
        "verified_rules": ["launch-threads"],
        "verified_sources": [],
        "allows_measured_tags": False,
    }
    assert registry.validate_profile(base) == []

    # schema_version=True must be rejected (bool is a subclass of int).
    bad_sv = dict(base, schema_version=True)
    assert any("schema_version" in e for e in registry.validate_profile(bad_sv))

    # All 5 regex-validated fields must reject trailing newlines.
    for field in ("id", "family", "macos", "os_build", "mathtab_sha256"):
        bad = dict(base, **{field: base[field] + "\n"})
        errs = registry.validate_profile(bad)
        assert errs, f"expected trailing newline rejection for {field}"


# --------------------------------------------------------------------------- BUG092: atomic .metal & temp .air dir


def test_bug092_compile_metal_atomic_src_and_compile_ll_to_metallib_safe_air_tempdir(tmp_path: Path, monkeypatch):
    # 1. compile_metal atomically replaces src_file inside dst_dir without leftover .metal.tmp files.
    replaces: list[tuple[Path, Path]] = []
    real_replace = C.os.replace

    def spy_replace(src, dst):
        replaces.append((Path(src), Path(dst)))
        return real_replace(src, dst)

    def fake_compile(tool, args, **_kw):
        assert tool == "metal"
        assert Path(args[-3]).parent == tmp_path / "d"
        assert Path(args[-3]).read_text() == "kernel void k() {}\n"
        Path(args[-1]).write_text("; fake AIR\n")

    monkeypatch.setenv("AIRLEAN_OUT", str(tmp_path / "out"))
    monkeypatch.setattr(C.os, "replace", spy_replace)
    monkeypatch.setattr(C, "_run", fake_compile)
    monkeypatch.setattr(C, "toolchain_version", lambda: "fake")

    C.compile_metal(text="kernel void k() {}\n", out_dir=tmp_path / "d")
    assert any(dst.suffix == ".metal" and src.suffix == ".tmp" for src, dst in replaces)
    assert not list((tmp_path / "d").glob("*.tmp"))

    # 2. compile_ll_to_metallib uses an isolated temp dir for intermediate .air and preserves out_path ending in .air.
    ll = tmp_path / "mod.ll"
    ll.write_text("; fake AIR\n")
    out_air = tmp_path / "out_dir" / "target.air"
    calls: list[tuple[str, list[str], dict]] = []

    def fake_ll_run(tool, args, **kw):
        calls.append((tool, list(args), kw))
        out_arg = Path(args[args.index("-o") + 1])
        out_arg.write_bytes(b"MTLB" if tool == "metallib" else b"AIRB")

    monkeypatch.setattr(C, "_run", fake_ll_run)
    res = C.compile_ll_to_metallib(ll, out_air, verify_load=False)
    assert res == out_air
    assert out_air.exists() and out_air.read_bytes() == b"MTLB"
    assert len(calls) == 2
    as_tool, as_args, as_kw = calls[0]
    lib_tool, lib_args, lib_kw = calls[1]
    assert as_tool == "metal-as" and lib_tool == "metallib"
    inter_air = Path(as_args[as_args.index("-o") + 1])
    assert inter_air != out_air
    assert inter_air.parent.parent == out_air.parent
    assert inter_air.parent in as_kw["writes"]
    assert inter_air.parent in lib_kw["reads"]
    assert out_air.parent in lib_kw["writes"]
    # Temp directory cleaned up after return.
    assert not inter_air.parent.exists()


# --------------------------------------------------------------------------- BUG093: compile_flags_for_options


def test_bug093_compile_flags_for_options_math_mode_fp_default_strings_and_bool_guards():
    # Setting mathMode (safe or relaxed) without mathFloatingPointFunctions emits default fast fp32 functions.
    _, fast_safe, extra_safe = compile_flags_for_options({"mathMode": 0})
    assert fast_safe is False
    assert "-fmetal-math-mode=safe" in extra_safe
    assert "-fmetal-math-fp32-functions=fast" in extra_safe

    _, fast_rel, extra_rel = compile_flags_for_options({"mathMode": "relaxed"})
    assert fast_rel is False
    assert "-fmetal-math-mode=relaxed" in extra_rel
    assert "-fmetal-math-fp32-functions=fast" in extra_rel

    # String values for mathFloatingPointFunctions ("precise" / "fast") are honored.
    _, fast_p, extra_p = compile_flags_for_options({"mathMode": "safe", "mathFloatingPointFunctions": "precise"})
    assert fast_p is False
    assert "-fmetal-math-mode=safe" in extra_p
    assert "-fmetal-math-fp32-functions=precise" in extra_p
    assert "-fmetal-math-fp32-functions=fast" not in extra_p

    _, _, extra_f = compile_flags_for_options({"mathFloatingPointFunctions": "FAST"})
    assert "-fmetal-math-fp32-functions=fast" in extra_f

    # Boolean values must NOT be treated as int enum values (True != 1, False != 0).
    _, fast_bt, extra_bt = compile_flags_for_options({
        "mathMode": True,
        "mathFloatingPointFunctions": True,
        "optimizationLevel": True,
    })
    assert fast_bt is True
    assert not any(f.startswith("-fmetal-math-mode=") for f in extra_bt)
    assert not any(f.startswith("-fmetal-math-fp32-functions=") for f in extra_bt)
    assert "-Os" not in extra_bt

    _, fast_bf, extra_bf = compile_flags_for_options({"mathMode": False, "mathFloatingPointFunctions": False})
    assert fast_bf is True
    assert not any(f.startswith("-fmetal-math-mode=") for f in extra_bf)
    assert not any(f.startswith("-fmetal-math-fp32-functions=") for f in extra_bf)


# --------------------------------------------------------------------------- implicit <metal_stdlib> on runtime source


def test_compile_runtime_metal_retries_with_implicit_metal_stdlib(tmp_path: Path, monkeypatch):
    calls: list[list[str]] = []

    def fake_run(tool, args, **_kw):
        calls.append(list(args))
        if "-include" in args and "metal_stdlib" in args:
            Path(args[-1]).write_text("; ok with metal_stdlib\n")
            return
        raise C.CompileError("unknown type name 'float2x2'", returncode=1)

    monkeypatch.setenv("AIRLEAN_OUT", str(tmp_path / "out"))
    monkeypatch.setattr(C, "_run", fake_run)
    monkeypatch.setattr(C, "toolchain_version", lambda: "fake")

    out = C.compile_runtime_metal(
        text="using namespace metal;\ntypedef float2x2 M2x2;\nkernel void k() {}\n",
        out_dir=tmp_path / "d1",
    )
    assert out.read_text() == "; ok with metal_stdlib\n"
    assert len(calls) == 2
    assert "-include" not in calls[0]
    assert "-include" in calls[1] and "metal_stdlib" in calls[1]

    # Source that already includes <metal_stdlib> must not retry.
    calls.clear()
    with pytest.raises(C.CompileError, match="unknown type name"):
        C.compile_runtime_metal(
            text="#include <metal_stdlib>\nusing namespace metal;\nkernel void k() {}\n",
            out_dir=tmp_path / "d2",
        )
    assert len(calls) == 1

    # When retry also fails, the original CompileError is raised.
    calls.clear()

    def always_fail(tool, args, **_kw):
        calls.append(list(args))
        msg = "retry failure" if "-include" in args else "first syntax error"
        raise C.CompileError(msg, returncode=1)

    monkeypatch.setattr(C, "_run", always_fail)
    with pytest.raises(C.CompileError, match="first syntax error"):
        C.compile_runtime_metal(text="kernel void broken( {}\n", out_dir=tmp_path / "d3")
    assert len(calls) == 2


def test_compile_runtime_metal_toolchain_implicit_metal_stdlib(tmp_path: Path, monkeypatch):
    from airlean.engine.pipeline import ll_for_dispatch, source_place

    src = (
        "using namespace metal;\n"
        "typedef float2x2 M2x2;\n"
        "kernel void k(device float *out [[buffer(0)]], uint i [[thread_position_in_grid]]) {\n"
        "    M2x2 m = M2x2(float2(1.0f, 0.0f), float2(0.0f, 1.0f));\n"
        "    out[i] = m[0][0];\n"
        "}\n"
    )
    monkeypatch.setenv("AIRLEAN_OUT", str(tmp_path / "out"))
    d = Dispatch(
        kernel="k",
        dispatch_kind="threads",
        grid=(1, 1, 1),
        threads_per_threadgroup=(1, 1, 1),
        source=src,
    )
    ll, how = ll_for_dispatch(d, index=None)
    assert ll is not None and ll.exists()
    assert how == "compiled-captured-source"
    place = source_place(d, ll)
    assert place is not None
    # Verify exact line numbers are preserved (not shifted by an injected #include line).
    ll_lines = ll.read_text().splitlines()
    store_line = next(i for i, line in enumerate(ll_lines, 1) if "store float" in line)
    assert place(store_line) == "line 5 of the recorded source"
