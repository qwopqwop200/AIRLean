#!/usr/bin/env python3
"""Measure an Apple Silicon Mac and generate a hardware validation profile JSON.

Designed for contributors adding a new Apple Silicon chip (M1–M5+) or macOS build in a PR:

    .venv/bin/python scripts/hw_profile.py --detect              # inspect this Mac
    .venv/bin/python scripts/hw_profile.py --write               # full probes + profile + sync
    .venv/bin/python scripts/hw_profile.py --fast --write        # quick deterministic partial profile
    .venv/bin/python scripts/hw_profile.py --from-results FILE   # derive profile from saved results.json

Only rules whose hardware probes actually pass are added to `verified_rules`; any skipped or
failed probe stays unverified so Lean's `hwGate` keeps those rules safely capped at SUSPECT.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from airlean.hw.registry import (  # noqa: E402
    MEASURED_RULES,
    PROFILES_DIR,
    HardwareLimits,
    HardwareProfile,
    norm_build,
    norm_chip,
    norm_family,
    norm_macos,
    profile_for,
    slug_for,
    validate_profile,
)

# Minimum probe set needed to verify each MEASURED rule (or hardware-dependent source).
# Every listed probe must be present in `results` with no `_error` for that rule to unlock.
RULE_PROBES: dict[str, tuple[str, ...]] = {
    "race-relaxed-flag": ("memory.message_passing",),
    "grid-axis-wrap": ("limits",),
    "launch-threads": ("limits", "hazards.limits"),
    "launch-tg-memory": ("limits", "hazards.limits"),
    "dispatch-race": ("hazards.ordering",),
    "dispatch-race-war-waw": ("hazards.ordering_war", "hazards.ordering_waw"),
    "gpu-interp-mismatch": (
        "fp.denormals",
        "fp.nan",
        "fp.arithmetic",
        "fp.math_ulp",
        "fp.conversions",
        "fp.fract_mix_sign",
        "intrinsics",
    ),
    "format-signature": ("anomalies",),
    "misaligned-merged-load": ("atomics.misaligned_validation",),
}

FAST_PROFILE_PROBES: tuple[str, ...] = (
    "limits",
    "hazards.limits",
    "fp.denormals",
    "fp.nan",
    "fp.fract_mix_sign",
    "intrinsics",
    "anomalies",
    "atomics.misaligned_validation",
)

FULL_PROFILE_PROBES: tuple[str, ...] = tuple(
    dict.fromkeys(p for ps in RULE_PROBES.values() for p in ps)
)

_TC_VER_RE = re.compile(r"Apple metal version\s+([0-9]+(?:\.[0-9]+)*)")


def _is_exact_int(val: object) -> bool:
    return type(val) is int


def _probe_ok(results: dict, key: str) -> bool:
    val = results.get(key)
    if not isinstance(val, dict):
        return False
    return "_error" not in val and "error" not in val


def _grid_wrap_ok(results: dict) -> bool:
    grid = (results.get("limits") or {}).get("grid")
    if not isinstance(grid, dict):
        return False
    checks = (
        ("67108867x64", 3),
        ("4194305x1024", 1),
        ("dispatchThreads_2^32+64", 1),
    )
    for key, expected_tgs in checks:
        ent = grid.get(key)
        if not (
            isinstance(ent, dict)
            and ent.get("status") == "ok"
            and _is_exact_int(ent.get("threadgroups_executed"))
            and ent["threadgroups_executed"] == expected_tgs
        ):
            return False
    return True


def _launch_threads_ok(results: dict) -> bool:
    hlim = results.get("hazards.limits") or {}
    over = hlim.get("pso_default/tpt(1025,1,1)")
    return (
        isinstance(over, dict)
        and over.get("completed") is True
        and _is_exact_int(over.get("threads_ran"))
        and over["threads_ran"] == 0
    )


def _launch_tg_memory_ok(results: dict, limits: HardwareLimits, family: str = "") -> bool:
    hlim = results.get("hazards.limits") or {}
    if not (limits.tg_memory_api_limit <= limits.tg_memory_works <= 65536):
        return False
    ok_work = hlim.get(f"tg_fill/dynamic_{limits.tg_memory_works}B/1tg")
    if not (
        isinstance(ok_work, dict)
        and ok_work.get("completed") is True
        and _is_exact_int(ok_work.get("mismatches"))
        and ok_work["mismatches"] == 0
    ):
        return False
    over_entries: list[dict] = []
    for k, v in hlim.items():
        if not isinstance(k, str):
            continue
        m = re.fullmatch(r"tg_fill/dynamic_(\d+)B/\d+tg", k)
        if m and int(m.group(1)) > 65536:
            if not isinstance(v, dict):
                return False
            over_entries.append(v)
    if not over_entries:
        return False
    m_fam = re.fullmatch(r"Apple([1-9][0-9]*)", norm_family(family))
    is_apple10_plus = bool(m_fam and int(m_fam.group(1)) >= 10)

    def _entry_failed(v: dict) -> bool:
        if v.get("completed") is True:
            return _is_exact_int(v.get("mismatches")) and v["mismatches"] > 0
        if v.get("completed") is False and _is_exact_int(v.get("status")) and v["status"] == 5:
            return True
        return (
            is_apple10_plus
            and v.get("completed") is False
            and _is_exact_int(v.get("status"))
            and v["status"] == 0
            and "skipped on Apple1" in str(v.get("error", ""))
        )

    # Lean's `launch-tg-memory` rule fires only past 64 KiB (`s + y > 65536`); any GPU whose
    # working cliff is <= 64 KiB and where every probed dynamic size > 65536B fails is sound.
    return all(_entry_failed(v) for v in over_entries)


def _race_relaxed_flag_ok(results: dict) -> bool:
    mp = results.get("memory.message_passing") or {}
    weak = mp.get("plain_data+relaxed_atomic_flag")
    return (
        isinstance(weak, dict)
        and weak.get("status") == "ok"
        and _is_exact_int(weak.get("weak_flag1_data0"))
        and weak["weak_flag1_data0"] > 0
    )


def _ordering_probe_ok(probe: object) -> bool:
    if not isinstance(probe, dict):
        return False
    conc = probe.get("concurrent/tracked")
    bar = probe.get("concurrent+barrier/tracked")
    ser = probe.get("serial/tracked")
    return (
        isinstance(conc, dict)
        and _is_exact_int(conc.get("stale_runs"))
        and conc["stale_runs"] > 0
        and _is_exact_int(conc.get("timeouts"))
        and conc["timeouts"] == 0
        and isinstance(bar, dict)
        and _is_exact_int(bar.get("stale_runs"))
        and bar["stale_runs"] == 0
        and _is_exact_int(bar.get("timeouts"))
        and bar["timeouts"] == 0
        and isinstance(ser, dict)
        and _is_exact_int(ser.get("stale_runs"))
        and ser["stale_runs"] == 0
        and _is_exact_int(ser.get("timeouts"))
        and ser["timeouts"] == 0
    )


def _format_signature_ok(results: dict) -> bool:
    anom = results.get("anomalies") or {}
    bf16 = anom.get("bf16_uniform_conversion")
    return isinstance(bf16, dict) and bf16.get("reproduced") is True


def _misaligned_merged_load_ok(results: dict) -> bool:
    mis = results.get("atomics.misaligned_validation") or {}
    for key in ("plain_load_offset_1", "plain_load_offset_2", "plain_load_offset_6"):
        ent = mis.get(key)
        if not (
            isinstance(ent, dict)
            and isinstance(ent.get("uint"), str)
            and ent.get("uint") == ent.get("aligned_down_uint")
            and ent.get("uint") != ent.get("unaligned_expected_uint")
        ):
            return False
    return True


def _detect_fp32_ftz(results: dict, family: str = "") -> bool:
    den = results.get("fp.denormals") or {}
    f32_safe = den.get("f32_safe")
    if isinstance(f32_safe, dict) and isinstance(f32_safe.get("x+0"), str):
        return f32_safe["x+0"] == "0"
    m = re.fullmatch(r"Apple([1-9][0-9]*)", norm_family(family))
    return not (m and int(m.group(1)) >= 11)


def _detect_tensor_nax(results: dict, family: str) -> bool:
    tens = (results.get("tensor") or {}).get("layout")
    if isinstance(tens, dict):
        for ent in tens.values():
            fc = ent.get("formula_check") if isinstance(ent, dict) else None
            if isinstance(fc, dict) and isinstance(fc.get("simdgroup_matrix_mapping_fraction"), (int, float)):
                if fc["simdgroup_matrix_mapping_fraction"] < 1.0:
                    return True
    m = re.fullmatch(r"Apple([1-9][0-9]*)", norm_family(family))
    return bool(m and int(m.group(1)) >= 10)


def _fp_core_ok(results: dict) -> bool:
    den = results.get("fp.denormals") or {}
    f32_safe = den.get("f32_safe")
    f32_fast = den.get("f32_fast")
    if not (
        isinstance(f32_safe, dict)
        and isinstance(f32_safe.get("x+0"), str)
        and isinstance(f32_fast, dict)
        and isinstance(f32_fast.get("x+0"), str)
        and (
            (f32_safe["x+0"] == "0" and f32_fast["x+0"] == "0")
            or (f32_safe["x+0"] != "0" and f32_fast["x+0"] == f32_safe["x+0"])
        )
    ):
        return False
    nan = results.get("fp.nan") or {}
    nan_safe = nan.get("safe")
    if not (
        isinstance(nan_safe, dict)
        and nan_safe.get("p+1") == "0x7fc00000"
        and nan_safe.get("(half)p") == "0x7e00"
    ):
        return False
    ulp = results.get("fp.math_ulp") or {}
    return all(
        isinstance(ulp.get(fn), dict)
        and isinstance(ulp[fn].get("precise"), dict)
        and isinstance(ulp[fn].get("fast"), dict)
        for fn in ("sin", "cos", "exp", "log")
    )


def _gpu_interp_mismatch_ok(results: dict) -> bool:
    if not _fp_core_ok(results):
        return False
    ftz = _detect_fp32_ftz(results)
    arith = (results.get("fp.arithmetic") or {}).get("f32_safe")
    add = arith.get("add") if isinstance(arith, dict) else None
    if not (
        isinstance(add, dict)
        and _is_exact_int(add.get("normal_inputs_max_ulp_vs_cr"))
        and add["normal_inputs_max_ulp_vs_cr"] == 0
    ):
        return False
    if not ftz:
        mul = arith.get("mul") if isinstance(arith, dict) else None
        if not (isinstance(mul, dict) and mul.get("bit_exact_vs_correctly_rounded_no_ftz") == 1.0):
            return False
    conv = (results.get("fp.conversions") or {}).get("safe")
    if not (
        isinstance(conv, dict)
        and conv.get("half_eq_rne_ftz_input") == 1.0
        and (conv.get("bf16_eq_rne_ftz_input") == 1.0 or conv.get("bf16_eq_rne") == 1.0)
    ):
        return False
    fms = (results.get("fp.fract_mix_sign") or {}).get("safe")
    if not (
        isinstance(fms, dict)
        and _is_exact_int(fms.get("sign_f32_mismatches"))
        and _is_exact_int(fms.get("precise_fract_f32_mismatches"))
        and (
            (fms["sign_f32_mismatches"] == 0 and fms["precise_fract_f32_mismatches"] == 0)
            or (
                not ftz
                and fms["sign_f32_mismatches"] == fms["precise_fract_f32_mismatches"]
                and fms["sign_f32_mismatches"] <= 42
            )
        )
    ):
        return False
    intr = results.get("intrinsics") or {}
    idiv = intr.get("int_div_zero")
    nxt = intr.get("nextafter_bits")
    return (
        isinstance(idiv, dict)
        and idiv.get("status") == "ok"
        and isinstance(nxt, dict)
        and nxt.get("f32_all_exact") is True
    )


def _extract_toolchain(raw: str) -> str:
    m = _TC_VER_RE.search(raw or "")
    if m:
        return m.group(1)
    s = (raw or "").strip()
    return s.splitlines()[0] if s else "unknown"


def _extract_family_from_results(results: dict) -> str:
    dev = (results.get("limits") or {}).get("device") or {}
    fams = dev.get("families") or []
    apple_nums = [int(f) - 1000 for f in fams if isinstance(f, int) and 1001 <= f <= 1099]
    if apple_nums:
        return f"Apple{max(apple_nums)}"
    return ""


def _extract_limits(results: dict) -> HardwareLimits:
    dev = (results.get("limits") or {}).get("device") or {}
    simd = int(dev.get("pso_threadExecutionWidth") or 32)
    max_t = int(dev.get("pso_maxTotalThreadsPerThreadgroup") or 1024)
    tg_api = int(dev.get("maxThreadgroupMemoryLength") or 32768)

    # Measure highest working dynamic threadgroup memory size from hazards.limits
    # (fall back to the conservative API limit when unmeasured, never fabricating 65536).
    hlim = results.get("hazards.limits") or {}
    tg_works = tg_api
    working_sizes: list[int] = []
    for k, v in hlim.items():
        if isinstance(k, str) and k.startswith("tg_fill/dynamic_") and k.endswith("B/1tg"):
            if (
                isinstance(v, dict)
                and v.get("completed") is True
                and _is_exact_int(v.get("mismatches"))
                and v["mismatches"] == 0
            ):
                m = re.search(r"dynamic_(\d+)B", k)
                if m:
                    working_sizes.append(int(m.group(1)))
    if working_sizes:
        tg_works = max(working_sizes)

    return HardwareLimits(
        simd_width=simd,
        max_threads_per_threadgroup=max_t,
        tg_memory_api_limit=tg_api,
        tg_memory_works=tg_works,
        grid_axis_wrap=1 << 32,
    )


def derive_profile(
    results: dict,
    *,
    chip: str = "",
    family: str = "",
    macos: str = "",
    os_build: str = "",
    metal_toolchain: str = "",
    mathtab_sha256: str | None = None,
    canaries_ok: bool = False,
    gpu_validation_ok: bool | None = None,
    notes: str = "",
) -> HardwareProfile:
    """Conservatively derive a `HardwareProfile` from probe `results`.

    Only rules whose probes ran cleanly (and match AIRLean's checked invariants) are added to
    `verified_rules`; anything unmeasured or failing stays omitted so Lean caps it at SUSPECT.
    """
    gpu_ok = canaries_ok if gpu_validation_ok is None else gpu_validation_ok
    mach = results.get("_machine") or {}
    chip_val = norm_chip(chip or mach.get("chip") or "")
    fam_val = norm_family(family or _extract_family_from_results(results))
    mac_val = norm_macos(macos or mach.get("macos") or "")
    bld_val = norm_build(os_build or mach.get("macos_build") or "")
    tc_val = _extract_toolchain(metal_toolchain or mach.get("metal_compiler") or "")

    limits = _extract_limits(results)

    verified_rules: list[str] = []
    for rule in MEASURED_RULES:
        req = RULE_PROBES.get(rule, ())
        if not req or not all(_probe_ok(results, k) for k in req):
            continue
        if rule == "grid-axis-wrap" and not _grid_wrap_ok(results):
            continue
        if rule == "launch-threads" and not _launch_threads_ok(results):
            continue
        if rule == "launch-tg-memory" and not _launch_tg_memory_ok(results, limits, fam_val):
            continue
        if rule == "race-relaxed-flag" and not _race_relaxed_flag_ok(results):
            continue
        if rule == "dispatch-race" and not (
            gpu_ok and _ordering_probe_ok(results.get("hazards.ordering"))
        ):
            continue
        if rule == "dispatch-race-war-waw" and not (
            gpu_ok
            and _ordering_probe_ok(results.get("hazards.ordering_war"))
            and _ordering_probe_ok(results.get("hazards.ordering_waw"))
        ):
            continue
        if rule == "gpu-interp-mismatch" and not (
            mathtab_sha256 and canaries_ok and _gpu_interp_mismatch_ok(results)
        ):
            continue
        if rule == "format-signature" and not _format_signature_ok(results):
            continue
        if rule == "misaligned-merged-load" and not _misaligned_merged_load_ok(results):
            continue
        verified_rules.append(rule)

    verified_sources: list[str] = []
    if "gpu-interp-mismatch" in verified_rules and mathtab_sha256 and canaries_ok:
        verified_sources.append("diffexec")
    if (
        gpu_ok
        and all(_probe_ok(results, k) for k in ("fp.denormals", "fp.nan", "fp.math_ulp"))
        and _fp_core_ok(results)
    ):
        verified_sources.extend(["fuzz", "op-cpu-check"])

    allows_measured_tags = (
        set(verified_rules) == set(MEASURED_RULES)
        and "diffexec" in verified_sources
        and canaries_ok
    )

    fp32_ftz = _detect_fp32_ftz(results, fam_val)
    tensor_nax = _detect_tensor_nax(results, fam_val)
    pid = slug_for(chip_val, mac_val, bld_val)
    prof = HardwareProfile(
        id=pid,
        chip=chip_val,
        family=fam_val,
        macos=mac_val,
        os_build=bld_val,
        metal_toolchain=tc_val,
        limits=limits,
        mathtab_sha256=mathtab_sha256,
        verified_rules=tuple(verified_rules),
        verified_sources=tuple(verified_sources),
        allows_measured_tags=allows_measured_tags,
        fp32_ftz=fp32_ftz,
        tensor_nax=tensor_nax,
        notes=notes,
    )
    errs = validate_profile(prof.to_dict())
    if errs:
        raise ValueError(f"derived profile failed validation: {'; '.join(errs)}")
    return prof


def detect_host() -> dict[str, str]:
    from airlean.tools import doctor

    fam, mac, bld, chip = doctor.current_build()
    tc = doctor.toolchain()
    return {
        "chip": chip,
        "family": fam,
        "macos": mac,
        "os_build": bld,
        "metal_toolchain": _extract_toolchain(tc.detail if tc.status == doctor.OK else ""),
        "slug": slug_for(chip, mac, bld) if (chip and mac and bld) else "",
    }


def _run_live_probes(fast: bool) -> tuple[dict, str | None, bool, bool]:
    from airlean.gpu import mathtab
    from airlean.tools import doctor
    from eval.research.harness import run_isolated
    from eval.research.run_probes import PROBES

    probe_checks = doctor.probes()
    canaries_ok = all(c.status == doctor.OK for c in probe_checks)
    val_checks = [c for c in probe_checks if c.what == "probe: GPU validation"]
    gpu_validation_ok = bool(val_checks) and all(c.status == doctor.OK for c in val_checks)
    for c in probe_checks:
        for ln in c.lines():
            print(ln, flush=True)

    wanted = set(FAST_PROFILE_PROBES if fast else FULL_PROFILE_PROBES)
    results: dict = {}
    for key, mod, fn, kw, val, timeout in PROBES:
        if key not in wanted:
            continue
        print(f"hw_profile: running probe {key} ...", flush=True)
        try:
            results[key] = run_isolated(mod, fn, args=kw, validation=val, timeout=timeout)
        except Exception as exc:  # noqa: BLE001 - isolate probe failures to keep partial profile safe
            print(f"hw_profile: probe {key} failed: {exc}", file=sys.stderr)
            results[key] = {"_error": str(exc)}

    mathtab_sha: str | None = None
    try:
        print("hw_profile: measuring GPU math tables ...", flush=True)
        mathtab_sha = hashlib.sha256(mathtab.measure()).hexdigest()
        print(f"hw_profile: mathtab sha256 = {mathtab_sha}", flush=True)
    except Exception as exc:  # noqa: BLE001
        print(f"hw_profile: math tables skipped/unfit ({exc}); keeping mathtab_sha256=null", file=sys.stderr)

    return results, mathtab_sha, canaries_ok, gpu_validation_ok


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--detect", action="store_true", help="Print detected host chip/OS/profile status and exit.")
    ap.add_argument("--fast", action="store_true", help="Run fast deterministic probes only (partial profile).")
    ap.add_argument("--from-results", type=Path, help="Derive profile offline from a saved results.json file.")
    ap.add_argument("--chip", default="", help="Override chip name (with --from-results).")
    ap.add_argument("--family", default="", help="Override GPU family, e.g. Apple8 (with --from-results).")
    ap.add_argument("--macos", default="", help="Override macOS major.minor (with --from-results).")
    ap.add_argument("--os-build", default="", help="Override macOS build string (with --from-results).")
    ap.add_argument("--metal-toolchain", default="", help="Override Metal toolchain version.")
    ap.add_argument("--mathtab-sha256", default=None, help="Verified mathtab SHA-256 (with --from-results).")
    ap.add_argument(
        "--canaries-ok",
        action="store_true",
        help="Attest that live GPU validation/ordering/FP8 canaries passed (with --from-results).",
    )
    ap.add_argument(
        "--gpu-validation-ok",
        action="store_true",
        help="Attest that the live GPU validation canary passed (with --from-results, e.g. without Xcode).",
    )
    ap.add_argument("--notes", default="", help="Short provenance note (no machine-local paths).")
    ap.add_argument("--write", action="store_true", help="Write airlean/hw/profiles/<id>.json and sync Lean/docs.")
    ap.add_argument("--out-dir", type=Path, default=PROFILES_DIR, help="Output directory for --write.")
    args = ap.parse_args(argv)

    if args.detect:
        info = detect_host()
        existing = profile_for(info["family"], info["macos"], info["os_build"], info["chip"])
        info["profile_status"] = (
            "untested"
            if existing is None
            else ("full" if existing.is_full else f"partial ({len(existing.verified_rules)}/{len(MEASURED_RULES)})")
        )
        print(json.dumps(info, indent=2))
        return 0

    if args.from_results:
        results = json.loads(args.from_results.read_text(encoding="utf-8"))
        prof = derive_profile(
            results,
            chip=args.chip,
            family=args.family,
            macos=args.macos,
            os_build=args.os_build,
            metal_toolchain=args.metal_toolchain,
            mathtab_sha256=args.mathtab_sha256,
            canaries_ok=args.canaries_ok,
            gpu_validation_ok=args.canaries_ok or args.gpu_validation_ok,
            notes=args.notes,
        )
    else:
        host = detect_host()
        results, mt_sha, canaries_ok, gpu_val_ok = _run_live_probes(fast=args.fast)
        prof = derive_profile(
            results,
            chip=args.chip or host["chip"],
            family=args.family or host["family"],
            macos=args.macos or host["macos"],
            os_build=args.os_build or host["os_build"],
            metal_toolchain=args.metal_toolchain or host["metal_toolchain"],
            mathtab_sha256=args.mathtab_sha256 or mt_sha,
            canaries_ok=canaries_ok,
            gpu_validation_ok=gpu_val_ok,
            notes=args.notes or f"Measured via scripts/hw_profile.py{' --fast' if args.fast else ''}.",
        )

    rendered = json.dumps(prof.to_dict(), indent=2) + "\n"
    if not args.write:
        print(rendered, end="")
        return 0

    args.out_dir.mkdir(parents=True, exist_ok=True)
    out_path = args.out_dir / f"{prof.id}.json"
    out_path.write_text(rendered, encoding="utf-8")
    print(f"hw_profile: wrote {out_path}")

    if args.out_dir.resolve() == PROFILES_DIR.resolve():
        from scripts import sync_hw_profiles

        rc = sync_hw_profiles.sync(check=False)
        if rc != 0:
            return rc
        print(
            "hw_profile: next steps:\n"
            "  1. cd lean && lake build && lake env lean AxiomAudit.lean\n"
            "  2. .venv/bin/python -m pytest -m 'not gpu and not corpus and not slow' "
            "tests/cli/test_hw_profiles.py tests/cli/test_doctor.py\n"
            "  3. Open a pull request with the new profile JSON, synced HwProfiles.lean, and docs/compat.md"
        )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
