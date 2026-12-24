#!/usr/bin/env python3
"""Sync `airlean/hw/profiles/*.json` into Lean (`lean/AIRLean/Verdict/HwProfiles.lean`) and
docs (`docs/compat.md`).

Usage:
    python3 scripts/sync_hw_profiles.py          # regenerate HwProfiles.lean and docs/compat.md
    python3 scripts/sync_hw_profiles.py --check  # exit 1 if either file is out of sync
"""
from __future__ import annotations

import argparse
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from airlean.hw.registry import (  # noqa: E402
    MEASURED_RULES,
    MEASURED_SOURCES,
    PROFILES_DIR,
    HardwareProfile,
    load_profiles,
)

LEAN_OUT = ROOT / "lean" / "AIRLean" / "Verdict" / "HwProfiles.lean"
COMPAT_DOC = ROOT / "docs" / "compat.md"
START_MARK = "<!-- hw-profiles:start -->"
END_MARK = "<!-- hw-profiles:end -->"


def _lean_str(s: str) -> str:
    out = ['"']
    for ch in s:
        code = ord(ch)
        if ch == "\\":
            out.append("\\\\")
        elif ch == '"':
            out.append('\\"')
        elif ch == "\n":
            out.append("\\n")
        elif ch == "\r":
            out.append("\\r")
        elif ch == "\t":
            out.append("\\t")
        elif code < 0x20 or code == 0x7F:
            out.append(f"\\u{code:04x}")
        else:
            out.append(ch)
    out.append('"')
    return "".join(out)


def _lean_str_list(items: tuple[str, ...], indent: int = 6) -> str:
    if not items:
        return "[]"
    pad = " " * indent
    inner = f",\n{pad}".join(_lean_str(x) for x in items)
    return f"[\n{pad}{inner}\n{' ' * (indent - 2)}]"


def render_lean(profiles: tuple[HardwareProfile, ...]) -> str:
    """Render `lean/AIRLean/Verdict/HwProfiles.lean` deterministically from `profiles`."""
    entries: list[str] = []
    for p in profiles:
        entries.append(
            "  { id := " + _lean_str(p.id) + "\n"
            "    family := " + _lean_str(p.family) + "\n"
            "    macos := " + _lean_str(p.macos) + "\n"
            "    osBuild := " + _lean_str(p.os_build) + "\n"
            "    chip := " + _lean_str(p.chip) + "\n"
            f"    simdWidth := {p.limits.simd_width}\n"
            f"    maxThreads := {p.limits.max_threads_per_threadgroup}\n"
            f"    tgMemoryApiLimit := {p.limits.tg_memory_api_limit}\n"
            f"    tgMemoryWorks := {p.limits.tg_memory_works}\n"
            f"    gridAxisWrap := {p.limits.grid_axis_wrap}\n"
            "    verifiedRules := " + _lean_str_list(p.verified_rules, 6) + "\n"
            "    verifiedSources := " + _lean_str_list(p.verified_sources, 6) + "\n"
            f"    allowsMeasuredTags := {'true' if p.allows_measured_tags else 'false'}\n"
            f"    fp32Ftz := {'true' if p.fp32_ftz else 'false'}\n"
            f"    tensorNax := {'true' if p.tensor_nax else 'false'}\n"
            f"    naxCoopTensorLayoutVerified := {'true' if p.nax_coop_tensor_layout_verified else 'false'}\n"
            f"    naxConv2dLayoutVerified := {'true' if p.nax_conv2d_layout_verified else 'false'}\n"
            f"    mmaBlockWidth := {f'some {p.mma_block_width}' if p.mma_block_width is not None else 'none'} }}"
        )
    body = "[\n" + ",\n".join(entries) + "\n]" if entries else "[]"
    sources_lit = ", ".join(_lean_str(s) for s in MEASURED_SOURCES)
    return (
        "import AIRLean.Verdict.RuleIds\n"
        "\n"
        "/-!\n"
        "# Hardware validation profiles (generated from `airlean/hw/profiles/*.json`)\n"
        "\n"
        "Do not hand-edit this file: add or update a JSON profile under `airlean/hw/profiles/`\n"
        "(via `scripts/hw_profile.py --write`) and run `scripts/sync_hw_profiles.py`.\n"
        "`tests/cli/test_hw_profiles.py` fails if this file drifts from `airlean/hw/profiles/*.json`.\n"
        "-/\n"
        "\n"
        "namespace AIRLean.Verdict\n"
        "\n"
        "/-- Producers whose verdicts depend on hardware-measured floating-point, rounding, flush,\n"
        "math-table, or ULP bounds (`diffexec`, `fuzz`, `op-cpu-check`). -/\n"
        f"def measuredSources : List String := [{sources_lit}]\n"
        "\n"
        "/-- One validated Apple Silicon chip + macOS build profile (`docs/schema/hw-profile-v1.json`).\n"
        "A partial profile unlocks only the `verifiedRules` / `verifiedSources` / `allowsMeasuredTags`\n"
        "confirmed by GPU probes on that build; unverified measured evidence stays capped at SUSPECT. -/\n"
        "structure HardwareProfile where\n"
        "  id : String\n"
        "  family : String\n"
        "  macos : String\n"
        "  osBuild : String\n"
        "  chip : String\n"
        "  simdWidth : Int := 32\n"
        "  maxThreads : Int := 1024\n"
        "  tgMemoryApiLimit : Int := 32768\n"
        "  tgMemoryWorks : Int := 65536\n"
        "  gridAxisWrap : Int := 4294967296\n"
        "  verifiedRules : List String := measuredRules\n"
        "  verifiedSources : List String := measuredSources\n"
        "  allowsMeasuredTags : Bool := true\n"
        "  fp32Ftz : Bool := true\n"
        "  tensorNax : Bool := false\n"
        "  naxCoopTensorLayoutVerified : Bool := false\n"
        "  naxConv2dLayoutVerified : Bool := false\n"
        "  mmaBlockWidth : Option Nat := none\n"
        "  deriving Repr, BEq\n"
        "\n"
        "def normFamily (s : String) : String :=\n"
        "  match s.toList with\n"
        "  | [] => \"\"\n"
        "  | c :: cs => String.ofList (c.toUpper :: cs.map Char.toLower)\n"
        "\n"
        "def normMacos (s : String) : String :=\n"
        "  match s.splitOn \".\" with\n"
        "  | a :: b :: _ => s!\"{a}.{b}\"\n"
        "  | _ => s\n"
        "\n"
        "def normBuild (s : String) : String :=\n"
        "  s.trimAscii.toString.toUpper\n"
        "\n"
        "def normChip (s : String) : String :=\n"
        "  s.trimAscii.toString\n"
        "\n"
        "/-- Generated from `airlean/hw/profiles/*.json` by `scripts/sync_hw_profiles.py`. -/\n"
        f"def testedProfiles : List HardwareProfile := {body}\n"
        "\n"
        "/-- Builds `(GPU family, macOS major.minor, OS build, chip)` with a committed hardware profile. -/\n"
        "def testedBuilds : List (String × String × String × String) :=\n"
        "  testedProfiles.map fun p => (p.family, p.macos, p.osBuild, p.chip)\n"
        "\n"
        "def profileMatches (p : HardwareProfile) (family macos osBuild chip : String) : Bool :=\n"
        "  p.family == normFamily family &&\n"
        "  p.macos == normMacos macos &&\n"
        "  p.osBuild == normBuild osBuild &&\n"
        "  p.chip == normChip chip\n"
        "\n"
        "def profileFor (family macos osBuild chip : String) : Option HardwareProfile :=\n"
        "  testedProfiles.find? fun p => profileMatches p family macos osBuild chip\n"
        "\n"
        "def buildTested (family macos osBuild chip : String) : Bool :=\n"
        "  (profileFor family macos osBuild chip).isSome\n"
        "\n"
        "/-- Every `verifiedRules` entry in every committed profile is a declared `measuredRules` id. -/\n"
        "theorem testedProfiles_rules_subset :\n"
        "    ∀ p ∈ testedProfiles, ∀ r ∈ p.verifiedRules, r ∈ measuredRules := by decide\n"
        "\n"
        "/-- Every `verifiedSources` entry in every committed profile is a declared `measuredSources` id. -/\n"
        "theorem testedProfiles_sources_subset :\n"
        "    ∀ p ∈ testedProfiles, ∀ s ∈ p.verifiedSources, s ∈ measuredSources := by decide\n"
        "\n"
        "/-- No committed profile may claim verified NAX layouts unless `tensorNax` is enabled. -/\n"
        "theorem testedProfiles_nax_layouts_require_nax :\n"
        "    ∀ p ∈ testedProfiles,\n"
        "      (p.naxCoopTensorLayoutVerified = true ∨ p.naxConv2dLayoutVerified = true) →\n"
        "        p.tensorNax = true := by decide\n"
        "\n"
        "end AIRLean.Verdict\n"
    )


def render_compat_block(profiles: tuple[HardwareProfile, ...]) -> str:
    """Render the Markdown table inserted between `START_MARK` and `END_MARK` in `docs/compat.md`."""
    lines = [
        START_MARK,
        "| Chip | GPU family | macOS (build) | Metal toolchain | Coverage | Profile |",
        "|---|---|---|---|---|---|",
    ]
    for p in profiles:
        cov = (
            f"full ({len(p.verified_rules)}/{len(MEASURED_RULES)} rules)"
            if p.is_full
            else f"partial ({len(p.verified_rules)}/{len(MEASURED_RULES)} rules)"
        )
        mt = " + math tables" if p.mathtab_sha256 else ""
        lines.append(
            f"| {p.chip} | {p.family} GPU family | macOS {p.macos} ({p.os_build}) | "
            f"{p.metal_toolchain} | {cov}{mt} | `airlean/hw/profiles/{p.id}.json` |"
        )
    lines.append(END_MARK)
    return "\n".join(lines)


def update_compat_doc(text: str, profiles: tuple[HardwareProfile, ...]) -> str:
    if START_MARK not in text:
        raise ValueError(f"missing {START_MARK} / {END_MARK} markers in docs/compat.md")
    pre, rest = text.split(START_MARK, 1)
    if END_MARK not in rest:
        raise ValueError(f"missing {END_MARK} after {START_MARK} in docs/compat.md")
    _, post = rest.split(END_MARK, 1)
    return pre + render_compat_block(profiles) + post


def sync(
    *,
    profiles_dir: Path = PROFILES_DIR,
    lean_out: Path = LEAN_OUT,
    compat_doc: Path = COMPAT_DOC,
    check: bool = False,
) -> int:
    load_profiles.cache_clear()
    profiles = load_profiles(profiles_dir)
    if not profiles:
        print(f"sync_hw_profiles: no profiles found in {profiles_dir}", file=sys.stderr)
        return 1

    want_lean = render_lean(profiles)
    want_doc = update_compat_doc(compat_doc.read_text(encoding="utf-8"), profiles)
    stale: list[Path] = []

    if not lean_out.is_file() or lean_out.read_text(encoding="utf-8") != want_lean:
        stale.append(lean_out)
        if not check:
            lean_out.write_text(want_lean, encoding="utf-8")

    if compat_doc.read_text(encoding="utf-8") != want_doc:
        stale.append(compat_doc)
        if not check:
            compat_doc.write_text(want_doc, encoding="utf-8")

    if check and stale:
        rels = ", ".join(str(p.relative_to(ROOT)) if p.is_relative_to(ROOT) else str(p) for p in stale)
        print(
            f"sync_hw_profiles: out of sync ({rels}); run `python3 scripts/sync_hw_profiles.py`",
            file=sys.stderr,
        )
        return 1

    action = "verified" if check else "synced"
    print(f"sync_hw_profiles: {action} {len(profiles)} hardware profile(s)")
    return 0


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--check", action="store_true", help="Exit 1 if generated files are out of sync.")
    args = ap.parse_args(argv)
    return sync(check=args.check)


if __name__ == "__main__":
    raise SystemExit(main())
