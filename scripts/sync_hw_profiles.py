#!/usr/bin/env python3
"""Sync `lean/profiles/*.json` into Lean (`lean/AIRLean/Verdict/HwProfiles.lean`) and
docs (`docs/compat.md`).

Usage:
    python3 scripts/sync_hw_profiles.py          # regenerate HwProfiles.lean and docs/compat.md
    python3 scripts/sync_hw_profiles.py --check  # exit 1 if either file is out of sync
"""
from __future__ import annotations

import argparse
import functools
import json
import re
import sys
from dataclasses import dataclass
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
PROFILES_DIR = ROOT / "lean" / "profiles"

MEASURED_RULES: tuple[str, ...] = (
    "race-relaxed-flag",
    "grid-axis-wrap",
    "launch-threads",
    "launch-tg-memory",
    "dispatch-race",
    "dispatch-race-war-waw",
    "gpu-interp-mismatch",
    "format-signature",
    "misaligned-merged-load",
)
MEASURED_SOURCES: tuple[str, ...] = ("diffexec", "fuzz", "op-cpu-check")


@dataclass(frozen=True)
class HardwareLimits:
    simd_width: int = 32
    max_threads_per_threadgroup: int = 1024
    tg_memory_api_limit: int = 32768
    tg_memory_works: int = 65536
    grid_axis_wrap: int = 1 << 32


@dataclass(frozen=True)
class HardwareProfile:
    id: str
    chip: str
    family: str
    macos: str
    os_build: str
    metal_toolchain: str
    limits: HardwareLimits
    mathtab_sha256: str | None
    verified_rules: tuple[str, ...]
    verified_sources: tuple[str, ...]
    allows_measured_tags: bool
    fp32_ftz: bool = True
    tensor_nax: bool = False
    nax_coop_tensor_layout_verified: bool = False
    nax_conv2d_layout_verified: bool = False
    mma_block_width: int | None = None
    notes: str = ""

    @property
    def is_full(self) -> bool:
        return (
            set(self.verified_rules) >= set(MEASURED_RULES)
            and set(self.verified_sources) >= set(MEASURED_SOURCES)
            and self.allows_measured_tags
        )


_STR_FIELDS: dict[str, re.Pattern[str] | None] = {
    "id": re.compile(r"^[a-z0-9]+(?:-[a-z0-9.]+)*$"),
    "chip": re.compile(r"^\S(?:.*\S)?$", re.S),
    "family": re.compile(r"^Apple[1-9][0-9]*$"),
    "macos": re.compile(r"^[0-9]+\.[0-9]+$"),
    "os_build": re.compile(r"^[A-Z0-9]+$"),
    "metal_toolchain": None,
}
_SHA256_RE = re.compile(r"^[0-9a-f]{64}$")
_REQUIRED_LIMIT_KEYS = frozenset({
    "simd_width", "max_threads_per_threadgroup", "tg_memory_api_limit", "tg_memory_works", "grid_axis_wrap",
})
_OPT_BOOLS: dict[str, bool] = {
    "fp32_ftz": True,
    "tensor_nax": False,
    "nax_coop_tensor_layout_verified": False,
    "nax_conv2d_layout_verified": False,
}
_ALLOWED_TOP_KEYS = frozenset({
    "schema_version", *_STR_FIELDS, "limits", "mathtab_sha256", "verified_rules", "verified_sources",
    "allows_measured_tags", *_OPT_BOOLS, "mma_block_width", "notes",
})


def _check(cond: bool, msg: str) -> None:
    if not cond:
        raise ValueError(msg)


def _req_str_list(raw: dict, key: str, known: set[str], p: Path) -> tuple[str, ...]:
    vals = raw.get(key)
    _check(isinstance(vals, list), f"{p}: {key!r} must be a list of strings")
    seen: set[str] = set()
    for item in vals:
        _check(isinstance(item, str) and bool(item), f"{p}: {key!r} elements must be non-empty strings")
        _check(item not in seen, f"{p}: duplicate entry {item!r} in {key!r}")
        _check(item in known, f"unknown {key} in {p}: [{item!r}]")
        seen.add(item)
    return tuple(vals)


@functools.lru_cache(maxsize=8)
def load_profiles(profiles_dir: Path = PROFILES_DIR) -> tuple[HardwareProfile, ...]:
    out: list[HardwareProfile] = []
    seen_ids: set[str] = set()
    seen_builds: set[tuple[str, str, str, str]] = set()
    known_rules, known_sources = set(MEASURED_RULES), set(MEASURED_SOURCES)
    for p in sorted(profiles_dir.glob("*.json")):
        raw = json.loads(p.read_text(encoding="utf-8"))
        _check(isinstance(raw, dict), f"{p}: hardware profile root must be a JSON object")
        _check(type(raw.get("schema_version")) is int and raw["schema_version"] == 1,
               f"{p}: schema_version must be integer 1")
        unknown_keys = sorted(set(raw) - _ALLOWED_TOP_KEYS)
        _check(not unknown_keys, f"{p}: unknown top-level key(s): {unknown_keys}")

        svals: dict[str, str] = {}
        for k, pat in _STR_FIELDS.items():
            v = raw.get(k)
            _check(isinstance(v, str) and bool(v) and (pat is None or bool(pat.fullmatch(v))),
                   f"{p}: {k!r} invalid value {v!r}")
            svals[k] = v
        pid = svals["id"]
        _check(p.stem == pid, f"{p}: filename stem {p.stem!r} does not match profile id {pid!r}")
        _check(pid not in seen_ids, f"duplicate hardware profile id {pid!r} in {p}")
        seen_ids.add(pid)
        build_key = (svals["family"], svals["macos"], svals["os_build"], svals["chip"])
        _check(build_key not in seen_builds, f"{p}: duplicate hardware build identity {build_key!r}")
        seen_builds.add(build_key)

        verified_rules = _req_str_list(raw, "verified_rules", known_rules, p)
        verified_sources = _req_str_list(raw, "verified_sources", known_sources, p)

        lim = raw.get("limits")
        _check(isinstance(lim, dict), f"{p}: 'limits' must be a JSON object")
        _check(set(lim) == _REQUIRED_LIMIT_KEYS,
               f"{p}: invalid limits keys (missing={sorted(_REQUIRED_LIMIT_KEYS - set(lim))}, "
               f"extra={sorted(set(lim) - _REQUIRED_LIMIT_KEYS)})")
        for k in _REQUIRED_LIMIT_KEYS:
            _check(type(lim[k]) is int and lim[k] >= 1, f"{p}: limits.{k} must be a positive integer")
        _check(lim["tg_memory_api_limit"] <= lim["tg_memory_works"],
               f"{p}: limits.tg_memory_api_limit exceeds limits.tg_memory_works")

        _check("mathtab_sha256" in raw, f"{p}: missing required field 'mathtab_sha256'")
        mathtab_sha = raw["mathtab_sha256"]
        _check(mathtab_sha is None or (isinstance(mathtab_sha, str) and bool(_SHA256_RE.fullmatch(mathtab_sha))),
               f"{p}: mathtab_sha256 must be null or 64 lowercase hex characters")
        _check("allows_measured_tags" in raw and type(raw["allows_measured_tags"]) is bool,
               f"{p}: 'allows_measured_tags' must be a boolean")
        bvals = {k: raw.get(k, default) for k, default in _OPT_BOOLS.items()}
        for k, v in bvals.items():
            _check(type(v) is bool, f"{p}: {k!r} must be a boolean")
        _check(not ((bvals["nax_coop_tensor_layout_verified"] or bvals["nax_conv2d_layout_verified"])
                    and not bvals["tensor_nax"]),
               f"{p}: NAX layout verification flags require tensor_nax=true")

        mma_raw = raw.get("mma_block_width")
        _check(mma_raw is None or (type(mma_raw) is int and mma_raw >= 1),
               f"{p}: 'mma_block_width' must be null or a positive integer")
        notes_raw = raw.get("notes", "")
        _check(isinstance(notes_raw, str), f"{p}: 'notes' must be a string")

        out.append(HardwareProfile(
            **svals, limits=HardwareLimits(**lim), mathtab_sha256=mathtab_sha,
            verified_rules=verified_rules, verified_sources=verified_sources,
            allows_measured_tags=raw["allows_measured_tags"], **bvals,
            mma_block_width=mma_raw, notes=notes_raw,
        ))
    out.sort(key=lambda p: (p.family, p.chip, p.macos, p.os_build, p.id))
    return tuple(out)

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
        "# Hardware validation profiles (generated from `lean/profiles/*.json`)\n"
        "\n"
        "Do not hand-edit this file: add or update a JSON profile under `lean/profiles/`\n"
        "and run `scripts/sync_hw_profiles.py`.\n"
        "`tests/test_airlean.py` fails if this file drifts from `lean/profiles/*.json`.\n"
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
        "/-- Generated from `lean/profiles/*.json` by `scripts/sync_hw_profiles.py`. -/\n"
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
            f"{p.metal_toolchain} | {cov}{mt} | `lean/profiles/{p.id}.json` |"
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
