"""Loader and validator for declarative hardware validation profiles (`airlean/hw/profiles/*.json`)."""
from __future__ import annotations

import functools
import json
import re
from collections.abc import Collection
from dataclasses import dataclass
from pathlib import Path

PROFILES_DIR = Path(__file__).resolve().parent / "profiles"

_FAMILY_RE = re.compile(r"^Apple[1-9][0-9]*$")
_MACOS_RE = re.compile(r"^[0-9]+\.[0-9]+$")
_BUILD_RE = re.compile(r"^[A-Z0-9]+$")
_SHA256_RE = re.compile(r"^[0-9a-f]{64}$")
_SLUG_RE = re.compile(r"^[a-z0-9]+(?:-[a-z0-9.]+)*$")

# Canonical lists mirroring `lean/AIRLean/Verdict/RuleIds.lean` (`measuredRules`) and
# `lean/AIRLean/Verdict/Guards.lean` (`measuredSources`). Tests verify exact parity with Lean.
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
    def build_key(self) -> tuple[str, str, str, str]:
        """`(GPU family, macOS major.minor, OS build, chip)` tuple matching `doctor.TESTED`."""
        return (self.family, self.macos, self.os_build, self.chip)

    @property
    def is_full(self) -> bool:
        """True when every MEASURED rule, hardware-dependent source, and measured tag is verified."""
        return (
            set(self.verified_rules) >= set(MEASURED_RULES)
            and set(self.verified_sources) >= set(MEASURED_SOURCES)
            and self.allows_measured_tags
        )

    def to_dict(self) -> dict:
        d = {
            "schema_version": 1,
            "id": self.id,
            "chip": self.chip,
            "family": self.family,
            "macos": self.macos,
            "os_build": self.os_build,
            "metal_toolchain": self.metal_toolchain,
            "limits": {
                "simd_width": self.limits.simd_width,
                "max_threads_per_threadgroup": self.limits.max_threads_per_threadgroup,
                "tg_memory_api_limit": self.limits.tg_memory_api_limit,
                "tg_memory_works": self.limits.tg_memory_works,
                "grid_axis_wrap": self.limits.grid_axis_wrap,
            },
            "mathtab_sha256": self.mathtab_sha256,
            "verified_rules": list(self.verified_rules),
            "verified_sources": list(self.verified_sources),
            "allows_measured_tags": self.allows_measured_tags,
            "fp32_ftz": self.fp32_ftz,
            "tensor_nax": self.tensor_nax,
            "nax_coop_tensor_layout_verified": self.nax_coop_tensor_layout_verified,
            "nax_conv2d_layout_verified": self.nax_conv2d_layout_verified,
        }
        if self.mma_block_width is not None:
            d["mma_block_width"] = self.mma_block_width
        if self.notes:
            d["notes"] = self.notes
        return d


def norm_family(s: str) -> str:
    """Normalize GPU family to Lean's `normFamily` (`Apple9`)."""
    return (s[0].upper() + s[1:].lower()) if s else ""


def norm_macos(s: str) -> str:
    """Normalize macOS version to `major.minor` (matching Lean's `normMacos`)."""
    parts = s.split(".")
    return f"{parts[0]}.{parts[1]}" if len(parts) >= 2 else s


def norm_build(s: str) -> str:
    """Normalize macOS OS build string (matching Lean's `normBuild`)."""
    return s.strip().upper()


def norm_chip(s: str) -> str:
    """Normalize Metal GPU chip name (matching Lean's `normChip`)."""
    return s.strip()


def slug_for(chip: str, macos: str, os_build: str) -> str:
    """Canonical lowercase profile id / filename stem for `(chip, macos, os_build)`."""
    chip_part = re.sub(r"[^a-z0-9]+", "-", norm_chip(chip).lower()).strip("-")
    mac_part = norm_macos(macos).strip().lower()
    bld_part = re.sub(r"[^a-z0-9]+", "-", norm_build(os_build).lower()).strip("-")
    return f"{chip_part}-macos-{mac_part}-{bld_part}"


def validate_profile(
    data: dict,
    *,
    filename: str | None = None,
    allowed_rules: Collection[str] = MEASURED_RULES,
    allowed_sources: Collection[str] = MEASURED_SOURCES,
) -> list[str]:
    """Return a list of validation errors for a parsed profile dict (empty when valid)."""
    errors: list[str] = []
    if not isinstance(data, dict):
        return ["profile root must be a JSON object"]
    sv = data.get("schema_version")
    if type(sv) is not int or sv != 1:
        errors.append(f"schema_version must be 1, got {sv!r}")

    pid = data.get("id")
    if not isinstance(pid, str) or not _SLUG_RE.fullmatch(pid):
        errors.append(f"invalid id: {pid!r}")
    elif filename is not None and Path(filename).stem != pid:
        errors.append(f"filename stem {Path(filename).stem!r} != profile id {pid!r}")

    chip = data.get("chip")
    if not isinstance(chip, str) or not chip.strip():
        errors.append("chip must be a non-empty string")
    family = data.get("family")
    if not isinstance(family, str) or not _FAMILY_RE.fullmatch(family):
        errors.append(f"family must match Apple<N>, got {family!r}")
    macos = data.get("macos")
    if not isinstance(macos, str) or not _MACOS_RE.fullmatch(macos):
        errors.append(f"macos must match major.minor, got {macos!r}")
    os_build = data.get("os_build")
    if not isinstance(os_build, str) or not _BUILD_RE.fullmatch(os_build):
        errors.append(f"os_build must be uppercase alphanumeric, got {os_build!r}")
    if (isinstance(pid, str) and pid and isinstance(chip, str) and chip
            and isinstance(macos, str) and macos and isinstance(os_build, str) and os_build):
        want_slug = slug_for(chip, macos, os_build)
        if pid != want_slug:
            errors.append(f"id {pid!r} does not match canonical slug {want_slug!r}")

    tc = data.get("metal_toolchain")
    if not isinstance(tc, str) or not tc.strip():
        errors.append("metal_toolchain must be a non-empty string")

    limits = data.get("limits")
    if not isinstance(limits, dict):
        errors.append("limits must be an object")
    else:
        for k in ("simd_width", "max_threads_per_threadgroup", "tg_memory_api_limit",
                  "tg_memory_works", "grid_axis_wrap"):
            v = limits.get(k)
            if type(v) is not int or v < 1:
                errors.append(f"limits.{k} must be a positive integer, got {v!r}")

    mt = data.get("mathtab_sha256")
    if mt is not None and (not isinstance(mt, str) or not _SHA256_RE.fullmatch(mt)):
        errors.append(f"mathtab_sha256 must be null or 64 lowercase hex chars, got {mt!r}")

    vr = data.get("verified_rules")
    if not isinstance(vr, list) or not all(isinstance(r, str) for r in vr):
        errors.append("verified_rules must be a list of strings")
    else:
        if len(vr) != len(set(vr)):
            errors.append("verified_rules contains duplicates")
        unknown_r = [r for r in vr if r not in allowed_rules]
        if unknown_r:
            errors.append(f"verified_rules contains unknown/non-measured rule(s): {unknown_r}")

    vs = data.get("verified_sources")
    if not isinstance(vs, list) or not all(isinstance(s, str) for s in vs):
        errors.append("verified_sources must be a list of strings")
    else:
        if len(vs) != len(set(vs)):
            errors.append("verified_sources contains duplicates")
        unknown_s = [s for s in vs if s not in allowed_sources]
        if unknown_s:
            errors.append(f"verified_sources contains unknown source(s): {unknown_s}")

    if type(data.get("allows_measured_tags")) is not bool:
        errors.append("allows_measured_tags must be a boolean")

    if "fp32_ftz" in data and type(data["fp32_ftz"]) is not bool:
        errors.append("fp32_ftz must be a boolean")

    if "tensor_nax" in data and type(data["tensor_nax"]) is not bool:
        errors.append("tensor_nax must be a boolean")

    for flag in ("nax_coop_tensor_layout_verified", "nax_conv2d_layout_verified"):
        if flag in data and type(data[flag]) is not bool:
            errors.append(f"{flag} must be a boolean")
        elif data.get(flag) is True and data.get("tensor_nax", False) is not True:
            errors.append(f"{flag} cannot be true when tensor_nax is false")

    if "mma_block_width" in data and data["mma_block_width"] is not None:
        mbw = data["mma_block_width"]
        if type(mbw) is not int or mbw < 1:
            errors.append(f"mma_block_width must be a positive integer or null, got {mbw!r}")

    notes = data.get("notes", "")
    if not isinstance(notes, str):
        errors.append("notes must be a string")
    return errors


def _parse_profile(path: Path) -> HardwareProfile:
    raw = json.loads(path.read_text(encoding="utf-8"))
    errs = validate_profile(raw, filename=path.name)
    if errs:
        raise ValueError(f"invalid hardware profile {path}: {'; '.join(errs)}")
    lim = raw["limits"]
    return HardwareProfile(
        id=raw["id"],
        chip=norm_chip(raw["chip"]),
        family=norm_family(raw["family"]),
        macos=norm_macos(raw["macos"]),
        os_build=norm_build(raw["os_build"]),
        metal_toolchain=raw["metal_toolchain"].strip(),
        limits=HardwareLimits(
            simd_width=lim["simd_width"],
            max_threads_per_threadgroup=lim["max_threads_per_threadgroup"],
            tg_memory_api_limit=lim["tg_memory_api_limit"],
            tg_memory_works=lim["tg_memory_works"],
            grid_axis_wrap=lim["grid_axis_wrap"],
        ),
        mathtab_sha256=raw["mathtab_sha256"],
        verified_rules=tuple(raw["verified_rules"]),
        verified_sources=tuple(raw["verified_sources"]),
        allows_measured_tags=raw["allows_measured_tags"],
        fp32_ftz=raw.get("fp32_ftz", True),
        tensor_nax=raw.get("tensor_nax", False),
        nax_coop_tensor_layout_verified=raw.get("nax_coop_tensor_layout_verified", False),
        nax_conv2d_layout_verified=raw.get("nax_conv2d_layout_verified", False),
        mma_block_width=raw.get("mma_block_width"),
        notes=raw.get("notes", ""),
    )


@functools.lru_cache(maxsize=4)
def load_profiles(profiles_dir: Path = PROFILES_DIR) -> tuple[HardwareProfile, ...]:
    """Load and validate every `*.json` profile under `profiles_dir`, sorted deterministically."""
    if not profiles_dir.is_dir():
        return ()
    profiles = [_parse_profile(p) for p in sorted(profiles_dir.glob("*.json"))]
    seen: set[tuple[str, str, str, str]] = set()
    for prof in profiles:
        if prof.build_key in seen:
            raise ValueError(f"duplicate hardware profile for build {prof.build_key}")
        seen.add(prof.build_key)
    profiles.sort(key=lambda p: (p.family, p.chip, p.macos, p.os_build))
    return tuple(profiles)


def tested_builds(profiles_dir: Path = PROFILES_DIR) -> set[tuple[str, str, str, str]]:
    """Set of `(GPU family, macOS major.minor, OS build, chip)` tuples across all profiles."""
    return {p.build_key for p in load_profiles(profiles_dir)}


def profile_for(
    family: str,
    macos: str,
    os_build: str,
    chip: str,
    *,
    profiles_dir: Path = PROFILES_DIR,
) -> HardwareProfile | None:
    """Return the matching `HardwareProfile` using Lean's normalized build comparison, or None."""
    key = (norm_family(family), norm_macos(macos), norm_build(os_build), norm_chip(chip))
    for p in load_profiles(profiles_dir):
        if p.build_key == key:
            return p
    return None


def known_mathtabs_by_build(profiles_dir: Path = PROFILES_DIR) -> dict[tuple[str, str], str]:
    """`(chip, norm_build(os_build)) -> mathtab_sha256` for profiles that carry a verified math-table hash."""
    return {
        (p.chip, norm_build(p.os_build)): p.mathtab_sha256
        for p in load_profiles(profiles_dir)
        if p.mathtab_sha256
    }


def known_mathtabs(profiles_dir: Path = PROFILES_DIR) -> dict[str, str]:
    """`chip -> mathtab_sha256` when every profile for `chip` agrees on a single hash."""
    by_chip: dict[str, set[str]] = {}
    for p in load_profiles(profiles_dir):
        if p.mathtab_sha256:
            by_chip.setdefault(p.chip, set()).add(p.mathtab_sha256)
    return {chip: next(iter(hashes)) for chip, hashes in by_chip.items() if len(hashes) == 1}


def _family_number(family: str) -> int | None:
    m = re.fullmatch(r"Apple([1-9][0-9]*)", norm_family(family))
    return int(m.group(1)) if m else None


def default_ftz_for(
    build: tuple[str, str, str, str] | None = None,
    *,
    profiles_dir: Path = PROFILES_DIR,
) -> bool | None:
    """Return `False` when `build` (or the running host) does not flush fp32/bf16 subnormals even
    with `air.compile.denorms_disable` (Apple11 M6), else `None` (follow AIR compile options)."""
    if build is None:
        try:
            from airlean.tools import doctor
            build = doctor.current_build()
        except Exception:  # noqa: BLE001
            return None
    if not build or not any(build):
        return None
    prof = profile_for(*build, profiles_dir=profiles_dir)
    if prof is not None:
        return False if not prof.fp32_ftz else None
    num = _family_number(build[0])
    return False if (num is not None and num >= 11) else None


def is_nax_build(
    build: tuple[str, str, str, str] | None = None,
    *,
    profiles_dir: Path = PROFILES_DIR,
) -> bool:
    """True when `build` (or the running host) uses Neural Accelerators for Metal 4 tensor ops."""
    if build is None:
        try:
            from airlean.tools import doctor
            build = doctor.current_build()
        except Exception:  # noqa: BLE001
            return False
    if not build or not any(build):
        return False
    prof = profile_for(*build, profiles_dir=profiles_dir)
    if prof is not None:
        return prof.tensor_nax
    num = _family_number(build[0])
    return num is not None and num >= 10


def _resolve_profile(
    build: tuple[str, str, str, str] | None = None,
    *,
    profiles_dir: Path = PROFILES_DIR,
) -> HardwareProfile | None:
    if build is None:
        try:
            from airlean.tools import doctor
            build = doctor.current_build()
        except Exception:  # noqa: BLE001
            return None
    if not build or not any(build):
        return None
    return profile_for(*build, profiles_dir=profiles_dir)


def is_nax_coop_tensor_layout_verified(
    build: tuple[str, str, str, str] | None = None,
    *,
    profiles_dir: Path = PROFILES_DIR,
) -> bool:
    """Strictly fail-closed gate: True only when `build` has a committed profile with both
    `tensor_nax` and `nax_coop_tensor_layout_verified` set to True."""
    prof = _resolve_profile(build, profiles_dir=profiles_dir)
    return bool(prof is not None and prof.tensor_nax and prof.nax_coop_tensor_layout_verified)


def is_nax_conv2d_layout_verified(
    build: tuple[str, str, str, str] | None = None,
    *,
    profiles_dir: Path = PROFILES_DIR,
) -> bool:
    """Strictly fail-closed gate: True only when `build` has a committed profile with both
    `tensor_nax` and `nax_conv2d_layout_verified` set to True."""
    prof = _resolve_profile(build, profiles_dir=profiles_dir)
    return bool(prof is not None and prof.tensor_nax and prof.nax_conv2d_layout_verified)
