"""Declarative Apple Silicon hardware validation profiles (single source of truth).

Each committed JSON file under `airlean/hw/profiles/` describes one validated
`(chip, GPU family, macOS major.minor, OS build)` tuple and the subset of MEASURED rules,
hardware-dependent sources, limits, and math-table hashes verified on it.

`scripts/sync_hw_profiles.py` compiles these JSON profiles into:
- `lean/AIRLean/Verdict/HwProfiles.lean` (so Lean decides `hwGate` with zero Python fallback)
- the tested-builds table in `docs/compat.md`
"""
from __future__ import annotations

from airlean.hw.registry import (
    PROFILES_DIR,
    HardwareLimits,
    HardwareProfile,
    default_ftz_for,
    is_nax_build,
    is_nax_conv2d_layout_verified,
    is_nax_coop_tensor_layout_verified,
    known_mathtabs,
    known_mathtabs_by_build,
    load_profiles,
    norm_build,
    norm_chip,
    norm_family,
    norm_macos,
    profile_for,
    slug_for,
    tested_builds,
    validate_profile,
)

__all__ = [
    "PROFILES_DIR",
    "HardwareLimits",
    "HardwareProfile",
    "default_ftz_for",
    "is_nax_build",
    "is_nax_conv2d_layout_verified",
    "is_nax_coop_tensor_layout_verified",
    "known_mathtabs",
    "known_mathtabs_by_build",
    "load_profiles",
    "norm_build",
    "norm_chip",
    "norm_family",
    "norm_macos",
    "profile_for",
    "slug_for",
    "tested_builds",
    "validate_profile",
]
