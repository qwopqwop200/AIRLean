"""OSV-schema known-bug feed and offline version check for public AIRLean bugs.

Delegates OSV 1.6.0 record synthesis, GitHub reference extraction, and semantic version-range
matching to compiled Lean 4 (`airlean-bin reportcmd`, ops `osv_export` and `osv_check`).
Exports only public known bugs (never `AIRLEAN_PRIVATE_BUGS`).
"""
from __future__ import annotations

import importlib.metadata
import json
import platform
from pathlib import Path
from typing import Any

from airlean.engine import bugdb
from airlean.lean import corecmd, verdict

OSV_SCHEMA_VERSION = "1.6.0"
BUGS_MD_URL = "https://github.com/qwopqwop200/AIRLean/blob/main/BUGS.md"

ECOSYSTEMS: dict[str, tuple[str, str, str | None]] = {
    "mlx": ("PyPI", "mlx", "pkg:pypi/mlx"),
    "torch": ("PyPI", "torch", "pkg:pypi/torch"),
    "tinygrad": ("PyPI", "tinygrad", "pkg:pypi/tinygrad"),
    "candle": ("crates.io", "candle-metal-kernels", "pkg:cargo/candle-metal-kernels"),
    "apple": ("macOS", "Metal", None),
}


def _references(upstream: str) -> list[dict[str, str]]:
    recs = corecmd.ask(
        "reportcmd", "osv_export", bugs=[{"id": "x", "lib": "mlx", "upstream": upstream or ""}]
    )["vulnerabilities"]
    return recs[0]["references"] if recs else [{"type": "ADVISORY", "url": BUGS_MD_URL}]


def public_known_bugs() -> list[dict[str, Any]]:
    """Return all public non-documented known bugs from Lean's table + public `bugdb/` only."""
    extra = bugdb.public_json_items("known_bugs.json")
    table = verdict.ask([{"op": "tables", "known_bugs": extra}])[0]["known_bugs"]
    return [b for b in table if not b.get("documented")]


def to_osv_records(bugs: list[dict[str, Any]] | None = None) -> list[dict[str, Any]]:
    """Convert public known-bug entries into deterministic OSV 1.6.0 vulnerability records."""
    rows = public_known_bugs() if bugs is None else [b for b in bugs if not b.get("documented")]
    records: list[dict[str, Any]] = corecmd.ask("reportcmd", "osv_export", bugs=rows)["vulnerabilities"]
    seen: dict[str, tuple[str, str]] = {}
    for rec in records:
        oid = rec["id"]
        ds = (rec.get("affected") or [{}])[0].get("database_specific") or {}
        cur = (str(ds.get("airlean_id") or oid), str(ds.get("lib") or ""))
        if oid in seen:
            prev_id, prev_lib = seen[oid]
            raise ValueError(
                f"OSV ID collision {oid!r} between ({prev_id!r}, {prev_lib!r}) and ({cur[0]!r}, {cur[1]!r})"
            )
        seen[oid] = cur
    return records


def export_feed(out: Path | None = None, *, directory: bool = False,
                records: list[dict[str, Any]] | None = None) -> list[dict[str, Any]]:
    """Export OSV records to a JSON bundle file or one `<ID>.json` file per advisory."""
    recs = to_osv_records() if records is None else records
    if out is None:
        return recs
    if directory:
        out.mkdir(parents=True, exist_ok=True)
        for rec in recs:
            (out / f"{rec['id']}.json").write_text(
                json.dumps(rec, indent=2, sort_keys=False) + "\n", encoding="utf-8"
            )
    else:
        out.parent.mkdir(parents=True, exist_ok=True)
        bundle = {"schema_version": OSV_SCHEMA_VERSION, "vulnerabilities": recs}
        out.write_text(json.dumps(bundle, indent=2, sort_keys=False) + "\n", encoding="utf-8")
    return recs


def detect_installed_versions() -> dict[str, str]:
    """Detect installed package versions without importing GPU libraries or running GPU code."""
    found: dict[str, str] = {}
    for lib, (eco, pkg_name, _) in ECOSYSTEMS.items():
        if eco == "PyPI":
            try:
                found[lib] = importlib.metadata.version(pkg_name)
            except importlib.metadata.PackageNotFoundError:
                pass
        elif eco == "macOS":
            if mac := platform.mac_ver()[0]:
                found[lib] = mac
    return found


def check_versions(versions: dict[str, str] | None = None,
                   records: list[dict[str, Any]] | None = None) -> dict[str, Any]:
    """Check library versions against the OSV known-bug feed without executing GPU workloads."""
    installed = detect_installed_versions() if versions is None else dict(versions)
    recs = to_osv_records() if records is None else records
    return corecmd.ask("reportcmd", "osv_check", installed=installed, records=recs)["result"]


def format_check_text(result: dict[str, Any]) -> str:
    """Format an offline OSV check result for terminal output."""
    inst = result.get("installed", {})
    lines = [
        f"Checked versions: {', '.join(f'{k}=={v}' for k, v in sorted(inst.items()))}"
        if inst else "Checked versions: (none detected; pass --version LIB=VER)"
    ]
    matches = result.get("matches", [])
    if not matches:
        lines.append(f"No known-bug matches ({result.get('checked_advisories', 0)} advisories checked).")
        return "\n".join(lines)
    lines.append(f"Matched {len(matches)} known-bug advisory(ies):")
    for m in matches:
        fix = (f"fixed in {', '.join(m['fixed'])}" if m.get("fixed")
               else f"last affected {m['last_affected']}" if m.get("last_affected") else "unfixed")
        lines.append(f"  [{m['status']}] {m['id']} ({m['lib']} {m['installed']}; {fix}): {m['summary']}")
        if m.get("upstream"):
            lines.append(f"    upstream: {m['upstream']}")
    return "\n".join(lines)
