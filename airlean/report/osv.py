"""OSV-schema known-bug feed and offline version check for public AIRLean bugs.

Exports only public known bugs (Lean's built-in table plus public ``bugdb/`` folders; never the
private ``AIRLEAN_PRIVATE_BUGS`` root) in OSV schema 1.6.0 format, and checks whether installed
library versions are affected without running any GPU workload.
"""
from __future__ import annotations

import importlib.metadata
import json
import platform
import re
from pathlib import Path
from typing import Any

from airlean.engine import bugdb
from airlean.lean import verdict

OSV_SCHEMA_VERSION = "1.6.0"
BUGS_MD_URL = "https://github.com/qwopqwop200/AIRLean/blob/main/BUGS.md"

# Map AIRLean library identifiers to OSV (ecosystem, package_name, purl_prefix)
ECOSYSTEMS: dict[str, tuple[str, str, str | None]] = {
    "mlx": ("PyPI", "mlx", "pkg:pypi/mlx"),
    "torch": ("PyPI", "torch", "pkg:pypi/torch"),
    "tinygrad": ("PyPI", "tinygrad", "pkg:pypi/tinygrad"),
    "candle": ("crates.io", "candle-metal-kernels", "pkg:cargo/candle-metal-kernels"),
    "apple": ("macOS", "Metal", None),
}

_GH_ISSUE_RE = re.compile(r"([A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+)(\s+PR\s*#|#)(\d+)")
_GH_PARENS_PR_RE = re.compile(r"\(\s*PR\s*#(\d+)\s*\)")


def _sanitize_osv_id(raw_id: str) -> str:
    clean = re.sub(r"[^A-Za-z0-9]+", "-", raw_id).strip("-").upper()
    return f"AIRLEAN-{clean}"


def _vtuple(v: str) -> list[int]:
    """Parse up to (major, minor, patch) numeric prefix, matching Guards.lean `vtuple`."""
    head = v.split("+", 1)[0]
    out: list[int] = []
    for part in head.split(".")[:3]:
        m = re.match(r"^(\d+)(.*)$", part)
        if not m:
            break
        out.append(int(m.group(1)))
        if m.group(2):
            break
    return out


def _v3(v: str) -> tuple[int, int, int]:
    t = (_vtuple(v) + [0, 0, 0])[:3]
    return (t[0], t[1], t[2])


def _is_affected_version(version: str, *, lib: str, fixed: list[str], last_affected: str | None,
                         macos: list[str | None] | None = None) -> str | None:
    """Return 'affected', 'possibly_affected', or None (not affected) for `version`."""
    vt = _vtuple(version)
    if not vt:
        return None
    vv = _v3(version)

    if macos and len(macos) == 2 and macos[0]:
        lo = _v3(macos[0])
        if vv < lo:
            return None
        if macos[1] and vv >= _v3(macos[1]):
            return None
        return "affected"

    if fixed:
        fvs = [_v3(f) for f in fixed]
        same_branch = [fv for fv in fvs if fv[:2] == vv[:2]]
        if same_branch:
            if any(fv <= vv for fv in same_branch):
                return None
        elif all(fv[:2] < vv[:2] for fv in fvs):
            return None
        return "affected"

    if last_affected:
        lv = _v3(last_affected)
        if vv <= lv:
            return "affected"
        # Newer than last_affected with no recorded fix version yet: status is unconfirmed.
        return "possibly_affected"

    return "affected"


def _references(upstream: str) -> list[dict[str, str]]:
    refs: list[dict[str, str]] = [{"type": "ADVISORY", "url": BUGS_MD_URL}]
    seen = {BUGS_MD_URL}
    text = upstream or ""
    matches = sorted(
        [("issue", m) for m in _GH_ISSUE_RE.finditer(text)]
        + [("pr", m) for m in _GH_PARENS_PR_RE.finditer(text)],
        key=lambda item: item[1].start(),
    )
    last_repo: str | None = None
    for kind, m in matches:
        if kind == "issue":
            repo, sep, num = m.group(1), m.group(2), m.group(3)
            last_repo = repo
            kind_path = "pull" if "PR" in sep else "issues"
            url = f"https://github.com/{repo}/{kind_path}/{num}"
            if url not in seen:
                seen.add(url)
                refs.append({"type": "FIX" if kind_path == "pull" else "REPORT", "url": url})
        elif last_repo:
            pr_num = m.group(1)
            url = f"https://github.com/{last_repo}/pull/{pr_num}"
            if url not in seen:
                seen.add(url)
                refs.append({"type": "FIX", "url": url})
    return refs


def public_known_bugs() -> list[dict[str, Any]]:
    """Return all public non-documented known bugs from Lean's table + public `bugdb/` only."""
    extra = bugdb.public_json_items("known_bugs.json")
    table = verdict.ask([{"op": "tables", "known_bugs": extra}])[0]["known_bugs"]
    return [b for b in table if not b.get("documented")]


def to_osv_records(bugs: list[dict[str, Any]] | None = None) -> list[dict[str, Any]]:
    """Convert public known-bug entries into deterministic OSV 1.6.0 vulnerability records."""
    rows = public_known_bugs() if bugs is None else [b for b in bugs if not b.get("documented")]

    # Merge rows sharing (id, lib) (e.g., multiple kernel patterns for one upstream bug).
    grouped: dict[tuple[str, str], dict[str, Any]] = {}
    for row in rows:
        key = (str(row["id"]), str(row["lib"]))
        if key not in grouped:
            grouped[key] = {
                "id": key[0],
                "lib": key[1],
                "title": str(row.get("title") or ""),
                "upstream": str(row.get("upstream") or ""),
                "kernels": list(row.get("kernels") or []),
                "kinds": list(row.get("kinds") or []),
                "fixed": list(row.get("fixed") or []),
                "last_affected": row.get("last_affected"),
                "macos": list(row.get("macos") or []),
            }
        else:
            g = grouped[key]
            if not g["title"] and row.get("title"):
                g["title"] = str(row["title"])
            if not g["upstream"] and row.get("upstream"):
                g["upstream"] = str(row["upstream"])
            if not g["macos"] and row.get("macos"):
                g["macos"] = list(row["macos"])
            la = row.get("last_affected")
            if la:
                if not g["last_affected"] or _v3(str(la)) > _v3(str(g["last_affected"])):
                    g["last_affected"] = la
            for k in row.get("kernels") or []:
                if k not in g["kernels"]:
                    g["kernels"].append(k)
            for k in row.get("kinds") or []:
                if k not in g["kinds"]:
                    g["kinds"].append(k)
            for f in row.get("fixed") or []:
                if f not in g["fixed"]:
                    g["fixed"].append(f)

    records: list[dict[str, Any]] = []
    seen_osv_ids: dict[str, tuple[str, str]] = {}
    for (_bid, lib), g in sorted(grouped.items(), key=lambda kv: (_sanitize_osv_id(kv[0][0]), kv[0][1])):
        osv_id = _sanitize_osv_id(g["id"])
        if osv_id in seen_osv_ids:
            prev_id, prev_lib = seen_osv_ids[osv_id]
            raise ValueError(
                f"OSV ID collision {osv_id!r} between ({prev_id!r}, {prev_lib!r}) and ({g['id']!r}, {lib!r})"
            )
        seen_osv_ids[osv_id] = (g["id"], lib)
        eco, pkg_name, purl = ECOSYSTEMS.get(lib, ("Custom", lib, None))
        pkg_obj: dict[str, Any] = {"ecosystem": eco, "name": pkg_name}
        if purl:
            pkg_obj["purl"] = purl

        events: list[dict[str, str]] = []
        if g["macos"] and len(g["macos"]) == 2 and g["macos"][0]:
            events.append({"introduced": str(g["macos"][0])})
            if g["macos"][1]:
                events.append({"fixed": str(g["macos"][1])})
        else:
            if g["fixed"]:
                by_branch: dict[tuple[int, int], tuple[tuple[int, int, int], str]] = {}
                for fv in g["fixed"]:
                    s = str(fv)
                    v3 = _v3(s)
                    br = (v3[0], v3[1])
                    if br not in by_branch or v3 < by_branch[br][0]:
                        by_branch[br] = (v3, s)
                for idx, (br, (_v3val, fv_s)) in enumerate(sorted(by_branch.items())):
                    intro = "0" if idx == 0 else f"{br[0]}.{br[1]}.0"
                    events.append({"introduced": intro})
                    events.append({"fixed": fv_s})
            else:
                events.append({"introduced": "0"})
                if g["last_affected"]:
                    events.append({"last_affected": str(g["last_affected"])})

        details = (
            f"{g['title']}. "
            f"Finding kinds: {', '.join(g['kinds'])}. "
            f"Affected kernel patterns: {', '.join(g['kernels'])}. "
            f"Upstream reference: {g['upstream']}."
        )

        records.append({
            "schema_version": OSV_SCHEMA_VERSION,
            "id": osv_id,
            "summary": g["title"],
            "details": details,
            "affected": [{
                "package": pkg_obj,
                "ranges": [{
                    "type": "ECOSYSTEM",
                    "events": events,
                }],
                "database_specific": {
                    "airlean_id": g["id"],
                    "lib": lib,
                    "kernels": g["kernels"],
                    "kinds": g["kinds"],
                    "fixed": g["fixed"],
                    "last_affected": g["last_affected"],
                    "macos": g["macos"],
                    "upstream": g["upstream"],
                },
            }],
            "references": _references(g["upstream"]),
        })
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
            mac = platform.mac_ver()[0]
            if mac:
                found[lib] = mac
    return found


def check_versions(versions: dict[str, str] | None = None,
                   records: list[dict[str, Any]] | None = None) -> dict[str, Any]:
    """Check library versions against the OSV known-bug feed without executing GPU workloads."""
    installed = detect_installed_versions() if versions is None else dict(versions)
    recs = to_osv_records() if records is None else records

    matches: list[dict[str, Any]] = []
    checked = 0
    for rec in recs:
        for aff in rec.get("affected", []):
            ds = aff.get("database_specific", {})
            lib = str(ds.get("lib") or aff.get("package", {}).get("name", ""))
            if lib not in installed:
                continue
            checked += 1
            ver = installed[lib]
            status = _is_affected_version(
                ver,
                lib=lib,
                fixed=list(ds.get("fixed") or []),
                last_affected=ds.get("last_affected"),
                macos=ds.get("macos"),
            )
            if status is not None:
                matches.append({
                    "id": rec["id"],
                    "airlean_id": ds.get("airlean_id", rec["id"]),
                    "lib": lib,
                    "installed": ver,
                    "status": status,
                    "summary": rec.get("summary", ""),
                    "upstream": ds.get("upstream", ""),
                    "fixed": list(ds.get("fixed") or []),
                    "last_affected": ds.get("last_affected"),
                    "kernels": list(ds.get("kernels") or []),
                    "kinds": list(ds.get("kinds") or []),
                })

    return {
        "schema_version": OSV_SCHEMA_VERSION,
        "installed": installed,
        "checked_advisories": checked,
        "matches": matches,
        "unaffected_count": checked - len(matches),
    }


def format_check_text(result: dict[str, Any]) -> str:
    """Format an offline OSV check result for terminal output."""
    lines: list[str] = []
    inst = result.get("installed", {})
    if inst:
        pairs = ", ".join(f"{k}=={v}" for k, v in sorted(inst.items()))
        lines.append(f"Checked versions: {pairs}")
    else:
        lines.append("Checked versions: (none detected; pass --version LIB=VER)")
    matches = result.get("matches", [])
    if not matches:
        lines.append(f"No known-bug matches ({result.get('checked_advisories', 0)} advisories checked).")
        return "\n".join(lines)
    lines.append(f"Matched {len(matches)} known-bug advisory(ies):")
    for m in matches:
        fix_note = (f"fixed in {', '.join(m['fixed'])}" if m.get("fixed")
                    else f"last affected {m['last_affected']}" if m.get("last_affected")
                    else "unfixed")
        lines.append(f"  [{m['status']}] {m['id']} ({m['lib']} {m['installed']}; {fix_note}): {m['summary']}")
        if m.get("upstream"):
            lines.append(f"    upstream: {m['upstream']}")
    return "\n".join(lines)
