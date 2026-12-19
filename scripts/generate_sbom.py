#!/usr/bin/env python3
"""Generate a deterministic CycloneDX 1.5 SBOM and SHA-256 checksums for AIRLean releases.

Reads `pyproject.toml`, `uv.lock`, and `lean/lean-toolchain` using the Python standard library only.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import sys
import tomllib
import zipfile
from collections.abc import Iterable
from pathlib import Path

REPO = Path(__file__).resolve().parents[1]


def _sha256(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def _extract_hashes(pkg: dict) -> list[dict]:
    """Return sorted unique SHA-256 digests recorded for a uv.lock package entry."""
    digests: set[str] = set()
    sdist = pkg.get("sdist")
    if isinstance(sdist, dict) and isinstance(sdist.get("hash"), str):
        h = sdist["hash"]
        if h.startswith("sha256:"):
            digests.add(h.split(":", 1)[1])
    for wheel in pkg.get("wheels", ()) or ():
        if isinstance(wheel, dict) and isinstance(wheel.get("hash"), str):
            h = wheel["hash"]
            if h.startswith("sha256:"):
                digests.add(h.split(":", 1)[1])
    return [{"alg": "SHA-256", "content": d} for d in sorted(digests)]


def build_sbom(repo: Path = REPO, artifacts: Iterable[Path] = ()) -> dict:
    """Build a deterministic CycloneDX 1.5 JSON document for the repository."""
    pyproject = tomllib.loads((repo / "pyproject.toml").read_text(encoding="utf-8"))
    project = pyproject["project"]
    name = project["name"]
    version = project["version"]
    license_id = project.get("license")

    lock_path = repo / "uv.lock"
    lock = tomllib.loads(lock_path.read_text(encoding="utf-8"))
    packages = lock.get("package", [])

    # Partition direct runtime deps vs optional/transitive deps for scope metadata.
    root_pkg = next((p for p in packages if p.get("name") == name), {})
    runtime_direct = {d["name"] for d in root_pkg.get("dependencies", []) if isinstance(d, dict)}

    components: list[dict] = []
    seen: set[tuple[str, str]] = set()
    for pkg in sorted(packages, key=lambda p: (str(p.get("name", "")), str(p.get("version", "")))):
        pname = str(pkg.get("name", ""))
        pver = str(pkg.get("version", ""))
        if not pname or pname == name:
            continue
        key = (pname, pver)
        if key in seen:
            continue
        seen.add(key)
        comp: dict = {
            "type": "library",
            "bom-ref": f"pkg:pypi/{pname}@{pver}",
            "name": pname,
            "version": pver,
            "purl": f"pkg:pypi/{pname}@{pver}",
            "scope": "required" if pname in runtime_direct else "optional",
        }
        hashes = _extract_hashes(pkg)
        if hashes:
            comp["hashes"] = hashes
        components.append(comp)

    toolchain_path = repo / "lean" / "lean-toolchain"
    lean_ver = version
    if toolchain_path.is_file():
        tc = toolchain_path.read_text(encoding="utf-8").strip()
        lean_ver = tc.rsplit(":", 1)[-1].lstrip("v") or tc
        components.append({
            "type": "application",
            "bom-ref": f"lean-toolchain:{tc}",
            "name": "lean4",
            "version": tc,
            "scope": "required",
            "licenses": [
                {"license": {"id": "Apache-2.0"}},
                {"license": {"id": "LGPL-3.0-or-later"}},
                {"license": {"id": "MIT"}},
            ],
            "description": "Lean 4 toolchain used to build bundled verdict and evaluator executables",
        })

    recorder_src = repo / "airlean" / "record" / "interpose.m"
    if recorder_src.is_file():
        components.append({
            "type": "library",
            "bom-ref": "native:libmtlrec.dylib",
            "name": "libmtlrec.dylib",
            "version": version,
            "scope": "required",
            "description": "AIRLean Metal compute recorder interposer (built from airlean/record/interpose.m)",
            "hashes": [{"alg": "SHA-256", "content": _sha256(recorder_src)}],
        })

    for art in sorted((Path(a) for a in artifacts), key=lambda p: p.name):
        if art.is_file():
            components.append({
                "type": "file",
                "bom-ref": f"artifact:{art.name}",
                "name": art.name,
                "version": version,
                "hashes": [{"alg": "SHA-256", "content": _sha256(art)}],
            })
            if art.suffix == ".whl" and zipfile.is_zipfile(art):
                with zipfile.ZipFile(art, "r") as zf:
                    for member in sorted(zf.namelist()):
                        if member.startswith("airlean/_lean/bin/") and not member.endswith(".airlean"):
                            bname = Path(member).name
                            digest = hashlib.sha256(zf.read(member)).hexdigest()
                            entry: dict = {
                                "type": "application",
                                "bom-ref": f"bundled-bin:{bname}",
                                "name": bname,
                                "version": f"lean-{lean_ver}" if bname == "cadical" else version,
                                "scope": "required",
                                "description": (
                                    "Bundled CaDiCaL SAT solver from Lean toolchain (proofs verified by Lean LRAT checker)"
                                    if bname == "cadical"
                                    else f"Bundled Lean 4 executable ({bname})"
                                ),
                                "hashes": [{"alg": "SHA-256", "content": digest}],
                            }
                            if bname == "cadical":
                                entry["licenses"] = [{"license": {"id": "MIT"}}]
                            components.append(entry)
                        elif member == "airlean/_lean/lib/libleanshared.dylib":
                            digest = hashlib.sha256(zf.read(member)).hexdigest()
                            components.append({
                                "type": "library",
                                "bom-ref": "bundled-lib:libleanshared.dylib",
                                "name": "libleanshared.dylib",
                                "version": lean_ver,
                                "scope": "required",
                                "licenses": [
                                    {"license": {"id": "Apache-2.0"}},
                                    {"license": {"id": "LGPL-3.0-or-later"}},
                                    {"license": {"id": "MIT"}},
                                ],
                                "description": (
                                    "Bundled Lean 4 shared runtime library "
                                    "(Lean Apache-2.0, GMP LGPL-3.0-or-later, libuv MIT)"
                                ),
                                "hashes": [{"alg": "SHA-256", "content": digest}],
                            })

    main_component: dict = {
        "type": "application",
        "bom-ref": f"pkg:pypi/{name}@{version}",
        "name": name,
        "version": version,
        "purl": f"pkg:pypi/{name}@{version}",
    }
    if isinstance(license_id, str):
        main_component["licenses"] = [{"license": {"id": license_id}}]

    return {
        "bomFormat": "CycloneDX",
        "specVersion": "1.5",
        "version": 1,
        "metadata": {
            "component": main_component,
            "tools": [{"name": "scripts/generate_sbom.py", "version": version}],
        },
        "components": components,
    }


def write_checksums(files: Iterable[Path], out: Path) -> str:
    """Write GNU/BSD-compatible SHA256SUMS (`<hex>  <basename>`) sorted by filename."""
    rows = []
    for p in sorted((Path(f) for f in files), key=lambda x: x.name):
        if p.is_file():
            rows.append(f"{_sha256(p)}  {p.name}")
    text = ("\n".join(rows) + "\n") if rows else ""
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_text(text, encoding="utf-8")
    return text


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Generate CycloneDX 1.5 SBOM and SHA-256 checksums for AIRLean")
    ap.add_argument("-o", "--output", type=Path, required=True, help="Output CycloneDX JSON path")
    ap.add_argument("--artifacts-dir", type=Path, default=None,
                    help="Optional directory of built release artifacts (.whl, .tar.gz) to record in SBOM")
    ap.add_argument("--checksums", type=Path, default=None,
                    help="Optional SHA256SUMS.txt path covering --artifacts-dir files and the generated SBOM")
    args = ap.parse_args(argv)

    arts: list[Path] = []
    if args.artifacts_dir is not None:
        if not args.artifacts_dir.is_dir():
            print(f"error: artifacts directory not found: {args.artifacts_dir}", file=sys.stderr)
            return 2
        arts = sorted(p for p in args.artifacts_dir.iterdir() if p.is_file() and not p.name.startswith("."))

    sbom = build_sbom(REPO, artifacts=arts)
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(sbom, indent=2, sort_keys=True) + "\n", encoding="utf-8")

    if args.checksums is not None:
        write_checksums([*arts, args.output], args.checksums)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
