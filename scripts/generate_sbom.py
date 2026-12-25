#!/usr/bin/env python3
"""Generate a deterministic CycloneDX 1.5 SBOM and SHA-256 checksums for AIRLean releases.

Reads `pyproject.toml`, `lean/lean-toolchain`, and built release artifacts using the Python
standard library only (also consumes `uv.lock` if present).
"""
from __future__ import annotations

import argparse
import hashlib
import json
import sys
import tomllib
import uuid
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
    lock = tomllib.loads(lock_path.read_text(encoding="utf-8")) if lock_path.is_file() else {}
    packages = lock.get("package", [])

    # Walk transitive runtime dependencies from uv.lock so any transitive runtime packages
    # (currently none; core pyproject.toml has zero third-party runtime deps) get scope="required".
    pkg_by_name: dict[str, list[dict]] = {}
    for pkg in packages:
        pname = str(pkg.get("name", ""))
        if pname:
            pkg_by_name.setdefault(pname, []).append(pkg)
    root_pkg = next((p for p in packages if p.get("name") == name), {})
    runtime_required: set[str] = set()
    queue = [d["name"] for d in root_pkg.get("dependencies", []) if isinstance(d, dict) and d.get("name")]
    while queue:
        cur = queue.pop()
        if cur in runtime_required or cur == name:
            continue
        runtime_required.add(cur)
        for p in pkg_by_name.get(cur, ()):
            for dep in p.get("dependencies", ()) or ():
                if isinstance(dep, dict) and dep.get("name") and dep["name"] not in runtime_required:
                    queue.append(dep["name"])

    components: list[dict] = []
    bom_ref_by_name: dict[str, list[str]] = {}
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
        bref = f"pkg:pypi/{pname}@{pver}"
        bom_ref_by_name.setdefault(pname, []).append(bref)
        comp: dict = {
            "type": "library",
            "bom-ref": bref,
            "name": pname,
            "version": pver,
            "purl": bref,
            "scope": "required" if pname in runtime_required else "optional",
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

    recorder_src = repo / "airlean" / "interpose.m"
    recorder_build = repo / "airlean" / "recorder.py"
    if recorder_src.is_file():
        h = hashlib.sha256()
        h.update(recorder_src.read_bytes())
        if recorder_build.is_file():
            h.update(recorder_build.read_bytes())
        components.append({
            "type": "library",
            "bom-ref": "native:libmtlrec.dylib",
            "name": "libmtlrec.dylib",
            "version": version,
            "scope": "required",
            "description": (
                "AIRLean Metal compute recorder interposer "
                "(source-built on first use from airlean/interpose.m)"
            ),
            "hashes": [{"alg": "SHA-256", "content": h.hexdigest()}],
        })

    art_list = [a for a in sorted((Path(a) for a in artifacts), key=lambda p: p.name) if a.is_file()]
    multi_wheel = sum(1 for a in art_list if a.suffix == ".whl" and zipfile.is_zipfile(a)) > 1
    for art in art_list:
        components.append({
            "type": "file",
            "bom-ref": f"artifact:{art.name}",
            "name": art.name,
            "version": version,
            "hashes": [{"alg": "SHA-256", "content": _sha256(art)}],
        })
        if art.suffix == ".whl" and zipfile.is_zipfile(art):
            with zipfile.ZipFile(art, "r") as zf:
                for info in sorted(zf.infolist(), key=lambda i: i.filename):
                    if info.is_dir():
                        continue
                    member = info.filename
                    if member.startswith("airlean/_lean/bin/") and not member.endswith(".airlean"):
                        bname = Path(member).name
                        raw_member = zf.read(member)
                        digest = hashlib.sha256(raw_member).hexdigest()
                        is_shim = raw_member.startswith(b"#!/bin/sh\n")
                        if bname == "cadical":
                            desc = (
                                "Bundled CaDiCaL SAT solver from Lean toolchain "
                                "(proofs verified by Lean LRAT checker)"
                            )
                        elif is_shim:
                            desc = f"POSIX wrapper shim invoking bundled Lean 4 multicall binary ({bname})"
                        else:
                            desc = f"Bundled Lean 4 multicall executable ({bname})"
                        entry: dict = {
                            "type": "application",
                            "bom-ref": f"bundled-bin:{art.name}:{bname}" if multi_wheel else f"bundled-bin:{bname}",
                            "name": bname,
                            "version": f"lean-{lean_ver}" if bname == "cadical" else version,
                            "scope": "required",
                            "description": desc,
                            "hashes": [{"alg": "SHA-256", "content": digest}],
                        }
                        if bname == "cadical":
                            entry["licenses"] = [{"license": {"id": "MIT"}}]
                        components.append(entry)
                    elif member == "airlean/_lean/lib/libleanshared.dylib":
                        digest = hashlib.sha256(zf.read(member)).hexdigest()
                        components.append({
                            "type": "library",
                            "bom-ref": (
                                f"bundled-lib:{art.name}:libleanshared.dylib"
                                if multi_wheel
                                else "bundled-lib:libleanshared.dylib"
                            ),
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

    main_ref = f"pkg:pypi/{name}@{version}"
    main_component: dict = {
        "type": "application",
        "bom-ref": main_ref,
        "name": name,
        "version": version,
        "purl": main_ref,
    }
    if isinstance(license_id, str):
        main_component["licenses"] = [{"license": {"id": license_id}}]

    dep_graph: list[dict] = []
    root_deps = sorted({
        ref
        for d in root_pkg.get("dependencies", ()) or ()
        if isinstance(d, dict) and d.get("name")
        for ref in bom_ref_by_name.get(str(d["name"]), ())
    })
    dep_graph.append({"ref": main_ref, "dependsOn": root_deps})
    seen_dep_refs: set[str] = {main_ref}
    for pkg in sorted(packages, key=lambda p: (str(p.get("name", "")), str(p.get("version", "")))):
        pname = str(pkg.get("name", ""))
        pver = str(pkg.get("version", ""))
        if not pname or pname == name:
            continue
        pref = f"pkg:pypi/{pname}@{pver}"
        if pref in seen_dep_refs:
            continue
        seen_dep_refs.add(pref)
        child_refs = sorted({
            ref
            for d in pkg.get("dependencies", ()) or ()
            if isinstance(d, dict) and d.get("name")
            for ref in bom_ref_by_name.get(str(d["name"]), ())
        })
        dep_graph.append({"ref": pref, "dependsOn": child_refs})

    body: dict = {
        "bomFormat": "CycloneDX",
        "specVersion": "1.5",
        "version": 1,
        "metadata": {
            "component": main_component,
            "tools": {
                "components": [
                    {"type": "application", "name": "scripts/generate_sbom.py", "version": version},
                ]
            },
        },
        "components": components,
        "dependencies": dep_graph,
    }
    digest_str = hashlib.sha256(
        json.dumps(body, sort_keys=True, separators=(",", ":")).encode("utf-8")
    ).hexdigest()
    serial_number = f"urn:uuid:{uuid.uuid5(uuid.NAMESPACE_URL, digest_str)}"

    return {
        "bomFormat": body["bomFormat"],
        "specVersion": body["specVersion"],
        "serialNumber": serial_number,
        "version": body["version"],
        "metadata": body["metadata"],
        "components": body["components"],
        "dependencies": body["dependencies"],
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
    ap.add_argument(
        "--artifacts-dir",
        type=Path,
        action="append",
        default=None,
        help=(
            "Optional directory of built release artifacts (.whl, .tar.gz, .rb, .vsix) to record in SBOM "
            "(may be passed multiple times)"
        ),
    )
    ap.add_argument(
        "--checksums",
        type=Path,
        default=None,
        help="Optional SHA256SUMS.txt path covering --artifacts-dir files and the generated SBOM",
    )
    args = ap.parse_args(argv)

    exclude = {args.output.resolve()}
    if args.checksums is not None:
        exclude.add(args.checksums.resolve())
    arts: list[Path] = []
    seen_resolved = set(exclude)
    for art_dir in args.artifacts_dir or ():
        if not art_dir.is_dir():
            print(f"error: artifacts directory not found: {art_dir}", file=sys.stderr)
            return 2
        for p in sorted(art_dir.iterdir(), key=lambda x: x.name):
            if not p.is_file() or p.name.startswith("."):
                continue
            resolved = p.resolve()
            if resolved in seen_resolved:
                continue
            seen_resolved.add(resolved)
            arts.append(p)
    arts.sort(key=lambda p: p.name)

    sbom = build_sbom(REPO, artifacts=arts)
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(sbom, indent=2, sort_keys=True) + "\n", encoding="utf-8")

    if args.checksums is not None:
        write_checksums([*arts, args.output], args.checksums)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
