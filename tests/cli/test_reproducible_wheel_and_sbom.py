"""Free GitHub Actions supply-chain attestations (`attest`, `attest-build-provenance`),
bundled native/Lean SBOM components, and `SOURCE_DATE_EPOCH` byte-identical reproducible wheels."""
from __future__ import annotations

import hashlib
import importlib.util
import re
import zipfile
from pathlib import Path

REPO = Path(__file__).resolve().parents[2]


def _load(name: str, rel: str):
    spec = importlib.util.spec_from_file_location(name, REPO / rel)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def test_release_workflow_has_pinned_sbom_and_provenance_attestations_and_source_date_epoch():
    import yaml
    doc = yaml.safe_load((REPO / ".github" / "workflows" / "release.yml").read_text(encoding="utf-8"))
    build_steps = doc["jobs"]["build"]["steps"]
    assert any("SOURCE_DATE_EPOCH" in str(s.get("run", "")) for s in build_steps)
    assert any(
        "scripts/update_homebrew_formula.py" in str(s.get("run", ""))
        and "release-meta/airlean.rb" in str(s.get("run", ""))
        for s in build_steps
    )

    rel_job = doc["jobs"]["github-release"]
    assert rel_job["permissions"]["attestations"] == "write"
    assert rel_job["permissions"]["id-token"] == "write"
    uses = [s.get("uses", "") for s in rel_job["steps"] if "uses" in s]
    assert any(u.startswith("actions/attest-build-provenance@") and len(u.split("@")[1]) == 40 for u in uses)
    assert any(u.startswith("actions/attest@") and len(u.split("@")[1]) == 40 for u in uses)
    assert not any(u.startswith("actions/attest-sbom") for u in uses)
    sbom_attest_steps = [s for s in rel_job["steps"] if str(s.get("uses", "")).startswith("actions/attest@")]
    assert len(sbom_attest_steps) == 1
    assert sbom_attest_steps[0]["with"]["sbom-path"] == "${{ steps.sbom.outputs.path }}"
    assert "dist/*" in str(sbom_attest_steps[0]["with"]["subject-path"])
    # github-release runs without actions/checkout, so `gh release create` must pass `--repo` explicitly.
    gh_release_steps = [s for s in rel_job["steps"] if "gh release create" in str(s.get("run", ""))]
    assert len(gh_release_steps) == 1
    assert '--repo "$GITHUB_REPOSITORY"' in str(gh_release_steps[0]["run"])


def test_canonicalize_wheel_is_byte_identical_across_two_builds_and_sbom_lists_bundled_binaries(tmp_path: Path):
    bw = _load("build_wheel", "scripts/build_wheel.py")
    sbom_mod = _load("generate_sbom", "scripts/generate_sbom.py")

    def _make_dummy_wheel(path: Path, mtime: tuple[int, int, int, int, int, int]) -> None:
        with zipfile.ZipFile(path, "w", compression=zipfile.ZIP_DEFLATED) as zf:
            for fname, data in (
                ("airlean/__init__.py", b"__version__ = '1.0.0'\n"),
                ("airlean/_lean/bin/verdictcheck", b"\xcf\xfa\xed\xfeVERDICT"),
                ("airlean/_lean/bin/cadical", b"\xcf\xfa\xed\xfeCADICAL"),
                ("airlean/_lean/lib/libleanshared.dylib", b"\xcf\xfa\xed\xfeLEANLIB"),
                ("airlean-1.0.0.dist-info/METADATA", b"Name: airlean\nVersion: 1.0.0\n"),
                ("airlean-1.0.0.dist-info/RECORD", b"placeholder\n"),
            ):
                zi = zipfile.ZipInfo(fname, date_time=mtime)
                zf.writestr(zi, data)

    w1 = tmp_path / "airlean-1.0.0-py3-none-macosx_15_0_arm64.whl"
    w2 = tmp_path / "b" / "airlean-1.0.0-py3-none-macosx_15_0_arm64.whl"
    w2.parent.mkdir()
    _make_dummy_wheel(w1, (2026, 1, 1, 10, 0, 0))
    _make_dummy_wheel(w2, (2026, 12, 18, 22, 30, 44))  # different build timestamps

    epoch = 1766016000
    bw.canonicalize_wheel(w1, epoch)
    bw.canonicalize_wheel(w2, epoch)
    assert hashlib.sha256(w1.read_bytes()).hexdigest() == hashlib.sha256(w2.read_bytes()).hexdigest()

    # SBOM accurately records libmtlrec.dylib, bundled Lean executables, cadical (MIT), and libleanshared.dylib
    sbom = sbom_mod.build_sbom(REPO, artifacts=[w1])
    sbom_repeat = sbom_mod.build_sbom(REPO, artifacts=[w1])
    assert sbom["bomFormat"] == "CycloneDX"
    assert sbom["specVersion"] == "1.5"
    assert re.fullmatch(r"urn:uuid:[0-9a-f-]{36}", sbom["serialNumber"])
    assert sbom["serialNumber"] == sbom_repeat["serialNumber"]
    by_ref = {c["bom-ref"]: c for c in sbom["components"]}
    assert "native:libmtlrec.dylib" in by_ref
    assert "bundled-bin:verdictcheck" in by_ref
    assert "bundled-bin:cadical" in by_ref
    assert by_ref["bundled-bin:cadical"]["licenses"] == [{"license": {"id": "MIT"}}]
    assert "bundled-lib:libleanshared.dylib" in by_ref
    assert isinstance(sbom["metadata"]["tools"], dict)
    assert "components" in sbom["metadata"]["tools"]
    assert "dependencies" in sbom and any(d["ref"].startswith("pkg:pypi/airlean@") for d in sbom["dependencies"])
    by_name = {c["name"]: c for c in sbom["components"] if c["type"] == "library" and "purl" in c}
    assert by_name["pyobjc-core"]["scope"] == "required"
    assert by_name["pyobjc-framework-cocoa"]["scope"] == "required"

    # Hidden files (such as `dist/.gitignore` created by `uv build`) must never enter SBOM or SHA256SUMS.
    dist_dir = tmp_path / "dist_dots"
    dist_dir.mkdir()
    (dist_dir / ".gitignore").write_text("*\n", encoding="utf-8")
    (dist_dir / w1.name).write_bytes(w1.read_bytes())
    out_sbom = tmp_path / "out.cdx.json"
    out_sums = tmp_path / "SHA256SUMS.txt"
    assert sbom_mod.main(["--artifacts-dir", str(dist_dir), "-o", str(out_sbom), "--checksums", str(out_sums)]) == 0
    assert ".gitignore" not in out_sbom.read_text(encoding="utf-8")
    assert ".gitignore" not in out_sums.read_text(encoding="utf-8")
    assert w1.name in out_sums.read_text(encoding="utf-8")
