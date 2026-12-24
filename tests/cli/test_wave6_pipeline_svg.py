"""Offline SVG hygiene and doc-embedding checks for docs/assets/pipeline.svg. GPU-free."""

from __future__ import annotations

import re
import xml.etree.ElementTree as ET

from airlean.paths import REPO

SVG_PATH = REPO / "docs" / "assets" / "pipeline.svg"
ARCH_DOC = REPO / "docs" / "architecture.md"
ALLOWED_XMLNS = {
    "http://www.w3.org/2000/svg",
    "http://www.w3.org/1999/xlink",
}
URL_RE = re.compile(r"https?://[^\s\"'<>)]+", re.IGNORECASE)
LOCAL_PATH_RE = re.compile(r"(?:/Users/|/home/|[A-Za-z]:\\)")


def _local_name(tag: str) -> str:
    return tag.rsplit("}", 1)[-1].lower()


def test_pipeline_svg_is_valid_offline_svg():
    assert SVG_PATH.is_file(), f"Missing architecture diagram: {SVG_PATH}"
    raw = SVG_PATH.read_text(encoding="utf-8")

    root = ET.fromstring(raw)
    assert _local_name(root.tag) == "svg"

    view_box = root.attrib.get("viewBox", "").strip()
    assert view_box, "SVG must declare an explicit viewBox"
    parts = [float(p) for p in view_box.split()]
    assert len(parts) == 4 and parts[2] > 0 and parts[3] > 0

    for elem in root.iter():
        tag = _local_name(elem.tag)
        assert tag != "script", "SVG must not contain <script> elements"
        assert tag not in {"image", "link", "foreignobject"}, f"Disallowed embedded element <{tag}>"
        for attr, val in elem.attrib.items():
            attr_name = _local_name(attr)
            assert not attr_name.startswith("on"), f"Disallowed event handler attribute {attr}"
            if attr_name in {"href", "src"}:
                assert not URL_RE.search(val), f"External asset reference in {attr}={val!r}"

    assert "@import" not in raw.lower(), "SVG must not use CSS @import"

    urls = [u for u in URL_RE.findall(raw) if u not in ALLOWED_XMLNS]
    assert urls == [], f"Unexpected external URLs in offline SVG: {urls}"
    assert not LOCAL_PATH_RE.search(raw), "SVG must not contain machine-local paths"


def test_pipeline_svg_contains_key_architecture_labels():
    root = ET.fromstring(SVG_PATH.read_text(encoding="utf-8"))
    text_blob = " ".join(part.strip() for part in root.itertext() if part and part.strip())

    required_labels = [
        "Python",
        "Lean 4",
        "LRAT",
        "verdictcheck",
        "airlean-check",
        "proveCheck",
        "leaneval",
        "monitorcheck",
        "symbcheck",
        "hazardcheck",
        "apicheck",
        "fuzzcheck",
        "overflowcheck",
        "interpose.m",
        "SpecBuilder",
        "lint_report",
        "airlean verify",
        "CONFIRMED",
        "DEFINITE",
        "SUSPECT",
    ]
    missing = [label for label in required_labels if label not in text_blob]
    assert missing == [], f"Missing architecture labels in pipeline.svg: {missing}"


def test_architecture_doc_embeds_pipeline_svg():
    doc_text = ARCH_DOC.read_text(encoding="utf-8")
    rel_target = "assets/pipeline.svg"
    assert f"({rel_target})" in doc_text, "docs/architecture.md must embed assets/pipeline.svg"
    resolved = (ARCH_DOC.parent / rel_target).resolve()
    assert resolved == SVG_PATH.resolve()
    assert resolved.is_file()
