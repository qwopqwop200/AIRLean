"""Tests for single-file HTML and Markdown reports (`airlean.htmlreport` / `airlean report`)."""
from __future__ import annotations

import json
import re
from pathlib import Path

from airlean import cli
from airlean.htmlreport import html_report, markdown_report


def test_html_and_markdown_from_real_kernel_json(tmp_path: Path):
    """Generate a real findings JSON via `airlean kernel --json`, then render HTML & Markdown."""
    ex = Path(__file__).resolve().parents[1] / "examples" / "shader_project"
    findings_json = tmp_path / "findings.json"
    html_out = tmp_path / "report.html"
    md_out = tmp_path / "report.md"

    assert cli.main(["kernel", "--spec", str(ex / "launch_bug.json"), "--no-gpu", "--json", str(findings_json)]) == 1
    assert cli.main([
        "report", str(findings_json),
        "--format", f"html:{html_out}",
        "--format", f"markdown:{md_out}",
    ]) == 0

    html_text = html_out.read_text(encoding="utf-8")
    md_text = md_out.read_text(encoding="utf-8")

    # Single-file HTML with zero external assets (no external href/src URLs)
    assert html_text.startswith("<!DOCTYPE html>")
    assert not re.search(r'(?:src|href)\s*=\s*["\']https?://', html_text, re.I)
    assert "<script" not in html_text.lower()
    # Includes finding, AIR excerpt, and coverage block
    assert "oob-read" in html_text
    assert "stencil_1d" in html_text
    assert "AIR line" in html_text
    assert "Coverage" in html_text and "Launches recorded" in html_text

    # Markdown includes finding, AIR excerpt, and coverage
    assert "# AIRLean Report" in md_text
    assert "oob-read" in md_text
    assert "stencil_1d" in md_text
    assert "## Coverage" in md_text


def test_html_escapes_untrusted_strings_and_includes_source_excerpt(tmp_path: Path):
    src_file = tmp_path / "buggy.metal"
    src_file.write_text("line1\nline2\nb[i] = a[i + 1]; // <fault>\nline4\n", encoding="utf-8")
    doc = {
        "schema": "airlean-findings",
        "schema_version": 1,
        "airlean_version": "0.1.0",
        "environment": {"python": "3.12", "macos": "27.2", "macos_build": "26B123", "gpu": "Apple M4 Pro"},
        "cwd": str(tmp_path),
        "exit_code": 1,
        "notes": ["note <script>alert(1)</script>"],
        "stats": {},
        "coverage": {
            "launches": 1, "full": 1, "sampled": [], "time_limited": [],
            "generated_inputs": 0, "represented": 0, "not_analysed": {},
            "inter_dispatch": "ok", "gpu_validation": "off", "recording": [],
            "recorder": [], "recorder_counts": {},
        },
        "findings": [{
            "group": 1,
            "fingerprint": "0123456789abcdef",
            "cwe": "CWE-125",
            "kind": "oob-read",
            "tier": "definite",
            "kernel": "k_<img src=x>",
            "message": "read past <b>end</b>",
            "line": 12,
            "src": "buggy.metal:3",
            "thread": [[0, 0, 0], [3, 0, 0]],
            "other_thread": None,
            "address": "buffer(0) +16",
            "dispatch_origin": "test",
            "details": {"air_anchor": "@k: % = load float #0"},
        }],
        "not_analysed": [],
    }
    h = html_report(doc)
    assert "<script>alert(1)</script>" not in h
    assert "&lt;script&gt;alert(1)&lt;/script&gt;" in h
    assert "&lt;img src=x&gt;" in h
    assert 'class="fault-line"' in h
    assert "b[i] = a[i + 1]; // &lt;fault&gt;" in h
    assert "@k: % = load float #0" in h

    m = markdown_report(doc)
    assert ">    3 | b[i] = a[i + 1]; // <fault>" in m
    assert "@k: % = load float #0" in m
