"""Tests for single-file HTML and Markdown reports (`airlean.htmlreport` / `airlean report`)."""
from __future__ import annotations

import re
from pathlib import Path

import pytest

from airlean import cli
from airlean.report.html import html_report, markdown_report


@pytest.mark.toolchain
def test_html_and_markdown_from_real_kernel_json(tmp_path: Path):
    """Generate a real findings JSON via `airlean kernel --json`, then render HTML & Markdown."""
    ex = Path(__file__).resolve().parents[2] / "examples" / "shader_project"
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

    # Single-file HTML with zero external assets (no external href/src URLs or external scripts)
    assert html_text.startswith("<!DOCTYPE html>")
    assert not re.search(r'(?:src|href)\s*=\s*["\']https?://', html_text, re.I)
    assert not re.search(r"<script[^>]+src=", html_text, re.I)
    # Includes offline filter toolbar, deep-link anchor, finding, AIR excerpt, and coverage block
    assert 'id="filter-search"' in html_text
    assert 'id="filter-kind"' in html_text
    assert 'id="finding-' in html_text
    assert "oob-read" in html_text
    assert "stencil_1d" in html_text
    assert "AIR line" in html_text
    assert "Coverage" in html_text and "Launches recorded" in html_text

    # Markdown includes summary TOC with anchor, finding, AIR excerpt, and coverage
    assert "# AIRLean Report" in md_text
    assert "## Summary" in md_text
    assert '<a id="finding-' in md_text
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


def test_k2_offline_filters_anchors_siblings_and_full_coverage():
    doc = {
        "schema": "airlean-findings",
        "schema_version": 1,
        "airlean_version": "0.1.0",
        "environment": {"python": "3.12", "macos": "27.2", "macos_build": "26B123", "gpu": "Apple M4 Pro"},
        "cwd": ".",
        "exit_code": 1,
        "notes": [],
        "stats": {},
        "coverage": {
            "launches": 12,
            "full": 5,
            "sampled": [["matmul_f16", 1, 0, 2, 16]],
            "time_limited": [["attn_long", 1, 1, 1, 8]],
            "generated_inputs": 2,
            "represented": 1,
            "from_cache": 1,
            "apple_replayed": 1,
            "apple_not_replayed": {"no-air": 1},
            "replay_failed": {"timeout": 1},
            "not_analysed": {
                "Apple code": 2,
                "buffer too large": 1,
                "filtered": 1,
            },
            "inter_dispatch": "checked",
            "gpu_validation": "on",
            "recording": ["truncated snapshot"],
            "recorder": ["buffer cap hit"],
        },
        "findings": [
            {
                "group": 1,
                "fingerprint": "aaaa1111bbbb2222",
                "cwe": "CWE-787",
                "kind": "oob-write",
                "tier": "confirmed",
                "kernel": "gemm_write",
                "message": "write past buffer end",
                "line": 20,
                "src": "gemm.metal:10",
                "details": {},
            },
            {
                "group": 2,
                "fingerprint": "cccc3333dddd4444",
                "cwe": "CWE-362",
                "kind": "race",
                "tier": "suspect",
                "kernel": "sort_f32",
                "message": "same-simdgroup conflict",
                "line": 30,
                "src": "sort.metal:15",
                "details": {},
            },
            {
                "group": 2,
                "fingerprint": "eeee5555ffff6666",
                "cwe": "CWE-362",
                "kind": "race",
                "tier": "suspect",
                "kernel": "sort_f16",
                "message": "sibling instantiation conflict",
                "line": 31,
                "src": "sort.metal:15",
                "details": {},
            },
        ],
        "not_analysed": [
            {"kernel": "big_gemm", "reason": "buffer too large"},
        ],
    }

    h = html_report(doc)
    # Zero external network URLs
    assert not re.search(r'(?:src|href)\s*=\s*["\'](?:https?:)?//', h, re.I)
    assert not re.search(r"<script[^>]+src=", h, re.I)
    # Filter controls & data attributes
    assert 'id="filter-search"' in h
    assert 'id="filter-kind"' in h
    assert '<option value="oob-write">oob-write</option>' in h
    assert '<option value="race">race</option>' in h
    assert 'id="finding-aaaa1111bbbb2222"' in h
    assert 'href="#finding-aaaa1111bbbb2222"' in h
    assert 'data-tier="suspect" data-kind="race"' in h
    # Collapsed siblings for group 2
    assert '<details class="siblings"><summary>1 other grouped finding</summary>' in h
    assert "sort_f16" in h and "eeee5555ffff6666" in h
    # Full coverage categories + actionable hints
    assert "--symbolic attempts all-threads checking" in h
    assert "--sem-time-limit S" in h
    assert "AIRLEAN_RECORD_MAX_BYTES" in h
    assert "MTLREC_DEDUPE_N=0" in h
    assert "--no-cache analyses again" in h
    assert "--apple-air evaluates it" in h
    assert "not replayed: no-air 1" in h
    assert "truncated snapshot" in h
    assert "buffer cap hit" in h
    assert "big_gemm" in h

    m = markdown_report(doc)
    assert "## Summary" in m
    assert "[`oob-write` in `gemm_write`](#finding-aaaa1111bbbb2222)" in m
    assert '<a id="finding-cccc3333dddd4444"></a>' in m
    assert "<summary>1 other grouped finding</summary>" in m
    assert "sort_f16" in m and "eeee5555ffff6666" in m
    assert "--symbolic attempts all-threads checking" in m
    assert "--apple-air evaluates it" in m
    assert "Unanalysed launches" in m and "big_gemm" in m


def test_source_excerpt_containment_and_pack_redaction(tmp_path):
    """_source_excerpt refuses paths outside cwd; pack --redact-weights redacts sidecars with `len`
    and `airlean:at ` marks."""
    from airlean.record import pack
    from airlean.report import html as htmlreport

    secret = tmp_path / "secret.txt"
    secret.write_text("TOP_SECRET_LINE\n")
    work = tmp_path / "work"
    work.mkdir()
    ok_src = work / "k.metal"
    ok_src.write_text("kernel void k() {}\n")

    assert htmlreport._source_excerpt(f"{secret}:1", str(work)) is None
    assert htmlreport._source_excerpt("../secret.txt:1", str(work)) is None
    assert htmlreport._source_excerpt("k.metal:1", str(work)) == [(1, "kernel void k() {}", True)]

    # pack._redact_mark_label handles space-delimited `airlean:at ` marks
    fake_home = "/Us" + "ers/alice"
    lbl = 'airlean:at {"at":"' + fake_home + '/proj/train.py:42","op":"sum"}'
    red = pack._redact_mark_label(lbl)
    assert fake_home not in red and "train.py:42" in red

    # pack_recording --redact-weights redacts sidecar entries using `len`
    rec = tmp_path / "r.jsonl"
    rec.write_text('{"seq":0,"kernel":"k","buffers":[]}\n')
    (tmp_path / "r.jsonl.gpu.jsonl").write_text(
        '{"seq":0,"len":131072,"data_b64":"AAAA","data_valid":true}\n'
    )
    out_tgz = tmp_path / "r.pack.tar.gz"
    pack.pack_recording(rec, out_tgz, redact_weights=True, weight_min_bytes=65536)
    import tarfile
    with tarfile.open(out_tgz, "r:gz") as tf:
        gpu_txt = tf.extractfile("recording.jsonl.gpu.jsonl").read().decode()
    assert "data_b64" not in gpu_txt and '"data_valid":false' in gpu_txt

