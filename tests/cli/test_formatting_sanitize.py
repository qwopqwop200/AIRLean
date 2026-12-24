"""Tests for terminal anti-spoofing sanitization, prove.py fail-closed badges, and process-group timeout kill."""
from __future__ import annotations

import os
import stat
import sys
import time
from pathlib import Path

import pytest

from airlean.analyze import Analysis
from airlean.checks import opt as opt_mod
from airlean.checks import prove as prove_mod
from airlean.cli import formatting
from airlean.dispatch import DEFINITE, Finding
from airlean.errors import ToolError
from airlean.lean import exe as leanexe


def test_sanitize_inline_passes_plain_ascii_and_unicode_unchanged():
    plain = "[DEFINITE] oob-read in vec_add (AIR line 12): read of 4 bytes at offset 64 [seq 1, id abcd]"
    assert formatting.sanitize_inline(plain) is plain
    uni = "kernel α → β ≤ 100 — ok"
    assert formatting.sanitize_inline(uni) is uni


def test_sanitize_inline_escapes_ansi_control_bidi_and_tags():
    # ANSI CSI / OSC
    s = "\x1b[31m[OK] SPOOFED\x1b[0m\x1b]0;pwn\x07"
    out = formatting.sanitize_inline(s)
    assert "\x1b" not in out and "\x07" not in out
    assert "\\x1b[31m" in out and "\\x07" in out

    # C0 (CR, LF, TAB, NUL) + DEL + C1
    ctrl = "a\rb\nc\td\x00e\x7ff\x80g\x9bh"
    out_ctrl = formatting.sanitize_inline(ctrl)
    assert out_ctrl == r"a\rb\nc\td\x00e\x7ff\x80g\x9bh"

    # Unicode bidi overrides and marks
    bidi = "ok\u202eSPOOF\u202c\u2066LRI\u2069\u200e\u200f\u061c"
    out_bidi = formatting.sanitize_inline(bidi)
    for cp in (0x202E, 0x202C, 0x2066, 0x2069, 0x200E, 0x200F, 0x061C):
        assert chr(cp) not in out_bidi
        assert f"\\u{cp:04x}" in out_bidi

    # Unicode tag characters (U+E0000..U+E007F)
    tags = "clean\U000e0001\U000e0041\U000e007f"
    out_tags = formatting.sanitize_inline(tags)
    assert "\U000e0001" not in out_tags
    assert "\\U000e0001" in out_tags and "\\U000e007f" in out_tags


def test_sanitize_block_confines_multiline_and_neutralizes_cr_spoof():
    assert formatting.sanitize_block("") == ""
    raw = "first line\r\nsecond\r[OK] fake\n\x1b[2Jthird\u202e"
    block = formatting.sanitize_block(raw, gutter="  | ")
    lines = block.split("\n")
    assert lines == [
        "  | first line",
        r"  | second\r[OK] fake",
        r"  | \x1b[2Jthird\u202e",
    ]


def test_format_finding_and_clip_sanitize_human_text_while_json_stays_raw():
    evil_kernel = "vec\x1b[32m_add\r[OK] clean\u202e"
    evil_msg = "bad\x1b[31m msg\n[OK] spoofed"
    f = Finding("oob-read", DEFINITE, evil_kernel, evil_msg, line=5)

    rendered = formatting.format_finding(f)
    assert "\x1b" not in rendered and "\r" not in rendered and "\n" not in rendered and "\u202e" not in rendered
    assert "\\x1b[32m" in rendered and "\\r" in rendered and "\\u202e" in rendered

    clipped = formatting.clip("err \x1b[31mred\x1b[0m\nsecond\rline")
    assert "\x1b" not in clipped and "\r" not in clipped
    assert "\\x1b[31m" in clipped and "\\r" in clipped
    assert "\n" in clipped  # real line breaks preserved in clip

    # Machine JSON document stays raw (untouched)
    res = Analysis(findings=[f], not_analysed=[(evil_kernel, "raw\x1b[31merr")])
    doc = formatting.findings_document(res, {}, 1)
    assert doc["findings"][0]["kernel"] == evil_kernel
    assert doc["findings"][0]["message"] == evil_msg
    assert doc["not_analysed"][0]["reason"] == "raw\x1b[31merr"


def test_prove_assurance_badge_and_sanitized_render():
    assert prove_mod.assurance_badge({"status": "proved", "vacuous": False}) == "[OK]"
    assert prove_mod.assurance_badge({"status": "proved", "vacuous": True}) == "[WARN]"
    assert prove_mod.assurance_badge({"status": "proved", "vacuous": "unknown"}) == "[WARN]"
    assert prove_mod.assurance_badge({"status": "proved", "weak_spec_warning": "too weak"}) == "[WARN]"
    assert prove_mod.assurance_badge({"status": "proved", "equiv_tier": "ideal-real"}) == "[SCOPED]"
    assert prove_mod.assurance_badge({"status": "unknown"}) == "[SCOPED]"
    assert prove_mod.assurance_badge({"status": "partial"}) == "[SCOPED]"
    assert prove_mod.assurance_badge({"status": "refuted"}) == "[FAIL]"
    assert prove_mod.assurance_badge({"status": "error"}) == "[FAIL]"
    assert prove_mod.assurance_badge({"status": "unexpected"}) == "[FAIL]"

    r_ok = {"status": "proved", "kernel": "k\x1b[31m\r[FAIL]", "vacuous": False, "certificate": "dir/\u202eproof"}
    txt = prove_mod.render("a\x1b[1m.metal", "b.spec", r_ok)
    assert txt.startswith("[OK] PROVED: ")
    assert "\x1b" not in txt and "\r" not in txt and "\u202e" not in txt

    r_warn = {"status": "proved", "kernel": "k", "weak_spec_warning": "weak\x1b[31m spec"}
    txt_warn = prove_mod.render("a.metal", "b.spec", r_warn)
    assert txt_warn.startswith("[WARN] PROVED: ")
    assert "\\x1b[31m" in txt_warn


def test_opt_format_report_sanitizes_untrusted_text_and_shows_badge():
    res = opt_mod.OptVerifyResult(
        verdict="reject",
        accepted=False,
        exit_code=1,
        assurance_badge="[FAIL]",
        tainted=True,
        disclosed_gaps=["fast-math", "mode:fast"],
        assumptions=["A-LLVM14"],
        reasons=["compile_failed"],
        feedback=["Compilation failed: err\x1b[31m\nline2\r[OK] spoofed"],
        kernel="k\x1b[32m_bad\u202e",
        mode="fast",
        equiv_tier="bounded-error",
        error_bound={"bound": 0.001, "max_abs": 0.001, "max_rel": 0.01, "bound_exact": "1/1000", "proved": False},
    )
    txt = opt_mod.format_report(res)
    assert txt.startswith("[FAIL] airlean verify-opt: REJECT ")
    assert "tainted: true" in txt
    assert "disclosed gaps: fast-math, mode:fast" in txt
    assert "error bound (unproved): max_abs=0.001 (exact=1/1000)" in txt
    assert "\x1b" not in txt and "\r" not in txt and "\u202e" not in txt
    assert "    | line2\\r[OK] spoofed" in txt

    # Raw JSON dict stays unsanitized
    doc = res.to_dict()
    assert doc["kernel"] == "k\x1b[32m_bad\u202e"
    assert doc["assurance_badge"] == "[FAIL]"


def test_prove_timeout_kills_process_group_including_grandchild(monkeypatch, tmp_path: Path):
    """On proveCheck timeout, `os.killpg` must terminate both proveCheck and its child solver."""
    pid_file = tmp_path / "child.pid"
    fake_exe = tmp_path / "fake_proveCheck.py"
    fake_exe.write_text(
        f"#!{sys.executable}\n"
        "import subprocess, sys, time\n"
        "from pathlib import Path\n"
        "child = subprocess.Popen([sys.executable, '-c', 'import time; time.sleep(60)'])\n"
        f"Path({str(pid_file)!r}).write_text(str(child.pid))\n"
        "time.sleep(60)\n"
    )
    fake_exe.chmod(fake_exe.stat().st_mode | stat.S_IXUSR)

    src_ll = tmp_path / "k.ll"
    src_ll.write_text("; dummy ll\n")
    spec = tmp_path / "k.spec"
    spec.write_text("kernel k\ngrid 1\nthreadgroup 1\n")

    monkeypatch.setattr(prove_mod, "require", lambda: str(fake_exe))
    monkeypatch.setattr(leanexe, "cadical", lambda: "cadical")

    # Shrink wall timeout to 1s by wrapping Popen.communicate timeout cleanly via a short-timeout shim
    orig_popen = prove_mod.subprocess.Popen

    class _ShortTimeoutPopen(orig_popen):
        def communicate(self, input=None, timeout=None):  # noqa: A002
            if timeout is not None and timeout > 1.5:
                # Wait briefly so fake_proveCheck spawns and records child.pid before timeout fires
                deadline = time.monotonic() + 3.0
                while not pid_file.exists() and time.monotonic() < deadline:
                    time.sleep(0.05)
                timeout = 0.2
            return super().communicate(input=input, timeout=timeout)

    monkeypatch.setattr(prove_mod.subprocess, "Popen", _ShortTimeoutPopen)

    with pytest.raises(ToolError, match="proveCheck timed out"):
        prove_mod.prove(src_ll, spec, timeout=1, use_cache=False)

    assert pid_file.exists(), "grandchild process was never spawned"
    child_pid = int(pid_file.read_text().strip())

    # Wait briefly for kernel to finalize SIGKILL delivery to process group
    alive = True
    for _ in range(40):
        try:
            os.kill(child_pid, 0)
        except ProcessLookupError:
            alive = False
            break
        time.sleep(0.05)
    assert not alive, f"grandchild process {child_pid} survived proveCheck timeout!"
