"""Unit and CLI tests for the Xcode Issue Navigator output format (`--format xcode`). GPU-free."""
from __future__ import annotations

import json
import os
import re
from pathlib import Path

from forged import allow_forged, fault

from airlean import analyze, cli
from airlean.dispatch import CONFIRMED, DEFINITE, SUSPECT, Dispatch, Finding
from airlean.errors import FINDINGS, OK
from airlean.report import output

_XCODE_LINE_RE = re.compile(
    r"^(?P<path>[^:\n]+):(?P<line>\d+):(?P<col>\d+): (?P<sev>error|warning): "
    r"\[AIRLean (?P<tier>[A-Z]+) (?P<kind>[^\]]+)\] (?P<msg>.+)$"
)


def _doc(findings: list[dict], *, notes: list[str] | None = None, cwd: str | None = None) -> dict:
    d: dict = {
        "schema": "airlean-findings",
        "schema_version": 1,
        "airlean_version": "0.0.0-test",
        "environment": {
            "python": "3.12.0",
            "macos": "15.0",
            "macos_build": "24A000",
            "machine": "arm64",
            "gpu": "Apple M4 Pro",
            "metal_compiler": None,
            "xcode": None,
            "airlean_commit": None,
            "libraries": [],
            "recorded": [],
        },
        "cwd": cwd if cwd is not None else os.getcwd(),
        "exit_code": 1 if any(f.get("tier") in (CONFIRMED, DEFINITE) for f in findings) else 0,
        "notes": list(notes or ()),
        "stats": {},
        "coverage": {
            "launches": 1,
            "full": 1,
            "sampled": [],
            "time_limited": [],
            "generated_inputs": 0,
            "represented": 0,
            "not_analysed": {},
            "inter_dispatch": "checked",
            "gpu_validation": "not run",
            "recording": [],
            "recorder": [],
            "recorder_counts": {},
        },
        "findings": findings,
        "not_analysed": [],
    }
    return d


def _finding(
    *,
    tier: str = DEFINITE,
    kind: str = "oob-read",
    kernel: str = "diff",
    message: str = "read past buffer end",
    src: str = "shaders/diff.metal:14",
    line: int = 21,
    thread=None,
    other_thread=None,
    address: str | None = None,
    details: dict | None = None,
    group: int = 1,
) -> dict:
    return {
        "kind": kind,
        "tier": tier,
        "kernel": kernel,
        "message": message,
        "line": line,
        "src": src,
        "thread": thread,
        "other_thread": other_thread,
        "address": address,
        "dispatch_origin": "",
        "details": details or {},
        "group": group,
    }


def test_xcode_in_formats_and_render():
    assert "xcode" in output.FORMATS
    doc = _doc([_finding(src="/abs/proj/k.metal:10:4")], cwd="/abs/proj")
    assert output.render("xcode", doc) == output.xcode(doc)


def test_xcode_severity_mapping_and_tags():
    doc = _doc(
        [
            _finding(tier=DEFINITE, kind="oob-read", kernel="k1", message="oob read", src="/p/a.metal:12"),
            _finding(tier=CONFIRMED, kind="oob-write", kernel="k2", message="oob write", src="/p/b.metal:25:7"),
            _finding(tier=SUSPECT, kind="race", kernel="k3", message="possible race", src="/p/c.metal:30"),
        ],
        cwd="/p",
    )
    lines = output.xcode(doc).splitlines()
    assert len(lines) == 3

    parsed = [_XCODE_LINE_RE.fullmatch(ln) for ln in lines]
    assert all(m is not None for m in parsed)

    m0, m1, m2 = parsed
    assert (m0["path"], m0["line"], m0["col"], m0["sev"], m0["tier"], m0["kind"]) == (
        "/p/a.metal", "12", "1", "error", "DEFINITE", "oob-read"
    )
    assert (m1["path"], m1["line"], m1["col"], m1["sev"], m1["tier"], m1["kind"]) == (
        "/p/b.metal", "25", "7", "error", "CONFIRMED", "oob-write"
    )
    assert (m2["path"], m2["line"], m2["col"], m2["sev"], m2["tier"], m2["kind"]) == (
        "/p/c.metal", "30", "1", "warning", "SUSPECT", "race"
    )


def test_xcode_path_resolution_and_column_defaults(tmp_path: Path):
    proj = tmp_path / "repo"
    proj.mkdir()
    doc = _doc(
        [
            _finding(src="shaders/rel.metal:42", kernel="k_rel"),
            _finding(src="shaders/rel_col.metal:42:9", kernel="k_col"),
            _finding(src="/opt/already_abs/k.metal:7", kernel="k_abs"),
            _finding(src="shaders/zero.metal:0:0", kernel="k_zero"),
        ],
        cwd=str(proj),
    )
    lines = output.xcode(doc).splitlines()
    assert len(lines) == 4
    assert lines[0].startswith(f"{proj}/shaders/rel.metal:42:1: error: [AIRLean DEFINITE oob-read]")
    assert lines[1].startswith(f"{proj}/shaders/rel_col.metal:42:9: error: [AIRLean DEFINITE oob-read]")
    assert lines[2].startswith("/opt/already_abs/k.metal:7:1: error: [AIRLean DEFINITE oob-read]")
    assert lines[3].startswith(f"{proj}/shaders/zero.metal:1:1: error: [AIRLean DEFINITE oob-read]")

    # Explicit cwd argument overrides doc["cwd"]
    other = tmp_path / "other"
    other.mkdir()
    override_lines = output.xcode(doc, cwd=other).splitlines()
    assert override_lines[0].startswith(f"{other}/shaders/rel.metal:42:1:")
    assert override_lines[2].startswith("/opt/already_abs/k.metal:7:1:")


def test_xcode_missing_src_never_drops_findings():
    doc = _doc(
        [
            _finding(tier=DEFINITE, kind="oob-read", kernel="softmax", src="", line=17, message="past end"),
            _finding(tier=CONFIRMED, kind="race", kernel="ns::kern", src="", line=0, message="nondeterministic"),
            _finding(tier=DEFINITE, kind="uninit-read", kernel="", src="", line=0, message="uninitialized"),
            _finding(
                tier=DEFINITE,
                kind="oob-write",
                kernel="from_rec",
                src="line 12 of the recorded source",
                line=33,
                message="write past end",
            ),
        ],
        cwd="/repo",
    )
    lines = output.xcode(doc).splitlines()
    assert len(lines) == 4
    for ln in lines:
        assert _XCODE_LINE_RE.fullmatch(ln) is not None, ln
    assert lines[0].startswith("<softmax>:1:1: error: [AIRLean DEFINITE oob-read]")
    assert "AIR line 17" in lines[0]
    assert lines[1].startswith("<ns__kern>:1:1: error: [AIRLean CONFIRMED race]")
    assert lines[2].startswith("<airlean>:1:1: error: [AIRLean DEFINITE uninit-read]")
    assert lines[3].startswith("<from_rec>:1:1: error: [AIRLean DEFINITE oob-write]")
    assert "line 12 of the recorded source" in lines[3]


def test_xcode_multiline_messages_witness_context_suppressed_and_empty():
    # Empty findings & no notes -> empty string
    assert output.xcode({"findings": []}) == ""
    assert output.xcode(_doc([])) == ""

    # Multiline message flattened to strictly one line, with witness context; suppressed skipped
    doc = _doc(
        [
            _finding(
                tier=DEFINITE,
                kind="race",
                kernel="reverse64",
                src="/repo/race.metal:13",
                message="line one\n  line two\r\nline three",
                thread=[[0, 0, 0], [32, 0, 0]],
                other_thread=[[0, 0, 0], [31, 0, 0]],
                address="tg[0]+128",
            ),
            _finding(
                tier=DEFINITE,
                kind="oob-read",
                kernel="suppressed_k",
                src="/repo/s.metal:5",
                message="should be skipped",
                details={"suppressed": "known issue"},
            ),
        ],
        cwd="/repo",
    )
    raw = output.xcode(doc)
    lines = raw.splitlines()
    assert len(lines) == 1
    assert "\r" not in lines[0]
    assert lines[0].startswith("/repo/race.metal:13:1: error: [AIRLean DEFINITE race]")
    assert "in reverse64" in lines[0]
    assert "tg(0,0,0) tid(32,0,0) vs tg(0,0,0) tid(31,0,0)" in lines[0]
    assert "tg[0]+128" in lines[0]
    assert "line one line two line three" in lines[0]
    assert "suppressed_k" not in raw


def test_xcode_notes_emitted_as_warnings():
    doc = _doc([], notes=["the program exited with status 1\nsee stderr"])
    lines = output.xcode(doc).splitlines()
    assert lines == ["<airlean>:1:1: warning: [AIRLean NOTE] the program exited with status 1 see stderr"]


def test_cli_report_xcode_format_e2e(tmp_path: Path, capsys):
    proj = tmp_path / "app"
    proj.mkdir()
    doc = _doc(
        [
            _finding(
                tier=DEFINITE,
                kind="oob-read",
                kernel="diff",
                src="Shaders/diff.metal:8",
                message="read of 4 bytes at offset 16384",
                thread=[[15, 0, 0], [255, 0, 0]],
            ),
            _finding(
                tier=SUSPECT,
                kind="race",
                kernel="scan",
                src="Shaders/scan.metal:20:5",
                message="potential race",
            ),
        ],
        cwd=str(proj),
    )
    fjson = tmp_path / "findings.json"
    fjson.write_text(json.dumps(doc), encoding="utf-8")

    # stdout mode
    assert cli.main(["report", str(fjson), "--format", "xcode"]) == OK
    out = capsys.readouterr().out.splitlines()
    assert len(out) == 2
    assert out[0].startswith(f"{proj}/Shaders/diff.metal:8:1: error: [AIRLean DEFINITE oob-read]")
    assert out[1].startswith(f"{proj}/Shaders/scan.metal:20:5: warning: [AIRLean SUSPECT race]")

    # file mode (`--format xcode:FILE`)
    diag_file = tmp_path / "out" / "xcode.diag"
    assert cli.main(["report", str(fjson), "--format", f"xcode:{diag_file}"]) == OK
    assert diag_file.read_text(encoding="utf-8").splitlines() == out


def test_cli_analyze_and_kernel_accept_xcode_format(monkeypatch, tmp_path: Path, capsys):
    monkeypatch.chdir(tmp_path)

    # Verify parser accepts --format xcode on analyze, check, kernel, report
    parser = cli.build_parser()
    for argv in (
        ["analyze", "r.jsonl", "--format", "xcode"],
        ["analyze", "r.jsonl", "--format", "xcode:out.txt"],
        ["check", "--format", "xcode", "-c", "pass"],
        ["kernel", "a.metal", "--kernel", "k", "--grid", "1", "--threadgroup", "1", "--format", "xcode"],
        ["report", "f.json", "--format", "xcode"],
    ):
        ns = parser.parse_args(argv)
        assert ns.format and ns.format[0][0] == "xcode"

    # End-to-end `airlean analyze --format xcode` dispatch with stubbed pipeline
    rec = tmp_path / "r.jsonl"
    rec.write_text("", encoding="utf-8")
    d = Dispatch(kernel="diff", library_path=str(tmp_path / "default.metallib"))
    f_def = fault("oob-read", DEFINITE, "diff", "read past end", line=11, src=f"{tmp_path}/diff.metal:8",
                  thread=((15, 0, 0), (255, 0, 0)), witness=d.key())
    f_sus = Finding("race", SUSPECT, "diff", "possible race", line=15, src=f"{tmp_path}/diff.metal:12",
                    witness=d.key())

    monkeypatch.setattr(cli, "load_jsonl", lambda path: [d])
    monkeypatch.setattr(
        analyze,
        "analyze_dispatches",
        lambda ds, **kw: analyze.Analysis(
            findings=[f_def, f_sus],
            coverage=analyze.Coverage(launches=1, full=1),
        ),
    )
    allow_forged(monkeypatch)

    code = cli.main(["analyze", str(rec), "--no-hazard", "--no-gpu", "--format", "xcode"])
    captured = capsys.readouterr()
    assert code == FINDINGS
    lines = captured.out.splitlines()
    assert len(lines) == 2
    assert lines[0].startswith(f"{tmp_path}/diff.metal:8:1: error: [AIRLean DEFINITE oob-read]")
    assert lines[1].startswith(f"{tmp_path}/diff.metal:12:1: warning: [AIRLean SUSPECT race]")
