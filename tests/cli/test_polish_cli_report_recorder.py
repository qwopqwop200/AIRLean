"""Regression tests for Batch 3 polish fixes (CLI, reporting, tools, recorder)."""
from __future__ import annotations

import json
import plistlib
from pathlib import Path

import pytest

from airlean import cli
from airlean.cli import parser as cli_parser
from airlean.errors import FINDINGS, OK, USAGE
from airlean.record import recorder
from airlean.report import diagnostics, diff, html, osv, output
from airlean.tools import report_fp


def test_fish_completion_emits_nested_subcommands_as_args_and_top_opts():
    fish = cli_parser.generate_completion("fish")
    assert 'complete -c airlean -n "not __fish_seen_subcommand_from $__airlean_cmds" -l "config"' in fish
    assert 'complete -c airlean -n "__fish_seen_subcommand_from rec; and not __fish_seen_subcommand_from info pack rotate unpack validate" -a "pack"' in fish
    assert 'complete -c airlean -n "__fish_seen_subcommand_from osv; and not __fish_seen_subcommand_from check export" -a "check"' in fish
    assert '-n "__fish_seen_subcommand_from rec" -l "pack"' not in fish
    assert '-n "__fish_seen_subcommand_from osv" -l "check"' not in fish


def test_typos_skips_config_value_before_subcommand():
    p = cli_parser.build_parser()
    ns = cli_parser._typos(p, ["--config", "custom.toml", "analyze", "r.jsonl"])
    assert ns.sub == "analyze"
    assert ns.input == "r.jsonl"


def test_numeric_validators_and_max_baseline_age_zero():
    p = cli_parser.build_parser()
    ns = cli_parser._typos(p, ["diff", "a.json", "b.json", "--max-baseline-age", "0"])
    assert ns.max_baseline_age == 0
    ns_s = cli_parser._typos(p, ["stream", "dir", "--settle", "0"])
    assert ns_s.settle == 0.0
    for bad in (
        ["diff", "a.json", "b.json", "--max-baseline-age", "-1"],
        ["stream", "dir", "--max-pending", "0"],
        ["stream", "dir", "--settle", "-0.1"],
        ["verify", "c.json", "--max-steps", "0"],
        ["prove", "k.metal", "s.spec", "--timeout", "0"],
    ):
        with pytest.raises(SystemExit) as exc:
            p.parse_args(bad)
        assert exc.value.code == 2


def test_perf_json_rejected_without_diff(tmp_path: Path):
    rec = tmp_path / "r.jsonl"
    rec.write_text("", encoding="utf-8")
    assert cli.main(["perf", str(rec), "--json"]) == USAGE


def test_rec_rotate_unlinks_ctl_when_signal_fails(tmp_path: Path):
    base = tmp_path / "srv.jsonl"
    rc = cli.main(["rec", "rotate", "99999999", "--recording", str(base), "--to", str(tmp_path / "next.jsonl")])
    assert rc == USAGE
    assert not Path(f"{base}.rotate-target").exists()


def test_stream_forwards_budget(tmp_path: Path, monkeypatch):
    seen = {}

    def _fake_stream(directory, **kw):
        seen["opts"] = kw["options"]

        class _Res:
            segments_analysed = 0
            segments_dropped = 0
            findings = []
            status = cli.RunStatus()

            def to_dict(self, fail_on=None):
                return {"segments_analysed": 0, "segments_dropped": 0, "findings": []}

        return _Res()

    monkeypatch.setattr("airlean.record.stream.analyze_stream", _fake_stream)
    assert cli.main(["stream", str(tmp_path), "--once", "--budget", "45s"]) == OK
    assert seen["opts"].budget == 45.0


def test_kernel_batch_usage_precedes_findings(tmp_path: Path, monkeypatch):
    batch = tmp_path / "specs.jsonl"
    batch.write_text('{"kernel":"a"}\n{"kernel":"b"}\n', encoding="utf-8")
    monkeypatch.setattr(
        "airlean.checks.kernel.check_batch",
        lambda specs, **kw: [
            {"index": 0, "kernel": "a", "exit_code": FINDINGS, "ok": False, "findings": []},
            {"index": 1, "kernel": "b", "exit_code": USAGE, "ok": False, "findings": []},
        ],
    )
    assert cli.main(["kernel", "--batch", str(batch), "--no-gpu"]) == USAGE


def test_bundle_executable_rejects_traversal_and_absolute(tmp_path: Path):
    app = tmp_path / "Evil.app"
    (app / "Contents" / "MacOS").mkdir(parents=True)
    for bad in ("/bin/sh", "../../outside"):
        (app / "Contents" / "Info.plist").write_bytes(plistlib.dumps({"CFBundleExecutable": bad}))
        with pytest.raises(recorder.RecorderError):
            recorder._resolve_bundle_executable(str(app))


def test_markdown_and_timeline_sanitization():
    doc = {
        "schema": "airlean-findings",
        "schema_version": 1,
        "airlean_version": "1.0.0",
        "exit_code": 1,
        "findings": [
            {
                "tier": "definite",
                "kind": "oob-read",
                "kernel": "k|pipe\nline",
                "src": "",
                "line": 10,
                "message": "m",
                "fingerprint": 'bad"id>x',
                "details": {"seq": 2},
            },
            {
                "tier": "definite",
                "kind": "oob-read",
                "kernel": "k0",
                "src": "",
                "line": 11,
                "message": "m",
                "fingerprint": "fp0",
                "details": {"seq": 0},
            },
            {
                "tier": "definite",
                "kind": "oob-read",
                "kernel": "k_no_seq",
                "src": "",
                "line": 12,
                "message": "m",
                "fingerprint": "fp2",
                "details": {},
            },
        ],
        "coverage": {"launches": 3, "full": 3, "gpu_validation": "on", "not_analysed": {}},
    }
    md = html.markdown_report(doc)
    assert '<a id="bad"id>x">' not in md
    assert "k\\|pipe line" in md
    svg = html.render_timeline_svg(doc)
    assert "k_no_seq" in svg


def test_sarif_real_coverage_fields_and_osv_pr_links():
    s = output._sarif_coverage_summary({
        "launches": 10,
        "full": 7,
        "gpu_validation": "on",
        "not_analysed": {"no AIR": 3},
        "recording": ["gap1"],
        "generated_inputs": 2,
    })
    assert "not analysed (no AIR: 3)" in s
    assert "recording gaps: 1" in s
    assert "generated inputs: 2" in s

    refs = osv._references("ml-explore/mlx#4962 (PR #4965)")
    urls = {r["url"] for r in refs}
    assert "https://github.com/ml-explore/mlx/issues/4962" in urls
    assert "https://github.com/ml-explore/mlx/pull/4965" in urls
    refs_pr = osv._references("ml-explore/mlx PR #5079")
    assert any(r["url"] == "https://github.com/ml-explore/mlx/pull/5079" for r in refs_pr)

    with pytest.raises(ValueError, match="OSV ID collision"):
        osv.to_osv_records([
            {"id": "A_1", "lib": "mlx", "title": "t1", "upstream": "", "kernels": [], "kinds": [], "fixed": []},
            {"id": "A-1", "lib": "torch", "title": "t2", "upstream": "", "kernels": [], "kinds": [], "fixed": []},
        ])


def test_diagnostics_handles_null_pid_and_streams_events(tmp_path: Path):
    rec = tmp_path / "r.jsonl"
    rec.write_text("", encoding="utf-8")
    evp = tmp_path / "r.jsonl.events.jsonl"
    rows = [{"ev": "dispatch", "pid": None, "cb": 1, "kernel": "k"}]
    evp.write_text("\n".join(json.dumps(r) for r in rows) + "\n", encoding="utf-8")
    assert diagnostics.diagnose_recording(rec) == []


def test_diff_md_escapes_cr_and_warnings():
    assert diff._md_esc("a\rb\nc|d") == "a b c\\|d"


def test_report_fp_suppression_snippet_escapes_toml():
    s = report_fp.suppression_snippet({"kernel": 'k"quote', "expect": [["validation", "oob-read", ""]]})
    assert 'kind = "oob-read"' in s
    assert 'kernel = "^k\\"quote$"' in s
    s_nokind = report_fp.suppression_snippet({"kernel": "plain"})
    assert 'kind = "TODO"' in s_nokind
