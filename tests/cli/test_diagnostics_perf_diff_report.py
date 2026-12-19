"""Safe non-tiered operational diagnostics, factual `airlean perf diff`, and separate
non-tiered section in Markdown/HTML reports without changing tiers or exit codes."""
from __future__ import annotations

import json
import re

from airlean import cli
from airlean.dispatch import Dispatch
from airlean.report import diagnostics, perf
from airlean.report import html as htmlreport


def _write_dispatches(path, ds):
    path.write_text("".join(d.to_json() + "\n" for d in ds))
    return path


def _sample_findings_doc():
    return {
        "schema": "airlean-findings",
        "schema_version": 1,
        "airlean_version": "0.1.0b1",
        "exit_code": 0,
        "cwd": ".",
        "environment": {"gpu": "Apple M4 Pro", "macos": "27.2", "macos_build": "27B1", "python": "3.12"},
        "coverage": {
            "launches": 4, "full": 4, "generated_inputs": 0, "represented": 0,
            "inter_dispatch": "checked", "gpu_validation": "enabled", "not_analysed": {}, "recording": [],
        },
        "findings": [],
        "stats": {},
        "not_analysed": [],
        "notes": [],
    }


def test_operational_diagnostics_and_clean_twins(tmp_path, capsys):
    # 1. Zero-work dispatch
    z_rec = _write_dispatches(tmp_path / "zero.jsonl", [
        Dispatch(kernel="noop_k", grid=(0, 1, 1), threads_per_threadgroup=(32, 1, 1), seq=0, pid=1, command_buffer=1),
        Dispatch(kernel="ok_k", grid=(64, 1, 1), threads_per_threadgroup=(32, 1, 1), seq=1, pid=1, command_buffer=1),
    ])
    z_diags = diagnostics.diagnose_recording(z_rec)
    assert [d.channel for d in z_diags] == ["zero-work-dispatch"]
    assert all(d.to_dict()["tiered"] is False for d in z_diags)

    # 2. Threadgroup underutilization (40 threads/tg -> 8 active in tail SIMD group)
    u_rec = _write_dispatches(tmp_path / "under.jsonl", [
        Dispatch(kernel="odd_tg", grid=(400, 1, 1), threads_per_threadgroup=(40, 1, 1),
                 seq=i, pid=1, command_buffer=1)
        for i in range(5)
    ])
    u_diags = diagnostics.diagnose_recording(u_rec)
    assert [d.channel for d in u_diags] == ["threadgroup-underutilization"]

    # 3. Command buffer fragmentation (20 single-dispatch command buffers)
    f_rec = _write_dispatches(tmp_path / "frag.jsonl", [
        Dispatch(kernel="k", grid=(64, 1, 1), threads_per_threadgroup=(32, 1, 1),
                 seq=i, pid=1, command_buffer=i + 1)
        for i in range(20)
    ])
    f_diags = diagnostics.diagnose_recording(f_rec)
    assert [d.channel for d in f_diags] == ["command-buffer-fragmentation"]

    # Clean twin: 20 aligned dispatches in 2 command buffers -> 0 diagnostics
    clean_rec = _write_dispatches(tmp_path / "clean.jsonl", [
        Dispatch(kernel="k", grid=(128, 1, 1), threads_per_threadgroup=(64, 1, 1),
                 seq=i, pid=1, command_buffer=1 if i < 10 else 2)
        for i in range(20)
    ])
    assert diagnostics.diagnose_recording(clean_rec) == []

    # CLI diagnose always exits 0 even when diagnostics fire
    assert cli.main(["diagnose", str(f_rec), "--json"]) == 0
    payload = json.loads(capsys.readouterr().out)
    assert payload["tiered"] is False and len(payload["diagnostics"]) == 1


def test_perf_diff_factual_and_exit_zero(tmp_path, capsys):
    rec_a = tmp_path / "a.jsonl"
    rec_b = tmp_path / "b.jsonl"
    p_a = perf.write(
        rec_a,
        [
            perf.PerfNote("perf-time", "matmul", {"median_s": 1e-4, "min_s": 9e-5, "max_s": 1.1e-4,
                                                  "runs": 5, "launches": 10, "total_s": 1e-3}, "replay", seq=0),
            perf.PerfNote("perf-dead-write", "scratch", {"bytes": 4096}, "access", seq=1,
                          extra={"buffer": "B", "overwritten_by": "k2", "overwritten_by_seq": 2}),
        ],
        [],
        {"gpu": "Apple M4 Pro", "macos": "27.2", "macos_build": "27B1"},
    )
    p_b = perf.write(
        rec_b,
        [
            perf.PerfNote("perf-time", "matmul", {"median_s": 2e-4, "min_s": 1.9e-4, "max_s": 2.1e-4,
                                                  "runs": 5, "launches": 10, "total_s": 2e-3}, "replay", seq=0),
            perf.PerfNote("perf-time", "new_k", {"median_s": 5e-5, "min_s": 5e-5, "max_s": 5e-5,
                                                 "runs": 5, "launches": 2, "total_s": 1e-4}, "replay", seq=1),
            perf.PerfNote("perf-dead-write", "scratch", {"bytes": 1024}, "access", seq=2,
                          extra={"buffer": "B", "overwritten_by": "k2", "overwritten_by_seq": 3}),
        ],
        [],
        {"gpu": "Apple M4 Pro", "macos": "27.2", "macos_build": "27B1"},
    )

    # Even with a 2x timing increase, `airlean perf diff` is purely factual and exits 0
    assert cli.main(["perf", "diff", str(p_a), str(p_b), "--json"]) == 0
    res = json.loads(capsys.readouterr().out)
    assert res["tiered"] is False
    assert res["schema"] == "airlean-perf-diff"
    by_k = {r["kernel"]: r for r in res["timing"]}
    assert abs(by_k["matmul"]["ratio_total"] - 2.0) < 1e-9
    assert by_k["new_k"]["status"] == "added"
    assert res["dead_writes"] == [{"kernel": "scratch", "old_bytes": 4096, "new_bytes": 1024, "delta_bytes": -3072}]

    # Text output also exits 0 and includes the factual disclaimer
    assert cli.main(["perf", "diff", str(p_a), str(p_b)]) == 0
    txt = capsys.readouterr().out
    assert "facts, not findings: no tier, no effect on the exit status" in txt
    assert "matmul" in txt and "2.00x" in txt


def test_report_markdown_and_html_separate_non_tiered_section(tmp_path):
    doc = _sample_findings_doc()
    f_json = tmp_path / "findings.json"
    f_json.write_text(json.dumps(doc))

    diag_json = tmp_path / "diag.json"
    diag_json.write_text(json.dumps({
        "tiered": False,
        "diagnostics": [{"channel": "zero-work-dispatch", "tiered": False,
                         "summary": "1 dispatch(es) launched with a zero grid or threadgroup dimension"}],
    }))

    p_file = perf.write(
        tmp_path / "rec.jsonl",
        [perf.PerfNote("perf-time", "gemm", {"median_s": 5e-5, "min_s": 4e-5, "max_s": 6e-5,
                                             "runs": 5, "launches": 4, "total_s": 2e-4}, "replay", seq=0)],
        [],
        {"gpu": "Apple M4 Pro"},
    )

    md_out = tmp_path / "report.md"
    html_out = tmp_path / "report.html"
    rc = cli.main([
        "report", str(f_json),
        "--diagnostics", str(diag_json),
        "--perf", str(p_file),
        "--format", f"markdown:{md_out}",
        "--format", f"html:{html_out}",
    ])
    assert rc == 0

    md = md_out.read_text()
    assert "**Exit code**: `0`" in md
    assert "0 CONFIRMED, 0 DEFINITE, 0 SUSPECT" in md
    assert "## Operational Diagnostics & Performance (non-tiered)" in md
    assert "zero-work-dispatch" in md and "gemm" in md

    htm = html_out.read_text()
    assert "Operational Diagnostics &amp; Performance (non-tiered)" in htm
    assert "zero-work-dispatch" in htm and "gemm" in htm
    assert "exit code <code>0</code>" in htm
    assert not re.search(r'<link[^>]+href="https?://|<script[^>]+src="https?://', htm)

    # Without diagnostics/perf, report omits the non-tiered section cleanly
    plain_md = htmlreport.markdown_report(doc)
    assert "Operational Diagnostics" not in plain_md
