"""Unit tests for budget-limited Stage D by default on risk-ordered kernels."""
from __future__ import annotations

import time
from pathlib import Path

from airlean import analyze, cli
from airlean.dispatch import BufferBinding, Dispatch
from airlean.gpu import diffexec


def _mk_dispatch(kernel: str, seq: int = 0) -> Dispatch:
    return Dispatch(
        kernel=kernel,
        grid=(1, 1, 1),
        threads_per_threadgroup=(1, 1, 1),
        buffers=[BufferBinding(index=0, length=4, data=b"\x00" * 4, data_valid=True)],
        seq=seq,
    )


def test_risk_score_ordering():
    plain_s, plain_t = diffexec.risk_score_text(
        "define void @k() {\n  %a = fadd float %x, %y\n  ret void\n}\n"
    )
    assert plain_s == 0 and plain_t == []

    i64_s, i64_t = diffexec.risk_score_text(
        "define void @k() {\n  %q = sdiv i64 %a, %b\n  ret void\n}\n"
    )
    simd_s, simd_t = diffexec.risk_score_text(
        "define void @k() {\n  %s = call float @air.simd_sum.f32(float %a)\n  ret void\n}\n"
    )
    bf_s, bf_t = diffexec.risk_score_text(
        "define void @k() {\n  %b = fptrunc float %a to bfloat\n  ret void\n}\n"
    )
    both_s, both_t = diffexec.risk_score_text(
        "define void @k() {\n"
        "  %b = fptrunc float %a to bfloat\n"
        "  %s = call bfloat @air.simd_max.bf16(bfloat %b)\n"
        "  ret void\n}\n"
    )
    assert i64_t == ["emulated-i64"]
    assert simd_t == ["simd-group"]
    assert bf_t == ["bfloat-conv"]
    assert both_t == ["bfloat-conv", "simd-group"]
    assert both_s > bf_s > simd_s > i64_s > plain_s == 0


def test_risk_score_missing_file(tmp_path: Path):
    assert diffexec.risk_score(tmp_path / "missing.ll") == (0, [])


def test_no_diffexec_cli_flag():
    for sub in (["analyze", "rec.jsonl"], ["check", "-c", "pass"]):
        a_def = cli.build_parser().parse_args(sub)
        assert not a_def.diffexec
        assert not a_def.no_diffexec
        opts_def = cli.pipeline_options(a_def)
        assert opts_def.diffexec is False
        assert opts_def.diffexec_sample == 4

        a_off = cli.build_parser().parse_args(sub + ["--no-diffexec"])
        assert a_off.no_diffexec
        opts_off = cli.pipeline_options(a_off)
        assert opts_off.diffexec_sample == 0

        a_quick = cli.build_parser().parse_args(sub + ["--quick"])
        assert cli.pipeline_options(a_quick).diffexec_sample == 0


def test_default_sample_skips_zero_risk_without_reloading(tmp_path: Path, monkeypatch):
    ll = tmp_path / "plain.ll"
    ll.write_text("define void @k_plain() {\n  %a = fadd float %x, %y\n  ret void\n}\n")
    d = _mk_dispatch("k_plain", seq=0)
    res = analyze.Analysis()
    res.air[(d.kernel, analyze.code_id(d))] = str(ll)

    called = []
    monkeypatch.setattr(analyze, "run_diffexec", lambda *a, **kw: called.append((a, kw)))
    analyze._run_diffexec_sample([d], analyze.Options(), res, rec=None, only=None)
    assert called == []


def test_default_sample_prioritises_highest_risk(tmp_path: Path, monkeypatch):
    ll_i64 = tmp_path / "i64.ll"
    ll_i64.write_text("define void @k_i64() {\n  %q = udiv i64 %a, %b\n  ret void\n}\n")
    ll_bf = tmp_path / "bf.ll"
    ll_bf.write_text(
        "define void @k_bf() {\n"
        "  %b = fptrunc float %x to bfloat\n"
        "  %s = call float @air.simd_sum.f32(float %x)\n"
        "  ret void\n}\n"
    )
    ll_plain = tmp_path / "plain.ll"
    ll_plain.write_text("define void @k_plain() {\n  ret void\n}\n")

    d_plain = _mk_dispatch("k_plain", seq=0)
    d_i64 = _mk_dispatch("k_i64", seq=1)
    d_bf = _mk_dispatch("k_bf", seq=2)
    ds = [d_plain, d_i64, d_bf]
    res = analyze.Analysis()
    res.air[(d_plain.kernel, analyze.code_id(d_plain))] = str(ll_plain)
    res.air[(d_i64.kernel, analyze.code_id(d_i64))] = str(ll_i64)
    res.air[(d_bf.kernel, analyze.code_id(d_bf))] = str(ll_bf)

    captured = {}

    def fake_run(dlist, opts, out, rec, only, **kw):
        captured["only"] = only
        captured["kw"] = kw

    monkeypatch.setattr(analyze, "run_diffexec", fake_run)
    analyze._run_diffexec_sample(
        ds, analyze.Options(diffexec_sample=1, diffexec_budget=8.0), res, rec=None, only=None
    )
    assert d_bf.key() in captured["only"]
    assert d_plain.key() not in captured["only"]
    assert captured["kw"]["max_n"] == 1
    assert captured["kw"]["time_limit"] == 8.0
    prio = captured["kw"]["priority"]
    assert prio[(d_bf.kernel, analyze.code_id(d_bf))] > prio[(d_i64.kernel, analyze.code_id(d_i64))]


def test_diff_dispatches_respects_deadline(monkeypatch):
    ds = [_mk_dispatch(f"k{i}", seq=i) for i in range(5)]
    seen = []

    def fake_diff(d, opts):
        seen.append(d.kernel)
        return diffexec.DiffResult(d, "compared")

    monkeypatch.setattr(diffexec, "diff_dispatch", fake_diff)
    out = diffexec.diff_dispatches(ds, max_n=5, chain=False, deadline=time.monotonic() - 1.0)
    assert out == []
    assert seen == []
