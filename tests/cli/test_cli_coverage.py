"""`airlean record/check` must say when GPU work went through paths the recorder cannot capture
(e.g. tinygrad master sends every launch through indirect command buffers: 0 dispatches recorded),
and every analysis prints the coverage block (docs/usage.md)."""
import json
from collections import Counter

import pytest

import airlean
from airlean import analyze, cli
from airlean.analyze import Analysis, coverage
from airlean.cli import coverage_warning
from airlean.dispatch import DEFINITE, SUSPECT, BufferBinding, Dispatch, Finding
from airlean.engine.pipeline import APPLE_CODE, DispatchReport
from airlean.errors import OK, TOOL, UNTRUSTED, USAGE


def _meta(tmp_path, *exits):
    out = tmp_path / "r.jsonl"
    out.write_text("")
    lines = [json.dumps({"phase": "start"})] + [json.dumps({"phase": "exit", **e}) for e in exits]
    (tmp_path / "r.jsonl.meta.jsonl").write_text("\n".join(lines) + "\n")
    return out


def test_icb_only_program_warns_nothing_analysed(tmp_path):
    out = _meta(tmp_path, {"counts": {"executeCommandsInBuffer:withRange:": 5}, "unsupported": []})
    w = coverage_warning(out, 0)
    assert w and "indirect command buffers" in w and "NOT analysed" in w and "nothing was recorded" in w


def test_partial_coverage_warns(tmp_path):
    out = _meta(tmp_path, {"counts": {}, "unsupported": ["textures"]})
    w = coverage_warning(out, 3)
    assert w and "textures" in w and "nothing was recorded" not in w


def test_clean_recording_no_warning(tmp_path):
    out = _meta(tmp_path, {"counts": {"dispatchThreadgroups:threadsPerThreadgroup:": 4}, "unsupported": []})
    assert coverage_warning(out, 4) is None


def test_missing_meta_no_warning(tmp_path):
    assert coverage_warning(tmp_path / "none.jsonl", 0) is None


def test_recorded_icb_commands_no_warning(tmp_path):
    # the recorder records ICB commands (MTLIndirectComputeCommand) at executeCommandsInBuffer
    out = _meta(tmp_path, {"counts": {"executeCommandsInBuffer:withRange:": 5}, "unsupported": []})
    assert coverage_warning(out, 7) is None


def test_diffexec_flags_parse():
    from airlean.cli import build_parser
    for sub in (["analyze", "r.jsonl"], ["check", "-c", "pass"]):
        a = build_parser().parse_args(sub + ["--diffexec", "--diffexec-max", "3",
                                             "--diffexec-time-limit", "5"])
        assert a.diffexec and a.diffexec_max == 3 and a.diffexec_time_limit == 5
        assert not build_parser().parse_args(sub).diffexec


# ---------------------------------------------------------------- coverage block


def _d(seq, tgs=4, kernel="k"):
    return Dispatch(kernel=kernel, grid=(tgs, 1, 1), seq=seq)


def _rep(d, run=None, exact=True, how="compiled-captured-source", ll="k.ll", **kw):
    r = DispatchReport(dispatch=d, ll=ll, how=how, **kw)
    r.tgs = (d.grid[0] if run is None else run, d.grid[0])
    r.inputs_exact = exact
    return r


# one launch per category: (dispatch, report or None for "same as the dispatch before"), what
# the coverage holds
CASES = {
    "full": (lambda d: _rep(d), lambda c: c.full == 1),
    "sampled": (lambda d: _rep(d, run=3), lambda c: c.sampled == [("k", 0, 0, 3, 4)]),
    "time limit": (lambda d: _rep(d, run=1, time_limited=True),
                   lambda c: c.time_limited == [("k", 0, 0, 1, 4)]),
    "generated inputs": (lambda d: _rep(d, exact=False), lambda c: c.generated == 1),
    "Apple code": (lambda d: _rep(d, how=APPLE_CODE, ll=None, unsupported="Apple code (x)"),
                   lambda c: c.not_analysed == {"Apple code": 1}),
    "tensor ops": (lambda d: _rep(d, unsupported="sem: call to undefined function "
                                                 "__tensorops_impl_matmul2d_op_run"),
                   lambda c: c.not_analysed == {analyze.TENSOR_OPS: 1}),
    "unsupported construct": (lambda d: _rep(d, unsupported="sem: instruction 'foo'"),
                              lambda c: c.not_analysed == {"unsupported construct": 1}),
    "no AIR": (lambda d: _rep(d, ll=None, how="kernel not found", error="kernel not found"),
               lambda c: c.not_analysed == {"no AIR": 1}),
    "interpreter error": (lambda d: _rep(d, error="ValueError: x"),
                          lambda c: c.not_analysed == {"interpreter error": 1}),
    "worker crashed": (lambda d: _rep(d, ll=None, how="worker crashed", error="crashed"),
                       lambda c: c.not_analysed == {"interpreter error": 1}),
}


@pytest.mark.parametrize("case", CASES)
def test_coverage_category(case):
    make, check = CASES[case]
    d = _d(0)
    c = coverage([d], [make(d)])
    assert c.launches == 1 and check(c), c
    assert c.full == (1 if case == "full" else 0)


def _apple(seq):
    return Dispatch(kernel="k", grid=(4, 1, 1), seq=seq, library_path="/System/Library/x.metallib")


def test_coverage_of_apple_code_by_stage_a():
    """An Apple launch that stage A replayed with exact inputs has its own line;
    one it did not replay stays "not analysed: Apple code", with the reason (Lean's replayGap,
    lean/AIRLean/Coverage/Run.lean)."""
    ds = [_apple(i) for i in range(8)]
    # stage A skipped a duplicate: neither validation nor sentinel guards ran on its data;
    # "duplicate-exact" means an earlier launch of the same signature already ran on exact inputs
    res = [("ok", True, ""), ("duplicate", False, ""), ("timeout", True, ""),
           ("not-replayable", True, "function-table(unsupported)"), ("validation", True, ""),
           ("error", True, "x"), ("duplicate", True, ""), ("duplicate-exact", False, "")]
    rep = _rep(ds[0], how=APPLE_CODE, ll=None, unsupported="Apple code (x)")
    c = coverage(ds, [rep], None, [[*d.key(), *r] for d, r in zip(ds, res)])
    assert c.apple_replayed == 2 and c.not_analysed == {APPLE_CODE: 6} and c.full == 0
    assert c.apple_not_replayed == {"inputs not reconstructed": 1, "replay timed out": 1,
                                    "not replayable: function-table(unsupported)": 1, "replay failed": 1,
                                    "duplicate launch signature": 2}
    assert c.replay_failed == {"replay timed out": 1, "replay failed": 1}
    lines = cli.coverage_lines(c)
    assert "  Apple code, GPU replay only (validation, sentinel guards): 2" in lines
    assert ("  not analysed: Apple code 6 (not replayed: duplicate launch signature 2, inputs not "
            "reconstructed 1, not replayable: function-table(unsupported) 1, replay failed 1, replay "
            "timed out 1); " + cli.COVERAGE_HINTS[APPLE_CODE]) in lines
    assert coverage(ds[:1], [rep]).apple_not_replayed == {"no GPU replay": 1}    # stage A off
    # the last result of a launch counts; a launch whose code is not Apple's has no replay line
    assert coverage(ds[:1], [rep], None, [[*ds[0].key(), "ok", True, ""],
                                           [*ds[0].key(), "timeout", True, ""]]).apple_replayed == 0
    d = _d(0)
    rep = _rep(d, how=APPLE_CODE, ll=None, unsupported="Apple code (x)")
    assert coverage([d], [rep], None, [[*d.key(), "ok", True, ""]]).apple_not_replayed == {"no GPU replay": 1}


def test_coverage_represented_launch_is_not_counted_as_analysed():
    d0, d1 = _d(0), _d(1)
    c = coverage([d0, d1], [_rep(d0)])
    assert (c.launches, c.full, c.represented) == (2, 1, 1)


def test_coverage_of_launches_with_the_same_identity():
    """Two launches with one (pid, epoch, seq) (an exec recorded before format 1.1) and one
    signature: the interpreter ran one of them, and the report cannot say which. Neither counts
    toward N (until 2026-12-14 both did, though the other's data was never checked)."""
    d0, d1 = _d(0), _d(0)
    c = coverage([d0, d1], [_rep(d0)])
    assert (c.launches, c.full, c.represented) == (2, 0, 2)


def test_coverage_of_launches_the_recorder_skipped():
    """A launch recorded without snapshots ("skipped": dedupe or budget) is
    represented by an analysed launch of the same signature, and never counts toward N."""
    d0, d1, d2 = _d(0), _d(1), _d(2, kernel="other")
    d1.extra["skipped"] = d2.extra["skipped"] = "dedupe"
    c = coverage([d0, d1, d2], [_rep(d0), _rep(d2)])
    assert (c.launches, c.full, c.represented, c.generated) == (3, 1, 1, 1)


def test_coverage_interpreter_off():
    c = coverage([_d(0), _d(1)], None)
    assert c.full == 0 and c.not_analysed == {"interpreter off (--no-sem)": 2}


@pytest.mark.toolchain
def test_coverage_from_the_interpreter():
    """The interpreter's threadgroup counts reach the block: a small grid runs whole, a large one
    is sampled, a tiny time limit cuts a launch."""
    import numpy as np

    from airlean.dispatch import BufferBinding
    src = ("#include <metal_stdlib>\nusing namespace metal;\nkernel void w(device int* o [[buffer(0)]],"
           " uint g [[thread_position_in_grid]]) { o[g] = int(g); }\n")

    def launch(n, seq):
        data = np.zeros(n, np.int32).tobytes()
        b = BufferBinding(index=0, length=len(data), data=data, data_valid=True, buffer_id="1")
        return Dispatch(kernel="w", source=src, dispatch_kind="threadgroups", grid=(n, 1, 1),
                        buffers=[b], seq=seq)
    ds = [launch(4, 0), launch(300, 1)]
    a = analyze.analyze_dispatches(ds, gpu=False, workers=1)
    assert all(b.data is not None for d in ds for b in d.buffers)    # the caller's, unchanged
    assert analyze._sem_one((ds[0], 60)).dispatch.buffers[0].data is None   # not sent back
    c = a.coverage
    assert (c.launches, c.full) == (2, 1) and len(c.sampled) == 1
    assert c.sampled[0][:3] == ("w", 0, 1) and 0 < c.sampled[0][3] < 300 == c.sampled[0][4]
    a = analyze.analyze_dispatches([launch(4, 0)], gpu=False, workers=1, sem_time_limit=1e-9)
    assert a.coverage.time_limited == [("w", 0, 0, 0, 4)] and a.coverage.full == 0


def _run(monkeypatch, tmp_path, cov, *args, findings=(), events=None):
    rec = tmp_path / "r.jsonl"
    rec.write_text("")
    if events is not None:
        (tmp_path / "r.jsonl.events.jsonl").write_text(events)
    res = Analysis(findings=list(findings), coverage=cov)
    monkeypatch.setattr(analyze, "analyze_dispatches", lambda ds, **kw: res)
    return cli.main(["analyze", str(rec), *args])


def _cov(**kw):
    c = analyze.Coverage(launches=10, full=4, sampled=[("conv", 1, 5, 4, 151)],
                         time_limited=[("mm", 1, 6, 6, 8)], generated=1, represented=2,
                         not_analysed=Counter({"Apple code": 1, "unsupported construct": 1}))
    for k, v in kw.items():
        setattr(c, k, v)
    return c


def test_block_in_text_and_json(monkeypatch, tmp_path, capsys):
    js = tmp_path / "f.json"
    assert _run(monkeypatch, tmp_path, _cov(), "--json", str(js), "--report", str(tmp_path / "r.md")) == OK
    out = capsys.readouterr().out
    assert "coverage: 10 launches recorded\n  every threadgroup analysed with exact inputs: 4\n" in out
    assert "part of the threadgroups: 1 (conv 4 of 151)" in out
    assert "cut by the time or step limit: 1 (mm 6 of 8)" in out
    assert "not analysed: Apple code 1; " in out
    assert "not analysed: unsupported construct 1; " in out
    assert "inter-dispatch: not checked (no events file)" in out
    assert "\nno findings in 4 of 10 launches\n" in out
    assert "clean" not in out
    doc = json.loads(js.read_text())
    assert doc["airlean_version"] == airlean.__version__ and doc["findings"] == []
    cov = doc["coverage"]
    assert cov["launches"] == 10 and cov["full"] == 4 and cov["represented"] == 2
    assert cov["time_limited"] == [{"kernel": "mm", "pid": 1, "seq": 6, "threadgroups_run": 6,
                                    "threadgroups": 8}]
    assert cov["not_analysed"] == {"Apple code": 1, "unsupported construct": 1}
    report = (tmp_path / "r.md").read_text()
    assert "## coverage" in report and f"\nAIRLean {airlean.__version__}" in report


def test_summary_counts_suspects(monkeypatch, tmp_path, capsys):
    f = Finding("race", SUSPECT, "k", "m")
    assert _run(monkeypatch, tmp_path, _cov(), findings=[f]) == OK
    assert "no CONFIRMED/DEFINITE findings in 4 of 10 launches (1 SUSPECT" in capsys.readouterr().out


@pytest.mark.parametrize("args,events,want", [       # no events file: test_block_in_text_and_json
    (("--no-hazard",), "", "not checked (--no-hazard)"),
    ((), "", "checked"),
])
def test_inter_dispatch_coverage(monkeypatch, tmp_path, capsys, args, events, want):
    assert _run(monkeypatch, tmp_path, _cov(), *args, events=events) == OK
    assert f"inter-dispatch: {want}" in capsys.readouterr().out


def test_inter_dispatch_checker_failure(monkeypatch, tmp_path, capsys):
    from airlean import hazard

    """A crash of the inter-dispatch checker is a tool failure (exit 4, D1), not a clean run."""
    def boom(*a, **kw):
        raise RuntimeError("boom")
    monkeypatch.setattr(hazard, "check_recording", boom)
    assert _run(monkeypatch, tmp_path, _cov(), events="") == TOOL
    out = capsys.readouterr().out
    assert "inter-dispatch: not checked (the checker failed" in out


@pytest.mark.parametrize("args,want", [((), 60), (("--quick",), 10), (("--sem-time-limit", "5"), 5)])
def test_inter_dispatch_access_runs_use_the_interpreter_time_limit(monkeypatch, tmp_path, args, want):
    """The access-set runs of the inter-dispatch checks are interpreter runs: --quick and
    --sem-time-limit bound them too (a ggml graph has hundreds of candidate pairs)."""
    from airlean import hazard
    seen = []

    def record(res, rec, **kw):
        seen.append(kw.get("time_limit"))
        return []
    monkeypatch.setattr(hazard, "merge_into", record)
    assert _run(monkeypatch, tmp_path, _cov(), *args, events="") == OK
    assert seen == [want]


def test_lost_events_lines_cap_inter_dispatch_findings(monkeypatch, tmp_path, capsys):
    """A lost events line can be a lost barrier: no ordering verdict above SUSPECT, exit 3."""
    from airlean import hazard

    made = []

    def race(res, rec, **kw):
        f = Finding("dispatch-race", DEFINITE, "k", "m", details={"source": "hazard"})
        res.findings.append(f)
        res.stats["hazard:" + f.tier] += 1
        made.append(f)
        return [f]
    monkeypatch.setattr(hazard, "merge_into", race)
    lost = ["the recorder could not write 1 line(s) of the events file (n 7); ..."]
    monkeypatch.setattr(analyze, "write_failures", lambda rec, notes=None: lost)
    monkeypatch.setattr(analyze, "recording_gaps", lambda rec, ds, imgs=None: lost)
    assert _run(monkeypatch, tmp_path, _cov(), events="") == UNTRUSTED
    out = capsys.readouterr().out
    assert "inter-dispatch: partly checked (the recorder lost events lines" in out
    (f,) = made
    assert f.tier == SUSPECT and f.details["lost_events"] and "lost events lines" in f.message


def test_require_coverage(monkeypatch, tmp_path, capsys):
    assert _run(monkeypatch, tmp_path, _cov(), "--require-coverage", "0.4") == OK
    assert _run(monkeypatch, tmp_path, _cov(), "--require-coverage", "0.5") == UNTRUSTED
    assert "4 of 10 launches fully analysed, below --require-coverage 0.5" in capsys.readouterr().err
    # nothing recorded is below any positive requirement
    assert _run(monkeypatch, tmp_path, _cov(launches=0, full=0), "--require-coverage", "0.1") == UNTRUSTED


def test_require_coverage_out_of_range_is_a_usage_error():
    with pytest.raises(SystemExit) as e:
        cli.main(["analyze", "r.jsonl", "--require-coverage", "1.5"])
    assert e.value.code == USAGE


@pytest.mark.parametrize("tensor", [True, False])
def test_tensor_op_launch_never_counts_toward_n(monkeypatch, tensor):
    """GPU validation does not see the out-of-bounds accesses of tensor operations:
    a clean stage A neither counts such a launch toward N nor lets triage dismiss its
    SUSPECT finding. The control without tensor operations shows both would happen otherwise."""
    from airlean.gpu import check as gpucheck
    d = Dispatch(kernel="mm", grid=(1, 1, 1), seq=0, buffers=[
        BufferBinding(index=0, length=16, data=bytes(16), data_valid=True, buffer_id="1")])
    f = Finding("oob-write", SUSPECT, "mm", "write past the end",
                details=dict(alloc="buffer(0)", offset=64, bytes=4, size=16))
    why = "sem: call to undefined function __tensorops_impl_matmul2d_op_run" if tensor else None
    monkeypatch.setattr(gpucheck, "check_dispatches",
                        lambda ds, **kw: [gpucheck.GpuCheck(d, "ok", inputs_exact=True)])
    monkeypatch.setattr(analyze, "_sem_parallel",
                        lambda *a, **kw: [_rep(d, unsupported=why, findings=[f])])
    a = analyze.analyze_dispatches([d], triage=True)
    if tensor:
        assert a.coverage.full == 0 and a.coverage.not_analysed == {analyze.TENSOR_OPS: 1}
        assert [x.tier for x in a.findings] == [SUSPECT] and not a.dismissed
    else:
        assert a.coverage.full == 1 and not a.findings and a.dismissed == [f]


def test_failed_stage_a_replays_in_the_coverage_block(monkeypatch):
    """A stage A replay that failed or timed out is named in the coverage block, also with
    --no-sem, where it is the only analysis."""
    from airlean.gpu import check as gpucheck
    ds = [Dispatch(kernel="k", seq=i, source="//") for i in range(4)]
    st = ["error", "timeout", "error", "ok"]
    monkeypatch.setattr(gpucheck, "check_dispatches", lambda ds_, **kw: [
        gpucheck.GpuCheck(d, s, inputs_exact=True) for d, s in zip(ds, st)])
    a = analyze.analyze_dispatches(ds, sem=False)
    assert a.coverage.replay_failed == {"replay failed": 2, "replay timed out": 1}
    assert "  GPU replay failed: replay failed 2, replay timed out 1" in cli.coverage_lines(a.coverage)
    assert a.coverage.to_dict()["replay_failed"] == {"replay failed": 2, "replay timed out": 1}
    assert "GPU replay failed" not in "".join(cli.coverage_lines(analyze.Coverage(launches=1)))


def test_recorder_counters_in_the_coverage_block(monkeypatch, tmp_path, capsys):
    """Launches skipped by dedupe and by the budget (and where the budget ran
    out), snapshots changed before commit and late loads are counted in the coverage block."""
    rec = tmp_path / "r.jsonl"
    ds = [Dispatch(kernel="k", pid=1, epoch=1, seq=i) for i in range(4)]
    ds[1].extra["skipped"] = "dedupe"
    ds[2].extra["skipped"] = ds[3].extra["skipped"] = "budget"
    rec.write_text("".join(d.to_json() + "\n" for d in ds))
    im = {"pid": 1, "epoch": 1}
    meta = [{"phase": "start", "format_version": "1.2", "requires": ["snapshot-validity"], "dispatches": 0},
            {"phase": "invalid", "seq": 0, "buffer": "0x1"}, {"phase": "invalid", "seq": 1, "buffer": "0x1"},
            {"phase": "note", "what": "late-load"}, {"phase": "exit", "dispatches": 4}]
    (tmp_path / "r.jsonl.meta.jsonl").write_text("".join(json.dumps({**m, **im}) + "\n" for m in meta))
    monkeypatch.setattr(analyze, "analyze_dispatches", lambda ds, **kw: Analysis(coverage=_cov()))
    js = tmp_path / "f.json"
    assert cli.main(["analyze", str(rec), "--no-hazard", "--json", str(js)]) == UNTRUSTED  # late load
    out = capsys.readouterr().out
    assert "  recorder: 1 launch(es) recorded without snapshots, their launch signature already" in out
    assert ("  recorder: the snapshot budget was used up at seq 2 of process 1: 2 launch(es) recorded "
            "without data") in out
    assert "  recorder: 2 snapshot(s) changed before their command buffer was committed" in out
    assert "recording: the recorder was loaded after the program started" in out
    assert json.loads(js.read_text())["coverage"]["recorder_counts"] == {
        "dedupe": 1, "budget": 2, "budget_at": [{"pid": 1, "epoch": 1, "seq": 2}], "invalid": 2,
        "late_load": 1}


def test_texture_contents_the_launch_does_not_bind_are_not_exact():
    """The interpreter knows a texture's contents only when it is a 2D texture made from a buffer
    the launch also binds (sem/texture.py): with any other texture the inputs are not exact, so
    the launch does not count toward "every threadgroup analysed with exact inputs"."""
    b = BufferBinding(0, 1024, data=bytes(1024), data_valid=True, buffer_id="0x1")
    tex = {"index": 0, "type": 2, "width": 4, "height": 4, "bytes_per_row": 64, "buffer_offset": 0}
    d = Dispatch(kernel="k", buffers=[b], extra={"textures": [tex]})
    assert not analyze._inputs_exact(d)                              # a plain texture
    d.extra["textures"] = [dict(tex, buffer="0x2")]                  # backing buffer not bound
    assert not analyze._inputs_exact(d)
    d.extra["textures"] = [dict(tex, buffer="0x1")]
    assert analyze._inputs_exact(d)


def test_coverage_claims_need_lean(monkeypatch):
    """Lean alone computes the block: coveragecheck missing, failing or rejecting the request
    is a tool failure (exit 4)."""
    from airlean.errors import ToolError
    from airlean.lean import covcheck
    from airlean.lean import exe as leanexe
    d = _d(0)
    monkeypatch.setattr(leanexe, "stale", lambda name: f"no {name}")
    with pytest.raises(ToolError, match="the coverage block needs `lake exe coveragecheck`: no coveragecheck"):
        coverage([d], [_rep(d)])
    monkeypatch.setattr(leanexe, "stale", lambda name: "")
    for run, match in ((lambda *a, **k: ["{\"error\": \"boom\"}"], "coveragecheck: boom"),
                       (lambda *a, **k: ["not json"], "coveragecheck failed .JSONDecodeError")):
        monkeypatch.setattr(leanexe, "run", run)
        with pytest.raises(ToolError, match=match):
            covcheck.below_claim(1, 2, 0.5)


@pytest.mark.parametrize("full,launches,req,below", [
    (1, 10, 0.1, False), (1, 3, 0.34, True), (1, 3, 0.33, False), (0, 0, 0.0, False), (0, 0, 0.01, True),
    (5, 5, 1.0, False), (4, 5, 1.0, True)])
def test_require_coverage_is_exact(full, launches, req, below):
    """--require-coverage compares N/M with FRACTION as written, exactly."""
    from airlean.lean.covcheck import below_claim
    assert below_claim(full, launches, req) is below


def test_every_not_analysed_reason_has_remediation():
    """Every `not_analysed` reason in Lean Coverage/Rules.lean has a remediation line in coverage_lines."""
    import re
    from pathlib import Path
    rules = (Path(__file__).resolve().parents[2] / "lean/AIRLean/Coverage/Rules.lean").read_text()
    defs = dict(re.findall(r'^def (\w+)\s*:\s*String\s*:=\s*"([^"]+)"', rules, re.M))
    reasons = {defs[k] for k in defs if k != "noReplay"} | {"unsupported construct", "no AIR"}
    assert reasons <= set(cli.COVERAGE_HINTS), reasons - set(cli.COVERAGE_HINTS)
    c = analyze.Coverage(launches=len(reasons), not_analysed=Counter({r: 1 for r in reasons}))
    lines = cli.coverage_lines(c)
    for r in reasons:
        assert any(line.startswith(f"  not analysed: {r} 1") and "; " in line for line in lines), (r, lines)


def test_validation_blind_spot_coverage_notes():
    """Launches using binary archives or sparse resources emit coverage notes."""
    d_plain = Dispatch(kernel="plain", seq=0)
    d_arch = Dispatch(kernel="archived_k", seq=1, extra={"binary_archives": 1})
    d_sparse = Dispatch(kernel="sparse_k", seq=2, extra={"textures": [{"index": 0, "sparse": True}]})
    assert analyze.validation_blind_spots([d_plain]) == []
    notes = analyze.validation_blind_spots([d_plain, d_arch, d_sparse])
    assert len(notes) == 2
    assert "binary archives: 1 launches of 1 kernels (archived_k)" in notes[0]
    assert "sparse resource residency: 1 launches of 1 kernels (sparse_k)" in notes[1]
    res = analyze.run_pipeline([d_arch, d_sparse], None, analyze.Options(gpu=False, sem=False, hazard=False))
    lines = cli.coverage_lines(res.coverage)
    assert any("binary archives" in x for x in lines) and any("sparse resource residency" in x for x in lines)
