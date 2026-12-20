"""Apple code: analysed only with
--apple-air, replayed by stage A with sentinel guards, and capped at SUSPECT whatever showed the
fault. GPU-free: synthetic dispatches whose fields put the same kernel under each of the three
Apple origins, and a stubbed GPU for the guards; the gpu test records a PyTorch MPS matmul."""
from __future__ import annotations

import numpy as np
import pytest

from airlean.analyze import analyze_dispatches
from airlean.dispatch import CONFIRMED, DEFINITE, SUSPECT, BufferBinding, Dispatch, Finding
from airlean.engine import pipeline
from airlean.engine.findings import tier_violation
from airlean.engine.pipeline import APPLE_AIR_ENV, APPLE_CODE, apple_origin, cap_apple, ll_for_dispatch
from airlean.gpu import check as gpucheck

SRC = r"""
#include <metal_stdlib>
using namespace metal;
kernel void gather(device const int* idx [[buffer(0)]], device const int* x [[buffer(1)]],
                   device int* out [[buffer(2)]], uint g [[thread_position_in_grid]]) {
  out[g] = x[idx[g]];
}
"""
LIB = "/System/Library/Frameworks/MetalPerformanceShaders.framework/Versions/A/Resources/default.metallib"
IMG = "/System/Library/Frameworks/MetalPerformanceShadersGraph.framework/MetalPerformanceShadersGraph"

# the three origins of Apple code, as dispatch fields
ORIGINS = {
    "library-path": dict(library_path=LIB),
    "caller-image": dict(extra={"caller_image": IMG}),
    "linked": dict(extra={"linked_libraries": ["/opt/x.metallib", LIB]}),
}


def _buf(i, arr):
    d = np.ascontiguousarray(arr).tobytes()
    return BufferBinding(index=i, length=len(d), data=d, data_valid=True, buffer_id=str(100 + i))


def _oob(**origin) -> Dispatch:
    """A launch that reads x[1000] of an 8-element buffer with exact inputs: DEFINITE oob-read."""
    bufs = [_buf(0, np.array([0, 1, 2, 1000], np.int32)), _buf(1, np.arange(8, dtype=np.int32)),
            _buf(2, np.zeros(4, np.int32))]
    return Dispatch(kernel="gather", dispatch_kind="threads", grid=(4, 1, 1),
                    threads_per_threadgroup=(4, 1, 1), buffers=bufs, source=SRC, **origin)


@pytest.mark.parametrize("origin", ORIGINS)
def test_origin_detected(origin):
    assert apple_origin(_oob(**ORIGINS[origin]))


def test_other_code_is_not_apple_code():
    assert apple_origin(_oob()) is None
    assert apple_origin(_oob(library_path="/opt/homebrew/lib/mlx.metallib")) is None


@pytest.mark.parametrize("origin", ORIGINS)
def test_not_analysed_without_flag(monkeypatch, origin):
    monkeypatch.delenv(APPLE_AIR_ENV, raising=False)
    d = _oob(**ORIGINS[origin])
    ll, why = ll_for_dispatch(d, None)
    assert ll is None and why.startswith("Apple code") and "--apple-air" in why
    a = analyze_dispatches([d], gpu=False, workers=1)
    assert a.findings == []
    assert a.coverage.not_analysed == {"Apple code": 1} and a.coverage.full == 0
    assert a.not_analysed[0][1].startswith("Apple code")


def test_shipped_metallib_not_disassembled_without_flag(monkeypatch, tmp_path):
    from airlean.air import compile as air_compile
    monkeypatch.delenv(APPLE_AIR_ENV, raising=False)
    monkeypatch.setattr(air_compile, "ll_from_metallib",
                        lambda *a, **k: pytest.fail("Apple metallib disassembled"))
    d = Dispatch(kernel="k", library_kind="metallib", library_path=LIB)
    assert ll_for_dispatch(d, None)[0] is None


@pytest.mark.toolchain
@pytest.mark.parametrize("origin", ORIGINS)
def test_capped_at_suspect_with_flag(monkeypatch, origin):
    monkeypatch.setenv(APPLE_AIR_ENV, "1")
    a = analyze_dispatches([_oob(**ORIGINS[origin])], gpu=False, workers=1)
    (f,) = [f for f in a.findings if f.kind == "oob-read"]
    assert f.tier == SUSPECT and f.details["apple_code"] and "Apple code" in f.message
    # the same launch outside Apple code stays DEFINITE
    a = analyze_dispatches([_oob()], gpu=False, workers=1)
    assert [f.tier for f in a.findings if f.kind == "oob-read"] == [DEFINITE]


def test_gpu_observed_and_hazard_findings_are_capped():
    d = _oob(**ORIGINS["library-path"])
    d.pid, d.seq = 7, 3
    gpu = Finding("oob-read", CONFIRMED, "gather", "m", witness=d.key(),
                  details=dict(source="gpu-validation", inputs_exact=True, raw=["Invalid"]))
    race = Finding("dispatch-race", DEFINITE, "gather", "m",
                   details=dict(source="hazard", pid=7, seq_a=1, seq_b=3))
    other = Finding("dispatch-race", DEFINITE, "gather", "m",
                    details=dict(source="hazard", pid=7, seq_a=1, seq_b=2))
    cap_apple([gpu, race, other], {d.key(): apple_origin(d)})
    assert (gpu.tier, race.tier, other.tier) == (SUSPECT, SUSPECT, DEFINITE)
    assert gpu.details["apple_tier"] == CONFIRMED and "CONFIRMED is not given on Apple code" in gpu.message


def test_cap_comes_before_the_merge(monkeypatch):
    """Two launches of one code, one created by Apple code: the merge of their findings must
    not let the capped copy stand in for the other launch's DEFINITE finding."""
    from forged import fault

    from airlean import analyze
    from airlean.engine.pipeline import DispatchReport

    def sem_one(args):
        d = args[0]
        r = DispatchReport(dispatch=d, ll=None, how="stub", tgs=(1, 1))
        r.findings = [fault("oob-read", DEFINITE, d.kernel, "m", line=3,
                            details=dict(alloc="buffer(1)", offset=4000, size=32, bytes=4))]
        r.symb_findings = []
        return r
    monkeypatch.setattr(analyze, "_sem_one", sem_one)
    monkeypatch.setattr(analyze, "lean_replay", lambda fs, certs, stats, failures=None: None)   # Lean "verified" them
    apple, mine = _oob(**ORIGINS["caller-image"]), _oob()
    apple.seq, mine.seq, mine.grid = 1, 2, (8, 1, 1)
    (f,) = analyze_dispatches([apple, mine], gpu=False, workers=1).findings
    assert (f.tier, f.witness) == (DEFINITE, mine.key())


def test_tier_guard_refuses_definite_apple_code():
    f = Finding("launch-limit", DEFINITE, "k", "m",
                details=dict(source="launch", rule="grid-axis-wrap", code=f"lib:{LIB}",
                             grid=[(1 << 32) + 1, 1, 1], tpt=[1, 1, 1],
                             kind="threads", threadgroups_executed=1, threadgroups_launched=(1 << 32) + 1))
    assert "Apple code" in tier_violation(f)
    f.tier = CONFIRMED
    assert "Apple code" in tier_violation(f)
    f.tier = DEFINITE
    f.details["code"] = "lib:/opt/x.metallib"
    assert tier_violation(f) is None


def test_cli_flag_sets_the_environment(monkeypatch, tmp_path, capsys):
    monkeypatch.setenv(APPLE_AIR_ENV, "0")      # restored after the test
    from airlean import analyze, cli
    rec = tmp_path / "r.jsonl"
    rec.write_text("")
    monkeypatch.setattr(analyze, "analyze_dispatches", lambda ds, **kw: analyze.Analysis())
    assert not pipeline.apple_air()
    cli.main(["analyze", str(rec), "--apple-air"])
    assert pipeline.apple_air()
    err = capsys.readouterr().err       # one line citing the macOS licence
    assert err.count(cli.APPLE_AIR_NOTICE) == 1 and "License.lpdf" in cli.APPLE_AIR_NOTICE
    assert "\n" not in cli.APPLE_AIR_NOTICE


# --------------------------------------------------------------------------- sentinel guards

def _fake_gpu(monkeypatch, kernel):
    """Replace run_on_gpu: kernel(bufs, validation) edits the bytes of each binding (its visible
    bytes and, in a guarded replay, the guard after them) and returns validation messages."""
    from airlean.gpu import runner

    def run(d, *, inputs=None, validation=False, **kw):
        bufs = {b.index: bytearray((inputs or {}).get(b.index) or b.data) for b in d.buffers}
        msgs = kernel(bufs, validation) or []
        return runner.GpuResult(buffers_out={i: bytes(v) for i, v in bufs.items()},
                                status="validation" if msgs else "ok", validation_messages=msgs)
    monkeypatch.setattr(runner, "run_on_gpu", run)


def _writes_past_out(bufs, validation):
    bufs[2][16 + 5] = 0                 # out holds 16 bytes


@pytest.mark.parametrize("kernel, want", [
    (lambda bufs, v: None, []),
    (_writes_past_out, [("oob-write", 2, 21)]),
    (lambda bufs, v: bufs[2].__setitem__(0, bufs[1][32 + 3]), [("oob-read", None, None)]),  # x: 32 bytes
], ids=["clean", "write", "read"])
def test_guards_see_accesses_past_the_buffers(monkeypatch, kernel, want):
    _fake_gpu(monkeypatch, kernel)
    fs = gpucheck.guard_findings(_oob(**ORIGINS["caller-image"]), {})
    assert [(f.kind, f.details.get("binding"), f.details.get("offset")) for f in fs] == want
    assert all(f.tier == SUSPECT and f.details["source"] == gpucheck.GUARD_SOURCE for f in fs)


def test_guards_need_stable_outputs_and_no_stored_pointers(monkeypatch):
    runs = iter(range(1, 100))
    _fake_gpu(monkeypatch, lambda bufs, v: bufs[2].__setitem__(0, next(runs)))  # nondeterministic
    assert gpucheck.guard_findings(_oob(**ORIGINS["caller-image"]), {}) == []
    _fake_gpu(monkeypatch, lambda bufs, v: pytest.fail("ran"))
    d = _oob(**ORIGINS["caller-image"])
    d.pointer_fixups = [dict(target="200", offset=0, index=0, target_offset=0)]
    assert gpucheck.guard_findings(d, {}) == []


def test_stage_a_guards_apple_code_with_exact_inputs_only(monkeypatch):
    """Of three launches, only the Apple one with exact inputs gets guarded replays; a guard
    finding gives way to validation's report of the same kind (which names the offset)."""
    apple, mine, stale = _oob(**ORIGINS["caller-image"]), _oob(), _oob(**ORIGINS["caller-image"])
    stale.buffers[0].data_valid = False
    for i, d in enumerate((apple, mine, stale)):
        d.seq = i
    guarded = []
    monkeypatch.setattr(gpucheck, "guard_findings", lambda d, inputs, t, iso: guarded.append(d.seq) or [
        Finding("oob-write", SUSPECT, d.kernel, "m", details=dict(source=gpucheck.GUARD_SOURCE))])
    _fake_gpu(monkeypatch, lambda bufs, v: None)
    chks = gpucheck.check_dispatches([apple, mine, stale], workers=1, dedupe=False)
    assert guarded == [0] and [len(c.findings) for c in chks] == [1, 0, 0]
    _fake_gpu(monkeypatch, lambda bufs, v: v and ["Invalid store in 'device' address space at offset 21"])
    (f,) = gpucheck.check_dispatches([apple], workers=1)[0].findings
    assert f.details["source"] == "gpu-validation"
    f = Finding("oob-write", CONFIRMED, "gather", "m", details=dict(source=gpucheck.GUARD_SOURCE))
    assert tier_violation(f)            # the tier guard refuses a guard finding above SUSPECT


def test_stage_a_deduped_apple_launch_after_exact_is_duplicate_not_unreconstructed(monkeypatch):
    """When an Apple launch signature has already run with exact inputs, a later deduped
    repetition (without snapshots) gets status 'duplicate-exact' without wasting a GPU replay,
    and coverage reports it as 'duplicate launch signature' rather than 'inputs not reconstructed';
    an unseen inexact Apple signature still reports 'inputs not reconstructed'."""
    first = _oob(**ORIGINS["caller-image"])
    first.seq = 0
    repeat_deduped = _oob(**ORIGINS["caller-image"])
    repeat_deduped.seq = 1
    repeat_deduped.buffers[0].data_valid = False
    repeat_deduped.buffers[0].data = b""
    unseen_inexact = _oob(**ORIGINS["caller-image"])
    unseen_inexact.seq = 2
    unseen_inexact.grid = (8, 1, 1)
    unseen_inexact.buffers[0].data_valid = False
    unseen_inexact.buffers[0].data = b""

    from airlean.gpu import runner

    runs = []

    def fake_run(d, *, inputs=None, validation=False, **kw):
        runs.append((d.seq, validation))
        bufs = {b.index: bytes((inputs or {}).get(b.index) or b.data or bytes(b.length)) for b in d.buffers}
        return runner.GpuResult(buffers_out=bufs, status="ok")

    monkeypatch.setattr(runner, "run_on_gpu", fake_run)
    monkeypatch.setattr(gpucheck, "guard_findings", lambda *a, **kw: [])
    chks = gpucheck.check_dispatches([first, repeat_deduped, unseen_inexact], workers=1, dedupe=True)
    assert [(c.dispatch.seq, c.status, c.inputs_exact) for c in chks] == [
        (0, "ok", True), (1, "duplicate-exact", False), (2, "ok", False)
    ]
    assert all(seq != 1 for seq, _ in runs)

    from airlean.analyze import coverage
    from airlean.engine.pipeline import APPLE_CODE, DispatchReport
    reps = [DispatchReport(d, None, how=APPLE_CODE, unsupported="Apple code") for d in (first, unseen_inexact)]
    c = coverage([first, repeat_deduped, unseen_inexact], reps, None,
                 [[*x.dispatch.key(), x.status, x.inputs_exact, x.error] for x in chks])
    assert c.apple_replayed == 1
    assert c.apple_not_replayed == {"duplicate launch signature": 1, "inputs not reconstructed": 1}


def test_stage_a_chains_data_before_into_later_apple_launch(monkeypatch):
    """A dispatch binding a buffer at offset > 0 with exact data_before populates [0, offset)
    in the chained state, so a subsequent Apple launch in the same command buffer binding that
    buffer at offset 0 reconstructs exact inputs and gets guarded replays (capped at SUSPECT)."""
    from airlean.gpu import runner
    from airlean.hazard.trace import Op, Trace

    b_pre = b"\x11" * 16
    b_vis = b"\x22" * 16
    d0 = Dispatch(
        kernel="k0", dispatch_kind="threads", grid=(1, 1, 1), threads_per_threadgroup=(1, 1, 1),
        pid=1, epoch=0, seq=0, command_buffer=7, source="kernel void k0() {}",
        buffers=[BufferBinding(0, 16, offset=16, alloc_length=32, buffer_id="0xbuf",
                               data=b_vis, data_before=b_pre, data_valid=True)],
    )
    d1 = Dispatch(
        kernel="k1", dispatch_kind="threads", grid=(1, 1, 1), threads_per_threadgroup=(1, 1, 1),
        pid=1, epoch=0, seq=1, command_buffer=7, source="kernel void k1() {}",
        buffers=[BufferBinding(0, 32, offset=0, alloc_length=32, buffer_id="0xbuf",
                               data=b"", data_valid=False)],
        **ORIGINS["caller-image"],
    )
    t = Trace(pid=1, epoch=0, cbs={7: {"commit": 10}},
              ops=[Op(n=1, pid=1, cb=7, enc=1, kind="dispatch", seq=0, bufs={1: "0xbuf"}),
                   Op(n=2, pid=1, cb=7, enc=1, kind="dispatch", seq=1, bufs={1: "0xbuf"})])

    def fake_run(d, *, inputs=None, validation=False, **kw):
        out, out_before = {}, {}
        for b in d.buffers:
            out[b.index] = bytes((inputs or {}).get(b.index) or b.data)
            if b.offset > 0 and b.data_before:
                out_before[b.index] = bytes(b.data_before)
        return runner.GpuResult(buffers_out=out, buffers_before=out_before, status="ok")

    guarded = []
    monkeypatch.setattr(runner, "run_on_gpu", fake_run)
    monkeypatch.setattr(gpucheck, "guard_findings",
                        lambda d, inputs, t, iso: guarded.append((d.seq, bytes(inputs[0]))) or [])
    chks = gpucheck.check_dispatches([d0, d1], events={(1, 0): t}, workers=1, dedupe=False)
    assert chks[1].inputs_exact is True
    assert guarded == [(1, b_pre + b_vis)]


@pytest.mark.gpu
def test_stage_a_replays_an_mps_launch(tmp_path):
    """A recorded PyTorch MPS matmul: stage A replays the Apple launches (validation and guards)
    without a finding; with its buffers cut short the guards see the write past the output, and
    validation's CONFIRMED report is capped at SUSPECT."""
    pytest.importorskip("torch")
    import dataclasses

    from airlean.record.recorder import record
    ds = record("import torch\na = torch.ones(64, 64, device='mps')\nb = a @ a; torch.mps.synchronize()\n",
                tmp_path / "m.jsonl")
    apple = [d for d in ds if apple_origin(d)]
    a = analyze_dispatches(ds, workers=1, gpu_workers=1)
    assert a.findings == [] and a.coverage.apple_replayed == len(apple) > 0
    assert APPLE_CODE not in a.coverage.not_analysed
    d = apple[-1]                       # the matmul
    cut = dataclasses.replace(d, buffers=[dataclasses.replace(
        b, length=b.length - 256, alloc_length=b.length - 256, data=b.data[:-256]) for b in d.buffers])
    assert "oob-write" in {f.kind for f in gpucheck.guard_findings(cut, {})}
    fs = analyze_dispatches([cut], sem=False, gpu_workers=1).findings
    assert fs and all(f.tier == SUSPECT for f in fs)
    assert any(f.details.get("apple_tier") == CONFIRMED for f in fs)
