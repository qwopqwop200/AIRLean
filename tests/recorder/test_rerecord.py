"""End-to-end tests for second-run re-recording of generated-byte SUSPECT signatures."""
from __future__ import annotations

import types

import numpy as np
import pytest

from airlean import analyze, cli
from airlean.dispatch import DEFINITE, SUSPECT, BufferBinding, Dispatch
from airlean.errors import FINDINGS, OK
from airlean.record import recorder, rerecord

SRC = r"""
#include <metal_stdlib>
using namespace metal;
kernel void gather(device const int* idx [[buffer(0)]], device const int* x [[buffer(1)]],
                   device int* out [[buffer(2)]], uint g [[thread_position_in_grid]]) {
  out[g] = x[idx[g] - 1];
}
"""


def _buf(i, arr, *, valid=True):
    raw = np.ascontiguousarray(arr, dtype=np.int32).tobytes()
    return BufferBinding(index=i, length=len(raw), data=raw if valid else None,
                         data_valid=valid, buffer_id=f"b{i}")


def _disp(idx, *, valid=True, grid=4, seq=0):
    return Dispatch(kernel="gather", dispatch_kind="threads", grid=(grid, 1, 1),
                    threads_per_threadgroup=(4, 1, 1), source=SRC, seq=seq,
                    buffers=[_buf(0, idx, valid=valid), _buf(1, np.arange(8, dtype=np.int32)),
                             _buf(2, np.zeros(8, dtype=np.int32))])


def _opts():
    return analyze.Options(gpu=False, sem=True, hazard=False, workers=1, cache=False, canaries=False)


def _args():
    return types.SimpleNamespace(timeout=60, keep=False, no_torch_mode=False)


@pytest.mark.toolchain
def test_rerecord_promotes_and_dismisses_and_checks_signature(tmp_path, monkeypatch):
    """Generated-byte SUSPECT promotes to DEFINITE when real inputs hit OOB, disappears when
    real inputs are in bounds, and stays SUSPECT when the second run's signature differs."""
    d_inexact = _disp([0, 1, 2, 3], valid=False, seq=0)
    opts = _opts()

    # Case 1: real inputs have OOB index 0 (0 - 1 = -1) -> promotes to DEFINITE
    res1 = analyze.run_pipeline([d_inexact], None, opts)
    assert [f.tier for f in res1.findings if f.kind == "oob-read"] == [SUSPECT]
    d_bad = _disp([0, 1, 2, 3], valid=True, seq=0)

    def rec_bad(cmd, out_path, **kw):
        assert kw["keep_kernels"] == ["gather"] and kw["max_bytes"] == 0 and kw["dedupe_n"] == 0
        rec_bad.last_status = recorder.ProgramStatus(0)
        return [d_bad]

    monkeypatch.setattr(recorder, "record", rec_bad)
    rerecord.rerecord_and_recheck("pass", res1, [d_inexact], str(tmp_path / "r1.jsonl"), _args(), opts)
    assert [f.tier for f in res1.findings if f.kind == "oob-read"] == [DEFINITE]
    assert res1.stats["rerecord:promoted"] == 1 and res1.stats["rerecord:matched-sigs"] == 1

    # Case 2: real inputs are in bounds [1, 2, 3, 4] (0..3) -> SUSPECT disappears
    res2 = analyze.run_pipeline([d_inexact], None, opts)
    assert [f.tier for f in res2.findings if f.kind == "oob-read"] == [SUSPECT]
    d_clean = _disp([1, 2, 3, 4], valid=True, seq=0)

    def rec_clean(cmd, out_path, **kw):
        rec_clean.last_status = recorder.ProgramStatus(0)
        return [d_clean]

    monkeypatch.setattr(recorder, "record", rec_clean)
    rerecord.rerecord_and_recheck("pass", res2, [d_inexact], str(tmp_path / "r2.jsonl"), _args(), opts)
    assert [f for f in res2.findings if f.kind == "oob-read"] == []
    assert res2.stats["rerecord:dismissed"] == 1

    # Case 3: second run has a different signature (grid=8 instead of 4) -> ignored, SUSPECT kept
    res3 = analyze.run_pipeline([d_inexact], None, opts)
    d_mismatch = _disp([0, 1, 2, 3], valid=True, grid=8, seq=0)

    def rec_mismatch(cmd, out_path, **kw):
        rec_mismatch.last_status = recorder.ProgramStatus(0)
        return [d_mismatch]

    monkeypatch.setattr(recorder, "record", rec_mismatch)
    rerecord.rerecord_and_recheck("pass", res3, [d_inexact], str(tmp_path / "r3.jsonl"), _args(), opts)
    assert [f.tier for f in res3.findings if f.kind == "oob-read"] == [SUSPECT]
    assert res3.stats["rerecord:no-sig-match"] == 1


@pytest.mark.gpu
@pytest.mark.parametrize("idxs,want_code", [([0, 1, 2, 3], FINDINGS), ([1, 2, 3, 4], OK)])
def test_check_rerecords_budget_dropped_gather_end_to_end(tmp_path, monkeypatch, capsys, idxs, want_code):
    """End-to-end `airlean check` with a tiny budget that drops launch 1's snapshot:
    launch 1's generated-byte SUSPECT triggers automatic re-record with forced snapshots,
    promoting to DEFINITE (exit 1) when real idx has 0 (0-1=-1) or disappearing (exit 0)
    when real idx=[1,2,3,4]."""
    prog = f"""
import Metal, numpy as np
dev = Metal.MTLCreateSystemDefaultDevice()
src = '''
#include <metal_stdlib>
using namespace metal;
kernel void filler(device uchar* a [[buffer(0)]], uint i [[thread_position_in_grid]]) {{ a[i] = a[i]; }}
kernel void gather(device const int* idx [[buffer(0)]], device const int* x [[buffer(1)]],
                   device int* out [[buffer(2)]], uint g [[thread_position_in_grid]]) {{
  out[g] = x[idx[g] - 1];
}}
'''
lib, _ = dev.newLibraryWithSource_options_error_(src, None, None)
p_fill, _ = dev.newComputePipelineStateWithFunction_error_(lib.newFunctionWithName_("filler"), None)
p_gat, _ = dev.newComputePipelineStateWithFunction_error_(lib.newFunctionWithName_("gather"), None)
q = dev.newCommandQueue()
# Launch 0 spends the 1-byte budget so launch 1 has no snapshot on the first run
fb = dev.newBufferWithBytes_length_options_(bytes(64), 64, Metal.MTLResourceStorageModeShared)
cb = q.commandBuffer()
e = cb.computeCommandEncoder()
e.setComputePipelineState_(p_fill)
e.setBuffer_offset_atIndex_(fb, 0, 0)
e.dispatchThreads_threadsPerThreadgroup_(Metal.MTLSizeMake(1, 1, 1), Metal.MTLSizeMake(1, 1, 1))
e.endEncoding()
cb.commit()
cb.waitUntilCompleted()

ib = dev.newBufferWithBytes_length_options_(np.array({idxs!r}, dtype=np.int32).tobytes(),
                                            16, Metal.MTLResourceStorageModeShared)
xb = dev.newBufferWithBytes_length_options_(np.arange(8, dtype=np.int32).tobytes(),
                                            32, Metal.MTLResourceStorageModeShared)
ob = dev.newBufferWithLength_options_(16, Metal.MTLResourceStorageModeShared)
cb2 = q.commandBuffer()
e2 = cb2.computeCommandEncoder()
e2.setComputePipelineState_(p_gat)
e2.setBuffer_offset_atIndex_(ib, 0, 0)
e2.setBuffer_offset_atIndex_(xb, 0, 1)
e2.setBuffer_offset_atIndex_(ob, 0, 2)
e2.dispatchThreads_threadsPerThreadgroup_(Metal.MTLSizeMake(4, 1, 1), Metal.MTLSizeMake(4, 1, 1))
e2.endEncoding()
cb2.commit()
cb2.waitUntilCompleted()
"""
    real_record = recorder.record
    calls = []

    def first_tight(cmd, out_path, **kw):
        calls.append(dict(kw))
        if len(calls) == 1:
            kw["max_bytes"] = 1
        return real_record(cmd, out_path, **kw)

    monkeypatch.setattr(recorder, "record", first_tight)
    code = cli.main(["check", "-q", "--no-gpu", "--no-hazard", "--no-cache", "-c", prog])
    cap = capsys.readouterr()
    out = cap.out
    assert code == want_code, out + "\nSTDERR:\n" + cap.err
    assert len(calls) == 2 and calls[1]["keep_kernels"] == ["gather"] and calls[1]["max_bytes"] == 0
    assert "re-recording 1 generated-input SUSPECT signature(s) (gather)" in out
    if want_code == FINDINGS:
        assert "[DEFINITE] oob-read in gather" in out
    else:
        assert "no findings" in out


def test_a11_rerecord_owner_texture_benign_dismiss_and_monitor_covers(tmp_path, monkeypatch):
    """Regressions for A11: rerecord passes a dict to label_owners, dismiss_benign_races uses
    not_interpreted(origin) so textures-bound launches work, and monitor_covers does not cap
    completed leaneval monitored runs at monitorcheck's legacy limits."""
    from types import SimpleNamespace

    from airlean.dispatch import BufferBinding, Dispatch, Finding
    from airlean.lean import stageb as leanstageb

    # 1. rerecord sets owner cleanly via dict mapping (previously passed list -> AttributeError/skipped).
    d_inexact = _disp([0, 1, 2, 3], valid=False, seq=0)
    opts = analyze.Options(gpu=False, hazard=False, workers=1, diffexec_sample=0)
    res = analyze.run_pipeline([d_inexact], None, opts)
    d_exact = _disp([0, 1, 2, 3], valid=True, seq=0)
    d_exact.extra["python"] = "demo.py:7"

    def rec_exact(cmd, out_path, **kw):
        rec_exact.last_status = recorder.ProgramStatus(0)
        return [d_exact]

    monkeypatch.setattr(recorder, "record", rec_exact)
    rerecord.rerecord_and_recheck("pass", res, [d_inexact], str(tmp_path / "r.jsonl"), _args(), opts)
    promoted = [f for f in res.findings if f.kind == "oob-read"]
    assert promoted and promoted[0].details.get("owner") == "runtime-compiled source"
    assert promoted[0].details.get("python") == "demo.py:7"

    # 2. dismiss_benign_races dismisses benign races on textures-bound(unsupported) launches,
    #    while still leaving other (unsupported) launches untouched.
    d_tex = Dispatch(kernel="k_tex", origin="textures-bound(unsupported)", pid=1, seq=1)
    d_icb = Dispatch(kernel="k_icb", origin="icb(unsupported)", pid=1, seq=2)
    f_tex = Finding(kind="race", tier=SUSPECT, kernel="k_tex", message="benign",
                    witness=d_tex.key(), details={"source": "sem", "benign": True})
    f_icb = Finding(kind="race", tier=SUSPECT, kernel="k_icb", message="benign",
                    witness=d_icb.key(), details={"source": "sem", "benign": True})
    out = analyze.Analysis(findings=[f_tex, f_icb])
    reps = [
        SimpleNamespace(dispatch=d_tex, findings=[f_tex], unsupported=None, error=None),
        SimpleNamespace(dispatch=d_icb, findings=[f_icb], unsupported=None, error=None),
    ]
    analyze.dismiss_benign_races(out, [d_tex, d_icb], reps)
    assert out.dismissed == [f_tex] and out.findings == [f_icb]

    # 3. monitor_covers accepts completed leaneval monitored runs above monitorcheck's legacy caps.
    big_res = SimpleNamespace(
        monitored=True, cut_threadgroup=None, unsupported=None, findings=[],
        steps=100_000_000, threadgroups_run=[(i, 0, 0) for i in range(512)],
    )
    big_d = Dispatch(kernel="big", buffers=[BufferBinding(0, 256 << 20, alloc_length=256 << 20)])
    assert leanstageb.monitor_covers(big_res, big_d) is True
    assert leanstageb.monitor_covers(SimpleNamespace(**{**big_res.__dict__, "monitored": False}), big_d) is False
