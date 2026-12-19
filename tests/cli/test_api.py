"""The in-process API (docs/api.md): airlean.client, airlean.check / capture,
`airlean env`, the declared public names, and the recorder's exports behind them
(mtlrec_pause / resume / rotate / extent_range, airlean/record/interpose.m)."""
import json
import os
import subprocess
import sys
import textwrap

import pytest

import airlean
from airlean import api, client, paths
from airlean.dispatch import CONFIRMED, DEFINITE
from airlean.record import reader as recording


def test_public_names_resolve():
    for name in airlean.__all__:
        assert getattr(airlean, name) is not None, name
    assert airlean.check is api.check and "check" in dir(airlean)


def test_client_does_nothing_when_not_recorded():
    assert not client.running() and client.seq() is None
    client.mark("x")
    with client.region("r"), client.paused(), client.extent(0x1000, 0, 16):
        pass
    with pytest.raises(RuntimeError, match="not recorded"):
        client.rotate("/nonexistent/r.jsonl")


def test_check_and_capture_refuse_an_unrecorded_process():
    called = []
    with pytest.raises(airlean.NotRecordedError, match="airlean env"):
        airlean.check(called.append, 1)
    with pytest.raises(airlean.NotRecordedError):
        with airlean.capture():
            called.append(2)
    assert not called and not paths.recordings("api").exists()


def _meta(path, lines):
    path.write_text("".join(json.dumps(m) + "\n" for m in lines))


def test_work_recorded_elsewhere_is_a_coverage_note_not_a_gap(tmp_path):
    rec = tmp_path / "r.jsonl"
    rec.write_text("")
    _meta(tmp_path / "r.jsonl.meta.jsonl", [
        {"phase": "start", "pid": 1, "epoch": 1, "dispatches": 0, "format_version": "1.3"},
        {"phase": "mark", "pid": 1, "epoch": 1, "seq": 0, "label": recording.ROTATED_MARK + "/x/capture.jsonl"},
        {"phase": "exit", "pid": 1, "epoch": 1, "dispatches": 0},
        {"phase": "start", "pid": 1, "epoch": 2, "dispatches": 0, "format_version": "1.3"},
        {"phase": "exit", "pid": 1, "epoch": 2, "dispatches": 0}])
    imgs = recording.meta_images(rec)
    assert recording.gaps(rec, [], imgs) == []
    notes = recording.recorder_notes(imgs, recording.recorder_counts([], imgs))
    assert len(notes) == 1 and "/x/capture.jsonl" in notes[0]


def test_env_prints_the_recorder_environment(monkeypatch, tmp_path, capsys):
    from airlean import cli
    from airlean.record import recorder
    monkeypatch.setattr(recorder, "ensure_built", lambda force=False: tmp_path / "rec.dylib")
    out = tmp_path / "e" / "r.jsonl"
    assert cli.main(["env", "--out", str(out)]) == 0
    text = capsys.readouterr().out
    assert f"export MTLREC_OUT={out}" in text and f"export DYLD_INSERT_LIBRARIES={tmp_path / 'rec.dylib'}" in text
    assert f"export PYTHONPATH={recorder.PYHOOK}${{PYTHONPATH:+:$PYTHONPATH}}" in text
    assert cli.main(["env", "--out", str(tmp_path / "r.txt")]) == 2


def test_recorder_env_names_the_dylib_by_its_real_path(tmp_path):
    """dladdr gives the recorder its own path with symlinks resolved, and a child counts as
    recorded only when DYLD_INSERT_LIBRARIES holds that path: a symlinked output root (out/ ->
    elsewhere) made every recorded child look unrecorded (exit 3)."""
    from airlean.record.recorder import recorder_env
    (tmp_path / "real").mkdir()
    (tmp_path / "real" / "rec.dylib").write_bytes(b"")
    (tmp_path / "link").symlink_to(tmp_path / "real")
    env = recorder_env(tmp_path / "r.jsonl", {}, dylib=tmp_path / "link" / "rec.dylib")
    assert env["DYLD_INSERT_LIBRARIES"] == str((tmp_path / "real" / "rec.dylib").resolve())


# --------------------------------------------------------------------------- GPU

PROGRAM = """
import json, os, sys
import mlx.core as mx
import Metal, objc
import airlean
from airlean import client

src = '''
    uint i = thread_position_in_grid.x;
    out[i] = inp[i + 1] - inp[i];
'''
diff = mx.fast.metal_kernel(name="diff", input_names=["inp"], output_names=["out"], source=src)

def f(x, n):
    return diff(inputs=[x], grid=(n, 1, 1), threadgroup=(256, 1, 1),
                output_shapes=[(4096,)], output_dtypes=[mx.float32])

x = mx.arange(4096, dtype=mx.float32)
out = {"running": client.running()}
mx.eval(mx.exp(x))                              # work of the main recording
bad = airlean.check(f, x, 4096)                 # the last thread reads inp[4096]
out["bad"] = sorted((g.tier, g.kind) for g in bad.findings)
good = airlean.check(f, x, 4095)
out["good"] = [len(good.findings), good.coverage.launches, good.coverage.full, good.status.untrusted]
with airlean.capture(keep=True) as cap:
    mx.eval(mx.sin(x))
    seq = client.seq()
    with client.paused():
        mx.eval(mx.cos(x))                      # not recorded
    out["paused"] = client.seq() - seq
out["capture"] = [len(cap.findings), cap.analysis.coverage.launches, str(cap.recording)]

# a range extent on a raw Metal dispatch: the binding inside the range gets it, the other not
dev = Metal.MTLCreateSystemDefaultDevice()
lib, _ = dev.newLibraryWithSource_options_error_("kernel void k(device float *a [[buffer(0)]], device float *b [[buffer(1)]]) { a[0] = b[0]; }", None, None)
pso, _ = dev.newComputePipelineStateWithFunction_error_(lib.newFunctionWithName_("k"), None)
buf = dev.newBufferWithLength_options_(256, 0)
q = dev.newCommandQueue()
with airlean.capture(keep=True) as cap2:
    with client.extent(objc.pyobjc_id(buf), 64, 32):
        cb = q.commandBuffer(); e = cb.computeCommandEncoder()
        e.setComputePipelineState_(pso)
        e.setBuffer_offset_atIndex_(buf, 64, 0); e.setBuffer_offset_atIndex_(buf, 128, 1)
        e.dispatchThreads_threadsPerThreadgroup_((1, 1, 1), (1, 1, 1))
        e.endEncoding(); cb.commit(); cb.waitUntilCompleted()
out["extents"] = [[(b.index, b.extent, b.extent_src) for b in d.buffers]
                  for d in airlean.load_jsonl(str(cap2.recording))]
mx.eval(mx.tanh(x))                             # the main recording goes on
print("RESULT " + json.dumps(out))
"""


def _enc_without_cb(rec) -> int:
    seen, bad = set(), 0
    with open(f"{rec}.events.jsonl") as fh:
        for line in fh:
            e = json.loads(line)
            k = (e["pid"], e["epoch"])
            if e["ev"] == "cb":
                seen.add((*k, e["cb"]))
            elif e["ev"] == "enc" and (*k, e["cb"]) not in seen:
                bad += 1
    return bad


@pytest.mark.gpu
def test_check_and_capture_in_a_recorded_process(tmp_path):
    pytest.importorskip("mlx.core")
    from airlean.analyze import Options, run_pipeline
    from airlean.record.recorder import recorder_env
    main = tmp_path / "main" / "main.jsonl"
    main.parent.mkdir()
    env = recorder_env(main, dict(os.environ, AIRLEAN_OUT=str(tmp_path / "out")))
    p = subprocess.run([sys.executable, "-c", textwrap.dedent(PROGRAM)], env=env, capture_output=True,
                       text=True, timeout=300)
    lines = [x for x in p.stdout.splitlines() if x.startswith("RESULT ")]
    assert p.returncode == 0 and lines, p.stderr[-3000:]
    out = json.loads(lines[0][len("RESULT "):])
    assert out["running"]
    assert out["bad"] == [[CONFIRMED, "oob-read"], [DEFINITE, "oob-read"]]
    assert out["good"] == [0, 1, 1, []]
    assert out["paused"] == 0
    assert out["capture"][:2] == [0, 1]
    assert out["extents"] == [[[0, [64, 96], "annotation"], [1, None, None]]]
    # each piece's recording, and the main one around them, is whole: no gaps, every encoder's
    # command buffer has its line, and the main one says what went elsewhere
    cap = out["capture"][2]
    for rec in (str(main), cap):
        assert _enc_without_cb(rec) == 0, rec
    res = run_pipeline(airlean.load_jsonl(str(main)), str(main), Options(gpu=False, workers=1))
    assert res.status.untrusted == [] and res.coverage.launches == 3 and not res.findings
    assert any("4 part(s)" in n for n in res.coverage.recorder)
