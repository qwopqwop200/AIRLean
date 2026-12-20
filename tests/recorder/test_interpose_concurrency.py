"""Tests for interpose.m C11 concurrency fixes, fork_child shared-blob path, and mtlrec_rotate safety."""
from __future__ import annotations

import json
import os
import subprocess
import sys
from pathlib import Path

import pytest

from airlean.dispatch import load_jsonl
from airlean.record.recorder import ensure_built, recorder_env
from airlean.record.validate import validate

_FORK_SHARED_BLOBS_SCRIPT = """
import os, signal, struct
import Metal

SRC = '''
#include <metal_stdlib>
using namespace metal;
kernel void inc(device uint* a [[buffer(0)]], uint i [[thread_position_in_grid]]) {
    a[i] = a[i] + 1;
}
'''
dev = Metal.MTLCreateSystemDefaultDevice()
lib, err = dev.newLibraryWithSource_options_error_(SRC, None, None)
assert lib is not None, err
pso, err = dev.newComputePipelineStateWithFunction_error_(lib.newFunctionWithName_("inc"), None)
assert pso is not None, err
q = dev.newCommandQueue()
buf = dev.newBufferWithLength_options_(4096, Metal.MTLResourceStorageModeShared)
buf.contents().as_buffer(4096)[:16] = struct.pack("<4I", 1, 2, 3, 4)

def run_one():
    cb = q.commandBuffer()
    enc = cb.computeCommandEncoder()
    enc.setComputePipelineState_(pso)
    enc.setBuffer_offset_atIndex_(buf, 0, 0)
    enc.dispatchThreads_threadsPerThreadgroup_(Metal.MTLSizeMake(4, 1, 1), Metal.MTLSizeMake(4, 1, 1))
    enc.endEncoding()
    cb.commit()
    cb.waitUntilCompleted()

run_one()
pid = os.fork()
if pid == 0:
    # Child must have OS SIGUSR1 restored to SIG_DFL (not leak SIG_IGN from parent's GCD rotate source)
    os.kill(os.getpid(), signal.SIGUSR1)
    os._exit(42)
_, status = os.waitpid(pid, 0)
assert os.WIFSIGNALED(status) and os.WTERMSIG(status) == signal.SIGUSR1, f"child status={status}"
run_one()
"""

_ROTATE_FAIL_AND_CONCURRENT_SCRIPT = """
import ctypes, os, struct, sys, threading
import Metal

rot_bad, rot_good = sys.argv[1], sys.argv[2]
lib_c = ctypes.CDLL(None)
mtlrec_rotate = lib_c.mtlrec_rotate
mtlrec_rotate.argtypes = [ctypes.c_char_p]
mtlrec_rotate.restype = ctypes.c_int

SRC = '''
#include <metal_stdlib>
using namespace metal;
kernel void copy_v(device uint* a [[buffer(0)]], constant uint& v [[buffer(1)]],
                   uint i [[thread_position_in_grid]]) {
    if (i < 4) a[i] = v + i;
}
'''
dev = Metal.MTLCreateSystemDefaultDevice()
lib, err = dev.newLibraryWithSource_options_error_(SRC, None, None)
assert lib is not None, err
pso, err = dev.newComputePipelineStateWithFunction_error_(lib.newFunctionWithName_("copy_v"), None)
assert pso is not None, err
q = dev.newCommandQueue()
shared_buf = dev.newBufferWithLength_options_(256, Metal.MTLResourceStorageModeShared)
shared_ev = dev.newSharedEvent()

def run_threads(base_v):
    errs = []
    def worker(tid):
        try:
            for step in range(4):
                shared_ev.setSignaledValue_(base_v * 100 + tid * 10 + step + 1)
                _ = shared_ev.signaledValue()
                _ = shared_ev.signaledValue()
                cb = q.commandBuffer()
                enc = cb.computeCommandEncoder()
                enc.setComputePipelineState_(pso)
                enc.setBuffer_offset_atIndex_(shared_buf, 0, 0)
                val = struct.pack("<I", base_v + tid)
                enc.setBytes_length_atIndex_(val, 4, 1)
                enc.dispatchThreads_threadsPerThreadgroup_(Metal.MTLSizeMake(4, 1, 1), Metal.MTLSizeMake(4, 1, 1))
                enc.endEncoding()
                cb.commit()
                cb.waitUntilCompleted()
        except BaseException as exc:
            errs.append(exc)
    threads = [threading.Thread(target=worker, args=(t,)) for t in range(4)]
    for t in threads:
        t.start()
    for t in threads:
        t.join()
    assert not errs, errs

run_threads(1)
# Failed rotation must return -3 and leave the current recording intact
rc_bad = mtlrec_rotate(rot_bad.encode())
assert rc_bad == -3, f"expected -3, got {rc_bad}"
run_threads(2)

# Successful rotation must re-emit the shared buffer event once in the new segment
rc_ok = mtlrec_rotate(rot_good.encode())
assert rc_ok == 0, f"expected 0, got {rc_ok}"
run_threads(3)
"""


def _read_events(rec: Path) -> list[dict]:
    ev_path = Path(f"{rec}.events.jsonl")
    return [json.loads(line) for line in ev_path.read_text(encoding="utf-8").splitlines() if line.strip()]


@pytest.mark.gpu
def test_fork_child_preserves_shared_blobs_and_restores_sigusr1(tmp_path: Path):
    """fork_child must reopen g_shared_blobs_path (not create <out>.blobs) and restore SIGUSR1."""
    dylib = ensure_built()
    out = tmp_path / "rec.jsonl"
    shared_blobs = tmp_path / "shared.blobs"
    env = recorder_env(out, os.environ.copy(), dylib=dylib, snapshot=True)
    env["MTLREC_BLOB_FILE"] = str(shared_blobs)

    res = subprocess.run(
        [sys.executable, "-c", _FORK_SHARED_BLOBS_SCRIPT],
        env=env,
        capture_output=True,
        text=True,
        timeout=30,
    )
    assert res.returncode == 0, (res.stdout, res.stderr)
    assert shared_blobs.is_file() and shared_blobs.stat().st_size > 0
    assert not Path(f"{out}.blobs").exists(), "fork_child created a stray <out>.blobs instead of using MTLREC_BLOB_FILE"

    v = validate(str(out))
    assert not v.problems and not v.gaps, (v.problems, v.gaps)
    ds = load_jsonl(str(out))
    assert len(ds) == 2


@pytest.mark.gpu
def test_rotate_failure_preserves_recording_and_concurrent_events(tmp_path: Path):
    """Failed mtlrec_rotate leaves existing files intact; concurrent buffer/event hooks emit cleanly."""
    dylib = ensure_built()
    rec1 = tmp_path / "seg1.jsonl"
    rec2 = tmp_path / "seg2.jsonl"
    bad_target = tmp_path / "no_such_dir" / "bad.jsonl"
    env = recorder_env(rec1, os.environ.copy(), dylib=dylib, snapshot=True)

    res = subprocess.run(
        [sys.executable, "-c", _ROTATE_FAIL_AND_CONCURRENT_SCRIPT, str(bad_target), str(rec2)],
        env=env,
        capture_output=True,
        text=True,
        timeout=60,
    )
    assert res.returncode == 0, (res.stdout, res.stderr)

    for rec, expected_min in ((rec1, 32), (rec2, 16)):
        v = validate(str(rec))
        assert not v.problems and not v.gaps, (rec, v.problems, v.gaps)
        ds = load_jsonl(str(rec))
        assert len(ds) == expected_min

        events = _read_events(rec)
        # Each buffer uid must have at most one "buffer" event per recording generation
        buf_uids = [e["uid"] for e in events if e.get("ev") == "buffer"]
        assert len(buf_uids) >= 1
        assert len(buf_uids) == len(set(buf_uids)), f"duplicate buffer events in {rec}: {buf_uids}"

        # host_event values emitted by concurrent signaledValue polling must be strictly increasing per event
        seen_by_ev: dict[int, list[int]] = {}
        for e in events:
            if e.get("ev") == "host_event" and "via" not in e:
                seen_by_ev.setdefault(e["event"], []).append(e["value"])
        assert seen_by_ev, f"expected host_event entries in {rec}"
        for ev_id, vals in seen_by_ev.items():
            assert vals == sorted(set(vals)), f"non-monotonic or duplicate host_event values for {ev_id}: {vals}"


@pytest.mark.gpu
def test_torn_meta_tail_truncation_emits_meta_write_failed(tmp_path: Path):
    """When append_locked truncates a torn non-newline meta.jsonl tail left by a crashed writer,
    g_meta_lost is flagged so the exit sequence emits a `write-failed` note for `meta`."""
    dylib = ensure_built()
    rec = tmp_path / "torn_meta.jsonl"
    meta = Path(str(rec) + ".meta.jsonl")
    meta.write_text('{"phase":"table-changed","truncated":true')  # no trailing newline

    env = recorder_env(rec, os.environ.copy(), dylib=dylib, snapshot=True)
    res = subprocess.run(
        [sys.executable, "-c", "import Metal; Metal.MTLCreateSystemDefaultDevice()"],
        env=env, capture_output=True, text=True, timeout=60,
    )
    assert res.returncode == 0, (res.stdout, res.stderr)
    lines = [json.loads(ln) for ln in meta.read_text().splitlines() if ln.strip()]
    assert any(
        ln.get("phase") == "note" and ln.get("what") == "write-failed" and ln.get("file") == "meta"
        for ln in lines
    ), lines
