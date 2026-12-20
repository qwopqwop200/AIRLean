"""Snapshot validity on the recorder side: a snapshot that may
not be what the kernel reads must not be marked valid. One small Metal program per rule."""
import json
from pathlib import Path

import pytest

from airlean.paths import recordings
from airlean.record.recorder import record

pytestmark = pytest.mark.gpu

OUT = recordings("test")
N = 64

PRE = '''import struct
import Metal
SRC = """
#include <metal_stdlib>
using namespace metal;
kernel void copy(device const uint* src [[buffer(0)]], device uint* dst [[buffer(1)]],
                 uint i [[thread_position_in_grid]]) { dst[i] = src[i]; }
kernel void put(device uint* dst [[buffer(0)]], constant uint& v [[buffer(1)]],
                uint i [[thread_position_in_grid]]) { dst[i] = v; }
"""
N = 64
dev = Metal.MTLCreateSystemDefaultDevice()
lib, err = dev.newLibraryWithSource_options_error_(SRC, None, None)
P = {k: dev.newComputePipelineStateWithFunction_error_(lib.newFunctionWithName_(k), None)[0]
     for k in ("copy", "put")}
q = dev.newCommandQueue()
def fill(b, v):
    b.contents().as_buffer(4 * N)[:] = struct.pack(f"<{N}I", *[v] * N)
def buf(v=0):
    b = dev.newBufferWithLength_options_(4 * N, Metal.MTLResourceStorageModeShared)
    fill(b, v)
    return b
def words(b):
    return struct.unpack(f"<{N}I", bytes(b.contents().as_buffer(4 * N)))
def launch(cb, k, *bufs, v=None, enc=None):
    e = enc or cb.computeCommandEncoder()
    e.setComputePipelineState_(P[k])
    for i, b in enumerate(bufs):
        e.setBuffer_offset_atIndex_(b, 0, i)
    if v is not None:
        e.setBytes_length_atIndex_(struct.pack("<I", v), 4, len(bufs))
    e.dispatchThreads_threadsPerThreadgroup_(Metal.MTLSizeMake(N, 1, 1), Metal.MTLSizeMake(32, 1, 1))
    if enc is None:
        e.endEncoding()
def run(*ks):
    cb = q.commandBuffer()
    for k in ks:
        launch(cb, *k)
    cb.commit()
    cb.waitUntilCompleted()
'''


def _rec(name, body, gpu=False):
    """Record PRE + body, with GPU-side snapshots or (default) with the CPU rules alone."""
    out = OUT / f"validity_{name}.jsonl"
    return record(PRE + body, out, env={"MTLREC_GPU_SNAPSHOT": str(int(gpu))}), out


def _inexact_or_gpu(b, gpu, word):
    """Without GPU-side snapshots the binding is inexact; with them it holds `word` everywhere."""
    if gpu:
        assert b.extra == {"snap": "gpu"} and b.exact() and b.data == word.to_bytes(4, "little") * N
    else:
        assert not b.data_valid


def _events(out, ev):
    with open(str(out) + ".events.jsonl") as f:
        return [e for e in map(json.loads, f) if e["ev"] == ev]


@pytest.mark.parametrize("gpu", [False, True])
def test_enqueued_command_buffer_ahead_makes_snapshots_inexact(gpu):
    """Rule 1: `a` is enqueued before `b` is encoded, so it runs first, but the program encodes
    the write into `a` only after `b`'s dispatch was encoded (ggml encodes enqueued command
    buffers in parallel). `b`'s snapshot of x is stale until `a` is committed."""
    ds, out = _rec("enqueue", '''
x, y = buf(0), buf(0)
a = q.commandBuffer()
a.enqueue()
b = q.commandBuffer()
launch(b, "copy", x, y)
b.commit()
launch(a, "put", x, v=7)
a.commit()
b.waitUntilCompleted()
assert words(y)[0] == 7, words(y)[:4]      # the GPU saw a's write
run(("copy", x, y))                         # nothing ahead: final
''', gpu)
    assert [d.kernel for d in ds] == ["copy", "put", "copy"]
    _inexact_or_gpu(ds[0].buffer(0), gpu, 7)
    assert ds[2].buffer(0).exact() and ds[2].buffer(0).data[:4] == (7).to_bytes(4, "little")
    assert len(_events(out, "enqueue")) == 1


def test_snapshot_changed_before_commit_is_invalidated():
    """Rule 2: the program writes x after encoding the dispatch that reads it and before
    committing; the GPU reads the new bytes. The re-check at commit writes a meta "invalid"
    line and the reader marks that binding inexact; the unchanged y stays exact."""
    ds, out = _rec("recheck", '''
x, y, z = buf(1), buf(2), buf(0)
cb = q.commandBuffer()
launch(cb, "copy", x, z)
launch(cb, "copy", y, z)
fill(x, 9)
cb.commit()
cb.waitUntilCompleted()
''')
    assert [d.kernel for d in ds] == ["copy", "copy"]
    assert not ds[0].buffer(0).data_valid and ds[1].buffer(0).exact()
    meta = [json.loads(line) for line in Path(str(out) + ".meta.jsonl").read_text().splitlines()]
    start = meta[0]
    assert start["requires"] == ["snapshot-validity", "blob-store", "icb-range", "mtl4-order", "aligned-chunks"]
    assert [(m["seq"], m["buffer"]) for m in meta if m["phase"] == "invalid"] == [
        (ds[0].seq, ds[0].buffer(0).buffer_id)]


@pytest.mark.parametrize("gpu", [False, True])
def test_aliasing_buffers_share_pending_memory(gpu):
    """Rule 3: b1 and b2 sit at the same offset of a placement heap. A dispatch writes b1; the
    next one reads b2 in the same command buffer, so b2's encode-time bytes are stale although
    no pending work names b2 itself."""
    ds, _ = _rec("alias", '''
hd = Metal.MTLHeapDescriptor.new()
hd.setType_(Metal.MTLHeapTypePlacement)
hd.setStorageMode_(Metal.MTLStorageModeShared)
hd.setSize_(1 << 16)
heap = dev.newHeapWithDescriptor_(hd)
b1, b2 = (heap.newBufferWithLength_options_offset_(4 * N, Metal.MTLResourceStorageModeShared, 0)
          for _ in range(2))
assert b1.gpuAddress() == b2.gpuAddress()
fill(b2, 1)
y = buf(0)
cb = q.commandBuffer()
enc = cb.computeCommandEncoder()
launch(cb, "put", b1, v=5, enc=enc)
enc.memoryBarrierWithScope_(Metal.MTLBarrierScopeBuffers)
launch(cb, "copy", b2, y, enc=enc)
enc.endEncoding()
cb.commit()
cb.waitUntilCompleted()
assert words(y)[0] == 5, words(y)[:4]
run(("copy", b2, y))
''', gpu)
    assert [d.kernel for d in ds] == ["put", "copy", "copy"]
    _inexact_or_gpu(ds[1].buffer(0), gpu, 5)
    assert ds[2].buffer(0).exact() and ds[2].buffer(0).data[:4] == (5).to_bytes(4, "little")


@pytest.mark.parametrize("gpu", [False, True])
def test_cpu_signal_is_an_ordering_event(gpu):
    """Rule 4: setSignaledValue: releases GPU work that waits for the value (the CPU wrote x
    first). The dispatch encoded behind the unsatisfied wait is inexact, and the trace has a
    host_signal event after its dispatch event."""
    ds, out = _rec("host_signal", '''
x, y = buf(0), buf(0)
ev = dev.newSharedEvent()
cb = q.commandBuffer()
cb.encodeWaitForEvent_value_(ev, 1)
launch(cb, "copy", x, y)
cb.commit()
fill(x, 3)
ev.setSignaledValue_(1)
cb.waitUntilCompleted()
assert words(y)[0] == 3, words(y)[:4]
''', gpu)
    _inexact_or_gpu(ds[0].buffer(0), gpu, 3)
    (sig,) = _events(out, "host_signal")
    (disp,) = _events(out, "dispatch")
    assert sig["value"] == 1 and sig["n"] > disp["n"]


def test_icb_commands_reset_by_a_blit_are_not_replayed():
    """Rule 5 (ICB): a blit resets command 0 on the GPU, so executing the range runs command 1
    only. The recorder must not emit command 0 from the state it saw on the CPU."""
    ds, out = _rec("icb_reset", '''
d = Metal.MTLComputePipelineDescriptor.new()
d.setComputeFunction_(lib.newFunctionWithName_("copy"))
d.setSupportIndirectCommandBuffers_(True)
p, err = dev.newComputePipelineStateWithDescriptor_options_reflection_error_(d, 0, None, None)
desc = Metal.MTLIndirectCommandBufferDescriptor.new()
desc.setCommandTypes_(Metal.MTLIndirectCommandTypeConcurrentDispatch)
desc.setInheritBuffers_(False)
desc.setInheritPipelineState_(False)
desc.setMaxKernelBufferBindCount_(2)
icb = dev.newIndirectCommandBufferWithDescriptor_maxCommandCount_options_(desc, 2, 0)
x, y = buf(1), buf(0)
for i in range(2):
    c = icb.indirectComputeCommandAtIndex_(i)
    c.setComputePipelineState_(p)
    c.setKernelBuffer_offset_atIndex_(x, 0, 0)
    c.setKernelBuffer_offset_atIndex_(y, 0, 1)
    c.concurrentDispatchThreads_threadsPerThreadgroup_(Metal.MTLSizeMake(N, 1, 1), Metal.MTLSizeMake(32, 1, 1))
cb = q.commandBuffer()
be = cb.blitCommandEncoder()
be.resetCommandsInBuffer_withRange_(icb, (0, 1))
be.endEncoding()
enc = cb.computeCommandEncoder()
for r in (x, y):
    enc.useResource_usage_(r, Metal.MTLResourceUsageRead | Metal.MTLResourceUsageWrite)
enc.executeCommandsInBuffer_withRange_(icb, (0, 2))
enc.endEncoding()
cb.commit()
cb.waitUntilCompleted()
''')
    assert [d.origin.split(" icb(")[-1] for d in ds] == ["range cmd=1 call=1)"]
    meta = [json.loads(line) for line in Path(str(out) + ".meta.jsonl").read_text().splitlines()]
    assert any("changed by a blit" in u for m in meta for u in m.get("unsupported", []))


@pytest.mark.parametrize("gpu", [False, True])
def test_io_load_destination_is_pending_until_complete(tmp_path, gpu):
    """Rule 5 (IO): an IO command buffer loads a file into the private buffer x. A dispatch
    encoded before the load completed must not snapshot x (through the recorder's own blit);
    after completion its bytes are final. (A shared x would also be caught by the commit-time
    re-hash.)"""
    data = tmp_path / "words.bin"
    data.write_bytes((4).to_bytes(4, "little") * 64)
    ds, _ = _rec("io_load", f'''
import Foundation
h, err = dev.newIOHandleWithURL_error_(Foundation.NSURL.fileURLWithPath_({str(data)!r}), None)
ioq, err = dev.newIOCommandQueueWithDescriptor_error_(Metal.MTLIOCommandQueueDescriptor.new(), None)
x, y = dev.newBufferWithLength_options_(4 * N, Metal.MTLResourceStorageModePrivate), buf(0)
io = ioq.commandBuffer()
io.loadBuffer_offset_size_sourceHandle_sourceHandleOffset_(x, 0, 4 * N, h, 0)
cb = q.commandBuffer()
launch(cb, "copy", x, y)
io.commit()
io.waitUntilCompleted()
cb.commit()
cb.waitUntilCompleted()
assert words(y)[0] == 4, words(y)[:4]
run(("copy", x, y))
''', gpu)
    assert [d.kernel for d in ds] == ["copy", "copy"]
    _inexact_or_gpu(ds[0].buffer(0), gpu, 4)
    assert ds[1].buffer(0).exact() and ds[1].buffer(0).data[:4] == (4).to_bytes(4, "little")


def test_uncommitted_command_buffer_snapshot_is_inexact():
    """#1: A dispatch encoded into a command buffer that is never committed has no `cb-checked`
    meta line, so the reader marks its bindings inexact rather than trusting encode-time bytes."""
    ds, _out = _rec("uncommitted", '''
x, x2, y = buf(5), buf(6), buf(0)
cb = q.commandBuffer()
launch(cb, "copy", x, y)
# deliberately never commit cb; run a separate committed CB on a fresh buffer
run(("copy", x2, y))
''')
    assert [d.kernel for d in ds] == ["copy", "copy"]
    assert not ds[0].buffer(0).data_valid
    assert ds[1].buffer(0).exact()


def test_private_buffer_changed_before_commit_is_invalidated():
    """#2: When MTLREC_SNAPSHOT_PRIVATE=1 snapshots a clean private buffer at encode time and
    another command buffer completes and modifies that private buffer before commit, the
    commit-time private hash re-check invalidates the stale snapshot."""
    out = OUT / "validity_private_recheck.jsonl"
    ds = record(PRE + '''
def run_put(target, val):
    c = q.commandBuffer()
    launch(c, "put", target, v=val)
    c.commit()
    c.waitUntilCompleted()
x = dev.newBufferWithLength_options_(4 * N, Metal.MTLResourceStorageModePrivate)
y = buf(0)
run_put(x, 1)
cb = q.commandBuffer()
launch(cb, "copy", x, y)
# Modify private buffer x in another CB that runs and COMPLETES before cb commits
run_put(x, 9)
cb.commit()
cb.waitUntilCompleted()
assert words(y)[0] == 9, words(y)[:4]
''', out, env={"MTLREC_GPU_SNAPSHOT": "0", "MTLREC_SNAPSHOT_PRIVATE": "1"})
    copies = [d for d in ds if d.kernel == "copy"]
    assert len(copies) == 1
    assert not copies[0].buffer(0).data_valid


def test_icb_mutated_before_commit_is_invalidated():
    """#4: Mutating an ICB on the CPU after executeCommandsInBuffer and before commit invalidates
    the encode-time ICB snapshot so the reader never treats stale commands/bindings as exact."""
    ds, _ = _rec("icb_mutated", '''
x, y, z = buf(1), buf(2), buf(0)
pdesc = Metal.MTLComputePipelineDescriptor.new()
pdesc.setComputeFunction_(lib.newFunctionWithName_("copy"))
pdesc.setSupportIndirectCommandBuffers_(True)
p_icb, _ = dev.newComputePipelineStateWithDescriptor_options_reflection_error_(pdesc, 0, None, None)
desc = Metal.MTLIndirectCommandBufferDescriptor.new()
desc.setCommandTypes_(Metal.MTLIndirectCommandTypeConcurrentDispatchThreads)
desc.setInheritBuffers_(False)
desc.setInheritPipelineState_(False)
desc.setMaxKernelBufferBindCount_(4)
icb = dev.newIndirectCommandBufferWithDescriptor_maxCommandCount_options_(desc, 1, 0)
cmd = icb.indirectComputeCommandAtIndex_(0)
cmd.setComputePipelineState_(p_icb)
cmd.setKernelBuffer_offset_atIndex_(x, 0, 0)
cmd.setKernelBuffer_offset_atIndex_(z, 0, 1)
cmd.concurrentDispatchThreads_threadsPerThreadgroup_(Metal.MTLSizeMake(N, 1, 1), Metal.MTLSizeMake(32, 1, 1))
cb = q.commandBuffer()
enc = cb.computeCommandEncoder()
enc.useResource_usage_(x, Metal.MTLResourceUsageRead)
enc.useResource_usage_(y, Metal.MTLResourceUsageRead)
enc.useResource_usage_(z, Metal.MTLResourceUsageWrite)
enc.executeCommandsInBuffer_withRange_(icb, (0, 1))
enc.endEncoding()
# Mutate ICB on CPU AFTER executeCommandsInBuffer and BEFORE commit!
cmd2 = icb.indirectComputeCommandAtIndex_(0)
cmd2.setKernelBuffer_offset_atIndex_(y, 0, 0)
cb.commit()
cb.waitUntilCompleted()
''')
    assert len(ds) == 1
    assert not ds[0].buffer(0).data_valid
    assert "icb(changed-before-commit)" in ds[0].origin
