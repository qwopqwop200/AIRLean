"""GPU-side input snapshots: a binding whose bytes are not final
at encode time is copied on the GPU right before its dispatch, so its snapshot is what the
kernel read. One small Metal program per property."""
import json
import subprocess
import sys

import pytest
from test_snapshot_validity import PRE

from airlean.hazard.bindings import untaint
from airlean.paths import recordings
from airlean.record.reader import open_store
from airlean.record.recorder import record

pytestmark = pytest.mark.gpu

OUT = recordings("test")

# PRE with an in-place kernel and buffers of any size and storage
GPRE = PRE.replace('''kernel void put(''', '''kernel void inc(device uint* x [[buffer(0)]], uint i [[thread_position_in_grid]]) { x[i] += 1; }
kernel void put(''').replace('for k in ("copy", "put")', 'for k in ("copy", "put", "inc")') + '''
def raw(n, seed, storage=Metal.MTLResourceStorageModeShared):
    data = bytes((seed + 7 * i) % 251 for i in range(n))
    b = dev.newBufferWithBytes_length_options_(data, n, Metal.MTLResourceStorageModeShared)
    if storage == Metal.MTLResourceStorageModeShared:
        return b
    p = dev.newBufferWithLength_options_(n, storage)
    cb = q.commandBuffer()
    e = cb.blitCommandEncoder()
    e.copyFromBuffer_sourceOffset_toBuffer_destinationOffset_size_(b, 0, p, 0, n)
    e.endEncoding()
    cb.commit()
    cb.waitUntilCompleted()
    return p
'''


def _rec(name, body, **env):
    out = OUT / f"gpusnap_{name}.jsonl"
    ds = record(GPRE + body, out, env={k: str(v) for k, v in env.items()})
    return ds, out


def _side(out, suffix):
    with open(f"{out}.{suffix}.jsonl") as f:
        return [json.loads(line) for line in f]


def test_gpu_snapshot_holds_what_the_dispatch_read():
    """In one command buffer, `inc` reads x after `put` wrote it and writes it in place; `copy`
    reads it after `inc`. Their encode-time CPU bytes are stale, the GPU copies are what each
    kernel read. The program's results are those of a run without the recorder, and the copies
    are neither dispatches, events nor counted calls."""
    body = '''
x, y = buf(1), buf(0)
cb = q.commandBuffer()
launch(cb, "put", x, v=7)
launch(cb, "inc", x)
launch(cb, "copy", x, y)
cb.commit()
cb.waitUntilCompleted()
print(words(x)[:2], words(y)[:2])
'''
    plain = subprocess.run([sys.executable, "-c", GPRE + body], capture_output=True, text=True, check=True, timeout=120)
    ds, out = _rec("serial", body)
    assert record.last_stdout == plain.stdout == "(8, 8) (8, 8)\n"
    assert [d.kernel for d in ds] == ["put", "inc", "copy"]
    for d, v in ((ds[1], 7), (ds[2], 8)):
        x = d.buffer(0)
        assert x.extra == {"snap": "gpu"} and x.exact() and x.data == v.to_bytes(4, "little") * 64
    assert [(g["seq"], g["status"]) for g in _side(out, "gpu")] == [(1, 4), (2, 4)]
    assert [e["ev"] for e in _side(out, "events")].count("dispatch") == 3
    (start,) = [m for m in _side(out, "meta") if m["phase"] == "exit"]
    assert start["counts"]["dispatchThreads:threadsPerThreadgroup:"] == 3
    assert "dispatchThreadgroups:threadsPerThreadgroup:" not in start["counts"]


def test_gpu_and_cpu_snapshots_agree():
    """MTLREC_GPU_SNAPSHOT=2 copies valid CPU snapshots on the GPU too: every one is equal byte
    for byte, for aligned and unaligned offsets, odd sizes, data_before and a private buffer."""
    ds, out = _rec("check", '''
a, b, p = raw(4099, 1), raw(4096, 2), raw(1000, 3, Metal.MTLResourceStorageModePrivate)
d = buf(0)
cb = q.commandBuffer()
for src, off in ((a, 0), (a, 12), (b, 16), (b, 4004), (p, 4), (p, 0)):
    e = cb.computeCommandEncoder()
    e.setComputePipelineState_(P["copy"])
    e.setBuffer_offset_atIndex_(src, off, 0)
    e.setBuffer_offset_atIndex_(d, 0, 1)
    e.dispatchThreads_threadsPerThreadgroup_(Metal.MTLSizeMake(1, 1, 1), Metal.MTLSizeMake(1, 1, 1))
    e.endEncoding()
    cb.commit()
    cb.waitUntilCompleted()
    cb = q.commandBuffer()
''', MTLREC_GPU_SNAPSHOT=2)
    blobs = open_store(out)
    gpu = {(g["seq"], g["buffer"]): (g["start"], blobs.read(bytes.fromhex(g["blob"]), 0, g["len"]))
           for g in _side(out, "gpu")}
    n = 0
    for d in ds:
        for b in d.buffers:
            assert b.exact() and "snap" not in b.extra
            start, data = gpu[(d.seq, b.buffer_id)]
            assert data[b.offset - start:] == b.data
            assert (data[:b.offset] if start == 0 and b.offset else None) == b.data_before
            n += 1
    assert n == 12 and any(b.data_before for d in ds for b in d.buffers)


def test_concurrent_encoder_copies_are_ordered_before_their_dispatch():
    """A concurrent encoder: `inc` reads and writes x in place, so the recorder's barrier after
    the copy keeps the copy ahead of it (the copy holds 7, not 8). The two `copy` dispatches after
    the next barrier run unordered with each other: their GPU lines name each other, and their
    snapshots are read as not valid, until their AIR shows neither writes x. Results are those of a run without the recorder."""
    body = '''
x, y, z = buf(1), buf(0), buf(0)
cb = q.commandBuffer()
enc = cb.computeCommandEncoderWithDispatchType_(Metal.MTLDispatchTypeConcurrent)
launch(cb, "put", x, v=7, enc=enc)
enc.memoryBarrierWithScope_(Metal.MTLBarrierScopeBuffers)
launch(cb, "inc", x, enc=enc)
enc.memoryBarrierWithScope_(Metal.MTLBarrierScopeBuffers)
launch(cb, "copy", x, y, enc=enc)
launch(cb, "copy", x, z, enc=enc)
enc.endEncoding()
cb.commit()
cb.waitUntilCompleted()
print(words(x)[:2], words(y)[:2], words(z)[:2])
'''
    plain = subprocess.run([sys.executable, "-c", GPRE + body], capture_output=True, text=True, check=True, timeout=120)
    ds, out = _rec("concurrent", body)
    assert record.last_stdout == plain.stdout == "(8, 8) (8, 8) (8, 8)\n"
    inc, c1, c2 = (d.buffer(0) for d in ds[1:])
    assert inc.exact() and inc.data == (7).to_bytes(4, "little") * 64 and "unordered" not in inc.extra
    for b, other in ((c1, 3), (c2, 2)):
        assert not b.data_valid and b.extra["unordered"] == [other]
        assert b.data == (8).to_bytes(4, "little") * 64
    assert {g["seq"]: g.get("unordered") for g in _side(out, "gpu")} == {1: None, 2: [3], 3: [2]}
    # R1c: each copy kernel declares x read-only and writes only its own output
    assert untaint(ds, out) == 2 and c1.exact() and c2.exact()
    assert sum(e["ev"] == "barrier" for e in _side(out, "events")) == 2    # the program's only


ICB = '''
d = Metal.MTLComputePipelineDescriptor.new()
d.setComputeFunction_(lib.newFunctionWithName_("copy"))
d.setSupportIndirectCommandBuffers_(True)
ip = dev.newComputePipelineStateWithDescriptor_options_reflection_error_(d, 0, None, None)[0]
desc = Metal.MTLIndirectCommandBufferDescriptor.new()
desc.setCommandTypes_(Metal.MTLIndirectCommandTypeConcurrentDispatch)
desc.setInheritBuffers_(False)
desc.setInheritPipelineState_(False)
desc.setMaxKernelBufferBindCount_(2)
icb = dev.newIndirectCommandBufferWithDescriptor_maxCommandCount_options_(desc, 2, 0)
x, y, z = buf(1), buf(0), buf(0)
for i, out in enumerate((y, z)):
    c = icb.indirectComputeCommandAtIndex_(i)
    c.setComputePipelineState_(ip)
    c.setKernelBuffer_offset_atIndex_(x, 0, 0)
    c.setKernelBuffer_offset_atIndex_(out, 0, 1)
    c.concurrentDispatchThreads_threadsPerThreadgroup_(Metal.MTLSizeMake(N, 1, 1), Metal.MTLSizeMake(32, 1, 1))
cb = q.commandBuffer()
enc = cb.computeCommandEncoder()
launch(cb, "put", x, v=7, enc=enc)
for r in (x, y, z):
    enc.useResource_usage_(r, Metal.MTLResourceUsageRead | Metal.MTLResourceUsageWrite)
enc.executeCommandsInBuffer_withRange_(icb, (0, 2))
enc.endEncoding()
cb.commit()
cb.waitUntilCompleted()
print(words(x)[:2], words(y)[:2], words(z)[:2])
'''


def test_icb_command_bindings_get_gpu_snapshots():
    """`put` writes x in the serial encoder that then runs both commands of an
    indirect command buffer in one call, each copying x. Their encode-time CPU bytes of x are
    stale; the GPU copies, taken before the call, hold 7. The two commands run unordered, so each
    copy names the other until their AIR shows neither writes x (nor z, which the second command
    binds after the first made it resident); y, which the first writes, stays inexact for the
    second. Results are those of a run without the recorder."""
    plain = subprocess.run([sys.executable, "-c", GPRE + ICB], capture_output=True, text=True, check=True, timeout=120)
    ds, out = _rec("icb", ICB)
    assert record.last_stdout == plain.stdout == "(7, 7) (7, 7) (7, 7)\n"
    assert [d.kernel for d in ds] == ["put", "copy", "copy"]
    c1, c2 = (d.buffer(0) for d in ds[1:])
    for b, other in ((c1, 2), (c2, 1)):
        assert not b.data_valid and b.extra.get("snap") == "gpu" and b.extra.get("unordered") == [other]
        assert b.data == (7).to_bytes(4, "little") * 64
    assert untaint(ds, out) == 3 and c1.exact() and c2.exact()
    assert ds[2].buffer(1).exact() and not ds[2].resources[0].data_valid
    assert sum(e["ev"] == "dispatch" for e in _side(out, "events")) == 3
