"""Synthetic Metal programs (PyObjC) for tests/hazard/test_hazard.py: each is Python source that the
recorder runs; they exercise inter-dispatch ordering (barriers, fences, events, encoder types,
hazard tracking), launch limits and command buffer status."""

PRE = r'''
import struct, numpy as np, Metal as M
dev = M.MTLCreateSystemDefaultDevice(); q = dev.newCommandQueue()
SRC = """#include <metal_stdlib>
using namespace metal;
kernel void writer(device uint* x [[buffer(0)]], constant uint& off [[buffer(1)]],
                   uint i [[thread_position_in_grid]]) { x[i + off] = (i + off) * 3u + 1u; }
kernel void same(device uint* x [[buffer(0)]], constant uint& off [[buffer(1)]],
                 uint i [[thread_position_in_grid]]) { x[i + off] = 5u; }
kernel void reader(device const uint* x [[buffer(0)]], device uint* y [[buffer(1)]],
                   constant uint& off [[buffer(2)]], uint i [[thread_position_in_grid]]) { y[i] = x[i + off] + 7u; }
kernel void gated(device uint* x [[buffer(0)]], constant uint& off [[buffer(1)]],
                  uint i [[thread_position_in_grid]]) { if (i > 0 && x[0] == 0u) x[i + off] = 1u; }
"""
lib, err = dev.newLibraryWithSource_options_error_(SRC, None, None)
assert lib is not None, err
def pso(name, max_total=0):
    fn = lib.newFunctionWithName_(name)
    if not max_total:
        return dev.newComputePipelineStateWithFunction_error_(fn, None)[0]
    d = M.MTLComputePipelineDescriptor.new(); d.setComputeFunction_(fn); d.setMaxTotalThreadsPerThreadgroup_(max_total)
    return dev.newComputePipelineStateWithDescriptor_options_reflection_error_(d, 0, None, None)[0]
TRK = M.MTLResourceStorageModeShared
UNTR = M.MTLResourceStorageModeShared | M.MTLResourceHazardTrackingModeUntracked
def buf(n, opt=TRK, heap=None):
    b = heap.newBufferWithLength_options_(n, opt) if heap is not None else dev.newBufferWithLength_options_(n, opt)
    b.contents().as_buffer(n)[:] = bytes(n); return b
def disp(enc, p, bufs, n, off=0, tpt=256):
    enc.setComputePipelineState_(p)
    for i, b in enumerate(bufs): enc.setBuffer_offset_atIndex_(b, 0, i)
    enc.setBytes_length_atIndex_(struct.pack("<I", off), 4, len(bufs))
    enc.dispatchThreads_threadsPerThreadgroup_(M.MTLSizeMake(n, 1, 1), M.MTLSizeMake(tpt, 1, 1))
N = 8192        # the ordering checker interprets every thread of a candidate pair
W, R, S = pso("writer"), pso("reader"), pso("same")
'''


def concurrent(between: str = "", untracked: bool = False, n: str = "N") -> str:
    """writer(x) then reader(x -> y) in one concurrent compute encoder; `between` is code run
    between the two dispatches (a barrier, ...), with `enc`, `x`, `y` in scope."""
    return PRE + f'''
x = buf(4 * {n}, {"UNTR" if untracked else "TRK"}); y = buf(4 * {n}, {"UNTR" if untracked else "TRK"})
cb = q.commandBuffer(); enc = cb.computeCommandEncoderWithDispatchType_(M.MTLDispatchTypeConcurrent)
disp(enc, W, [x], {n})
{between}
disp(enc, R, [x, y], {n})
enc.endEncoding(); cb.commit(); cb.waitUntilCompleted()
'''


SERIAL = PRE + '''
x = buf(4 * N); y = buf(4 * N)
cb = q.commandBuffer(); enc = cb.computeCommandEncoderWithDispatchType_(M.MTLDispatchTypeSerial)
disp(enc, W, [x], N); disp(enc, R, [x, y], N)
enc.endEncoding(); cb.commit(); cb.waitUntilCompleted()
'''

READ_READ = PRE + '''
x = buf(4 * N); y = buf(4 * N); z = buf(4 * N)
cb = q.commandBuffer(); enc = cb.computeCommandEncoderWithDispatchType_(M.MTLDispatchTypeConcurrent)
disp(enc, R, [x, y], N); disp(enc, R, [x, z], N)
enc.endEncoding(); cb.commit(); cb.waitUntilCompleted()
'''

# two writers on disjoint halves of one buffer (complete access sets: 32 threadgroups each)
DISJOINT = PRE + '''
n = 8192; x = buf(4 * 2 * n)
cb = q.commandBuffer(); enc = cb.computeCommandEncoderWithDispatchType_(M.MTLDispatchTypeConcurrent)
disp(enc, W, [x], n, off=0); disp(enc, W, [x], n, off=n)
enc.endEncoding(); cb.commit(); cb.waitUntilCompleted()
'''

SAME_VALUE = PRE + '''
n = 8192; x = buf(4 * n)
cb = q.commandBuffer(); enc = cb.computeCommandEncoderWithDispatchType_(M.MTLDispatchTypeConcurrent)
disp(enc, S, [x], n); disp(enc, S, [x], n)
enc.endEncoding(); cb.commit(); cb.waitUntilCompleted()
'''


def icb(barrier: bool, serial: bool = False, calls: int = 1) -> str:
    """writer(x) then reader(x -> y) as the two commands of one indirect command buffer, run in
    a concurrent (or `serial`) compute encoder by one executeCommandsInBuffer call (or two, one
    command each); with `barrier` the reader command has setBarrier. The reader takes no offset:
    its GPU snapshots run unordered with the writer, so an offset read from one is unknown."""
    return PRE + f'''
n = 8192; x = buf(4 * n); y = buf(4 * n); off = buf(4)
lib0 = dev.newLibraryWithSource_options_error_("""kernel void reader0(device const uint* x [[buffer(0)]],
    device uint* y [[buffer(1)]], uint i [[thread_position_in_grid]]) {{ y[i] = x[i] + 7u; }}""", None, None)[0]
def ipso(fn):
    d = M.MTLComputePipelineDescriptor.new()
    d.setComputeFunction_((lib0 if fn == "reader0" else lib).newFunctionWithName_(fn))
    d.setSupportIndirectCommandBuffers_(True)
    return dev.newComputePipelineStateWithDescriptor_options_reflection_error_(d, 0, None, None)[0]
desc = M.MTLIndirectCommandBufferDescriptor.new()
desc.setCommandTypes_(M.MTLIndirectCommandTypeConcurrentDispatch)
desc.setInheritBuffers_(False); desc.setInheritPipelineState_(False); desc.setMaxKernelBufferBindCount_(3)
icb = dev.newIndirectCommandBufferWithDescriptor_maxCommandCount_options_(desc, 2, 0)
for i, (fn, bufs) in enumerate((("writer", [x, off]), ("reader0", [x, y]))):
    c = icb.indirectComputeCommandAtIndex_(i); c.setComputePipelineState_(ipso(fn))
    for k, b in enumerate(bufs): c.setKernelBuffer_offset_atIndex_(b, 0, k)
    if i == 1 and {barrier}: c.setBarrier()
    c.concurrentDispatchThreads_threadsPerThreadgroup_(M.MTLSizeMake(n, 1, 1), M.MTLSizeMake(256, 1, 1))
cb = q.commandBuffer()
enc = cb.computeCommandEncoderWithDispatchType_(M.MTLDispatchType{"Serial" if serial else "Concurrent"})
for r in (x, y, off): enc.useResource_usage_(r, M.MTLResourceUsageRead | M.MTLResourceUsageWrite)
for rg in ([(0, 2)] if {calls} == 1 else [(0, 1), (1, 1)]): enc.executeCommandsInBuffer_withRange_(icb, rg)
enc.endEncoding(); cb.commit(); cb.waitUntilCompleted()
'''


def two_encoders(fence: bool) -> str:
    return PRE + f'''
x = buf(4 * N, UNTR); y = buf(4 * N, UNTR)
cb = q.commandBuffer()
e1 = cb.computeCommandEncoder(); disp(e1, W, [x], N)
f = dev.newFence()
{"e1.updateFence_(f)" if fence else ""}
e1.endEncoding()
e2 = cb.computeCommandEncoder()
{"e2.waitForFence_(f)" if fence else ""}
disp(e2, R, [x, y], N); e2.endEncoding(); cb.commit(); cb.waitUntilCompleted()
'''


def two_cbs(sync: str, untracked: bool = True, heap: bool = False) -> str:
    """writer in CB1, reader in CB2 of the same queue. sync: '' | 'event' | 'wait' |
    'fence' (cross command buffer fence) | 'queue2' (CB2 on another queue, no sync)."""
    mode = "UNTR" if untracked else "TRK"
    alloc = ("hd = M.MTLHeapDescriptor.new(); hd.setSize_(16 * N); hd.setStorageMode_(M.MTLStorageModeShared); hp = dev.newHeapWithDescriptor_(hd)\n"
             "x = buf(4 * N, TRK, heap=hp); y = buf(4 * N, TRK, heap=hp)") if heap else \
        f"x = buf(4 * N, {mode}); y = buf(4 * N, {mode})"
    q2 = "dev.newCommandQueue()" if sync == "queue2" else "q"
    return PRE + f'''
{alloc}
q2 = {q2}
ev = dev.newEvent(); f = dev.newFence()
cb1 = q.commandBuffer(); e1 = cb1.computeCommandEncoder(); disp(e1, W, [x], N)
{"e1.updateFence_(f)" if sync == "fence" else ""}
e1.endEncoding()
{"cb1.encodeSignalEvent_value_(ev, 1)" if sync == "event" else ""}
{"cb1.commit(); cb1.waitUntilCompleted()" if sync == "wait" else ""}
cb2 = q2.commandBuffer()
{"cb2.encodeWaitForEvent_value_(ev, 1)" if sync == "event" else ""}
e2 = cb2.computeCommandEncoder()
{"e2.waitForFence_(f)" if sync == "fence" else ""}
disp(e2, R, [x, y], N); e2.endEncoding()
{"" if sync == "wait" else "cb1.commit()"}
cb2.commit(); cb2.waitUntilCompleted(); cb1.waitUntilCompleted()
'''


def blit_fill_then_read(sync: str = "") -> str:
    return PRE + f'''
x = buf(4 * N, UNTR); y = buf(4 * N, UNTR)
cb1 = q.commandBuffer(); b = cb1.blitCommandEncoder(); b.fillBuffer_range_value_(x, (0, 4 * N), 9); b.endEncoding()
{"cb1.commit(); cb1.waitUntilCompleted()" if sync == "wait" else ""}
cb2 = q.commandBuffer(); e2 = cb2.computeCommandEncoder(); disp(e2, R, [x, y], N); e2.endEncoding()
{"" if sync == "wait" else "cb1.commit()"}
cb2.commit(); cb2.waitUntilCompleted(); cb1.waitUntilCompleted()
'''


def over_limit(tpt: int, max_total: int = 256, kernel: str = "writer") -> str:
    """`gated` writes only while x[0] is 0: on sentinel bytes it writes nothing even when run."""
    return PRE + f'''
P = pso("{kernel}", max_total={max_total})
x = buf(4 * 8192)
cb = q.commandBuffer(); enc = cb.computeCommandEncoder()
disp(enc, P, [x], 8192, tpt={tpt})
enc.endEncoding(); cb.commit(); cb.waitUntilCompleted()
print("written", int(np.frombuffer(bytes(x.contents().as_buffer(4 * 8192)), np.uint32).astype(bool).sum()))
'''

# x stays bound at index 5 (the reader does not declare it: stale encoder state)
STALE_BINDING = PRE + '''
x = buf(4 * N); y = buf(4 * N); z = buf(4 * N)
cb = q.commandBuffer(); enc = cb.computeCommandEncoderWithDispatchType_(M.MTLDispatchTypeConcurrent)
disp(enc, W, [x], N)
enc.setBuffer_offset_atIndex_(x, 0, 5)
disp(enc, R, [y, z], N)
enc.endEncoding(); cb.commit(); cb.waitUntilCompleted()
'''
