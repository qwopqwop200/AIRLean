"""Q11 inter-dispatch ordering and launch limits (airlean/hazard/).

ordering(): which host-side constructs order two dispatches on Apple M4? A slow writer (each
thread spins, then writes x[i]) is followed by a fast reader (y[i] = x[i]); a run is "stale"
when some y[i] differs from the final x[i], i.e. the reader ran before the writer finished.
Configurations: concurrent compute encoder without / with barriers (buffer scope, texture
scope, resource list), serial encoder, two encoders of one command buffer with / without a
fence, two command buffers of one queue, two queues; buffers tracked or untracked.

ordering_blits(): the same question for a blit (copy or fill) and a compute pass in two command
buffers of one queue or of two queues, the blit second or first.

tracked_pass_edge(): docs/apple-gpu.md section 6. Two command buffers of one queue share a tracked buffer T;
the first slowly writes an untracked buffer U, the second reads U: is U ever stale, i.e. does
the dependency Metal inserts for T order the passes as a whole?

limits(): what the GPU does with launches over the pipeline / device limits (threads per
threadgroup over maxTotalThreadsPerThreadgroup, over 1024, threadgroup memory over 32 KiB).

gpu_error(): what a command buffer that faults reports (status, error domain / code / text).
"""
from __future__ import annotations

import os
import struct
import time

import numpy as np

from eval.research.harness import gpu

HDR = "#include <metal_stdlib>\nusing namespace metal;\n"
SRC = HDR + r"""
kernel void slow_write(device uint* x [[buffer(0)]], constant uint& iters [[buffer(1)]],
                       uint i [[thread_position_in_grid]]) {
  uint v = i + 1u;
  for (uint k = 0; k < iters; ++k) v = v * 1664525u + 1013904223u;
  x[i] = v | 1u;
}
kernel void copy_read(device const uint* x [[buffer(0)]], device uint* y [[buffer(1)]],
                      uint i [[thread_position_in_grid]]) {
  y[i] = x[i];
}
kernel void slow_write2(device uint* t [[buffer(0)]], device uint* u [[buffer(1)]],
                        constant uint& iters [[buffer(2)]], uint i [[thread_position_in_grid]]) {
  uint v = i + 1u;
  for (uint k = 0; k < iters; ++k) v = v * 1664525u + 1013904223u;
  t[i] = v | 1u;
  u[i] = v | 1u;
}
kernel void slow_read_write(device const uint* t [[buffer(0)]], device uint* u [[buffer(1)]],
                            constant uint& iters [[buffer(2)]], uint i [[thread_position_in_grid]]) {
  uint v = i + 1u + t[i];                       // t is all zero
  for (uint k = 0; k < iters; ++k) v = v * 1664525u + 1013904223u;
  u[i] = v | 1u;
}
kernel void slow_bound_write(device uint* t [[buffer(0)]], device uint* u [[buffer(1)]],
                             constant uint& iters [[buffer(2)]], uint i [[thread_position_in_grid]]) {
  uint v = i + 1u;
  for (uint k = 0; k < iters; ++k) v = v * 1664525u + 1013904223u;
  if (v == 0u && iters == 0u) t[i] = 1u;        // never taken: t stays unwritten
  u[i] = v | 1u;
}
kernel void fast_write(device uint* t [[buffer(0)]], uint i [[thread_position_in_grid]]) {
  t[i] = i | 1u;
}
kernel void slow_read(device const uint* x [[buffer(0)]], device uint* y [[buffer(1)]],
                      constant uint& iters [[buffer(2)]], uint i [[thread_position_in_grid]]) {
  uint v = i + 1u;
  for (uint k = 0; k < iters; ++k) v = v * 1664525u + 1013904223u;
  y[i] = x[v == 0xFFFFFFFFu ? 0u : i];          // the load cannot move above the loop
}
kernel void count_threads(device atomic_uint* c [[buffer(0)]], device uint* o [[buffer(1)]],
                          uint lid [[thread_index_in_threadgroup]],
                          uint3 tpt [[threads_per_threadgroup]]) {
  atomic_fetch_add_explicit(&c[0], 1u, memory_order_relaxed);
  atomic_fetch_max_explicit(&c[1], lid, memory_order_relaxed);
  if (lid == 0) { o[0] = tpt.x; o[1] = tpt.y; o[2] = tpt.z; }
}
kernel void tg_fill(device uint* o [[buffer(0)]], constant uint& n [[buffer(1)]],
                    threadgroup uint* t [[threadgroup(0)]], uint tg [[threadgroup_position_in_grid]],
                    uint lid [[thread_index_in_threadgroup]], uint nt [[threads_per_threadgroup]]) {
  for (uint k = lid; k < n; k += nt) t[k] = k * 2654435761u + tg;
  threadgroup_barrier(mem_flags::mem_threadgroup);
  uint bad = 0;
  for (uint k = lid; k < n; k += nt) { uint j = n - 1 - k; bad += (t[j] != j * 2654435761u + tg); }
  o[tg * nt + lid] = bad;
}
kernel void tg_fill_static(device uint* o [[buffer(0)]], constant uint& n [[buffer(1)]],
                           threadgroup uint* t [[threadgroup(0)]],
                           uint lid [[thread_index_in_threadgroup]], uint nt [[threads_per_threadgroup]]) {
  threadgroup uint s[4096];                       // 16 KiB static
  for (uint k = lid; k < 4096; k += nt) s[k] = ~k;
  for (uint k = lid; k < n; k += nt) t[k] = k * 2654435761u;
  threadgroup_barrier(mem_flags::mem_threadgroup);
  uint bad = 0;
  for (uint k = lid; k < n; k += nt) { uint j = n - 1 - k; bad += (t[j] != j * 2654435761u); }
  for (uint k = lid; k < 4096; k += nt) bad += (s[4095 - k] != ~(4095 - k));
  o[lid] = bad;
}
kernel void wild_store(device uint* o [[buffer(0)]], constant ulong& addr [[buffer(1)]],
                       uint i [[thread_position_in_grid]]) {
  device uint* p = (device uint*)addr;
  p[i] = i;
  o[i] = 1;
}
"""

N = 1 << 16
ITERS = 4000


def _buf(g, n, untracked):
    M = g.M
    opt = M.MTLResourceStorageModeShared
    if untracked:
        opt |= M.MTLResourceHazardTrackingModeUntracked
    b = g.dev.newBufferWithLength_options_(n, opt)
    b.contents().as_buffer(n)[:] = bytes(n)
    return b


def _wait(cb, timeout=20.0):
    t0 = time.monotonic()
    while cb.status() < 4:      # MTLCommandBufferStatusCompleted
        if time.monotonic() - t0 > timeout:
            return False
        time.sleep(0.0002)
    return True


def _encode(enc, pso, bufs, n, iters=None, iters_at=1):
    M = gpu().M
    enc.setComputePipelineState_(pso)
    for i, b in enumerate(bufs):
        enc.setBuffer_offset_atIndex_(b, 0, i)
    if iters is not None:
        enc.setBytes_length_atIndex_(struct.pack("<I", iters), 4, iters_at)
    enc.dispatchThreads_threadsPerThreadgroup_(M.MTLSizeMake(n, 1, 1), M.MTLSizeMake(256, 1, 1))


# direction -> (first op: kernel, buffers ("x", "y"), index of iters; second op: kernel,
# buffers). RAW: a slow writer, then a fast reader; WAR: a slow reader that loads x after
# spinning, then a fast writer of x; WAW: a slow writer, then a fast writer of other values.
DIRECTIONS = {"RAW": (("slow_write", "x", 1), ("copy_read", "xy")),
              "WAR": (("slow_read", "xy", 2), ("fast_write", "x")),
              "WAW": (("slow_write", "x", 1), ("fast_write", "x"))}


def _one(cfg: str, untracked: bool, iters: int, direction: str = "RAW"):
    """(completed, elements that show the two ran unordered, writer elements left 0)."""
    g = gpu()
    M = g.M
    (ka, ba, at), (kb, bb) = DIRECTIONS[direction]
    x = _buf(g, 4 * N, untracked)
    y = _buf(g, 4 * N, untracked)
    bufs = {"x": x, "y": y}
    pa, pb = g.pso(SRC, ka), g.pso(SRC, kb)

    def first(enc):
        _encode(enc, pa, [bufs[c] for c in ba], N, iters, at)

    def second(enc):
        _encode(enc, pb, [bufs[c] for c in bb], N)
    cbs = []
    if cfg.startswith("concurrent"):
        cb = g.q.commandBuffer()
        enc = cb.computeCommandEncoderWithDispatchType_(M.MTLDispatchTypeConcurrent)
        first(enc)
        if cfg == "concurrent+barrier":
            enc.memoryBarrierWithScope_(M.MTLBarrierScopeBuffers)
        elif cfg == "concurrent+texture-barrier":
            enc.memoryBarrierWithScope_(M.MTLBarrierScopeTextures)
        elif cfg == "concurrent+resource-barrier":
            enc.memoryBarrierWithResources_count_([x], 1)
        elif cfg == "concurrent+other-resource-barrier":
            z = _buf(g, 64, untracked)
            enc.memoryBarrierWithResources_count_([z], 1)
        second(enc)
        enc.endEncoding()
        cbs = [cb]
    elif cfg == "serial":
        cb = g.q.commandBuffer()
        enc = cb.computeCommandEncoderWithDispatchType_(M.MTLDispatchTypeSerial)
        first(enc)
        second(enc)
        enc.endEncoding()
        cbs = [cb]
    elif cfg in ("two-encoders", "two-encoders+fence", "two-concurrent-encoders"):
        cb = g.q.commandBuffer()
        dt = M.MTLDispatchTypeConcurrent if cfg == "two-concurrent-encoders" else M.MTLDispatchTypeSerial
        e1 = cb.computeCommandEncoderWithDispatchType_(dt)
        first(e1)
        f = g.dev.newFence() if cfg.endswith("fence") else None
        if f is not None:
            e1.updateFence_(f)
        e1.endEncoding()
        e2 = cb.computeCommandEncoderWithDispatchType_(dt)
        if f is not None:
            e2.waitForFence_(f)
        second(e2)
        e2.endEncoding()
        cbs = [cb]
    elif cfg in ("two-cbs", "two-cbs+event"):
        cb1 = g.q.commandBuffer()
        e1 = cb1.computeCommandEncoder()
        first(e1)
        e1.endEncoding()
        cb2 = g.q.commandBuffer()
        if cfg.endswith("event"):
            ev = g.dev.newEvent()
            cb1.encodeSignalEvent_value_(ev, 1)
            cb2.encodeWaitForEvent_value_(ev, 1)
        e2 = cb2.computeCommandEncoder()
        second(e2)
        e2.endEncoding()
        cbs = [cb1, cb2]
    elif cfg == "two-queues":
        q2 = g.__dict__.setdefault("_q2", g.dev.newCommandQueue())
        cb1 = g.q.commandBuffer()
        e1 = cb1.computeCommandEncoder()
        first(e1)
        e1.endEncoding()
        cb2 = q2.commandBuffer()
        e2 = cb2.computeCommandEncoder()
        second(e2)
        e2.endEncoding()
        cbs = [cb1, cb2]
    else:
        raise ValueError(cfg)
    for cb in cbs:
        cb.commit()
    ok = all(_wait(cb) for cb in cbs)
    xs = np.frombuffer(bytes(x.contents().as_buffer(4 * N)), np.uint32)
    ys = np.frombuffer(bytes(y.contents().as_buffer(4 * N)), np.uint32)
    if direction == "WAR":          # the reader saw the later write
        return ok, int((ys != 0).sum()), 0
    if direction == "WAW":          # the earlier write landed last
        return ok, int((xs != (np.arange(N, dtype=np.uint32) | 1)).sum()), 0
    return ok, int((xs != ys).sum()), int((xs == 0).sum())


CONFIGS = ["concurrent", "concurrent+barrier", "concurrent+texture-barrier",
           "concurrent+resource-barrier", "concurrent+other-resource-barrier", "serial",
           "two-encoders", "two-encoders+fence", "two-concurrent-encoders", "two-cbs",
           "two-cbs+event", "two-queues"]


def ordering(runs: int = 20, iters: int = ITERS, direction: str = "RAW"):
    out = {"N": N, "iters": iters, "runs": runs}
    for cfg in CONFIGS:
        for untracked in (False, True):
            stale_runs, stale_elems, unwritten, errors = 0, 0, 0, 0
            for _ in range(runs):
                ok, s, u = _one(cfg, untracked, iters, direction)
                errors += not ok
                stale_runs += s > 0
                stale_elems += s
                unwritten += u
            out[f"{cfg}/{'untracked' if untracked else 'tracked'}"] = {
                "stale_runs": stale_runs, "stale_elements": stale_elems,
                "writer_unfinished_elements": unwritten, "timeouts": errors}
    return out


FILL = 0x11111111


def _blit_one(blit_first: bool, direction: str, queue2: bool, untracked: bool, iters: int):
    """A blit and a compute pass in two command buffers (one queue or two), no synchronisation,
    on x (y: where a reader copies x). blit_first False: command buffer 1 runs the slow first
    operation of DIRECTIONS[direction], command buffer 2 a blit (RAW: copy x to y; WAR, WAW:
    fill x). True: command buffer 1 runs a slow pass on another buffer, then (next encoder) a
    blit (RAW, WAW: fill x; WAR: copy x to y), command buffer 2 a fast pass (RAW: copy_read x
    to y; WAR, WAW: fast_write x). Returns (completed, elements that show the two overlapped)."""
    g = gpu()
    x, y = _buf(g, 4 * N, untracked), _buf(g, 4 * N, untracked)
    q2 = g.__dict__.setdefault("_q2", g.dev.newCommandQueue()) if queue2 else g.q
    cb1, cb2 = g.q.commandBuffer(), q2.commandBuffer()
    e1 = cb1.computeCommandEncoder()
    if blit_first:
        _encode(e1, g.pso(SRC, "slow_write"), [_buf(g, 4 * N, untracked)], N, iters, 1)
    else:
        k, bufs, at = DIRECTIONS[direction][0]
        _encode(e1, g.pso(SRC, k), [{"x": x, "y": y}[c] for c in bufs], N, iters, at)
    e1.endEncoding()
    b = (cb1 if blit_first else cb2).blitCommandEncoder()
    if direction == ("WAR" if blit_first else "RAW"):
        b.copyFromBuffer_sourceOffset_toBuffer_destinationOffset_size_(x, 0, y, 0, 4 * N)
    else:
        b.fillBuffer_range_value_(x, (0, 4 * N), FILL & 0xFF)
    b.endEncoding()
    if blit_first:
        e2 = cb2.computeCommandEncoder()
        _encode(e2, g.pso(SRC, "copy_read" if direction == "RAW" else "fast_write"),
                [x, y] if direction == "RAW" else [x], N)
        e2.endEncoding()
    cb1.commit()
    cb2.commit()
    ok = _wait(cb1) and _wait(cb2)
    xs = np.frombuffer(bytes(x.contents().as_buffer(4 * N)), np.uint32)
    ys = np.frombuffer(bytes(y.contents().as_buffer(4 * N)), np.uint32)
    if direction == "WAR":          # the earlier reader saw the later write
        return ok, int((ys != 0).sum())
    if direction == "WAW":          # the earlier write landed last
        return ok, int((xs != ((np.arange(N, dtype=np.uint32) | 1) if blit_first else FILL)).sum())
    return ok, int((ys != (FILL if blit_first else xs)).sum())


def ordering_blits(runs: int = 50, iters: int = ITERS):
    """Do blits overlap compute work of another command buffer or queue, as dispatches do
    (`ordering`)? The checker pairs blits with dispatches under the same relations. Keys:
    blit-second / blit-first, direction, two-cbs / two-queues, tracked / untracked."""
    out = {"N": N, "iters": iters, "runs": runs}
    for blit_first in (False, True):
        for direction in DIRECTIONS:
            for cfg in ("two-cbs", "two-queues"):
                for untracked in (False, True):
                    res = [_blit_one(blit_first, direction, cfg == "two-queues", untracked, iters)
                           for _ in range(runs)]
                    key = (f"blit-{'first' if blit_first else 'second'}/{direction}/{cfg}/"
                           f"{'untracked' if untracked else 'tracked'}")
                    out[key] = {"stale_runs": sum(s > 0 for _ok, s in res),
                                "timeouts": sum(not ok for ok, _s in res)}
    return out


# Tracked pass-edge cases: (what E1 does with tracked T, what E2 does with T after copying untracked U)
PASS_EDGE = {
    "write/read": ("write", "read"),            # one E1 dispatch writes T and U
    "write-split/read": ("write-split", "read"),  # E1 writes T (fast), then U (slow)
    "write/write": ("write", "write"),
    "read/write": ("read", "write"),
    "read/read": ("read", "read"),
    "bound-unwritten/read": ("bound", "read"),  # T at a non-const argument the kernel never writes
    "control": ("other", "read"),               # E1 writes another tracked buffer, not T
}


def _pass_edge_one(e1_t: str, e2_t: str, iters: int):
    """E1 (command buffer 1) slowly writes untracked U; E2 (command buffer 2, same queue, no
    synchronisation) copies U, then reads or writes tracked T. Returns (ok, stale U elements,
    stale T elements when E2 reads T)."""
    g = gpu()
    t = _buf(g, 4 * N, False)
    u = _buf(g, 4 * N, True)
    yt, yu = _buf(g, 4 * N, True), _buf(g, 4 * N, True)
    cb1 = g.q.commandBuffer()
    e1 = cb1.computeCommandEncoder()
    if e1_t == "write-split":
        _encode(e1, g.pso(SRC, "fast_write"), [t], N)
        _encode(e1, g.pso(SRC, "slow_write"), [u], N, iters, 1)
    else:
        k = {"write": "slow_write2", "read": "slow_read_write", "bound": "slow_bound_write",
             "other": "slow_write2"}[e1_t]
        _encode(e1, g.pso(SRC, k), [_buf(g, 4 * N, False) if e1_t == "other" else t, u], N, iters, 2)
    e1.endEncoding()
    cb2 = g.q.commandBuffer()
    e2 = cb2.computeCommandEncoder()
    _encode(e2, g.pso(SRC, "copy_read"), [u, yu], N)
    if e2_t == "read":
        _encode(e2, g.pso(SRC, "copy_read"), [t, yt], N)
    else:
        _encode(e2, g.pso(SRC, "fast_write"), [t], N)
    e2.endEncoding()
    cb1.commit()
    cb2.commit()
    ok = _wait(cb1) and _wait(cb2)

    def stale(x, y):
        xs = np.frombuffer(bytes(x.contents().as_buffer(4 * N)), np.uint32)
        ys = np.frombuffer(bytes(y.contents().as_buffer(4 * N)), np.uint32)
        return int((xs != ys).sum())
    return ok, stale(u, yu), stale(t, yt) if e2_t == "read" else 0


def tracked_pass_edge(runs: int = 50, iters: int = ITERS):
    """Tracked pass-edge probe (docs/apple-gpu.md section 6): does a tracked buffer shared by
    two passes of one queue order the passes as a whole, including an untracked buffer E1 writes
    and E2 reads?"""
    out = {"N": N, "iters": iters, "runs": runs}
    for name, (e1_t, e2_t) in PASS_EDGE.items():
        u_runs = t_runs = u_elems = errors = 0
        for _ in range(runs):
            ok, su, st = _pass_edge_one(e1_t, e2_t, iters)
            errors += not ok
            u_runs += su > 0
            u_elems += su
            t_runs += st > 0
        out[name] = {"untracked_stale_runs": u_runs, "untracked_stale_elements": u_elems,
                     "tracked_stale_runs": t_runs, "timeouts": errors}
    return out


def _ipso(g, kernel):
    """A pipeline of SRC's `kernel` that indirect command buffers can use."""
    key = ("icb", kernel)
    if key not in g._psos:
        desc = g.M.MTLComputePipelineDescriptor.new()
        desc.setComputeFunction_(g.lib(SRC).newFunctionWithName_(kernel))
        desc.setSupportIndirectCommandBuffers_(True)
        g._psos[key] = g.dev.newComputePipelineStateWithDescriptor_options_reflection_error_(
            desc, 0, None, None)[0]
    return g._psos[key]


# Indirect command buffer sequences of one encoder: I an indirect command buffer command, D an ordinary dispatch. The
# first operation is `DIRECTIONS`' first, the last its second, the ones between write another
# buffer. Adjacent I's are run by one executeCommandsInBuffer call, "|" starts another call;
# "+barrier": the last command has setBarrier.
ICB_SEQS = ["II", "II+barrier", "I|I", "ID", "DI", "IDI", "DID", "DII", "IID"]


def _icb_one(seq: str, concurrent: bool, untracked: bool, iters: int, direction: str):
    """`_one` for a sequence of ICB_SEQS: (completed, elements that show the first and the last
    operation ran unordered)."""
    g = gpu()
    M = g.M
    (ka, ba, at), (kb, bb) = DIRECTIONS[direction]
    bufs = {c: _buf(g, 4 * N, untracked) for c in "xyz"}
    it = _buf(g, 4, untracked)
    it.contents().as_buffer(4)[:] = struct.pack("<I", iters)
    calls = seq.split("+")[0].replace("D", "|D|").split("|")
    ops = "".join(calls)
    ends = {sum(map(len, calls[:k + 1])) - 1 for k, c in enumerate(calls) if c.startswith("I")}
    desc = M.MTLIndirectCommandBufferDescriptor.new()
    desc.setCommandTypes_(M.MTLIndirectCommandTypeConcurrentDispatchThreads)
    desc.setInheritBuffers_(False)
    desc.setInheritPipelineState_(False)
    desc.setMaxKernelBufferBindCount_(3)
    icb = g.dev.newIndirectCommandBufferWithDescriptor_maxCommandCount_options_(desc, len(ops), 0)
    cb = g.q.commandBuffer()
    enc = cb.computeCommandEncoderWithDispatchType_(
        M.MTLDispatchTypeConcurrent if concurrent else M.MTLDispatchTypeSerial)
    for r in (*bufs.values(), it):
        enc.useResource_usage_(r, M.MTLResourceUsageRead | M.MTLResourceUsageWrite)
    run = None                      # [first, count] of the execute call being built
    for i, op in enumerate(ops):
        k, names, iters_at = ((ka, ba, at) if i == 0 else (kb, bb, None) if i == len(ops) - 1
                              else ("fast_write", "z", None))
        bs = [bufs[c] for c in names]
        if op == "D":
            _encode(enc, g.pso(SRC, k), bs, N, iters if iters_at else None, iters_at or 1)
            continue
        if iters_at:
            bs.insert(iters_at, it)
        c = icb.indirectComputeCommandAtIndex_(i)
        c.setComputePipelineState_(_ipso(g, k))
        for j, b in enumerate(bs):
            c.setKernelBuffer_offset_atIndex_(b, 0, j)
        if i == len(ops) - 1 and seq.endswith("+barrier"):
            c.setBarrier()
        c.concurrentDispatchThreads_threadsPerThreadgroup_(M.MTLSizeMake(N, 1, 1), M.MTLSizeMake(256, 1, 1))
        run = [run[0], run[1] + 1] if run else [i, 1]
        if i in ends:
            enc.executeCommandsInBuffer_withRange_(icb, tuple(run))
            run = None
    enc.endEncoding()
    cb.commit()
    ok = _wait(cb)
    xs = np.frombuffer(bytes(bufs["x"].contents().as_buffer(4 * N)), np.uint32)
    ys = np.frombuffer(bytes(bufs["y"].contents().as_buffer(4 * N)), np.uint32)
    if direction == "WAR":
        return ok, int((ys != 0).sum())
    if direction == "WAW":
        return ok, int((xs != (np.arange(N, dtype=np.uint32) | 1)).sum())
    return ok, int((xs != ys).sum())


def ordering_icb(runs: int = 50, iters: int = ITERS):
    """Indirect command buffer ordering probe (docs/apple-gpu.md section 6): do commands of an
    indirect command buffer overlap each other, or ordinary dispatches of their encoder, as
    `ordering`'s dispatches do? Keys: sequence (ICB_SEQS), concurrent / serial encoder, direction,
    tracked / untracked."""
    out = {"N": N, "iters": iters, "runs": runs}
    for seq in ICB_SEQS:
        for concurrent in (True, False):
            for direction in DIRECTIONS:
                for untracked in (False, True):
                    res = [_icb_one(seq, concurrent, untracked, iters, direction) for _ in range(runs)]
                    key = (f"{seq}/{'concurrent' if concurrent else 'serial'}/{direction}/"
                           f"{'untracked' if untracked else 'tracked'}")
                    out[key] = {"stale_runs": sum(s > 0 for _ok, s in res),
                                "timeouts": sum(not ok for ok, _s in res)}
    return out


def _pso_max(g, kernel, max_total):
    M = g.M
    lib = g.lib(SRC)
    fn = lib.newFunctionWithName_(kernel)
    desc = M.MTLComputePipelineDescriptor.new()
    desc.setComputeFunction_(fn)
    if max_total:
        desc.setMaxTotalThreadsPerThreadgroup_(max_total)
    r = g.dev.newComputePipelineStateWithDescriptor_options_reflection_error_(desc, 0, None, None)
    p, err = r[0], r[-1]
    if p is None:
        raise RuntimeError(str(err))
    return p


def _run_tpt(pso, grid, tpt, tgmem=None, n=None, kernel="count_threads"):
    g = gpu()
    M = g.M
    c = g.buffer(np.zeros(4, np.uint32))
    o = g.buffer(np.full(1 << 16, 0xFFFFFFFF, np.uint32))
    desc = M.MTLCommandBufferDescriptor.new()
    desc.setErrorOptions_(M.MTLCommandBufferErrorOptionEncoderExecutionStatus)
    cb = g.q.commandBufferWithDescriptor_(desc)
    enc = cb.computeCommandEncoder()
    enc.setComputePipelineState_(pso)
    if kernel == "count_threads":
        enc.setBuffer_offset_atIndex_(c, 0, 0)
        enc.setBuffer_offset_atIndex_(o, 0, 1)
    else:
        enc.setBuffer_offset_atIndex_(o, 0, 0)
        enc.setBytes_length_atIndex_(struct.pack("<I", n), 4, 1)
    for idx, ln in (tgmem or {}).items():
        enc.setThreadgroupMemoryLength_atIndex_(ln, idx)
    enc.dispatchThreadgroups_threadsPerThreadgroup_(M.MTLSizeMake(*grid), M.MTLSizeMake(*tpt))
    enc.endEncoding()
    cb.commit()
    done = _wait(cb)
    err = cb.error()
    res = {"status": int(cb.status()), "completed": done,
           "error": (f"{err.domain()} {int(err.code())} {err.localizedDescription()}" if err is not None else "")}
    cv = np.frombuffer(bytes(c.contents().as_buffer(16)), np.uint32)
    ov = np.frombuffer(bytes(o.contents().as_buffer(4 << 16)), np.uint32)
    if kernel == "count_threads":
        res.update(threads_ran=int(cv[0]), max_lid=int(cv[1]),
                   tpt_seen=[int(v) if v != 0xFFFFFFFF else None for v in ov[:3]])
    else:
        nt = tpt[0] * tpt[1] * tpt[2] * grid[0]
        wrote = ov[:nt] != 0xFFFFFFFF
        res.update(mismatches=int(ov[:nt][wrote].sum()), threads_wrote=int(wrote.sum()))
    return res


def limits():
    g = gpu()
    out = {}
    p256 = _pso_max(g, "count_threads", 256)
    out["pso_max256.maxTotalThreadsPerThreadgroup"] = int(p256.maxTotalThreadsPerThreadgroup())
    out["pso_max256/tpt512"] = _run_tpt(p256, (4, 1, 1), (512, 1, 1))
    out["pso_max256/tpt256"] = _run_tpt(p256, (4, 1, 1), (256, 1, 1))
    p = _pso_max(g, "count_threads", 0)
    out["pso_default/tpt(64,32,1)=2048"] = _run_tpt(p, (2, 1, 1), (64, 32, 1))
    out["pso_default/tpt(1025,1,1)"] = _run_tpt(p, (2, 1, 1), (1025, 1, 1))
    pt = _pso_max(g, "tg_fill", 0)
    nax_gpu = bool(g.dev.supportsFamily_(1010)) and os.environ.get("AIRLEAN_UNSAFE_TG_LIMITS") != "1"
    for words in (8192, 8196, 12288, 16384, 24576, 32768):
        for ntg in (1, 128):
            key = f"tg_fill/dynamic_{4 * words}B/{ntg}tg"
            if nax_gpu and words > 16384:
                out[key] = {
                    "status": 0,
                    "completed": False,
                    "error": "skipped on Apple10+: >64 KiB can trigger AGXk kernel panic (agxk_usc_priv_mem_pool_sma.cpp:826)",
                }
                continue
            out[key] = _run_tpt(
                pt, (ntg, 1, 1), (256, 1, 1), tgmem={0: 4 * words}, n=words, kernel="tg_fill")
    ps = _pso_max(g, "tg_fill_static", 0)
    out["tg_fill_static.staticThreadgroupMemoryLength"] = int(ps.staticThreadgroupMemoryLength())
    for words in (4096, 4100, 6144):
        out[f"tg_fill_static/static16K+dynamic_{4 * words}B"] = _run_tpt(
            ps, (1, 1, 1), (256, 1, 1), tgmem={0: 4 * words}, n=words, kernel="tg_fill_static")
    return out


def gpu_error():
    """A store through a wild device address: what the command buffer reports."""
    g = gpu()
    M = g.M
    pso = g.pso(SRC, "wild_store")
    o = g.buffer(np.zeros(64, np.uint32))
    out = {}
    for name, addr in (("unmapped_high", 0x7_0000_0000_00), ("null_page", 0x10)):
        desc = M.MTLCommandBufferDescriptor.new()
        desc.setErrorOptions_(M.MTLCommandBufferErrorOptionEncoderExecutionStatus)
        cb = g.q.commandBufferWithDescriptor_(desc)
        enc = cb.computeCommandEncoder()
        enc.setComputePipelineState_(pso)
        enc.setBuffer_offset_atIndex_(o, 0, 0)
        enc.setBytes_length_atIndex_(struct.pack("<Q", addr), 8, 1)
        enc.dispatchThreads_threadsPerThreadgroup_(M.MTLSizeMake(64, 1, 1), M.MTLSizeMake(64, 1, 1))
        enc.endEncoding()
        cb.commit()
        cb.waitUntilCompleted()
        err = cb.error()
        out[name] = {"status": int(cb.status()),
                     "error_domain": str(err.domain()) if err is not None else "",
                     "error_code": int(err.code()) if err is not None else 0,
                     "error": str(err.localizedDescription()) if err is not None else "",
                     "output_written": int(np.frombuffer(bytes(o.contents().as_buffer(256)), np.uint32).sum())}
        o.contents().as_buffer(256)[:] = bytes(256)
    return out


def ordering_mtl4(runs: int = 50):
    """Metal 4 queue/encoder ordering overlap measurements (RAW, WAR, WAW) on Apple M4 Pro:
    intra-encoder (none, vis=0, vis=device), two encoders in one CB (none, vis=0 q_barrier,
    consumer/producer q_barrier, fence), two CBs on one queue (none, same commit, q_barrier),
    and two Metal 4 queues (none, shared event)."""
    g = gpu()
    M, dev = g.M, g.dev
    if not hasattr(dev, "newMTL4CommandQueue"):
        return {"status": "unavailable"}
    comp, err = dev.newCompilerWithDescriptor_error_(M.MTL4CompilerDescriptor.new(), None)
    if comp is None:
        return {"status": "error", "error": str(err)}
    ld = M.MTL4LibraryDescriptor.new()
    ld.setSource_(SRC)
    lib, err = comp.newLibraryWithDescriptor_error_(ld, None)
    if lib is None:
        return {"status": "error", "error": str(err)}

    def _pso(name: str):
        fd = M.MTL4LibraryFunctionDescriptor.new()
        fd.setName_(name)
        fd.setLibrary_(lib)
        pd = M.MTL4ComputePipelineDescriptor.new()
        pd.setComputeFunctionDescriptor_(fd)
        p, e = comp.newComputePipelineStateWithDescriptor_compilerTaskOptions_error_(pd, None, None)
        if p is None:
            raise RuntimeError(f"MTL4 PSO {name}: {e}")
        return p

    psos = {k: _pso(k) for k in ("slow_write", "copy_read", "slow_read", "fast_write")}
    q1 = dev.newMTL4CommandQueue()
    q2 = dev.newMTL4CommandQueue()
    alloc1 = dev.newCommandAllocator()
    alloc2 = dev.newCommandAllocator()
    atd = M.MTL4ArgumentTableDescriptor.new()
    atd.setMaxBufferBindCount_(4)
    at1, _ = dev.newArgumentTableWithDescriptor_error_(atd, None)
    at2, _ = dev.newArgumentTableWithDescriptor_error_(atd, None)
    itbuf = dev.newBufferWithLength_options_(16, M.MTLResourceStorageModeShared)
    itbuf.contents().as_buffer(16)[:4] = struct.pack("<I", ITERS)
    x = dev.newBufferWithLength_options_(4 * N, M.MTLResourceStorageModeShared)
    y = dev.newBufferWithLength_options_(4 * N, M.MTLResourceStorageModeShared)
    rs, _ = dev.newResidencySetWithDescriptor_error_(M.MTLResidencySetDescriptor.new(), None)
    for b in (x, y, itbuf):
        rs.addAllocation_(b)
    rs.commit()
    q1.addResidencySet_(rs)
    q2.addResidencySet_(rs)
    ev1 = dev.newSharedEvent()
    ev2 = dev.newSharedEvent()
    fence = dev.newFence()
    G = M.MTLSizeMake(N, 1, 1)
    T = M.MTLSizeMake(256, 1, 1)
    DISP = M.MTLStageDispatch
    VIS_DEV = M.MTL4VisibilityOptionDevice
    VIS_NONE = M.MTL4VisibilityOptionNone
    seq = [0]

    def _disp(enc, at, slot: str, direction: str) -> None:
        if slot == "a":
            if direction in ("RAW", "WAW"):
                enc.setComputePipelineState_(psos["slow_write"])
                at.setAddress_atIndex_(x.gpuAddress(), 0)
                at.setAddress_atIndex_(itbuf.gpuAddress(), 1)
            else:
                enc.setComputePipelineState_(psos["slow_read"])
                at.setAddress_atIndex_(x.gpuAddress(), 0)
                at.setAddress_atIndex_(y.gpuAddress(), 1)
                at.setAddress_atIndex_(itbuf.gpuAddress(), 2)
        else:
            if direction == "RAW":
                enc.setComputePipelineState_(psos["copy_read"])
                at.setAddress_atIndex_(x.gpuAddress(), 0)
                at.setAddress_atIndex_(y.gpuAddress(), 1)
            else:
                enc.setComputePipelineState_(psos["fast_write"])
                at.setAddress_atIndex_(x.gpuAddress(), 0)
        enc.dispatchThreads_threadsPerThreadgroup_(G, T)

    def _stale(direction: str) -> int:
        xv = np.frombuffer(bytes(x.contents().as_buffer(4 * N)), dtype=np.uint32)
        yv = np.frombuffer(bytes(y.contents().as_buffer(4 * N)), dtype=np.uint32)
        if direction == "RAW":
            return int((yv != xv).sum())
        if direction == "WAR":
            return int((yv != 0).sum())
        want = np.arange(N, dtype=np.uint32) | 1
        return int((xv != want).sum())

    cfgs = (
        "intra_none", "intra_bar_none", "intra_bar_dev",
        "enc2_none", "enc2_qbar_vis0", "enc2_qbar_cons", "enc2_qbar_prod", "enc2_fence",
        "cb2_none", "cb2_same_commit", "cb2_qbar_cons", "cb2_qbar_prod",
        "q2_none", "q2_event",
    )
    out = {}
    for cfg in cfgs:
        per_dir = {}
        for direction in ("RAW", "WAR", "WAW"):
            stale_runs = 0
            for _ in range(runs):
                x.contents().as_buffer(4 * N)[:] = bytes(4 * N)
                y.contents().as_buffer(4 * N)[:] = bytes(4 * N)
                seq[0] += 1
                v = seq[0]
                if cfg.startswith("intra_"):
                    cb = dev.newCommandBuffer()
                    cb.beginCommandBufferWithAllocator_(alloc1)
                    enc = cb.computeCommandEncoder()
                    enc.setArgumentTable_(at1)
                    _disp(enc, at1, "a", direction)
                    if cfg == "intra_bar_dev":
                        enc.barrierAfterEncoderStages_beforeEncoderStages_visibilityOptions_(DISP, DISP, VIS_DEV)
                    elif cfg == "intra_bar_none":
                        enc.barrierAfterEncoderStages_beforeEncoderStages_visibilityOptions_(DISP, DISP, VIS_NONE)
                    _disp(enc, at1, "b", direction)
                    enc.endEncoding()
                    cb.endCommandBuffer()
                    q1.commit_count_([cb], 1)
                    q1.signalEvent_value_(ev1, v)
                    assert ev1.waitUntilSignaledValue_timeoutMS_(v, 10000)
                    alloc1.reset()
                elif cfg.startswith("enc2_"):
                    cb = dev.newCommandBuffer()
                    cb.beginCommandBufferWithAllocator_(alloc1)
                    e1 = cb.computeCommandEncoder()
                    e1.setArgumentTable_(at1)
                    _disp(e1, at1, "a", direction)
                    if cfg == "enc2_qbar_prod":
                        e1.barrierAfterStages_beforeQueueStages_visibilityOptions_(DISP, DISP, VIS_DEV)
                    elif cfg == "enc2_fence":
                        e1.updateFence_afterEncoderStages_(fence, DISP)
                    e1.endEncoding()
                    e2 = cb.computeCommandEncoder()
                    e2.setArgumentTable_(at2)
                    if cfg == "enc2_qbar_cons":
                        e2.barrierAfterQueueStages_beforeStages_visibilityOptions_(DISP, DISP, VIS_DEV)
                    elif cfg == "enc2_qbar_vis0":
                        e2.barrierAfterQueueStages_beforeStages_visibilityOptions_(DISP, DISP, VIS_NONE)
                    elif cfg == "enc2_fence":
                        e2.waitForFence_beforeEncoderStages_(fence, DISP)
                    _disp(e2, at2, "b", direction)
                    e2.endEncoding()
                    cb.endCommandBuffer()
                    q1.commit_count_([cb], 1)
                    q1.signalEvent_value_(ev1, v)
                    assert ev1.waitUntilSignaledValue_timeoutMS_(v, 10000)
                    alloc1.reset()
                elif cfg.startswith("cb2_"):
                    cb1 = dev.newCommandBuffer()
                    cb1.beginCommandBufferWithAllocator_(alloc1)
                    e1 = cb1.computeCommandEncoder()
                    e1.setArgumentTable_(at1)
                    _disp(e1, at1, "a", direction)
                    if cfg == "cb2_qbar_prod":
                        e1.barrierAfterStages_beforeQueueStages_visibilityOptions_(DISP, DISP, VIS_DEV)
                    e1.endEncoding()
                    cb1.endCommandBuffer()
                    cb2 = dev.newCommandBuffer()
                    cb2.beginCommandBufferWithAllocator_(alloc2)
                    e2 = cb2.computeCommandEncoder()
                    e2.setArgumentTable_(at2)
                    if cfg == "cb2_qbar_cons":
                        e2.barrierAfterQueueStages_beforeStages_visibilityOptions_(DISP, DISP, VIS_DEV)
                    _disp(e2, at2, "b", direction)
                    e2.endEncoding()
                    cb2.endCommandBuffer()
                    if cfg == "cb2_same_commit":
                        q1.commit_count_([cb1, cb2], 2)
                    else:
                        q1.commit_count_([cb1], 1)
                        q1.commit_count_([cb2], 1)
                    q1.signalEvent_value_(ev1, v)
                    assert ev1.waitUntilSignaledValue_timeoutMS_(v, 10000)
                    alloc1.reset()
                    alloc2.reset()
                else:  # cross-queue (q2_*)
                    cb1 = dev.newCommandBuffer()
                    cb1.beginCommandBufferWithAllocator_(alloc1)
                    e1 = cb1.computeCommandEncoder()
                    e1.setArgumentTable_(at1)
                    _disp(e1, at1, "a", direction)
                    e1.endEncoding()
                    cb1.endCommandBuffer()
                    cb2 = dev.newCommandBuffer()
                    cb2.beginCommandBufferWithAllocator_(alloc2)
                    e2 = cb2.computeCommandEncoder()
                    e2.setArgumentTable_(at2)
                    _disp(e2, at2, "b", direction)
                    e2.endEncoding()
                    cb2.endCommandBuffer()
                    q1.commit_count_([cb1], 1)
                    q1.signalEvent_value_(ev1, v)
                    if cfg == "q2_event":
                        q2.waitForEvent_value_(ev1, v)
                    q2.commit_count_([cb2], 1)
                    q2.signalEvent_value_(ev2, v)
                    assert ev1.waitUntilSignaledValue_timeoutMS_(v, 10000)
                    assert ev2.waitUntilSignaledValue_timeoutMS_(v, 10000)
                    alloc1.reset()
                    alloc2.reset()
                if _stale(direction) > 0:
                    stale_runs += 1
            per_dir[direction] = {"stale_runs": stale_runs, "runs": runs}
        out[cfg] = per_dir
    return out


def run_all():
    return {"ordering": ordering(), "limits": limits()}
