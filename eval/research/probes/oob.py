"""Q3 out-of-bounds behaviour and initial contents of threadgroup / thread-private memory.

Every OOB access is done in its own command buffer so that a GPU fault in one case cannot
hide the outcome of another. Run `run_all(validation=False)` normally and via
harness.run_isolated(..., validation=True) for the shader-validation view."""
from __future__ import annotations

import numpy as np

from eval.research.harness import gpu

HDR = "#include <metal_stdlib>\nusing namespace metal;\n"

SRC = HDR + r"""
kernel void ld(device uint* a [[buffer(0)]], device uint* o [[buffer(1)]],
               constant long& idx [[buffer(2)]]) {
  o[0] = 0xDEADBEEF;
  o[0] = a[idx];
}
kernel void st(device uint* a [[buffer(0)]], constant long& idx [[buffer(2)]]) {
  a[idx] = 0xC0FFEE;
}
// threadgroup: two static arrays; read a[idx[i]] for a list of indices
kernel void tg_ld(device uint* o [[buffer(1)]], device const uint* idx [[buffer(3)]],
                  constant uint& n [[buffer(4)]], uint lid [[thread_position_in_threadgroup]]) {
  threadgroup uint a[64];
  threadgroup uint b[64];
  a[lid] = 0x1000 + lid;
  b[lid] = 0x2000 + lid;
  threadgroup_barrier(mem_flags::mem_threadgroup);
  if (lid == 0) for (uint i = 0; i < n; ++i) o[i] = ((volatile threadgroup uint*)a)[idx[i]];
}
kernel void tg_st(device uint* o [[buffer(1)]], constant uint& k [[buffer(4)]],
                  uint lid [[thread_position_in_threadgroup]]) {
  threadgroup uint a[64];
  threadgroup uint b[64];
  a[lid] = 0x1000 + lid;
  b[lid] = 0x2000 + lid;
  threadgroup_barrier(mem_flags::mem_threadgroup);
  if (lid == 0) ((volatile threadgroup uint*)a)[k] = 0xBAD;
  threadgroup_barrier(mem_flags::mem_threadgroup);
  o[lid] = a[lid]; o[64 + lid] = b[lid];
}
// initial contents of threadgroup memory
kernel void tg_fill(device uint* o [[buffer(1)]], uint lid [[thread_position_in_threadgroup]],
                    uint tg [[threadgroup_position_in_grid]]) {
  threadgroup uint t[8192];
  for (uint i = lid; i < 8192; i += 1024) t[i] = 0xA5000000u | (i & 0xFFFFF);
  threadgroup_barrier(mem_flags::mem_threadgroup);
  if (lid == 0) o[tg] = t[(tg * 977) & 8191];
}
kernel void tg_peek(device uint* o [[buffer(1)]], uint lid [[thread_position_in_threadgroup]],
                    uint tg [[threadgroup_position_in_grid]]) {
  threadgroup uint t[8192];
  for (uint i = lid; i < 8192; i += 1024) o[tg * 8192 + i] = ((volatile threadgroup uint*)t)[i];
}
// same kernel: each threadgroup first looks at its (uninitialised) memory, then fills it.
// Threadgroups that reuse a slot of an earlier threadgroup would see its markers.
kernel void tg_peek_fill(device uint* o [[buffer(1)]], uint lid [[thread_position_in_threadgroup]],
                         uint tg [[threadgroup_position_in_grid]]) {
  threadgroup uint t[4096];
  uint nz = 0, last = 0;
  for (uint i = lid; i < 4096; i += 256) { uint v = ((volatile threadgroup uint*)t)[i]; if (v) { nz++; last = v; } }
  threadgroup_barrier(mem_flags::mem_threadgroup);
  for (uint i = lid; i < 4096; i += 256) ((volatile threadgroup uint*)t)[i] = 0xA5000000u | tg;
  o[(tg * 256 + lid) * 2] = nz; o[(tg * 256 + lid) * 2 + 1] = last;
}
kernel void pv_peek_fill(device uint* o [[buffer(1)]], constant uint& k [[buffer(4)]],
                         uint gid [[thread_position_in_grid]]) {
  volatile uint arr[64];
  uint nz = 0;
  for (uint i = 0; i < 64; ++i) nz += (arr[(i * k) & 63] != 0);
  for (uint i = 0; i < 64; ++i) arr[(i * k) & 63] = 0x5A000000u | gid;
  uint s = 0;
  for (uint i = 0; i < 64; ++i) s += arr[i];
  o[gid * 2] = nz; o[gid * 2 + 1] = s;
}
// thread-private array, dynamically indexed (forces memory, not registers)
kernel void pv_fill(device uint* o [[buffer(1)]], constant uint& k [[buffer(4)]],
                    uint gid [[thread_position_in_grid]]) {
  uint arr[256];
  for (uint i = 0; i < 256; ++i) arr[i] = 0x5A000000u | i;
  o[gid] = arr[(gid * k) & 255];
}
kernel void pv_peek(device uint* o [[buffer(1)]], constant uint& k [[buffer(4)]],
                    uint gid [[thread_position_in_grid]]) {
  volatile uint arr[256];
  o[gid] = arr[(gid * k + 3) & 255];
}
"""

WORD = 4


def _one(g, kern, a, idx, **kw):
    out = np.zeros(4, np.uint32)
    r = g.run(SRC, kern, (1,), (1,), [a, out, np.array([idx], np.int64)], **kw)
    return r


def device(validation=False):
    g = gpu()
    M = g.M
    res = {"validation": validation}
    # 1) plain allocation of 64 bytes, loads at growing word offsets
    loads = {}
    for off in (16, 17, 1024, 4095, 4096, 4097, 1 << 14, 1 << 16, 1 << 22, 1 << 26, 1 << 28, -1, -4096,
                -(1 << 22)):
        a = np.arange(16, dtype=np.uint32) + 0x7700
        r = _one(g, "ld", a, off)
        loads[str(off)] = {"status": r.status, "value": hex(int(r.bufs[1][0])) if r.bufs else None,
                           "err": r.error[:160]}
    res["load_beyond_small_buffer_word_offset"] = loads
    stores = {}
    for off in (16, 4096, 1 << 22, 1 << 28):
        a = np.arange(16, dtype=np.uint32)
        r = g.run(SRC, "st", (1,), (1,), [a, None, np.array([off], np.int64)])
        stores[str(off)] = {"status": r.status, "err": r.error[:160]}
        # does the queue still work afterwards?
        r2 = _one(g, "ld", np.arange(16, dtype=np.uint32), 3)
        stores[str(off)]["next_dispatch"] = r2.status
    res["store_beyond_small_buffer_word_offset"] = stores
    # 2) placement heap: A (16 KiB) followed by B (16 KiB) -> OOB of A lands in B
    hd = M.MTLHeapDescriptor.new()
    hd.setType_(M.MTLHeapTypePlacement)
    hd.setStorageMode_(M.MTLStorageModeShared)
    hd.setSize_(1 << 16)
    heap = g.dev.newHeapWithDescriptor_(hd)
    opts = M.MTLResourceStorageModeShared
    A = heap.newBufferWithLength_options_offset_(16384, opts, 0)
    B = heap.newBufferWithLength_options_offset_(16384, opts, 16384)
    pat = (np.arange(4096, dtype=np.uint32) + 0xB0000000)
    B.contents().as_buffer(16384)[:] = pat.tobytes()
    A.contents().as_buffer(16384)[:] = np.zeros(4096, np.uint32).tobytes()
    r = g.run(SRC, "ld", (1,), (1,), [None, np.zeros(4, np.uint32), np.array([4096 + 5], np.int64)],
              mtl_bufs={0: A}, use_resources=(B,))
    adj = {"load_A[4096+5]": hex(int(r.bufs[1][0])) if r.ok else r.status,
           "B[5]": hex(int(pat[5]))}
    r = g.run(SRC, "ld", (1,), (1,), [None, np.zeros(4, np.uint32), np.array([4096 + 5], np.int64)],
              mtl_bufs={0: A})
    adj["load_A[4096+5]_B_not_resident_in_encoder"] = hex(int(r.bufs[1][0])) if r.ok else r.status
    r = g.run(SRC, "st", (1,), (1,), [None, None, np.array([4096 + 7], np.int64)], mtl_bufs={0: A})
    bb = np.frombuffer(bytes(B.contents().as_buffer(16384)), np.uint32)
    adj["store_A[4096+7]_status"] = r.status
    adj["B[7]_after_store"] = hex(int(bb[7]))
    res["adjacent_heap_buffers"] = adj
    # 3) binding offset: 4 KiB buffer bound at +2 KiB; read beyond the binding but inside the
    #    MTLBuffer, and before the binding start (negative index)
    big = np.arange(1024, dtype=np.uint32) + 0x4400
    for name, idx in (("last_word_of_binding", 511), ("before_binding_negative", -10), ("before_binding_start_of_buffer", -512)):
        out = np.zeros(4, np.uint32)
        r = g.run(SRC, "ld", (1,), (1,), [big, out, np.array([idx], np.int64)], offsets={0: 2048})
        res[f"binding_offset_{name}"] = {"status": r.status,
                                         "value": hex(int(r.bufs[1][0])) if r.bufs else None,
                                         "expected_if_reads_buffer": hex(int(big[512 + idx]))}
    res["small_buffer_neighbours"] = small_buffers(g)
    return res


SCAN = HDR + r"""
kernel void scan(device uint* a [[buffer(0)]], device uint* o [[buffer(1)]], uint i [[thread_position_in_grid]]) {
  o[i] = a[64 + i];      // words after the end of a 256-byte buffer
}
kernel void scan_st(device uint* a [[buffer(0)]], uint i [[thread_position_in_grid]]) {
  a[64 + i] = 0xEEEE0000u | i;
}
"""


def small_buffers(g, nb=64, scan_words=16384):
    """Allocate nb separate 256-byte MTLBuffers (ordinary newBufferWithLength) with distinct
    tags; read / write past the end of one of them and look for the others' tags."""
    bufs = []
    for k in range(nb):
        b = g.buffer(np.full(64, 0x7A000000 | (k << 8), np.uint32) + np.arange(64, dtype=np.uint32))
        bufs.append(b)
    addrs = [int(b.gpuAddress()) for b in bufs]
    tgt = bufs[nb // 2]
    o = np.zeros(scan_words, np.uint32)
    r = g.run(SCAN, "scan", (scan_words,), (256,), [None, o], mtl_bufs={0: tgt}, use_resources=bufs)
    w = r.bufs[1] if r.ok else None
    res = {"status": r.status, "address_deltas_bytes_first8": [a - addrs[0] for a in addrs[:8]]}
    if w is not None:
        tagged = (w & 0xFF000000) == 0x7A000000
        res["oob_words_read"] = scan_words
        res["oob_words_with_other_buffer_tags"] = int(tagged.sum())
        res["oob_words_zero"] = int((w == 0).sum())
        res["first_tagged_word_offset"] = int(np.argmax(tagged)) if tagged.any() else None
    r = g.run(SCAN, "scan_st", (scan_words,), (256,), [None], mtl_bufs={0: tgt}, use_resources=bufs)
    corrupted = 0
    for k, b in enumerate(bufs):
        if b is tgt:
            continue
        v = np.frombuffer(bytes(b.contents().as_buffer(256)), np.uint32)
        corrupted += int(((v & 0xFFFF0000) == 0xEEEE0000).any())
    res["oob_store_status"] = r.status
    res["other_buffers_corrupted_by_oob_store"] = corrupted
    return res


def threadgroup(validation=False):
    g = gpu()
    idx = np.array([0, 63, 64, 65, 127, 128, 200, 1000, 8191, 8192, 8193, 16383, 16384, 65536 + 5,
                    (1 << 20) + 3, 0xFFFFFFF0], np.uint32)
    r = g.run(SRC, "tg_ld", (1,), (64,), [None, np.zeros(len(idx), np.uint32), None, idx,
                                         np.array([len(idx)], np.uint32)], kind="threadgroups")
    out = {"validation": validation, "status": r.status}
    if r.bufs:
        out["tg_load_a[idx]"] = {str(int(i)): hex(int(v)) for i, v in zip(idx, r.bufs[1])}
    st = {}
    for k in (64, 70, 8192, 65536 + 64):
        r = g.run(SRC, "tg_st", (1,), (64,), [None, np.zeros(128, np.uint32), None, None,
                                             np.array([k], np.uint32)], kind="threadgroups")
        if r.bufs:
            a, b = r.bufs[1][:64], r.bufs[1][64:]
            st[str(k)] = {"status": r.status,
                          "a_changed": [int(i) for i in np.nonzero(a != 0x1000 + np.arange(64))[0]],
                          "b_changed": [int(i) for i in np.nonzero(b != 0x2000 + np.arange(64))[0]]}
        else:
            st[str(k)] = {"status": r.status}
    out["tg_store_a[k]"] = st
    return out


def initial_contents():
    g = gpu()
    out = {}
    ntg = 64
    # fresh: peek before any fill in this process
    r = g.run(SRC, "tg_peek", (ntg,), (1024,), [None, np.zeros(ntg * 8192, np.uint32)],
              kind="threadgroups")
    a = r.bufs[1]
    out["tg_first_peek"] = _classify(a)
    g.run(SRC, "tg_fill", (ntg * 4,), (1024,), [None, np.zeros(ntg * 4, np.uint32)], kind="threadgroups")
    r = g.run(SRC, "tg_peek", (ntg,), (1024,), [None, np.zeros(ntg * 8192, np.uint32)],
              kind="threadgroups")
    out["tg_peek_after_fill_dispatch"] = _classify(r.bufs[1])
    # private arrays
    k = np.array([7], np.uint32)
    n = 1 << 16
    g.run(SRC, "pv_fill", (n,), (256,), [None, np.zeros(n, np.uint32), None, None, k])
    r = g.run(SRC, "pv_peek", (n,), (256,), [None, np.zeros(n, np.uint32), None, None, k])
    out["private_peek_after_fill"] = _classify(r.bufs[1], marker=0x5A000000)
    ntg = 8192
    r = g.run(SRC, "tg_peek_fill", (ntg,), (256,), [None, np.zeros(ntg * 512, np.uint32)],
              kind="threadgroups")
    a = r.bufs[1].reshape(-1, 2)
    out["tg_peek_then_fill_same_dispatch"] = {
        "threadgroups": ntg, "threads_seeing_nonzero": int((a[:, 0] > 0).sum()),
        "nonzero_words": int(a[:, 0].sum()),
        "sample": [hex(int(x)) for x in a[a[:, 0] > 0][:4, 1]]}
    n = 1 << 18
    r = g.run(SRC, "pv_peek_fill", (n,), (256,), [None, np.zeros(2 * n, np.uint32), None, None,
                                                  np.array([5], np.uint32)])
    a = r.bufs[1].reshape(-1, 2)
    out["private_peek_then_fill_same_dispatch"] = {"threads": n,
                                                   "threads_seeing_nonzero": int((a[:, 0] > 0).sum())}
    return out


def _classify(a, marker=0xA5000000):
    a = np.asarray(a)
    return {"words": int(a.size), "zero": int((a == 0).sum()),
            "stale_marker": int(((a & 0xFF000000) == marker).sum()),
            "other": int(((a != 0) & ((a & 0xFF000000) != marker)).sum()),
            "sample_other": [hex(int(x)) for x in a[(a != 0) & ((a & 0xFF000000) != marker)][:4]]}


TGMAP = HDR + r"""
kernel void tgmap(device uint* o [[buffer(0)]], constant uint& k [[buffer(1)]], uint lid [[thread_position_in_threadgroup]]) {
  threadgroup uint a[64];
  threadgroup uint b[64];
  a[lid] = 0x1000 + lid;
  b[lid] = 0x2000 + lid;
  threadgroup_barrier(mem_flags::mem_threadgroup);
  if (lid == 0 && k != 0xFFFFFFFF) ((volatile threadgroup uint*)a)[k] = 0xBAD;
  threadgroup_barrier(mem_flags::mem_threadgroup);
  for (uint i = lid; i < 16384; i += 64) o[i] = ((volatile threadgroup uint*)a)[i];
  o[16384 + lid] = b[lid];
  o[16384 + 64 + lid] = (uint)(ulong)(&a[0]); o[16384 + 128 + lid] = (uint)(ulong)(&b[0]);
}
kernel void tgleak(device uint* o [[buffer(0)]], uint lid [[thread_position_in_threadgroup]], uint tg [[threadgroup_position_in_grid]]) {
  threadgroup uint a[1024];
  for (uint r = 0; r < 4; ++r) {
    a[lid] = (tg << 16) | lid | 0x80000000u;
    threadgroup_barrier(mem_flags::mem_threadgroup);
    uint bad = 0;
    for (uint i = 1024 + lid; i < 16384; i += 1024) bad += (((volatile threadgroup uint*)a)[i] != 0);
    o[(tg * 4 + r) * 1024 + lid] = bad;
    threadgroup_barrier(mem_flags::mem_threadgroup);
  }
}
"""


def threadgroup_map():
    """Where do OOB indices of threadgroup array `a` land when `b` is live (both read)?"""
    g = gpu()
    out = {}
    for k in (0xFFFFFFFF, 64, 128, 300, 8192, 16384 + 64, 65536 + 64):
        r = g.run(TGMAP, "tgmap", (1,), (64,), [np.zeros(16384 + 192, np.uint32), np.array([k], np.uint32)],
                  kind="threadgroups")
        o = r.bufs[0]
        w = o[:16384]
        nz = np.nonzero(w)[0]
        out["none" if k == 0xFFFFFFFF else str(k)] = {
            "load_a[i]_nonzero_range": [int(nz.min()), int(nz.max())] if len(nz) else None,
            "b[0]": hex(int(o[16384])), "store_landed_at_a_index": [int(i) for i in np.nonzero(w == 0xBAD)[0][:4]],
            "addr_a": hex(int(o[16384 + 64])), "addr_b": hex(int(o[16384 + 128]))}
    ntg = 512
    r = g.run(TGMAP, "tgleak", (ntg,), (1024,), [np.zeros(ntg * 4 * 1024, np.uint32)], kind="threadgroups")
    out["concurrent_threadgroups_reading_past_4KiB_allocation_nonzero_words"] = int(r.bufs[0].sum())
    return out


def unbound_buffer():
    """Measure what an Apple GPU reads/writes at an unbound [[buffer(k)]] index vs setBuffer:nil,
    across encoders in one command buffer and across command buffers, and what Metal API
    validation (MTL_DEBUG_LAYER=1) reports."""
    import os
    import subprocess
    import sys

    g = gpu()
    M = g.M
    dev = g.dev
    q = dev.newCommandQueue()
    src = HDR + r"""
kernel void probe_unbound_ptr(device ulong* out [[buffer(0)]], device const uint* in [[buffer(1)]],
                              uint tid [[thread_position_in_grid]]) {
  out[tid] = (ulong)in;
}
kernel void probe_unbound_read(device uint* out [[buffer(0)]], device const uint* in [[buffer(1)]],
                               uint tid [[thread_position_in_grid]]) {
  out[tid] = in[tid];
}
kernel void probe_unbound_read_off(device uint* out [[buffer(0)]], device const uint* in [[buffer(1)]],
                                   uint tid [[thread_position_in_grid]]) {
  out[tid] = in[tid + 1024];
}
kernel void probe_unbound_write(device uint* out [[buffer(0)]], device uint* in [[buffer(1)]],
                                uint tid [[thread_position_in_grid]]) {
  in[tid] = 0x12345678u + tid;
  out[tid] = 0xDEADBEEFu;
}
kernel void probe_unbound_guarded(device uint* out [[buffer(0)]], device const uint* in [[buffer(1)]],
                                  uint tid [[thread_position_in_grid]]) {
  out[tid] = (in != nullptr) ? in[tid] : 0xCAFEBABEu;
}
"""
    lib, err = dev.newLibraryWithSource_options_error_(src, None, None)
    assert lib is not None, err

    def pso(name):
        p, e = dev.newComputePipelineStateWithFunction_error_(lib.newFunctionWithName_(name), None)
        assert p is not None, e
        return p

    out_buf = dev.newBufferWithLength_options_(32, M.MTLResourceStorageModeShared)
    in_buf = dev.newBufferWithLength_options_(32, M.MTLResourceStorageModeShared)
    np.frombuffer(in_buf.contents().as_buffer(32), dtype=np.uint32)[:4] = [
        0x11111111, 0x22222222, 0x33333333, 0x44444444
    ]

    def run_single(name, bind_nil=False, dtype=np.uint32):
        memoryview(out_buf.contents().as_buffer(32))[:] = b"\xaa" * 32
        cb = q.commandBuffer()
        enc = cb.computeCommandEncoder()
        enc.setComputePipelineState_(pso(name))
        enc.setBuffer_offset_atIndex_(out_buf, 0, 0)
        if bind_nil:
            enc.setBuffer_offset_atIndex_(None, 0, 1)
        enc.dispatchThreads_threadsPerThreadgroup_(M.MTLSize(4, 1, 1), M.MTLSize(4, 1, 1))
        enc.endEncoding()
        cb.commit()
        cb.waitUntilCompleted()
        vals = [hex(int(x)) for x in np.frombuffer(bytes(out_buf.contents().as_buffer(32)), dtype=dtype)[:4]]
        return {"status": int(cb.status()), "err": str(cb.error()) if cb.error() else None, "out": vals}

    def run_two_encoders(second_name, set_nil=False, dtype=np.uint32):
        memoryview(out_buf.contents().as_buffer(32))[:] = b"\xaa" * 32
        cb = q.commandBuffer()
        enc1 = cb.computeCommandEncoder()
        enc1.setComputePipelineState_(pso("probe_unbound_read"))
        enc1.setBuffer_offset_atIndex_(out_buf, 0, 0)
        enc1.setBuffer_offset_atIndex_(in_buf, 0, 1)
        enc1.dispatchThreads_threadsPerThreadgroup_(M.MTLSize(4, 1, 1), M.MTLSize(4, 1, 1))
        enc1.endEncoding()

        enc2 = cb.computeCommandEncoder()
        enc2.setComputePipelineState_(pso(second_name))
        enc2.setBuffer_offset_atIndex_(out_buf, 0, 0)
        if set_nil:
            enc2.setBuffer_offset_atIndex_(None, 0, 1)
        enc2.dispatchThreads_threadsPerThreadgroup_(M.MTLSize(4, 1, 1), M.MTLSize(4, 1, 1))
        enc2.endEncoding()
        cb.commit()
        cb.waitUntilCompleted()
        vals = [hex(int(x)) for x in np.frombuffer(bytes(out_buf.contents().as_buffer(32)), dtype=dtype)[:4]]
        return {"status": int(cb.status()), "err": str(cb.error()) if cb.error() else None, "out": vals}

    fresh_ptr = run_single("probe_unbound_ptr", dtype=np.uint64)
    fresh_read = run_single("probe_unbound_read")
    fresh_read_off = run_single("probe_unbound_read_off")
    fresh_write = run_single("probe_unbound_write")
    same_cb_ptr = run_two_encoders("probe_unbound_ptr", set_nil=False, dtype=np.uint64)
    same_cb_read = run_two_encoders("probe_unbound_read", set_nil=False)
    same_cb_guarded = run_two_encoders("probe_unbound_guarded", set_nil=False)
    next_cb_ptr = run_single("probe_unbound_ptr", dtype=np.uint64)
    same_cb_nil_ptr = run_two_encoders("probe_unbound_ptr", set_nil=True, dtype=np.uint64)

    # Check Metal API validation (MTL_DEBUG_LAYER=1, errors only) in an isolated child.
    child = (
        "import Metal\n"
        "dev = Metal.MTLCreateSystemDefaultDevice(); q = dev.newCommandQueue()\n"
        f"lib, _ = dev.newLibraryWithSource_options_error_({src!r}, None, None)\n"
        "out = dev.newBufferWithLength_options_(32, Metal.MTLResourceStorageModeShared)\n"
        "for name, nil in [('probe_unbound_guarded', False), ('probe_unbound_guarded', True)]:\n"
        "  p, _ = dev.newComputePipelineStateWithFunction_error_(lib.newFunctionWithName_(name), None)\n"
        "  cb = q.commandBuffer(); enc = cb.computeCommandEncoder()\n"
        "  enc.setComputePipelineState_(p); enc.setBuffer_offset_atIndex_(out, 0, 0)\n"
        "  if nil: enc.setBuffer_offset_atIndex_(None, 0, 1)\n"
        "  enc.dispatchThreads_threadsPerThreadgroup_(Metal.MTLSize(4,1,1), Metal.MTLSize(4,1,1))\n"
        "  enc.endEncoding(); cb.commit(); cb.waitUntilCompleted()\n"
    )
    env = dict(os.environ, MTL_DEBUG_LAYER="1", MTL_DEBUG_LAYER_ERROR_MODE="nslog",
               MTL_DEBUG_LAYER_WARNING_MODE="ignore")
    p = subprocess.run([sys.executable, "-c", child], env=env, capture_output=True, text=True, timeout=60)
    missing_lines = [line.split("] ", 1)[1] for line in p.stderr.splitlines()
                     if "missing Buffer binding" in line and "] " in line]

    in_addr = hex(int(in_buf.gpuAddress()))
    return {
        "fresh_cb_unbound_ptr": fresh_ptr,
        "fresh_cb_unbound_read": fresh_read,
        "fresh_cb_unbound_read_off4096": fresh_read_off,
        "fresh_cb_unbound_write": fresh_write,
        "same_cb_diff_encoder_leaks_prior_addr": same_cb_ptr["out"][0] == in_addr,
        "same_cb_diff_encoder_unbound_read": same_cb_read["out"],
        "same_cb_diff_encoder_guarded_takes_nonnull": same_cb_guarded["out"] == same_cb_read["out"],
        "next_cb_unbound_ptr_is_zero": all(x == "0x0" for x in next_cb_ptr["out"]),
        "same_cb_diff_encoder_set_nil_clears_to_zero": all(x == "0x0" for x in same_cb_nil_ptr["out"]),
        "api_validation_missing_binding_error_count": len(missing_lines),
        "api_validation_sample": missing_lines[0] if missing_lines else None,
    }


def run_all(validation=False):
    r = {"device": device(validation), "threadgroup": threadgroup(validation)}
    if not validation:
        r["initial_contents"] = initial_contents()
        r["threadgroup_map"] = threadgroup_map()
    return r


if __name__ == "__main__":
    import json
    print(json.dumps(run_all(), indent=1))
