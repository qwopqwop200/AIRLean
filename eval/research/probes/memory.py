"""Memory model litmus tests on device memory: message passing (MP) across threadgroups
with plain / relaxed-atomic / fenced / acquire-release / coherent(device) accesses, store
buffering (SB), read-read coherence (CoRR), and intra-threadgroup visibility of device writes
across threadgroup_barrier(mem_none) vs mem_device."""
from __future__ import annotations

import numpy as np

from eval.research.harness import gpu

HDR = "#include <metal_stdlib>\nusing namespace metal;\n"

# Each threadgroup pair (2k writer, 2k+1 reader); lane 0 of simdgroup 0 runs the test; the
# other threads of the threadgroup stress the memory system with scattered writes to `scratch`.
# Locations are permuted so that data / flag of a pair live in different cache lines and the
# pairs interleave.
MP = HDR + r"""
constant uint VARIANT [[function_constant(0)]];
#define STRIDE 64u
kernel void mp(device uint* data [[buffer(0)]], device uint* flag [[buffer(1)]],
               device uint* res [[buffer(2)]], device uint* scratch [[buffer(3)]],
               constant uint& npairs [[buffer(4)]], constant uint& maxspin [[buffer(5)]],
               constant uint& seed [[buffer(6)]],
               uint lid [[thread_position_in_threadgroup]], uint tg [[threadgroup_position_in_grid]]) {
  uint k = tg >> 1;
  bool writer = (tg & 1) == 0;
  uint pk = (k * 2654435761u + seed) % npairs;      // permuted slot for data
  uint fk = (k * 40503u + seed * 7u + 13u) % npairs;  // a different permutation for flag
  device uint* d = data + pk * STRIDE;
  device uint* f = flag + fk * STRIDE;
  if (lid != 0) {
    // stress: scattered stores
    uint x = (tg * 1103515245u + lid * 12345u + seed);
    for (uint i = 0; i < 32; ++i) { x = x * 1664525u + 1013904223u; scratch[(x >> 8) & 0xFFFFF] = x; }
    return;
  }
  if (writer) {
    if (VARIANT == 0) { *(volatile device uint*)d = 1; *(volatile device uint*)f = 1; }
    if (VARIANT == 1) { atomic_store_explicit((device atomic_uint*)d, 1u, memory_order_relaxed);
                        atomic_store_explicit((device atomic_uint*)f, 1u, memory_order_relaxed); }
    if (VARIANT == 6) { *(volatile device uint*)d = 1;
                        atomic_store_explicit((device atomic_uint*)f, 1u, memory_order_relaxed); }
    if (VARIANT == 2) { *(volatile device uint*)d = 1;
                        atomic_thread_fence(mem_flags::mem_device, memory_order_seq_cst, thread_scope_device);
                        atomic_store_explicit((device atomic_uint*)f, 1u, memory_order_relaxed); }
#if __METAL_VERSION__ >= 410
    if (VARIANT == 3) { *(volatile device uint*)d = 1;
                        atomic_store_explicit((device atomic_uint*)f, 1u, memory_order_release, mem_flags::mem_device); }
#endif
    if (VARIANT == 4) { *(coherent(device) volatile device uint*)d = 1;
                        *(coherent(device) volatile device uint*)f = 1; }
    if (VARIANT == 5) { *(coherent(device) volatile device uint*)d = 1;
                        atomic_thread_fence(mem_flags::mem_device, memory_order_seq_cst, thread_scope_device);
                        atomic_store_explicit((device atomic_uint*)f, 1u, memory_order_relaxed); }
    // 7: threadgroup_barrier(mem_device) used as a fence (the other threads have returned,
    //    which does not block a barrier on Apple GPUs)
    if (VARIANT == 7) { *(volatile device uint*)d = 1;
                        threadgroup_barrier(mem_flags::mem_device);
                        atomic_store_explicit((device atomic_uint*)f, 1u, memory_order_relaxed); }
    // 8: seq_cst fences with threadgroup scope
    if (VARIANT == 8) { *(volatile device uint*)d = 1;
                        atomic_thread_fence(mem_flags::mem_device, memory_order_seq_cst, thread_scope_threadgroup);
                        atomic_store_explicit((device atomic_uint*)f, 1u, memory_order_relaxed); }
    // 9: device fence on the writer only; 10: on the reader only
    if (VARIANT == 9) { *(volatile device uint*)d = 1;
                        atomic_thread_fence(mem_flags::mem_device, memory_order_seq_cst, thread_scope_device);
                        atomic_store_explicit((device atomic_uint*)f, 1u, memory_order_relaxed); }
    if (VARIANT == 10) { *(volatile device uint*)d = 1;
                         atomic_store_explicit((device atomic_uint*)f, 1u, memory_order_relaxed); }
#if __METAL_VERSION__ >= 410
    // 11: release store, relaxed reader; 12: relaxed writer, acquire load
    if (VARIANT == 11) { *(volatile device uint*)d = 1;
                         atomic_store_explicit((device atomic_uint*)f, 1u, memory_order_release, mem_flags::mem_device); }
    if (VARIANT == 12) { *(volatile device uint*)d = 1;
                         atomic_store_explicit((device atomic_uint*)f, 1u, memory_order_relaxed); }
    // 13: release / acquire fences (acq_rel ordering, device scope)
    if (VARIANT == 13) { *(volatile device uint*)d = 1;
                         atomic_thread_fence(mem_flags::mem_device, memory_order_release, thread_scope_device);
                         atomic_store_explicit((device atomic_uint*)f, 1u, memory_order_relaxed); }
#endif
  } else {
    uint n = 0, r1 = 0, r2 = 0;
    if (VARIANT == 0) { while ((r1 = *(volatile device uint*)f) == 0 && n < maxspin) n++;
                        r2 = *(volatile device uint*)d; }
    if (VARIANT == 1) { while ((r1 = atomic_load_explicit((device atomic_uint*)f, memory_order_relaxed)) == 0 && n < maxspin) n++;
                        r2 = atomic_load_explicit((device atomic_uint*)d, memory_order_relaxed); }
    if (VARIANT == 2) { while ((r1 = atomic_load_explicit((device atomic_uint*)f, memory_order_relaxed)) == 0 && n < maxspin) n++;
                        atomic_thread_fence(mem_flags::mem_device, memory_order_seq_cst, thread_scope_device);
                        r2 = *(volatile device uint*)d; }
#if __METAL_VERSION__ >= 410
    if (VARIANT == 3) { while ((r1 = atomic_load_explicit((device atomic_uint*)f, memory_order_acquire, mem_flags::mem_device)) == 0 && n < maxspin) n++;
                        r2 = *(volatile device uint*)d; }
#endif
    if (VARIANT == 4) { while ((r1 = *(coherent(device) volatile device uint*)f) == 0 && n < maxspin) n++;
                        r2 = *(coherent(device) volatile device uint*)d; }
    if (VARIANT == 5) { while ((r1 = atomic_load_explicit((device atomic_uint*)f, memory_order_relaxed)) == 0 && n < maxspin) n++;
                        atomic_thread_fence(mem_flags::mem_device, memory_order_seq_cst, thread_scope_device);
                        r2 = *(coherent(device) volatile device uint*)d; }
    if (VARIANT == 6 || VARIANT == 9) { while ((r1 = atomic_load_explicit((device atomic_uint*)f, memory_order_relaxed)) == 0 && n < maxspin) n++;
                        r2 = *(volatile device uint*)d; }
    if (VARIANT == 7) { while ((r1 = atomic_load_explicit((device atomic_uint*)f, memory_order_relaxed)) == 0 && n < maxspin) n++;
                        threadgroup_barrier(mem_flags::mem_device);
                        r2 = *(volatile device uint*)d; }
    if (VARIANT == 8) { while ((r1 = atomic_load_explicit((device atomic_uint*)f, memory_order_relaxed)) == 0 && n < maxspin) n++;
                        atomic_thread_fence(mem_flags::mem_device, memory_order_seq_cst, thread_scope_threadgroup);
                        r2 = *(volatile device uint*)d; }
    if (VARIANT == 10) { while ((r1 = atomic_load_explicit((device atomic_uint*)f, memory_order_relaxed)) == 0 && n < maxspin) n++;
                         atomic_thread_fence(mem_flags::mem_device, memory_order_seq_cst, thread_scope_device);
                         r2 = *(volatile device uint*)d; }
#if __METAL_VERSION__ >= 410
    if (VARIANT == 11) { while ((r1 = atomic_load_explicit((device atomic_uint*)f, memory_order_relaxed)) == 0 && n < maxspin) n++;
                         r2 = *(volatile device uint*)d; }
    if (VARIANT == 12) { while ((r1 = atomic_load_explicit((device atomic_uint*)f, memory_order_acquire, mem_flags::mem_device)) == 0 && n < maxspin) n++;
                         r2 = *(volatile device uint*)d; }
    if (VARIANT == 13) { while ((r1 = atomic_load_explicit((device atomic_uint*)f, memory_order_relaxed)) == 0 && n < maxspin) n++;
                         atomic_thread_fence(mem_flags::mem_device, memory_order_acquire, thread_scope_device);
                         r2 = *(volatile device uint*)d; }
#endif
    res[k] = r1 * 2 + r2;
  }
}
// Store buffering: thread A: x=1; r0=y.  thread B: y=1; r1=x.  weak: r0==0 && r1==0.
kernel void sb(device atomic_uint* x [[buffer(0)]], device atomic_uint* y [[buffer(1)]],
               device uint* res [[buffer(2)]], constant uint& npairs [[buffer(4)]],
               constant uint& seed [[buffer(6)]],
               uint lid [[thread_position_in_threadgroup]], uint tg [[threadgroup_position_in_grid]]) {
  if (lid != 0) return;
  uint k = tg >> 1;
  uint px = ((k * 2654435761u + seed) % npairs) * STRIDE;
  uint py = ((k * 40503u + seed * 7u + 13u) % npairs) * STRIDE;
  if ((tg & 1) == 0) {
    atomic_store_explicit(&x[px], 1u, memory_order_relaxed);
    if (VARIANT == 2) atomic_thread_fence(mem_flags::mem_device, memory_order_seq_cst, thread_scope_device);
    res[2 * k] = atomic_load_explicit(&y[py], memory_order_relaxed);
  } else {
    atomic_store_explicit(&y[py], 1u, memory_order_relaxed);
    if (VARIANT == 2) atomic_thread_fence(mem_flags::mem_device, memory_order_seq_cst, thread_scope_device);
    res[2 * k + 1] = atomic_load_explicit(&x[px], memory_order_relaxed);
  }
}
// CoRR: writer tg increments x[k] 1..N (relaxed atomic stores); reader tg reads twice;
// violation: second read < first read. Uses permuted cache lines, arrival jitter, and
// helper-thread scratch traffic so writer and reader actually overlap in flight.
kernel void corr(device atomic_uint* x [[buffer(0)]], device uint* res [[buffer(2)]],
                 device uint* scratch [[buffer(3)]], constant uint& npairs [[buffer(4)]],
                 constant uint& iters [[buffer(5)]], constant uint& seed [[buffer(6)]],
                 uint lid [[thread_position_in_threadgroup]], uint tg [[threadgroup_position_in_grid]]) {
  uint k = tg >> 1;
  uint pk = (k * 2654435761u + seed) % npairs;
  if (lid != 0) {
    uint s = (tg * 1103515245u + lid * 12345u + seed);
    for (uint i = 0; i < 32; ++i) { s = s * 1664525u + 1013904223u; scratch[(s >> 8) & 0xFFFFF] = s; }
    return;
  }
  // Small per-tg ALU jitter so writer/reader pairs overlap across cache lines
  uint j = ((tg * 2246822519u + seed) & 63u);
  uint acc = seed ^ tg;
  for (uint t = 0; t < j; ++t) acc = acc * 1664525u + 1013904223u;
  device atomic_uint* p = &x[pk * STRIDE];
  if ((tg & 1) == 0) {
    for (uint i = 1; i <= iters; ++i) atomic_store_explicit(p, i, memory_order_relaxed);
  } else {
    uint viol = 0, seen = 0, inter = 0;
    for (uint i = 0; i < iters; ++i) {
      uint a = atomic_load_explicit(p, memory_order_relaxed);
      uint b = atomic_load_explicit(p, memory_order_relaxed);
      viol += (b < a);
      inter += (a > 0 && a < iters) || (b > 0 && b < iters);
      seen = max(seen, b);
    }
    res[3 * k] = viol; res[3 * k + 1] = seen + (acc & 0u); res[3 * k + 2] = inter;
  }
}
// Load buffering (LB): tg 2k: r0=y; x=1.  tg 2k+1: r1=x; y=1.  weak: r0==1 && r1==1.
kernel void lb(device atomic_uint* x [[buffer(0)]], device atomic_uint* y [[buffer(1)]],
               device uint* res [[buffer(2)]], device uint* scratch [[buffer(3)]],
               constant uint& npairs [[buffer(4)]], constant uint& seed [[buffer(6)]],
               uint lid [[thread_position_in_threadgroup]], uint tg [[threadgroup_position_in_grid]]) {
  if (lid != 0) {
    uint s = (tg * 1103515245u + lid * 12345u + seed);
    for (uint i = 0; i < 16; ++i) { s = s * 1664525u + 1013904223u; scratch[(s >> 8) & 0xFFFFF] = s; }
    return;
  }
  uint k = tg >> 1;
  uint px = ((k * 2654435761u + seed) % npairs) * STRIDE;
  uint py = ((k * 40503u + seed * 7u + 13u) % npairs) * STRIDE;
  if ((tg & 1) == 0) {
    uint r0 = atomic_load_explicit(&y[py], memory_order_relaxed);
    if (VARIANT == 2) atomic_thread_fence(mem_flags::mem_device, memory_order_seq_cst, thread_scope_device);
    atomic_store_explicit(&x[px], 1u, memory_order_relaxed);
    res[2 * k] = r0;
  } else {
    uint r1 = atomic_load_explicit(&x[px], memory_order_relaxed);
    if (VARIANT == 2) atomic_thread_fence(mem_flags::mem_device, memory_order_seq_cst, thread_scope_device);
    atomic_store_explicit(&y[py], 1u, memory_order_relaxed);
    res[2 * k + 1] = r1;
  }
}
// R litmus: tg 2k: x=1; y=1.  tg 2k+1: y=2; r0=x.  weak: final y==2 && r0==0.
kernel void r_litmus(device atomic_uint* x [[buffer(0)]], device atomic_uint* y [[buffer(1)]],
                     device uint* res [[buffer(2)]], device uint* scratch [[buffer(3)]],
                     constant uint& npairs [[buffer(4)]], constant uint& seed [[buffer(6)]],
                     uint lid [[thread_position_in_threadgroup]], uint tg [[threadgroup_position_in_grid]]) {
  if (lid != 0) {
    uint s = (tg * 1103515245u + lid * 12345u + seed);
    for (uint i = 0; i < 16; ++i) { s = s * 1664525u + 1013904223u; scratch[(s >> 8) & 0xFFFFF] = s; }
    return;
  }
  uint k = tg >> 1;
  uint px = ((k * 2654435761u + seed) % npairs) * STRIDE;
  uint py = ((k * 40503u + seed * 7u + 13u) % npairs) * STRIDE;
  if ((tg & 1) == 0) {
    atomic_store_explicit(&x[px], 1u, memory_order_relaxed);
    if (VARIANT == 2) atomic_thread_fence(mem_flags::mem_device, memory_order_seq_cst, thread_scope_device);
    atomic_store_explicit(&y[py], 1u, memory_order_relaxed);
  } else {
    atomic_store_explicit(&y[py], 2u, memory_order_relaxed);
    if (VARIANT == 2) atomic_thread_fence(mem_flags::mem_device, memory_order_seq_cst, thread_scope_device);
    res[k] = atomic_load_explicit(&x[px], memory_order_relaxed);
  }
}
// S litmus: tg 2k: x=1; y=1.  tg 2k+1: r0=y; x=2.  weak: r0==1 && final x==1.
kernel void s_litmus(device atomic_uint* x [[buffer(0)]], device atomic_uint* y [[buffer(1)]],
                     device uint* res [[buffer(2)]], device uint* scratch [[buffer(3)]],
                     constant uint& npairs [[buffer(4)]], constant uint& seed [[buffer(6)]],
                     uint lid [[thread_position_in_threadgroup]], uint tg [[threadgroup_position_in_grid]]) {
  if (lid != 0) {
    uint s = (tg * 1103515245u + lid * 12345u + seed);
    for (uint i = 0; i < 16; ++i) { s = s * 1664525u + 1013904223u; scratch[(s >> 8) & 0xFFFFF] = s; }
    return;
  }
  uint k = tg >> 1;
  uint px = ((k * 2654435761u + seed) % npairs) * STRIDE;
  uint py = ((k * 40503u + seed * 7u + 13u) % npairs) * STRIDE;
  if ((tg & 1) == 0) {
    atomic_store_explicit(&x[px], 1u, memory_order_relaxed);
    if (VARIANT == 2) atomic_thread_fence(mem_flags::mem_device, memory_order_seq_cst, thread_scope_device);
    atomic_store_explicit(&y[py], 1u, memory_order_relaxed);
  } else {
    uint r0 = atomic_load_explicit(&y[py], memory_order_relaxed);
    if (VARIANT == 2) atomic_thread_fence(mem_flags::mem_device, memory_order_seq_cst, thread_scope_device);
    atomic_store_explicit(&x[px], 2u, memory_order_relaxed);
    res[k] = r0;
  }
}
// 2+2W litmus: tg 2k: x=1; y=2.  tg 2k+1: y=1; x=2.  weak: final x==1 && final y==1.
kernel void w22(device atomic_uint* x [[buffer(0)]], device atomic_uint* y [[buffer(1)]],
                device uint* scratch [[buffer(3)]],
                constant uint& npairs [[buffer(4)]], constant uint& seed [[buffer(6)]],
                uint lid [[thread_position_in_threadgroup]], uint tg [[threadgroup_position_in_grid]]) {
  if (lid != 0) {
    uint s = (tg * 1103515245u + lid * 12345u + seed);
    for (uint i = 0; i < 16; ++i) { s = s * 1664525u + 1013904223u; scratch[(s >> 8) & 0xFFFFF] = s; }
    return;
  }
  uint k = tg >> 1;
  uint px = ((k * 2654435761u + seed) % npairs) * STRIDE;
  uint py = ((k * 40503u + seed * 7u + 13u) % npairs) * STRIDE;
  if ((tg & 1) == 0) {
    atomic_store_explicit(&x[px], 1u, memory_order_relaxed);
    if (VARIANT == 2) atomic_thread_fence(mem_flags::mem_device, memory_order_seq_cst, thread_scope_device);
    atomic_store_explicit(&y[py], 2u, memory_order_relaxed);
  } else {
    atomic_store_explicit(&y[py], 1u, memory_order_relaxed);
    if (VARIANT == 2) atomic_thread_fence(mem_flags::mem_device, memory_order_seq_cst, thread_scope_device);
    atomic_store_explicit(&x[px], 2u, memory_order_relaxed);
  }
}
// Intra-threadgroup: simdgroup 0 lane 0 writes device x; barrier(FLAGS); simdgroup 1 lane 0
// reads x. Repeated per iteration.
kernel void tgbar(volatile device uint* x [[buffer(0)]], device uint* res [[buffer(2)]],
                  constant uint& iters [[buffer(5)]],
                  uint lid [[thread_position_in_threadgroup]], uint tg [[threadgroup_position_in_grid]]) {
  uint stale = 0;
  volatile device uint* p = x + tg * STRIDE;
  for (uint i = 1; i <= iters; ++i) {
    if (lid == 0) *p = i;
    if (VARIANT == 0) threadgroup_barrier(mem_flags::mem_none);
    if (VARIANT == 1) threadgroup_barrier(mem_flags::mem_device);
    if (VARIANT == 2) threadgroup_barrier(mem_flags::mem_threadgroup);
    if (lid == 32) stale += (*p != i);
    if (VARIANT == 0) threadgroup_barrier(mem_flags::mem_none);
    if (VARIANT == 1) threadgroup_barrier(mem_flags::mem_device);
    if (VARIANT == 2) threadgroup_barrier(mem_flags::mem_threadgroup);
  }
  if (lid == 32) res[tg] = stale;
}
"""

VARIANTS = {0: "plain_volatile", 1: "relaxed_atomics", 2: "fence_seq_cst_device",
            3: "release_acquire(Metal4.1)", 4: "coherent(device)_plain",
            5: "coherent(device)_data+fence_seq_cst", 6: "plain_data+relaxed_atomic_flag",
            7: "relaxed_flag+threadgroup_barrier(mem_device)", 8: "fence_seq_cst_threadgroup_scope",
            9: "fence_writer_only", 10: "fence_reader_only", 11: "release_store+relaxed_load",
            12: "relaxed_store+acquire_load", 13: "release_fence+acquire_fence"}
METAL41 = (3, 11, 12, 13)


def mp(npairs=8192, reps=20, maxspin=100000, variants=None):
    g = gpu()
    out = {}
    for v, name in VARIANTS.items():
        if variants is not None and v not in variants:
            continue
        std = "4.1" if v in METAL41 else "3.2"
        weak = tot = timeouts = 0
        status = "ok"
        for rep in range(reps):
            r = g.run(MP, "mp", (2 * npairs,), (256,),
                      [np.zeros(npairs * 64, np.uint32), np.zeros(npairs * 64, np.uint32),
                       np.zeros(npairs, np.uint32), np.zeros(1 << 20, np.uint32),
                       np.array([npairs], np.uint32), np.array([maxspin], np.uint32),
                       np.array([rep * 7919 + 1], np.uint32)],
                      kind="threadgroups", std=std, consts={0: (v, np.uint32)}, timeout=60)
            if not r.ok:
                status = r.status + ": " + r.error[:200]
                break
            res = r.bufs[2]
            weak += int((res == 2).sum())
            timeouts += int((res < 2).sum())
            tot += npairs
        out[name] = {"status": status, "weak_flag1_data0": weak, "trials": tot,
                     "spin_gave_up": timeouts}
    return out


def sb(npairs=8192, reps=20):
    g = gpu()
    out = {}
    for v, name in ((1, "relaxed"), (2, "fence_seq_cst")):
        weak = tot = 0
        for rep in range(reps):
            r = g.run(MP, "sb", (2 * npairs,), (32,),
                      [np.zeros(npairs * 64, np.uint32), np.zeros(npairs * 64, np.uint32),
                       np.zeros(2 * npairs, np.uint32), None, np.array([npairs], np.uint32), None,
                       np.array([rep * 31 + 5], np.uint32)],
                      kind="threadgroups", consts={0: (v, np.uint32)}, std="3.2")
            res = r.bufs[2].reshape(-1, 2)
            weak += int(((res[:, 0] == 0) & (res[:, 1] == 0)).sum())
            tot += npairs
        out[name] = {"weak_r0_0_r1_0": weak, "trials": tot}
    return out


def corr(npairs=1024, iters=2000, reps=5):
    g = gpu()
    viol = pairs_tot = inter_readers = 0
    for rep in range(reps):
        r = g.run(MP, "corr", (2 * npairs,), (64,),
                  [np.zeros(npairs * 64, np.uint32), None, np.zeros(3 * npairs, np.uint32),
                   np.zeros(1 << 20, np.uint32), np.array([npairs], np.uint32),
                   np.array([iters], np.uint32), np.array([rep * 97 + 3], np.uint32)],
                  kind="threadgroups", consts={0: (0, np.uint32)}, std="3.2")
        res = r.bufs[2].reshape(-1, 3)
        viol += int(res[:, 0].sum())
        inter_readers += int((res[:, 2] > 0).sum())
        pairs_tot += npairs * iters
    return {"violations": viol, "read_pairs": pairs_tot,
            "readers_that_saw_intermediate_values": inter_readers}


def lb(npairs=8192, reps=10):
    g = gpu()
    out = {}
    for v, name in ((1, "relaxed"), (2, "fence_seq_cst")):
        weak = tot = 0
        for rep in range(reps):
            r = g.run(MP, "lb", (2 * npairs,), (64,),
                      [np.zeros(npairs * 64, np.uint32), np.zeros(npairs * 64, np.uint32),
                       np.zeros(2 * npairs, np.uint32), np.zeros(1 << 20, np.uint32),
                       np.array([npairs], np.uint32), None, np.array([rep * 53 + 7], np.uint32)],
                      kind="threadgroups", consts={0: (v, np.uint32)}, std="3.2")
            res = r.bufs[2].reshape(-1, 2)
            weak += int(((res[:, 0] == 1) & (res[:, 1] == 1)).sum())
            tot += npairs
        out[name] = {"weak_r0_1_r1_1": weak, "trials": tot}
    return out


def r_litmus(npairs=8192, reps=10):
    g = gpu()
    out = {}
    ks = np.arange(npairs, dtype=np.uint64)
    for v, name in ((1, "relaxed"), (2, "fence_seq_cst")):
        weak = tot = 0
        for rep in range(reps):
            seed = rep * 61 + 11
            r = g.run(MP, "r_litmus", (2 * npairs,), (64,),
                      [np.zeros(npairs * 64, np.uint32), np.zeros(npairs * 64, np.uint32),
                       np.zeros(npairs, np.uint32), np.zeros(1 << 20, np.uint32),
                       np.array([npairs], np.uint32), None, np.array([seed], np.uint32)],
                      kind="threadgroups", consts={0: (v, np.uint32)}, std="3.2")
            py = ((ks * 40503 + seed * 7 + 13) % npairs) * 64
            y_fin = r.bufs[1][py]
            r0 = r.bufs[2]
            weak += int(((y_fin == 2) & (r0 == 0)).sum())
            tot += npairs
        out[name] = {"weak_y2_r0_0": weak, "trials": tot}
    return out


def s_litmus(npairs=8192, reps=10):
    g = gpu()
    out = {}
    ks = np.arange(npairs, dtype=np.uint64)
    for v, name in ((1, "relaxed"), (2, "fence_seq_cst")):
        weak = tot = 0
        for rep in range(reps):
            seed = rep * 67 + 17
            r = g.run(MP, "s_litmus", (2 * npairs,), (64,),
                      [np.zeros(npairs * 64, np.uint32), np.zeros(npairs * 64, np.uint32),
                       np.zeros(npairs, np.uint32), np.zeros(1 << 20, np.uint32),
                       np.array([npairs], np.uint32), None, np.array([seed], np.uint32)],
                      kind="threadgroups", consts={0: (v, np.uint32)}, std="3.2")
            px = ((ks * 2654435761 + seed) % npairs) * 64
            x_fin = r.bufs[0][px]
            r0 = r.bufs[2]
            weak += int(((r0 == 1) & (x_fin == 1)).sum())
            tot += npairs
        out[name] = {"weak_r0_1_x1": weak, "trials": tot}
    return out


def w22(npairs=8192, reps=10):
    g = gpu()
    out = {}
    ks = np.arange(npairs, dtype=np.uint64)
    for v, name in ((1, "relaxed"), (2, "fence_seq_cst")):
        weak = tot = 0
        for rep in range(reps):
            seed = rep * 73 + 19
            r = g.run(MP, "w22", (2 * npairs,), (64,),
                      [np.zeros(npairs * 64, np.uint32), np.zeros(npairs * 64, np.uint32),
                       None, np.zeros(1 << 20, np.uint32),
                       np.array([npairs], np.uint32), None, np.array([seed], np.uint32)],
                      kind="threadgroups", consts={0: (v, np.uint32)}, std="3.2")
            px = ((ks * 2654435761 + seed) % npairs) * 64
            py = ((ks * 40503 + seed * 7 + 13) % npairs) * 64
            x_fin = r.bufs[0][px]
            y_fin = r.bufs[1][py]
            weak += int(((x_fin == 1) & (y_fin == 1)).sum())
            tot += npairs
        out[name] = {"weak_x1_y1": weak, "trials": tot}
    return out


def tgbar(ntg=1024, iters=500):
    g = gpu()
    out = {}
    for v, name in ((0, "mem_none"), (1, "mem_device"), (2, "mem_threadgroup")):
        r = g.run(MP, "tgbar", (ntg,), (64,),
                  [np.zeros(ntg * 64, np.uint32), None, np.zeros(ntg, np.uint32), None, None,
                   np.array([iters], np.uint32)],
                  kind="threadgroups", consts={0: (v, np.uint32)}, std="3.2")
        out[name] = {"status": r.status, "stale_reads": int(r.bufs[2].sum()) if r.ok else None,
                     "reads": ntg * iters}
    return out


def run_all():
    return {
        "message_passing": mp(),
        "store_buffering": sb(),
        "load_buffering": lb(),
        "r_litmus": r_litmus(),
        "s_litmus": s_litmus(),
        "two_plus_two_w": w22(),
        "corr": corr(),
        "tg_barrier_device": tgbar(),
    }


if __name__ == "__main__":
    import json
    print(json.dumps(run_all(), indent=1))
