// Cross-threadgroup synchronisation through atomics (sem_ref happens-before, C1/C8).
// Compiled with -std=metal4.1 (release/acquire atomics need the mem_flags overloads).
#include <metal_stdlib>
using namespace metal;

#define REL(p, v) atomic_store_explicit(p, v, memory_order_release, mem_flags::mem_device)
#define ACQ(p) atomic_load_explicit(p, memory_order_acquire, mem_flags::mem_device)
#define RLX_ST(p, v) atomic_store_explicit(p, v, memory_order_relaxed)
#define RLX_LD(p) atomic_load_explicit(p, memory_order_relaxed)
#define DEV_FENCE() atomic_thread_fence(mem_flags::mem_device, memory_order_seq_cst, thread_scope_device)

// message passing: threadgroup 0 publishes data[0], threadgroup 1 reads it if the flag is set
kernel void mp_relacq(device int* data [[buffer(0)]], device atomic_int* flag [[buffer(1)]],
                      device int* out [[buffer(2)]], uint tg [[threadgroup_position_in_grid]],
                      uint l [[thread_position_in_threadgroup]]) {
  if (l != 0) return;
  if (tg == 0) { data[0] = 42; REL(flag, 1); }
  else if (ACQ(flag) == 1) out[0] = data[0];
}

kernel void mp_relaxed(device int* data [[buffer(0)]], device atomic_int* flag [[buffer(1)]],
                       device int* out [[buffer(2)]], uint tg [[threadgroup_position_in_grid]],
                       uint l [[thread_position_in_threadgroup]]) {
  if (l != 0) return;
  if (tg == 0) { data[0] = 42; RLX_ST(flag, 1); }
  else if (RLX_LD(flag) == 1) out[0] = data[0];
}

// the consumer waits for the flag: it reads data[0] in every schedule
kernel void mp_relaxed_spin(device int* data [[buffer(0)]], device atomic_int* flag [[buffer(1)]],
                            device int* out [[buffer(2)]], uint tg [[threadgroup_position_in_grid]],
                            uint l [[thread_position_in_threadgroup]]) {
  if (l != 0) return;
  if (tg == 0) { data[0] = 42; RLX_ST(flag, 1); }
  else { while (RLX_LD(flag) != 1) {} out[0] = data[0]; }
}

kernel void mp_fence(device int* data [[buffer(0)]], device atomic_int* flag [[buffer(1)]],
                     device int* out [[buffer(2)]], uint tg [[threadgroup_position_in_grid]],
                     uint l [[thread_position_in_threadgroup]]) {
  if (l != 0) return;
  if (tg == 0) { data[0] = 42; DEV_FENCE(); RLX_ST(flag, 1); }
  else { int f = RLX_LD(flag); DEV_FENCE(); if (f == 1) out[0] = data[0]; }
}

// fence only on the producer side: the consumer's plain read is not ordered
kernel void mp_fence_one_side(device int* data [[buffer(0)]], device atomic_int* flag [[buffer(1)]],
                              device int* out [[buffer(2)]], uint tg [[threadgroup_position_in_grid]],
                              uint l [[thread_position_in_threadgroup]]) {
  if (l != 0) return;
  if (tg == 0) { data[0] = 42; DEV_FENCE(); RLX_ST(flag, 1); }
  else { while (RLX_LD(flag) != 1) {} out[0] = data[0]; }
}

// every thread of threadgroup 0 writes, barrier, thread 0 publishes; threadgroup 1 thread 0
// acquires, barrier, every thread reads
kernel void mp_barrier_relacq(device int* data [[buffer(0)]], device atomic_int* flag [[buffer(1)]],
                              device int* out [[buffer(2)]], uint tg [[threadgroup_position_in_grid]],
                              uint l [[thread_position_in_threadgroup]]) {
  threadgroup int ok;
  if (tg == 0) {
    data[l] = int(l) + 1;
    threadgroup_barrier(mem_flags::mem_device);
    if (l == 0) REL(flag, 1);
  } else {
    if (l == 0) ok = ACQ(flag);
    threadgroup_barrier(mem_flags::mem_device | mem_flags::mem_threadgroup);
    if (ok == 1) out[l] = data[l];
  }
}

// the same with a relaxed flag: synchronised only through threadgroup_barrier(mem_device)
kernel void mp_barrier_relaxed(device int* data [[buffer(0)]], device atomic_int* flag [[buffer(1)]],
                               device int* out [[buffer(2)]], uint tg [[threadgroup_position_in_grid]],
                               uint l [[thread_position_in_threadgroup]]) {
  threadgroup int ok;
  if (tg == 0) {
    data[l] = int(l) + 1;
    threadgroup_barrier(mem_flags::mem_device);
    if (l == 0) RLX_ST(flag, 1);
  } else {
    if (l == 0) ok = RLX_LD(flag);
    threadgroup_barrier(mem_flags::mem_device | mem_flags::mem_threadgroup);
    if (ok == 1) out[l] = data[l];
  }
}

// threadgroup 0 spins until the *last* threadgroup publishes (occupancy-dependent)
kernel void spin_on_later(device int* data [[buffer(0)]], device atomic_int* flag [[buffer(1)]],
                          device int* out [[buffer(2)]], uint tg [[threadgroup_position_in_grid]],
                          uint ntg [[threadgroups_per_grid]], uint l [[thread_position_in_threadgroup]]) {
  if (l != 0) return;
  if (tg == ntg - 1) { data[0] = 42; REL(flag, 1); }
  else if (tg == 0) { while (ACQ(flag) == 0) {} out[0] = data[0]; }
}

// a later threadgroup spins on an earlier one (in launch order: always completes)
kernel void spin_on_earlier(device int* data [[buffer(0)]], device atomic_int* flag [[buffer(1)]],
                            device int* out [[buffer(2)]], uint tg [[threadgroup_position_in_grid]],
                            uint ntg [[threadgroups_per_grid]], uint l [[thread_position_in_threadgroup]]) {
  if (l != 0) return;
  if (tg == 0) { data[0] = 42; REL(flag, 1); }
  else if (tg == ntg - 1) { while (ACQ(flag) == 0) {} out[0] = data[0]; }
}

// every wait is released earlier: by the previous threadgroup, or by another thread of the
// same threadgroup (lean/AIRLean/Model/Progress.lean, Released)
kernel void spin_chain(device atomic_int* fl [[buffer(0)]], device int* out [[buffer(2)]],
                       uint tg [[threadgroup_position_in_grid]],
                       uint l [[thread_position_in_threadgroup]]) {
  if (l == 1) {
    if (tg > 0) { while (ACQ(&fl[2 * tg - 1]) == 0) {} }
    REL(&fl[2 * tg], 1);
  } else if (l == 0) {                    // runs first in the interpreter and spins
    while (ACQ(&fl[2 * tg]) == 0) {}
    out[tg] = int(tg) + 1;
    REL(&fl[2 * tg + 1], 1);
  }
}

// spins on a flag nobody in the dispatch sets
kernel void spin_forever(device atomic_int* flag [[buffer(1)]], device int* out [[buffer(2)]],
                         uint l [[thread_position_in_threadgroup]]) {
  if (l != 0) return;
  while (RLX_LD(flag) == 0) {}
  out[0] = 1;
}

// "last block" reduction (threadfence reduction): partial sums published with a fence, the
// last threadgroup to arrive (relaxed counter) reads them all after an acquire fence
kernel void last_block_sum(device int* partial [[buffer(0)]], device atomic_int* count [[buffer(1)]],
                           device int* out [[buffer(2)]], uint tg [[threadgroup_position_in_grid]],
                           uint ntg [[threadgroups_per_grid]], uint l [[thread_position_in_threadgroup]]) {
  if (l != 0) return;
  partial[tg] = int(tg) + 1;
  DEV_FENCE();
  int prev = atomic_fetch_add_explicit(count, 1, memory_order_relaxed);
  if (prev == int(ntg) - 1) {
    DEV_FENCE();
    int s = 0;
    for (uint i = 0; i < ntg; ++i) s += partial[i];
    out[0] = s;
  }
}

// the same without fences: relaxed counter only
kernel void last_block_sum_relaxed(device int* partial [[buffer(0)]], device atomic_int* count [[buffer(1)]],
                                   device int* out [[buffer(2)]], uint tg [[threadgroup_position_in_grid]],
                                   uint ntg [[threadgroups_per_grid]], uint l [[thread_position_in_threadgroup]]) {
  if (l != 0) return;
  partial[tg] = int(tg) + 1;
  int prev = atomic_fetch_add_explicit(count, 1, memory_order_relaxed);
  if (prev == int(ntg) - 1) {
    int s = 0;
    for (uint i = 0; i < ntg; ++i) s += partial[i];
    out[0] = s;
  }
}

// acq_rel RMW chain (Metal 4.1 orders on read-modify-write)
kernel void last_block_sum_acqrel(device int* partial [[buffer(0)]], device atomic_int* count [[buffer(1)]],
                                  device int* out [[buffer(2)]], uint tg [[threadgroup_position_in_grid]],
                                  uint ntg [[threadgroups_per_grid]], uint l [[thread_position_in_threadgroup]]) {
  if (l != 0) return;
  partial[tg] = int(tg) + 1;
  int prev = atomic_fetch_add_explicit(count, 1, memory_order_acq_rel, mem_flags::mem_device);
  if (prev == int(ntg) - 1) {
    int s = 0;
    for (uint i = 0; i < ntg; ++i) s += partial[i];
    out[0] = s;
  }
}

// same-simdgroup conflicts: convergent store-then-load vs divergent branch arms (C3)
kernel void sg_convergent(device int* buf [[buffer(0)]], device int* out [[buffer(2)]],
                          uint l [[thread_position_in_threadgroup]]) {
  buf[l] = int(l);
  out[l] = buf[(l + 1) % 32];
}

kernel void sg_divergent(device int* buf [[buffer(0)]], device int* out [[buffer(2)]],
                         uint l [[thread_position_in_threadgroup]]) {
  if (l & 1) buf[l] = int(l);
  else out[l] = buf[l + 1];
}

// two guarded regions one after the other (each block reaches the next, neither dominates):
// under lock-step the read region completes in every lane before the write region starts
kernel void sg_sequential(device int* buf [[buffer(0)]], device int* out [[buffer(2)]],
                          uint l [[thread_position_in_threadgroup]]) {
  if (l < 16) out[l] = buf[l + 16];
  if (l >= 16) buf[l] = int(l);
}

// a collective that only one arm executes does not order the lanes of the other arm: the GPU
// ran the collective's arm first (M4 Pro: out[16..31] = 16), the interpreter the other one
kernel void sg_divergent_collective(device int* buf [[buffer(0)]], device int* out [[buffer(2)]],
                                    uint l [[thread_position_in_threadgroup]]) {
  if (l < 16) {
    int v = simd_sum(1);
    buf[l] = v;
  } else {
    out[l] = buf[l - 16];
  }
}

// lanes 24..31 return first; the collective of every other lane still orders their accesses
kernel void sg_collective_after_return(device int* buf [[buffer(0)]], device int* out [[buffer(2)]],
                                       uint l [[thread_position_in_threadgroup]]) {
  if (l >= 24) return;
  buf[l] = int(l);
  int s = simd_sum(1);
  out[l] = buf[(l + 1) % 24] + s;
}

// tile counter claimed with fetch_add (decoupled look-back scans): the counter's initial
// contents may be unknown (invalid snapshot); the claimed id indexes memory
kernel void claim_tile(device int* data [[buffer(0)]], device atomic_int* counter [[buffer(1)]],
                       device int* out [[buffer(2)]], uint l [[thread_position_in_threadgroup]]) {
  threadgroup int tile;
  if (l == 0) tile = atomic_fetch_add_explicit(counter, 1, memory_order_relaxed);
  threadgroup_barrier(mem_flags::mem_threadgroup);
  out[tile * 32 + l] = data[tile * 32 + l];
}

// ---------------------------------------------------------------- device-wide synchronisation
// Decoupled look-back scan over 32-element tiles, one tile per threadgroup (static tile id:
// threadgroups launch in index order, so a tile only waits for earlier tiles). flag[t]: 0 not
// ready, 1 aggregate in agg[t], 2 inclusive prefix in incl[t]; the values are plain data.
#define DLB_SCAN(NAME, STF, LDF)                                                              \
kernel void NAME(device const int* in [[buffer(0)]], device atomic_int* flag [[buffer(1)]],  \
                 device int* out [[buffer(2)]], device int* agg [[buffer(3)]],               \
                 device int* incl [[buffer(4)]], uint tg [[threadgroup_position_in_grid]],   \
                 uint l [[thread_position_in_threadgroup]]) {                                \
  threadgroup int pre;                                                                       \
  int v = in[tg * 32 + l];                                                                   \
  int s = simd_prefix_inclusive_sum(v);                                                      \
  int a = simd_sum(v);                                                                       \
  if (l == 0) {                                                                              \
    int p = 0;                                                                               \
    if (tg == 0) { incl[0] = a; STF(&flag[0], 2); }                                          \
    else {                                                                                   \
      agg[tg] = a; STF(&flag[tg], 1);                                                        \
      for (int j = int(tg) - 1; j >= 0; --j) {                                               \
        int f;                                                                               \
        while ((f = LDF(&flag[j])) == 0) {}                                                  \
        if (f == 2) { p += incl[j]; break; }                                                 \
        p += agg[j];                                                                         \
      }                                                                                      \
      incl[tg] = p + a; STF(&flag[tg], 2);                                                   \
    }                                                                                        \
    pre = p;                                                                                 \
  }                                                                                          \
  threadgroup_barrier(mem_flags::mem_threadgroup);                                           \
  out[tg * 32 + l] = pre + s;                                                                \
}
DLB_SCAN(dlb_scan_relacq, REL, ACQ)
DLB_SCAN(dlb_scan_relaxed, RLX_ST, RLX_LD)

// the same with relaxed flags and device-scope seq_cst fences around them
#define FST(p, v) (DEV_FENCE(), RLX_ST(p, v))
inline int fld(device atomic_int* p) { int f = RLX_LD(p); DEV_FENCE(); return f; }
DLB_SCAN(dlb_scan_fence, FST, fld)

// Split-K semaphore: threadgroup k adds its partial results to out[] after threadgroup k-1
// (serialised by a semaphore), the usual "stream-K / split-K fixup" pattern.
#define SPLITK(NAME, WAIT, POST)                                                             \
kernel void NAME(device const int* part [[buffer(0)]], device atomic_int* sem [[buffer(1)]], \
                 device int* out [[buffer(2)]], uint tg [[threadgroup_position_in_grid]],    \
                 uint l [[thread_position_in_threadgroup]]) {                                \
  if (l == 0) { WAIT; }                                                                      \
  threadgroup_barrier(mem_flags::mem_device);                                                \
  out[l] += part[tg * 32 + l];                                                               \
  threadgroup_barrier(mem_flags::mem_device);                                                \
  if (l == 0) { POST; }                                                                      \
}
SPLITK(splitk_relacq, while (ACQ(sem) != int(tg)) {}, REL(sem, int(tg) + 1))
SPLITK(splitk_fence, while (RLX_LD(sem) != int(tg)) {} DEV_FENCE(),
       DEV_FENCE(); RLX_ST(sem, int(tg) + 1))
SPLITK(splitk_relaxed, while (RLX_LD(sem) != int(tg)) {}, RLX_ST(sem, int(tg) + 1))
// a fence with threadgroup scope does not order device memory across threadgroups
#define TG_FENCE() atomic_thread_fence(mem_flags::mem_device, memory_order_seq_cst, thread_scope_threadgroup)
SPLITK(splitk_tgfence, while (RLX_LD(sem) != int(tg)) {} TG_FENCE(),
       TG_FENCE(); RLX_ST(sem, int(tg) + 1))

// "last block" reduction with every thread contributing: partial sums written by all threads,
// a device fence, a barrier, then thread 0 counts (CUDA threadFenceReduction)
kernel void last_block_wide(device int* partial [[buffer(0)]], device atomic_int* count [[buffer(1)]],
                            device int* out [[buffer(2)]], uint tg [[threadgroup_position_in_grid]],
                            uint ntg [[threadgroups_per_grid]], uint l [[thread_position_in_threadgroup]]) {
  threadgroup bool last;
  partial[tg * 32 + l] = int(tg) + 1;
  DEV_FENCE();
  threadgroup_barrier(mem_flags::mem_device);
  if (l == 0) last = atomic_fetch_add_explicit(count, 1, memory_order_relaxed) == int(ntg) - 1;
  threadgroup_barrier(mem_flags::mem_threadgroup);
  if (last) {
    DEV_FENCE();
    int s = 0;
    for (uint i = 0; i < ntg; ++i) s += partial[i * 32 + l];
    out[l] = s;
  }
}

// One thread writes two bytes of the last, partial word of a 6-byte buffer (the word has
// only two bytes): the per-byte write record must not index past them.
kernel void bytes_in_partial_word(device uchar* out [[buffer(0)]], uint i [[thread_position_in_grid]]) {
  if (i == 0) { out[4] = 1; out[5] = 2; }
}
