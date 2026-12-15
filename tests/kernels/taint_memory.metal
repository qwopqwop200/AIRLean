// Implicit flows through memory (docs/findings.md, "Taint follows implicit flows through memory").
// `gen` is an unrecorded input. With the real value (gen[0] = 3 for the float kernels,
// gen[0] = 0 for imp_addr) no kernel faults; with other values the index is n = 16, one past
// the end of `data` (16 floats).
#include <metal_stdlib>
using namespace metal;

// a store on an untaken tainted branch (threadgroup memory, another thread reads it)
kernel void imp_mem(device const float* gen [[buffer(0)]], device const float* data [[buffer(1)]],
                    device float* out [[buffer(2)]], constant uint& n [[buffer(3)]],
                    uint l [[thread_position_in_threadgroup]]) {
  threadgroup uint idx;
  if (l == 0) idx = n;
  threadgroup_barrier(mem_flags::mem_threadgroup);
  if (l == 1 && gen[0] > 2.0f) idx = 0;
  threadgroup_barrier(mem_flags::mem_threadgroup);
  if (l == 2) out[0] = data[idx];
}

// the same in device memory, one thread (volatile keeps the store and the reload)
kernel void imp_dev(device const float* gen [[buffer(0)]], device const float* data [[buffer(1)]],
                    device float* out [[buffer(2)]], constant uint& n [[buffer(3)]],
                    volatile device uint* s [[buffer(4)]]) {
  s[0] = n;
  if (gen[0] > 2.0f) s[0] = 0;
  out[0] = data[s[0]];
}

// a store through a tainted address leaves s[0] alone
kernel void imp_addr(device const int* gen [[buffer(0)]], device const float* data [[buffer(1)]],
                     device float* out [[buffer(2)]], constant uint& n [[buffer(3)]],
                     volatile device uint* s [[buffer(4)]]) {
  for (int i = 0; i < 8; i++) s[i] = n;
  s[gen[0] & 7] = 0;
  out[0] = data[s[0]];
}

// collateral: a tainted-branch store to tg[0] next to an exact store to tg[1]; the
// out-of-bounds read through tg[1] happens for every value of gen
kernel void imp_collateral(device const float* gen [[buffer(0)]],
                           device const float* data [[buffer(1)]], device float* out [[buffer(2)]],
                           constant uint& n [[buffer(3)]],
                           uint l [[thread_position_in_threadgroup]]) {
  threadgroup uint tg[2];
  if (l == 0) {
    if (gen[0] > 2.0f) tg[0] = 0;
    tg[1] = n;
  }
  threadgroup_barrier(mem_flags::mem_threadgroup);
  if (l == 1) out[0] = data[tg[1]];
}

// planted true positive: the tainted branch may write s[0] only (exact address, l = 0), s[1]
// holds n; the out-of-bounds read through s[1] happens for every value of gen
kernel void imp_exact_oob(device const float* gen [[buffer(0)]],
                          device const float* data [[buffer(1)]], device float* out [[buffer(2)]],
                          constant uint& n [[buffer(3)]], volatile device uint* s [[buffer(4)]],
                          uint l [[thread_position_in_threadgroup]]) {
  s[1] = n;
  if (gen[0] > 2.0f) s[l] = 0;
  out[0] = data[s[1]];
}

// a store through a tainted address taints all of s, nothing else: data[n] stays exact
kernel void imp_other_alloc(device const int* gen [[buffer(0)]],
                            device const float* data [[buffer(1)]], device float* out [[buffer(2)]],
                            constant uint& n [[buffer(3)]], volatile device uint* s [[buffer(4)]]) {
  s[gen[0] & 7] = 0;
  out[0] = data[n] + float(s[0]);
}

// a call to a function that is not inlined under a tainted branch: its writes are unknown,
// so every writable allocation becomes tainted (constant memory such as n is not writable)
__attribute__((noinline)) void imp_helper(volatile device uint* s) { s[0] = 0; }

kernel void imp_call(device const float* gen [[buffer(0)]], device const float* data [[buffer(1)]],
                     device float* out [[buffer(2)]], constant uint& n [[buffer(3)]],
                     volatile device uint* s [[buffer(4)]]) {
  s[0] = n;
  if (gen[0] > 2.0f) imp_helper(s);
  out[0] = data[s[0]] + data[n];
}

// a cross-threadgroup counter: thread 0 of each threadgroup takes a ticket from a plain
// counter (a real race, reported), and the threadgroup that draws ticket 3 reads data[n], one
// past the end, whatever gen holds (SUSPECT: the ticket is a racing read's value). Re-running
// the race's witness threadgroup alone draws another ticket
kernel void imp_counter(device const float* gen [[buffer(0)]],
                        device const float* data [[buffer(1)]], device float* out [[buffer(2)]],
                        constant uint& n [[buffer(3)]], volatile device uint* ctr [[buffer(4)]],
                        uint l [[thread_position_in_threadgroup]],
                        uint g [[threadgroup_position_in_grid]]) {
  if (l != 0) return;
  out[g] = gen[g];
  uint c = ctr[0];
  ctr[0] = c + 1;
  if (c == 3) out[4] = data[n];
}

// a loop whose trip count is generated, then an out-of-bounds read for every gen: a fill with
// a huge count (-1, max) stops at the step limit before the read ("not reached", not absent)
kernel void imp_loop(device const uint* gen [[buffer(0)]], device const float* data [[buffer(1)]],
                     device float* out [[buffer(2)]], constant uint& n [[buffer(3)]]) {
  float acc = 0.0f;
  for (uint i = 0; i < gen[0]; i++) acc += data[i & 15];
  out[0] = acc + data[n];
}

// a store through a tainted address that leaves s (an inbounds GEP out of its allocation, so
// the store is dropped as out of bounds): with gen[0] = 0xfffffff9 it writes s[1] = 0
kernel void imp_gep_oob(device const uint* gen [[buffer(0)]], device const float* data [[buffer(1)]],
                        device float* out [[buffer(2)]], constant uint& n [[buffer(3)]],
                        volatile device uint* s [[buffer(4)]]) {
  s[1] = n;
  s[gen[0] + 8] = 0;
  out[0] = data[s[1]];
}
