#include <metal_stdlib>
using namespace metal;

// Inclusive prefix sum of 64 values (Hillis-Steele, in threadgroup memory).
kernel void scan_u32(device const uint* in [[buffer(0)]], device uint* out [[buffer(1)]],
                     threadgroup uint* tmp [[threadgroup(0)]],
                     uint lid [[thread_position_in_threadgroup]],
                     uint tsz [[threads_per_threadgroup]]) {
  tmp[lid] = in[lid];
  threadgroup_barrier(mem_flags::mem_threadgroup);
  for (uint d = 1; d < tsz; d <<= 1) {
    uint v = lid >= d ? tmp[lid - d] : 0;
    threadgroup_barrier(mem_flags::mem_threadgroup);
    tmp[lid] += v;
    threadgroup_barrier(mem_flags::mem_threadgroup);
  }
  out[lid] = tmp[lid];
}
