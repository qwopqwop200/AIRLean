#include <metal_stdlib>
using namespace metal;

// Tree sum of one threadgroup's ints in threadgroup memory.
kernel void reduce_sum(device const int* in [[buffer(0)]], device int* out [[buffer(1)]],
                       threadgroup int* tmp [[threadgroup(0)]],
                       uint lid [[thread_position_in_threadgroup]],
                       uint tg [[threadgroup_position_in_grid]],
                       uint tsz [[threads_per_threadgroup]]) {
  tmp[lid] = in[tg * tsz + lid];
  threadgroup_barrier(mem_flags::mem_threadgroup);
  for (uint s = tsz / 2; s > 0; s >>= 1) {
    if (lid < s) tmp[lid] += tmp[lid + s];
    threadgroup_barrier(mem_flags::mem_threadgroup);
  }
  if (lid == 0) out[tg] = tmp[0];
}

// The same with the loop stopping one step early: out gets tmp[0] + ... without tmp[1]'s half.
kernel void reduce_sum_short(device const int* in [[buffer(0)]], device int* out [[buffer(1)]],
                             threadgroup int* tmp [[threadgroup(0)]],
                             uint lid [[thread_position_in_threadgroup]],
                             uint tg [[threadgroup_position_in_grid]],
                             uint tsz [[threads_per_threadgroup]]) {
  tmp[lid] = in[tg * tsz + lid];
  threadgroup_barrier(mem_flags::mem_threadgroup);
  for (uint s = tsz / 2; s > 1; s >>= 1) {
    if (lid < s) tmp[lid] += tmp[lid + s];
    threadgroup_barrier(mem_flags::mem_threadgroup);
  }
  if (lid == 0) out[tg] = tmp[0];
}
