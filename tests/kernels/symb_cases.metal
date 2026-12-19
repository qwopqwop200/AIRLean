// Unit kernels for airlean.symb (symbolic all-threads / symbolic-size checks).
// *_bug kernels have a memory-safety / UB bug that only some threads hit; *_ok twins are
// safe for every thread of the launches used in tests/symb/test_symb.py.
#include <metal_stdlib>
using namespace metal;

// Out-of-bounds write only by thread 5 of threadgroup 37 (the concrete sampler of a
// 200-threadgroup launch does not run threadgroup 37).
kernel void mid_tg_oob_bug(device float* out [[buffer(0)]],
                           constant uint& n [[buffer(1)]],
                           uint tgid [[threadgroup_position_in_grid]],
                           uint tid [[thread_position_in_threadgroup]],
                           uint gid [[thread_position_in_grid]]) {
  if (gid < n) out[gid] = 1.0f;
  if (tgid == 37 && tid == 5) out[n + 1] = 0.0f;
}

kernel void mid_tg_oob_ok(device float* out [[buffer(0)]],
                          constant uint& n [[buffer(1)]],
                          uint tgid [[threadgroup_position_in_grid]],
                          uint tid [[thread_position_in_threadgroup]],
                          uint gid [[thread_position_in_grid]]) {
  if (gid < n) out[gid] = 1.0f;
  if (tgid == 37 && tid == 5) out[n - 1] = 0.0f;
}

// Unguarded elementwise kernel: safe with dispatchThreads(n) (partial edge threadgroup),
// out of bounds with dispatchThreadgroups(ceil(n / tg)).
kernel void noguard(device const float* a [[buffer(0)]],
                    device float* out [[buffer(1)]],
                    uint gid [[thread_position_in_grid]]) {
  out[gid] = 2.0f * a[gid];
}

// Division by zero in threadgroup 99 only.
kernel void mid_tg_div_bug(device uint* out [[buffer(0)]],
                           constant uint& n [[buffer(1)]],
                           uint tgid [[threadgroup_position_in_grid]],
                           uint gid [[thread_position_in_grid]]) {
  uint q = 1000u / (tgid - 99u);
  if (gid < n) out[gid] = q;
}

kernel void mid_tg_div_ok(device uint* out [[buffer(0)]],
                          constant uint& n [[buffer(1)]],
                          uint tgid [[threadgroup_position_in_grid]],
                          uint gid [[thread_position_in_grid]]) {
  uint q = 1000u / (tgid + 1u);
  if (gid < n) out[gid] = q;
}

// Strided loop with a thread-dependent (symbolic) trip count.
kernel void strided_sum_ok(device const float* in [[buffer(0)]],
                           device float* out [[buffer(1)]],
                           constant uint& n [[buffer(2)]],
                           uint tid [[thread_position_in_threadgroup]],
                           uint tsz [[threads_per_threadgroup]],
                           uint tgid [[threadgroup_position_in_grid]]) {
  float s = 0.0f;
  for (uint i = tid; i < n; i += tsz) s += in[i];
  out[tgid * tsz + tid] = s;
}

// Off-by-one in the loop bound: only the threads whose last index is n read past the end.
kernel void strided_sum_bug(device const float* in [[buffer(0)]],
                            device float* out [[buffer(1)]],
                            constant uint& n [[buffer(2)]],
                            uint tid [[thread_position_in_threadgroup]],
                            uint tsz [[threads_per_threadgroup]],
                            uint tgid [[threadgroup_position_in_grid]]) {
  float s = 0.0f;
  for (uint i = tid; i <= n; i += tsz) s += in[i];
  out[tgid * tsz + tid] = s;
}

// Thread-local array indexed by a thread-dependent value (lane 8 of every 9 overflows).
kernel void local_array_bug(device float* out [[buffer(0)]],
                            uint gid [[thread_position_in_grid]]) {
  float a[8];
  for (int i = 0; i < 8; i++) a[i] = float(i);
  out[gid] = a[gid % 9];
}

kernel void local_array_ok(device float* out [[buffer(0)]],
                           uint gid [[thread_position_in_grid]]) {
  float a[8];
  for (int i = 0; i < 8; i++) a[i] = float(i);
  out[gid] = a[gid % 8];
}

// Threadgroup memory indexed past its end by the last simdgroup of the threadgroup.
kernel void tg_mem_bug(device float* out [[buffer(0)]],
                       threadgroup float* sh [[threadgroup(0)]],
                       uint tid [[thread_position_in_threadgroup]],
                       uint gid [[thread_position_in_grid]]) {
  sh[tid + 1] = 1.0f;          // threadgroup(0) has tg-size floats
  threadgroup_barrier(mem_flags::mem_threadgroup);
  out[gid] = sh[tid];
}

kernel void tg_mem_ok(device float* out [[buffer(0)]],
                      threadgroup float* sh [[threadgroup(0)]],
                      uint tid [[thread_position_in_threadgroup]],
                      uint gid [[thread_position_in_grid]]) {
  sh[tid] = 1.0f;
  threadgroup_barrier(mem_flags::mem_threadgroup);
  out[gid] = sh[tid];
}

// Gather through an index buffer (data-dependent address).
kernel void gather(device const float* src [[buffer(0)]],
                   device const uint* idx [[buffer(1)]],
                   device float* out [[buffer(2)]],
                   uint gid [[thread_position_in_grid]]) {
  out[gid] = src[idx[gid]];
}

// Loop whose trip count is the thread index (one symbolic branch per iteration).
kernel void prefix_ok(device const float* in [[buffer(0)]],
                      device float* out [[buffer(1)]],
                      uint tid [[thread_position_in_threadgroup]],
                      uint gid [[thread_position_in_grid]]) {
  float s = 0.0f;
  for (uint i = 0; i <= tid; i++) s += in[i];
  out[gid] = s;
}
