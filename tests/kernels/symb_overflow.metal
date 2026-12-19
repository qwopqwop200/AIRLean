// 32-bit index overflow (tests/symb/test_symb.py, symbolic-size mode).
// out[i] = in[i * in_len / out_len] (nearest-neighbour resampling).
#include <metal_stdlib>
using namespace metal;

// BUG: the product gid * in_len is computed in 32 bits and reinterpreted as int: for
// out_len * in_len >= 2^31 it becomes negative and the read goes before the buffer.
kernel void resample_u32(device const float* in [[buffer(0)]],
                         device float* out [[buffer(1)]],
                         constant uint& in_len [[buffer(2)]],
                         constant uint& out_len [[buffer(3)]],
                         uint gid [[thread_position_in_grid]]) {
  if (gid >= out_len) return;
  int src = int(gid * in_len) / int(out_len);
  out[gid] = in[src];
}

// BUG (signed variant): int * int overflows (nsw poison) and the result is the address.
kernel void resample_i32(device const float* in [[buffer(0)]],
                         device float* out [[buffer(1)]],
                         constant int& in_len [[buffer(2)]],
                         constant int& out_len [[buffer(3)]],
                         uint gid [[thread_position_in_grid]]) {
  int i = int(gid);
  if (i >= out_len) return;
  int src = (i * in_len) / out_len;
  out[i] = in[src];
}

// FIXED: 64-bit index.
kernel void resample_u64(device const float* in [[buffer(0)]],
                         device float* out [[buffer(1)]],
                         constant uint& in_len [[buffer(2)]],
                         constant uint& out_len [[buffer(3)]],
                         uint gid [[thread_position_in_grid]]) {
  if (gid >= out_len) return;
  ulong src = ulong(gid) * in_len / out_len;
  out[gid] = in[src];
}
