#include <metal_stdlib>
using namespace metal;

// 32-bit index arithmetic: a signed index shifted by a constant, sign-extended to address a
// pointer that is itself offset into the buffer.
kernel void gather_shift(device const uint* src [[buffer(0)]], device const int* idx [[buffer(1)]],
                         device uint* out [[buffer(2)]], uint i [[thread_position_in_grid]]) {
  device const uint* p = src + 8;
  int j = idx[i] - 5;
  out[i] = (j >= 0 && j < 24) ? p[j] : 0;
}

// The same with a narrow unsigned index, zero-extended.
kernel void gather_u16(device const uint* src [[buffer(0)]], device const ushort* idx [[buffer(1)]],
                       device uint* out [[buffer(2)]], uint i [[thread_position_in_grid]]) {
  ushort j = idx[i];
  out[i] = j < 32 ? src[j] : 0;
}
