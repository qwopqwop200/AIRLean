#include <metal_stdlib>
using namespace metal;

// out[i] = src[idx[i]], 0 for an index past the end of src.
kernel void gather(device const uint* src [[buffer(0)]], device const uint* idx [[buffer(1)]],
                   device uint* out [[buffer(2)]], uint i [[thread_position_in_grid]]) {
  uint j = idx[i];
  out[i] = j < 64 ? src[j] : 0;
}

// The same without the check: reads past src for a large index.
kernel void gather_unchecked(device const uint* src [[buffer(0)]], device const uint* idx [[buffer(1)]],
                             device uint* out [[buffer(2)]], uint i [[thread_position_in_grid]]) {
  out[i] = src[idx[i]];
}
