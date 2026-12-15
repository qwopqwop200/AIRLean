#include <metal_stdlib>
using namespace metal;

// out[idx[i]] = src[i]: a store at a computed offset, which prove mode does not model. An index
// past the end of out writes out of bounds, and the concrete runs find one.
kernel void scatter(device const uint* src [[buffer(0)]], device const uint* idx [[buffer(1)]],
                    device uint* out [[buffer(2)]], uint i [[thread_position_in_grid]]) {
  out[idx[i]] = src[i];
}
