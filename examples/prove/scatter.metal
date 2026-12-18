#include <metal_stdlib>
using namespace metal;

// out[idx[i]] = src[i]: a scatter store at an unconstrained computed offset. An index past the
// end of out writes out of bounds (found immediately by concrete samples; modelled symbolically).
kernel void scatter(device const uint* src [[buffer(0)]], device const uint* idx [[buffer(1)]],
                    device uint* out [[buffer(2)]], uint i [[thread_position_in_grid]]) {
  out[idx[i]] = src[i];
}
