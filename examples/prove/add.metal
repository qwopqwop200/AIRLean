#include <metal_stdlib>
using namespace metal;

// Elementwise add with a bounds check: n is any value, not only the grid size.
kernel void add_u32(device const uint* a [[buffer(0)]], device const uint* b [[buffer(1)]],
                    device uint* out [[buffer(2)]], constant uint& n [[buffer(3)]],
                    uint i [[thread_position_in_grid]]) {
  if (i < n) out[i] = a[i] + b[i];
}
