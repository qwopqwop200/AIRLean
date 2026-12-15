#include <metal_stdlib>
using namespace metal;

// A multiplicative hash with a rotate, and a shift by an amount read from memory.
kernel void hash_u32(device const uint* x [[buffer(0)]], device uint* out [[buffer(1)]],
                     constant uint& s [[buffer(2)]], uint i [[thread_position_in_grid]]) {
  uint h = x[i] * 2654435761u;
  h = (h << 13) | (h >> 19);
  out[i] = h ^ (x[i] >> (s & 31));
}
