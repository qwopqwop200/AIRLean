#include <metal_stdlib>
using namespace metal;

kernel void vec_add(
    device const float *a [[buffer(0)]],
    device float *b [[buffer(1)]],
    uint gid [[thread_position_in_grid]]) {
    b[gid] = a[gid] + 1.0f;
}
