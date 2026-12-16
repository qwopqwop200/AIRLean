#include <metal_stdlib>
#include "tile_math.h"
using namespace metal;

constant bool USE_CLAMP [[function_constant(0)]];

kernel void stencil_1d(
    device const float* inp [[buffer(0)]],
    device float* out [[buffer(1)]],
    constant uint& n [[buffer(2)]],
    threadgroup float* tile [[threadgroup(0)]],
    uint gid [[thread_position_in_grid]],
    uint lid [[thread_position_in_threadgroup]]
) {
    if (gid >= n) return;
    tile[lid] = inp[gid];
    threadgroup_barrier(mem_flags::mem_threadgroup);
    uint nbr = gid + STENCIL_RADIUS;
    if (USE_CLAMP) {
        nbr = clamp_u32(nbr, n);
    }
    out[gid] = 0.5f * (tile[lid] + inp[nbr]);
}
