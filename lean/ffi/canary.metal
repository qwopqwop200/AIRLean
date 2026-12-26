// Per-run canaries (airlean/canary.py). Keep them tiny: every check/analyze run with the GPU
// on runs them.
#include <metal_stdlib>
using namespace metal;

// out-of-bounds suite: stage A's validation replay must report each OOB kernel, never canary_inb
kernel void canary_oob(device uint* a [[buffer(0)]], uint i [[thread_position_in_grid]]) {
    a[i + 64] = 1u;
}
kernel void canary_oob_read(device const uint* a [[buffer(0)]], device uint* out [[buffer(1)]],
                            uint i [[thread_position_in_grid]]) {
    out[i] = a[i + 64];
}
kernel void canary_tg_oob(device uint* out [[buffer(0)]], uint i [[thread_position_in_grid]],
                          uint tid [[thread_index_in_threadgroup]]) {
    threadgroup uint tg[16];
    if (tid < 16) tg[tid] = 0u;
    tg[tid + 16] = tid + 1u;
    threadgroup_barrier(mem_flags::mem_threadgroup);
    out[i] = tg[tid % 16];
}
kernel void canary_tg_oob_read(device uint* out [[buffer(0)]], uint i [[thread_position_in_grid]],
                               uint tid [[thread_index_in_threadgroup]]) {
    threadgroup uint tg[16];
    if (tid < 16) tg[tid] = tid + 1u;
    threadgroup_barrier(mem_flags::mem_threadgroup);
    out[i] = tg[tid + 16];
}
kernel void canary_inb(device uint* a [[buffer(0)]], uint i [[thread_position_in_grid]]) {
    a[i] = 1u;
}

// racy pair: writer then reader of one buffer in a concurrent encoder (the ordering checker)
kernel void canary_writer(device uint* x [[buffer(0)]], uint i [[thread_position_in_grid]]) {
    x[i] = i * 3u + 1u;
}
kernel void canary_reader(device const uint* x [[buffer(0)]], device uint* y [[buffer(1)]],
                          uint i [[thread_position_in_grid]]) {
    y[i] = x[i] + 7u;
}
