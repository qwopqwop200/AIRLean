// Device pointers stored in memory by the host (argument-buffer style, like PyTorch's IndexAB
// and pointerArgs): the recorder lists the targets (Dispatch.resources) and where each pointer
// sits (Dispatch.pointer_fixups); the interpreter maps them to its own allocations.
#include <metal_stdlib>
using namespace metal;

struct Ptrs { device const float* src; device float* dst; };

// pointers passed by value with setBytes
kernel void ptr_gather_bytes(constant Ptrs& p [[buffer(0)]],
                             device const uint* idx [[buffer(1)]],
                             uint gid [[thread_position_in_grid]]) {
    p.dst[gid] = p.src[idx[gid]];
}

// pointers inside a device buffer
kernel void ptr_gather_buf(device const Ptrs* p [[buffer(0)]],
                           device const uint* idx [[buffer(1)]],
                           uint gid [[thread_position_in_grid]]) {
    p->dst[gid] = p->src[idx[gid]];
}

// plain gather (snapshot windows: the index buffer is only partly snapshotted)
kernel void gather_idx(device const float* src [[buffer(0)]],
                       device const uint* idx [[buffer(1)]],
                       device float* out [[buffer(2)]],
                       uint gid [[thread_position_in_grid]]) {
    out[gid] = src[idx[gid]];
}

// pointers inside a byte buffer (tinygrad master: `device uchar* args`)
kernel void ptr_gather_uchar(device const uchar* args [[buffer(0)]],
                             device const uint* idx [[buffer(1)]],
                             uint gid [[thread_position_in_grid]]) {
    device const Ptrs* p = (device const Ptrs*)args;
    p->dst[gid] = p->src[idx[gid]];
}

// an optional input the host may bind to nil (PyTorch 2.15 fused_adam's grad_scale / found_inf)
kernel void opt_scale(device float* out [[buffer(0)]],
                      device const float* scale [[buffer(1)]],
                      uint gid [[thread_position_in_grid]]) {
    out[gid] = scale ? out[gid] / *scale : out[gid];
}

// the same input without the null check
kernel void nil_read(device float* out [[buffer(0)]],
                     device const float* scale [[buffer(1)]],
                     uint gid [[thread_position_in_grid]]) {
    out[gid] = out[gid] / *scale;
}

// pointer arithmetic that leaves the array and comes back (PyTorch 2.15 sort_block_fkey's
// merge step: tv + st + hsz + diag - p)
kernel void gep_roundtrip(device const float* src [[buffer(0)]], device float* out [[buffer(1)]],
                          constant int2& ab [[buffer(2)]], uint i [[thread_position_in_grid]]) {
    threadgroup float tg[64];
    tg[i] = src[i];
    threadgroup_barrier(mem_flags::mem_threadgroup);
    threadgroup const float* p = tg + ab.x + i - ab.y;
    out[i] = *p;
}
