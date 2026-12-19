// Kernels for tests/sem/test_sem_extent.py: reads outside the bound tensor's storage that stay
// inside the MTLBuffer (finding kind oob-tensor), and garbage through `freeze`.
#include <metal_stdlib>
using namespace metal;

// out[t] = w[idx[t]] (gather of one float per thread; embedding-style lookup)
kernel void gather_rows(device const float *w [[buffer(0)]],
                        device const int *idx [[buffer(1)]],
                        device float *out [[buffer(2)]],
                        uint t [[thread_position_in_grid]]) {
    out[t] = w[idx[t]];
}

// Vectorised load of a whole float4 at the tail; only lanes inside n are kept.
kernel void masked_vec_tail(device const float4 *w [[buffer(0)]],
                            device float *out [[buffer(1)]],
                            constant uint &n [[buffer(2)]],
                            uint t [[thread_position_in_grid]]) {
    float4 v = w[t];
    for (uint k = 0; k < 4; k++) {
        uint i = 4 * t + k;
        if (i < n) out[i] = v[k];
    }
}

// Vectorised copy: the tail float4 carries slack bytes into the destination's slack.
kernel void vec_copy(device const float4 *src [[buffer(0)]],
                     device float4 *dst [[buffer(1)]],
                     uint t [[thread_position_in_grid]]) {
    dst[t] = src[t];
}

// Negative-stride view: binds the last element of the storage and reads backwards.
kernel void reverse_view(device const float *w [[buffer(0)]],
                         device float *out [[buffer(1)]],
                         uint t [[thread_position_in_grid]]) {
    out[t] = *(w - int(t));
}

// Value read past the tensor used as an index.
kernel void stale_index(device const int *idx [[buffer(0)]],
                        device const float *w [[buffer(1)]],
                        device float *out [[buffer(2)]],
                        uint t [[thread_position_in_grid]]) {
    out[t] = w[idx[t + 1] & 0xffff];
}

// PyTorch Inductor-style emulated 64-bit simd product (pytorch/pytorch#207536): the lanes of a
// partial simdgroup shuffle from inactive lanes, the partial product goes through threadgroup
// memory to the first simdgroup, and lane 0 stores the total.
static inline long simd_prod64(long val) {
    for (ushort i = 16; i > 0; i /= 2) {
        val *= as_type<long>(simd_shuffle_and_fill_down(as_type<int2>(val), int2(0), i));
    }
    return as_type<long>(simd_broadcast(as_type<int2>(val), ushort(0)));
}

kernel void prod64_tg(device const int *in [[buffer(0)]],
                      device long *out [[buffer(1)]],
                      constant uint &size [[buffer(2)]],
                      uint idx [[thread_position_in_threadgroup]]) {
    threadgroup long data[32];
    long rc = simd_prod64(long(in[idx]));
    if (idx % 32 == 0) data[idx / 32] = rc;
    threadgroup_barrier(mem_flags::mem_threadgroup);
    uint nsimd = (size + 31) / 32;
    if (idx < 32) {
        long rc1 = simd_prod64(idx < nsimd ? data[idx] : 1);
        if (idx == 0) data[0] = rc1;
    }
    threadgroup_barrier(mem_flags::mem_threadgroup);
    if (idx == 0) out[0] = data[0];
}

// MLX scatter with a reversed index view (H-mlx4650): the index binding starts at its last
// element and the kernel reads backwards, before the binding offset
kernel void scatter_reversed(device const int *idx [[buffer(0)]],
                             device atomic_float *out [[buffer(1)]],
                             uint i [[thread_position_in_grid]]) {
    atomic_fetch_add_explicit(&out[idx[-int(i)]], 1.0f, memory_order_relaxed);
}
