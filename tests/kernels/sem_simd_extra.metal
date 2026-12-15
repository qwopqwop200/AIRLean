#include <metal_stdlib>
using namespace metal;

// Exclusive SIMD prefix sum where the lane `bad` feeds an uninitialised threadgroup value.
// Lane i's exclusive result depends on lanes < i only. Only lane `keep` stores (all lanes
// if keep == 0xffffffff).
kernel void prefix_excl_garbage(device const float *in [[buffer(0)]],
                                device float *out [[buffer(1)]],
                                constant uint &bad [[buffer(2)]],
                                constant uint &keep [[buffer(3)]],
                                uint lid [[thread_position_in_threadgroup]]) {
    threadgroup float tg[32];
    if (lid != bad)
        tg[lid] = in[lid];                  // the slot of lane `bad` stays uninitialised
    threadgroup_barrier(mem_flags::mem_threadgroup);
    float v = tg[lid];
    float r = simd_prefix_exclusive_sum(v);
    if (keep == 0xffffffffu || lid == keep)
        out[lid] = r;
}

kernel void prefix_incl_garbage(device const float *in [[buffer(0)]],
                                device float *out [[buffer(1)]],
                                constant uint &bad [[buffer(2)]],
                                uint lid [[thread_position_in_threadgroup]]) {
    threadgroup float tg[32];
    if (lid != bad)
        tg[lid] = in[lid];                  // the slot of lane `bad` stays uninitialised
    threadgroup_barrier(mem_flags::mem_threadgroup);
    float v = tg[lid];
    out[lid] = simd_prefix_inclusive_sum(v);
}

// a > b ? a - b : 0 is canonicalised to llvm.usub.sat
kernel void usub_sat(device const uint *a [[buffer(0)]],
                     device const uint *b [[buffer(1)]],
                     device uint *out [[buffer(2)]],
                     uint i [[thread_position_in_grid]]) {
    uint x = a[i], y = b[i];
    out[i] = x > y ? x - y : 0u;
}

kernel void frexp_f32(device const float *x [[buffer(0)]],
                      device float *m [[buffer(1)]],
                      device int *e [[buffer(2)]],
                      uint i [[thread_position_in_grid]]) {
    int ex;
    m[i] = frexp(x[i], ex);
    e[i] = ex;
}

// Inclusive scan with a constant filling value (torch nonzero's count_nonzero_prefix_sum).
// With a partial simdgroup, lanes below delta take the filling operand of an inactive lane.
kernel void fill_up_const_scan(device const uint *in [[buffer(0)]],
                               device uint *out [[buffer(1)]],
                               uint lid [[thread_position_in_threadgroup]]) {
    uint v = in[lid];
    for (ushort d = 1; d < 32; d *= 2)
        v += simd_shuffle_and_fill_up(v, 0u, d);
    out[lid] = v;
}

// A simdgroup_matrix fragment kept in private memory (the dynamic index keeps the array in
// an alloca), then element k of its 64-element storage read back through a pointer. A lane
// owns elements 0 and 1 only; the others are undefined.
kernel void sgmm_frag_lane(device const float *A [[buffer(0)]], device float *C [[buffer(1)]],
                           constant uint &k [[buffer(2)]],
                           uint lane [[thread_index_in_simdgroup]]) {
    simdgroup_float8x8 m[2];
    simdgroup_load(m[0], A, 8);
    simdgroup_load(m[1], A + 64, 8);
    simdgroup_multiply(m[k & 1], m[0], m[1]);
    thread float *p = (thread float *)&m[k & 1];
    C[lane] = p[k >> 1];
}
