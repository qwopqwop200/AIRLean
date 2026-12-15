#include <metal_stdlib>
using namespace metal;

// Like MLX's scans: only the first `nsg` slots of a 32-slot threadgroup array are written,
// simdgroup 0 then scans all 32 slots; garbage only reaches discarded lanes.
kernel void garbage_branch_discarded(device float* out [[buffer(0)]],
                                     uint lid [[thread_index_in_threadgroup]],
                                     uint sg [[simdgroup_index_in_threadgroup]],
                                     uint lane [[thread_index_in_simdgroup]],
                                     uint nsg [[simdgroups_per_threadgroup]]) {
    threadgroup float sums[32];
    if (lane == 0) sums[sg] = float(sg + 1);
    threadgroup_barrier(mem_flags::mem_threadgroup);
    if (sg == 0) {
        float x = sums[lane];               // lanes >= nsg read garbage
        float y = (x > 2.0f) ? x : 0.0f;    // branch / select on garbage in discarded lanes
        float p = simd_prefix_exclusive_sum(y);
        if (lane < nsg) sums[lane] = p;
    }
    threadgroup_barrier(mem_flags::mem_threadgroup);
    if (lane == 0) out[sg] = sums[sg];
}

// The garbage decides whether device memory is written: a real bug.
kernel void garbage_branch_controls_store(device float* out [[buffer(0)]],
                                          uint lid [[thread_index_in_threadgroup]],
                                          uint sg [[simdgroup_index_in_threadgroup]],
                                          uint lane [[thread_index_in_simdgroup]]) {
    threadgroup float sums[32];
    if (lane == 0) sums[sg] = float(sg + 1);
    threadgroup_barrier(mem_flags::mem_threadgroup);
    if (sg == 0) {
        float x = sums[lane];
        if (x > 2.0f) {
            out[lane] = 1.0f;
        }
    }
}

// A [[function_constant]] argument that is disabled: whatever the encoder still has bound at
// that index (a stale setBytes from an earlier dispatch) is not an input of this kernel.
constant bool use_extra [[function_constant(0)]];
kernel void fc_disabled_arg(device float* out [[buffer(0)]],
                            constant float4& extra [[buffer(1), function_constant(use_extra)]],
                            uint gid [[thread_position_in_grid]]) {
    float v = 1.0f;
    if (use_extra) v = extra.w;
    out[gid] = v;
}

// ggml pattern: an absent optional input is bound to the same buffer as src0 and detected by
// pointer comparison. The "present" branch reads src2[n + i], which is past the binding.
kernel void alias_pointer_compare(device const float* src0 [[buffer(0)]],
                                  device const float* src2 [[buffer(1)]],
                                  device float* dst [[buffer(2)]],
                                  constant uint& n [[buffer(3)]],
                                  uint i [[thread_position_in_grid]]) {
  float v = src0[i];
  if (src2 != src0) {
    v += src2[n + i];
  }
  dst[i] = v;
}

// Two bindings of one MTLBuffer at different offsets: the pointer difference is the offset.
kernel void alias_pointer_diff(device const float* a [[buffer(0)]],
                               device const float* b [[buffer(1)]],
                               device long* dst [[buffer(2)]],
                               uint i [[thread_position_in_grid]]) {
  dst[i] = b - a;
}

// Like MLX affine_qvm with a vector shorter than 32: lanes past its end skip the load of their
// thread-local weights and multiply them by scale = s_out and x = 0. With s_out = 0 the garbage
// changes nothing unless it is inf or NaN; with s_out = 1 it reaches the output.
typedef struct { uint wi[2]; } vec_w;
kernel void garbage_times_zero(device const uint* w [[buffer(0)]],
                               device const float* x [[buffer(1)]],
                               device float* out [[buffer(2)]],
                               constant int& n [[buffer(3)]],
                               constant float& s_out [[buffer(4)]],
                               uint lane [[thread_index_in_simdgroup]]) {
    thread vec_w wl;
    thread float res[8] = {0};
    float xv = 0, s = s_out, b = 0;
    if ((int)lane < n) {
        wl = *((device vec_w*)(w + 2 * lane));
        xv = x[lane];
        s = 0.5f;
        b = 1.0f;
    }
    thread uint8_t* p = (thread uint8_t*)&wl;
    for (int i = 0; i < 8; i++) {
        res[i] += (s_out == 0 ? xv : 1.0f) * (s * float(p[i] & 15) + b);
    }
    for (int i = 0; i < 8; i++) {
        out[lane * 8 + i] = res[i];
    }
}
