// Stage 8 golden kernel cases: SpecUlp (fast::exp), depth2d OOB, texture race,
// simdgroup_barrier divergence, relaxed-flag race, infinite loop, and non-resident pointer.
#include <metal_stdlib>
using namespace metal;

kernel void spec_ulp_branch_bug(
    device const float* x [[buffer(0)]],
    device float* out [[buffer(1)]],
    uint tid [[thread_position_in_grid]])
{
    float y = fast::exp(x[tid]);
    if (y > 0.0f) {
        out[tid + 16] = 1.0f;
    }
}

kernel void spec_ulp_branch_ok(
    device const float* x [[buffer(0)]],
    device float* out [[buffer(1)]],
    uint tid [[thread_position_in_grid]])
{
    float y = fast::exp(x[tid]);
    if (y > 0.0f) {
        out[tid] = 1.0f;
    }
}

kernel void spec_ulp_straddle_suspect(
    device const float* x [[buffer(0)]],
    device float* out [[buffer(1)]],
    uint tid [[thread_position_in_grid]])
{
    if (fast::sin(x[tid]) >= 0.8414709f) {
        out[tid + 16] = 1.0f;
    }
}

kernel void tex_depth_read(
    depth2d<float, access::read> dp [[texture(0)]],
    device float* out [[buffer(0)]],
    uint tid [[thread_position_in_grid]])
{
    out[tid] = dp.read(uint2(tid, 0));
}

kernel void tex_race_bug(
    texture2d<float, access::read_write> tex [[texture(0)]],
    device float* out [[buffer(0)]],
    uint tid [[thread_position_in_threadgroup]])
{
    tex.write(float4(float(tid), 0.0f, 0.0f, 1.0f), uint2(tid, 0));
    float4 v = tex.read(uint2((tid + 1) % 8, 0));
    out[tid] = v.x;
}

kernel void tex_race_ok(
    texture2d<float, access::read_write> tex [[texture(0)]],
    device float* out [[buffer(0)]],
    uint tid [[thread_position_in_threadgroup]])
{
    tex.write(float4(float(tid), 0.0f, 0.0f, 1.0f), uint2(tid, 0));
    tex.fence();
    threadgroup_barrier(mem_flags::mem_texture);
    float4 v = tex.read(uint2((tid + 1) % 8, 0));
    out[tid] = v.x;
}

kernel void simd_bar_bug(
    device float* out [[buffer(0)]],
    uint tid [[thread_position_in_threadgroup]])
{
    threadgroup float scratch[64];
    scratch[tid] = float(tid);
    if (tid < 16) {
        simdgroup_barrier(mem_flags::mem_threadgroup);
    }
    out[tid] = scratch[tid];
}

kernel void simd_bar_ok(
    device float* out [[buffer(0)]],
    uint tid [[thread_position_in_threadgroup]])
{
    threadgroup float scratch[64];
    scratch[tid] = float(tid);
    if (tid < 32) {
        simdgroup_barrier(mem_flags::mem_threadgroup);
    }
    out[tid] = scratch[tid];
}

kernel void mp_relaxed_bug(
    device int* data [[buffer(0)]],
    device atomic_int* flag [[buffer(1)]],
    device int* out [[buffer(2)]],
    uint tg [[threadgroup_position_in_grid]])
{
    if (tg == 0) {
        data[0] = 42;
        atomic_store_explicit(flag, 1, memory_order_relaxed);
    } else if (tg == 1) {
        while (atomic_load_explicit(flag, memory_order_relaxed) != 1) {}
        out[0] = data[0];
    }
}

kernel void mp_relacq_ok(
    device int* data [[buffer(0)]],
    device atomic_int* flag [[buffer(1)]],
    device int* out [[buffer(2)]],
    uint tg [[threadgroup_position_in_grid]])
{
    if (tg == 0) {
        data[0] = 42;
        atomic_thread_fence(mem_flags::mem_device, memory_order_seq_cst, thread_scope_device);
        atomic_store_explicit(flag, 1, memory_order_relaxed);
    } else if (tg == 1) {
        while (atomic_load_explicit(flag, memory_order_relaxed) != 1) {}
        atomic_thread_fence(mem_flags::mem_device, memory_order_seq_cst, thread_scope_device);
        out[0] = data[0];
    }
}

kernel void stride_loop(
    device const int* in [[buffer(0)]],
    device int* out [[buffer(1)]],
    uint gid [[thread_position_in_grid]])
{
    int stride = in[0];
    int i = int(gid);
    do {
        out[i] = in[i];
        i += stride;
    } while (uint(i) < 4u);
}

struct PtrArgs {
    device const float* src;
    device float* dst;
};

kernel void non_resident_ptr(
    constant PtrArgs& p [[buffer(0)]],
    uint tid [[thread_position_in_grid]])
{
    p.dst[tid] = p.src[tid];
}
