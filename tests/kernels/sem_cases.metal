// Buggy / fixed kernel pairs for sem_ref (tests/sem/test_sem_kernels.py).
// Each *_bug kernel must yield exactly one DEFINITE finding of its kind; each *_ok twin none.
#include <metal_stdlib>
using namespace metal;

// ---------------------------------------------------------------- oob-read
// grid is rounded up to a multiple of the threadgroup size; `a` has only n elements,
// `out` is padded to the grid.
kernel void oob_read_bug(device const float* a [[buffer(0)]], device float* out [[buffer(1)]],
                         constant uint& n [[buffer(2)]], uint gid [[thread_position_in_grid]]) {
    out[gid] = a[gid] * 2.0f;
}
kernel void oob_read_ok(device const float* a [[buffer(0)]], device float* out [[buffer(1)]],
                        constant uint& n [[buffer(2)]], uint gid [[thread_position_in_grid]]) {
    out[gid] = gid < n ? a[gid] * 2.0f : 0.0f;
}

// ---------------------------------------------------------------- oob-write
kernel void oob_write_bug(device const float* a [[buffer(0)]], device float* out [[buffer(1)]],
                          constant uint& n [[buffer(2)]], uint gid [[thread_position_in_grid]]) {
    out[gid] = a[min(gid, n - 1)];
}
kernel void oob_write_ok(device const float* a [[buffer(0)]], device float* out [[buffer(1)]],
                         constant uint& n [[buffer(2)]], uint gid [[thread_position_in_grid]]) {
    if (gid < n) out[gid] = a[gid];
}

// ---------------------------------------------------------------- race (missing barrier)
kernel void tg_race_bug(device const float* a [[buffer(0)]], device float* out [[buffer(1)]],
                        uint gid [[thread_position_in_grid]],
                        uint lid [[thread_position_in_threadgroup]],
                        uint tgsz [[threads_per_threadgroup]]) {
    threadgroup float buf[256];
    buf[lid] = a[gid];
    out[gid] = buf[(lid + 1) % tgsz] + buf[lid];
}
kernel void tg_race_ok(device const float* a [[buffer(0)]], device float* out [[buffer(1)]],
                       uint gid [[thread_position_in_grid]],
                       uint lid [[thread_position_in_threadgroup]],
                       uint tgsz [[threads_per_threadgroup]]) {
    threadgroup float buf[256];
    buf[lid] = a[gid];
    threadgroup_barrier(mem_flags::mem_threadgroup);
    out[gid] = buf[(lid + 1) % tgsz] + buf[lid];
}

// ---------------------------------------------------------------- barrier divergence
kernel void barrier_div_bug(device float* out [[buffer(0)]],
                            uint lid [[thread_position_in_threadgroup]]) {
    threadgroup float buf[64];
    buf[lid] = float(lid);
    if (lid < 16) {
        threadgroup_barrier(mem_flags::mem_threadgroup);
        out[lid] = buf[63 - lid];
    } else {
        out[lid] = 2.0f * buf[lid];
        threadgroup_barrier(mem_flags::mem_threadgroup);
        out[lid] += buf[lid - 16];
    }
}
kernel void barrier_div_ok(device float* out [[buffer(0)]],
                           uint lid [[thread_position_in_threadgroup]]) {
    threadgroup float buf[64];
    buf[lid] = float(lid);
    threadgroup_barrier(mem_flags::mem_threadgroup);
    if (lid < 16) {
        out[lid] = buf[63 - lid];
    } else {
        out[lid] = 2.0f * buf[lid] + buf[lid - 16];
    }
}

// ---------------------------------------------------------------- uninitialised threadgroup read
kernel void uninit_bug(device float* out [[buffer(0)]],
                       uint gid [[thread_position_in_grid]],
                       uint lid [[thread_position_in_threadgroup]]) {
    threadgroup float buf[128];
    if (lid < 32) buf[lid] = float(lid);
    threadgroup_barrier(mem_flags::mem_threadgroup);
    out[gid] = buf[lid];
}
kernel void uninit_ok(device float* out [[buffer(0)]],
                      uint gid [[thread_position_in_grid]],
                      uint lid [[thread_position_in_threadgroup]]) {
    threadgroup float buf[128];
    buf[lid] = float(lid);
    threadgroup_barrier(mem_flags::mem_threadgroup);
    out[gid] = buf[lid];
}

// ---------------------------------------------------------------- int overflow in an index
kernel void idx_overflow_bug(device const float* a [[buffer(0)]], device float* out [[buffer(1)]],
                             constant int& stride [[buffer(2)]], constant int& n [[buffer(3)]],
                             uint gid [[thread_position_in_grid]]) {
    int idx = int(gid) * stride;
    out[gid] = idx < n ? a[idx] : 0.0f;
}
kernel void idx_overflow_ok(device const float* a [[buffer(0)]], device float* out [[buffer(1)]],
                            constant int& stride [[buffer(2)]], constant int& n [[buffer(3)]],
                            uint gid [[thread_position_in_grid]]) {
    long idx = long(gid) * long(stride);
    out[gid] = idx < long(n) ? a[idx] : 0.0f;
}

// ---------------------------------------------------------------- division by zero
kernel void div_zero_bug(device const int* a [[buffer(0)]], device int* out [[buffer(1)]],
                         constant int& d [[buffer(2)]], uint gid [[thread_position_in_grid]]) {
    out[gid] = a[gid] / d;
}
kernel void div_zero_ok(device const int* a [[buffer(0)]], device int* out [[buffer(1)]],
                        constant int& d [[buffer(2)]], uint gid [[thread_position_in_grid]]) {
    out[gid] = d != 0 ? a[gid] / d : 0;
}

// ---------------------------------------------------------------- inactive SIMD lane read
// dispatched with 24 threads: one partial simdgroup (lanes 24..31 inactive)
kernel void shuffle_inactive_bug(device const float* a [[buffer(0)]], device float* out [[buffer(1)]],
                                 uint gid [[thread_position_in_grid]],
                                 uint lane [[thread_index_in_simdgroup]]) {
    float v = a[gid];
    v += simd_shuffle_down(v, 16);
    out[gid] = v;
}
kernel void shuffle_inactive_ok(device const float* a [[buffer(0)]], device float* out [[buffer(1)]],
                                uint gid [[thread_position_in_grid]],
                                uint lane [[thread_index_in_simdgroup]],
                                uint tgsz [[threads_per_threadgroup]],
                                uint sg [[simdgroup_index_in_threadgroup]]) {
    float v = a[gid];
    float o = simd_shuffle_down(v, 16);
    uint active = min(32u, tgsz - sg * 32);
    if (lane + 16 < active) v += o;
    out[gid] = v;
}

// ---------------------------------------------------------------- misaligned vector access
kernel void misaligned_bug(device const float* a [[buffer(0)]], device float4* out [[buffer(1)]],
                           constant uint& off [[buffer(2)]], uint gid [[thread_position_in_grid]]) {
    device const float4* p = (device const float4*)(a + off);
    out[gid] = p[gid];
}
// byte offset: below the element alignment the GPU really reads other bytes
kernel void misaligned_elem_bug(device const char* a [[buffer(0)]], device float4* out [[buffer(1)]],
                                constant uint& off [[buffer(2)]], uint gid [[thread_position_in_grid]]) {
    device const float4* p = (device const float4*)(a + off);
    out[gid] = p[gid];
}

// ---------------------------------------------------------------- cross-threadgroup race
kernel void xtg_race_bug(device uint* out [[buffer(0)]],
                         uint tg [[threadgroup_position_in_grid]],
                         uint lid [[thread_position_in_threadgroup]]) {
    if (lid == 0) out[0] = out[0] + tg;
}
kernel void xtg_race_ok(device atomic_uint* out [[buffer(0)]],
                        uint tg [[threadgroup_position_in_grid]],
                        uint lid [[thread_position_in_threadgroup]]) {
    if (lid == 0) atomic_fetch_add_explicit(out, tg, memory_order_relaxed);
}

// ---------------------------------------------------------------- clean real-world style
kernel void reduce_sum(device const float* a [[buffer(0)]], device float* out [[buffer(1)]],
                       constant uint& n [[buffer(2)]],
                       uint gid [[thread_position_in_grid]],
                       uint tg [[threadgroup_position_in_grid]],
                       uint lane [[thread_index_in_simdgroup]],
                       uint sg [[simdgroup_index_in_threadgroup]],
                       uint tgsz [[threads_per_threadgroup]]) {
    threadgroup float partial[32];
    float v = gid < n ? a[gid] : 0.0f;
    v = simd_sum(v);
    if (lane == 0) partial[sg] = v;
    threadgroup_barrier(mem_flags::mem_threadgroup);
    if (sg == 0) {
        uint nsg = (tgsz + 31) / 32;
        float w = lane < nsg ? partial[lane] : 0.0f;
        w = simd_sum(w);
        if (lane == 0) out[tg] = w;
    }
}

kernel void softmax_row(device const float* x [[buffer(0)]], device float* out [[buffer(1)]],
                        constant uint& n [[buffer(2)]],
                        uint row [[threadgroup_position_in_grid]],
                        uint lid [[thread_position_in_threadgroup]],
                        uint lane [[thread_index_in_simdgroup]],
                        uint sg [[simdgroup_index_in_threadgroup]],
                        uint tgsz [[threads_per_threadgroup]]) {
    threadgroup float red[32];
    const device float* xr = x + row * n;
    device float* orow = out + row * n;
    uint nsg = (tgsz + 31) / 32;
    float m = -INFINITY;
    for (uint i = lid; i < n; i += tgsz) m = max(m, xr[i]);
    m = simd_max(m);
    if (lane == 0) red[sg] = m;
    threadgroup_barrier(mem_flags::mem_threadgroup);
    if (sg == 0) {
        float t = lane < nsg ? red[lane] : -INFINITY;
        t = simd_max(t);
        if (lane == 0) red[0] = t;
    }
    threadgroup_barrier(mem_flags::mem_threadgroup);
    m = red[0];
    threadgroup_barrier(mem_flags::mem_threadgroup);
    float s = 0.0f;
    for (uint i = lid; i < n; i += tgsz) s += exp(xr[i] - m);
    s = simd_sum(s);
    if (lane == 0) red[sg] = s;
    threadgroup_barrier(mem_flags::mem_threadgroup);
    if (sg == 0) {
        float t = lane < nsg ? red[lane] : 0.0f;
        t = simd_sum(t);
        if (lane == 0) red[0] = t;
    }
    threadgroup_barrier(mem_flags::mem_threadgroup);
    s = red[0];
    for (uint i = lid; i < n; i += tgsz) orow[i] = exp(xr[i] - m) / s;
}

kernel void histogram(device const uint* a [[buffer(0)]], device atomic_uint* hist [[buffer(1)]],
                      constant uint& n [[buffer(2)]], uint gid [[thread_position_in_grid]]) {
    if (gid < n) atomic_fetch_add_explicit(&hist[a[gid] % 16], 1u, memory_order_relaxed);
}

kernel void int_mix(device const int* a [[buffer(0)]], device int* out [[buffer(1)]],
                    uint gid [[thread_position_in_grid]]) {
    int x = a[gid];
    int y = (x >> 3) ^ (x * 7) + popcount(uint(x)) - clz(uint(x | 1)) + mulhi(x, 12345);
    y += (x % 13) + (uint(x) / 5u) + abs(x) + max(x, 3) + min(x, -3) + clamp(x, -100, 100);
    out[gid] = y + int(reverse_bits(uint(x)) >> 20) + simd_prefix_exclusive_sum(x & 15)
             + simd_shuffle_xor(x, 1u) + simd_max(x) + int(quad_sum(uint(x) & 7u));
}

kernel void float_mix(device const float* a [[buffer(0)]], device float* out [[buffer(1)]],
                      device half* outh [[buffer(2)]], device int* outi [[buffer(3)]],
                      uint gid [[thread_position_in_grid]]) {
    float x = a[gid];
    float y = fma(x, 3.0f, 1.0f) + x / 7.0f - x * x + sqrt(fabs(x)) + floor(x * 10.0f);
    half h = half(x * 100.0f);
    h = h * h + half(1.5f);
    float4 v = float4(x, x + 1.0f, x - 1.0f, 2.0f * x);
    y += dot(v, v) + simd_prefix_inclusive_sum(x);
    out[gid] = y;
    outh[gid] = h;
    outi[gid] = int(x * 1000.0f) + int(uint(fabs(x) * 77.0f)) + int(char(x * 50.0f));
}

// ---------------------------------------------------------------- conversions (GPU-checked)
kernel void conversions(device const float* a [[buffer(0)]], device int* oi [[buffer(1)]],
                        device uint* ou [[buffer(2)]], device char* oc [[buffer(3)]],
                        device uchar* ouc [[buffer(4)]], device half* oh [[buffer(5)]],
                        device bfloat* ob [[buffer(6)]], device uchar* obool [[buffer(7)]],
                        device float* of [[buffer(8)]],
                        uint gid [[thread_position_in_grid]]) {
    float x = a[gid];
    oi[gid] = int(x);
    ou[gid] = uint(x);
    oc[gid] = char(x);
    ouc[gid] = uchar(x);
    oh[gid] = half(x);
    ob[gid] = bfloat(x);
    obool[gid] = bool(x) ? 1 : 0;
    of[gid] = float(half(x)) + float(bfloat(x)) + float(int(gid) - 7) + float(oh[gid] * half(3));
}

kernel void float_ops(device const float* a [[buffer(0)]], device float* o [[buffer(1)]],
                      uint gid [[thread_position_in_grid]]) {
    float x = a[gid];
    float y = a[(gid + 7) % 256];
    device float* r = o + gid * 12;
    r[0] = fma(x, 3.0f, 1.0f);
    r[1] = x / 7.0f;
    r[2] = x / y;
    r[3] = sqrt(fabs(x));
    r[4] = x * x + y;
    float4 v = float4(x, x + 1.0f, x - 1.0f, 2.0f * x);
    r[5] = dot(v, v);
    r[6] = simd_prefix_inclusive_sum(x);
    r[7] = exp(x);
    r[8] = log(fabs(x));
    r[9] = rsqrt(fabs(x));
    r[10] = sin(x);
    r[11] = pow(fabs(x), y);
}

// ---------------------------------------------------------------- simdgroup_matrix (GPU-checked)
kernel void sgmm_frag(device const float* A [[buffer(0)]], device const float* B [[buffer(1)]],
                      device float* C [[buffer(2)]], uint lane [[thread_index_in_simdgroup]]) {
    // MLX steel style: each lane owns elements (fm, fn) and (fm, fn+1)
    const short qid = lane / 4;
    const short fm = (qid & 4) + ((lane / 2) % 4);
    const short fn = (qid & 2) * 2 + (lane % 2) * 2;
    simdgroup_float8x8 a, b, c(0.5f);
    a.thread_elements()[0] = A[fm * 8 + fn];
    a.thread_elements()[1] = A[fm * 8 + fn + 1];
    b.thread_elements()[0] = B[fm * 8 + fn];
    b.thread_elements()[1] = B[fm * 8 + fn + 1];
    simdgroup_multiply_accumulate(c, a, b, c);
    C[fm * 8 + fn] = c.thread_elements()[0];
    C[fm * 8 + fn + 1] = c.thread_elements()[1];
}
kernel void sgmm_load(device const float* A [[buffer(0)]], device const float* B [[buffer(1)]],
                      device float* C [[buffer(2)]], uint lane [[thread_index_in_simdgroup]]) {
    simdgroup_float8x8 a, b, c;
    simdgroup_load(a, A, 16);
    simdgroup_load(b, B, 8, ulong2(0, 0), true);
    simdgroup_multiply(c, a, b);
    simdgroup_store(c, C, 8);
}
kernel void sgmm_origin(device const float* A [[buffer(0)]], device const float* B [[buffer(1)]],
                        device float* C [[buffer(2)]], uint lane [[thread_index_in_simdgroup]]) {
    simdgroup_float8x8 a, b, c;
    simdgroup_load(a, A, 16, ulong2(5, 0));
    simdgroup_load(b, B, 16, ulong2(2, 0), true);
    simdgroup_multiply(c, a, b);
    simdgroup_store(c, C, 16, ulong2(3, 0));
}

kernel void sgmm_neg_origin(device const float* A [[buffer(0)]], device float* C [[buffer(1)]],
                            constant long3& o [[buffer(2)]]) {
    // elements_per_row o.z and origin (o.x, o.y) may be negative: the GPU computes the
    // addresses in signed 64-bit arithmetic and ignores the extent (docs/apple-gpu.md 4.17)
    simdgroup_float8x8 a;
    simdgroup_load(a, A + 80, ulong(o.z), ulong2(o.xy));
    simdgroup_store(a, C + 80, ulong(o.z), ulong2(o.xy));
}

kernel void tg_race_memnone(device const float* a [[buffer(0)]], device float* out [[buffer(1)]],
                            uint gid [[thread_position_in_grid]],
                            uint lid [[thread_position_in_threadgroup]],
                            uint tgsz [[threads_per_threadgroup]]) {
    threadgroup float buf[256];
    buf[lid] = a[gid];
    threadgroup_barrier(mem_flags::mem_none);
    out[gid] = buf[(lid + 1) % tgsz] + buf[lid];
}

constant int FC_SCALE [[function_constant(3)]];
constant bool FC_FLAG [[function_constant(4)]];
kernel void fconst(device int* out [[buffer(0)]], uint gid [[thread_position_in_grid]]) {
    out[gid] = int(gid) * FC_SCALE + (FC_FLAG ? 1000 : 0);
}

// In-place row transform with surplus threads clamped to row 0 (PyTorch's MPS FFT): they read
// row 0 while its owner (threadgroup 0) writes it, but only owners store. The barrier keeps the
// load ahead of the gate. The racing read matters only where its value is used.
kernel void clamp_inplace_ok(device float* x [[buffer(0)]], device float* out [[buffer(1)]],
                             constant uint& n [[buffer(2)]], uint gid [[thread_position_in_grid]]) {
    uint row = gid < n ? gid : 0;
    float v = x[row];
    threadgroup_barrier(mem_flags::mem_none);
    if (gid < n) x[row] = v * 2.0f;
}
kernel void clamp_inplace_store_bug(device float* x [[buffer(0)]], device float* out [[buffer(1)]],
                                    constant uint& n [[buffer(2)]],
                                    uint gid [[thread_position_in_grid]]) {
    uint row = gid < n ? gid : 0;
    float v = x[row];
    threadgroup_barrier(mem_flags::mem_none);
    if (gid < n) x[row] = v * 2.0f;
    else out[gid] = v;                  // the racing read's value is stored
}
kernel void clamp_inplace_branch_bug(device float* x [[buffer(0)]], device float* out [[buffer(1)]],
                                     constant uint& n [[buffer(2)]],
                                     uint gid [[thread_position_in_grid]]) {
    uint row = gid < n ? gid : 0;
    float v = x[row];
    threadgroup_barrier(mem_flags::mem_none);
    if (gid < n) x[row] = v * 2.0f;
    else if (v > 0.0f) out[gid] = 1.0f; // the racing read's value decides a store
}
