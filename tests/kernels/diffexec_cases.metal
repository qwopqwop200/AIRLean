// Kernels for tests/sem/test_diffexec.py (interpreter-vs-GPU differential execution).
#include <metal_stdlib>
using namespace metal;

// float -> bfloat conversion of a uniform value (no per-thread input); docs/apple-gpu.md
// (float to bfloat). The AIR is a plain `fptrunc float to bfloat`.
kernel void bf_uniform(device const float* in [[buffer(0)]], device ushort* oh [[buffer(1)]],
                       device bfloat* ob [[buffer(2)]]) {
  float one = in[0];
  oh[0] = as_type<ushort>(bfloat(one));
  ob[0] = bfloat(one);
  ob[1] = bfloat(in[1]);
  ob[2] = bfloat(in[1] + one);
}

// Same conversion from a constant-buffer scalar in a per-thread kernel.
kernel void bf_mixed(device const float* in [[buffer(0)]], device bfloat* ob [[buffer(1)]],
                     constant float& cf [[buffer(2)]],
                     uint i [[thread_position_in_grid]]) {
  ob[i * 4 + 0] = bfloat(in[i]);
  ob[i * 4 + 1] = bfloat(cf);
  ob[i * 4 + 2] = bfloat(cf * 2.0f);
  ob[i * 4 + 3] = bfloat(cf + in[i]);
}

// Negative cases: exact integer / data-movement / conversion paths must match bit for bit.
kernel void dx_int_mix(device const int* a [[buffer(0)]], device const uint* b [[buffer(1)]],
                       device int* o [[buffer(2)]], device uint* p [[buffer(3)]],
                       uint i [[thread_position_in_grid]]) {
  int x = a[i];
  uint y = b[i];
  o[i] = (x * 7 - int(y >> 3)) ^ (x << 2);
  p[i] = (y % 13u) + uint(abs(x)) * 3u + popcount(y) + clz(y | 1u);
}

kernel void dx_convert(device const float* a [[buffer(0)]], device half* h [[buffer(1)]],
                       device bfloat* bf [[buffer(2)]], device int* n [[buffer(3)]],
                       device float* f [[buffer(4)]], uint i [[thread_position_in_grid]]) {
  float x = a[i];
  h[i] = half(x);
  bf[i] = bfloat(x);
  n[i] = int(clamp(x, -1.0e9f, 1.0e9f));
  f[i] = float(half(x)) + float(bfloat(x));
}

// Exact float arithmetic in safe math mode (+ - * with one rounding each).
kernel void dx_arith(device const float* a [[buffer(0)]], device const float* b [[buffer(1)]],
                     device float* o [[buffer(2)]], uint i [[thread_position_in_grid]]) {
  float x = a[i], y = b[i];
  o[i] = (x + y) * (x - y) - x * 0.5f;
}

// Threadgroup reduction with barriers (fixed order) and a SIMD float sum (unspecified order).
kernel void dx_reduce(device const float* a [[buffer(0)]], device float* o [[buffer(1)]],
                      device float* s [[buffer(2)]], threadgroup float* sh [[threadgroup(0)]],
                      uint i [[thread_position_in_grid]], uint l [[thread_position_in_threadgroup]],
                      uint g [[threadgroup_position_in_grid]]) {
  sh[l] = a[i];
  threadgroup_barrier(mem_flags::mem_threadgroup);
  for (uint k = 32; k > 0; k >>= 1) {
    if (l < k) sh[l] += sh[l + k];
    threadgroup_barrier(mem_flags::mem_threadgroup);
  }
  if (l == 0) o[g] = sh[0];
  float t = simd_sum(a[i] * 1.0001f);
  if (l % 32 == 0) s[i / 32] = t;
}

// Transcendentals (approximate in the interpreter).
kernel void dx_math(device const float* a [[buffer(0)]], device float* o [[buffer(1)]],
                    device half* h [[buffer(2)]], uint i [[thread_position_in_grid]]) {
  float x = a[i];
  o[i] = exp(x) * 0.5f + sin(x) + log(fabs(x) + 1.0f);
  h[i] = half(tanh(x) + precise::cos(x));
}

// Negative-stride copy (MLX g1_copy): binds the last element and reads backwards, before the
// binding offset.
kernel void dx_neg_stride(device const half* src [[buffer(0)]], device half* dst [[buffer(1)]],
                          constant const long& stride [[buffer(2)]],
                          uint i [[thread_position_in_grid]]) {
  dst[i] = src[int(stride) * int(i)];
}

// Misaligned half4 loads whose elements are aligned (docs/apple-gpu.md 3.4): the
// four unrolled loads are merged by Apple's back end and the merged load rounds the address
// down to 4 bytes (off = 2 reads +0); off = 4 is right. Converted to float exactly.
kernel void dx_mis_unrolled(device const char* base [[buffer(0)]], constant uint& off [[buffer(1)]],
                            device float4* o [[buffer(2)]], uint i [[thread_position_in_grid]]) {
  device const half4* x = (device const half4*)(base + off) + 4 * i;
  #pragma unroll
  for (short k = 0; k < 4; ++k) o[4 * i + k] = float4(x[k]);
}

// The same with a dot product (approximate path), as in research/probes/misaligned_merged_loads.py.
kernel void dx_mis_dot(device const char* base [[buffer(0)]], constant uint& off [[buffer(1)]],
                       device float* o [[buffer(2)]], device const float4* y [[buffer(3)]],
                       uint i [[thread_position_in_grid]]) {
  device const half4* x = (device const half4*)(base + off) + 4 * i;
  float s = 0.f;
  #pragma unroll
  for (short k = 0; k < 4; ++k) s += dot(float4(x[k]), y[k]);
  o[i] = s;
}

// A single misaligned half4 load per thread: the GPU reads the intended elements.
kernel void dx_mis_single(device const char* base [[buffer(0)]], constant uint& off [[buffer(1)]],
                          device float4* o [[buffer(2)]], uint i [[thread_position_in_grid]]) {
  device const half4* x = (device const half4*)(base + off + 8 * i);
  o[i] = float4(*x);
}

// docs/apple-gpu.md 4.1: fp32 precise sqrt, rsqrt and 1/x of a half converted
// to float are not correctly rounded on the GPU (the conversion is folded into the operand);
// the same functions of a float are.
kernel void dx_narrow_sqrt(device const half* h [[buffer(0)]], device const float* f [[buffer(1)]],
                           device float* o [[buffer(2)]], uint i [[thread_position_in_grid]]) {
  float x = float(h[i]);
  o[4 * i + 0] = precise::sqrt(x);
  o[4 * i + 1] = precise::rsqrt(x);
  o[4 * i + 2] = 1.0f / x;
  o[4 * i + 3] = precise::sqrt(f[i]);
}

// docs/apple-gpu.md 4.1: converting to half a min / max / clamp upper bound / select with a
// float constant half cannot represent rounds the constant toward zero on the GPU (2051 ->
// 2050, 0.7 -> 0.69970703, -65501 -> -65472), not to nearest; slot 3 has a constant half can
// represent and is correctly rounded
kernel void dx_half_minmax(device const float* x [[buffer(0)]], device half* o [[buffer(1)]],
                           uint i [[thread_position_in_grid]]) {
  float v = x[i];
  o[4 * i + 0] = half(min(2051.0f, v));
  o[4 * i + 1] = half(v > 0.7f ? 0.7f : v);
  o[4 * i + 2] = half(clamp(v, -FLT_MAX, -65501.0f));
  o[4 * i + 3] = half(min(2050.0f, v));
}

// the same as an index: half(min(2051.0f, x)) reads data[2050] on the GPU, the interpreter's
// correctly rounded 2052 is one past the end; data[half(min(2052.0f, x))] is out of bounds on
// both
kernel void dx_half_min_index(device const float* x [[buffer(0)]], device const float* data [[buffer(1)]],
                              device float* o [[buffer(2)]], uint i [[thread_position_in_grid]]) {
  o[2 * i + 0] = data[uint(half(min(2051.0f, x[i])))];
  o[2 * i + 1] = data[uint(half(min(2052.0f, x[i])))];
}
