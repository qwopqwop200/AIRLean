// Synthetic kernels for airlean.overflow (tests/symb/test_overflow.py).
#include <metal_stdlib>
using namespace metal;

// Row offset in 32-bit int (the PyTorch tril / MLX hadamard pattern): wraps once
// row * stride passes 2^31 elements, i.e. with an 8 GiB float buffer.
kernel void ovf_i32_mul(device float* out [[buffer(0)]],
                        constant int& stride [[buffer(1)]],
                        uint2 tid [[thread_position_in_grid]]) {
  int idx = int(tid.y) * stride + int(tid.x);
  out[idx] = 1.0f;
}

// A constant row stride: wraps once tid.y passes 2^19 (8 GiB of float). One unknown per
// summand, so the smallest buffer is found in a fraction of a second (fast tests).
kernel void ovf_row(device float* out [[buffer(0)]],
                    uint2 tid [[thread_position_in_grid]]) {
  int idx = int(tid.y) * 4096 + int(tid.x);
  out[idx] = 1.0f;
}

// The same index computed in 64 bits: nothing can wrap.
kernel void ovf_i64_mul(device float* out [[buffer(0)]],
                        constant int& stride [[buffer(1)]],
                        uint2 tid [[thread_position_in_grid]]) {
  long idx = long(tid.y) * long(stride) + long(tid.x);
  out[idx] = 1.0f;
}

// uint * int batch offset (MLX gemv `out_vec += tid.z * out_vec_size`): the product is
// unsigned 32-bit and wraps at 2^32 elements (16 GiB of float).
kernel void ovf_uint_int(device float* out [[buffer(0)]],
                         constant int& n [[buffer(1)]],
                         uint3 tid [[threadgroup_position_in_grid]],
                         uint lid [[thread_index_in_threadgroup]]) {
  out += tid.z * n;
  if (int(lid) < n) {
    out[lid] = 2.0f;
  }
}

// The same offset with no bound on lid (tests/symb/test_overflow.py: results independent of the
// kernels analysed before).
kernel void ovf_uint_int_unguarded(device float* out [[buffer(0)]],
                                   constant int& n [[buffer(1)]],
                                   uint3 tid [[threadgroup_position_in_grid]],
                                   uint lid [[thread_index_in_threadgroup]]) {
  out += tid.z * n;
  out[lid] = 2.0f;
}

// int32 product, but the kernel's own checks keep it below 2^24: no wrap.
kernel void ovf_guarded(device float* out [[buffer(0)]],
                        constant int& stride [[buffer(1)]],
                        uint2 tid [[thread_position_in_grid]]) {
  if (stride > 4096 || tid.y >= 4096u || int(tid.x) >= stride) {
    return;
  }
  int idx = int(tid.y) * stride + int(tid.x);
  out[idx] = 3.0f;
}

// One pointer, two accesses under different conditions: the load's guard keeps the product
// below 2^10, the store's path lets it wrap. Both accesses must be analysed.
kernel void ovf_two_paths(device float* out [[buffer(0)]],
                          device float* dst [[buffer(1)]],
                          constant int& stride [[buffer(2)]],
                          uint2 tid [[thread_position_in_grid]]) {
  device float* p = out + int(tid.y) * stride;
  if (stride < 2 && tid.y < 1024u) {
    dst[tid.x] = *p;
  } else {
    *p = 1.0f;
  }
}

// A vector `or` with a constant: n.x | 1 never exceeds 2^32 - 1, so the zero extension is the
// exact index (clean). Lean lowered a vector lane's `or` as `add` until 2026-12-14 (maywrap).
kernel void ovf_vec_or(device float* out [[buffer(0)]],
                       device uint2* keep [[buffer(1)]],
                       constant uint2& n [[buffer(2)]]) {
  uint2 v = n | uint2(1, 1);
  keep[0] = v;
  out[v.x] = 1.0f;
}

// A 64-bit summand (the start of a view) next to the wrapping int32 one: the query abstracts
// it, but the offsets reported must be a thread's (multiples of 4).
kernel void ovf_rest(device float* out [[buffer(0)]],
                     constant long& base [[buffer(1)]],
                     uint2 tid [[thread_position_in_grid]]) {
  device float* p = out + base;
  p[int(tid.y) * 4096 + int(tid.x)] = 1.0f;
}

// A mask offset that steps by `step` every second iteration (as in a masked GEMM's mask loop).
// One iteration cannot wrap (0 or step, both below 2^31); the third step can.
kernel void ovf_acc_select(device const char* mask [[buffer(0)]],
                           device float* out [[buffer(1)]],
                           constant int& step [[buffer(2)]],
                           constant int& iters [[buffer(3)]],
                           uint tid [[thread_position_in_grid]]) {
  int off = 0;
  short cnt = 2;
  float acc = 0.0f;
  for (int k = 0; k < iters; k++) {
    acc += float(mask[off]);
    cnt--;
    off += cnt == 0 ? step : 0;
    cnt = cnt == 0 ? 2 : cnt;
  }
  out[tid] = acc;
}

// An accumulator stepping by a loaded value of at most 1024: it passes 2^31 only after 2^21
// iterations, which no unrolled iteration shows. The access is undecided, not clean.
kernel void ovf_acc_data(device const int* steps [[buffer(0)]],
                         device float* out [[buffer(1)]],
                         constant int& iters [[buffer(2)]],
                         uint tid [[thread_position_in_grid]]) {
  int off = 0;
  for (int k = 0; k < iters; k++) {
    off += min(steps[k], 1024);
    out[off] = 1.0f;
  }
}

// MLX steel's threadgroup swizzle: `tid.x & ~(-1 << swizzle_log)` shifts a negative constant.
// The row product still wraps once tid.y * stride passes 2^31.
kernel void ovf_swizzle(device float* out [[buffer(0)]],
                        constant int& stride [[buffer(1)]],
                        constant int& swizzle_log [[buffer(2)]],
                        uint2 tid [[threadgroup_position_in_grid]]) {
  int col = int(tid.x) & ~(-1 << (swizzle_log & 31));
  out[int(tid.y) * stride + col] = 1.0f;
}

// `a != b` of two bools is an `xor i1`: the store runs only when they differ. With a recorded
// n > 5 it never runs (lid < 100000 always holds), so no wrap of it is DEFINITE.
kernel void ovf_bool_xor(device float* out [[buffer(0)]],
                         constant uint& n [[buffer(1)]],
                         uint3 tg [[threadgroup_position_in_grid]],
                         uint lid [[thread_index_in_threadgroup]]) {
  bool a = lid < 100000;
  bool b = n > 5;
  if (a != b) {
    out[tg.z * n + lid] = 1.0f;
  }
}
