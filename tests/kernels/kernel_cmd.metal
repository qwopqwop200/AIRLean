// `airlean kernel` tests (tests/sem/test_kernel_cmd.py): a planted out-of-bounds read and its fixed twin.
#include <metal_stdlib>
using namespace metal;

// the forward difference over one thread per element of inp: the last thread reads inp[n]
kernel void diff(device const float* inp [[buffer(0)]], device float* out [[buffer(1)]],
                 uint i [[thread_position_in_grid]]) {
    out[i] = inp[i + 1] - inp[i];
}

// the fixed twin: threads past the last difference return
kernel void diff_fixed(device const float* inp [[buffer(0)]], device float* out [[buffer(1)]],
                       constant uint& n [[buffer(2)]], uint i [[thread_position_in_grid]]) {
    if (i + 1 >= n) return;
    out[i] = inp[i + 1] - inp[i];
}
