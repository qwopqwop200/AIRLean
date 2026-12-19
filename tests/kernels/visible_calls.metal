// Calls the interpreter models only where the callee's AIR is known
// (tests/symb/test_visible_calls.py). With a large `off` the kernels read or write out of bounds.
// The calls through function pointers are in the test (PTR): the parsers reject a module with
// one anywhere, so every launch of such a library is "cannot check".
#include <metal_stdlib>
using namespace metal;

[[visible]] int rd(device const int* p, uint i) { return p[i]; }
extern int ext_add(int x);      // defined in a dynamic library (MTLCompileOptions.libraries)

// a visible function of the kernel's own library, linked with MTLLinkedFunctions
kernel void vis_direct(device const int* x [[buffer(0)]], device int* out [[buffer(1)]],
                       constant uint& off [[buffer(2)]], uint g [[thread_position_in_grid]]) {
    out[g] = rd(x, g + off);
}

// a call into a dynamic library, after a store
kernel void vis_dylib(device const int* x [[buffer(0)]], device int* out [[buffer(1)]],
                      constant uint& off [[buffer(2)]], uint g [[thread_position_in_grid]]) {
    out[g + off] = 1;
    out[g] = ext_add(x[g]);
}
