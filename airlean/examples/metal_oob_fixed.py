"""The fixed twin of metal_oob.py: one thread per element of `out` (4095). Install
`pyobjc-framework-Metal` and `numpy` separately to run; `airlean check` reports no findings."""
import Metal
import numpy as np

SRC = """
#include <metal_stdlib>
using namespace metal;
kernel void diff(device const float* inp [[buffer(0)]], device float* out [[buffer(1)]],
                 uint i [[thread_position_in_grid]]) {
    out[i] = inp[i + 1] - inp[i];
}
"""
dev = Metal.MTLCreateSystemDefaultDevice()
lib, err = dev.newLibraryWithSource_options_error_(SRC, None, None)
assert err is None, err
pso, err = dev.newComputePipelineStateWithFunction_error_(lib.newFunctionWithName_("diff"), None)
assert err is None, err
x = np.arange(4096, dtype=np.float32).tobytes()
inp = dev.newBufferWithBytes_length_options_(x, len(x), Metal.MTLResourceStorageModeShared)
out = dev.newBufferWithLength_options_(4095 * 4, Metal.MTLResourceStorageModeShared)
q = dev.newCommandQueue()
cb = q.commandBuffer()
enc = cb.computeCommandEncoder()
enc.setComputePipelineState_(pso)
enc.setBuffer_offset_atIndex_(inp, 0, 0)
enc.setBuffer_offset_atIndex_(out, 0, 1)
enc.dispatchThreads_threadsPerThreadgroup_(Metal.MTLSizeMake(4095, 1, 1), Metal.MTLSizeMake(256, 1, 1))
enc.endEncoding()
cb.commit()
cb.waitUntilCompleted()
