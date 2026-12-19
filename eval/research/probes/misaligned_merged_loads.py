"""Misaligned vector loads on Apple GPUs: single vs merged loads (docs/apple-gpu.md 3.4).

A single `half4` load at +2 bytes returns the right elements, but four consecutive `half4` loads
in an unrolled loop are merged by the compiler and the address is rounded down to 4 bytes:
+2 reads +0 and +6 reads +4 (M4 Pro, macOS 27.2).
Run: .venv/bin/python eval/research/probes/misaligned_merged_loads.py
"""
import struct

import numpy as np

SRC = """
#include <metal_stdlib>
using namespace metal;
kernel void dot4(device const char* base [[buffer(0)]], constant uint& off [[buffer(1)]],
                 device float* out [[buffer(2)]], device const float4* y [[buffer(3)]],
                 uint i [[thread_position_in_grid]]) {
    device const half4* x = (device const half4*)(base + off) + 4*i;
    float s = 0.f;
    #pragma unroll
    for (short k = 0; k < 4; ++k) s += dot(float4(x[k]), y[k]);
    out[i] = s;
}
"""


def main():
    import Metal

    dev = Metal.MTLCreateSystemDefaultDevice()
    if dev is None:
        raise RuntimeError("No Metal device available")
    lib, err = dev.newLibraryWithSource_options_error_(SRC, None, None)
    assert lib, err
    p, err = dev.newComputePipelineStateWithFunction_error_(lib.newFunctionWithName_("dot4"), None)
    q = dev.newCommandQueue()
    n = 16
    vals = (np.arange(16 * n + 16) % 7 + 1).astype(np.float16)
    yv = (np.arange(16) % 5 + 1).astype(np.float32)
    raw = vals.tobytes()
    b = dev.newBufferWithLength_options_(len(raw), 0)
    b.contents().as_buffer(len(raw))[:] = raw
    yb = dev.newBufferWithLength_options_(64, 0)
    yb.contents().as_buffer(64)[:] = yv.tobytes()
    for off in (0, 2, 4, 6, 8, 16):
        ob = dev.newBufferWithLength_options_(4 * n, 0)
        cb = q.commandBuffer()
        e = cb.computeCommandEncoder()
        e.setComputePipelineState_(p)
        e.setBuffer_offset_atIndex_(b, 0, 0)
        e.setBytes_length_atIndex_(struct.pack("<I", off), 4, 1)
        e.setBuffer_offset_atIndex_(ob, 0, 2)
        e.setBuffer_offset_atIndex_(yb, 0, 3)
        e.dispatchThreads_threadsPerThreadgroup_(Metal.MTLSizeMake(n, 1, 1), Metal.MTLSizeMake(n, 1, 1))
        e.endEncoding()
        cb.commit()
        cb.waitUntilCompleted()
        got = np.frombuffer(bytes(ob.contents().as_buffer(4 * n)), dtype=np.float32)
        x = np.frombuffer(raw[off:off + 2 * 16 * n], dtype=np.float16).astype(np.float32).reshape(n, 16)
        exp = x @ yv
        print(f"off={off:2d} {'OK' if np.allclose(got, exp) else 'WRONG'} got[:4]={got[:4]} exp[:4]={exp[:4]}")


if __name__ == "__main__":
    main()
