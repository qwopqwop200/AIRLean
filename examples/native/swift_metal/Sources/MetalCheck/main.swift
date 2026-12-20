// Minimal SwiftPM Metal compute executable for recording under AIRLean:
//   swift build --package-path examples/native/swift_metal
//   airlean check -- examples/native/swift_metal/.build/debug/MetalCheck
import Foundation
import Metal

let src = """
#include <metal_stdlib>
using namespace metal;
kernel void swift_scale(device const float *a [[buffer(0)]],
                        device float *b [[buffer(1)]],
                        uint gid [[thread_position_in_grid]]) {
    b[gid] = a[gid] * 2.0f;
}
"""

guard let dev = MTLCreateSystemDefaultDevice() else { exit(2) }
let lib = try dev.makeLibrary(source: src, options: nil)
guard let fn = lib.makeFunction(name: "swift_scale") else { exit(3) }
let pso = try dev.makeComputePipelineState(function: fn)

let n = 32
let nbytes = n * MemoryLayout<Float>.stride
guard let a = dev.makeBuffer(length: nbytes, options: .storageModeShared),
      let b = dev.makeBuffer(length: nbytes, options: .storageModeShared),
      let q = dev.makeCommandQueue(),
      let cb = q.makeCommandBuffer(),
      let enc = cb.makeComputeCommandEncoder() else { exit(4) }

let ap = a.contents().bindMemory(to: Float.self, capacity: n)
for i in 0..<n { ap[i] = Float(i) }

enc.setComputePipelineState(pso)
enc.setBuffer(a, offset: 0, index: 0)
enc.setBuffer(b, offset: 0, index: 1)
enc.dispatchThreads(MTLSize(width: n, height: 1, depth: 1),
                    threadsPerThreadgroup: MTLSize(width: 32, height: 1, depth: 1))
enc.endEncoding()
cb.commit()
cb.waitUntilCompleted()

let bp = b.contents().bindMemory(to: Float.self, capacity: n)
for i in 0..<n {
    precondition(bp[i] == Float(i) * 2.0, "unexpected output at \(i): \(bp[i])")
}
