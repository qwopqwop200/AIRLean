"""Runnable Metal / MLX / PyTorch MPS buggy-vs-fixed demo kernels for `airlean check`.

Usage:
    airlean check -- python docs/examples/demo.py mlx-oob
    airlean check -- python docs/examples/demo.py mlx-oob-fixed
    airlean check -- python docs/examples/demo.py mlx-race
    airlean check -- python docs/examples/demo.py mlx-race-fixed
    airlean check -- python docs/examples/demo.py torch-oob
    airlean check -- python docs/examples/demo.py torch-oob-fixed
    airlean check -- python docs/examples/demo.py metal-oob
    airlean check -- python docs/examples/demo.py metal-oob-fixed
"""
from __future__ import annotations

import sys


def _mlx_oob(*, fixed: bool) -> None:
    import mlx.core as mx

    body = (
        "uint i = thread_position_in_grid.x;\nif (i + 1 >= inp_shape[0]) return;\nout[i] = inp[i + 1] - inp[i];"
        if fixed
        else "uint i = thread_position_in_grid.x;\nout[i] = inp[i + 1] - inp[i];"
    )
    kernel = mx.fast.metal_kernel(name="diff", input_names=["inp"], output_names=["out"], source=body)
    x = mx.arange(4096, dtype=mx.float32)
    (y,) = kernel(
        inputs=[x], grid=(4096, 1, 1), threadgroup=(256, 1, 1),
        output_shapes=[(4095 if fixed else 4096,)], output_dtypes=[mx.float32],
    )
    mx.eval(y)


def _mlx_race(*, fixed: bool) -> None:
    import mlx.core as mx

    barrier = "threadgroup_barrier(mem_flags::mem_threadgroup);\n" if fixed else ""
    body = (
        "threadgroup float tile[64];\n"
        "uint i = thread_position_in_grid.x;\n"
        "uint t = thread_position_in_threadgroup.x;\n"
        "tile[t] = inp[i];\n"
        f"{barrier}out[i] = tile[63 - t];"
    )
    kernel = mx.fast.metal_kernel(name="reverse64", input_names=["inp"], output_names=["out"], source=body)
    x = mx.arange(1024, dtype=mx.float32)
    (y,) = kernel(
        inputs=[x], grid=(1024, 1, 1), threadgroup=(64, 1, 1),
        output_shapes=[x.shape], output_dtypes=[x.dtype],
    )
    mx.eval(y)


def _torch_oob(*, fixed: bool) -> None:
    import torch

    lib = torch.mps.compile_shader("""
kernel void diff(device float* out [[buffer(0)]], device const float* inp [[buffer(1)]],
                 uint i [[thread_position_in_grid]]) {
    out[i] = inp[i + 1] - inp[i];
}
""")
    x = torch.arange(4096, dtype=torch.float32, device="mps")
    y = torch.empty(4095 if fixed else 4096, dtype=torch.float32, device="mps")
    lib.diff(y, x)
    torch.mps.synchronize()


def _metal_oob(*, fixed: bool) -> None:
    import Metal
    import numpy as np

    src = """
#include <metal_stdlib>
using namespace metal;
kernel void diff(device const float* inp [[buffer(0)]], device float* out [[buffer(1)]],
                 uint i [[thread_position_in_grid]]) {
    out[i] = inp[i + 1] - inp[i];
}
"""
    dev = Metal.MTLCreateSystemDefaultDevice()
    lib, err = dev.newLibraryWithSource_options_error_(src, None, None)
    assert err is None, err
    pso, err = dev.newComputePipelineStateWithFunction_error_(lib.newFunctionWithName_("diff"), None)
    assert err is None, err
    x = np.arange(4096, dtype=np.float32).tobytes()
    n_threads = 4095 if fixed else 4096
    inp = dev.newBufferWithBytes_length_options_(x, len(x), Metal.MTLResourceStorageModeShared)
    out = dev.newBufferWithLength_options_(n_threads * 4, Metal.MTLResourceStorageModeShared)
    q = dev.newCommandQueue()
    cb = q.commandBuffer()
    enc = cb.computeCommandEncoder()
    enc.setComputePipelineState_(pso)
    enc.setBuffer_offset_atIndex_(inp, 0, 0)
    enc.setBuffer_offset_atIndex_(out, 0, 1)
    enc.dispatchThreads_threadsPerThreadgroup_(Metal.MTLSizeMake(n_threads, 1, 1), Metal.MTLSizeMake(256, 1, 1))
    enc.endEncoding()
    cb.commit()
    cb.waitUntilCompleted()


CASES = {
    "mlx-oob": lambda: _mlx_oob(fixed=False),
    "mlx-oob-fixed": lambda: _mlx_oob(fixed=True),
    "mlx-race": lambda: _mlx_race(fixed=False),
    "mlx-race-fixed": lambda: _mlx_race(fixed=True),
    "torch-oob": lambda: _torch_oob(fixed=False),
    "torch-oob-fixed": lambda: _torch_oob(fixed=True),
    "metal-oob": lambda: _metal_oob(fixed=False),
    "metal-oob-fixed": lambda: _metal_oob(fixed=True),
}


def main(argv: list[str] | None = None) -> int:
    args = sys.argv[1:] if argv is None else argv
    if not args or args[0] in ("-h", "--help", "--list"):
        print("Available demos:", ", ".join(CASES))
        return 0
    case = args[0]
    if case not in CASES:
        print(f"unknown demo {case!r}; choose from: {', '.join(CASES)}", file=sys.stderr)
        return 2
    CASES[case]()
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
