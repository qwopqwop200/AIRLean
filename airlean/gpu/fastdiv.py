"""The GPU's fast fp32 reciprocal, measured (docs/apple-gpu.md 4.6).

`fdiv fast` is x * rcp(y), and the hardware reciprocal depends only on the mantissa of y:
rcp(m * 2^e) = rcp(m) * 2^-e, with denormals flushed on input and output. rcp(m) is the
correctly rounded 1/m plus an offset of -1, 0 or +1 ulp, measured once per GPU and OS build for
all 2^23 mantissas (`measure`, about a second on the GPU) and cached under out/cache/rcp/.
This module only measures and caches the table: the model that uses it is Lean's
(`lean/AIRLean/Sem/FastDiv.lean`, `--rcp`; the interpreter's model is the tests' reference).
"""
from __future__ import annotations

import functools
import os
import re
import threading
import zlib

N = 1 << 23

SRC = r"""
#include <metal_stdlib>
using namespace metal;
kernel void rcp(device const float* x [[buffer(0)]], device float* o [[buffer(1)]],
                uint i [[thread_position_in_grid]]) { o[i] = 1.0f / x[i]; }
"""


def _key() -> str | None:
    """GPU name and OS build: the table belongs to both."""
    if os.environ.get("AIRLEAN_NO_GPU"):
        return None
    try:
        from airlean.tools.doctor import device, macos_build
        name, family = device()
        if family is None:
            return None
        build = macos_build()
    except Exception:  # noqa: BLE001 - no GPU, no PyObjC
        return None
    return re.sub(r"[^A-Za-z0-9.]+", "_", f"{name}_{build}") if build else None


def measure() -> bytes:
    """Offsets (signed bytes) of the GPU's fast 1/x from the correctly rounded 1/m for every
    mantissa m in [1, 2)."""
    import numpy as np

    from airlean.air.compile import compile_metal
    from airlean.dispatch import BufferBinding, Dispatch
    from airlean.gpu import runner
    m = np.arange(N, dtype=np.uint32)
    x = (m | np.uint32(127 << 23)).view(np.float32)
    d = Dispatch(kernel="rcp", dispatch_kind="threads", grid=(N, 1, 1),
                 threads_per_threadgroup=(256, 1, 1),
                 buffers=[BufferBinding(index=0, length=4 * N, data=x.tobytes(), data_valid=True),
                          BufferBinding(index=1, length=4 * N, data=bytes(4 * N), data_valid=True)])
    g = runner.run_on_gpu(d, code=compile_metal(text=SRC, std="metal3.2", fast_math=True),
                          isolate=False)
    if g.status != "ok":
        raise RuntimeError(f"rcp table: {g.status} {g.error[:200]}")
    r = np.frombuffer(g.buffers_out[1], np.int32).astype(np.int64)
    cr = (1.0 / x.astype(np.float64)).astype(np.float32).view(np.int32).astype(np.int64)
    off = r - cr
    if np.abs(off).max() > 1:
        raise RuntimeError("rcp table: an offset beyond one ulp; the model does not apply")
    return off.astype(np.int8).tobytes()


@functools.cache
def table() -> bytes | None:
    """The offset table of the running GPU: cached, else measured (and cached), else None."""
    from airlean.paths import CACHE
    key = _key()
    if key is None:
        return None
    path = CACHE / "rcp" / f"{key}.bin"
    try:
        t = zlib.decompress(path.read_bytes())
        if len(t) == N:
            return t
    except (OSError, zlib.error):
        pass
    try:
        t = measure()
    except Exception:  # noqa: BLE001 - no GPU or toolchain: stay approximate
        return None
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.with_suffix(f".tmp{os.getpid()}.{threading.get_ident()}")
    try:
        tmp.write_bytes(zlib.compress(t, 9))
        os.replace(tmp, path)
    except BaseException:
        tmp.unlink(missing_ok=True)
        raise
    return t
