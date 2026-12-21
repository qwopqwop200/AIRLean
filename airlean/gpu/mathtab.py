"""Math functions as Apple GPUs compute them: the measured tables
(docs/apple-gpu.md 4.6).

MEASURED on M4 Pro (macOS 26B123, tests/sem/test_mathtab_hw.py), each over every input:

* half `air.<f>.f16` for the 21 functions of `HALF_FNS`: one table of 65,536 results each, the
  same in safe and fast math (a NaN result is stored as the canonical NaN: its sign depends on the
  kernel around it);
* fp32 `air.fast_rsqrt`: rsqrt(m * 2^e) = R[e odd][m] * 2^-(e - (e odd)) / 2, R the correctly
  rounded value of the mantissa plus -1, 0 or +1 ulp (two tables of 2^23 offsets); a zero or
  denormal gives an infinity of its sign, a negative value NaN, +inf +0;
* fp32 `air.fast_sqrt` is x * rsqrt(x) rounded once; a zero or denormal gives a zero of its sign;
* fp32 `air.exp2` and `air.fast_exp2` (the same instruction) take x in fixed point, F =
  floor(x * 2^23), and give T[F mod 2^23] * 2^(F div 2^23), T a table of 2^23 values in [1, 2);
  |x| < 2^-23 gives 1, a result below 2^-126 +0, x >= 128 +inf;
* fp32 `air.fast_exp` and `air.fast_exp10` are exp2(x * c), the product rounded to fp32 first,
  c = log2(e) and log2(10) rounded to fp32.

All fp32 inputs and results are flushed (`air.compile.denorms_disable`). A NaN gives the
canonical NaN.

This module measures the tables on the running GPU (about a second) and caches the file under
out/cache/mathtab/; it is used only on a GPU named in `KNOWN` whose tables have the hash recorded
there (the GPU the models were checked on). Another GPU, or a new table on a known one, gives
None: the functions stay approximate. The models that read the file are Lean's
(`lean/AIRLean/Sem/MathTab.lean`, `--math`); the interpreter's are the tests' reference.
"""
from __future__ import annotations

import functools
import hashlib
import os
import threading
from pathlib import Path

from airlean.hw.registry import known_mathtabs, known_mathtabs_by_build

HALF_FNS = ("exp", "exp2", "exp10", "log", "log2", "log10", "sin", "cos", "tan", "asin", "acos",
            "atan", "sinh", "cosh", "tanh", "asinh", "acosh", "atanh", "sinpi", "cospi", "tanpi")
F32_FNS = ("fast_rsqrt", "fast_sqrt", "exp2", "fast_exp2", "fast_exp", "fast_exp10")
N16, N23 = 1 << 16, 1 << 23
MAGIC = b"AIRLMT01"
HALF_AT = len(MAGIC)                     # uint16 results, function by function
RSQ_AT = HALF_AT + 2 * N16 * len(HALF_FNS)   # 2 x 2^23 offsets + 1, four per byte
EXP2_AT = RSQ_AT + 2 * N23 // 4          # 2^23 steps T[i] - T[i - 1], four per byte
SIZE = EXP2_AT + N23 // 4
LOG2E, LOG2_10 = 0x3FB8AA3B, 0x40549A78   # fp32 log2(e), log2(10)

#: sha256 of the table file per GPU loaded from `airlean/hw/profiles/*.json`
KNOWN = known_mathtabs()

_SRC = r"""
#include <metal_stdlib>
using namespace metal;
kernel void half_fns(device const half* x [[buffer(0)]], device half* o [[buffer(1)]],
                     uint i [[thread_position_in_grid]]) {
  half a = x[i]; uint n = 65536;
%s
}
kernel void rsqrt32(device uint* o [[buffer(0)]], uint i [[thread_position_in_grid]]) {
  o[i] = as_type<uint>(fast::rsqrt(as_type<float>((i & 0x7FFFFFu) | ((127u + (i >> 23)) << 23))));
}
kernel void exp2_32(device uint* o [[buffer(0)]], uint i [[thread_position_in_grid]]) {
  o[i] = as_type<uint>(exp2(float(i) * 0x1p-23f));
}
""" % "\n".join(f"  o[i + {j}u * n] = {f}(a);" for j, f in enumerate(HALF_FNS))


_VERIFY_SRC = r"""
#include <metal_stdlib>
using namespace metal;
uint exp2m(device const uint* t, float x) {
  uint b = as_type<uint>(x), e = (b >> 23) & 0xFF;
  if (e == 255 && (b & 0x7FFFFF)) return 0x7fc00000u;
  if (e < 104) return 0x3f800000u;
  if (x >= 128.0f) return 0x7f800000u;
  if (x < -160.0f) return 0u;
  int f = int(floor(x * 8388608.0f));
  uint v = t[f & 0x7FFFFF];
  int te = int((v >> 23) & 0xFF) + (f >> 23);
  return te >= 1 ? ((v & 0x7FFFFFu) | (uint(te) << 23)) : 0u;
}
uint rsqrtm(device const uint* r, uint b) {
  uint e = (b >> 23) & 0xFF, m = b & 0x7FFFFF;
  if (e == 255 && m) return 0x7fc00000u;
  if (e == 0) return (b & 0x80000000u) | 0x7f800000u;
  if (b >> 31) return 0x7fc00000u;
  if (e == 255) return 0u;
  uint p = (e - 127) & 1, v = r[p * 0x800000u + m];
  return (v & 0x7FFFFFu) | (uint(int((v >> 23) & 0xFF) - (int(e) - 127 - int(p)) / 2) << 23);
}
uint sqrtm(device const uint* r, uint b) {
  uint e = (b >> 23) & 0xFF;
  if ((e == 255 && (b & 0x7FFFFF)) || ((b >> 31) && e)) return 0x7fc00000u;
  if (e == 0) return b & 0x80000000u;
  if (e == 255) return b;
  return as_type<uint>(as_type<float>(b) * as_type<float>(rsqrtm(r, b)));
}
kernel void verify_f32(device const uint* t [[buffer(0)]], device const uint* r [[buffer(1)]],
                       device const uint* xs [[buffer(2)]], device atomic_uint* bad [[buffer(3)]],
                       uint i [[thread_position_in_grid]]) {
  uint b = xs[i];
  float x = as_type<float>(b);
  uint m = uint(as_type<uint>(fast::rsqrt(x)) != rsqrtm(r, b))
         | uint(as_type<uint>(fast::sqrt(x)) != sqrtm(r, b)) << 1
         | uint(as_type<uint>(precise::exp2(x)) != exp2m(t, x)) << 2
         | uint(as_type<uint>(fast::exp2(x)) != exp2m(t, x)) << 3
         | uint(as_type<uint>(fast::exp(x)) != exp2m(t, x * 1.44269504088896341f)) << 4
         | uint(as_type<uint>(fast::exp10(x)) != exp2m(t, x * 3.32192809488736235f)) << 5;
  if (m) atomic_fetch_add_explicit(&bad[0], 1u, memory_order_relaxed);
}
"""


def _pack2(v) -> bytes:
    """Values 0..3 (a numpy array whose length is a multiple of 4), four per byte, low bits first."""
    import numpy as np
    q = v.astype(np.uint8).reshape(-1, 4)
    return (q[:, 0] | q[:, 1] << 2 | q[:, 2] << 4 | q[:, 3] << 6).astype(np.uint8).tobytes()


def measure() -> bytes:
    """The table file of the running GPU. RuntimeError when a measured value does not fit the
    models (the module docstring)."""
    import numpy as np

    from airlean.air.compile import compile_metal
    from airlean.dispatch import BufferBinding, Dispatch
    from airlean.gpu import runner
    try:
        code = compile_metal(text=_SRC, std="metal3.2", fast_math=True)
    except Exception:  # noqa: BLE001 - fall back to Metal runtime compilation without Xcode
        code = None

    def run(kernel, n, bufs, *, src=_SRC, fast=True, compiled=code):
        d = Dispatch(kernel=kernel, dispatch_kind="threads", grid=(n, 1, 1),
                     threads_per_threadgroup=(256, 1, 1),
                     library_kind="source" if compiled is None else "metallib",
                     source=src if compiled is None else None,
                     compile_options={"fastMathEnabled": fast} if compiled is None else {},
                     buffers=[BufferBinding(index=i, length=len(b), data=b, data_valid=True)
                              for i, b in enumerate(bufs)])
        g = runner.run_on_gpu(d, code=compiled, isolate=False, timeout_s=120)
        if g.status != "ok":
            raise RuntimeError(f"math tables: {g.status} {g.error[:200]}")
        return g.buffers_out[len(bufs) - 1]

    h_in = np.arange(N16, dtype=np.uint16).tobytes()
    h = np.frombuffer(run("half_fns", N16, [h_in, bytes(2 * N16 * len(HALF_FNS))]), np.uint16)
    h = np.where(h & 0x7FFF > 0x7C00, np.uint16(0x7E00), h)
    # Verify half functions are identical in safe and fast math (required by MathTab.lean).
    h_safe = np.frombuffer(
        run("half_fns", N16, [h_in, bytes(2 * N16 * len(HALF_FNS))], fast=False, compiled=None),
        np.uint16,
    )
    h_safe = np.where(h_safe & 0x7FFF > 0x7C00, np.uint16(0x7E00), h_safe)
    if not np.array_equal(h, h_safe):
        raise RuntimeError("math tables: half functions differ between safe and fast math")

    r_u32 = np.frombuffer(run("rsqrt32", 2 * N23, [bytes(8 * N23)]), np.uint32)
    r = r_u32.astype(np.int64)
    m = np.arange(2 * N23, dtype=np.uint32)
    x = ((m & 0x7FFFFF) | ((127 + (m >> 23)) << 23)).view(np.float32).astype(np.float64)
    off = r - (1.0 / np.sqrt(x)).astype(np.float32).view(np.uint32).astype(np.int64)
    t_u32 = np.frombuffer(run("exp2_32", N23, [bytes(4 * N23)]), np.uint32)
    t = t_u32.astype(np.int64)
    step = np.diff(t, prepend=0x3F800000)
    if np.abs(off).max() > 1 or step.min() < 0 or step.max() > 2 or t[-1] >> 23 != 127:
        raise RuntimeError("math tables: a measured value does not fit the model")

    # Verify fp32 models (fast_rsqrt, fast_sqrt, precise/fast exp2, fast_exp, fast_exp10) across
    # boundary, negative, subnormal, and deterministic random inputs (catches e.g. M1/M2 negative
    # exp2 divergence from MathTab.lean's fixed-point model).
    rng = np.random.default_rng(0xA171EA4)
    edge = np.array([
        0x00000000, 0x80000000, 0x00000001, 0x80000001, 0x00800000, 0x80800000,
        0x33800000, 0xB3800000, 0x34000000, 0xB4000000, 0x3F000000, 0xBF000000,
        0x3F800000, 0xBF800000, 0x40000000, 0xC0000000, 0x42FE0000, 0xC2FC0000,
        0xC2FE0000, 0x43000000, 0xC3000000, 0x7F7FFFFF, 0xFF7FFFFF, 0x7F800000,
        0xFF800000, 0x7FC00000,
    ], dtype=np.uint32)
    xs = np.concatenate([edge, rng.integers(0, 1 << 32, size=65536 - len(edge), dtype=np.uint32)])
    bad_bytes = run("verify_f32", len(xs), [t_u32.tobytes(), r_u32.tobytes(), xs.tobytes(), bytes(4)],
                    src=_VERIFY_SRC, fast=False, compiled=None)
    if int.from_bytes(bad_bytes[:4], "little") != 0:
        raise RuntimeError("math tables: fp32 GPU values do not fit the MathTab model")
    return MAGIC + h.astype("<u2").tobytes() + _pack2(off + 1) + _pack2(step)


def _key() -> str | None:
    from .fastdiv import _key
    return _key()


@functools.cache
def _want() -> tuple[Path, str] | None:
    """The cache path and the recorded hash of the running GPU's tables, if it has any."""
    if os.environ.get("AIRLEAN_NO_GPU"):
        return None
    from airlean.paths import CACHE
    from airlean.tools.doctor import device, macos_build
    key = _key()
    if key is None:
        return None
    try:
        chip = device()[0]
    except RuntimeError:
        return None
    by_build = known_mathtabs_by_build()
    want = by_build.get((chip, macos_build().upper())) or KNOWN.get(chip)
    return (CACHE / "mathtab" / f"{key}.bin", want) if want else None


_VALID: set = set()     # (path, hash) of files found valid: each is hashed once per process


def _valid(path: Path, want: str) -> bool:
    if (path, want) in _VALID:
        return True
    try:
        b = path.read_bytes()
    except OSError:
        return False
    ok = len(b) == SIZE and hashlib.sha256(b).hexdigest() == want
    if ok:
        _VALID.add((path, want))
    return ok


def table_file(measure_missing: bool = True) -> Path | None:
    """The cached table file of the running GPU (measured on first use unless not
    `measure_missing`), when the GPU is in `KNOWN` and the tables have its hash; else None.
    Disabled when `AIRLEAN_NO_HOST_TABLES` is set (e.g. analysing a foreign-hardware recording)."""
    if os.environ.get("AIRLEAN_NO_HOST_TABLES"):
        return None
    if not measure_missing:
        w = _want()
        return w[0] if w is not None and _valid(*w) else None
    try:
        return measured_file()
    except RuntimeError:        # no GPU or toolchain, or other tables: stay approximate
        return None


def measured_file() -> Path:
    """`table_file()`, or a RuntimeError saying why there is none (`airlean setup`)."""
    w = _want()
    if w is None:
        raise RuntimeError("no recorded tables for this GPU and OS build")
    path, want = w
    if _valid(path, want):
        return path
    try:
        b = measure()
    except Exception as e:  # noqa: BLE001 - no GPU or toolchain
        raise RuntimeError(f"the measurement failed: {e}") from e
    if hashlib.sha256(b).hexdigest() != want:
        from airlean.tools.doctor import device
        raise RuntimeError(f"the tables of this {device()[0]} differ from the recorded ones")
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.with_suffix(f".tmp{os.getpid()}.{threading.get_ident()}")
    try:
        tmp.write_bytes(b)
        os.replace(tmp, path)
    except BaseException:
        tmp.unlink(missing_ok=True)
        raise
    return path
