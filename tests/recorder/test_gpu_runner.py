"""Tests for airlean.gpu.runner (real GPU)."""
import struct
import subprocess
from pathlib import Path

import pytest

from airlean.dispatch import BufferBinding, BytesBinding, Dispatch
from airlean.gpu.runner import assemble_ll, run_on_gpu

pytestmark = [pytest.mark.gpu, pytest.mark.toolchain]

SRC = r"""
#include <metal_stdlib>
using namespace metal;
constant int K [[function_constant(0)]];
constant bool FLAG [[function_constant(1)]];

kernel void axpk(device float* a [[buffer(0)]], constant float& s [[buffer(1)]],
                 uint i [[thread_position_in_grid]]) {
    a[i] = a[i] * s + K + (FLAG ? 100.0f : 0.0f);
}
kernel void copy_off(device const float* src [[buffer(0)]], device float* dst [[buffer(1)]],
                     uint i [[thread_position_in_grid]]) { dst[i] = src[i] + 1.0f; }
kernel void tgsum(device const float* a [[buffer(0)]], device float* out [[buffer(1)]],
                  threadgroup float* tmp [[threadgroup(0)]],
                  uint t [[thread_position_in_threadgroup]], uint g [[threadgroup_position_in_grid]],
                  uint n [[threads_per_threadgroup]]) {
    tmp[t] = a[g * n + t];
    threadgroup_barrier(mem_flags::mem_threadgroup);
    if (t == 0) { float s = 0; for (uint k = 0; k < n; k++) s += tmp[k]; out[g] = s; }
}
kernel void oob_write(device float* a [[buffer(0)]], uint i [[thread_position_in_grid]]) {
    a[i + 64] = 1.0f;
}
kernel void oob_read(device const float* a [[buffer(0)]], device float* o [[buffer(1)]],
                     uint i [[thread_position_in_grid]]) { o[i] = a[i + 4096]; }
kernel void spin(device atomic_uint* a [[buffer(0)]], uint i [[thread_position_in_grid]]) {
    while (atomic_load_explicit(a, memory_order_relaxed) == 0u) {}
}
kernel void deref(constant ulong& p [[buffer(0)]], device float* o [[buffer(1)]],
                  uint i [[thread_position_in_grid]]) {
    o[i] = ((device const float*)p)[i] * 3.0f;
}
"""


def f32(*v):
    return struct.pack(f"<{len(v)}f", *v)


def unf32(b):
    return list(struct.unpack(f"<{len(b) // 4}f", b))


def _axpk(**kw):
    return Dispatch(kernel="axpk", library_kind="source", source=SRC,
                    function_constants={"0": {"type": "int", "value": 7},
                                        "1": {"type": "bool", "value": False}},
                    dispatch_kind="threads", grid=(4, 1, 1), threads_per_threadgroup=(4, 1, 1),
                    buffers=[BufferBinding(index=0, length=16, data=f32(1, 2, 3, 4), data_valid=True)],
                    bytes_args=[BytesBinding(1, f32(2.0))], **kw)


@pytest.mark.parametrize("isolate", [False, True])
def test_source_constants_bytes(isolate):
    r = run_on_gpu(_axpk(), isolate=isolate)
    assert r.status == "ok", r.error
    assert unf32(r.buffers_out[0]) == [9, 11, 13, 15]
    assert r.gpu_time_s >= 0


@pytest.mark.parametrize("isolate", [False, True])
def test_no_outputs(isolate):
    # outputs=False: the launch runs, but no binding is copied back (stage A's validation
    # replays and unchained plain runs; a 4 GiB binding would be a 4 GiB copy)
    r = run_on_gpu(_axpk(), isolate=isolate, outputs=False)
    assert r.status == "ok", r.error
    assert r.buffers_out == {}


def test_raw_constant_and_inputs_override():
    d = _axpk()
    d.function_constants = {"0": {"type": "int", "raw": "AQAAAA==", "value": None},  # 1
                            "1": {"type": "bool", "value": True}}
    r = run_on_gpu(d, isolate=False, inputs={0: f32(0, 0, 0, 1)})
    assert unf32(r.buffers_out[0]) == [101, 101, 101, 103]


def test_offsets_and_aliasing():
    # one MTLBuffer bound twice at different offsets: dst = src + 1 over a shifted window
    data = f32(*range(8))
    d = Dispatch(kernel="copy_off", source=SRC, dispatch_kind="threads", grid=(4, 1, 1),
                 threads_per_threadgroup=(4, 1, 1),
                 buffers=[BufferBinding(0, length=32, offset=0, buffer_id="0xA", alloc_length=32,
                                        data=data, data_valid=True),
                          BufferBinding(1, length=16, offset=16, buffer_id="0xA", alloc_length=32,
                                        data=data[16:], data_valid=True)])
    r = run_on_gpu(d, isolate=False)
    assert r.status == "ok", r.error
    assert unf32(r.buffers_out[1]) == [1, 2, 3, 4]
    assert unf32(r.buffers_out[0]) == [0, 1, 2, 3, 1, 2, 3, 4]   # aliasing visible through index 0


def test_threadgroups_and_tg_memory():
    d = Dispatch(kernel="tgsum", source=SRC, dispatch_kind="threadgroups", grid=(2, 1, 1),
                 threads_per_threadgroup=(4, 1, 1), threadgroup_memory={"0": 16},
                 buffers=[BufferBinding(0, 32, data=f32(*range(8)), data_valid=True),
                          BufferBinding(1, 8)])
    r = run_on_gpu(d, isolate=False)
    assert r.status == "ok", r.error
    assert unf32(r.buffers_out[1]) == [6, 22]


def test_metallib_and_ll(tmp_path):
    metal = tmp_path / "k.metal"
    metal.write_text(SRC)
    air = tmp_path / "k.air"
    lib = tmp_path / "k.metallib"
    ll = tmp_path / "k.ll"
    subprocess.run(["xcrun", "metal", "-c", str(metal), "-o", str(air)], check=True, timeout=120)
    subprocess.run(["xcrun", "metallib", str(air), "-o", str(lib)], check=True, timeout=120)
    subprocess.run(["xcrun", "metal", "-S", "-emit-llvm", str(metal), "-o", str(ll)], check=True, timeout=120)
    d = _axpk()
    d.source = None
    for code in (lib, ll, metal):
        r = run_on_gpu(d, code=code, isolate=False)
        assert r.status == "ok", (code, r.error)
        assert unf32(r.buffers_out[0]) == [9, 11, 13, 15], code
    assert Path(assemble_ll(ll)).exists()
    d.library_path = str(lib)
    assert unf32(run_on_gpu(d, isolate=False).buffers_out[0]) == [9, 11, 13, 15]


def test_pointer_fixups():
    # a GPU pointer passed by value through setBytes is relocated to the replay buffer
    d = Dispatch(kernel="deref", source=SRC, dispatch_kind="threads", grid=(4, 1, 1),
                 threads_per_threadgroup=(4, 1, 1),
                 buffers=[BufferBinding(1, 16)],
                 bytes_args=[BytesBinding(0, struct.pack("<Q", 0xDEAD0000))],
                 resources=[BufferBinding(-1, 32, buffer_id="0xR", alloc_length=32,
                                          data=f32(*range(8)), data_valid=True)],
                 pointer_fixups=[{"in": "bytes", "index": 0, "offset": 0, "target": "0xR",
                                  "target_offset": 8}])
    for iso in (False, True):
        r = run_on_gpu(d, isolate=iso)
        assert r.status == "ok", r.error
        assert unf32(r.buffers_out[1]) == [6, 9, 12, 15]
    r = run_on_gpu(d, isolate=False, inputs={"0xR": f32(*([1] * 8))})
    assert unf32(r.buffers_out[1]) == [3, 3, 3, 3]


def test_validation_catches_oob_write():
    d = Dispatch(kernel="oob_write", source=SRC, dispatch_kind="threads", grid=(4, 1, 1),
                 threads_per_threadgroup=(4, 1, 1), buffers=[BufferBinding(0, 16)])
    plain = run_on_gpu(d)
    assert plain.status == "ok" and not plain.validation_messages
    r = run_on_gpu(d, validation=True)
    assert r.status == "validation", r
    assert any("Invalid" in m and "oob_write" in m for m in r.validation_messages), r.validation_messages


def test_validation_catches_oob_read():
    d = Dispatch(kernel="oob_read", source=SRC, dispatch_kind="threads", grid=(4, 1, 1),
                 threads_per_threadgroup=(4, 1, 1),
                 buffers=[BufferBinding(0, 16, data=f32(1, 2, 3, 4), data_valid=True),
                          BufferBinding(1, 16)])
    r = run_on_gpu(d, validation=True)
    assert r.status == "validation"
    assert any("oob_read" in m for m in r.validation_messages)


def test_validation_clean_kernel_is_ok():
    r = run_on_gpu(_axpk(), validation=True)
    assert r.status == "ok", r
    assert unf32(r.buffers_out[0]) == [9, 11, 13, 15]


def test_timeout_kills_hang():
    d = Dispatch(kernel="spin", source=SRC, dispatch_kind="threads", grid=(1, 1, 1),
                 threads_per_threadgroup=(1, 1, 1), buffers=[BufferBinding(0, 16)])
    r = run_on_gpu(d, timeout_s=2)
    assert r.status == "timeout", r


def test_compile_error_and_missing_constants():
    d = _axpk()
    d.source = "kernel void axpk( this is not msl"
    assert run_on_gpu(d, isolate=False).status == "error"
    d = _axpk()
    d.function_constants = {}
    r = run_on_gpu(d, isolate=False)   # must not abort the process
    assert r.status == "error" and "function constants" in r.error


def test_validation_error_classifier_and_fixup_bounds():
    """Generic 'invalid argument' errors must stay 'error' (not 'validation'), and out-of-bounds
    pointer_fixups return status='error' cleanly instead of corrupting or raising."""
    from airlean.gpu.runner import _is_validation_error

    assert not _is_validation_error("invalid argument")
    assert not _is_validation_error("invalid resource handle")
    assert _is_validation_error("shader validation failed")
    assert _is_validation_error("invalid store in 'device' address space")

    d = Dispatch(
        kernel="deref", source=SRC, dispatch_kind="threads", grid=(4, 1, 1),
        threads_per_threadgroup=(4, 1, 1),
        buffers=[BufferBinding(1, 16)],
        bytes_args=[BytesBinding(0, struct.pack("<Q", 0xDEAD0000))],
        resources=[BufferBinding(-1, 32, buffer_id="0xR", alloc_length=32,
                                 data=f32(*range(8)), data_valid=True)],
        pointer_fixups=[{"in": "bytes", "index": 0, "offset": 4, "target": "0xR",
                         "target_offset": 0}],
    )
    r = run_on_gpu(d, isolate=False)
    assert r.status == "error" and "out of range" in r.error, r
