"""Single-thread probe of atomic<float> compare_exchange semantics on this GPU."""
import struct, sys
sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parents[2]))
from airlean.dispatch import Dispatch, BufferBinding
from airlean.gpu.runner import run_on_gpu
SRC = r'''
#include <metal_stdlib>
using namespace metal;
kernel void cas_float(device atomic<float>* a [[buffer(0)]], device float* exp_in [[buffer(1)]],
                      device float* des_in [[buffer(2)]], device uint* out [[buffer(3)]], uint t [[thread_position_in_grid]]) {
  float e = exp_in[t];
  bool ok = atomic_compare_exchange_weak_explicit(a + t, &e, des_in[t], memory_order_relaxed, memory_order_relaxed);
  out[2*t] = ok; out[2*t+1] = as_type<uint>(e);
}
kernel void cas_uint(device atomic<uint>* a [[buffer(0)]], device float* exp_in [[buffer(1)]],
                     device float* des_in [[buffer(2)]], device uint* out [[buffer(3)]], uint t [[thread_position_in_grid]]) {
  uint e = as_type<uint>(exp_in[t]);
  bool ok = atomic_compare_exchange_weak_explicit(a + t, &e, as_type<uint>(des_in[t]), memory_order_relaxed, memory_order_relaxed);
  out[2*t] = ok; out[2*t+1] = e;
}
'''
F = lambda bits: struct.unpack("<f", struct.pack("<I", bits))[0]
cases = [  # (stored bits, expected bits, desired)
    (0x00000001, 0x00000000, -1.0),   # stored 1e-45, expect +0
    (0x80000000, 0x00000000, -1.0),   # stored -0, expect +0
    (0x00000000, 0x80000000, -1.0),   # stored +0, expect -0
    (0x7FC00000, 0x7FC00000, -1.0),   # stored NaN, expect same NaN bits
    (0x3F800000, 0x00000000, -1.0),   # stored 1.0, expect 0 (control)
    (0x00000000, 0x00000000, -1.0),   # equal bits (control)
]
n = len(cases)
stored = b"".join(struct.pack("<I", s) for s, _, _ in cases)
expv = b"".join(struct.pack("<I", e) for _, e, _ in cases)
des = b"".join(struct.pack("<f", d) for _, _, d in cases)
for k in ("cas_float", "cas_uint"):
    d = Dispatch(kernel=k, dispatch_kind="threads", grid=(n, 1, 1), threads_per_threadgroup=(n, 1, 1),
                 library_kind="source", source=SRC, compile_options={"languageVersion": "3.2"},
                 buffers=[BufferBinding(index=i, length=len(b), offset=0, data=b, data_valid=True, buffer_id=f"b{i}")
                          for i, b in enumerate((stored, expv, des, bytes(8 * n)))])
    r = run_on_gpu(d, validation=False)
    assert r.status == "ok", r.error
    after = struct.unpack(f"<{n}I", r.buffers_out[0][:4 * n]); o = struct.unpack(f"<{2*n}I", r.buffers_out[3][:8 * n])
    print(k)
    for j, (s, e, dv) in enumerate(cases):
        print(f"  stored {s:#010x} expected {e:#010x} -> returned ok={o[2*j]} stored now {after[j]:#010x}"
              f"{'  <-- reported success, nothing stored' if o[2*j] and after[j] == s and s != struct.unpack('<I', struct.pack('<f', dv))[0] else ''}")
