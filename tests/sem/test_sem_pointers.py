"""GPU addresses stored in memory by the host (argument buffers, setBytes blobs).

False positive this guards against (docs/findings.md, BUGS.md C): PyTorch 2.15
`ampNonFiniteCheckAndUnscale_*` (`pointerArgs`), `index_select_*`, `index_put_*` read device
pointers from an argument buffer. The interpreter used to ignore the recorded pointer fixups,
so it dereferenced the raw GPU address (~0x100_0000_0000), which decoded to an offset of
about -5.5e11 inside one of its own allocations: a DEFINITE oob-read/oob-write.
"""
import struct
from pathlib import Path

import numpy as np
import pytest
from air_ref.parse import load_kernel
from sem_ref import run_dispatch

from airlean.air.compile import compile_metal
from airlean.dispatch import DEFINITE, SUSPECT, BufferBinding, BytesBinding, Dispatch

SRC = Path(__file__).parents[1] / "kernels" / "sem_pointers.metal"

pytestmark = pytest.mark.toolchain

N = 16
SRC_VA, DST_VA = 0x10000080000, 0x10000090000     # what MTLBuffer.gpuAddress looks like


@pytest.fixture(scope="module")
def ll():
    return str(compile_metal(SRC))


def _dispatch(kernel, idx, *, holder="bytes", fixups=True, src_valid=True, holder_valid=True,
              raw=(SRC_VA, DST_VA), src_target_offset=0, dst_bound=False):
    src = np.arange(64, dtype=np.float32) + 1
    blob = struct.pack("<QQ", *raw)
    bufs = [BufferBinding(1, len(idx) * 4, data=np.asarray(idx, np.uint32).tobytes(),
                          data_valid=True, buffer_id="idx", alloc_length=len(idx) * 4)]
    byts = []
    if holder == "bytes":
        byts.append(BytesBinding(0, blob))
    else:
        bufs.append(BufferBinding(0, 256, data=blob + bytes(256 - len(blob)),
                                  data_valid=holder_valid, buffer_id="args", alloc_length=256))
    if dst_bound:
        # the destination is also bound at an index the kernel does not use
        bufs.append(BufferBinding(2, N * 4, data=bytes(N * 4), data_valid=True,
                                  buffer_id="dst", alloc_length=N * 4))
    res = [BufferBinding(-1, src.nbytes, data=src.tobytes(), data_valid=src_valid,
                         buffer_id="src", alloc_length=src.nbytes),
           BufferBinding(-1, N * 4, data=bytes(N * 4), data_valid=True, buffer_id="dst",
                         alloc_length=N * 4)]
    fx = [dict(index=0, offset=0, target="src", target_offset=src_target_offset),
          dict(index=0, offset=8, target="dst", target_offset=0)] if fixups else []
    for f in fx:
        f["in"] = holder
    return Dispatch(kernel=kernel, dispatch_kind="threads", grid=(N, 1, 1),
                    threads_per_threadgroup=(N, 1, 1), buffers=bufs, bytes_args=byts,
                    resources=res, pointer_fixups=fx)


def _run(ll, d):
    r = run_dispatch(load_kernel(ll, d.kernel), d)
    assert r.unsupported is None, r.unsupported
    return r


@pytest.mark.parametrize("kernel,holder", [("ptr_gather_bytes", "bytes"),
                                           ("ptr_gather_buf", "buffer")])
def test_resolved_pointers_are_followed(ll, kernel, holder):
    idx = list(range(N - 1, -1, -1))
    r = _run(ll, _dispatch(kernel, idx, holder=holder))
    assert r.findings == [], [(f.kind, f.tier, f.message) for f in r.findings]
    out = np.frombuffer(r.resources_out["dst"], np.float32)
    assert out.tolist() == [float(i + 1) for i in idx]


def test_pointer_into_the_middle_of_a_buffer(ll):
    r = _run(ll, _dispatch("ptr_gather_bytes", list(range(N)), src_target_offset=40 * 4,
                           raw=(SRC_VA + 160, DST_VA)))
    assert r.findings == []
    assert np.frombuffer(r.resources_out["dst"], np.float32).tolist() == [41.0 + i for i in range(N)]


@pytest.mark.parametrize("kernel,holder", [("ptr_gather_bytes", "bytes"),
                                           ("ptr_gather_buf", "buffer")])
def test_indexing_through_a_resolved_pointer_is_still_checked(ll, kernel, holder):
    idx = list(range(N))
    idx[3] = 64                          # one past the 64-float source
    r = _run(ll, _dispatch(kernel, idx, holder=holder))
    got = {(f.kind, f.tier) for f in r.findings}
    assert got == {("oob-read", DEFINITE)}, [(f.kind, f.tier, f.message) for f in r.findings]
    assert "resource src" in r.findings[0].message


def test_unknown_target_contents_make_it_suspect(ll):
    idx = list(range(N))
    idx[3] = 64
    r = _run(ll, _dispatch("ptr_gather_buf", idx, holder="buffer", holder_valid=False))
    assert [f.tier for f in r.findings] == [SUSPECT]


@pytest.mark.parametrize("raw", [(SRC_VA, DST_VA), (0x1_2345_0000, 0x1_2346_0000)])
def test_unresolved_pointer_is_never_definite(ll, raw):
    """No fixup (the recorder could not map the address to a recorded MTLBuffer): the access is
    SUSPECT 'unresolved-pointer', not an oob of whatever allocation the raw value decodes to.
    Also for values below 2^40 (inside the interpreter's null region)."""
    idx = list(range(N))
    idx[3] = 64
    r = _run(ll, _dispatch("ptr_gather_bytes", idx, fixups=False, raw=raw))
    assert {f.tier for f in r.findings} == {SUSPECT}
    assert {f.kind for f in r.findings} == {"unresolved-pointer"}


def test_pointer_to_a_bound_buffer_shares_its_allocation(ll):
    """A stored pointer whose target is also bound at an index addresses the same allocation
    (like two bindings of one MTLBuffer)."""
    idx = list(range(N))
    d = _dispatch("ptr_gather_bytes", idx)
    for f in d.pointer_fixups:
        if f["target"] == "dst":
            f["target"] = "idx"          # write the results over the index buffer itself
    r = _run(ll, d)
    assert r.findings == [], [(f.kind, f.tier, f.message) for f in r.findings]
    assert np.frombuffer(r.buffers_out[1], np.float32).tolist() == [float(i + 1) for i in idx]


@pytest.mark.parametrize("resident,kinds", [("none", {("non-resident", SUSPECT)}), ("use", set())])
def test_pointer_into_a_buffer_not_made_resident(ll, resident, kinds):
    """The recorder says the source was not made resident for the launch; its
    pointer stays a raw GPU address and the read is `non-resident` through an exact address
    (DEFINITE only after apicheck.promote_residency). Its clean twin: made resident."""
    d = _dispatch("ptr_gather_bytes", list(range(N)))
    d.resources[0].gpu_address = SRC_VA
    d.resources[0].extra["resident"] = resident
    r = _run(ll, d)
    assert {(f.kind, f.tier) for f in r.findings} == kinds, [f.message for f in r.findings]
    assert all(f.details["exact_address"] is True for f in r.findings)


# --------------------------------------------------------------------------- snapshot windows
# Over the snapshot cap the recorder copies only [offset, offset + cap) of a binding (ggml puts
# all tensors in one large MTLBuffer). Bytes inside the window are exact, the rest unknown.

def _window_dispatch(idx, window, *, second_binding=None):
    src = np.arange(64, dtype=np.float32)
    ib = np.asarray(idx, np.uint32).tobytes()
    bufs = [BufferBinding(0, src.nbytes, data=src.tobytes(), data_valid=True, buffer_id="src",
                          alloc_length=src.nbytes),
            BufferBinding(1, len(ib), data=ib[:window], data_valid=True, buffer_id="big",
                          alloc_length=len(ib)),
            BufferBinding(2, len(idx) * 4, data=bytes(len(idx) * 4), data_valid=True,
                          buffer_id="out", alloc_length=len(idx) * 4)]
    if second_binding is not None:
        bufs[2] = second_binding
    return Dispatch(kernel="gather_idx", dispatch_kind="threads", grid=(len(idx), 1, 1),
                    threads_per_threadgroup=(len(idx), 1, 1), buffers=bufs)


def test_window_is_not_whole_exact():
    b = BufferBinding(1, 64, data=bytes(16), data_valid=True)
    assert not b.exact()
    assert BufferBinding(1, 64, data=bytes(64), data_valid=True).exact()
    assert not BufferBinding(1, 64, data=bytes(64), data_valid=False).exact()


def test_bytes_inside_the_window_are_exact(ll):
    idx = list(range(32))
    idx[3] = 1000                              # inside the 64-byte window: exact -> DEFINITE
    r = _run(ll, _window_dispatch(idx, 64))
    assert {(f.kind, f.tier) for f in r.findings} == {("oob-read", DEFINITE)}


def test_bytes_after_the_window_are_unknown(ll):
    idx = list(range(32))
    idx[20] = 1000                             # after the window: generated data, not the real one
    r = _run(ll, _window_dispatch(idx, 64))
    assert not [f for f in r.findings if f.tier == DEFINITE]


def test_window_of_another_binding_of_the_same_buffer_stays_exact(ll):
    """A second binding of the same MTLBuffer without a snapshot (bound after the index buffer
    in the dispatch) must not turn the window's bytes into unknown data."""
    idx = list(range(32))
    idx[3] = 1000
    other = BufferBinding(2, 128, offset=0, data=None, data_valid=False, buffer_id="big",
                          alloc_length=128)
    r = _run(ll, _window_dispatch(idx, 64, second_binding=other))
    assert ("oob-read", DEFINITE) in {(f.kind, f.tier) for f in r.findings}


def test_raw_pointer_into_a_recorded_binding_is_translated(ll):
    """A stored GPU address without a fixup that lies inside a buffer bound in the same dispatch
    (record-time `gpu_address`) is followed into that binding."""
    IDX_VA = 0x100000a0000
    idx = list(range(N))
    d = _dispatch("ptr_gather_bytes", idx, raw=(SRC_VA, IDX_VA))
    d.pointer_fixups = [f for f in d.pointer_fixups if f["target"] == "src"]
    d.buffers[0].gpu_address = IDX_VA
    r = _run(ll, d)
    assert r.findings == [], [(f.kind, f.tier, f.message) for f in r.findings]
    assert np.frombuffer(r.buffers_out[1], np.float32).tolist() == [float(i + 1) for i in idx]


ULONG = """#include <metal_stdlib>
using namespace metal;
kernel void ptr_as_int(device const ulong* p [[buffer(0)]], device const uint* idx [[buffer(1)]],
                       device float* q [[buffer(2)]], uint gid [[thread_position_in_grid]]) {
    q[gid + (p[0] >> 32)] = 1.0f;
}
kernel void ptr_from_int(device const ulong* p [[buffer(0)]], device const uint* idx [[buffer(1)]],
                         device float* q [[buffer(2)]], uint gid [[thread_position_in_grid]]) {
    q[gid] = ((device const float*)p[0])[idx[gid]];
}
kernel void index_through_int(device const ulong* p [[buffer(0)]], device const uint* idx [[buffer(1)]],
                              device float* q [[buffer(2)]], uint gid [[thread_position_in_grid]]) {
    q[gid + ((device const uint*)p[1])[3]] = 1.0f;
}
"""


@pytest.mark.parametrize("kernel,want", [
    # the GPU reads the address the host stored: 0x100_0008_0000 >> 32 = 256, q[gid + 256]
    ("ptr_as_int", ("oob-write", DEFINITE, 256 * 4)),
    # made a pointer, it is followed into the MTLBuffer it lies in; idx[3] = 64 reads the address
    # just past it, which lies in no recorded MTLBuffer
    ("ptr_from_int", ("unresolved-pointer", SUSPECT, None)),
])
def test_stored_pointer_in_8_byte_integers(tmp_path, kernel, want):
    """A pointer the host stored in an 8-byte integer holder is the GPU address it recorded:
    read as an integer that number (not the interpreter's own address), made a pointer the
    MTLBuffer it lies in (its record-time `gpu_address`)."""
    ll = str(compile_metal(text=ULONG, out_dir=tmp_path))
    d = _dispatch(kernel, [0, 1, 2, 64] + list(range(4, N)), holder="buffer", dst_bound=True)
    d.resources[0].gpu_address = SRC_VA
    r = _run(ll, d)
    assert [(f.kind, f.tier, f.details.get("offset")) for f in r.findings][:1] == [want], \
        [(f.kind, f.tier, f.message) for f in r.findings]
    if kernel == "ptr_from_int":        # the other threads read src[idx[gid]]
        out = np.frombuffer(r.buffers_out[2], np.float32).tolist()
        assert out[:3] == [1.0, 2.0, 3.0] and out[4:] == [float(i + 1) for i in range(4, N)]



def test_index_read_through_a_raw_address_is_exact(tmp_path):
    """A raw GPU address inside a recorded MTLBuffer stays exact past an `inbounds` step
    (`Machine.gep_oob`): idx[3] = 100 read through it makes thread 0's write to q[100] DEFINITE."""
    ll = str(compile_metal(text=ULONG, out_dir=tmp_path))
    IDX_VA = 0x100000a0000
    d = _dispatch("index_through_int", [0, 1, 2, 100] + list(range(4, N)), holder="buffer",
                  fixups=False, raw=(SRC_VA, IDX_VA), dst_bound=True)
    d.buffers[0].gpu_address = IDX_VA
    r = _run(ll, d)
    assert [(f.kind, f.tier, f.details.get("offset")) for f in r.findings] == [("oob-write", DEFINITE, 400)], \
        [(f.kind, f.tier, f.message) for f in r.findings]

# --------------------------------------------------------------------------- spurious fixups
# The recorder lists every aligned 8-byte value inside a registered buffer's GPU address range.
# In numeric data that is a coincidence: two uint32 indices [5, 300] read as one 8-byte value
# are 0x12c_00000005, inside the range where Apple GPU addresses live.

def test_fixup_in_numeric_data_is_not_applied(ll):
    """A uint32 index buffer is not a pointer holder: its exact data stays as recorded."""
    idx = list(range(N))
    idx[2], idx[3] = 64, 0x100                 # idx[2] is out of bounds: must stay DEFINITE
    d = _dispatch("ptr_gather_bytes", idx)
    d.pointer_fixups.append({"in": "buffer", "index": 1, "offset": 8, "target": "src",
                             "target_offset": 0})
    r = _run(ll, d)
    assert np.frombuffer(r.buffers_out[1], np.uint32).tolist() == idx
    assert ("oob-read", DEFINITE) in {(f.kind, f.tier) for f in r.findings}


def test_fixup_in_a_byte_buffer_is_applied_but_tainted(ll):
    """`device uchar*` may be an argument buffer (tinygrad master) or plain data (ggml binds
    every tensor as char*): the pointer is followed, but nothing through it is DEFINITE."""
    idx = list(range(N - 1, -1, -1))
    r = _run(ll, _dispatch("ptr_gather_uchar", idx, holder="buffer"))
    assert not [f for f in r.findings if f.tier == DEFINITE]
    assert not [f for f in r.findings if f.kind == "unresolved-pointer"]
    assert np.frombuffer(r.resources_out["dst"], np.float32).tolist() == [float(i + 1) for i in idx]
    idx[3] = 64
    r = _run(ll, _dispatch("ptr_gather_uchar", idx, holder="buffer"))
    assert {(f.kind, f.tier) for f in r.findings} == {("oob-read", SUSPECT)}


def test_huge_pointer_target_is_not_materialised(ll, monkeypatch):
    from sem_ref import machine
    monkeypatch.setattr(machine, "RESOURCE_MAX", 128)
    r = _run(ll, _dispatch("ptr_gather_bytes", list(range(N))))   # src is 256 bytes
    assert {f.kind for f in r.findings} == {"unresolved-pointer"}
    assert all(f.tier == SUSPECT for f in r.findings)


def _opt(kernel, nil):
    out = BufferBinding(0, N * 4, data=np.full(N, 6, np.float32).tobytes(), data_valid=True,
                        buffer_id="out", alloc_length=N * 4)
    return Dispatch(kernel=kernel, dispatch_kind="threads", grid=(N, 1, 1),
                    threads_per_threadgroup=(N, 1, 1), buffers=[out], nil_buffers=[1] if nil else [])


def test_buffer_bound_to_nil_is_a_null_pointer(ll):
    """setBuffer:nil makes the kernel see a null pointer (PyTorch 2.15 fused_adam binds an absent
    grad_scale / found_inf so, and checks `if (found_inf && ...)`): the null check skips the
    read. A buffer the recording does not say anything about is unbound: it also compares equal
    to null, so the check skips the read too (an unguarded read of it stays SUSPECT:
    test_unguarded_read_of_unbound_buffer_stays_suspect)."""
    for nil in (True, False):
        r = _run(ll, _opt("opt_scale", nil=nil))
        assert r.findings == [], (nil, [(f.kind, f.tier, f.message) for f in r.findings])
    (f,) = {f.message: f for f in _run(ll, _opt("nil_read", nil=True)).findings}.values()
    assert (f.kind, f.tier) == ("oob-read", DEFINITE) and "null" in f.message


def test_pointer_that_leaves_its_array_and_comes_back(ll):
    """`tg + a + i - b` with a = b = 64: the intermediate pointer is past the end of tg (an
    inbounds GEP out of bounds: UB in LLVM IR), the access is in bounds. SUSPECT, and the
    message and advice say what it is, not "bound the index"."""
    from airlean.engine.findings import advice
    src = np.arange(N, dtype=np.float32)
    d = Dispatch(kernel="gep_roundtrip", dispatch_kind="threads", grid=(N, 1, 1),
                 threads_per_threadgroup=(N, 1, 1),
                 buffers=[BufferBinding(0, N * 4, data=src.tobytes(), data_valid=True, buffer_id="s"),
                          BufferBinding(1, N * 4, data=bytes(N * 4), data_valid=True, buffer_id="o")],
                 bytes_args=[BytesBinding(2, struct.pack("<ii", 64, 64))])
    (f,) = _run(ll, d).findings
    assert (f.kind, f.tier, f.details["rule"]) == ("oob-read", SUSPECT, "gep-roundtrip")
    assert "leaves the object and comes back" in f.message
    assert "p + (a - b)" in advice(f)
