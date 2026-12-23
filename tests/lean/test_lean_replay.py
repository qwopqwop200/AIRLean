"""The Lean replay of the interpreter's fault findings (lean/AIRLean/Check/Replay.lean):
`airlean-check` re-runs the witness threadgroup of a certificate with the Lean evaluator
and confirms, refutes or cannot check the fault; an analysis keeps a stage-B
fault finding DEFINITE only when Lean confirms it (verify.lean_replay).

Planted faults in small integer kernels (device, threadgroup and thread-private memory) are
confirmed; a tampered witness is never confirmed; the interpreter's DEFINITE faults on the golden
float kernels of tests/kernels are confirmed; the regression fixtures' are never refuted."""
from __future__ import annotations

import copy
import gzip
import json
import re
import struct
import subprocess
from pathlib import Path

import pytest
from conftest import lean_bin

from airlean.analyze import analyze_dispatches
from airlean.dispatch import DEFINITE, SUSPECT, BufferBinding, BytesBinding, Dispatch, load_jsonl
from airlean.engine import verify
from airlean.errors import ToolError
from airlean.lean import exe as leanexe

pytestmark = [pytest.mark.lean, pytest.mark.toolchain]

FX = Path(__file__).parents[1] / "fixtures" / "regress"
H = "#include <metal_stdlib>\nusing namespace metal;\n"
ARGS = "device int* o [[buffer(0)]], device const int* a [[buffer(1)]], uint i [[thread_position_in_grid]]"
# name -> (kernel body, a[], the finding kind Lean confirms)
KERNELS = {
    "oob-write": ("o[i] = a[i] + 1;", 64 * [1], "oob-write"),            # o has 32 elements
    "oob-read": ("o[i] = a[i + 1] - a[i];", 64 * [1], "oob-read"),
    "div": ("o[i] = 100 / a[i];", 40 * [1] + [0] + 23 * [1], "div-by-zero"),
    "sdiv": ("o[i] = a[i] / a[i + 1];", [-2 ** 31, -1] + 62 * [1], "div-by-zero"),
    "poison": ("int j = a[i] + 2147483647; o[j] = 1;", [5] + 63 * [0], "int-overflow"),
    "alloca": ("int t[4]; for (int k = 0; k < 4; k++) t[k] = a[k + i]; t[a[i] & 7] = 3; o[i] = t[a[i + 1] & 3];",
               3 * [0] + [6] + 60 * [0], "oob-write"),                 # thread 3 writes t[6]
    "tg": (", uint l [[thread_position_in_threadgroup]]) { threadgroup int t[16]; t[l] = a[i]; "
           "threadgroup_barrier(mem_flags::mem_threadgroup); o[i] = t[(l + 1) % 32]; }", 64 * [1], "oob-write"),
    # thread 0 of each threadgroup reads t[-1]: a negative offset into threadgroup memory
    "tgneg": (", uint l [[thread_position_in_threadgroup]]) { threadgroup int t[32]; t[l] = a[i]; "
              "threadgroup_barrier(mem_flags::mem_threadgroup); o[i] = t[int(l) - a[i]]; }", 64 * [1], "oob-read"),
    # thread 0 writes out of bounds first (the store is dropped), then thread 1 reads out of bounds
    "after": ("if (i == 0u) o[64] = 5; o[i] = a[i + 64 * (i == 1u)];", 64 * [1], "oob-read"),
}
# faults whose address rests on the result of an earlier fault: the replay must never confirm
# them. "use": thread 0's store goes to o[64] only through the zero its out-of-bounds read gives
# (the interpreter does not report it; the test claims it from the read's certificate);
# "device": the zero stored to device memory and read back; "shared": the zero stored to
# threadgroup memory and read back (the interpreter's SUSPECTs)
TAINTED = {
    "use": ("int v = a[i + 64 * (i == 0u)]; o[v + 64] = 1;", 64 * [-64], "oob-read", "past faults whose results"),
    # thread 0 stores the zero to o[0] and reads it back: device memory keeps it as poison
    "device": ("int v = a[i + 64 * (i == 0u)]; o[i] = v; threadgroup_barrier(mem_flags::mem_device); "
               "o[o[i] + 64] = 1;", 64 * [-64], "oob-read",
               "past faults whose results"),
    "shared": (", uint l [[thread_position_in_threadgroup]]) { threadgroup int t[32]; "
               "t[l] = a[i + 64 * (l == 0u)]; threadgroup_barrier(mem_flags::mem_threadgroup); o[t[0] + 64] = 1; }",
               64 * [0], "oob-write", "past faults whose results"),
}


# races in one threadgroup of 64 threads (l: the thread's index in it)
RACES = {
    # thread l reads t[l + 1] after the barrier while thread l + 1 overwrites it: a race of that
    # read with the second write; the first write is ordered with both by the barrier
    "ordered": "threadgroup int t[64]; t[l] = a[i]; threadgroup_barrier(mem_flags::mem_threadgroup); "
               "o[i] = t[(l + 1) % 64]; t[l] = 0;",
    # every thread writes its index to t[0]: the writers' last values differ
    "ww": "threadgroup int t[64]; t[0] = int(l); threadgroup_barrier(mem_flags::mem_threadgroup); o[i] = t[0];",
    # every thread writes 5 to t[0]: a benign write/write overlap (the interpreter's SUSPECT)
    "same": "threadgroup int t[64]; t[0] = 5; threadgroup_barrier(mem_flags::mem_threadgroup); o[i] = t[0];",
    # a race on t, and a relaxed atomic on o[0]: relaxed atomics order nothing
    "atomic": "threadgroup int t[64]; t[l] = a[i]; "
              "atomic_fetch_add_explicit((device atomic_int*)&o[0], 1, memory_order_relaxed); "
              "if (i > 0u) o[i] = t[(l + 1) % 64];",
    # thread 0 writes t[1] and sets a relaxed flag; thread 32 reads t[1] once it sees the flag:
    # the flag orders nothing, a race (MSL 6.16.1)
    "mp": "threadgroup int t[64]; threadgroup atomic_int f; "
          "if (l == 0u) atomic_store_explicit(&f, 0, memory_order_relaxed); "
          "threadgroup_barrier(mem_flags::mem_threadgroup); "
          "if (l == 0u) { t[1] = a[i]; atomic_store_explicit(&f, 1, memory_order_relaxed); } "
          "if (l == 32u && atomic_load_explicit(&f, memory_order_relaxed) == 1) o[i] = t[1];",
    # the same with fences around the flag: the judge has no happens-before for them
    "mpfence": "threadgroup int t[64]; threadgroup atomic_int f; "
               "if (l == 0u) atomic_store_explicit(&f, 0, memory_order_relaxed); "
               "threadgroup_barrier(mem_flags::mem_threadgroup); "
               "if (l == 0u) { t[1] = a[i]; atomic_thread_fence(mem_flags::mem_threadgroup, memory_order_seq_cst, "
               "thread_scope_threadgroup); atomic_store_explicit(&f, 1, memory_order_relaxed); } "
               "if (l == 32u && atomic_load_explicit(&f, memory_order_relaxed) == 1) { "
               "atomic_thread_fence(mem_flags::mem_threadgroup, memory_order_seq_cst, thread_scope_threadgroup); "
               "o[i] = t[1]; }",
    # threadgroups of 32 write o[l] with different values: a race across threadgroups only;
    # inside one every byte is one thread's (`TableExcl`)
    "xtg": "threadgroup int t[32]; t[l] = a[i]; threadgroup_barrier(mem_flags::mem_threadgroup); "
           "o[l] = t[(l + 1) % 32] + int(i);",
}


@pytest.fixture(scope="module")
def bins() -> Path:
    return lean_bin("airlean-check")


def analyse(tmp: Path, name: str, valid: bool = True, tpt: int = 32):
    """Analyse planted kernel `name` (KERNELS, TAINTED or RACES); valid=False: the bytes of a[] are
    recorded but not exact (the interpreter keeps them as tainted data)."""
    body, a, *_ = {**KERNELS, **TAINTED, **{k: (v, 64 * [1]) for k, v in RACES.items()}}[name]
    if name in RACES:
        body = f", uint l [[thread_position_in_threadgroup]]) {{ {body} }}"
    src = H + (f"kernel void k({ARGS}{body}" if body.startswith(",") else f"kernel void k({ARGS}) {{ {body} }}")
    osize = 128 if name == "oob-write" else 256
    rec = tmp / f"{name}.jsonl"
    d = Dispatch(kernel="k", library_kind="source", source=src, dispatch_kind="threads", grid=(64, 1, 1),
                 threads_per_threadgroup=(tpt, 1, 1), pid=1, seq=0,
                 buffers=[BufferBinding(0, osize, buffer_id="0xa", alloc_length=osize, data=bytes(osize),
                                        data_valid=True),
                          BufferBinding(1, 256, buffer_id="0xb", alloc_length=256,
                                        data=struct.pack("<64i", *a), data_valid=valid)])
    rec.write_text(d.to_json() + "\n")
    return analyze_dispatches(load_jsonl(str(rec)), gpu=False, workers=1, rec=str(rec), witness=True)


FC = (H + "constant bool use_e [[function_constant(0)]];\n"
      "kernel void k(device int* o [[buffer(0)]], device const int* a [[buffer(1)]], "
      "device const int* e [[buffer(2), function_constant(use_e)]], uint i [[thread_position_in_grid]]) "
      "{ o[i] = a[i] + (use_e ? e[i & 3] : 0); }")


@pytest.mark.parametrize("value,bind", [(False, True), (True, True), (None, False)],
                         ids=["off-stale-binding", "on", "not-given-absent"])
def test_function_constant_argument(bins, tmp_path, value, bind):
    """A [[function_constant]] buffer argument as the interpreter binds it: under a true constant
    the binding; under a false one (the binding is a stale one) or one not given an absent buffer
    of generated bytes the compiler may still load from."""
    rec = tmp_path / "fc.jsonl"
    bufs = [BufferBinding(0, 128, buffer_id="0xa", alloc_length=128, data=bytes(128), data_valid=True),
            BufferBinding(1, 256, buffer_id="0xb", alloc_length=256, data=bytes(256), data_valid=True)]
    if bind:
        bufs.append(BufferBinding(2, 16, buffer_id="0xc", alloc_length=16, data=bytes(16), data_valid=True))
    d = Dispatch(kernel="k", library_kind="source", source=FC, dispatch_kind="threads", grid=(64, 1, 1),
                 threads_per_threadgroup=(32, 1, 1), pid=1, seq=0, buffers=bufs,
                 function_constants={} if value is None else {"0": {"type": "bool", "value": value}})
    rec.write_text(d.to_json() + "\n")
    out = analyze_dispatches(load_jsonl(str(rec)), gpu=False, workers=1, rec=str(rec), witness=True)
    verdict, why = check(bins, cert_of(out, "oob-write"), tmp_path)
    assert verdict == "verified", why
    # off or not given: absent, with generated bytes, so every fill is replayed
    assert ("the same under the fills" in why) == (value is not True), why


def test_unbound_buffer(bins, tmp_path):
    """A buffer argument the launch leaves unbound is an allocation of no bytes, as the
    interpreter's "unbound" one: a fault elsewhere is replayed (a thread reading it would fault)."""
    src = (H + "kernel void k(device int* o [[buffer(0)]], device const int* a [[buffer(1)]], "
           "device const int* e [[buffer(2)]], uint i [[thread_position_in_grid]]) "
           "{ o[i] = a[i] == 99 ? e[0] : a[i]; }")
    rec = tmp_path / "unbound.jsonl"
    rec.write_text(Dispatch(
        kernel="k", library_kind="source", source=src, dispatch_kind="threads", grid=(64, 1, 1),
        threads_per_threadgroup=(32, 1, 1), pid=1, seq=0,
        buffers=[BufferBinding(0, 128, buffer_id="0xa", alloc_length=128, data=bytes(128), data_valid=True),
                 BufferBinding(1, 256, buffer_id="0xb", alloc_length=256, data=bytes(256),
                               data_valid=True)]).to_json() + "\n")
    out = analyze_dispatches(load_jsonl(str(rec)), gpu=False, workers=1, rec=str(rec), witness=True)
    verdict, why = check(bins, cert_of(out, "oob-write"), tmp_path)
    assert verdict == "verified", why


def test_claimed_fault_in_an_unbound_buffer_is_not_confirmed(bins, tmp_path):
    """Thread 40 reads e[0] of a buffer the launch never binds: SUSPECT (Metal does not say what an
    unbound index holds), so it has no certificate. A certificate that claims it DEFINITE (here
    made from thread 40's out-of-bounds write) is "cannot check", although the replay's empty
    allocation faults there (it was "verified" before 2026-12-15)."""
    src = (H + "kernel void k(device int* o [[buffer(0)]], device const int* a [[buffer(1)]], "
           "device const int* e [[buffer(2)]], uint i [[thread_position_in_grid]]) "
           "{ if (i == 40u) o[i] = e[0]; else o[i] = a[i]; }")
    rec = tmp_path / "unbound.jsonl"
    rec.write_text(Dispatch(
        kernel="k", library_kind="source", source=src, dispatch_kind="threads", grid=(64, 1, 1),
        threads_per_threadgroup=(32, 1, 1), pid=1, seq=0,
        buffers=[BufferBinding(0, 128, buffer_id="0xa", alloc_length=128, data=bytes(128), data_valid=True),
                 BufferBinding(1, 256, buffer_id="0xb", alloc_length=256, data=bytes(256),
                               data_valid=True)]).to_json() + "\n")
    out = analyze_dispatches(load_jsonl(str(rec)), gpu=False, workers=1, rec=str(rec), witness=True)
    (read,) = [f for f in out.findings if f.kind == "oob-read"]
    assert read.tier == SUSPECT and read.details["alloc"] == "unbound buffer(2) 'e'", read.message
    (c,) = [c for f, c in out.certificates if f.thread == read.thread]
    c["finding"].update(kind="oob-read", line=read.line,
                        fact=dict(c["finding"]["fact"], alloc=read.details["alloc"], offset=0, size=0))
    verdict, why = check(bins, c, tmp_path)
    assert verdict == "cannot check" and "does not bind" in why, why


@pytest.fixture
def no_monitor(monkeypatch):
    """Tests of the replay alone, on the interpreter's DEFINITE before Lean's taint monitor, which
    leaves these SUSPECT in an analysis: it keeps the bytes atomics wrote unknown (their value
    depends on the schedule; docs/lean.md "Taint monitor in the evaluator"). Stage B runs in
    the interpreter: the Lean finder's tiers are the monitor's."""
    from airlean.lean import monitor as monitorlean
    monkeypatch.setattr(monitorlean, "check", lambda *a, **k: None)
    from sem_ref import run_dispatch_ll
    monkeypatch.setattr("airlean.lean.stageb.run_dispatch", run_dispatch_ll)   # the interpreter's


@pytest.mark.parametrize("const", [True, False], ids=["read-only", "written"])
def test_two_views_of_one_buffer(bins, tmp_path, const):
    """Two bindings of one MTLBuffer with logical lengths share its bytes; the replay keeps a copy
    per view and makes a store to one in the other. The write goes out of bounds only with the
    right bytes in both views (a[6] * 2 + c[6] = 6 * 2 + 22 = 34)."""
    q = "const " if const else ""
    src = (H + f"kernel void k(device int* o [[buffer(0)]], device {q}int* a [[buffer(1)]], "
           f"device {q}int* c [[buffer(2)]], uint i [[thread_position_in_grid]]) "
           "{ o[a[i & 7] * 2 + c[i & 7]] = 1; " + ("" if const else "c[0] = 1; ") + "}")
    mem = struct.pack("<64i", *range(64))
    rec = tmp_path / "views.jsonl"
    d = Dispatch(kernel="k", library_kind="source", source=src, dispatch_kind="threads", grid=(64, 1, 1),
                 threads_per_threadgroup=(32, 1, 1), pid=1, seq=0,
                 buffers=[BufferBinding(0, 128, buffer_id="0xa", alloc_length=128, data=bytes(128), data_valid=True),
                          BufferBinding(1, 256, buffer_id="0xb", alloc_length=256, data=mem, data_valid=True,
                                        logical_length=32),
                          BufferBinding(2, 192, offset=64, buffer_id="0xb", alloc_length=256, data=mem[64:],
                                        data_valid=True, logical_length=32)])
    rec.write_text(d.to_json() + "\n")
    out = analyze_dispatches(load_jsonl(str(rec)), gpu=False, workers=1, rec=str(rec), witness=True)
    verdict, why = check(bins, cert_of(out, "oob-write"), tmp_path)
    assert verdict == "verified", why
    assert tiers(out, "oob-write") == [DEFINITE]     # the taint monitor decides views too


def test_a_store_to_one_view_is_seen_in_another(bins, tmp_path):
    """c views bytes 64 to 127 of the MTLBuffer a views too: every thread stores 40 to c[0], which
    is a[16], then writes o[a[16] + i]; thread 24 writes o[64] only if the store reached a."""
    src = (H + "kernel void k(device int* o [[buffer(0)]], device const int* a [[buffer(1)]], "
           "device int* c [[buffer(2)]], uint i [[thread_position_in_grid]]) "
           "{ c[0] = 40; threadgroup_barrier(mem_flags::mem_device); o[a[16] + i] = 1; }")
    mem = struct.pack("<64i", *range(64))
    rec = tmp_path / "views.jsonl"
    rec.write_text(Dispatch(
        kernel="k", library_kind="source", source=src, dispatch_kind="threads", grid=(32, 1, 1),
        threads_per_threadgroup=(32, 1, 1), pid=1, seq=0,
        buffers=[BufferBinding(0, 256, buffer_id="0xa", alloc_length=256, data=bytes(256), data_valid=True),
                 BufferBinding(1, 256, buffer_id="0xb", alloc_length=256, data=mem, data_valid=True,
                               logical_length=128),
                 BufferBinding(2, 192, offset=64, buffer_id="0xb", alloc_length=256, data=mem[64:],
                               data_valid=True, logical_length=64)]).to_json() + "\n")
    out = analyze_dispatches(load_jsonl(str(rec)), gpu=False, workers=1, rec=str(rec), witness=True)
    verdict, why = check(bins, cert_of(out, "oob-write"), tmp_path)
    assert verdict == "verified" and "thread [24, 0, 0]" in why, why
    assert tiers(out, "oob-write") == [DEFINITE]


def launch(tmp: Path, params: str, body: str, buffers: list, threads: int = 32, **kw):
    """Analyse kernel `k(params, i, l) { body }` on one threadgroup of `threads` threads."""
    src = H + (f"struct Ptrs {{ device const float* src; device float* dst; }};\nkernel void k({params}, "
               f"uint i [[thread_position_in_grid]], uint l [[thread_position_in_threadgroup]]) {{ {body} }}")
    rec = tmp / "launch.jsonl"
    rec.write_text(Dispatch(kernel="k", library_kind="source", source=src, dispatch_kind="threads",
                            grid=(threads, 1, 1), threads_per_threadgroup=(threads, 1, 1), pid=1, seq=0,
                            buffers=buffers, **kw).to_json() + "\n")
    return analyze_dispatches(load_jsonl(str(rec)), gpu=False, workers=1, rec=str(rec), witness=True)


def _gather(tmp: Path, body: str, holder_ty: str, holder: str):
    """An argument buffer (`holder`: setBytes or a buffer) with pointers to the 64 floats of
    MTLBuffer `src` and to `dst`, which the launch does not bind; idx[3] is 64."""
    blob = struct.pack("<QQ", 0x10000080000, 0x10000090000)       # their GPU addresses
    bufs = [BufferBinding(1, 64, buffer_id="idx", alloc_length=64, data_valid=True,
                          data=struct.pack("<16I", *range(3), 64, *range(4, 16)))]
    if holder == "buffer":
        bufs.append(BufferBinding(0, 256, buffer_id="args", alloc_length=256, data=blob + bytes(240), data_valid=True))
    res = [BufferBinding(-1, 256, buffer_id="src", alloc_length=256, data=struct.pack("<64f", *range(64)),
                         data_valid=True, extra={"resident": "use"}),
           BufferBinding(-1, 64, buffer_id="dst", alloc_length=64, data=bytes(64), data_valid=True)]
    fx = [{"in": holder, "index": 0, "offset": 8 * k, "target": t, "target_offset": 0} for k, t in enumerate(("src", "dst"))]
    return launch(tmp, f"{holder_ty} p [[buffer(0)]], device const uint* idx [[buffer(1)]], device float* q [[buffer(2)]]",
                  body, bufs + [BufferBinding(2, 64, buffer_id="q", alloc_length=64, data=bytes(64), data_valid=True)],
                  threads=16, bytes_args=[BytesBinding(0, blob)] if holder == "bytes" else [], resources=res,
                  pointer_fixups=fx)


GATHER = "p.dst[i] = p.src[idx[i]];"
GATHER_PTR = "device const Ptrs* r = (device const Ptrs*)p; r->dst[i] = r->src[idx[i]];"


@pytest.mark.parametrize("holder_ty,holder,body", [
    ("constant Ptrs&", "bytes", GATHER), ("device const Ptrs*", "buffer", GATHER_PTR),
    ("device const uchar*", "buffer", GATHER_PTR)], ids=["setBytes", "buffer", "bytes-buffer"])
def test_fault_through_a_stored_pointer_is_confirmed(bins, tmp_path, monkeypatch, holder_ty, holder, body):
    """Argument buffers: the pointers the host stored point into their MTLBuffers'
    allocations, so the read past the 64 floats of `src` is confirmed (the interpreter calls the
    one through a byte buffer SUSPECT: it may be data; read as a pointer it is that address).
    The taint monitor decides the other two DEFINITE (it stores the pointers too)."""
    monkeypatch.setattr(verify, "certifiable", lambda f: f.thread is not None)
    out = _gather(tmp_path, body, holder_ty, holder)
    assert tiers(out, "oob-read") == [SUSPECT if holder_ty.endswith("uchar*") else DEFINITE]
    c = cert_of(out, "oob-read")
    verdict, why = check(bins, _set(c, ("finding", "tier"), DEFINITE), tmp_path)
    assert verdict == "verified" and "offset 256 of an allocation of 256 bytes (resource src)" in why, why


def test_stored_pointer_read_as_an_integer(bins, tmp_path):
    """A stored pointer read as an integer is the GPU address the host stored (0x100_0008_0000 >>
    32 = 256: thread 0 writes q[256]; the taint monitor reads it so too, the write stays
    DEFINITE), and a pointer into a buffer not made resident is not modelled."""
    out = _gather(tmp_path, "q[i + (i == 0u ? (p[0] >> 32) : 0ul)] = 1.0f;", "device const ulong*", "buffer")
    assert tiers(out, "oob-write") == [DEFINITE]
    c = cert_of(out, "oob-write")
    got = check(bins, c, tmp_path)
    assert got[0] == "verified" and "offset 1024 of an allocation of 64 bytes" in got[1], got
    c = cert_of(_gather(tmp_path, GATHER, "constant Ptrs&", "bytes"), "oob-read")
    rec = Path(c["recording"])
    rec.write_text(rec.read_text().replace('"resident": "use"', '"resident": "none"'))
    line = verify.dispatch_lines(rec, {(1, 0, 0)})[(1, 0, 0)]
    got = check(bins, _set(c, ("dispatch", "line"), line), tmp_path)
    assert got[0] == "cannot check" and "not made resident" in got[1], got


VALS = BufferBinding(1, 64, buffer_id="vals", alloc_length=64, data=struct.pack("<16f", 0, 100, *range(2, 16)),
                     data_valid=True, gpu_address=0x100000a0000)
Q = BufferBinding(2, 64, buffer_id="q", alloc_length=64, data=bytes(64), data_valid=True)
GA_PARAMS = "constant Ptrs& p [[buffer(0)]], device const float* v [[buffer(1)]], device float* q [[buffer(2)]]"


def test_raw_gpu_address_is_followed(bins, tmp_path):
    """A GPU address the host stored without a pointer fixup lies in the bound MTLBuffer whose
    record-time `gpu_address` range holds it: the replay reads v[1] = 100 through it, so thread
    0's write to q[100] is confirmed (it was "cannot check": the raw address was not followed);
    the Lean finder and the taint monitor follow it too (`Env.nonres`, `MonitorCheck.gaSubst`):
    the write stays DEFINITE."""
    out = launch(tmp_path, GA_PARAMS, "q[i] = v[i]; if (i == 0u) q[int(p.src[1])] = 1.0f;", [VALS, Q],
                 threads=16, bytes_args=[BytesBinding(0, struct.pack("<QQ", 0x100000a0000, 0))])
    assert tiers(out, "oob-write") == [DEFINITE]
    verdict, why = check(bins, cert_of(out, "oob-write"), tmp_path)
    assert verdict == "verified" and "offset 400 of an allocation of 64 bytes" in why, why


@pytest.mark.parametrize("va,verdict", [(0x100000a0000, "verified"), (0x100000b0000, "refuted"),
                                        (None, "cannot check")], ids=["bit-0", "bit-1", "no-address"])
def test_pointer_as_an_integer_is_its_gpu_address(bins, tmp_path, monkeypatch, va, verdict):
    """`ptrtoint` gives the GPU's address, from the recorded `gpu_address`: bit 16 picks q[16] or
    q[17]. The interpreter's address has bit 16 clear (its claim: q[16], SUSPECT), so the claim
    holds for the first address and is refuted for the second; without a recorded address the
    value is unknown."""
    monkeypatch.setattr(verify, "certifiable", lambda f: f.thread is not None)
    vals = copy.copy(VALS)
    vals.gpu_address = va
    out = launch(tmp_path, GA_PARAMS, "q[i] = v[i]; if (i == 0u) q[16 + (((ulong)v >> 16) & 1ul)] = 1.0f;",
                 [vals, Q], threads=16, bytes_args=[BytesBinding(0, bytes(16))])
    c = cert_of(out, "oob-write")
    assert c["finding"]["fact"]["offset"] == 64
    got = check(bins, _set(c, ("finding", "tier"), DEFINITE), tmp_path)
    assert got[0] == verdict, got


MEM = struct.pack("<64i", *range(64))
OUT = BufferBinding(0, 256, buffer_id="0xa", alloc_length=256, data=bytes(256), data_valid=True)


def test_one_buffer_in_two_address_spaces(bins, tmp_path):
    """Aliased views: x and y bind one MTLBuffer, as device and constant memory; thread 0's
    store through x is what every thread reads through y, so o[64 + l] is written out of
    bounds."""
    out = launch(tmp_path, "device int* o [[buffer(0)]], device int* x [[buffer(1)]], constant int* y [[buffer(2)]]",
                 "if (i == 0u) x[1] = 64; threadgroup_barrier(mem_flags::mem_device); o[y[1] + l] = 1;",
                 [OUT, BufferBinding(1, 256, buffer_id="0xb", alloc_length=256, data=MEM, data_valid=True),
                  BufferBinding(2, 256, buffer_id="0xb", alloc_length=256, data=MEM, data_valid=True)])
    verdict, why = check(bins, cert_of(out, "oob-write"), tmp_path)
    assert verdict == "verified", why
    assert tiers(out, "oob-write") == [DEFINITE]


def test_atomic_on_a_view_is_seen_in_another(bins, tmp_path, no_monitor):
    """c views bytes 64 to 127 of the MTLBuffer a views: 32 atomic adds to c[0] make a[16] 48, so
    threads 16 and on write o[a[16] + l] out of bounds."""
    out = launch(tmp_path, "device int* o [[buffer(0)]], device const int* a [[buffer(1)]], device int* c [[buffer(2)]]",
                 "atomic_fetch_add_explicit((device atomic_int*)&c[0], 1, memory_order_relaxed); "
                 "threadgroup_barrier(mem_flags::mem_device); o[a[16] + l] = 1;",
                 [OUT, BufferBinding(1, 256, buffer_id="0xb", alloc_length=256, data=MEM, data_valid=True,
                                     logical_length=128),
                  BufferBinding(2, 192, offset=64, buffer_id="0xb", alloc_length=256, data=MEM[64:],
                                data_valid=True, logical_length=64)])
    verdict, why = check(bins, cert_of(out, "oob-write"), tmp_path)
    assert verdict == "verified" and "thread [16, 0, 0]" in why, why


def test_race_through_two_views_is_confirmed(bins, tmp_path):
    """y views the MTLBuffer x views from byte 128 on: threads 0 to 31 write x[32], threads 32 to 63
    write y[0], the same bytes (two SIMD groups, no barrier between): the race (torch208128's
    shape) is confirmed at the bytes of the MTLBuffer."""
    out = launch(tmp_path, "device int* o [[buffer(0)]], device int* x [[buffer(1)]], device int* y [[buffer(2)]]",
                 "if (l < 32u) x[32] = int(l); else y[0] = int(l); threadgroup_barrier(mem_flags::mem_device); o[l] = x[32];",
                 [OUT, BufferBinding(1, 256, buffer_id="0xb", alloc_length=512, data=MEM, data_valid=True,
                                     logical_length=256),
                  BufferBinding(2, 256, offset=128, buffer_id="0xb", alloc_length=512, data=MEM[32:] + bytes(128),
                                data_valid=True, logical_length=256)], threads=64)
    (c,) = [c for f, c in out.certificates if f.kind == "race"]
    verdict, why = check(bins, c, tmp_path)
    assert verdict == "verified" and "thread 32 of threadgroup 0 writes" in why, why


def test_kernel_renamed_by_the_target_driver(bins, tmp_path):
    """targets.driver.uniquify_kernel_names renames kernels that share a name in memory: the
    certificate names the launch as recorded and the AIR's name (`renamed_to`); Lean and the
    Python re-check both replay it."""
    from airlean.targets.driver import uniquify_kernel_names
    rec = tmp_path / "two.jsonl"
    lines = []
    for seq, extra in enumerate(("", "// another graph\n")):
        d = Dispatch(kernel="k", library_kind="source", source=H + extra + f"kernel void k({ARGS}) {{ o[i] = a[i] + 1; }}",
                     dispatch_kind="threads", grid=(64, 1, 1), threads_per_threadgroup=(32, 1, 1), pid=1, seq=seq,
                     buffers=[BufferBinding(0, 128, buffer_id="0xa", alloc_length=128, data=bytes(128), data_valid=True),
                              BufferBinding(1, 256, buffer_id="0xb", alloc_length=256, data=bytes(256),
                                            data_valid=True)])
        lines.append(d.to_json())
    rec.write_text("\n".join(lines) + "\n")
    ds = load_jsonl(str(rec))
    assert uniquify_kernel_names(ds) == 2
    out = analyze_dispatches(ds, gpu=False, workers=1, rec=str(rec), witness=True)
    c = out.certificates[0][1]
    assert c["dispatch"]["kernel"] == "k" and c["dispatch"]["renamed_to"].startswith("k__")
    verdict, why = check(bins, c, tmp_path)
    assert verdict == "verified", why
    from verify_ref import verify as py_verify
    assert py_verify(c, gpu=False)[0] == verify.VERIFIED
    bad = _set(c, ("dispatch", "renamed_to"), "k__zzzzzzzzzz")
    assert check(bins, bad, tmp_path)[0] == "cannot check"


def check(bins: Path, cert: dict, tmp: Path, math=None, rcp=None) -> tuple:
    p = tmp / "cert.json"
    p.write_text(json.dumps(cert))
    r = subprocess.run([str(bins / "airlean-check"), str(p),
                        *(["--math", str(math)] if math else []),
                        *(["--rcp", str(rcp)] if rcp else [])],
                       capture_output=True, text=True, timeout=300)
    verdict, _, why = r.stdout.strip().partition(": ")
    assert r.returncode == {"verified": 0, "refuted": 1, "cannot check": 3}[verdict], r.stdout + r.stderr
    return verdict, why


def cert_of(out, kind: str) -> dict:
    (c,) = [c for f, c in out.certificates if f.kind == kind]
    return c


def tiers(out, kind: str) -> list:
    """The analysis's tiers of the certified findings of `kind` (after Lean's monitor and replay)."""
    return [f.tier for f, _ in out.certificates if f.kind == kind]


@pytest.mark.parametrize("name", list(KERNELS))
def test_planted_fault_is_confirmed(bins, tmp_path, name):
    cert = cert_of(analyse(tmp_path, name), KERNELS[name][2])
    verdict, why = check(bins, cert, tmp_path)
    assert verdict == "verified" and why.startswith("replay: thread"), why
    if name == "after":
        assert "after 1 faults gone past" in why
    if name == "tgneg":
        assert "at offset -4 of an allocation of 128 bytes (threadgroup" in why


def test_fault_after_faults_gone_past_is_confirmed(bins, tmp_path):
    """The replay goes past a fault as the interpreter does (an out-of-bounds store is dropped, a
    load gives a value nobody may use): the out-of-bounds read after the barrier comes after
    the out-of-bounds writes of threads 16 to 31."""
    verdict, why = check(bins, cert_of(analyse(tmp_path, "tg"), "oob-read"), tmp_path)
    assert verdict == "verified" and "faults gone past as the interpreter does" in why, why


def test_inexact_bytes_are_replayed_under_every_fill(bins, tmp_path):
    """Bytes the recording does not know exactly are one more unknown: the replay confirms a fault
    that does not depend on them under the zero, ones and max fills."""
    cert = cert_of(analyse(tmp_path, "oob-write", valid=False), "oob-write")
    assert cert["witness"]["fill"] == ["zero", "ones", "max"]
    verdict, why = check(bins, cert, tmp_path)
    assert verdict == "verified" and "the same under the fills [zero, ones, max]" in why, why


def test_fault_on_unknown_bytes_is_refuted_under_another_fill(bins, tmp_path, monkeypatch):
    """A division by a divisor read from bytes the recording does not know (the interpreter's
    SUSPECT): its certificate is refuted under the ones fill, so a DEFINITE resting on unknown
    bytes would be caught."""
    monkeypatch.setattr(verify, "certifiable", lambda f: f.thread is not None)
    out = analyse(tmp_path, "div", valid=False)
    f, c = [(f, c) for f, c in out.certificates if f.kind == "div-by-zero"][0]
    assert f.tier == SUSPECT
    verdict, why = check(bins, _set(c, ("finding", "tier"), DEFINITE), tmp_path)
    assert verdict == "refuted" and "(ones fill)" in why, why


@pytest.mark.parametrize("name", list(TAINTED))
def test_fault_on_a_faults_result_is_never_confirmed(bins, tmp_path, monkeypatch, name):
    """The result of a fault the replay goes past is poison: a fault resting on it, through a
    register or through threadgroup memory (which keeps it in byte states), is not confirmed
    even when its certificate says DEFINITE."""
    monkeypatch.setattr(verify, "certifiable", lambda f: f.thread is not None)
    *_, kind, why = TAINTED[name]
    out = analyse(tmp_path, name)
    (f, c), = [(f, c) for f, c in out.certificates if f.kind == kind]
    if name in ("use", "device"):
        # thread 0's read is DEFINITE; claim its store to o[64] (the line the threads race on)
        store = max(g.line for g in [*out.findings, *out.dismissed] if g.kind == "race")
        c = _set(_set(c, ("finding", "kind"), "oob-write"), ("finding", "line"), store)
        c["finding"]["fact"].update(alloc="buffer(0) 'o'")
    else:
        assert f.tier == SUSPECT
    got = check(bins, _set(c, ("finding", "tier"), DEFINITE), tmp_path)
    assert got[0] == "cannot check" and why in got[1], got


def _set(cert, path, value):
    c = copy.deepcopy(cert)
    *keys, last = path
    x = c
    for k in keys:
        x = x[k]
    x[last] = value
    return c


def planted(tmp: Path, body: str, a: list, edit=None, grid: int = 64, tpt: int = 32) -> list:
    """(finding, certificate) of each stage-B finding with a witness thread of a planted kernel (o
    and a of 64 ints each; `grid` threads in threadgroups of `tpt`), its AIR changed by `edit`
    (text to text) first if given; a grid past 64 threads runs every threadgroup."""
    from golden_cases import _OneLL
    from sem_ref import SemOptions

    from airlean.engine.pipeline import analyze_dispatch, ll_for_dispatch
    src = H + (f"kernel void k({ARGS}{body}" if body.startswith(",") else f"kernel void k({ARGS}) {{ {body} }}")
    rec = tmp / "p.jsonl"
    rec.write_text(Dispatch(
        kernel="k", library_kind="source", source=src, dispatch_kind="threads", grid=(grid, 1, 1),
        threads_per_threadgroup=(tpt, 1, 1), pid=1, seq=0,
        compile_options={"fastMathEnabled": False},
        buffers=[BufferBinding(0, 256, buffer_id="0xa", alloc_length=256, data=bytes(256), data_valid=True),
                 BufferBinding(1, 256, buffer_id="0xb", alloc_length=256, data=struct.pack("<64i", *a),
                               data_valid=True)]).to_json() + "\n")
    (d,) = load_jsonl(str(rec))
    ll, why = ll_for_dispatch(d, None)
    assert ll is not None, why
    if edit is not None:
        (tmp / "edited.ll").write_text(edit(Path(ll).read_text()))
        ll = tmp / "edited.ll"
    rep = analyze_dispatch(d, _OneLL(ll), prefer_index=True, tg_sample="auto" if grid <= 64 else "all",
                           options=SemOptions(time_limit=60))
    line = verify.dispatch_lines(rec, {d.key()})[d.key()]
    return [(f, verify.certificate(f, d, d, rep.ll, rec, line)) for f in rep.findings if f.thread is not None]


def freeze_loads(text: str) -> str:
    """Every `%N = load i32` of device memory followed by a `freeze` of it, as the compiler emits
    one (`%N` is then the frozen value)."""
    return re.sub(r"^  (%\d+) = (load i32, i32 addrspace\(1\)\*.*)$", r"  \1.l = \2\n  \1 = freeze i32 \1.l",
                  text, flags=re.M)


def _one(found: list, kind: str) -> tuple:
    (fc,) = [(f, c) for f, c in found if f.kind == kind]
    return fc


def test_fault_past_a_frozen_fault_result_is_confirmed(bins, tmp_path):
    """Thread 0 reads out of bounds and stores the frozen result; thread 1's out-of-bounds write
    does not depend on it: the frozen value is unknown (poison) in the replay, not a choice."""
    found = planted(tmp_path, "int v = a[i + 64 * (i == 0u)]; o[i] = v + 1; o[i + 64 * (i == 1u)] = 7;",
                    64 * [1], freeze_loads)
    f, c = _one(found, "oob-write")
    assert f.tier == DEFINITE and "freeze" in (tmp_path / "edited.ll").read_text()
    verdict, why = check(bins, c, tmp_path)
    assert verdict == "verified" and "faults gone past" in why, why


def test_fault_on_a_frozen_fault_result_is_never_confirmed(bins, tmp_path):
    """Thread 0's store address is the frozen result of its out-of-bounds read: whatever the
    certificate says, the replay does not confirm it."""
    found = planted(tmp_path, "int v = a[i + 64 * (i == 0u)]; o[v + 64] = 1;", 64 * [-64], freeze_loads)
    _, c = _one(found, "oob-read")
    store = max(int(n) for n, t in enumerate((tmp_path / "edited.ll").read_text().splitlines(), 1)
                if t.startswith("  store i32 1"))
    c = _set(_set(_set(c, ("finding", "kind"), "oob-write"), ("finding", "line"), store), ("finding", "tier"), DEFINITE)
    c["finding"]["fact"].update(alloc="buffer(0) 'o'")
    verdict, why = check(bins, c, tmp_path)
    assert verdict == "cannot check", why


@pytest.mark.parametrize("body,a,verdict", [
    # the stored value is approximate, the address exact
    ("o[i + 64 * (i == 1u)] = int(cos(float(a[i])));", 64 * [1], "verified"),
    # the address is approximate (the interpreter's SUSPECT, claimed DEFINITE here)
    ("o[int(cos(float(a[i]))) + 63] = 1;", 64 * [0], "cannot check"),
], ids=["value", "address"])
def test_approximate_values_are_unknown(bins, tmp_path, body, a, verdict):
    """An approximate result (fast-math cos) is unknown (poison) in the replay: a fault that does
    not depend on it is confirmed, one whose address does is not."""
    f, c = _one(planted(tmp_path, body, a), "oob-write")
    assert (f.tier == DEFINITE) == (verdict == "verified")
    got = check(bins, _set(c, ("finding", "tier"), DEFINITE), tmp_path)
    assert got[0] == verdict, got


def test_threads_returned_before_a_barrier(bins, tmp_path):
    """Threads that returned do not block a barrier (docs/apple-gpu.md 1.4): the barrier fires
    for the others and the out-of-bounds read after it is confirmed."""
    body = (", uint l [[thread_position_in_threadgroup]]) { threadgroup int t[16]; if (l >= 16u) return; "
            "t[l] = a[i]; threadgroup_barrier(mem_flags::mem_threadgroup); o[i] = t[(l + 1) % 32]; }")
    f, c = _one(planted(tmp_path, body, 64 * [1]), "oob-read")
    verdict, why = check(bins, c, tmp_path)
    assert f.tier == DEFINITE and verdict == "verified", why


WILD = "int j = a[i] + 2147483647; o[j] = 1; "     # thread 0 (a[0] = 5) stores through a poison address


def test_fault_after_a_store_through_a_poison_address(bins, tmp_path):
    """Thread 0 stores through a poison address, which the interpreter goes past: the replay runs
    again with every load unknown. Thread 1's out-of-bounds write at the next line does not read
    memory and is confirmed; its write at the same line reads a[1], which that store may have
    written (a read-only buffer too, docs/apple-gpu.md 3.1), and is not."""
    found = [(f, c) for f, c in planted(tmp_path, WILD + "o[i + 64 * (i == 1u)] = 7;", [5] + 63 * [0])
             if f.kind == "oob-write"]
    (f, c), (g, d) = sorted(found, key=lambda fc: fc[0].line)
    assert f.tier == g.tier == DEFINITE
    verdict, why = check(bins, d, tmp_path)
    assert verdict == "verified" and "faults gone past" in why, why
    verdict, why = check(bins, c, tmp_path)
    assert verdict == "cannot check" and "every load unknown" in why, why


def test_fault_on_memory_a_wild_store_may_have_written_is_never_confirmed(bins, tmp_path):
    """After thread 0's store through a poison address, o may hold anything: a write whose address
    is read from o is not confirmed (the interpreter's SUSPECT, claimed DEFINITE here)."""
    found = planted(tmp_path, WILD + "threadgroup_barrier(mem_flags::mem_device); o[o[i] + 64] = 1;", [5] + 63 * [0])
    (f, c), = [(f, c) for f, c in found if f.kind == "oob-write" and f.tier == SUSPECT]
    got = check(bins, _set(c, ("finding", "tier"), DEFINITE), tmp_path)
    assert got[0] == "cannot check" and "past faults whose results" in got[1], got


@pytest.mark.parametrize("body,a,verdict", [
    # half x / c with a constant c whose reciprocal is inexact (docs/apple-gpu.md 4.1)
    ("o[int(half(a[i]) / 3.0h) + 63] = 1;", 64 * [3], "cannot check"),
    # udiv / urem of a computed dividend in [2^32 - 128, 2^32) (4.10), and one outside it
    ("o[(0xFFFFFFFFu - uint(a[i])) % 3u + 64u] = 1;", 64 * [0], "cannot check"),
    ("o[(100u - uint(a[i])) % 3u + 63u] = 1;", 64 * [0], "verified"),
    # mad_sat with a computed zero multiplicand (4.15)
    ("o[madsat(a[i] - 1, a[i], 64)] = 1;", 64 * [1], "cannot check"),
    # popcount of a computed all-ones value (4.12)
    ("o[popcount(a[i] - 1) + 32] = 1;", 64 * [0], "cannot check"),
    # an fp32 product of a denormal and a value the back end folds: not flushed on the GPU (4.11)
    ("o[int(as_type<float>(a[i]) * fabs(floor(1.0f)) * 1e38f * 1e8f) + 64] = 1;", 64 * [0x100000], "cannot check"),
    # the bits of an arithmetic NaN (fp.arith_nan): the compiler keeps a folded NaN's payload
    ("o[(as_type<uint>(as_type<float>(a[i]) * 2.0f) >> 25) + 1] = 1;", 64 * [0x7FC00000], "cannot check"),
], ids=["half-div", "udiv", "udiv-exact", "mad-sat", "popcount", "denormal", "nan-bits"])
def test_context_dependent_approximations_are_unknown(bins, tmp_path, body, a, verdict):
    """What the interpreter makes approximate from an operand's origin or value
    (Sem/ApproxRules.lean, the replay's `approxOps`) is unknown in the replay: an address resting
    on it is never confirmed (the interpreter's SUSPECT, claimed DEFINITE here); the same
    construct with an exact value is."""
    f, c = max(((f, c) for f, c in planted(tmp_path, body, a) if f.kind == "oob-write"), key=lambda fc: fc[0].line)
    assert (f.tier == DEFINITE) == (verdict == "verified")
    got = check(bins, _set(c, ("finding", "tier"), DEFINITE), tmp_path)
    assert got[0] == verdict, got


DROP = "if (i == 0u) o[64] = 5; "      # thread 0 stores out of bounds: the store is dropped


@pytest.mark.parametrize("body,verdict", [
    # the address does not rest on memory
    (DROP + "o[i + 64 * (i == 1u)] = 7;", "verified"),
    # the address is read from a, which the dropped store may have written (3.1: a neighbour)
    (DROP + "o[a[i] + 64 * (i == 1u)] = 7;", "cannot check"),
    # ... also when the read comes before the dropped store in the replay's order
    ("int v = a[i]; threadgroup_barrier(mem_flags::mem_device); " + DROP + "o[v + 64 * (i == 1u)] = 7;",
     "cannot check"),
    # ... and when it is read from thread-private memory
    ("int t[4]; for (int k = 0; k < 4; k++) t[k] = a[k]; t[i & 3] = 2; " + DROP +
     "o[t[(i + 1) & 3] + 64 * (i == 1u)] = 7;", "cannot check"),
], ids=["no-memory", "read-only-buffer", "read-before", "private"])
def test_fault_after_a_dropped_store(bins, tmp_path, body, verdict):
    """After a store the replay drops (out of bounds, here thread 0's), every load may read what
    that store wrote on the GPU (docs/apple-gpu.md 3.1): a later fault is confirmed only if it
    rests on no value read from memory. The dropped store itself, the first, is confirmed."""
    found = [(f, c) for f, c in planted(tmp_path, body, 64 * [1]) if f.kind == "oob-write"]
    first, last = min(found, key=lambda fc: fc[0].line), max(found, key=lambda fc: fc[0].line)
    assert first[0].line < last[0].line and first[0].tier == last[0].tier == DEFINITE
    assert check(bins, first[1], tmp_path)[0] == "verified"
    verdict_, why = check(bins, last[1], tmp_path)
    assert verdict_ == verdict, why
    if verdict == "cannot check":
        assert why.startswith("replay: with every load unknown after a store the replay drops"), why


UNDEF = "int t[4]; t[a[i] & 3] = 1; o[i] = t[a[i + 1] & 3]; "     # o[i] = an uninitialised private read
ATOMIC = "atomic_fetch_add_explicit((device atomic_int*)&o[i + 64 * (i == 0u)], 1, memory_order_relaxed)"


@pytest.mark.parametrize("body,a,claim", [
    # undef stored to device memory, then a write that does not depend on it
    (UNDEF + "o[i + 64 * (i == 1u)] = 1;", [0, 1] + 62 * [0], DEFINITE),
    # thread 0's atomic out of bounds, then thread 1's write
    (ATOMIC + "; o[i + 64 * (i == 1u)] = 2;", 64 * [0], DEFINITE),
    # the address is the undef read back (the interpreter's SUSPECT)
    (UNDEF + "threadgroup_barrier(mem_flags::mem_device); o[o[i] + 64] = 1;", [0, 1] * 32, SUSPECT),
    # the address is the result of the atomic out of bounds (the interpreter's SUSPECT)
    ("int r = " + ATOMIC + "; o[r + 64] = 1;", 64 * [0], SUSPECT),
], ids=["undef-stored", "after-atomic", "undef-address", "atomic-result-address"])
def test_undef_in_memory_and_atomics_out_of_bounds(bins, tmp_path, body, a, claim):
    """Undef stored to device memory is poison there (an unknown value), and an atomic out of
    bounds is gone past with a poison result, as the interpreter goes past it: a later fault that
    does not depend on either is confirmed, one whose address does never is."""
    found = [(f, c) for f, c in planted(tmp_path, body, a) if f.kind == "oob-write" and f.tier == claim]
    f, c = max(found, key=lambda fc: fc[0].line)
    verdict, why = check(bins, _set(c, ("finding", "tier"), DEFINITE), tmp_path)
    assert verdict == ("verified" if claim == DEFINITE else "cannot check"), why


def _spin(release: str, idx: str) -> str:
    """Threadgroup `release` sets a flag in o[0]; the other one spins on it, then writes o[idx]."""
    return (", uint g [[threadgroup_position_in_grid]]) { device atomic_int* f = (device atomic_int*)&o[0]; "
            f"if (g == {release}) {{ if (i % 32u == 0u) atomic_store_explicit(f, 1, memory_order_relaxed); return; }} "
            f"while (atomic_load_explicit(f, memory_order_relaxed) == 0) {{}} o[{idx}] = 2; }}")


@pytest.mark.parametrize("release,idx,verdict", [
    ("0u", "i + 1", "verified"),        # threadgroup 1 waits for threadgroup 0: run first, released
    ("1u", "i + 33", "cannot check"),   # threadgroup 0 waits for one launched after it
], ids=["earlier", "later"])
def test_spin_wait_on_another_threadgroup(bins, tmp_path, release, idx, verdict):
    """The witness threadgroup parks on a flag only another threadgroup sets: the replay runs the
    threadgroups launched before it, then lets it go on (forward progress of resident
    threadgroups, A-OBE); the out-of-bounds write after the wait is confirmed, and the taint
    monitor, which computes the atomics in the interpreter's order, decides it DEFINITE. A flag
    only a later threadgroup sets has no forward-progress guarantee: cannot check (and the
    monitor's run spins to its step budget: SUSPECT)."""
    (f, c), = [(f, c) for f, c in planted(tmp_path, _spin(release, idx), 64 * [0]) if f.kind == "oob-write"]
    assert f.tier == (DEFINITE if verdict == "verified" else SUSPECT), f.details
    assert f.thread[0] == ((1, 0, 0) if release == "0u" else (0, 0, 0))
    got, why = check(bins, _set(c, ("finding", "tier"), DEFINITE), tmp_path)
    assert got == verdict, why
    if verdict == "cannot check":
        assert "launched before it" in why, why


def _spin_one(release: int, wait: int) -> str:
    """Threadgroup `release` sets a flag in o[0]; threadgroup `wait` alone spins on it, then its
    thread 0 writes o[64]; the others return."""
    return (", uint g [[threadgroup_position_in_grid]]) { device atomic_int* f = (device atomic_int*)&o[0]; "
            f"if (g == {release}u && i % 32u == 0u) atomic_store_explicit(f, 1, memory_order_relaxed); "
            f"if (g == {wait}u) {{ while (atomic_load_explicit(f, memory_order_relaxed) == 0) {{}} "
            "if (i % 32u == 0u) o[64] = 2; } }")


@pytest.mark.parametrize("release,verdict", [(0, "verified"), (80, "verified"), (101, "cannot check")],
                         ids=["first", "past-64", "later"])
def test_spin_wait_past_the_first_64_threadgroups(bins, tmp_path, release, verdict, no_monitor):
    """Threadgroup 100 waits for a flag: the replay runs every threadgroup launched before it to
    its end first (an execution for every occupancy; running only some of them is not one when
    few threadgroups fit at once), so a release by threadgroup 0 or 80 is followed; a later one
    has no forward-progress guarantee."""
    (f, c), = [(f, c) for f, c in planted(tmp_path, _spin_one(release, 100), 64 * [0], grid=102 * 32)
               if f.kind == "oob-write"]
    assert f.tier == DEFINITE and f.thread[0] == (100, 0, 0)
    got, why = check(bins, c, tmp_path)
    assert got == verdict, why


REC = """define i32 @_Z1fPU9MTLdeviceKij(i32 addrspace(1)* nocapture noundef readonly %0, i32 noundef %1) {{
  %3 = add i32 %1, {depth}
  %4 = call i32 @rec(i32 %3)
  ret i32 %4
}}

define i32 @rec(i32 %0) {{
  %2 = icmp eq i32 %0, 0
  br i1 %2, label %6, label %3
3:
  %4 = add i32 %0, -1
  %5 = call i32 @rec(i32 %4)
  ret i32 %5
6:
  ret i32 64
}}
"""


@pytest.mark.parametrize("depth,verdict", [(200, "verified"), (300, "cannot check")])
def test_recursion_past_the_call_depth_limit(bins, tmp_path, monkeypatch, depth, verdict):
    """A function made recursive in the AIR (Metal has no recursion) returns 64 after `depth + i`
    calls: within the replay's 256 frames the write to o[64] is confirmed, past them it is an
    explicit "cannot check (limit)", not a crash. Stage B's finder stops at the same depth (the
    launch is not analysed), so the interpreter, the finder's reference, finds the write here."""
    from sem_ref import run_dispatch_ll
    monkeypatch.setattr("airlean.lean.stageb.run_dispatch", run_dispatch_ll)
    monkeypatch.setitem(globals(), "H", H + "__attribute__((noinline)) int f(device const int* a, "
                        "uint i) { return a[i]; }\n")
    found = planted(tmp_path, "o[f(a, i)] = 1;", 64 * [1],
                    edit=lambda t: re.sub(r"define i32 @_Z1f.*?\n}\n", lambda _: REC.format(depth=depth), t,
                                          count=1, flags=re.S))
    f, c = _one(found, "oob-write")
    got = check(bins, _set(c, ("finding", "tier"), DEFINITE), tmp_path)
    assert got[0] == verdict, got
    assert verdict == "verified" or got[1] == "replay: limit: call depth above 256 at line 18"


def test_step_limit(bins, tmp_path):
    """Thread 0 loops 240000 times, past the 2000000 steps the replay (as the interpreter) runs a
    thread for: an explicit "cannot check (limit)"."""
    body = ("int s = 0; int n = i == 0u ? a[0] : 0; for (int k = 0; k < n; k++) s += a[(k * 7) & 63]; "
            "if (i == 0u) o[64 + (s & 1)] = s;")
    f, c = _one(planted(tmp_path, body, [240000] + 63 * [2]), "oob-write")
    assert f.tier == SUSPECT
    got = check(bins, _set(c, ("finding", "tier"), DEFINITE), tmp_path)
    assert got == ("cannot check", "replay: limit: a thread ran out of its 2000000 steps"), got


MMA = ("simdgroup_float8x8 x; simdgroup_load(x, (device const float*)a, 8); "
       "simdgroup_float8x8 z = simdgroup_float8x8(0); simdgroup_multiply_accumulate(z, x, x, z); ")


@pytest.mark.parametrize("measured", [False, True])
@pytest.mark.parametrize("body,verdict", [
    # the product is stored to device memory, then a write whose address does not depend on it
    (MMA + "simdgroup_store(z, (device float*)o, 8); o[i + 1] = 1;", "verified"),
    # the address is an element of the product (read back from threadgroup memory)
    (MMA + "threadgroup float t[64]; simdgroup_store(z, t, 8); "
     "threadgroup_barrier(mem_flags::mem_threadgroup); o[int(t[i % 64u]) + 64] = 1;", "cannot check"),
], ids=["shape-only", "value-address"])
def test_simdgroup_matrix_values(bins, tmp_path, monkeypatch, body, verdict, measured):
    """Without the GPU's measurements (`--math`) the replay takes a `simdgroup_matrix` product as
    unknown: a fault whose address and condition do not rest on it is confirmed, one whose
    address is a product element never is. With them (the GPU's fma chain, MEASURED on M4 Pro,
    docs/apple-gpu.md 4.17) both are. The taint monitor decides alike (`monitorcheck --math`):
    the analysis keeps the second DEFINITE only with the measurements."""
    from test_lean_mathtab import synthetic

    from airlean.gpu import mathtab
    math = tmp_path / "tab.bin"
    math.write_bytes(synthetic())
    monkeypatch.setattr(mathtab, "table_file", lambda measure_missing=True: math if measured else None)
    found = [(f, c) for f, c in planted(tmp_path, body, 64 * [0]) if f.kind == "oob-write"]
    f, c = max(found, key=lambda fc: fc[0].line)
    assert f.tier == (DEFINITE if measured or verdict == "verified" else SUSPECT), f.details
    c = _set(c, ("finding", "tier"), DEFINITE)
    got, why = check(bins, c, tmp_path, math if measured else None)
    assert got == ("verified" if measured else verdict), why


def test_simdgroup_matrix_non_mma_exact_without_math(bins, tmp_path, monkeypatch):
    """F9: Without `--math`, non-MMA `simdgroup_matrix` ops (`load`, `store`, `init_filled`,
    transposed non-zero origin) are bit-exact and replay to `verified` instead of being tainted
    approximate."""
    from airlean.gpu import mathtab
    monkeypatch.setattr(mathtab, "table_file", lambda measure_missing=True: None)
    # Load from buffer(1) with transposed non-zero origin (1, 1) and epr=4 (max index 8*4+8=40 < 64),
    # store to TG, and use the exact loaded value to index an OOB write (without any MMA).
    body = (
        "simdgroup_float8x8 x; "
        "simdgroup_load(x, (device const float*)a, 4, ulong2(1, 1), true); "
        "threadgroup float t[64]; "
        "simdgroup_store(x, t, 8); "
        "threadgroup_barrier(mem_flags::mem_threadgroup); "
        "o[int(t[0]) + 64] = 1;"
    )
    found = [(f, c) for f, c in planted(tmp_path, body, 64 * [0]) if f.kind == "oob-write"]
    f, c = max(found, key=lambda fc: fc[0].line)
    assert f.tier == DEFINITE, f.details
    got, why = check(bins, c, tmp_path, None)
    assert got == "verified", why


@pytest.mark.gpu
@pytest.mark.toolchain
@pytest.mark.parametrize("body,a,claim", [
    # exp2 near an integer boundary (log2(3) ~= 1.5849625: SpecUlp interval straddles 3.0, so the
    # GPU table is required to pin int(exp2(...))), and half exp: the tables decide them
    ("o[int(exp2(float(a[i]) + 1.5849625f)) + 63] = 1;", 64 * [0], DEFINITE),
    ("o[int(exp(((device const half*)a)[i])) + 63] = 1;", 64 * [0], DEFINITE),
    # a use the back end may rewrite with the call (b / sqrt(a) is b * rsqrt(a)): unknown
    ("o[int(1.0f / exp2(float(a[i]))) + 63] = 1;", 64 * [0], SUSPECT),
], ids=["exp2", "half-exp", "exp2-divided"])
def test_measured_math_tables(bins, tmp_path, body, a, claim):
    """With the GPU's math tables (`--math`, airlean/gpu/mathtab.py) the replay computes the
    tabled functions where the interpreter does: an address resting on exp2 of a computed value
    is confirmed; without the tables, or in a context the back end may rewrite, it never is."""
    from airlean.gpu import mathtab
    math = mathtab.table_file()
    if math is None:
        pytest.skip("no math tables of this GPU")
    f, c = max(((f, c) for f, c in planted(tmp_path, body, a) if f.kind == "oob-write"),
               key=lambda fc: fc[0].line)
    assert f.tier == claim
    c = _set(c, ("finding", "tier"), DEFINITE)
    assert check(bins, c, tmp_path)[0] == "cannot check"
    got = check(bins, c, tmp_path, math)
    assert got[0] == ("verified" if claim == DEFINITE else "cannot check"), got


def test_simdgroup_matrix_races_are_decided(bins, tmp_path):
    """pytorch/pytorch#207900: the missing barriers around `simdgroup_matrix` stores to
    threadgroup memory; the products are unknown values, the races do not rest on them."""
    rec, ll = tmp_path / "r.jsonl", tmp_path / "buggy.ll"
    rec.write_bytes(gzip.decompress((FX / "torch207900_int8pack_race.dispatch.jsonl.gz").read_bytes()))
    ll.write_bytes(gzip.decompress((FX / "torch207900_int8pack_race.buggy.ll.gz").read_bytes()))
    got = replay_all(bins, tmp_path, rec, ll, [(0, 0, 0)])
    assert len(got) == 4 and all(k == "race" and v == "verified" for k, v, _ in got), got


STALE = (H + "kernel void k(device int* o [[buffer(0)]], device const int* a [[buffer(1)]], "
         "device const int* w [[buffer(2)]], uint i [[thread_position_in_grid]]) { o[i] = w[a[i]] + 1; }")


def _stale(tmp: Path, a: list, out_extent=(0, 128)):
    """o[i] = w[a[i]] + 1 for 32 threads: w's MTLBuffer holds 64 ints, the input tensor its first
    32 (the rest is the allocator's slack, here 7s); o and a hold a tensor each."""
    rec = tmp / "stale.jsonl"
    w = struct.pack("<64i", *(list(range(32)) + 32 * [7]))
    rec.write_text(Dispatch(
        kernel="k", library_kind="source", source=STALE, dispatch_kind="threads", grid=(32, 1, 1),
        threads_per_threadgroup=(32, 1, 1), pid=1, seq=0,
        buffers=[BufferBinding(0, 256, buffer_id="0xa", alloc_length=256, data=bytes(256), data_valid=True,
                               extent=list(out_extent), extent_src="torch-output"),
                 BufferBinding(1, 256, buffer_id="0xb", alloc_length=256, data=struct.pack("<64i", *a),
                               data_valid=True, extent=[0, 128], extent_src="torch-input"),
                 BufferBinding(2, 256, buffer_id="0xc", alloc_length=256, data=w, data_valid=True,
                               extent=[0, 128], extent_src="torch-input")]).to_json() + "\n")
    out = analyze_dispatches(load_jsonl(str(rec)), gpu=False, workers=1, rec=str(rec), witness=True)
    return [(f, c) for f, c in out.certificates if (f.details or {}).get("rule") == "stale-tensor-use"]


def test_stale_tensor_use(bins, tmp_path):
    """Thread 5 reads w[40], past the input tensor's storage inside its MTLBuffer, and stores the
    value into o (K1, embedding_bag): confirmed, the tensor storage the threadgroup leaves
    differs with what the slack holds. At another line (the read of a, inside its tensor) the
    claim is refuted; with the certificate's extents changed it is not checked."""
    a = list(range(32)) + 32 * [0]
    a[5] = 40
    (f, c), = _stale(tmp_path, a)
    assert f.kind == "oob-tensor" and f.tier == DEFINITE
    verdict, why = check(bins, c, tmp_path)
    assert verdict == "verified" and "all zero bits and all one bits" in why, why
    # the AIR line of the load of a: the line before the load of w in the same statement
    ll = c["finding"]["line"]
    got = [check(bins, _set(c, ("finding", "line"), ln), tmp_path) for ln in range(ll - 3, ll)]
    assert any(v == "refuted" and "read only the bound tensors' storage" in w for v, w in got), got
    assert all(v != "verified" for v, _ in got), got
    tampered = copy.deepcopy(c)
    tampered["inputs"][2]["extent"] = [0, 256]
    verdict, why = check(bins, tampered, tmp_path)
    assert verdict == "cannot check" and "tensor extent differs" in why, why


def test_stale_value_that_lands_outside_every_tensor_is_not_confirmed(bins, tmp_path):
    """The claim of a recording whose tensor o holds its first 4 ints only: what thread 5 stores
    lands outside every tensor's storage (the interpreter does not report it)."""
    a = list(range(32)) + 32 * [0]
    a[5] = 40
    (_, c), = _stale(tmp_path, a)
    assert _stale(tmp_path, a, out_extent=(0, 16)) == []     # rewrites the recording
    c["inputs"][0]["extent"] = [0, 16]
    c["dispatch"]["line"]["sha256"] = verify._sha((tmp_path / "stale.jsonl").read_bytes().rstrip(b"\n"))
    verdict, why = check(bins, c, tmp_path)
    assert verdict == "cannot check" and "is the same whatever the slack" in why, why


@pytest.mark.parametrize("path,value,verdict,why", [
    (("finding", "thread"), [[0, 0, 0], [5, 0, 0]], "refuted", "without the claimed fault"),  # in bounds
    (("witness", "threadgroups"), [[0, 0, 0]], "cannot check", "malformed"),          # not the thread's
    (("finding", "kind"), "oob-read", "refuted", "not a read"),
    (("finding", "fact", "offset"), 132, "refuted", "not a write of 4 bytes at offset 132"),
    (("finding", "fact", "alloc"), "buffer(1) 'a'", "refuted", "buffer(1)"),
    (("finding", "fact", "rule"), "dead-object", "refuted", "dead allocation"),
    (("finding", "fact", "rule"), "race", "cannot check", "does not replay"),
    (("finding", "line"), 12, "refuted", "without the claimed fault (after 32 faults"),
    (("witness", "fill"), "twos", "cannot check", "fill of the generated bytes"),
    (("witness", "fill"), [], "cannot check", "fill of the generated bytes"),
])
def test_tampered_witness_is_never_confirmed(bins, tmp_path, path, value, verdict, why):
    cert = cert_of(analyse(tmp_path, "oob-write"), "oob-write")
    assert cert["finding"]["thread"] == [[1, 0, 0], [0, 0, 0]] and cert["finding"]["line"] == 13
    c = _set(cert, path, value)
    if path == ("finding", "thread"):
        c["witness"]["threadgroups"] = [value[0]]
    got = check(bins, c, tmp_path)
    assert got[0] == verdict and why in got[1], got


def test_lean_decides_the_faults(bins, tmp_path, monkeypatch, capsys):
    """Lean's confirmation keeps a fault DEFINITE; a fault it cannot check becomes SUSPECT, with
    Lean's reason in details.lean; without airlean-check the run stops (exit 4)."""
    cert = verify.certificate

    def no_fill(f, *a, **k):      # Lean cannot check the out-of-bounds write's certificate
        c = cert(f, *a, **k)
        if f.kind == "oob-write":
            c["witness"]["fill"] = []
        return c
    monkeypatch.setattr(verify, "certificate", no_fill)
    out = analyse(tmp_path, "poison")
    by_kind = {f.kind: f for f in out.findings}
    p, w = by_kind["int-overflow"], by_kind["oob-write"]
    assert p.tier == DEFINITE and p.details["lean"].startswith("verified: replay: thread")
    assert w.tier == SUSPECT and w.details["lean"].startswith("cannot check: replay: the certificate's fill"), w.details
    assert out.stats["lean:verified"] == 1 and out.stats["lean:cannot check"] == 1
    assert sum(v for k, v in out.stats.items() if k.startswith("lean:cannot check:")) == 1
    assert sum(out.coverage.lean_cannot_check.values()) == 1
    monkeypatch.setattr(verify, "certificate", cert)
    monkeypatch.setattr(leanexe, "stale", lambda name: "no airlean-check" if name == "airlean-check" else "")
    with pytest.raises(ToolError, match="needs `lake exe airlean-check`: no airlean-check"):
        analyse(tmp_path, "poison")


def test_triage_confirmed_suspect_is_gated(bins, tmp_path, capsys):
    """A SUSPECT that GPU triage turned CONFIRMED is decided by Lean like a DEFINITE; Lean's
    refutation of it is no AIRLean bug (the interpreter did not call it DEFINITE)."""
    from airlean.dispatch import CONFIRMED
    out = analyse(tmp_path, "oob-write")
    (f, c), = out.certificates
    f.tier, f.details = CONFIRMED, dict(f.details, observed="gpu-validation")
    assert verify.replayed(f) and not verify.certifiable(f)
    verify.lean_replay([f], [(f, c)], out.stats)
    assert f.tier == CONFIRMED and f.details["lean"].startswith("verified:")
    verify.lean_replay([f], [(f, _set(c, ("finding", "fact", "offset"), 132))], out.stats)
    assert f.tier == SUSPECT and "Lean refutes" not in capsys.readouterr().err


def test_refutation_is_reported_as_a_tool_bug(bins, tmp_path, monkeypatch, capsys):
    """Lean's refutation of a DEFINITE: SUSPECT, said on stderr, and a tool failure: a Mismatch
    under pytest; outside it appended to the run's failures (exit 4), or a ToolError."""
    out = analyse(tmp_path, "oob-write")
    (f, c), = out.certificates
    c = _set(c, ("finding", "fact", "offset"), 132)
    tier = f.tier
    with pytest.raises(leanexe.Mismatch, match="Lean refutes oob-write"):
        verify.lean_replay([f], [(f, c)], out.stats)
    assert f.tier == SUSPECT and f.details["lean"].startswith("refuted: replay:")
    assert "Lean refutes oob-write" in capsys.readouterr().err
    monkeypatch.setattr(leanexe, "strict", lambda: False)
    failures = []
    f.tier = tier
    verify.lean_replay([f], [(f, c)], out.stats, failures)
    assert f.tier == SUSPECT and failures and failures[0].startswith("Lean refutes oob-write")
    f.tier = tier
    with pytest.raises(ToolError, match="Lean refutes oob-write"):
        verify.lean_replay([f], [(f, c)], out.stats)


def _regress_cases() -> list:
    m = json.loads((FX / "manifest.json").read_text())
    return [c for c in m if "buggy_ll" in c and not c.get("slow")]


def replay_all(bins, tmp: Path, rec: Path, ll: Path, tgs="auto", certs: bool = False) -> list:
    """(kind, verdict, reason) for each replayed DEFINITE of the interpreter on the one launch of
    recording `rec` with AIR `ll` (certs: and the certificate)."""
    from golden_cases import _OneLL
    from sem_ref import SemOptions

    from airlean.engine.pipeline import analyze_dispatch
    (d,) = load_jsonl(str(rec))
    rep = analyze_dispatch(d, _OneLL(ll), prefer_index=True, tg_sample=tgs, options=SemOptions(time_limit=60))
    line = verify.dispatch_lines(rec, {d.key()})[d.key()]
    out = []
    for f in rep.findings:
        if verify.replayed(f):
            c = verify.certificate(f, d, d, rep.ll, rec, line)
            out.append((f.kind, *check(bins, c, tmp), *([c] if certs else [])))
    return out


@pytest.mark.parametrize("case", _regress_cases(), ids=lambda c: c["id"])
def test_regression_fixtures_are_never_refuted(bins, tmp_path, case):
    """Every DEFINITE fault finding of a regression fixture's buggy kernel: Lean confirms it or
    cannot check it, never refutes it."""
    rec = tmp_path / "r.jsonl"
    rec.write_bytes(gzip.decompress((FX / case["dispatch"]).read_bytes()))
    ll = tmp_path / "buggy.ll"
    ll.write_bytes(gzip.decompress((FX / case["buggy_ll"]).read_bytes()))
    tgs = [tuple(x) for x in case["tg_sample"]] if case.get("tg_sample") else "auto"
    for kind, verdict, why in replay_all(bins, tmp_path, rec, ll, tgs):
        assert verdict != "refuted", (kind, why)


def test_golden_kernel_faults_are_confirmed(bins, tmp_path):
    """The interpreter's out-of-bounds, division and poison-branch DEFINITEs on tests/kernels
    (golden_cases: float kernels, a module with static initialisers and function constants):
    Lean confirms every one."""
    from golden_cases import _sem_case_dispatches
    from test_sem_kernels import ll_path
    got = []
    for name in ("oob_read_bug", "oob_read_bug[generated]", "oob_write_bug", "idx_overflow_bug",
                 "div_zero_bug"):
        rec = tmp_path / "r.jsonl"
        rec.write_text(_sem_case_dispatches()[name].to_json() + "\n")
        got += [(name, *x) for x in replay_all(bins, tmp_path, rec, ll_path())]
    assert [(n, k, v) for n, k, v, _ in got] == [
        ("oob_read_bug", "oob-read", "verified"), ("oob_read_bug[generated]", "oob-read", "verified"),
        ("oob_write_bug", "oob-write", "verified"), ("idx_overflow_bug", "int-overflow", "verified"),
        ("div_zero_bug", "div-by-zero", "verified")], got


def _air_line(cert: dict, pred) -> int:
    """The first line of the certificate's AIR that `pred` accepts."""
    lines = Path(cert["air_path"]).read_text().splitlines()
    return next(n for n, t in enumerate(lines, 1) if pred(t))


def test_races_are_decided(bins, tmp_path, monkeypatch):
    """A race of a read with a write and a write/write race of different values are confirmed;
    a claim on the write the barrier orders with every other access is not refuted, since the
    run has another race and other schedules may differ; a benign same-value overlap (the
    interpreter's SUSPECT) is not confirmed."""
    monkeypatch.setattr(verify, "certifiable", lambda f: f.thread is not None)
    races = lambda name: [c for f, c in analyse(tmp_path, name, tpt=64).certificates if f.kind == "race"]
    certs = races("ordered")
    assert {c["finding"]["tier"] for c in certs} == {DEFINITE}
    for c in certs:
        verdict, why = check(bins, c, tmp_path)
        assert verdict == "verified" and "with no barrier between" in why, why
    # the first store to threadgroup memory, before the barrier: unordered with no access in the
    # schedule replayed, but the run races after the barrier, so it is no evidence for others
    first = _air_line(certs[0], lambda t: t.lstrip().startswith("store") and "addrspace(3)" in t)
    got = check(bins, _set(certs[0], ("finding", "line"), first), tmp_path)
    assert got[0] == "cannot check" and "other schedules are not covered: a byte one thread writes" in got[1], got
    # with no partner named, threadgroups not replayed may hold one: not refuted
    lone = _set(_set(certs[0], ("finding", "line"), first), ("finding", "other_thread"), None)
    assert check(bins, lone, tmp_path)[0] == "cannot check"
    (ww,) = races("ww")
    assert ww["finding"]["tier"] == DEFINITE and check(bins, ww, tmp_path)[0] == "verified"
    (same,) = races("same")
    assert same["finding"]["tier"] == SUSPECT
    got = check(bins, _set(same, ("finding", "tier"), DEFINITE), tmp_path)
    assert got[0] == "cannot check" and "same last bytes" in got[1], got
    # tampered: a line without the access, another allocation; thread 5 reads t[6], which only
    # thread 6 of its SIMD group overwrites (lock-step on Apple GPUs: the interpreter's SUSPECT)
    c = next(c for c in certs if c["finding"]["line"] != c["finding"]["fact"]["other_line"] and
             Path(c["air_path"]).read_text().splitlines()[c["finding"]["line"] - 1].lstrip().startswith("%"))
    assert check(bins, _set(c, ("finding", "line"), 1), tmp_path)[0] == "cannot check"
    assert check(bins, _set(c, ("finding", "address"), "buffer(1) 'a' (size 256) +0"), tmp_path)[0] == "cannot check"
    got = check(bins, _set(c, ("finding", "thread"), [[0, 0, 0], [5, 0, 0]]), tmp_path)
    assert got[0] == "cannot check" and "one SIMD group" in got[1], got


NONFAULT = {"tg_race_bug": ["race", "race"], "xtg_race_bug": ["race", "race"],
            "barrier_div_bug": ["barrier-divergence"], "uninit_bug": ["uninit-read"],
            "shuffle_inactive_bug": ["inactive-lane-read"], "misaligned_elem_bug[off=2]": ["misaligned"]}


def test_golden_kernel_nonfault_findings_are_confirmed(bins, tmp_path):
    """The interpreter's races (one threadgroup, two threadgroups), barrier divergence, use of
    threadgroup memory never written, use of an inactive lane's value and misaligned access on
    tests/kernels: Lean confirms every one; tampered claims are not confirmed."""
    from golden_cases import _sem_case_dispatches
    from test_sem_kernels import ll_path
    for name, kinds in NONFAULT.items():
        rec = tmp_path / "r.jsonl"
        rec.write_text(_sem_case_dispatches()[name].to_json() + "\n")
        got = replay_all(bins, tmp_path, rec, ll_path(), certs=True)
        assert sorted(k for k, *_ in got) == kinds, (name, got)
        for kind, verdict, why, c in got:
            assert verdict == "verified", (name, kind, why)
            # another line: nothing there to confirm
            assert check(bins, _set(c, ("finding", "line"), c["finding"]["line"] - 1), tmp_path)[0] != "verified"


def test_races_decided_by_lean(bins, tmp_path):
    """A race Lean confirms stays DEFINITE, in a run with relaxed atomics too."""
    for name in ("ordered", "atomic"):
        races = [f for f in analyse(tmp_path, name, tpt=64).findings if f.kind == "race"]
        assert races and all(f.tier == DEFINITE and f.details["lean"].startswith("verified: replay:")
                             for f in races), name


def test_races_with_relaxed_atomics(bins, tmp_path, monkeypatch):
    """Relaxed atomics order nothing (Check/Relaxed.lean): a race in a run with one is confirmed,
    and so is plain data published through a relaxed flag; a conflict of atomics only is never
    a race; a run with fences is not decided."""
    monkeypatch.setattr(verify, "certifiable", lambda f: f.thread is not None)
    races = lambda name: [c for f, c in analyse(tmp_path, name, tpt=64).certificates if f.kind == "race"]
    atomic = races("atomic")
    assert atomic and all(check(bins, c, tmp_path)[0] == "verified" for c in atomic)
    # the claim moved to the atomic on o[0], with another thread's atomic as its partner
    c = atomic[0]
    line = _air_line(c, lambda t: "air.atomic" in t and "call" in t)
    got = check(bins, _set(_set(_set(c, ("finding", "line"), line), ("finding", "fact", "other_line"), line),
                           ("finding", "address"), "buffer(0) 'o' (size 256) +0"), tmp_path)
    assert got[0] == "cannot check" and "no access of another thread conflicts" in got[1], got
    # the interpreter calls the flag's race SUSPECT (the read rests on the flag's value)
    (mp,) = races("mp")
    verdict, why = check(bins, _set(mp, ("finding", "tier"), DEFINITE), tmp_path)
    assert verdict == "verified" and "thread 32 of threadgroup 0 reads" in why, why
    # With threadgroup-scope fences around the flag, Stage B orders the pair (no false race),
    # and the independent replay checker also refuses to confirm races on fenced kernels.
    assert races("mpfence") == []
    mpf_dir = tmp_path / "mpfence_check"
    mpf_dir.mkdir(exist_ok=True)
    mpf_res = analyse(mpf_dir, "mpfence", tpt=64)
    mpf_ll = Path(next(iter(mpf_res.air.values())))
    mpf_text = mpf_ll.read_text()
    mpf_rec = mpf_dir / "mpfence.jsonl"
    (d_mpf,) = load_jsonl(str(mpf_rec))
    mpf_line = verify.dispatch_lines(mpf_rec, {d_mpf.key()})[d_mpf.key()]
    st_line = next(i for i, ln in enumerate(mpf_text.splitlines(), 1)
                   if "store i32" in ln and "addrspace(3)" in ln)
    ld_line = next(i for i, ln in enumerate(mpf_text.splitlines(), 1)
                   if "= load i32" in ln and "addrspace(3)" in ln)
    from airlean.dispatch import Finding
    f_mpf = Finding(
        kind="race", tier=DEFINITE, kernel=d_mpf.kernel, line=ld_line,
        thread=((0, 0, 0), (32, 0, 0)), other_thread=((0, 0, 0), (0, 0, 0)),
        address="threadgroup 't' (size 256) +4", message="fenced race claim",
        details={"other_line": st_line, "word_offset": 4, "rule": "race-threadgroup"},
    )
    mpf = verify.certificate(f_mpf, d_mpf, d_mpf, str(mpf_ll), mpf_rec, mpf_line)
    got = check(bins, mpf, tmp_path)
    assert got[0] == "cannot check" and "fences or atomics that are not relaxed" in got[1], got


def test_race_refuted_for_every_schedule(bins, tmp_path, monkeypatch):
    """A claim of a race between two threads of one threadgroup is refuted only when the
    threadgroup's run is evidence for every schedule (Sem/GroupAll.lean): its table passes
    `TableExcl`. The race between threadgroups is confirmed; claimed inside one threadgroup,
    where every byte is one thread's, it is refuted."""
    monkeypatch.setattr(verify, "certifiable", lambda f: f.thread is not None)
    (c,) = [c for f, c in analyse(tmp_path, "xtg", tpt=32).certificates if f.kind == "race"]
    assert check(bins, c, tmp_path)[0] == "verified"
    tg, lid = c["finding"]["thread"]
    inside = _set(c, ("finding", "other_thread"), [tg, [(lid[0] + 1) % 32, 0, 0]])
    got = check(bins, inside, tmp_path)
    assert got[0] == "refuted" and "unordered" in got[1], got


# threads 0-15 of each threadgroup write t[l]; threads 16-31 never do, so t[16..31] are never written
UNW = (", uint l [[thread_position_in_threadgroup]]) { threadgroup int t[32]; if (l < 16u) t[l] = a[i]; "
       "threadgroup_barrier(mem_flags::mem_threadgroup); ")
# a 16-byte struct (4 bytes of padding after v) copied from a private array to threadgroup memory
PAD = (", uint l [[thread_position_in_threadgroup]]) { struct P { int v; long j; }; threadgroup P t[32]; "
       "P ps[4]; for (int k = 0; k < 4; k++) { ps[k].v = a[(k + i) & 63]; ps[k].j = long(k); } "
       "t[l] = ps[a[i] & 3]; threadgroup_barrier(mem_flags::mem_threadgroup); ")


def _last_write(found: list) -> tuple:
    """The (finding, certificate) of the last `oob-write` line, claimed DEFINITE."""
    f, c = max(((f, c) for f, c in found if f.kind == "oob-write"), key=lambda fc: fc[0].line)
    return f, _set(c, ("finding", "tier"), DEFINITE)


@pytest.mark.parametrize("body,verdict,why", [
    # threads 16-31 store t[l] to device memory; thread 30's write does not depend on it
    (UNW + "o[i] = t[l]; o[i + 64 * (i == 30u)] = 7; }", "verified", "faults at line"),
    # thread 30's address is the never-written t[30] (the interpreter's zero)
    (UNW + "o[t[l] + 64 * (i == 30u)] = 7; }", "cannot check", "past faults whose results"),
    # an atomic computes on the never-written counter: thread 30's address rests on it
    (", uint l [[thread_position_in_threadgroup]]) { threadgroup atomic_int n; "
     "int r = atomic_fetch_add_explicit(&n, 1, memory_order_relaxed); o[r + 64 * (i == 30u)] = 7; }",
     "cannot check", "an atomic read bytes not initialised"),
], ids=["value", "address", "atomic"])
def test_threadgroup_bytes_never_written_are_unknown(bins, tmp_path, body, verdict, why):
    """A read of threadgroup bytes never written gives poison in the fault replay, as in the race
    replay: a fault that does not rest on them is confirmed; one whose
    address does, or whose address an atomic on them computes, is not."""
    _, c = _last_write(planted(tmp_path, body, 64 * [1]))
    got = check(bins, c, tmp_path)
    assert got[0] == verdict and why in got[1], got


@pytest.mark.parametrize("read,verdict,why", [
    ("t[(l + 1) % 32].v", "verified", "faults at line"),
    # the address reads the padding after v, never written in private memory
    ("((threadgroup int*)&t[(l + 1) % 32])[1]", "cannot check", "past faults whose results"),
], ids=["field", "padding"])
def test_copy_from_private_memory_keeps_byte_states(bins, tmp_path, read, verdict, why):
    """A struct copied from private to threadgroup memory (`llvm.memcpy`) keeps each byte's state:
    its fields stay exact and its padding, never written, is unknown, so a
    fault that does not rest on the padding is confirmed and one whose address does is not."""
    body = PAD + f"o[i] = {read}; o[i + 64 * (i == 30u)] = 7; }}"
    if verdict != "verified":
        body = PAD + f"o[{read} + 64 * (i == 30u)] = 7; }}"
    found = planted(tmp_path, body, 64 * [1])
    assert "llvm.memcpy.p3i8.p0i8" in Path(found[0][1]["air_path"]).read_text()
    _, c = _last_write(found)
    got = check(bins, c, tmp_path)
    assert got[0] == verdict and why in got[1], got


def diamond(arm: str = "", same: str = ""):
    """An AIR edit: the first `select` of two registers becomes a branch whose two paths rejoin
    at a phi (`arm`: instructions on the true path; `same`: both incoming values this one)."""
    def edit(text: str) -> str:
        m = re.search(r"^  (%\d+) = select i1 (%\d+), i32 (%\d+), i32 (%\d+)$", text, flags=re.M)
        dst, c, a, b = m.groups()
        a, b = (same, same) if same else (a, b)
        new = (f"  br i1 {c}, label %sel.t, label %sel.f\n\nsel.t:\n{arm}  br label %sel.j\n\n"
               f"sel.f:\n  br label %sel.j\n\nsel.j:\n  {dst} = phi i32 [ {a}, %sel.t ], [ {b}, %sel.f ]")
        return text[:m.start()] + new + text[m.end():]
    return edit


@pytest.mark.parametrize("body,edit,verdict,why", [
    # thread 30 branches on its never-written t[30]; both paths only compute
    (UNW + "int v = t[l]; o[i] = v > 5 ? v * 3 : v ^ 7; o[i + 64 * (i == 30u)] = 7; }",
     diamond(), "verified", "faults at line"),
    # a path stores to device memory: not a select, the thread stops at the branch
    (UNW + "int v = t[l]; o[i] = v > 5 ? v * 3 : v ^ 7; o[i + 64 * (i == 30u)] = 7; }",
     diamond("  store i32 1, i32 addrspace(1)* %0, align 4\n"), "cannot check", "stops at line"),
    # the address is the joined value, which differs between the paths: unknown
    (UNW + "int v = t[l]; o[(v > 5 ? v * 3 : v ^ 7) + 64 * (i == 30u)] = 7; }",
     diamond(), "cannot check", "past faults whose results"),
    # the paths give the same value: the address is known
    (UNW + "int v = t[l]; o[(v > 5 ? v * 3 : v ^ 7) + 64 * (i == 30u)] = 7; }",
     diamond(same="0"), "verified", "faults at line"),
], ids=["value", "effect", "address", "same"])
def test_branch_on_poison_whose_paths_rejoin_is_a_select(bins, tmp_path, body, edit, verdict, why):
    """A branch on poison (here a never-written threadgroup value) whose two paths rejoin with no
    memory access, event or effectful call between runs as a select: the
    joined values are poison where the paths differ, so a fault that does not rest on them is
    confirmed and one whose address does is not."""
    found = planted(tmp_path, body, 64 * [1], edit)
    assert "sel.j:" in (tmp_path / "edited.ll").read_text()
    _, c = _last_write(found)
    got = check(bins, c, tmp_path)
    assert got[0] == verdict and why in got[1], got


def test_race_after_a_branch_on_poison_is_decided(bins, tmp_path, monkeypatch):
    """N6's shape: threads branch on never-written threadgroup values (paths that rejoin), then
    race in the next barrier interval (thread 31 reads t[32] as thread 32, of the other SIMD
    group, writes it): the replay runs past the branch and confirms the race."""
    monkeypatch.setattr(verify, "certifiable", lambda f: f.thread is not None)
    body = (", uint l [[thread_position_in_threadgroup]]) { threadgroup int t[64]; if (l < 16u) t[l] = a[i]; "
            "threadgroup_barrier(mem_flags::mem_threadgroup); int v = t[l]; o[i] = v > 5 ? v * 3 : v ^ 7; "
            "threadgroup_barrier(mem_flags::mem_threadgroup); o[i] = t[(l + 1) % 64]; t[l] = 0; }")
    certs = [c for f, c in planted(tmp_path, body, 64 * [1], diamond(), tpt=64) if f.kind == "race"]
    assert certs
    for c in certs:
        verdict, why = check(bins, _set(c, ("finding", "tier"), DEFINITE), tmp_path)
        assert verdict == "verified", why


def test_packed_float_fp8_replays_exact_in_airlean_check(bins, tmp_path):
    """Regression for A1: Concrete.call/callApprox must evaluate `air.unpack.f.pn*`/`air.pack.f.pn*`
    bit-exactly rather than shadowing them with APPROX `isGeomOrPackFam`."""
    ll_text = (
        'target datalayout = "e-p:64:64:64-i1:8:8-i8:8:8-i16:16:16-i32:32:32-i64:64:64-f32:32:32-'
        'f64:64:64-v16:16:16-v24:32:32-v32:32:32-v48:64:64-v64:64:64-v96:128:128-v128:128:128-'
        'v192:256:256-v256:256:256-v512:512:512-v1024:1024:1024-n8:16:32"\n'
        'target triple = "air64_v29-apple-macosx27.2.0"\n'
        "define void @k(i32 addrspace(1)* %out, i32 %gid) {\n"
        "  %uf = call <4 x float> @air.unpack.f.pn4e4m3.f.v4f32(<4 x i8> <i8 72, i8 56, i8 56, i8 56>)\n"
        "  %pk = call <4 x i8> @air.pack.f.pn4e4m3.f.v4f32(<4 x float> %uf, i8 0, i8 1)\n"
        "  %uf2 = call <4 x float> @air.unpack.f.pn4e4m3.f.v4f32(<4 x i8> %pk)\n"
        "  %f0 = extractelement <4 x float> %uf2, i32 0\n"
        "  %idx = fptosi float %f0 to i32\n"
        "  %p = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %idx\n"
        "  store i32 1, i32 addrspace(1)* %p, align 4\n"
        "  ret void\n"
        "}\n"
        "declare <4 x float> @air.unpack.f.pn4e4m3.f.v4f32(<4 x i8>)\n"
        "declare <4 x i8> @air.pack.f.pn4e4m3.f.v4f32(<4 x float>, i8, i8)\n"
        "!air.kernel = !{!0}\n"
        "!0 = !{void (i32 addrspace(1)*, i32)* @k, !1, !2}\n"
        "!1 = !{}\n"
        "!2 = !{!3, !4}\n"
        '!3 = !{i32 0, !"air.buffer", !"air.location_index", i32 0, i32 1, !"air.read_write", '
        '!"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", '
        'i32 4, !"air.arg_type_name", !"int", !"air.arg_name", !"out"}\n'
        '!4 = !{i32 1, !"air.thread_position_in_grid", !"air.arg_type_name", !"uint", !"air.arg_name", !"gid"}\n'
    )
    ll = tmp_path / "fp8.ll"
    ll.write_text(ll_text)
    rec = tmp_path / "fp8.jsonl"
    rec.write_text(Dispatch(
        kernel="k", dispatch_kind="threads", grid=(1, 1, 1), threads_per_threadgroup=(1, 1, 1),
        pid=1, seq=0, buffers=[BufferBinding(0, 16, buffer_id="0xa", alloc_length=16,
                                             data=bytes(16), data_valid=True)],
    ).to_json() + "\n")
    got = replay_all(bins, tmp_path, rec, ll, [(0, 0, 0)])
    assert got and all(k == "oob-write" and v == "verified" for k, v, _ in got), got


def test_undef_store_replays_definite_and_clean_controls(bins, tmp_path):
    """Storing an uninitialised local (IR `undef` constant) to device memory replays to `verified`
    DEFINITE via differential concretisation, while initialised paths and `undef * 0.0f` produce no
    finding and data-only integer overflow stores stay SUSPECT."""
    src_tpl = (
        H + "kernel void k(device float* o [[buffer(0)]], device const int* a [[buffer(1)]], "
        "uint i [[thread_position_in_grid]]) {{ {body} }}"
    )
    bug_body = (
        "float r; if (a[i] > 0) { r = float(a[i]) + 1.0f; } "
        "else if (a[i] < 0) { r = -float(a[i]); } o[i] = r;"
    )
    zero_body = (
        "float r; if (a[i] > 0) { r = float(a[i]) + 1.0f; } "
        "else if (a[i] < 0) { r = -float(a[i]); } o[i] = r * 0.0f;"
    )

    def _run(tag: str, body: str, vals: list[int]):
        rec = tmp_path / f"{tag}.jsonl"
        d = Dispatch(
            kernel="k", library_kind="source", source=src_tpl.format(body=body),
            dispatch_kind="threads", grid=(64, 1, 1), threads_per_threadgroup=(32, 1, 1),
            pid=1, seq=0,
            buffers=[
                BufferBinding(0, 256, buffer_id="0xa", alloc_length=256, data=bytes(256), data_valid=True),
                BufferBinding(1, 256, buffer_id="0xb", alloc_length=256, data=struct.pack("<64i", *vals),
                              data_valid=True),
            ],
        )
        rec.write_text(d.to_json() + "\n")
        return analyze_dispatches(load_jsonl(str(rec)), gpu=False, workers=1, rec=str(rec), witness=True)

    out_bug = _run("undef_bug", bug_body, [0] * 64)
    (f,) = [x for x in out_bug.findings if x.kind == "undef-use"]
    assert f.tier == DEFINITE and f.details.get("rule") == "poison-use"
    assert str(f.details.get("lean", "")).startswith("verified:"), f.details
    verdict, why = check(bins, cert_of(out_bug, "undef-use"), tmp_path)
    assert verdict == "verified", why

    out_clean = _run("undef_clean", bug_body, [2] * 64)
    assert [x for x in out_clean.findings if x.kind == "undef-use"] == []

    out_zero = _run("undef_zero", zero_body, [0] * 64)
    assert [x for x in out_zero.findings if x.kind == "undef-use"] == []

    # Data-only signed integer overflow stored to device memory stays SUSPECT (wraps on hardware).
    ovf_src = (
        H + "kernel void k(device int* o [[buffer(0)]], device const int* a [[buffer(1)]], "
        "uint i [[thread_position_in_grid]]) { o[i] = a[i] * a[i]; }"
    )
    rec_ovf = tmp_path / "ovf.jsonl"
    d_ovf = Dispatch(
        kernel="k", library_kind="source", source=ovf_src,
        dispatch_kind="threads", grid=(64, 1, 1), threads_per_threadgroup=(32, 1, 1),
        pid=1, seq=0,
        buffers=[
            BufferBinding(0, 256, buffer_id="0xa", alloc_length=256, data=bytes(256), data_valid=True),
            BufferBinding(1, 256, buffer_id="0xb", alloc_length=256, data=struct.pack("<64i", *([100000] * 64)),
                          data_valid=True),
        ],
    )
    rec_ovf.write_text(d_ovf.to_json() + "\n")
    out_ovf = analyze_dispatches(load_jsonl(str(rec_ovf)), gpu=False, workers=1, rec=str(rec_ovf), witness=True)
    assert all(x.tier == SUSPECT for x in out_ovf.findings), out_ovf.findings


def test_verified_rcp_file_guard(monkeypatch, tmp_path):
    """`verify._verified_rcp_file()` returns the reciprocal table ONLY when the host hardware build
    has a verified profile with `allows_measured_tags=True` and `fp32_ftz=True`."""
    from airlean.hw import registry
    from airlean.lean import monitor as monitorlean
    from airlean.tools import doctor

    fake_rcp = tmp_path / "rcp.raw"
    fake_rcp.write_bytes(b"\x00" * 16)
    monkeypatch.setattr(monitorlean, "rcp_file", lambda: fake_rcp)

    # Verified FTZ profile (Apple M4 Pro) -> allowed
    monkeypatch.setattr(doctor, "current_build", lambda: ("Apple9", "27.2", "26B123", "Apple M4 Pro"))
    assert verify._verified_rcp_file() == fake_rcp

    # Untested build -> fail closed
    monkeypatch.setattr(doctor, "current_build", lambda: ("Apple99", "99.0", "99Z999", "Apple M99"))
    assert verify._verified_rcp_file() is None

    # Partial profile (allows_measured_tags=False, e.g. Apple M1/M2) -> fail closed
    monkeypatch.setattr(doctor, "current_build", lambda: ("Apple7", "27.2", "26B131", "Apple M1"))
    assert verify._verified_rcp_file() is None

    # Non-FTZ profile (fp32_ftz=False, Apple M6) -> fail closed (FastDiv is FTZ-only)
    monkeypatch.setattr(doctor, "current_build", lambda: ("Apple11", "27.2", "26B123", "Apple M6"))
    assert verify._verified_rcp_file() is None

    # Missing reciprocal table -> fail closed even on verified profile
    monkeypatch.setattr(doctor, "current_build", lambda: ("Apple9", "27.2", "26B123", "Apple M4 Pro"))
    monkeypatch.setattr(monitorlean, "rcp_file", lambda: None)
    assert verify._verified_rcp_file() is None

    # Profile lookup returning None -> fail closed
    monkeypatch.setattr(monitorlean, "rcp_file", lambda: fake_rcp)
    monkeypatch.setattr(registry, "profile_for", lambda *a, **k: None)
    assert verify._verified_rcp_file() is None


@pytest.mark.gpu
@pytest.mark.toolchain
def test_fast_div_rcp_replay_buggy_and_fixed(bins, tmp_path, monkeypatch):
    """With `--rcp` on a verified FTZ GPU profile, `airlean-check` replays computed-divisor
    index-path fast fp32 divisions to `verified` (and tags `details.math_tables = True`); without
    `--rcp` or on an unverified profile it stays `cannot check` / SUSPECT. The bounds-checked fixed
    kernel produces no OOB finding."""
    from airlean.gpu import fastdiv
    from airlean.hw import registry
    from airlean.lean import monitor as monitorlean

    if fastdiv.table() is None:
        pytest.skip("no GPU reciprocal table available")
    monitorlean.rcp_file.cache_clear()
    rcp = verify._verified_rcp_file()
    if rcp is None:
        pytest.skip("host GPU does not have a verified FTZ profile for --rcp")

    bug_src = (
        H + "kernel void k(device int* o [[buffer(0)]], device const float* a [[buffer(1)]], "
        "device const float* b [[buffer(2)]], uint i [[thread_position_in_grid]]) { "
        "int idx = int(a[i] / b[i]); o[idx] = 1; }"
    )
    fix_src = (
        H + "kernel void k(device int* o [[buffer(0)]], device const float* a [[buffer(1)]], "
        "device const float* b [[buffer(2)]], uint i [[thread_position_in_grid]]) { "
        "int idx = int(a[i] / b[i]); if (idx >= 0 && idx < 16) o[idx] = 1; }"
    )

    def _run(tag: str, src: str):
        rec = tmp_path / f"{tag}.jsonl"
        d = Dispatch(
            kernel="k", library_kind="source", source=src, dispatch_kind="threads",
            grid=(32, 1, 1), threads_per_threadgroup=(32, 1, 1), pid=1, seq=0,
            compile_options={"fastMathEnabled": True},
            buffers=[
                BufferBinding(0, 64, buffer_id="0xa", alloc_length=64, data=bytes(64), data_valid=True),
                BufferBinding(1, 128, buffer_id="0xb", alloc_length=128,
                              data=struct.pack("<32f", *([100.0] * 32)), data_valid=True),
                BufferBinding(2, 128, buffer_id="0xc", alloc_length=128,
                              data=struct.pack("<32f", *([3.0] * 32)), data_valid=True),
            ],
        )
        rec.write_text(d.to_json() + "\n")
        return analyze_dispatches(load_jsonl(str(rec)), gpu=False, workers=1, rec=str(rec), witness=True)

    # Buggy kernel: DEFINITE with verified --rcp and tagged math_tables=True
    out_bug = _run("fdiv_bug", bug_src)
    (f,) = [x for x in out_bug.findings if x.kind == "oob-write"]
    assert f.tier == DEFINITE, f.details
    assert f.details.get("math_tables") is True, f.details
    assert str(f.details.get("lean", "")).startswith("verified:"), f.details
    cert = cert_of(out_bug, "oob-write")

    # Direct CLI check: without --rcp fails closed ("cannot check"), with --rcp verifies
    assert check(bins, cert, tmp_path)[0] == "cannot check"
    verdict, why = check(bins, cert, tmp_path, rcp=rcp)
    assert verdict == "verified", why

    # Persistent --serve mode with verified profile verifies; on unverified profile stays cannot check
    cert_path = tmp_path / "fdiv_cert.json"
    cert_path.write_text(json.dumps(cert))
    assert verify.lean_check(cert_path, serve=True)[0] == verify.VERIFIED
    monkeypatch.setattr(registry, "profile_for", lambda *a, **k: None)
    assert verify.lean_check(cert_path, serve=True)[0] == verify.UNCHECKED

    # Fixed kernel: no OOB finding
    monkeypatch.undo()
    out_fix = _run("fdiv_fix", fix_src)
    assert [x for x in out_fix.findings if x.kind == "oob-write"] == []

