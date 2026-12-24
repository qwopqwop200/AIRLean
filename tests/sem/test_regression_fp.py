"""False-positive regression tests for patterns of BUGS.md section C / docs/findings.md.

Each kernel here is benign (or only questionable, i.e. SUSPECT); none may produce a CONFIRMED or
DEFINITE finding.  Interpreter kernels are tiny hand-written AIR (LLVM 14 text) so those tests
need neither a GPU nor the Metal toolchain; the inter-dispatch ones compile MSL (`toolchain`) and
the GPU-replay pattern at the end needs a GPU (`gpu`). BUGS.md section C names the test of each
pattern (checked by tests/targets/test_bugs_map.py).
"""
from __future__ import annotations

import numpy as np
import pytest
from air_ref import air_file
from air_ref.parse import parse_module
from hazard_ref import lean_diff  # noqa: F401
from test_hazard import TraceBuilder, _races

from airlean.dispatch import CONFIRMED, DEFINITE, SUSPECT, BufferBinding, Dispatch
from airlean.lean import stageb as leanstageb

# every access-set run is also run in the interpreter and must agree (hazard_ref.py)
pytestmark = pytest.mark.usefixtures("lean_diff")


@pytest.fixture
def engine():
    """Run interpreter regression tests on the production Lean finder (E11 single-engine)."""
    return "lean"

DL = ('target datalayout = "e-p:64:64:64-i1:8:8-i8:8:8-i16:16:16-i32:32:32-i64:64:64-f32:32:32-'
      'f64:64:64-v16:16:16-v24:32:32-v32:32:32-v48:64:64-v64:64:64-v96:128:128-v128:128:128-'
      'v192:256:256-v256:256:256-v512:512:512-v1024:1024:1024-n8:16:32"\n'
      'target triple = "air64_v26-apple-macosx14.0.0"\n')

ARG_OUT = ('!{i32 0, !"air.buffer", !"air.location_index", i32 0, i32 1, !"air.read_write", '
           '!"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", '
           'i32 4, !"air.arg_type_name", !"int", !"air.arg_name", !"out"}')
ARG_IN = ('!{i32 1, !"air.buffer", !"air.location_index", i32 1, i32 1, !"air.read", '
          '!"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", '
          'i32 4, !"air.arg_type_name", !"int", !"air.arg_name", !"in"}')


def kernel(body: str, *, extra_params: str = "", extra_md=(), decls: str = "") -> object:
    """@k(i32 addrspace(1)* out [[buffer(0)]], i32 addrspace(1)* in [[buffer(1)]], <extra>,
    i32 gid [[thread_position_in_grid]])"""
    params = "i32 addrspace(1)* %out, i32 addrspace(1)* %in"
    ptypes = "i32 addrspace(1)*, i32 addrspace(1)*"
    if extra_params:
        params += ", " + extra_params
        ptypes += ", " + ", ".join(p.rsplit(" ", 1)[0] for p in extra_params.split(", "))
    params += ", i32 %gid"
    ptypes += ", i32"
    args = [ARG_OUT, ARG_IN, *extra_md]
    gid_i = len(args)
    args.append(f'!{{i32 {gid_i}, !"air.thread_position_in_grid", !"air.arg_type_name", !"uint", '
                f'!"air.arg_name", !"gid"}}')
    md = ["!air.kernel = !{!0}",
          f"!0 = !{{void ({ptypes})* @k, !1, !2}}", "!1 = !{}",
          "!2 = !{" + ", ".join(f"!{i + 3}" for i in range(len(args))) + "}"]
    md += [f"!{i + 3} = {a}" for i, a in enumerate(args)]
    text = (DL + f"define void @k({params}) {{\n{body}\n}}\n" + decls +
            "declare void @air.wg.barrier(i32, i32, i32)\n" + "\n".join(md) + "\n")
    return parse_module(text, "fp.ll")


def dispatch(n, out=None, inp=None, **kw):
    out = np.zeros(n, np.int32) if out is None else out
    inp = np.arange(n, dtype=np.int32) if inp is None else inp
    bufs = kw.pop("buffers", None) or [
        BufferBinding(0, out.nbytes, data=out.tobytes(), data_valid=True, buffer_id="out"),
        BufferBinding(1, inp.nbytes, data=inp.tobytes(), data_valid=True, buffer_id="in")]
    return Dispatch(kernel="k", dispatch_kind="threads", grid=(n, 1, 1),
                    threads_per_threadgroup=(n, 1, 1), buffers=bufs, **kw)


def bugs(r):
    return [(f.kind, f.line, f.message) for f in r.findings if f.tier in (CONFIRMED, DEFINITE)]


def run(mod, d, **kw):
    r = leanstageb.run_dispatch(air_file(mod), d, **kw)
    assert r.unsupported is None, r.unsupported
    return r


def test_same_value_write_write_is_not_a_bug(engine):
    """MLX FFT clamps surplus threads to the last element: they rewrite identical bytes."""
    m = kernel("""  %c = icmp ult i32 %gid, 5
  %i = select i1 %c, i32 %gid, i32 5
  %p = getelementptr inbounds i32, i32 addrspace(1)* %in, i32 %i
  %v = load i32, i32 addrspace(1)* %p, align 4
  %q = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %i
  store i32 %v, i32 addrspace(1)* %q, align 4
  ret void""")
    r = run(m, dispatch(64))   # writers of out[5] span two SIMD groups
    assert bugs(r) == []
    if r.buffers_out:
        assert list(np.frombuffer(r.buffers_out[0], np.int32)[:7]) == [0, 1, 2, 3, 4, 5, 0]


def test_last_value_identical_write_write_is_not_a_bug(engine):
    """PyTorch int8 matmul epilogue: every thread zeroes a slot, then writes the same final value;
    the intermediate values differ between threads but every writer's last value is equal."""
    m = kernel("""  %q = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 0
  store i32 %gid, i32 addrspace(1)* %q, align 4
  store i32 7, i32 addrspace(1)* %q, align 4
  ret void""")
    r = run(m, dispatch(64))   # writers span two SIMD groups
    assert bugs(r) == []
    if r.buffers_out:
        assert np.frombuffer(r.buffers_out[0], np.int32)[0] == 7


def test_last_value_identical_write_write_in_one_simd_group_is_benign(engine):
    """The kernel above with every writer in one SIMD group. The same-SIMD-group pair was
    reported (SUSPECT, not benign) when it happened, before the last values were known; it
    waits for the end of the barrier interval like the other write/write pairs (flush_ww)."""
    m = kernel("""  %q = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 0
  store i32 %gid, i32 addrspace(1)* %q, align 4
  store i32 7, i32 addrspace(1)* %q, align 4
  ret void""")
    r = run(m, dispatch(8))
    assert bugs(r) == [] and _shown_races(r) == []
    assert [f.details.get("benign") for f in r.findings if f.kind == "race"] == [True, True]


def test_different_last_values_is_still_a_race(engine):
    """Control for the rule above: different final values from threads of different SIMD groups
    are a race (64 threads: conflicts inside one SIMD group are only SUSPECT)."""
    m = kernel("""  %q = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 0
  store i32 7, i32 addrspace(1)* %q, align 4
  store i32 %gid, i32 addrspace(1)* %q, align 4
  ret void""")
    r = run(m, dispatch(64))
    assert "race" in {k for k, _, _ in bugs(r)}


def test_last_values_agreeing_on_shared_bytes_are_not_a_bug(engine):
    """SIMD group 0 writes byte 0 = 5, SIMD group 1 byte 0 = 1; after a simdgroup barrier group
    0 writes byte 0 = 1 and byte 1 = 3. Byte 0 ends 1 and byte 1 ends 3 in every order. The
    last-value rule compared whole masks (bytes 0-1 vs byte 0) and reported DEFINITE."""
    m = kernel("""  %b = bitcast i32 addrspace(1)* %out to i8 addrspace(1)*
  %s = lshr i32 %gid, 5
  %z = icmp eq i32 %s, 0
  %v = select i1 %z, i8 5, i8 1
  store i8 %v, i8 addrspace(1)* %b, align 1
  call void @air.simdgroup.barrier(i32 0, i32 4)
  br i1 %z, label %more, label %done
more:
  store i8 1, i8 addrspace(1)* %b, align 1
  %b1 = getelementptr inbounds i8, i8 addrspace(1)* %b, i32 1
  store i8 3, i8 addrspace(1)* %b1, align 1
  br label %done
done:
  ret void""", decls="declare void @air.simdgroup.barrier(i32, i32)\n")
    r = run(m, dispatch(64))
    assert bugs(r) == []
    if r.buffers_out:
        assert np.frombuffer(r.buffers_out[0], np.int32)[0] == 0x0301


def _shown_races(r):
    """Race findings that triage does not dismiss as benign."""
    from airlean.analyze import _is_benign
    return [f for f in r.findings if f.kind == "race" and not _is_benign(f)]


def test_last_value_of_bytes_another_thread_overwrote_is_a_race(engine):
    """Control for the last-value rule: each thread writes byte 0 (its SIMD group's index),
    then, after a simdgroup barrier, byte 1 (3). The thread's record of the word used to keep
    the word as it was after its last write, so its byte 0 showed the other SIMD group's value
    and every writer's "last value" looked equal (Lean: `BenignRaces.word_snap_unsound`)."""
    m = kernel("""  %b = bitcast i32 addrspace(1)* %out to i8 addrspace(1)*
  %s = lshr i32 %gid, 5
  %v = trunc i32 %s to i8
  store i8 %v, i8 addrspace(1)* %b, align 1
  call void @air.simdgroup.barrier(i32 0, i32 4)
  %b1 = getelementptr inbounds i8, i8 addrspace(1)* %b, i32 1
  store i8 3, i8 addrspace(1)* %b1, align 1
  ret void""", decls="declare void @air.simdgroup.barrier(i32, i32)\n")
    r = run(m, dispatch(64))
    assert ("race", 7) in {(k, ln) for k, ln, _ in bugs(r)}


def test_last_values_of_a_full_record_list_are_not_benign(engine):
    """Control for the last-value rule: thread 40 writes 2, the others 1. With more writers
    than max_records_per_word, thread 40 was not recorded and the recorded last values all
    agreed: dismissed as benign. Now SUSPECT (an unrecorded writer may differ)."""
    from airlean.engine.runopts import SemOptions
    m = kernel("""  %c = icmp eq i32 %gid, 40
  %v = select i1 %c, i32 2, i32 1
  store i32 %v, i32 addrspace(1)* %out, align 4
  ret void""")
    r = run(m, dispatch(64), options=SemOptions(max_records_per_word=8))
    assert bugs(r) == [] and _shown_races(r)


def test_benign_overlap_does_not_hide_a_later_race_on_its_line(engine):
    """Threads 0-2 write 1 and thread 3 writes 2 in one SIMD group: the first pair is a benign
    same-value overlap; the later same-SIMD-group race at the same line used to count as a
    repeat of it, and triage dismissed both."""
    m = kernel("""  %c = icmp eq i32 %gid, 3
  %v = select i1 %c, i32 2, i32 1
  store i32 %v, i32 addrspace(1)* %out, align 4
  ret void""")
    r = run(m, dispatch(8))
    assert bugs(r) == [] and _shown_races(r)


def test_same_value_from_an_atomic_load_is_not_benign(engine):
    """Threadgroups 0 and 2 store an atomic load of a flag that threadgroup 1 sets: in the
    interpreter's order both load 0 and write 0, but on the GPU threadgroup 1 can run between
    them, and out[0] ends 0 or 5. Values of a run with atomic reads are not schedule
    independent, so identical bytes are not benign there."""
    m = kernel("""  %f = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 1
  %c = icmp eq i32 %gid, 1
  br i1 %c, label %set, label %use
set:
  call void @air.atomic.global.store.i32(i32 addrspace(1)* %f, i32 5, i32 0, i32 2, i1 true)
  ret void
use:
  %v = call i32 @air.atomic.global.load.i32(i32 addrspace(1)* %f, i32 0, i32 2, i1 true)
  store i32 %v, i32 addrspace(1)* %out, align 4
  ret void""", decls=_ATOMIC_STORE
               + "declare i32 @air.atomic.global.load.i32(i32 addrspace(1)*, i32, i32, i1)\n")
    d = dispatch(3)
    d.threads_per_threadgroup = (1, 1, 1)
    r = run(m, d)
    if r.buffers_out:
        assert list(np.frombuffer(r.buffers_out[0], np.int32)) == [0, 5, 0]
    assert bugs(r) == [] and _shown_races(r)


def test_record_of_an_earlier_interval_still_races_with_other_threadgroups(engine):
    """Two threadgroups each write byte 0 (their index), a barrier, then byte 1 (3). The
    thread's record of the word restarted at the barrier with byte 1 only, so the other
    threadgroup's byte 0 write met no record: only the benign byte 1 overlap was left."""
    m = kernel("""  %b = bitcast i32 addrspace(1)* %out to i8 addrspace(1)*
  %v = trunc i32 %gid to i8
  store i8 %v, i8 addrspace(1)* %b, align 1
  call void @air.wg.barrier(i32 2, i32 1, i32 1)
  %b1 = getelementptr inbounds i8, i8 addrspace(1)* %b, i32 1
  store i8 3, i8 addrspace(1)* %b1, align 1
  ret void""")
    d = dispatch(2)
    d.threads_per_threadgroup = (1, 1, 1)
    r = run(m, d)
    assert ("race", 6) in {(k, ln) for k, ln, _ in bugs(r)}


_NULL_GUARD = """  %{v} = {cmp}
  br i1 %isnull, label %skip, label %use
use:
  %p = getelementptr inbounds i32, i32 addrspace(1)* %in, i32 %gid
  %v = load i32, i32 addrspace(1)* %p, align 4
  %q = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %gid
  store i32 %v, i32 addrspace(1)* %q, align 4
  ret void
skip:
  %s = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %gid
  store i32 7, i32 addrspace(1)* %s, align 4
  ret void"""


@pytest.mark.parametrize("cmp", [
    "isnull = icmp eq i32 addrspace(1)* %in, null",
    "isnull = icmp eq i64 %pi, 0",
])
def test_unbound_buffer_compares_equal_to_null(cmp, engine):
    """PyTorch nightly layer_norm_backward_affine_tiled leaves `part` unbound and checks
    `part == nullptr` before writing it; the GPU passes address 0 for an unbound buffer.
    Comparing as non-null took the write path: a SUSPECT oob-write the GPU never does."""
    pre = "%pi = ptrtoint i32 addrspace(1)* %in to i64\n  " if "%pi" in cmp else ""
    m = kernel(_NULL_GUARD.replace("%{v} = {cmp}", pre + "%" + cmp))
    n = 4
    bufs = [BufferBinding(0, 4 * n, data=bytes(4 * n), data_valid=True, buffer_id="out")]
    r = run(m, dispatch(n, buffers=bufs))
    assert [f.message for f in r.findings] == []
    if r.buffers_out:
        assert list(np.frombuffer(r.buffers_out[0], np.int32)) == [7] * n


def test_unguarded_read_of_unbound_buffer_stays_suspect(engine):
    """Control: a read of an unbound buffer without a null check is still reported (SUSPECT:
    the compiler may have speculated it)."""
    m = kernel("""  %p = getelementptr inbounds i32, i32 addrspace(1)* %in, i32 %gid
  %v = load i32, i32 addrspace(1)* %p, align 4
  %q = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %gid
  store i32 %v, i32 addrspace(1)* %q, align 4
  ret void""")
    bufs = [BufferBinding(0, 16, data=bytes(16), data_valid=True, buffer_id="out")]
    r = run(m, dispatch(4, buffers=bufs))
    assert bugs(r) == []
    assert any(f.kind == "oob-read" and f.tier == SUSPECT for f in r.findings)


_SET_FLAG = """  %k = urem i32 %gid, 4
  %p = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %k
  %f = load i32, i32 addrspace(1)* %p, align 4
  %z = icmp eq i32 %f, 0
  br i1 %z, label %set, label %done
set:
  {set}
  br label %done
done:
  ret void"""
_ATOMIC_STORE = "declare void @air.atomic.global.store.i32(i32 addrspace(1)* nocapture, i32, i32, i32, i1)\n"


def test_test_and_set_flag_read_is_not_a_bug(engine):
    """PyTorch nightly isin_mark_sorted: `if (found[i] == 0) atomic_store(found[i], 1)`. The
    plain read races with another thread's atomic store, but every store writes the same
    constant and the read only decides whether to store it: the flag ends 1 either way."""
    m = kernel(_SET_FLAG.format(
        set="call void @air.atomic.global.store.i32(i32 addrspace(1)* %p, i32 1, i32 0, i32 2, i1 true)"),
        decls=_ATOMIC_STORE)
    r = run(m, dispatch(64))   # 16 threads per flag, across SIMD groups
    assert bugs(r) == []
    assert any(f.kind == "race" and f.tier == SUSPECT for f in r.findings)
    if r.buffers_out:
        assert list(np.frombuffer(r.buffers_out[0], np.int32)[:5]) == [1, 1, 1, 1, 0]


@pytest.mark.parametrize("set", [
    # the stored value differs between threads: the read decides which value stays
    "call void @air.atomic.global.store.i32(i32 addrspace(1)* %p, i32 %gid, i32 0, i32 2, i1 true)",
    # the read also decides another write (a counter): the count depends on the schedule
    "call void @air.atomic.global.store.i32(i32 addrspace(1)* %p, i32 1, i32 0, i32 2, i1 true)\n"
    "  %c = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 8\n"
    "  %n = load i32, i32 addrspace(1)* %c, align 4\n"
    "  %n1 = add i32 %n, 1\n"
    "  store i32 %n1, i32 addrspace(1)* %c, align 4",
])
def test_test_and_set_with_other_effects_stays_a_race(set, engine):
    """Controls for the rule above."""
    m = kernel(_SET_FLAG.format(set=set), decls=_ATOMIC_STORE)
    r = run(m, dispatch(64))
    assert "race" in {k for k, _, _ in bugs(r)}


def test_negative_stride_read_before_binding_offset(engine):
    """MLX negative-stride views bind the LAST element and read backwards: bytes before the
    binding offset belong to the same MTLBuffer (alloc_length) and are legal to read."""
    n = 4
    m = kernel("""  %neg = sub i32 0, %gid
  %p = getelementptr inbounds i32, i32 addrspace(1)* %in, i32 %neg
  %v = load i32, i32 addrspace(1)* %p, align 4
  %q = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %gid
  store i32 %v, i32 addrspace(1)* %q, align 4
  ret void""")
    bufs = [BufferBinding(0, 4 * n, data=bytes(4 * n), data_valid=True, buffer_id="out"),
            BufferBinding(1, 4, offset=4 * (n - 1), alloc_length=4 * n,
                          data=np.int32(5).tobytes(), data_valid=True, buffer_id="arr")]
    r = run(m, dispatch(n, buffers=bufs))
    assert bugs(r) == []
    if r.buffers_out:
        assert np.frombuffer(r.buffers_out[0], np.int32)[0] == 5


def test_old_air_threadgroup_argument_is_threadgroup_memory(engine):
    """AIR 2.6 (Metal 3.1) encodes `[[threadgroup(0)]]` as an `air.buffer` in address space 3.
    Misread as device buffer(0), the scratch array aliased the output and produced garbage."""
    n = 8
    tg_md = ('!{i32 2, !"air.buffer", !"air.location_index", i32 0, i32 1, !"air.read_write", '
             '!"air.address_space", i32 3, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", '
             'i32 4, !"air.arg_type_name", !"int", !"air.arg_name", !"tg"}')
    m = kernel(f"""  %p = getelementptr inbounds i32, i32 addrspace(1)* %in, i32 %gid
  %v = load i32, i32 addrspace(1)* %p, align 4
  %t = getelementptr inbounds i32, i32 addrspace(3)* %tg, i32 %gid
  store i32 %v, i32 addrspace(3)* %t, align 4
  call void @air.wg.barrier(i32 2, i32 5, i32 1)
  %j0 = add i32 %gid, 1
  %j = urem i32 %j0, {n}
  %t2 = getelementptr inbounds i32, i32 addrspace(3)* %tg, i32 %j
  %w = load i32, i32 addrspace(3)* %t2, align 4
  %q = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %gid
  store i32 %w, i32 addrspace(1)* %q, align 4
  ret void""", extra_params="i32 addrspace(3)* %tg", extra_md=[tg_md])
    assert m.kernels["k"].args[2].kind == "threadgroup"
    r = run(m, dispatch(n, threadgroup_memory={0: 4 * n}))
    assert bugs(r) == []
    if r.buffers_out:
        assert list(np.frombuffer(r.buffers_out[0], np.int32)) == [(i + 1) % n for i in range(n)]


def test_data_only_integer_overflow_is_suspect(engine):
    """nsw overflow whose result is only stored wraps on hardware (MLX int64 sum over extreme
    values): SUSPECT, never DEFINITE."""
    m = kernel("""  %p = getelementptr inbounds i32, i32 addrspace(1)* %in, i32 %gid
  %x = load i32, i32 addrspace(1)* %p, align 4
  %v = add nsw i32 %x, 2147483647
  %q = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %gid
  store i32 %v, i32 addrspace(1)* %q, align 4
  ret void""")
    r = run(m, dispatch(4))
    assert bugs(r) == []
    assert {f.kind for f in r.findings if f.tier == SUSPECT} == {"int-overflow"}


def test_integer_overflow_into_an_address_is_definite(engine):
    """Control: the same overflow used as an address is a real bug."""
    m = kernel("""  %p = getelementptr inbounds i32, i32 addrspace(1)* %in, i32 %gid
  %x = load i32, i32 addrspace(1)* %p, align 4
  %v = add nsw i32 %x, 2147483647
  %i = and i32 %v, 3
  %q = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %i
  store i32 1, i32 addrspace(1)* %q, align 4
  ret void""")
    r = run(m, dispatch(4))
    assert "int-overflow" in {k for k, _, _ in bugs(r)}


@pytest.mark.gpu
@pytest.mark.toolchain
def test_gpu_validation_with_stale_inputs_is_suspect():
    """Merge-sort replay: a data-dependent index computed from a buffer whose snapshot is not the
    data the real run saw can go out of bounds in the replay only. Such GPU findings must stay
    SUSPECT; with exact inputs the same kernel is clean."""
    from airlean.gpu.check import check_dispatches
    src = """#include <metal_stdlib>
using namespace metal;
kernel void k(device const uint* idx [[buffer(0)]], device const float* x [[buffer(1)]],
              device float* o [[buffer(2)]], uint i [[thread_position_in_grid]]) {
    o[i] = x[idx[i]];
}"""
    n = 64
    good = np.arange(n, dtype=np.uint32)[::-1].copy()
    stale = np.full(n, 1 << 20, dtype=np.uint32)        # what an invalid snapshot might hold

    def disp(idx, valid):
        return Dispatch(kernel="k", dispatch_kind="threads", grid=(n, 1, 1),
                        threads_per_threadgroup=(n, 1, 1), source=src,
                        buffers=[BufferBinding(0, 4 * n, data=idx.tobytes(), data_valid=valid,
                                               buffer_id="idx"),
                                 BufferBinding(1, 4 * n, data=bytes(4 * n), data_valid=True,
                                               buffer_id="x"),
                                 BufferBinding(2, 4 * n, data=bytes(4 * n), data_valid=True,
                                               buffer_id="o")])
    (bad,) = check_dispatches([disp(stale, False)], repeats=0)
    assert [f for f in bad.findings if f.tier == CONFIRMED] == []
    (ok,) = check_dispatches([disp(good, True)], repeats=0)
    assert ok.findings == []


def test_only_the_recorded_launch_is_analysed(engine):
    """Synthetic sweeps ran kernels with made-up launch sizes and found races the host never
    creates. The verdict follows the recorded grid: 32 threads write 32 slots (clean); the same
    kernel launched with 64 threads would race (control)."""
    m = kernel("""  %i = and i32 %gid, 31
  %q = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %i
  store i32 %gid, i32 addrspace(1)* %q, align 4
  ret void""")
    assert bugs(run(m, dispatch(32))) == []
    assert "race" in {k for k, _, _ in bugs(run(m, dispatch(64)))}


def test_unsupported_pipeline_is_not_analysed():
    """Apple MPS pipelines built with linked visible functions (origin "(unsupported)"): the
    recorder and the interpreter do not model them, so they are reported as not analysed instead
    of being interpreted (they gave DEFINITE misaligned findings)."""
    from airlean.engine.pipeline import analyze_dispatch
    d = dispatch(4, source="kernel void k() {}", origin="rec:pid=7 mps (unsupported)")
    rep = analyze_dispatch(d, None)
    assert rep.ll is None and rep.unsupported.startswith("pipeline not modelled")
    assert [f for f in rep.findings if f.tier in (CONFIRMED, DEFINITE)] == []


def test_indirect_dispatch_with_unknown_grid_is_not_analysed():
    """An indirect dispatch whose arguments the GPU wrote (dispatch_kind "indirect", grid not
    recorded) was interpreted on a made-up grid; any finding of that run is unfounded."""
    from airlean.engine.pipeline import analyze_dispatch
    from airlean.hazard.access import access_sets
    d = dispatch(4, source="kernel void k(device float *a [[buffer(0)]], uint i [[thread_position_in_grid]]) "
                           "{ a[i] = 1; }", origin="rec:pid=7 indirect(unresolved)")
    d.dispatch_kind = "indirect"
    rep = analyze_dispatch(d, None)
    assert rep.ll is None and rep.unsupported.startswith("grid not known") and rep.findings == []
    assert access_sets(d).error == "pipeline not modelled"


def test_unsupported_launch_is_not_represented_by_a_modelled_one():
    """A Metal 4 launch bound at an address no buffer has looked like an analysed launch of
    the same kernel and shape, and was counted as covered by it."""
    from airlean.engine.pipeline import launch_signature
    a, b = dispatch(4, origin="rec:pid=7 mtl4"), dispatch(4, origin="rec:pid=7 mtl4 unknown-gpu-address(unsupported)")
    assert launch_signature(a) != launch_signature(b)
    assert launch_signature(a) == launch_signature(dispatch(4, origin="rec:pid=8"))


# --------------------------------------------------------------------------- inter-dispatch
_HZ_SRC = """#include <metal_stdlib>
using namespace metal;
struct Args { device float* p; };
kernel void hz_writer(device float* x [[buffer(0)]], uint i [[thread_position_in_grid]]) {
    x[i] = float(i);
}
kernel void hz_copy(device const float* y [[buffer(0)]], device float* z [[buffer(1)]],
                    uint i [[thread_position_in_grid]]) { z[i] = y[i]; }
kernel void hz_argbuf(constant Args& a [[buffer(0)]], device float* z [[buffer(1)]],
                      uint i [[thread_position_in_grid]]) { a.p[i] = z[i]; }
"""


def _writer_then(tb, kernel, bufs):
    """hz_writer writes X, then `kernel` runs with `bufs` in the same concurrent encoder with no
    barrier between them."""
    for name in ("X", *[b for b in bufs if b != "X"]):
        tb.buffer(name)
    tb.e(ev="cb", cb=1, q=100, unretained=1)
    tb.e(ev="enc", enc=10, cb=1, kind="compute", concurrent=True)
    w = tb.dispatch(10, 1, "hz_writer", ["X"])
    r = tb.dispatch(10, 1, kernel, bufs)
    for d in (w, r):
        d.source = _HZ_SRC
    tb.e(ev="end", enc=10, cb=1)
    tb.e(ev="commit", cb=1)
    return r


@pytest.mark.toolchain
@pytest.mark.parametrize("bufs,race", [(["Y", "Z", "X"], False), (["Y", "X"], True)])
def test_stale_binding_at_an_undeclared_index_is_not_a_race(tmp_path, bufs, race):
    """Metal keeps encoder state: MLX recordings list buffers at indices the kernel does not
    declare (X at index 2 of a two-argument kernel). Such a binding is not an access; the
    control binds X at the written argument 1."""
    tb = TraceBuilder(tmp_path)
    _writer_then(tb, "hz_copy", bufs)
    assert [x.details["buffer"] for x in _races(tb.findings())] == (["X"] if race else [])


@pytest.mark.toolchain
@pytest.mark.parametrize("holder,race", [(2, False), (0, True)])
def test_pointer_fixup_in_an_undeclared_holder_is_unreachable(tmp_path, holder, race):
    """MLX test_blas: 8 bytes in a stale binding (index 2, not an argument of the kernel) looked
    like the GPU address of X. A kernel cannot load a pointer from a binding it does not
    declare, so X is not reached; the control stores the pointer in the argument buffer."""
    tb = TraceBuilder(tmp_path)
    r = _writer_then(tb, "hz_argbuf", ["A", "Z", "H", "X"])
    r.buffers = [b for b in r.buffers if b.buffer_id != "X"]
    r.resources = [BufferBinding(index=-1, length=4096, buffer_id="X", alloc_length=4096)]
    r.pointer_fixups = [{"in": "buffer", "index": holder, "offset": 0, "target": "X",
                         "target_offset": 0}]
    assert [x.details["buffer"] for x in _races(tb.findings())] == (["X"] if race else [])


# --------------------------------------------------------------------------- GPU replay
def test_gpu_validation_on_unchained_inputs_is_suspect(monkeypatch):
    """GPU-free form of the merge-sort pattern below, with a stubbed replay: the second dispatch
    reads B, written earlier in the same command buffer (its snapshot is invalid). Only when the
    first dispatch replayed on exact inputs are its outputs chained into B and a validation
    error CONFIRMED; otherwise it stays SUSPECT."""
    from airlean.gpu.check import check_dispatches
    from airlean.gpu.runner import GpuResult
    from airlean.hazard import Op, Trace
    msg = ("Invalid Metal usage: Invalid load in 'device' or 'constant' address space at offset "
           '1048576, executing compute function: "k2"')

    def fake_run(d, *, validation=False, **_kw):
        if validation and d.kernel == "k2":
            return GpuResult(status="validation", validation_messages=[msg])
        return GpuResult(buffers_out={b.index: bytes(b.length) for b in d.buffers})
    monkeypatch.setattr("airlean.gpu.runner.run_on_gpu", fake_run)

    def tiers(a_valid):
        a = BufferBinding(0, 16, data=bytes(16), data_valid=a_valid, buffer_id="A")
        b = BufferBinding(1, 16, data=bytes(16), data_valid=True, buffer_id="B")
        b2 = BufferBinding(0, 16, data=bytes(16), data_valid=False, buffer_id="B")
        ds = [Dispatch(kernel=k, dispatch_kind="threads", grid=(4, 1, 1),
                       threads_per_threadgroup=(4, 1, 1), source="//", pid=7, seq=i,
                       command_buffer=1, buffers=bufs)
              for i, (k, bufs) in enumerate([("k1", [a, b]), ("k2", [b2])])]
        events = {(7, 0): Trace(7, 0, ops=[Op(i, 7, 0, 1, "dispatch", seq=i) for i in range(2)])}
        _c1, c2 = check_dispatches(ds, repeats=0, workers=1, events=events)
        return [(f.kind, f.tier) for f in c2.findings]

    assert tiers(a_valid=False) == [("oob-read", SUSPECT)]
    assert tiers(a_valid=True) == [("oob-read", CONFIRMED)]


def test_fast_tanh_and_fast_exp_ulp_bounds_avoid_false_definite(engine, monkeypatch):
    """M4 measured fast_tanh deviates by up to 19,270 ULP and fast_exp by up to 63.3 ULP.
    An fptosi/fcmp derived from fast_tanh or from fast_exp within the 128-ULP error band
    must never produce a DEFINITE finding; a clearly out-of-bounds fast_exp still stays DEFINITE."""
    # Disable host math tables so SpecUlp's 128-ULP bound is exercised on both FTZ (M4) and
    # non-FTZ (M6 AIRLMT03) hosts.
    monkeypatch.setenv("AIRLEAN_NO_HOST_TABLES", "1")
    # fast_tanh(0.55) ~ 0.50052 -> * 8.0 ~ 4.004: must NOT be DEFINITE (fast_tanh error is unbounded)
    m_tanh = kernel(
        """  %p = getelementptr inbounds i32, i32 addrspace(1)* %in, i32 %gid
  %fb = bitcast i32 addrspace(1)* %p to float addrspace(1)*
  %x = load float, float addrspace(1)* %fb, align 4
  %t = call float @air.fast_tanh.f32(float %x)
  %s = fmul float %t, 8.000000e+00
  %idx = fptosi float %s to i32
  %q = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %idx
  store i32 %gid, i32 addrspace(1)* %q, align 4
  ret void""",
        decls="declare float @air.fast_tanh.f32(float)\n",
    )
    inp_tanh = np.array([0.55, 0.0, 0.0, 0.0], dtype=np.float32).view(np.int32)
    r_tanh = run(m_tanh, dispatch(4, inp=inp_tanh))
    assert bugs(r_tanh) == [], r_tanh.findings
    assert any(f.kind == "oob-write" and f.tier == SUSPECT for f in r_tanh.findings), r_tanh.findings

    # fast_exp(x) near 4.0 (within 128 ULP of 4.0): must NOT be DEFINITE, while exp(5.0) (~148) is DEFINITE
    m_exp = kernel(
        """  %p = getelementptr inbounds i32, i32 addrspace(1)* %in, i32 %gid
  %fb = bitcast i32 addrspace(1)* %p to float addrspace(1)*
  %x = load float, float addrspace(1)* %fb, align 4
  %e = call float @air.fast_exp.f32(float %x)
  %idx = fptosi float %e to i32
  %q = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %idx
  store i32 %gid, i32 addrspace(1)* %q, align 4
  ret void""",
        decls="declare float @air.fast_exp.f32(float)\n",
    )
    # ln(4) + 1e-6 -> exp ~ 4.000004 (within 128 ULP of 4.0, where 1 ULP at 4.0 is 4.77e-7 -> 128 ULP = 6.1e-5)
    inp_edge = np.array([1.386296, 0.0, 0.0, 0.0], dtype=np.float32).view(np.int32)
    r_edge = run(m_exp, dispatch(4, inp=inp_edge))
    assert bugs(r_edge) == [], r_edge.findings
    assert any(f.kind == "oob-write" and f.tier == SUSPECT for f in r_edge.findings), r_edge.findings

    inp_far = np.array([5.0, 0.0, 0.0, 0.0], dtype=np.float32).view(np.int32)
    r_far = run(m_exp, dispatch(4, inp=inp_far))
    assert any(f.kind == "oob-write" and f.tier == DEFINITE for f in r_far.findings), r_far.findings


def test_suspect_race_load_taints_downstream_value(engine):
    """A plain load that hits a SUSPECT race (e.g. an intra-SIMD-group race) must taint its
    loaded register so a downstream fault derived from that racy read stays SUSPECT, never DEFINITE."""
    # Lane 0 writes out[0] = 100, Lane 1 reads out[0] (same SIMD group -> SUSPECT tg_sg race)
    # and indexes out[v]. On Apple GPUs warp-synchronous scheduling may observe a different value
    # than the sequential interpreter, so the downstream OOB must not be DEFINITE.
    m = kernel("""  %p0 = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 0
  %is0 = icmp eq i32 %gid, 0
  br i1 %is0, label %w, label %r
w:
  store i32 100, i32 addrspace(1)* %p0, align 4
  ret void
r:
  %v = load i32, i32 addrspace(1)* %p0, align 4
  %q = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %v
  store i32 1, i32 addrspace(1)* %q, align 4
  ret void""")
    r = run(m, dispatch(4, out=np.zeros(4, np.int32)))
    assert bugs(r) == [], r.findings
    assert any(f.kind == "oob-write" and f.tier == SUSPECT for f in r.findings), r.findings


@pytest.mark.toolchain
def test_threadgroup_scope_fence_orders_intra_tg_memory(tmp_path):
    """Intra-threadgroup message passing ordered by thread_scope_threadgroup fence + atomics
    must not report a DEFINITE race; the relaxed-only buggy twin still reports a DEFINITE race."""
    from airlean.air.compile import compile_metal

    src = tmp_path / "tg_fence_mp.metal"
    src.write_text(
        "#include <metal_stdlib>\nusing namespace metal;\n"
        "kernel void tg_mp_fixed(device int *out [[buffer(0)]], uint lid [[thread_position_in_threadgroup]]) {\n"
        "  threadgroup int data[1];\n"
        "  threadgroup atomic_int flag;\n"
        "  if (lid == 0u) atomic_store_explicit(&flag, 0, memory_order_relaxed);\n"
        "  threadgroup_barrier(mem_flags::mem_threadgroup);\n"
        "  if (lid == 0u) {\n"
        "    data[0] = 42;\n"
        "    atomic_thread_fence(mem_flags::mem_threadgroup, memory_order_seq_cst, thread_scope_threadgroup);\n"
        "    atomic_store_explicit(&flag, 1, memory_order_relaxed);\n"
        "  } else if (lid == 32u) {\n"
        "    while (atomic_load_explicit(&flag, memory_order_relaxed) == 0) {}\n"
        "    atomic_thread_fence(mem_flags::mem_threadgroup, memory_order_seq_cst, thread_scope_threadgroup);\n"
        "    out[0] = data[0];\n"
        "  }\n"
        "}\n"
        "kernel void tg_mp_buggy(device int *out [[buffer(0)]], uint lid [[thread_position_in_threadgroup]]) {\n"
        "  threadgroup int data[1];\n"
        "  threadgroup atomic_int flag;\n"
        "  if (lid == 0u) atomic_store_explicit(&flag, 0, memory_order_relaxed);\n"
        "  threadgroup_barrier(mem_flags::mem_threadgroup);\n"
        "  if (lid == 0u) {\n"
        "    data[0] = 42;\n"
        "    atomic_store_explicit(&flag, 1, memory_order_relaxed);\n"
        "  } else if (lid == 32u) {\n"
        "    while (atomic_load_explicit(&flag, memory_order_relaxed) == 0) {}\n"
        "    out[0] = data[0];\n"
        "  }\n"
        "}\n"
    )
    ll = compile_metal(src)

    def _d(name):
        return Dispatch(
            kernel=name,
            dispatch_kind="threads",
            grid=(64, 1, 1),
            threads_per_threadgroup=(64, 1, 1),
            buffers=[BufferBinding(0, 16, data=bytes(16), data_valid=True, buffer_id="out")],
        )

    r_fix = leanstageb.run_dispatch(ll, _d("tg_mp_fixed"))
    assert r_fix.unsupported is None, r_fix.unsupported
    assert bugs(r_fix) == [], r_fix.findings

    r_bug = leanstageb.run_dispatch(ll, _d("tg_mp_buggy"))
    assert r_bug.unsupported is None, r_bug.unsupported
    assert any(f.kind == "race" and f.tier == DEFINITE for f in r_bug.findings), r_bug.findings


def test_buffer_named_benign_does_not_dismiss_real_race():
    """dismiss_benign_races must rely on Lean's details['benign'] flag, never on substring
    matching 'benign' in the finding message (which can contain a buffer name)."""
    from types import SimpleNamespace

    from airlean.analyze import Analysis, dismiss_benign_races
    from airlean.dispatch import Finding

    d = dispatch(4)
    real_race = Finding(
        kind="race", tier=SUSPECT, kernel="k", line=10,
        message="data race on benign[0]: write at line 10 vs read at line 12",
        details={"source": "sem"},
    )
    benign_race = Finding(
        kind="race", tier=SUSPECT, kernel="k", line=20,
        message="write at line 20 vs write at line 20 on out[0]",
        details={"source": "sem", "benign": True},
    )
    out = Analysis(findings=[real_race, benign_race])
    rep = SimpleNamespace(dispatch=d, findings=[real_race, benign_race], details={}, unsupported=None, error=None)
    dismiss_benign_races(out, [d], [rep])
    assert out.findings == [real_race]
    assert out.dismissed == [benign_race]


def test_noninterference_shared_mtlbuffer_sibling_views_no_fp():
    """Two read-only views sharing one MTLBuffer (`x.chunk(2)`) must not produce a false
    CONFIRMED outside-view-read when the kernel reads both views."""
    import numpy as np

    from airlean.dispatch import BufferBinding, Dispatch
    from airlean.gpu.noninterference import check_dispatch_noninterference
    from airlean.gpu.runner import GpuResult

    buf = np.arange(8, dtype=np.int32).tobytes()
    out = np.zeros(4, dtype=np.int32).tobytes()
    d = Dispatch(
        kernel="chunk2_sum_k",
        buffers=[
            BufferBinding(index=0, buffer_id="0xbuf", offset=0, length=32, data=buf, data_valid=True),
            BufferBinding(index=1, buffer_id="0xbuf", offset=16, length=16, data=buf[16:], data_valid=True),
            BufferBinding(index=2, buffer_id="0xout", offset=0, length=16, data=out, data_valid=True),
        ],
        extra={
            "views": {
                0: [{"offset": 0, "shape": [4], "strides": [4], "itemsize": 4, "dtype": "int32"}],
                1: [{"offset": 16, "shape": [4], "strides": [4], "itemsize": 4, "dtype": "int32"}],
            }
        },
    )
    arr = np.frombuffer(buf, dtype=np.int32)
    inputs = {0: buf, 1: buf[16:], 2: out}
    plain_out = {0: buf, 1: buf[16:], 2: (arr[:4] + arr[4:8]).tobytes()}

    def _run(_rd, ins, **_kw):
        a = np.frombuffer(ins[0], dtype=np.int32)[:4]
        b = np.frombuffer(ins[1], dtype=np.int32)[:4]
        return GpuResult(status="ok", buffers_out={0: ins[0], 1: ins[1], 2: (a + b).tobytes()})

    assert check_dispatch_noninterference(d, inputs, plain_out, inputs_exact=True, run_fn=_run) == []


def test_spec_ulp_fast_math_flags_and_exp_domain_cap_definite(engine, monkeypatch):
    """SpecUlp interval propagation rejects `reassoc`/`afn` on fbin (and `arcp`/`fast` on fdiv),
    and rejects `fast_exp` near the overflow/underflow boundary (|x| > 87.0 for float32)."""
    monkeypatch.setenv("AIRLEAN_NO_HOST_TABLES", "1")
    def _fbin_kernel(op_line: str):
        return kernel(
            f"""  %p = getelementptr inbounds i32, i32 addrspace(1)* %in, i32 %gid
  %fb = bitcast i32 addrspace(1)* %p to float addrspace(1)*
  %x = load float, float addrspace(1)* %fb, align 4
  %e = call float @air.fast_exp.f32(float %x)
  {op_line}
  %idx = fptosi float %y to i32
  %q = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %idx
  store i32 %gid, i32 addrspace(1)* %q, align 4
  ret void""",
            decls="declare float @air.fast_exp.f32(float)\n",
        )

    inp5 = np.array([5.0, 0.0, 0.0, 0.0], dtype=np.float32).view(np.int32)
    # Plain IEEE fadd on SpecUlp interval stays DEFINITE
    r_ieee = run(_fbin_kernel("%y = fadd float %e, 1.000000e+00"), dispatch(4, inp=inp5))
    assert any(f.kind == "oob-write" and f.tier == DEFINITE for f in r_ieee.findings), r_ieee.findings

    # `reassoc` and `afn` reject interval propagation -> SUSPECT, never DEFINITE
    for flagged in (
        "%y = fadd reassoc float %e, 1.000000e+00",
        "%y = fmul afn float %e, 2.000000e+00",
        "%y = fdiv arcp float %e, 2.000000e+00",
    ):
        r_fl = run(_fbin_kernel(flagged), dispatch(4, inp=inp5))
        assert bugs(r_fl) == [], (flagged, r_fl.findings)
        assert any(f.kind == "oob-write" and f.tier == SUSPECT for f in r_fl.findings), (flagged, r_fl.findings)

    # `fast_exp` outside safe domain (x = 88.0 > 87.0) must not collapse to DEFINITE
    m_dom = kernel(
        """  %p = getelementptr inbounds i32, i32 addrspace(1)* %in, i32 %gid
  %fb = bitcast i32 addrspace(1)* %p to float addrspace(1)*
  %x = load float, float addrspace(1)* %fb, align 4
  %e = call float @air.fast_exp.f32(float %x)
  %gt = fcmp ogt float %e, 0.000000e+00
  br i1 %gt, label %hit, label %done
hit:
  %q = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 100
  store i32 %gid, i32 addrspace(1)* %q, align 4
  ret void
done:
  ret void""",
        decls="declare float @air.fast_exp.f32(float)\n",
    )
    inp_big = np.full(4, 88.0, dtype=np.float32).view(np.int32)
    r_big = run(m_dom, dispatch(4, inp=inp_big))
    assert bugs(r_big) == [], r_big.findings
    assert any(f.kind == "oob-write" and f.tier == SUSPECT for f in r_big.findings), r_big.findings


def test_tainted_race_use_stays_suspect(engine):
    """BUG184: a deferred racing read whose propagation is tainted (e.g. multiplied by an
    unknown generated input that could be 0) must stay SUSPECT, not DEFINITE."""
    m = kernel("""  %c = icmp eq i32 %gid, 0
  br i1 %c, label %w, label %r
w:
  store i32 7, i32 addrspace(1)* %out, align 4
  br label %done
r:
  %c32 = icmp eq i32 %gid, 32
  br i1 %c32, label %read, label %done
read:
  %v = load i32, i32 addrspace(1)* %out, align 4
  %g = load i32, i32 addrspace(1)* %in, align 4
  %m = mul i32 %v, %g
  %q = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 1
  store i32 %m, i32 addrspace(1)* %q, align 4
  br label %done
done:
  ret void""")
    bufs = [
        BufferBinding(0, 64 * 4, data=bytes(64 * 4), data_valid=True, buffer_id="out"),
        BufferBinding(1, 64 * 4, data=None, data_valid=False, buffer_id="in"),
    ]
    r = run(m, dispatch(64, buffers=bufs))
    assert bugs(r) == [], r.findings
    assert any(f.kind == "race" and f.tier == SUSPECT for f in r.findings), r.findings


def test_failed_cmpxchg_with_tainted_cmp_taints_success_bit(engine):
    """BUG186: when a `cmpxchg` fails with a non-exact compare operand, the success bit
    (`extractvalue %res, 1`) is tainted so a branch on it cannot yield DEFINITE OOB."""
    m = kernel("""  %cmp = load i32, i32 addrspace(1)* %in, align 4
  %res = cmpxchg i32 addrspace(1)* %out, i32 %cmp, i32 9 monotonic monotonic
  %ok = extractvalue { i32, i1 } %res, 1
  br i1 %ok, label %done, label %fail
fail:
  %q = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 100
  store i32 1, i32 addrspace(1)* %q, align 4
  br label %done
done:
  ret void""")
    bufs = [
        BufferBinding(0, 16, data=np.full(4, 123, dtype=np.int32).tobytes(), data_valid=True, buffer_id="out"),
        BufferBinding(1, 16, data=None, data_valid=False, buffer_id="in"),
    ]
    r = run(m, dispatch(1, buffers=bufs))
    assert bugs(r) == [], r.findings
    assert any(f.kind == "oob-write" and f.tier == SUSPECT for f in r.findings), r.findings


def test_vector_fmul_by_zero_with_uninit_stays_suspect(engine):
    """BUG187: vector `<2 x float>` `fmul` by `0.0` with an uninitialised operand taints the
    uninit shadow (as scalar `fmul` does), so storing it stays SUSPECT."""
    m = kernel("""  %a = alloca <2 x float>, align 8
  %v = load <2 x float>, <2 x float>* %a, align 8
  %z = fmul <2 x float> <float 0.0, float 0.0>, %v
  %q = bitcast i32 addrspace(1)* %out to <2 x float> addrspace(1)*
  store <2 x float> %z, <2 x float> addrspace(1)* %q, align 8
  ret void""")
    r = run(m, dispatch(2))
    assert bugs(r) == [], r.findings
    assert any(f.kind == "uninit-read" and f.tier == SUSPECT for f in r.findings), r.findings


def test_half_subnormal_rcp_is_approximate(engine, monkeypatch):
    """BUG188: `fdiv half x, c` with folded half subnormal power-of-two divisor (`2^-16`,
    whose reciprocal overflows `half`) is approximate, so a branch on its result stays SUSPECT."""
    monkeypatch.setenv("AIRLEAN_NO_HOST_TABLES", "1")
    m = kernel(
        """  %p = bitcast i32 addrspace(1)* %in to half addrspace(1)*
  %x = load half, half addrspace(1)* %p, align 2
  %y = fdiv half %x, 0xH0100
  %gt = fcmp ogt half %y, 0xH0000
  br i1 %gt, label %hit, label %done
hit:
  %q = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 100
  store i32 %gid, i32 addrspace(1)* %q, align 4
  ret void
done:
  ret void"""
    )
    # half bit pattern 0x3C00 = 1.0h; dividing by folded constant 0xH0100 (2^-16)
    inp = np.array([0x3C00, 0, 0, 0, 0, 0, 0, 0], dtype=np.uint16).view(np.int32)
    r = run(m, dispatch(1, inp=inp))
    assert bugs(r) == [], r.findings
    assert any(f.kind == "oob-write" and f.tier == SUSPECT for f in r.findings), r.findings


def test_cross_tg_device_coherent_atomic_pair_is_not_a_bug(engine):
    """P0-2: cross-threadgroup `air.{store,load}.device_coherent.*` have device scope (2), not
    threadgroup scope (1), so matching-location same-size coherent pairs must not report a race."""
    tg_md = '!{i32 2, !"air.threadgroup_position_in_grid", !"air.arg_type_name", !"uint", !"air.arg_name", !"tg"}'
    decls = (
        "declare void @air.store.device_coherent.i32(i32, i32 addrspace(1)*, i32, i32)\n"
        "declare i32 @air.load.device_coherent.i32(i32 addrspace(1)*, i32, i32)\n"
    )
    m = kernel(
        """  %is0 = icmp eq i32 %tg, 0
  br i1 %is0, label %w, label %r
w:
  %c0 = icmp eq i32 %gid, 0
  br i1 %c0, label %do_w, label %done
do_w:
  call void @air.store.device_coherent.i32(i32 42, i32 addrspace(1)* %out, i32 0, i32 1)
  br label %done
r:
  %c32 = icmp eq i32 %gid, 32
  br i1 %c32, label %do_r, label %done
do_r:
  %v = call i32 @air.load.device_coherent.i32(i32 addrspace(1)* %out, i32 0, i32 1)
  %p1 = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 1
  store i32 %v, i32 addrspace(1)* %p1, align 4
  br label %done
done:
  ret void""",
        extra_params="i32 %tg",
        extra_md=(tg_md,),
        decls=decls,
    )
    d = Dispatch(
        kernel="k",
        dispatch_kind="threadgroups",
        grid=(2, 1, 1),
        threads_per_threadgroup=(32, 1, 1),
        buffers=[
            BufferBinding(0, 16, data=bytes(16), data_valid=True, buffer_id="out"),
            BufferBinding(1, 16, data=bytes(16), data_valid=True, buffer_id="in"),
        ],
    )
    r = run(m, d)
    assert bugs(r) == [], r.findings


def test_valid_release_sequence_rmw_to_tg_acquire_is_not_a_bug(engine):
    """P0-1: valid release sequence (TG 0 device release store -> TG 1 lane 0 device relaxed RMW ->
    TG 1 lane 32 threadgroup acquire load) must not be falsely confirmed as a race."""
    tg_md = '!{i32 2, !"air.threadgroup_position_in_grid", !"air.arg_type_name", !"uint", !"air.arg_name", !"tg"}'
    lid_md = '!{i32 3, !"air.thread_position_in_threadgroup", !"air.arg_type_name", !"uint", !"air.arg_name", !"lid"}'
    decls = (
        "declare void @air.atomic.global.store.i32(i32 addrspace(1)*, i32, i32, i32, i32, i1)\n"
        "declare i32 @air.atomic.global.add.i32(i32 addrspace(1)*, i32, i32, i32, i32, i1)\n"
        "declare i32 @air.atomic.global.load.i32(i32 addrspace(1)*, i32, i32, i32, i1)\n"
    )
    m = kernel(
        """  %flag = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 1
  %dst = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 2
  %is0 = icmp eq i32 %tg, 0
  br i1 %is0, label %tg0, label %tg1
tg0:
  %l0 = icmp eq i32 %lid, 0
  br i1 %l0, label %pub, label %done
pub:
  store i32 42, i32 addrspace(1)* %out, align 4
  call void @air.atomic.global.store.i32(i32 addrspace(1)* %flag, i32 1, i32 3, i32 2, i32 1, i1 false)
  br label %done
tg1:
  %r0 = icmp eq i32 %lid, 0
  br i1 %r0, label %rmw, label %chk32
rmw:
  %old = call i32 @air.atomic.global.add.i32(i32 addrspace(1)* %flag, i32 1, i32 0, i32 2, i32 1, i1 false)
  br label %done
chk32:
  %r32 = icmp eq i32 %lid, 32
  br i1 %r32, label %acq, label %done
acq:
  %f = call i32 @air.atomic.global.load.i32(i32 addrspace(1)* %flag, i32 2, i32 2, i32 1, i1 false)
  %ok = icmp eq i32 %f, 2
  br i1 %ok, label %rd, label %done
rd:
  %v = load i32, i32 addrspace(1)* %out, align 4
  store i32 %v, i32 addrspace(1)* %dst, align 4
  br label %done
done:
  ret void""",
        extra_params="i32 %tg, i32 %lid",
        extra_md=(tg_md, lid_md),
        decls=decls,
    )
    d = Dispatch(
        kernel="k",
        dispatch_kind="threadgroups",
        grid=(2, 1, 1),
        threads_per_threadgroup=(64, 1, 1),
        buffers=[
            BufferBinding(0, 32, data=bytes(32), data_valid=True, buffer_id="out"),
            BufferBinding(1, 32, data=bytes(32), data_valid=True, buffer_id="in"),
        ],
    )
    r = run(m, d)
    assert bugs(r) == [], r.findings
