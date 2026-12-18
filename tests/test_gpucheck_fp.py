"""Stage A (airlean.gpucheck): paths by which a validation or nondeterminism finding could be
CONFIRMED for something the recorded launch never did. GPU-free: the GPU runs are stubbed."""
from __future__ import annotations

import sys
import textwrap
from pathlib import Path

import pytest

from airlean import gpucheck
from airlean.dispatch import CONFIRMED, SUSPECT, BufferBinding, Dispatch
from airlean.gpu import runner

# AIR without atomics (verdictcheck reads it for the nondeterminism check, AirFacts.atomicsOf)
NO_ATOMICS_LL = str(Path(__file__).parent / "data" / "leandiff" / "k-13b8c9c1b9" / "kernel.ll")


def _disp(kernel="k", seq=0, source="//", fixups=(), buffers=None):
    return Dispatch(kernel=kernel, source=source, seq=seq, dispatch_kind="threads",
                    grid=(4, 1, 1), threads_per_threadgroup=(4, 1, 1),
                    pointer_fixups=list(fixups),
                    buffers=buffers or [BufferBinding(index=0, length=16, data=bytes(16),
                                                      data_valid=True, buffer_id="b")])


def _msg(fn="k", at="offset 16"):
    return (f"Invalid Metal usage: Invalid load in 'device' or 'constant' address space at {at}, "
            f"executing compute function: \"{fn}\"")


# --------------------------------------------------------------------------- late reports

_FAKE_WORKER = """
import json, sys
reports = json.loads(sys.argv[1])           # the stderr text of each job, in order
for n, line in enumerate(sys.stdin):
    req, resp = json.loads(line)
    open(resp, "w").write(json.dumps({"status": "ok", "_stderr": reports[n]}))
    print("done", flush=True)
"""


def _worker(monkeypatch, reports, fresh):
    """A ValidationWorker whose process writes the given stderr text per job; `fresh` stands
    for a replay in a fresh process."""
    import json
    import subprocess

    def start(self):
        self.p = subprocess.Popen([sys.executable, "-c", _FAKE_WORKER, json.dumps(reports)],
                                  stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True, bufsize=1)
        self.ran = set()
    calls = []

    def run_on_gpu(d, **kw):
        calls.append(d.seq)
        return fresh
    monkeypatch.setattr(gpucheck.ValidationWorker, "_start", start)
    monkeypatch.setattr(runner, "run_on_gpu", run_on_gpu)
    return gpucheck.ValidationWorker(), calls


def test_a_late_report_of_the_same_kernel_is_not_confirmed(monkeypatch):
    """The validation layer wrote the report of a replay of kernel k (inexact inputs) after the
    warm worker's drain, so it arrived with the next job, an exact replay of k. A replay in a
    fresh process reports nothing: the report is kept, SUSPECT, and is not this launch's."""
    w, calls = _worker(monkeypatch, ["", _msg() + "\n"], runner.GpuResult())
    try:
        first = w.run(_disp(seq=1))
        assert first.status == "ok" and not first.late
        late = w.run(_disp(seq=2))
    finally:
        w.close()
    assert calls == [2] and late.status == "validation" and late.late
    fs = gpucheck.validation_findings(_disp(seq=2), late, exact=True)
    assert [(f.kind, f.tier) for f in fs] == [("oob-read", SUSPECT)]
    assert "late report" in fs[0].message


def test_a_report_the_fresh_replay_repeats_is_confirmed(monkeypatch):
    fresh = runner.GpuResult(status="validation", validation_messages=[_msg()])
    w, calls = _worker(monkeypatch, ["", _msg() + "\n"], fresh)
    try:
        w.run(_disp(seq=1))
        r = w.run(_disp(seq=2))
    finally:
        w.close()
    assert calls == [2] and r is fresh
    assert [f.tier for f in gpucheck.validation_findings(_disp(seq=2), r, exact=True)] == [CONFIRMED]


def test_reports_that_cannot_be_late_take_no_fresh_replay(monkeypatch):
    # the first job of a process; then a report naming the earlier, other kernel (`about`)
    w, calls = _worker(monkeypatch, [_msg() + "\n", _msg(fn="k") + "\n"], runner.GpuResult())
    try:
        assert w.run(_disp(seq=1)).status == "validation"
        r = w.run(_disp(kernel="other", seq=2))
    finally:
        w.close()
    assert calls == [] and not r.late
    assert [f.tier for f in gpucheck.validation_findings(_disp(kernel="other"), r, exact=True)] == [SUSPECT]


def test_late_messages_do_not_reach_triage(monkeypatch):
    """analyze._validation_verdict promotes interpreter findings on GpuCheck.messages."""
    def validate(self, d, **kw):
        return runner.GpuResult(status="validation", validation_messages=[_msg()], late=True)
    monkeypatch.setattr(runner, "run_on_gpu", lambda d, **kw: runner.GpuResult(buffers_out={0: bytes(16)}))
    monkeypatch.setattr(gpucheck.ValidationWorker, "run", validate)
    monkeypatch.setattr(gpucheck.ValidationWorker, "close", lambda self: None)
    (chk,) = gpucheck.check_dispatches([_disp()], workers=2)
    assert chk.messages == [] and [f.tier for f in chk.findings] == [SUSPECT]


# --------------------------------------------------------------------------- stored pointers

_PTR_SRC = textwrap.dedent("""\
    #include <metal_stdlib>
    using namespace metal;
    struct Args { device float* p; };
    kernel void plain(device const float* y [[buffer(0)]], device float* z [[buffer(1)]],
                      uint i [[thread_position_in_grid]]) { z[i] = y[i] + 1.0f; }
    kernel void argbuf(constant Args& a [[buffer(0)]], device float* z [[buffer(1)]],
                       uint i [[thread_position_in_grid]]) { z[i] = a.p[i] + 1.0f; }
    """)


@pytest.mark.toolchain
@pytest.mark.parametrize("kernel,tier", [("plain", CONFIRMED), ("argbuf", SUSPECT)])
def test_a_gpu_address_report_of_a_kernel_that_loads_pointers_is_suspect(kernel, tier):
    """A stored GPU address the recorder did not resolve is a dead address in the replay: the
    validation layer reports an access "at GPU address" that the real run did not make."""
    d = _disp(kernel=kernel, source=_PTR_SRC)
    val = runner.GpuResult(status="validation",
                           validation_messages=[_msg(fn=kernel, at="GPU address 0x1c0004000")])
    fs = gpucheck.validation_findings(d, val, exact=True)
    assert [f.tier for f in fs] == [tier]
    # a report by offset in a bound buffer is not about a stored pointer
    val = runner.GpuResult(status="validation", validation_messages=[_msg(fn=kernel)])
    assert [f.tier for f in gpucheck.validation_findings(d, val, exact=True)] == [CONFIRMED]


# --------------------------------------------------------------------------- nondeterminism

def _race(monkeypatch, d, outputs):
    """check_dispatches' race findings on d when successive plain runs return `outputs`."""
    runs = iter(outputs)

    def run_on_gpu(dd, **kw):
        if kw.get("validation"):
            return runner.GpuResult()
        return runner.GpuResult(buffers_out=next(runs))
    monkeypatch.setattr(runner, "run_on_gpu", run_on_gpu)
    monkeypatch.setattr(gpucheck, "_ll_of", lambda d: NO_ATOMICS_LL)
    (chk,) = gpucheck.check_dispatches([d], repeats=2, workers=1)
    return [(f.kind, f.tier) for f in chk.findings]


def _two_views(fixups=()):
    """One 32-byte MTLBuffer bound at index 0 (bytes 0-31) and index 1 (bytes 8-31)."""
    return _disp(fixups=fixups, buffers=[
        BufferBinding(index=0, length=32, data=bytes(32), data_valid=True, buffer_id="b"),
        BufferBinding(index=1, offset=8, length=24, data=bytes(24), data_valid=True, buffer_id="b")])


def _run_out(addr: int, extra: int = 0):
    """Outputs of a run whose replay wrote GPU address `addr` at bytes 8-15 of the buffer."""
    a = addr.to_bytes(8, "little")
    buf = bytes(8) + a + bytes([extra]) + bytes(15)
    return {0: buf, 1: buf[8:]}


FIXUP = {"in": "buffer", "index": 0, "offset": 8, "target": "t", "target_offset": 0}


def test_rewritten_pointer_bytes_are_not_a_race(monkeypatch):
    """The runner writes each run's own replay address over a stored pointer in a bound buffer;
    two runs at different addresses are not nondeterminism (both views of the buffer)."""
    d = _two_views([FIXUP])
    assert _race(monkeypatch, d, [_run_out(0x1c0000000), _run_out(0x1d0000000)]) == []
    assert gpucheck._patched_bytes(d) == {0: [(8, 16)], 1: [(0, 8)]}


def test_other_differences_next_to_rewritten_pointers_are_suspect(monkeypatch):
    """A kernel that reads (or copies) a rewritten address can make any output differ."""
    out = _race(monkeypatch, _two_views([FIXUP]), [_run_out(0x1c0000000), _run_out(0x1d0000000, 1)])
    assert out == [("race", SUSPECT)]
    # without stored pointers the same difference is a CONFIRMED race
    assert _race(monkeypatch, _two_views(), [_run_out(0), _run_out(0, 1)]) == [("race", CONFIRMED)]


# --------------------------------------------------------------------------- spurious fixups

_IDX_SRC = textwrap.dedent("""\
    #include <metal_stdlib>
    using namespace metal;
    kernel void ix_uint(device const uint* ix [[buffer(0)]], device float* z [[buffer(1)]],
                        uint i [[thread_position_in_grid]]) { z[ix[i]] = 1.0f; }
    kernel void ix_char(device const char* ix [[buffer(0)]], device float* z [[buffer(1)]],
                        uint i [[thread_position_in_grid]]) { z[((device const uint*)ix)[i]] = 1.0f; }
    kernel void ix_ulong(device const ulong* ix [[buffer(0)]], device float* z [[buffer(1)]],
                         uint i [[thread_position_in_grid]]) { z[ix[i]] = 1.0f; }
    struct Narrow { int n; int k; int s[6]; };          // PyTorch's CatInputParams: int fields only
    kernel void ix_struct(constant Narrow& p [[buffer(0)]], device float* z [[buffer(1)]],
                          uint i [[thread_position_in_grid]]) { z[p.s[i & 3]] = 1.0f; }
    struct Wide { int n; ulong s[3]; };
    kernel void ix_struct_wide(constant Wide& p [[buffer(0)]], device float* z [[buffer(1)]],
                               uint i [[thread_position_in_grid]]) { z[p.s[i & 1]] = 1.0f; }
    """)


@pytest.mark.toolchain
@pytest.mark.parametrize("kernel,tiers", [("ix_uint", []), ("ix_char", [SUSPECT]),
                                          ("ix_ulong", [CONFIRMED]), ("ix_struct", []),
                                          ("ix_struct_wide", [CONFIRMED])])
def test_a_pointer_fixup_in_numeric_data_is_not_rewritten(monkeypatch, kernel, tiers):
    """The recorder lists any 8 bytes equal to a live GPU address as a pointer fixup, also two
    uint32 indices that happen to form one. The interpreter rewrites only fixups in holders that
    can store a pointer (sem.machine._pointer_holder); a replay that rewrote the indices would
    see an out-of-bounds access the real run never made, reported by offset and CONFIRMED.
    A byte holder may be either: its fixup is rewritten, the report only SUSPECT. A struct of
    ints (PyTorch's `cat` parameters: strides 1126400, 256 formed an address) holds no pointer."""
    fix = {"in": "buffer", "index": 0, "offset": 8, "target": "z", "target_offset": 0}
    d = _disp(kernel=kernel, source=_IDX_SRC, fixups=[fix], buffers=[
        BufferBinding(index=0, length=32, data=bytes(32), data_valid=True, buffer_id="ix"),
        BufferBinding(index=1, length=16, data=bytes(16), data_valid=True, buffer_id="z")])

    def run_on_gpu(dd, **kw):
        if not kw.get("validation"):
            return runner.GpuResult(buffers_out={0: bytes(32), 1: bytes(16)})
        if dd.pointer_fixups:   # the rewritten "indices" point far past z
            return runner.GpuResult(status="validation", validation_messages=[_msg(fn=kernel)])
        return runner.GpuResult()
    monkeypatch.setattr(runner, "run_on_gpu", run_on_gpu)
    (chk,) = gpucheck.check_dispatches([d], workers=1)
    assert [f.tier for f in chk.findings] == tiers
    assert chk.dispatch.pointer_fixups == [fix]      # the recorded launch is not modified


@pytest.mark.toolchain
@pytest.mark.parametrize("kernel", ["ix_uint", "ix_char", "ix_ulong", "ix_struct", "ix_struct_wide"])
def test_lean_applies_the_fixups_the_interpreter_applies(kernel):
    """verdictcheck `fixups` (lean/AIRLean/Verdict/Fixups.lean, gpucheck.applied_fixups) against
    the interpreter's rule (machine.applied_fixups of holder_type): every holder kind, a binding
    the kernel does not declare and a fixup without an index."""
    from pathlib import Path

    from air_ref.parse import load_kernel
    from airlean.pipeline import ll_for_dispatch
    from sem_ref.layout import Layout
    from sem_ref.machine import applied_fixups, holder_type
    ll, _how = ll_for_dispatch(_disp(kernel=kernel, source=_IDX_SRC), None)
    m = load_kernel(str(ll), kernel)
    L, kfn = Layout(m), m.functions[kernel]
    types = {ka.location_index: holder_type(L, ka.type_name, L.resolve(kfn.params[ka.index].ty))
             for ka in m.kernels[kernel].args if ka.kind == "buffer"}
    fixups = [{"in": "buffer", "index": i, "offset": 0, "target": "z", "target_offset": 0}
              for i in (0, 1, 5, None)]
    want = [(f["index"], how) for f, how in applied_fixups(fixups, types)]
    got = [(f["index"], how) for f, how in gpucheck.applied_fixups(fixups, Path(ll).read_text(), kernel)]
    assert got == want


def test_pre_offset_exactness_and_samplers_and_before_key():
    """Positive-offset bindings without exact pre-offset bytes, and dispatches with samplers,
    must not be treated as exact; chained pre-offset bytes use ('before', idx) keys that survive
    runner key normalization and IPC serialization."""
    from airlean.gpucheck import Chained

    # Missing data_before on offset > 0 with no chained prefix -> inexact
    d_no_pre = _disp(buffers=[
        BufferBinding(index=0, offset=16, length=16, data=bytes(16), data_valid=True, buffer_id="b0")])
    ins, exact = gpucheck.chained_inputs({}, d_no_pre)
    assert exact is False

    # Chained state covering [0, 32) supplies ('before', 0) and makes offset > 0 exact
    st = Chained(32)
    assert st.write(0, bytes(range(32)))
    state = {(0, 0, 0, "b0"): st}
    d_chained = _disp(buffers=[
        BufferBinding(index=0, offset=16, length=16, data=bytes(16), data_valid=False, buffer_id="b0")])
    ins, exact = gpucheck.chained_inputs(state, d_chained)
    assert exact is True
    assert bytes(ins[0]) == bytes(range(16, 32))
    assert bytes(ins[("before", 0)]) == bytes(range(16))

    # Runner key normalization preserves ('before', idx) across wire serialization
    assert runner._norm_input_key(("before", 0)) == ("before", 0)
    assert runner._norm_input_key(runner._wire_input_key(("before", 0))) == ("before", 0)

    # Dispatches with samplers are inexact (sampler descriptors are not captured)
    d_samp = _disp(buffers=[
        BufferBinding(index=0, offset=0, length=16, data=bytes(16), data_valid=True, buffer_id="b0")])
    d_samp.extra = {"samplers": [{"index": 0}]}
    _ins, exact = gpucheck.chained_inputs({}, d_samp)
    assert exact is False


def test_bundle_run_masks_pointer_fixup_bytes():
    """Repro bundle hashing masks pointer_fixups bytes so per-run GPU addresses do not look racy."""
    from airlean.repro import bundle_run

    L = {
        "bindings": [{"index": 0, "buffer": "b0", "offset": 8, "length": 16}],
        "pointer_fixups": [{"in": "buffer", "index": 0, "offset": 4, "target": "b1", "target_offset": 0}],
    }
    spans = bundle_run._patched_spans(L)
    assert spans == {"b0": [(12, 20)]}
    a = bytearray(24)
    b = bytearray(24)
    a[12:20] = b"\x11" * 8
    b[12:20] = b"\x22" * 8
    assert bundle_run._masked_bytes(memoryview(a), 24, spans["b0"]) == bundle_run._masked_bytes(
        memoryview(b), 24, spans["b0"])
