"""Finding identity and GPU-validation message classification (no GPU needed)."""
from pathlib import Path

import leandiff

from airlean.dispatch import Dispatch, Finding
from airlean.engine.pipeline import code_id, launch_signature, tag_code
from airlean.gpu.check import _parse_validation

# AIR without atomics (verdictcheck reads it for the nondeterminism check, AirFacts.atomicsOf)
NO_ATOMICS_LL = str(leandiff.corpus_dir() / "k-13b8c9c1b9" / "kernel.ll")


def _d(src):
    return Dispatch(kernel="generated_kernel_0", dispatch_kind="threads", grid=(64, 1, 1),
                    threads_per_threadgroup=(64, 1, 1), library_kind="source", source=src)


def test_same_name_different_source_are_different_launches():
    a, b = _d("kernel void generated_kernel_0() {}"), _d("kernel void generated_kernel_0() { }")
    assert code_id(a) != code_id(b)
    assert launch_signature(a) != launch_signature(b)
    assert launch_signature(a) == launch_signature(_d("kernel void generated_kernel_0() {}"))


def test_findings_of_different_sources_are_not_merged():
    fa = tag_code([Finding(kind="race", tier="definite", kernel="generated_kernel_0", message="m", line=7)], _d("a"))[0]
    fb = tag_code([Finding(kind="race", tier="definite", kernel="generated_kernel_0", message="m", line=7)], _d("b"))[0]
    assert fa.key() != fb.key()


def test_stack_overflow_is_its_own_kind():
    msgs = ['Stack Overflow executing compute function: "generated_kernel_0__b72bdb3d7a"']
    assert [v["op"] for v in _parse_validation(msgs)] == ["stack"]
    msgs = ['Stack Overflow executing kernel function: "stack_ovf"']
    assert [(v["op"], v["function"]) for v in _parse_validation(msgs)] == [("stack", "stack_ovf")]
    msgs = ["Invalid load in 'device' address space at offset 2128480, executing compute function"]
    v = _parse_validation(msgs)
    assert v[0]["op"] == "load" and v[0]["offset"] == 2128480
    # macOS 15/26 shader validation format ("Invalid <space> <op> at offset N, executing kernel function")
    msgs26 = [
        'Invalid device store at offset 256, executing kernel function: "canary_oob"',
        'Invalid threadgroup load at offset 68, executing kernel function: "canary_tg_oob_read"',
        'Invalid device atomic access at GPU address 0x1000, executing kernel function: "k"',
    ]
    v26 = _parse_validation(msgs26)
    assert [(x["op"], x["space"], x["offset"], x["address"], x["function"]) for x in v26] == [
        ("store", "device", 256, None, "canary_oob"),
        ("load", "threadgroup", 68, None, "canary_tg_oob_read"),
        ("atomic access", "device", None, "0x1000", "k"),
    ]


def test_live_reports_parses_macos26_unframed_and_macos27_framed():
    from airlean.gpu import live

    sink = live.Reports()
    raw = (
        '2026-12-21 05:03:59 python[1:1] Metal GPU Validation Enabled\n'
        'Invalid device store at offset 256, executing kernel function: "oob_k"\n'
        'buffer: <unnamed>, length:16, resident:Read Write\n'
        '\t* frame #0: oob_k() - /program_source:1:105\n'
        '\n'
        '====================\n'
        'Invalid Metal usage: Invalid load in \'device\' address space at offset 16, '
        'executing compute function: "k2"\n'
        '====================\n'
        'Stack Overflow executing kernel function: "stack_ovf"'
    )
    sink.write(raw.encode())
    sink.flush()
    assert len(sink.reports) == 3
    assert live.kernel_of(sink.reports[0]) == "oob_k"
    assert live.kernel_of(sink.reports[1]) == "k2"
    assert live.kernel_of(sink.reports[2]) == "stack_ovf"


# ---------------------------------------------------------------- validation message corpus

def test_every_message_of_the_corpus_maps_to_its_kind():
    """tests/fixtures/validation_messages.json: real messages (source given per entry), each
    with the one finding kind stage A gives it."""
    import json

    from airlean.gpu.check import validation_kinds
    corpus = json.loads((Path(__file__).parents[1] / "fixtures" / "validation_messages.json").read_text())
    assert {c["kind"] for c in corpus} == {"oob-read", "oob-write", "stack-overflow", "misaligned", "gpu-validation"}
    for c in corpus:
        assert validation_kinds([c["message"]]) == [c["kind"]], c


def test_stage_a_promotes_stack_overflow_and_tensor_alignment_when_exact():
    """Stage A promotes stack-overflow and Metal 4 tensor alignment validation reports to CONFIRMED
    only when inputs are exact, the report names this kernel (or none), and it is not late."""
    from airlean.dispatch import CONFIRMED, SUSPECT
    from airlean.gpu.check import _parse_validation, validation_findings
    from airlean.gpu.runner import GpuResult

    stack_msg = 'Stack Overflow executing compute function: "k"'
    align_msg = (
        'Tensor strides[1]=64 is not aligned to 128 bytes row boundary for element type 25\n'
        'compute function: "k"\n\npipeline: "(null)"'
    )
    assert [(v["op"], v["function"]) for v in _parse_validation([align_msg])] == [("tensor-align", "k")]

    d = _disp(exact=True)
    for msg, want_kind in ((stack_msg, "stack-overflow"), (align_msg, "misaligned")):
        (f_ok,) = validation_findings(d, GpuResult(status="validation", validation_messages=[msg]), exact=True)
        assert (f_ok.kind, f_ok.tier) == (want_kind, CONFIRMED)
        assert f_ok.details["inputs_exact"] is True and f_ok.details["raw"] == [msg]

        (f_inexact,) = validation_findings(d, GpuResult(status="validation", validation_messages=[msg]), exact=False)
        assert (f_inexact.kind, f_inexact.tier) == (want_kind, SUSPECT)

        (f_late,) = validation_findings(d, GpuResult(status="validation", validation_messages=[msg], late=True),
                                        exact=True)
        assert (f_late.kind, f_late.tier) == (want_kind, SUSPECT)

        other = msg.replace('"k"', '"other_kernel"')
        (f_other,) = validation_findings(d, GpuResult(status="validation", validation_messages=[other]), exact=True)
        assert (f_other.kind, f_other.tier) == (want_kind, SUSPECT)


def test_an_unparsed_message_is_never_an_oob_kind():
    from airlean.gpu.check import finding_kind, validation_kinds
    assert validation_kinds([]) == ["gpu-validation"]
    assert validation_kinds(["GPU Validation Error: something new"]) == ["gpu-validation"]
    assert [finding_kind(op) for op in ("?", "", "texture", "loads")] == ["gpu-validation"] * 4


# ---------------------------------------------------------------- triage (c), stubbed GPU

def _oob(off=16, kind="oob-read", alloc="buffer(0)", size=16):
    from airlean.dispatch import SUSPECT
    return Finding(kind=kind, tier=SUSPECT, kernel="k", message="m", line=5,
                   details=dict(alloc=alloc, offset=off, bytes=4, size=size))


def _disp(exact=True, offset=0, origin="", other=None):
    """A launch reading buffer(0) (16 bytes); other: the length of a second buffer(1)."""
    from airlean.dispatch import BufferBinding
    bufs = [BufferBinding(index=0, length=16, offset=offset, buffer_id="1",
                          data=b"\0" * 16 if exact else None, data_valid=exact)]
    if other is not None:
        bufs.append(BufferBinding(index=1, length=other, buffer_id="2", data=b"\0" * other, data_valid=True))
    return Dispatch(kernel="k", dispatch_kind="threads", grid=(4, 1, 1), threads_per_threadgroup=(4, 1, 1),
                    source="//", origin=origin, buffers=bufs)


def _msg(op="load", space="'device' or 'constant'", off=16, fn="k"):
    return (f"Invalid Metal usage: Invalid {op} in {space} address space at offset {off}, "
            f"executing compute function: \"{fn}\"")


def _chk(d, status="validation", msgs=(), exact=True):
    from airlean.gpu.check import GpuCheck
    return GpuCheck(d, status, exact, messages=list(msgs))


def test_validation_verdict_with_a_stubbed_replay(monkeypatch):
    from airlean.analyze import _validation_verdict as V
    from airlean.gpu.runner import GpuResult
    d = _disp()
    assert V(_oob(), d, _chk(d, msgs=[_msg()])) == "confirmed"
    assert V(_oob(), d, _chk(d, msgs=[_msg(off=20)])) is None                  # other offset
    assert V(_oob(), d, _chk(d, msgs=[_msg(op="store")])) is None              # other operation
    assert V(_oob(kind="oob-write"), d, _chk(d, msgs=[_msg(op="store")])) == "confirmed"
    assert V(_oob(), d, _chk(d, msgs=[_msg(space="'threadgroup'")])) is None   # other memory
    assert V(_oob(), d, _chk(d, msgs=["Stack Overflow executing compute function: \"k\""])) is None
    assert V(_oob(alloc="tg0"), d, _chk(d, msgs=[_msg()])) is None             # validation is blind
    assert V(_oob(), d, _chk(d, msgs=[_msg(fn="other")])) is None              # another kernel's report
    d8 = _disp(offset=8)
    assert V(_oob(), d8, _chk(d8, msgs=[_msg(off=24)])) == "confirmed"         # binding offset
    # the report names no buffer: another binding the same offset is past could have made it
    for other, want in ((16, None), (8, None), (17, "confirmed"), (64, "confirmed")):
        d2 = _disp(other=other)
        assert V(_oob(), d2, _chk(d2, msgs=[_msg()])) == want, other
    # a clean replay dismisses only an access outside the whole MTLBuffer
    assert V(_oob(), d, _chk(d, "ok")) == "clean"
    assert V(_oob(size=8), d, _chk(d, "ok")) is None
    assert V(_oob(off=4), d, _chk(d, "ok")) is None
    # stage A's replay was not usable: a new validation replay decides
    calls = []

    def fake_run(dd, **kw):
        calls.append(kw)
        return GpuResult(status="validation", validation_messages=[_msg()])
    monkeypatch.setattr("airlean.gpu.runner.run_on_gpu", fake_run)
    assert V(_oob(), d, _chk(d, "duplicate")) == "confirmed"
    assert V(_oob(), d, _chk(d, msgs=[_msg()], exact=False)) == "confirmed"
    assert V(_oob(), d, None) == "confirmed"
    assert len(calls) == 3 and all(c["validation"] for c in calls)


def test_a_report_naming_another_kernel_is_not_confirmed():
    """A warm validation worker can see a report of its previous replay late (gpucheck
    ValidationWorker): it names that replay's kernel and is not CONFIRMED for this one."""
    from airlean.dispatch import CONFIRMED, SUSPECT
    from airlean.gpu.check import validation_findings
    from airlean.gpu.runner import GpuResult
    d = _disp()

    def tiers(*msgs):
        return [f.tier for f in validation_findings(d, GpuResult(status="validation",
                                                                 validation_messages=list(msgs)), exact=True)]
    assert tiers(_msg()) == tiers(LOAD.format(16)) == [CONFIRMED]
    assert tiers(_msg(fn="other")) == [SUSPECT]
    # the same access reported for both kernels: one report each
    assert tiers(_msg(fn="other"), _msg()) == [SUSPECT, CONFIRMED]


def test_triage_branch_c_promotes_dismisses_or_keeps():
    import types

    from airlean.analyze import Analysis, triage_suspects
    from airlean.dispatch import CONFIRMED, SUSPECT
    from airlean.engine.findings import tier_violation

    def run(chk_status, msgs=(), exact=True, origin="", gpu=True, kind="oob-read"):
        d = _disp(exact=exact, origin=origin)
        f = _oob(kind=kind)
        out = Analysis(findings=[f])
        rep = types.SimpleNamespace(findings=[f], dispatch=d, unsupported=None, error=None)
        triage_suspects(out, [d], [rep], {d.key(): _chk(d, chk_status, msgs)}, gpu=gpu)
        return out, f

    out, f = run("validation", [_msg()])
    assert f.tier == CONFIRMED and out.findings == [f] and out.stats["triage:promoted-gpu"] == 1
    assert tier_violation(f) is None                       # carries the tier guard's evidence
    out, f = run("ok", kind="oob-write")
    assert out.findings == [] and out.dismissed == [f] and "dismissed" in f.details["triage"]
    # validation misses some reads past a buffer (measured): a clean replay keeps a read
    out, f = run("ok")
    assert out.findings == [f] and out.dismissed == [] and f.tier == SUSPECT
    assert f.details["triage"].startswith("kept:") and out.stats["triage:kept-gpu-silent"] == 1
    for kw in (dict(msgs=[_msg(space="'threadgroup'")]), dict(exact=False, msgs=[_msg()]),
               dict(origin="mps (unsupported)", msgs=[_msg()]), dict(gpu=False, msgs=[_msg()])):
        out, f = run("validation", **kw)
        assert out.findings == [f] and f.tier == SUSPECT and "triage" not in f.details, kw


# --------------------------------------------------------------------------- GPU stack frames

LOAD = "Invalid Metal usage: Invalid load in 'device' or 'constant' address space at offset {}, executing compute function"
STORE = "Invalid Metal usage: Invalid store in 'device' address space at offset {}, executing compute function"


def test_validation_report_keeps_its_stack_frame():
    from airlean.gpu.runner import _parse_stderr
    text = "\n".join([LOAD.format(64), "GPU stack trace:", "\t* frame #0: k() - /mlx/kernels/utils.h:545:14",
                      "\t* frame #1: outer() - /mlx/kernels/utils.h:600:3", "MTLBuffer allocated here:",
                      STORE.format(8), LOAD.format(64), "\t* frame #0: k() - /mlx/kernels/utils.h:999:1"])
    v = _parse_validation(_parse_stderr(text))
    # the frame #0 after a message; none for a message without a trace; a repeated report's
    # later trace does not move to another report
    assert [(x["op"], x["frame"]) for x in v] == [
        ("load", "* frame #0: k() - /mlx/kernels/utils.h:545:14"), ("store", None)]


def test_python_tracebacks_on_stderr_are_not_validation_reports():
    """A worker that crashed prints a traceback: its frames, source lines and exception may
    say "out of bounds" or "Invalid device" (it used to become a gpu-validation finding).
    Text after the traceback is read again."""
    from airlean.gpu.runner import _parse_stderr
    text = "\n".join([
        "Traceback (most recent call last):",
        '  File "/x/airlean/gpu/runner.py", line 9, in _execute',
        '    raise ValueError("Invalid device load")',
        "IndexError: index 5 is out of bounds for axis 0 with size 4",
        "",
        "During handling of the above exception, another exception occurred:",
        "",
        "Traceback (most recent call last):",
        '  File "/x/out of bounds.py", line 1, in <module>',
        "RuntimeError: failed assertion in the worker",
        LOAD.format(64), "\t* frame #0: k() - /k.metal:3:1"])
    assert _parse_stderr(text) == [LOAD.format(64), "* frame #0: k() - /k.metal:3:1"]


def test_bfloat_vector_function_constants_and_extra_stderr_markers():
    """Regression for A8: bfloat2/3/4 function constants pack without KeyError and stderr
    markers capture Invalid atomic, Stack Overflow, and validateComputeFunctionArguments."""
    from airlean.gpu.runner import _parse_stderr, constant_bytes

    dt2, b2 = constant_bytes({"type": "bfloat2", "value": [1.0, -2.0]})
    assert dt2 == 122 and len(b2) == 4
    dt3, b3 = constant_bytes({"type": "bfloat3", "value": [1.0, 2.0, 3.0]})
    assert dt3 == 123 and len(b3) == 8  # 3-vector padded to 4 bfloat16 elements
    dt4, b4 = constant_bytes({"type": "bfloat4", "value": [1.0, 2.0, 3.0, 4.0]})
    assert dt4 == 124 and len(b4) == 8

    stderr = "\n".join([
        "Invalid atomic access at address 0x100",
        "Stack Overflow in compute kernel k",
        "validateComputeFunctionArguments: buffer(0) too small",
    ])
    got = _parse_stderr(stderr)
    assert len(got) == 3 and all(k in "\n".join(got) for k in ("Invalid atomic", "Stack Overflow", "validateComputeFunctionArguments"))


def test_frame_src_follows_line_directives():
    from airlean.gpu.check import frame_src
    src = "\n".join(["#include <metal_stdlib>", '#line 1 "mlx/kernels/utils.h"', "a", "b", "c",
                     "kernel void k() {", "  x = y[i + 1];", "}"])
    d = _d(src)
    frame = "* frame #0: k() - /mlx/kernels/utils.h:{}:14"
    assert frame_src(d, frame.format(5)) == "line 7 of the recorded source"
    d.extra["source_origin"] = {"file": "prog.py", "file_line": 10, "source_line": 6, "lines": 3}
    assert frame_src(d, frame.format(5)) == "prog.py:11"
    assert frame_src(d, frame.format(99)) == ""                     # no such line
    assert frame_src(d, "GPU stack trace:") == ""
    lib = Dispatch(kernel="k", library_path="/x/lib.metallib")
    assert frame_src(lib, "* frame #0: k() - /src/k.metal:12:5") == "/src/k.metal:12"


# --------------------------------------------------------------------------- nondeterminism

def test_nondeterminism_beside_an_oob_report_is_suspect(monkeypatch):
    """Differing outputs across replays are CONFIRMED race evidence only when validation saw no
    out-of-bounds access in the launch: a stray write can land in an output, and a read past a
    buffer can read bytes that change from run to run."""
    from airlean.dispatch import CONFIRMED, SUSPECT
    from airlean.gpu import check as gpucheck
    from airlean.gpu.runner import GpuResult
    d = _disp()
    for op, want in ((None, CONFIRMED), ("load", SUSPECT), ("store", SUSPECT)):
        outs = iter([b"a" * 16, b"b" * 16])

        def run(dd, validation=False, **kw):
            if validation:
                return GpuResult(status="validation" if op else "ok", validation_messages=[_msg(op=op)] if op else [])
            return GpuResult(buffers_out={0: next(outs)})
        monkeypatch.setattr("airlean.gpu.runner.run_on_gpu", run)
        monkeypatch.setattr(gpucheck, "_ll_of", lambda d: NO_ATOMICS_LL)
        (chk,) = gpucheck.check_dispatches([d], repeats=2, workers=1)
        (race,) = [f for f in chk.findings if f.kind == "race"]
        assert race.tier == want, op


def test_a_failed_validation_job_is_that_launchs_error(monkeypatch):
    """An exception in one validation pool job (a worker thread) is that launch's "error", with
    its message; the other launches keep their results and the stage goes on."""
    from airlean.dispatch import BufferBinding
    from airlean.gpu import check as gpucheck
    from airlean.gpu import runner

    def validate(self, d, **kw):
        if d.seq == 1:
            raise KeyError("lost")
        return runner.GpuResult()
    monkeypatch.setattr(runner, "run_on_gpu", lambda d, **kw: runner.GpuResult(buffers_out={0: bytes(4)}))
    monkeypatch.setattr(gpucheck, "_ll_of", lambda d: NO_ATOMICS_LL)
    monkeypatch.setattr(gpucheck.ValidationWorker, "run", validate)
    monkeypatch.setattr(gpucheck.ValidationWorker, "close", lambda self: None)
    ds = [Dispatch(kernel="k", source="kernel void k() {}", seq=i, dispatch_kind="threads",
                   buffers=[BufferBinding(0, 4, data=bytes(4), data_valid=True, buffer_id="b")])
          for i in range(3)]
    res = gpucheck.check_dispatches(ds, dedupe=False, workers=2)
    assert [r.status for r in res] == ["ok", "error", "ok"]
    assert "KeyError" in res[1].error and "lost" in res[1].error and not res[1].findings
