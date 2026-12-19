"""Apple frameworks: pipelines
with linked and stitched functions are rebuilt for stage A and joined for stage B, a second run
of the program under shader validation checks what cannot be replayed, and Apple code never gets
CONFIRMED or DEFINITE. GPU-free tests use synthetic dispatches and canned validation output; the
gpu tests record small PyObjC programs (a linked function that reads at
index +OFF)."""
from __future__ import annotations

import struct
import sys
from types import SimpleNamespace

import numpy as np
import pytest

from airlean.analyze import analyze_dispatches
from airlean.dispatch import CONFIRMED, DEFINITE, SUSPECT, BufferBinding, BytesBinding, Dispatch, Finding
from airlean.engine import cache
from airlean.engine.findings import gate_preview, guard_tiers, tier_violation
from airlean.engine.pipeline import code_id, launch_signature
from airlean.gpu import live

KSRC = r"""
#include <metal_stdlib>
using namespace metal;
[[visible]] int rd(device const int* p, uint i);
kernel void k(device const int* x [[buffer(0)]], device int* out [[buffer(1)]],
              constant uint& off [[buffer(2)]], uint g [[thread_position_in_grid]]) {
  out[g] = rd(x, g + off);
}
"""
FSRC = r"""
#include <metal_stdlib>
using namespace metal;
[[visible]] int rd(device const int* p, uint i) { return p[i]; }
"""
SYS = "/System/Library/Frameworks/MetalPerformanceShaders.framework/Versions/A/Resources/default.metallib"


def _linked(off: int, **entry) -> Dispatch:
    x = np.arange(64, dtype=np.int32).tobytes()
    bufs = [BufferBinding(index=0, length=len(x), data=x, data_valid=True, buffer_id="100"),
            BufferBinding(index=1, length=256, data=bytes(256), data_valid=True, buffer_id="101")]
    e = {**dict(name="rd", library_kind="source", source=FSRC, compile_options={}), **entry}
    return Dispatch(kernel="k", dispatch_kind="threads", grid=(64, 1, 1), threads_per_threadgroup=(32, 1, 1),
                    buffers=bufs, bytes_args=[BytesBinding(2, struct.pack("<I", off))], source=KSRC,
                    origin="rec:pid=1 linked-functions", extra={"linked_functions": [e]})


# --------------------------------------------------------------------------- stage B

@pytest.mark.toolchain
def test_stage_b_links_the_called_function():
    a = analyze_dispatches([_linked(100000)], gpu=False, workers=1)
    (f,) = a.findings
    assert (f.kind, f.tier, f.details["via"]) == ("oob-read", DEFINITE, "linked-pipeline")
    assert "+linked:" in f.details["code"]
    gate_preview([f])                   # a preview path: SUSPECT without --preview
    assert f.tier == SUSPECT and f.details["preview_tier"] == DEFINITE
    a = analyze_dispatches([_linked(0)], gpu=False, workers=1)
    assert a.findings == [] and a.coverage.full == 1


@pytest.mark.toolchain
@pytest.mark.parametrize("entry, why", [
    (dict(stitched={"functions": [], "graphs": []}), "stitched library"),
    (dict(library_origin="dag", dag="", dag_functions=[]), "dag library"),
    (dict(function="rd2"), "specialises rd2 under another name"),
    (dict(function_constants={"0": {"type": "int"}}), "invalid function constants"),
    (dict(name="other"), "external function rd."),     # a stop at the call
])
def test_stage_b_refuses_what_it_cannot_join(entry, why):
    d = _linked(100000)
    d.extra["linked_functions"][0].update(entry)
    a = analyze_dispatches([d], gpu=False, workers=1)
    assert a.findings == [] and why in a.not_analysed[0][1]


@pytest.mark.toolchain
def test_stage_b_links_constant_specialized_and_renamed_functions():
    fc_src = r"""
#include <metal_stdlib>
using namespace metal;
constant int BIAS [[function_constant(0)]];
constant bool USE_BIAS [[function_constant(1)]];
constant bool HAS_BIAS = is_function_constant_defined(BIAS);
[[visible]] int rd_impl(device const int* p, uint i) {
  return p[i + (HAS_BIAS && USE_BIAS ? BIAS : 0)];
}
"""
    # Specialized under linked name "rd" from "rd_impl" with BIAS=100000 -> OOB DEFINITE.
    d_bug = _linked(
        0,
        name="rd",
        function="rd_impl",
        source=fc_src,
        function_constants={"0": {"type": "int", "value": 100000}, "1": {"type": "bool", "value": True}},
    )
    a_bug = analyze_dispatches([d_bug], gpu=False, workers=1)
    assert any(f.kind == "oob-read" and f.tier == DEFINITE for f in a_bug.findings), a_bug.not_analysed

    # Fixed twin: USE_BIAS=False -> clean!
    d_fix = _linked(
        0,
        name="rd",
        function="rd_impl",
        source=fc_src,
        function_constants={"0": {"type": "int", "value": 100000}, "1": {"type": "bool", "value": False}},
    )
    a_fix = analyze_dispatches([d_fix], gpu=False, workers=1)
    assert a_fix.findings == [] and a_fix.coverage.full == 1


@pytest.mark.toolchain
def test_stage_b_links_stitched_library_function():
    st_src = r"""
#include <metal_stdlib>
using namespace metal;
[[stitchable]] int rd(device const int* p, uint i) { return p[i]; }
[[stitchable]] int twice(int v) { return 2 * v; }
"""
    st_entry = {
        "name": "F",
        "library_kind": "unknown",
        "library_origin": "stitched",
        "stitched": {
            "functions": [
                {"name": "rd", "library_kind": "source", "source": st_src, "compile_options": {}},
                {"name": "twice", "library_kind": "source", "source": st_src, "compile_options": {}},
            ],
            "graphs": [
                {
                    "name": "F",
                    "nodes": [
                        {"name": "rd", "args": [{"input": 0}, {"input": 1}], "deps": []},
                        {"name": "twice", "args": [{"node": 0}], "deps": []},
                    ],
                    "n_nodes": 1,
                    "output": 1,
                    "attributes": [],
                }
            ],
        },
    }
    x = np.arange(64, dtype=np.int32).tobytes()
    bufs = [BufferBinding(index=0, length=len(x), data=x, data_valid=True, buffer_id="100"),
            BufferBinding(index=1, length=256, data=bytes(256), data_valid=True, buffer_id="101")]
    for off, expect_bug in ((100000, True), (0, False)):
        d = Dispatch(
            kernel="k",
            dispatch_kind="threads",
            grid=(64, 1, 1),
            threads_per_threadgroup=(32, 1, 1),
            buffers=bufs,
            bytes_args=[BytesBinding(2, struct.pack("<I", off))],
            source=KSRC.replace("rd(", "F("),
            origin="rec:pid=1 linked-functions",
            extra={"linked_functions": [st_entry]},
        )
        a = analyze_dispatches([d], gpu=False, workers=1)
        if expect_bug:
            assert any(f.kind == "oob-read" and f.tier == DEFINITE for f in a.findings), a.not_analysed
        else:
            assert a.findings == [] and a.coverage.full == 1


def test_linked_functions_are_part_of_the_code():
    a, b = _linked(0), _linked(0)
    b.extra["linked_functions"][0]["source"] = FSRC.replace("p[i]", "p[i] + 1")
    assert code_id(a) != code_id(b) and launch_signature(a) != launch_signature(b)
    assert code_id(a).startswith(code_id(Dispatch(kernel="k", source=KSRC)))
    assert cache.code_hash(a) is not None and cache.code_hash(a) != cache.code_hash(b)


def test_apple_linked_functions_need_the_flag(monkeypatch):
    from airlean.engine.pipeline import APPLE_AIR_ENV
    monkeypatch.delenv(APPLE_AIR_ENV, raising=False)
    d = _linked(100000, library_path=SYS)
    d.extra["linked_libraries"] = [SYS]
    a = analyze_dispatches([d], gpu=False, workers=1)
    assert a.findings == [] and a.coverage.not_analysed == {"Apple code": 1}


# --------------------------------------------------------------------------- preview gate

def test_preview_path_caps_a_promoted_finding_at_suspect():
    f = Finding(kind="oob-read", tier=CONFIRMED, kernel="k", message="m",
                        details=dict(source="sem", observed="neighbour-fill", promoted_from=DEFINITE,
                                     via="linked-pipeline"))
    gate_preview([f])
    assert f.tier == SUSPECT
    f.details = dict(source="sem", observed="neighbour-fill", promoted_from=DEFINITE)
    f.tier = CONFIRMED
    gate_preview([f])
    assert f.tier == DEFINITE           # only the promotion is preview: back to its own tier


# --------------------------------------------------------------------------- live validation

REPORT = """\
=================================================================
Invalid Metal usage: Invalid load in 'device' or 'constant' address space at offset 400000, executing compute function: "{k}"
MTLBuffer: <no label>, length:256,  gpuAddress: 0x110000088300, resident:Read Write
GPU stack trace:
\t* frame #0: rd() - /program_source:4:58
\t* frame #1: {k}() - /program_source:7:12
MTLBuffer allocated here:
0   libffi.dylib                        0x000000025e774050 ffi_call_SYSV + 80
=================================================================
"""


def _reports(text: str, chunk: int = 7) -> live.Reports:
    r = live.Reports()
    b = text.encode()
    for i in range(0, len(b), chunk):      # lines split across writes
        r.write(b[i:i + chunk])
    return r


def test_reports_are_parsed_and_bounded(monkeypatch):
    r = _reports("program output\n" + REPORT.format(k="k") + "more output\n" + REPORT.format(k="j"))
    assert [live.kernel_of(x) for x in r.reports] == ["k", "j"]
    assert r.reports[0][0].startswith("Invalid Metal usage") and len(r.reports[0]) == 7
    # a banner of the program's own (pytest's style) is no separator: it used to open a bogus
    # first report and pair every later separator wrongly
    r = _reports("===== test session starts =====\n" + REPORT.format(k="k") + "=== 1 failed ===\n")
    assert [live.kernel_of(x) for x in r.reports] == ["k"]
    # unittest writes one separator line of 70 "=" to stderr before each failure, closed by
    # nothing: it must not pair with the reports' separators (it used to swallow the next
    # report and turn the program's text into a report)
    sep = "=" * 70 + "\n"
    fail = sep + "FAIL: test_a (t.T)\n" + "-" * 70 + "\nTraceback ...\n"
    r = _reports(fail + REPORT.format(k="k") + fail + fail + REPORT.format(k="j") + fail)
    assert [live.kernel_of(x) for x in r.reports] == ["k", "j"]
    monkeypatch.setattr(live, "MAX_REPORTS", 1)
    r = _reports(REPORT.format(k="k") * 3, chunk=4096)
    assert len(r.reports) == 1 and r.dropped == 2


# a report that names its kernel as "used in" (macOS 27, M4; an unbound texture read)
NULL_TEXTURE = """\
=================================================================
Invalid Metal usage: Null texture access
MTLTexture:<resource description unavailable> used in compute function: "{k}",
pipeline: "(null)", pipeline UID: "3D46F087A17BCA390155FDEDE60457B9338B784533FBE9852A89ECE881D5D589"

Error detected in dispatchThreads:threadsPerThreadgroup: in encoder with label "<no label>"
GPU stack trace:
\t* frame #0: {k}() - /program_source:6:68
=================================================================
"""


def test_every_report_shape_is_kept_and_attributed():
    """The shader-validation reports seen on stderr (an invalid load or store, by offset or by
    GPU address; a null texture access) are kept and name their kernel."""
    by_address = REPORT.format(k="d").replace("at offset 400000", "at GPU address 0x123456780")
    r = _reports(REPORT.format(k="k") + by_address + NULL_TEXTURE.format(k="t"))
    assert [live.kernel_of(x) for x in r.reports] == ["k", "d", "t"]


def _live(tmp_path, kernels, apple=(), archives=()):
    """A LiveRun of canned reports for `kernels`, with a recording of one launch per kernel."""
    import json
    rec = tmp_path / "live.jsonl"
    lines = []
    for n, k in enumerate(dict.fromkeys(kernels)):
        o = json.loads(Dispatch(kernel=k, source=KSRC, seq=n, origin="rec:pid=1").to_json())
        if k in apple:
            o.update(source=None, library_path=SYS)
        if k in archives:
            o["binary_archives"] = 1
        lines.append(json.dumps(o))
    rec.write_text("\n".join(lines) + "\n")
    return live.LiveRun(rec, _reports("".join(REPORT.format(k=k) for k in kernels)).reports,
                        status=SimpleNamespace(ok=lambda: True))


def test_only_the_first_report_is_confirmed(tmp_path):
    ds = [Dispatch(kernel="k", source=KSRC, pid=1, seq=4)]
    fs, note = live.findings(_live(tmp_path, ["k", "j"]), ds)
    assert [(f.kernel, f.kind, f.tier) for f in fs] == [("k", "oob-read", CONFIRMED), ("j", "oob-read", SUSPECT)]
    assert fs[0].witness == ds[0].key() and fs[0].details["gpu_frame"].endswith("/program_source:4:58")
    assert "earlier report" in fs[1].message
    assert note == "live run: 2 launches of 2 kernels under shader validation, 2 reports"
    assert guard_tiers(fs, strict=True) == fs
    gate_preview(fs)
    assert {f.tier for f in fs} == {SUSPECT}


def test_a_kernel_name_of_two_codes_is_suspect(tmp_path):
    ds = [Dispatch(kernel="k", source=KSRC, pid=1, seq=4), Dispatch(kernel="k", source=KSRC + " ", pid=1, seq=5)]
    fs, _ = live.findings(_live(tmp_path, ["k"]), ds)
    assert [(f.kernel, f.tier) for f in fs] == [("k", SUSPECT)]


def test_apple_kernels_and_archives(tmp_path):
    fs, note = live.findings(_live(tmp_path, ["mps_k", "k"], apple={"mps_k"}, archives={"k"}), [])
    assert [f.tier for f in fs] == [SUSPECT, SUSPECT]
    assert fs[0].details["apple_code"].startswith("library /System/")
    assert "validation coverage unknown for 1 kernels whose pipelines may come from binary archives (k)" in note


def test_rule():
    """verdictcheck's tier guard of a live-validation finding: CONFIRMED only for the first
    report, not Apple code; never DEFINITE."""
    def why(tier, **det):
        return tier_violation(Finding(kind="oob-read", tier=tier, kernel="k", message="m",
                                      details=dict(det, source="live-validation")))
    assert why(CONFIRMED, order=0) is None
    assert why(CONFIRMED, order=1) and why(CONFIRMED, order=0, apple_code="x")
    assert why(DEFINITE, order=0)


# --------------------------------------------------------------------------- GPU (recorder, stage A, live run)

PROGRAM = r'''
import sys, Metal
OFF = {off}
KSRC = """{ksrc}"""
FSRC = """{fsrc}"""
dev = Metal.MTLCreateSystemDefaultDevice()
lk = dev.newLibraryWithSource_options_error_(KSRC, None, None)[0]
opts = Metal.MTLCompileOptions.new()
opts.setLanguageVersion_(3 << 16)
lf = dev.newLibraryWithSource_options_error_(FSRC, opts, None)[0]
fn = lf.newFunctionWithName_("rd")
if "{mode}" == "stitched":      # F(p, i) = twice(rd(p, i)), linked as F
    In = Metal.MTLFunctionStitchingInputNode
    Node = Metal.MTLFunctionStitchingFunctionNode
    a = Node.alloc().initWithName_arguments_controlDependencies_(
        "rd", [In.alloc().initWithArgumentIndex_(0), In.alloc().initWithArgumentIndex_(1)], [])
    b = Node.alloc().initWithName_arguments_controlDependencies_("twice", [a], [])
    sd = Metal.MTLStitchedLibraryDescriptor.new()
    sd.setFunctions_([fn, lf.newFunctionWithName_("twice")])
    sd.setFunctionGraphs_([Metal.MTLFunctionStitchingGraph.alloc().initWithFunctionName_nodes_outputNode_attributes_(
        "F", [a], b, [])])
    fn = dev.newLibraryWithStitchedDescriptor_error_(sd, None)[0].newFunctionWithName_("F")
desc = Metal.MTLComputePipelineDescriptor.new()
desc.setComputeFunction_(lk.newFunctionWithName_("k"))
links = Metal.MTLLinkedFunctions.new()
links.setFunctions_([fn])
desc.setLinkedFunctions_(links)
if "{mode}" == "archive":
    desc.setBinaryArchives_([dev.newBinaryArchiveWithDescriptor_error_(Metal.MTLBinaryArchiveDescriptor.new(), None)[0]])
pso = dev.newComputePipelineStateWithDescriptor_options_reflection_error_(desc, 0, None, None)[0]
x = dev.newBufferWithBytes_length_options_(bytes(range(256)), 256, 0)
out = dev.newBufferWithLength_options_(256, 0)
q = dev.newCommandQueue()
def run(pso):
    cb = q.commandBuffer()
    enc = cb.computeCommandEncoder()
    enc.setComputePipelineState_(pso)
    enc.setBuffer_offset_atIndex_(x, 0, 0)
    enc.setBuffer_offset_atIndex_(out, 0, 1)
    enc.setBytes_length_atIndex_(OFF.to_bytes(4, "little"), 4, 2)
    if "{mode}" == "table":
        vd = Metal.MTLVisibleFunctionTableDescriptor.new()
        vd.setFunctionCount_(1)
        t = pso.newVisibleFunctionTableWithDescriptor_(vd)
        enc.setVisibleFunctionTable_atBufferIndex_(t, 3)
    enc.dispatchThreads_threadsPerThreadgroup_(Metal.MTLSizeMake(64, 1, 1), Metal.MTLSizeMake(32, 1, 1))
    enc.endEncoding()
    cb.commit()
    cb.waitUntilCompleted()
run(pso)
if "{mode}" == "relinked":       # the same kernel linked with another rd: other code
    lf2 = dev.newLibraryWithSource_options_error_(FSRC + "// another rd", opts, None)[0]
    links.setFunctions_([lf2.newFunctionWithName_("rd")])
    desc.setLinkedFunctions_(links)
    run(dev.newComputePipelineStateWithDescriptor_options_reflection_error_(desc, 0, None, None)[0])
'''


def program(mode: str, off: int) -> str:
    name = "F" if mode == "stitched" else "rd"
    return PROGRAM.format(off=off, mode=mode, ksrc=KSRC.replace("rd(", f"{name}("),
                          fsrc=FSRC.replace("[[visible]]", "[[stitchable]]")
                          + "[[stitchable]] int twice(int v) { return 2 * v; }\n")


@pytest.mark.gpu
@pytest.mark.parametrize("mode", ["linked", "stitched"])
def test_stage_a_and_b_handle_linked_and_stitched_pipelines(tmp_path, mode):
    from airlean.record.recorder import record
    for off, want_a, want_b in ((100000, [("oob-read", CONFIRMED)], [("oob-read", DEFINITE)]), (0, [], [])):
        ds = record(program(mode, off), tmp_path / f"{off}.jsonl")
        (d,) = ds
        assert d.origin.endswith(" linked-functions") and d.extra["linked_functions"][0]["name"] in ("rd", "F")
        a = analyze_dispatches(ds, sem=False, gpu_workers=1)
        assert [(f.kind, f.tier) for f in a.findings] == want_a, a.findings
        assert all(f.details["via"] == "linked-pipeline" for f in a.findings)
        b = analyze_dispatches(ds, gpu=False, workers=1)
        oob_b = [(f.kind, f.tier) for f in b.findings if f.kind == "oob-read"]
        assert oob_b == want_b, (b.findings, b.not_analysed)


@pytest.mark.gpu
def test_launches_of_other_linked_functions_are_not_deduplicated(tmp_path):
    from airlean.engine.pipeline import launch_signature
    from airlean.record.recorder import record
    ds = record(program("relinked", 0), tmp_path / "r.jsonl", dedupe_n=1)
    assert [d.extra.get("skipped") for d in ds] == [None, None]
    assert launch_signature(ds[0]) != launch_signature(ds[1])


@pytest.mark.gpu
def test_recorder_marks_archives_and_function_tables(tmp_path):
    from airlean.record.recorder import record
    (d,) = record(program("archive", 0), tmp_path / "a.jsonl")
    assert d.extra["binary_archives"] == 1
    (d,) = record(program("table", 0), tmp_path / "t.jsonl")
    # format 2.1 records the table: stage A rebuilds and binds it
    assert "function-table" in d.origin and "function-table(unsupported)" not in d.origin
    assert d.extra["function_tables"]
    a = analyze_dispatches([d], sem=False, gpu_workers=1)
    assert a.stats["gpu:ok"] == 1 and not a.stats.get("gpu:not-replayable")


@pytest.mark.gpu
def test_check_live_validation(tmp_path, capsys):
    from airlean import cli
    prog = tmp_path / "p.py"
    prog.write_text(program("linked", 100000))
    code = cli.main(["check", "--live-validation", "--no-sem", "--preview", "--json", str(tmp_path / "f.json"),
                     "--out", str(tmp_path / "r.jsonl"), "--", sys.executable, str(prog)])
    import json
    doc = json.loads((tmp_path / "f.json").read_text())
    got = {(f["details"]["source"], f["tier"]) for f in doc["findings"]}
    assert ("live-validation", CONFIRMED) in got and code == 1
    assert "live run: 1 launches of 1 kernels under shader validation, 1 reports" in doc["coverage"]["gpu_validation"]
    assert not list(tmp_path.glob("r-live*"))       # deleted with the recording
    capsys.readouterr()
