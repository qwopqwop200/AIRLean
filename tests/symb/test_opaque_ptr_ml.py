"""Tests for opaque pass events, deeper GPU pointer discovery, and Metal 4 ML encoder."""

from __future__ import annotations

import json
import sys
from pathlib import Path

import pytest

from airlean.analyze import Options, run_pipeline
from airlean.gpu.runner import run_on_gpu
from airlean.hazard.trace import events_path, load_traces
from airlean.record.recorder import record
from airlean.record.validate import validate

_DEPTH2_PROG = r"""
import ctypes, struct, sys
import Metal

buggy = (sys.argv[1] == "buggy")
dev = Metal.MTLCreateSystemDefaultDevice()
q = dev.newCommandQueue()

src = '''
#include <metal_stdlib>
using namespace metal;

struct Level2 { device const uint *data; };
struct Level1 { device const Level2 *next; };

kernel void read_chain(
    device const Level1 *root [[buffer(0)]],
    device uint *out [[buffer(1)]],
    constant uint &idx [[buffer(2)]],
    uint tid [[thread_position_in_grid]])
{
    device const uint *leaf = root->next->data;
    out[tid] = leaf[tid + idx];
}
'''
lib, err = dev.newLibraryWithSource_options_error_(src, None, None)
assert lib is not None, err
fn = lib.newFunctionWithName_("read_chain")
pso, err = dev.newComputePipelineStateWithFunction_error_(fn, None)
assert pso is not None, err

# Three-level chain: buf_root -> buf_mid -> buf_leaf (only buf_root is bound!)
buf_leaf = dev.newBufferWithLength_options_(16, Metal.MTLResourceStorageModeShared)
buf_mid = dev.newBufferWithLength_options_(16, Metal.MTLResourceStorageModeShared)
buf_root = dev.newBufferWithLength_options_(16, Metal.MTLResourceStorageModeShared)
buf_out = dev.newBufferWithLength_options_(16, Metal.MTLResourceStorageModeShared)

leaf_mv = buf_leaf.contents().as_buffer(16)
leaf_mv[:] = struct.pack("<4I", 10, 20, 30, 40)
mid_mv = buf_mid.contents().as_buffer(16)
mid_mv[:8] = struct.pack("<Q", buf_leaf.gpuAddress())
root_mv = buf_root.contents().as_buffer(16)
root_mv[:8] = struct.pack("<Q", buf_mid.gpuAddress())

cb = q.commandBuffer()
enc = cb.computeCommandEncoder()
enc.setComputePipelineState_(pso)
enc.setBuffer_offset_atIndex_(buf_root, 0, 0)
enc.setBuffer_offset_atIndex_(buf_out, 0, 1)
idx_bytes = struct.pack("<I", 4 if buggy else 0)
enc.setBytes_length_atIndex_(idx_bytes, 4, 2)
enc.useResource_usage_(buf_mid, Metal.MTLResourceUsageRead)
enc.useResource_usage_(buf_leaf, Metal.MTLResourceUsageRead)
enc.dispatchThreads_threadsPerThreadgroup_(Metal.MTLSizeMake(4, 1, 1), Metal.MTLSizeMake(4, 1, 1))
enc.endEncoding()
cb.commit()
cb.waitUntilCompleted()
"""

_OPAQUE_PROG = r"""
import Metal

dev = Metal.MTLCreateSystemDefaultDevice()
q = dev.newCommandQueue()
cb = q.commandBuffer()

tdesc = Metal.MTLTextureDescriptor.texture2DDescriptorWithPixelFormat_width_height_mipmapped_(
    Metal.MTLPixelFormatRGBA8Unorm, 16, 16, False
)
tdesc.setUsage_(Metal.MTLTextureUsageRenderTarget)
tex = dev.newTextureWithDescriptor_(tdesc)

rpd = Metal.MTLRenderPassDescriptor.renderPassDescriptor()
rpd.colorAttachments().objectAtIndexedSubscript_(0).setTexture_(tex)
rpd.colorAttachments().objectAtIndexedSubscript_(0).setLoadAction_(Metal.MTLLoadActionClear)
rpd.colorAttachments().objectAtIndexedSubscript_(0).setStoreAction_(Metal.MTLStoreActionStore)
renc = cb.renderCommandEncoderWithDescriptor_(rpd)
renc.endEncoding()
cb.commit()
cb.waitUntilCompleted()
"""


@pytest.mark.gpu
def test_g3_opaque_render_pass_emits_event(tmp_path: Path) -> None:
    """G3: an opaque render encoder emits an opaque_pass event into events.jsonl."""
    rec = tmp_path / "opaque.jsonl"
    prog = tmp_path / "prog.py"
    prog.write_text(_OPAQUE_PROG)
    record([sys.executable, str(prog)], rec)

    traces = load_traces(events_path(rec))
    assert traces, "expected trace for recorded process"
    passes = [p for tr in traces.values() for p in tr.opaque_passes]
    assert any(kind == "render" for _n, _cb, kind in passes), passes


@pytest.mark.gpu
def test_g8_deeper_gpu_pointer_discovery_buggy_and_fixed(tmp_path: Path) -> None:
    """G8: depth-2 indirect GPU pointers (root -> mid -> leaf) are discovered, validated, replayed, and checked."""
    prog = tmp_path / "chain.py"
    prog.write_text(_DEPTH2_PROG)

    rec_fix = tmp_path / "fix.jsonl"
    ds_fix = record([sys.executable, str(prog), "fixed"], rec_fix)
    assert validate(rec_fix).problems == []
    assert len(ds_fix) == 1
    d_fix = ds_fix[0]
    assert any(fx.get("in") == "resource" for fx in d_fix.pointer_fixups), d_fix.pointer_fixups
    # GPU replay patches both depth-1 (buffer) and depth-2 (resource) fixups cleanly
    gpu = run_on_gpu(d_fix)
    assert gpu.status == "ok", gpu.error
    assert gpu.buffers_out[1] == (10).to_bytes(4, "little") + (20).to_bytes(4, "little") + (30).to_bytes(4, "little") + (40).to_bytes(4, "little")

    res_fix = run_pipeline(ds_fix, rec_fix, Options())
    assert res_fix.findings == [], res_fix.findings

    # Buggy: reads leaf[tid + 4] past 16-byte leaf buffer -> caught as oob-read!
    rec_bug = tmp_path / "bug.jsonl"
    ds_bug = record([sys.executable, str(prog), "buggy"], rec_bug)
    assert validate(rec_bug).problems == []

    res_bug = run_pipeline(ds_bug, rec_bug, Options())
    assert any(f.kind == "oob-read" for f in res_bug.findings), res_bug.findings
    # Export and schema also handle live depth-2 `"in": "resource"` fixups
    from airlean.report import export
    allocs, _binds, _res, fxs = export.allocations_full(d_fix)
    res_fxs = [fx for fx in fxs if fx["in"] == "resource"]
    assert res_fxs and all(fx["buffer"] in allocs and fx["target"] in allocs for fx in res_fxs), fxs


def test_g12_ml_dispatch_and_opaque_pass_trace_parsing(tmp_path: Path) -> None:
    """G12 & G3: trace reader parses opaque_pass and Metal 4 ml_dispatch events."""
    rec = tmp_path / "ml.jsonl"
    rec.write_text("")
    ev = Path(str(rec) + ".events.jsonl")
    lines = [
        {"n": 0, "pid": 1, "epoch": 0, "ev": "mtl4", "q": 10},
        {"n": 1, "pid": 1, "epoch": 0, "ev": "cb", "cb": 1, "q": 0, "mtl4": 1},
        {"n": 2, "pid": 1, "epoch": 0, "ev": "opaque_pass", "cb": 1, "kind": "ml"},
        {"n": 3, "pid": 1, "epoch": 0, "ev": "enc", "enc": 20, "cb": 1, "kind": "ml", "concurrent": False},
        {"n": 4, "pid": 1, "epoch": 0, "ev": "ml_dispatch", "cb": 1, "enc": 20, "pipeline": 30, "label": "tiny_net", "arg_table": 40, "heap": 50},
        {"n": 5, "pid": 1, "epoch": 0, "ev": "end", "enc": 20},
    ]
    ev.write_text("\n".join(json.dumps(x) for x in lines) + "\n")
    traces = load_traces(ev)
    tr = traces[(1, 0)]
    assert tr.mtl4 is True
    assert tr.opaque_passes == [(2, 1, "ml")]
    assert len(tr.ml_dispatches) == 1
    assert tr.ml_dispatches[0]["label"] == "tiny_net"
    assert tr.ml_dispatches[0]["heap"] == 50


def test_e1_opaque_pass_caps_cross_cb_race_to_suspect_but_keeps_concurrent_definite() -> None:
    """E1: an opaque_pass caps cross-CB / cross-queue races to SUSPECT (unrecorded fence chain
    may order them), while intra-encoder concurrent races remain DEFINITE."""
    from airlean.lean import exe as leanexe

    # Witness byte: op a writes 1 (exact), op b reads (exact), initial byte was 0 (valid).
    byte = [0, 1, 0, 1, 0, 0, True, True, 1, 1, 0, 0, 0, 1, 0, 1]

    cross_trace = {
        "cbs": [[1, 10, 5, None, None, None, False], [2, 10, 9, None, None, None, False]],
        "encs": [[11, 1, 2, True, False, False], [12, 2, 6, True, False, False]],
        "ops": [[3, 11, 1, [100]], [7, 12, 2, [100]]],
        "may_write": [[3, 100]],
        "untracked": [100],
        "barriers": [],
        "fence_updates": [],
        "fence_waits": [],
        "signals": [],
        "waits": [],
        "host_events": [],
        "host_signals": [],
        "mlx": [],
    }
    conc_trace = {
        "cbs": [[1, 10, 5, None, None, None, False]],
        "encs": [[11, 1, 2, True, True, False]],
        "ops": [[3, 11, 1, [100]], [4, 11, 1, [100]]],
        "may_write": [[3, 100]],
        "untracked": [100],
        "barriers": [],
        "fence_updates": [],
        "fence_waits": [],
        "signals": [],
        "waits": [],
        "host_events": [],
        "host_signals": [],
        "mlx": [],
    }
    reqs = [
        {"trace": cross_trace, "ctx": {"blits": [], "icb": [], "mtl4": False, "efault": False, "opaque": True},
         "race": [[3, 7, 100, [byte]]]},
        {"trace": cross_trace, "ctx": {"blits": [], "icb": [], "mtl4": False, "efault": False, "opaque": False},
         "race": [[3, 7, 100, [byte]]]},
        {"trace": conc_trace, "ctx": {"blits": [], "icb": [], "mtl4": False, "efault": False, "opaque": True},
         "race": [[3, 4, 100, [byte]]]},
    ]
    res = leanexe.ask_json("hazardcheck", "e1 test", reqs)
    # Cross-CB with opaque pass -> SUSPECT with opaque-pass explanation
    assert res[0]["race"][0][2] == "suspect", res[0]
    assert "unrecorded render" in res[0]["race_why"][0], res[0]
    # Cross-CB without opaque pass -> DEFINITE
    assert res[1]["race"][0][2] == "definite", res[1]
    # Same concurrent encoder even with opaque pass elsewhere -> still DEFINITE
    assert res[2]["race"][0][2] == "definite", res[2]


def test_e1_recread_and_trace_agree_on_opaque_and_ml_fences(tmp_path: Path) -> None:
    """E1: Lean recread trace and Python load_traces agree on opaque_pass, ml_dispatch,
    and Metal 4 ML encoder fence_wait/fence_update with MTLStageMachineLearning."""
    import subprocess

    from conftest import lean_bin

    rec = tmp_path / "ml_sync.jsonl"
    rec.write_text("")
    ev = Path(str(rec) + ".events.jsonl")
    stage_ml = 1 << 30
    lines = [
        {"n": 0, "pid": 1, "epoch": 0, "ev": "mtl4", "q": 10},
        {"n": 1, "pid": 1, "epoch": 0, "ev": "cb", "cb": 1, "q": 10, "mtl4": True},
        {"n": 2, "pid": 1, "epoch": 0, "ev": "opaque_pass", "cb": 1, "kind": "ml"},
        {"n": 3, "pid": 1, "epoch": 0, "ev": "enc", "enc": 20, "cb": 1, "kind": "ml", "concurrent": False, "mtl4": True},
        {"n": 4, "pid": 1, "epoch": 0, "ev": "fence_wait", "enc": 20, "cb": 1, "fence": 77, "stages": stage_ml},
        {"n": 5, "pid": 1, "epoch": 0, "ev": "ml_dispatch", "cb": 1, "enc": 20, "pipeline": 30, "label": "net", "arg_table": 40, "heap": 50},
        {"n": 6, "pid": 1, "epoch": 0, "ev": "fence_update", "enc": 20, "cb": 1, "fence": 88, "stages": stage_ml},
        {"n": 7, "pid": 1, "epoch": 0, "ev": "end", "enc": 20},
    ]
    ev.write_text("\n".join(json.dumps(x) for x in lines) + "\n")
    tr = load_traces(ev)[(1, 0)]
    assert tr.fence_waits == [(4, 20, 77, 1073741824)]
    assert tr.fence_updates[88] == [(6, 20, 1073741824)]

    recread = lean_bin("recread") / "recread"
    out = subprocess.run([str(recread), "trace", str(rec)], capture_output=True, text=True, check=True, timeout=120)
    rows = [json.loads(line) for line in out.stdout.splitlines() if line.strip()]
    trace_row = next(r["trace"] for r in rows if "trace" in r)
    assert trace_row["opaque"] is True
    assert trace_row["fence_waits"] == [[4, 20, 77, 1073741824]]
    assert trace_row["fence_updates"] == [[6, 20, 88, 1073741824]]


def test_a5_nested_resource_fixups_schema_signature_export_cache_and_recread(tmp_path: Path) -> None:
    """A5: depth-2/3 `"in": "resource"` pointer fixups work across JSON schema, launch_signature
    (even with 2+ resource fixups), cache keys, export, gpucheck._patched_bytes, and Lean recread."""
    import base64
    import subprocess

    import jsonschema
    from conftest import lean_bin

    from airlean.dispatch import BufferBinding, Dispatch
    from airlean.engine import cache, pipeline
    from airlean.gpu import check as gpucheck
    from airlean.report import export

    schema_path = Path(__file__).resolve().parents[2] / "docs" / "schema" / "recording-v2.json"
    schema = json.loads(schema_path.read_text())

    def make_dispatch(root_id: str, mid_id: str, leaf1_id: str, leaf2_id: str) -> tuple[Dispatch, dict]:
        root_bytes = (0x10000).to_bytes(8, "little")
        mid_bytes = (0x20000).to_bytes(8, "little") + (0x30000).to_bytes(8, "little")
        leaf_bytes = (42).to_bytes(8, "little")
        fixups = [
            {"in": "buffer", "index": 0, "offset": 0, "target": mid_id, "target_offset": 0},
            {"in": "resource", "buffer": mid_id, "offset": 0, "target": leaf1_id, "target_offset": 0},
            {"in": "resource", "buffer": mid_id, "offset": 8, "target": leaf2_id, "target_offset": 0},
        ]
        d = Dispatch(
            kernel="k",
            library_kind="source",
            source="kernel void k(device ulong* r [[buffer(0)]]) {}",
            dispatch_kind="threads",
            grid=(1, 1, 1),
            threads_per_threadgroup=(1, 1, 1),
            buffers=[BufferBinding(index=0, length=8, offset=0, buffer_id=root_id, alloc_length=8,
                                   data=root_bytes, data_valid=True, gpu_address=0x08000)],
            resources=[
                BufferBinding(index=-1, length=16, offset=0, buffer_id=mid_id, alloc_length=16,
                              data=mid_bytes, data_valid=True, gpu_address=0x10000),
                BufferBinding(index=-1, length=8, offset=0, buffer_id=leaf1_id, alloc_length=8,
                              data=leaf_bytes, data_valid=True, gpu_address=0x20000),
                BufferBinding(index=-1, length=8, offset=0, buffer_id=leaf2_id, alloc_length=8,
                              data=leaf_bytes, data_valid=True, gpu_address=0x30000),
            ],
            pointer_fixups=fixups,
        )
        line = {
            "fmt": 2,
            "kernel": "k",
            "library_kind": "source",
            "source": d.source,
            "dispatch_kind": "threads",
            "grid": [1, 1, 1],
            "threads_per_threadgroup": [1, 1, 1],
            "buffers": [{"index": 0, "length": 8, "offset": 0, "buffer_id": root_id, "alloc_length": 8,
                         "data": base64.b64encode(root_bytes).decode(), "data_valid": True}],
            "resources": [
                {"index": -1, "length": 16, "offset": 0, "buffer_id": mid_id, "alloc_length": 16,
                 "data": base64.b64encode(mid_bytes).decode(), "data_valid": True},
                {"index": -1, "length": 8, "offset": 0, "buffer_id": leaf1_id, "alloc_length": 8,
                 "data": base64.b64encode(leaf_bytes).decode(), "data_valid": True},
                {"index": -1, "length": 8, "offset": 0, "buffer_id": leaf2_id, "alloc_length": 8,
                 "data": base64.b64encode(leaf_bytes).decode(), "data_valid": True},
            ],
            "pointer_fixups": fixups,
            "seq": 0,
            "pid": 1,
            "epoch": 0,
        }
        return d, line

    d1, line1 = make_dispatch("0x100", "0x200", "0x300", "0x400")
    d2, line2 = make_dispatch("0x900", "0xa00", "0xb00", "0xc00")

    # 1. Schema accepts `"in": "resource"` pointer fixups
    dispatch_schema = {"$ref": "#/$defs/dispatch_line", "$defs": schema["$defs"]}
    jsonschema.validate(line1, dispatch_schema)

    # 2. launch_signature handles 2+ `"in": "resource"` fixups without TypeError and matches across runs
    assert pipeline.launch_signature(d1) == pipeline.launch_signature(d2)

    # 3. cache.launch_key normalizes `"buffer"` on resource fixups (buffer_id-invariant)
    assert cache.launch_key(d1, "ctx") == cache.launch_key(d2, "ctx")

    # 4. export.allocations_full rewrites `"buffer"` and `"target"` on resource fixups
    allocs, bindings, resources, exported_fixups = export.allocations_full(d1)
    res_fxs = [fx for fx in exported_fixups if fx["in"] == "resource"]
    assert len(res_fxs) == 2
    assert all(fx["buffer"] in allocs and fx["target"] in allocs for fx in res_fxs), res_fxs

    # 5. gpucheck._patched_bytes masks resource fixups when the holder is also bound
    d_bound = Dispatch(
        kernel="k",
        buffers=[BufferBinding(index=1, length=16, offset=0, buffer_id="0x200", alloc_length=16)],
        pointer_fixups=[{"in": "resource", "buffer": "0x200", "offset": 8, "target": "0x300", "target_offset": 0}],
    )
    assert gpucheck._patched_bytes(d_bound) == {1: [(8, 16)]}

    # 6. Lean recread sigs agrees that d1 and d2 share one signature
    rec = tmp_path / "a5.jsonl"
    rec.write_text(json.dumps(line1) + "\n" + json.dumps({**line2, "seq": 1}) + "\n")
    recread = lean_bin("recread") / "recread"
    out = subprocess.run([str(recread), "sigs", str(rec)], capture_output=True, text=True, check=True, timeout=120)
    sigs = json.loads(out.stdout.strip())["sigs"]
    assert sigs == [[0, False], [0, False]], sigs


