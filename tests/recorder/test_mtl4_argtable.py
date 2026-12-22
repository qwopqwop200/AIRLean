"""Unit and live GPU tests for Metal 4 MTL4ArgumentTable non-buffer resources
(textures, samplers, acceleration structures, visible function tables) and
MTL4MachineLearningCommandEncoder event/hazard recording."""
from __future__ import annotations

import base64
import json
import os
import struct
import subprocess
import sys
from pathlib import Path

import pytest

from airlean.dispatch import CONFIRMED, SUSPECT, BufferBinding, Dispatch, load_jsonl
from airlean.gpu import raytrace
from airlean.gpu.check import chained_inputs, check_dispatches, not_replayable
from airlean.gpu.runner import run_on_gpu
from airlean.hazard.trace import load_traces
from airlean.record.reader import ml_dispatches
from airlean.record.recorder import ensure_built, recorder_env
from airlean.record.validate import validate


def _has_mtl4() -> bool:
    import Metal
    dev = Metal.MTLCreateSystemDefaultDevice()
    return (
        dev is not None
        and hasattr(dev, "newMTL4CommandQueue")
        and hasattr(Metal, "MTL4ArgumentTableDescriptor")
    )


def _sample_blas_desc() -> dict:
    verts = struct.pack("<9f", 0.0, 0.0, 0.0, 1.0, 0.0, 0.0, 0.0, 1.0, 0.0)
    return {
        "kind": "primitive",
        "geometries": [{
            "triangle_count": 1,
            "vertex_stride": 12,
            "vertex_format": 30,  # MTLAttributeFormatFloat3
            "vertex_b64": base64.b64encode(verts).decode("ascii"),
            "opaque": True,
        }],
    }


# --------------------------------------------------------------------------- Unit tests (non-GPU)


def test_mtl4_argtable_json_parsing_and_replayability_gating(tmp_path: Path) -> None:
    """Metal 4 dispatches with resolved textures/samplers/acceleration structures round-trip
    through JSONL and pass replayability gating, while opaque or unresolvable bindings stay
    conservatively blocked (0% FP)."""
    tex_bytes = struct.pack("<4f", 1.0, 2.0, 3.0, 4.0) + bytes(256 - 16)
    tex_res = BufferBinding(
        index=-1, length=256, offset=0, buffer_id="0xtexbuf", alloc_length=256,
        data=tex_bytes, data_valid=True, extra={"resident": "texture"},
    )
    out_buf = BufferBinding(
        index=0, length=16, offset=0, buffer_id="0xoutbuf", alloc_length=16,
        data=bytes(16), data_valid=True,
    )

    # 1. Resolved buffer-backed 2D texture via MTL4ArgumentTable -> replayable & exact
    d_tex_exact = Dispatch(
        kernel="k_tex", library_kind="source", source="kernel void k_tex() {}",
        dispatch_kind="threads", grid=(4, 1, 1), threads_per_threadgroup=(4, 1, 1),
        buffers=[out_buf], resources=[tex_res],
        origin="rec:pid=1 mtl4 textures-bound(unsupported)",
        extra={"textures": [{
            "index": 0, "type": 2, "pixel_format": 55, "width": 4, "height": 1,
            "depth": 1, "mipmap_levels": 1, "array_length": 1, "usage": 1,
            "buffer": "0xtexbuf", "buffer_offset": 0, "bytes_per_row": 256,
        }]},
    )

    # 2. Resolved standalone texture + sampler via MTL4ArgumentTable -> replayable, inexact (0% FP)
    d_tex_smp = Dispatch(
        kernel="k_smp", library_kind="source", source="kernel void k_smp() {}",
        dispatch_kind="threads", grid=(4, 1, 1), threads_per_threadgroup=(4, 1, 1),
        buffers=[out_buf],
        origin="rec:pid=1 mtl4 textures-bound(unsupported)",
        extra={
            "textures": [{
                "index": 0, "type": 2, "pixel_format": 55, "width": 4, "height": 1,
                "depth": 1, "mipmap_levels": 1, "array_length": 1, "usage": 1,
            }],
            "samplers": [0],
        },
    )

    # 3. Resolved acceleration structure via MTL4ArgumentTable setResource:atBufferIndex: -> replayable
    d_accel = Dispatch(
        kernel="k_rt", library_kind="source", source="kernel void k_rt() {}",
        dispatch_kind="threads", grid=(4, 1, 1), threads_per_threadgroup=(4, 1, 1),
        buffers=[out_buf],
        origin="rec:pid=1 mtl4 raytracing(unsupported)",
        extra={"acceleration_structures": [{"index": 1, "descriptor": _sample_blas_desc()}]},
    )

    # 4. Unresolved opaque texture -> blocked
    d_opaque_tex = Dispatch(
        kernel="k_opaque", library_kind="source", source="kernel void k_opaque() {}",
        dispatch_kind="threads", grid=(4, 1, 1), threads_per_threadgroup=(4, 1, 1),
        buffers=[out_buf],
        origin="rec:pid=1 mtl4 textures-bound(unsupported)",
        extra={"textures": [{"index": 0}]},
    )

    # 5. Unresolvable setResource:atBufferIndex: -> blocked by argument-table-resource(unsupported)
    d_unknown_res = Dispatch(
        kernel="k_res", library_kind="source", source="kernel void k_res() {}",
        dispatch_kind="threads", grid=(4, 1, 1), threads_per_threadgroup=(4, 1, 1),
        buffers=[out_buf],
        origin="rec:pid=1 mtl4 argument-table-resource(unsupported)",
    )

    # 6. Unresolvable GPU buffer address -> blocked by unknown-gpu-address(unsupported)
    d_unknown_addr = Dispatch(
        kernel="k_addr", library_kind="source", source="kernel void k_addr() {}",
        dispatch_kind="threads", grid=(4, 1, 1), threads_per_threadgroup=(4, 1, 1),
        buffers=[out_buf],
        origin="rec:pid=1 mtl4 unknown-gpu-address(unsupported)",
    )

    # 7. Uncaptured acceleration structure -> blocked by raytracing(unsupported)
    d_unknown_accel = Dispatch(
        kernel="k_rt_unk", library_kind="source", source="kernel void k_rt_unk() {}",
        dispatch_kind="threads", grid=(4, 1, 1), threads_per_threadgroup=(4, 1, 1),
        buffers=[out_buf],
        origin="rec:pid=1 mtl4 raytracing(unsupported)",
        extra={"acceleration_structures": [{"index": 1, "descriptor": {"kind": "unknown"}}]},
    )

    # 8. Malformed sampler entry -> blocked
    d_bad_smp = Dispatch(
        kernel="k_bad_smp", library_kind="source", source="kernel void k_bad_smp() {}",
        dispatch_kind="threads", grid=(4, 1, 1), threads_per_threadgroup=(4, 1, 1),
        buffers=[out_buf],
        origin="rec:pid=1 mtl4 textures-bound(unsupported)",
        extra={"samplers": ["not-an-int"]},
    )

    rec = tmp_path / "m4_argtable.jsonl"
    all_ds = [d_tex_exact, d_tex_smp, d_accel, d_opaque_tex, d_unknown_res,
              d_unknown_addr, d_unknown_accel, d_bad_smp]
    rec.write_text("\n".join(d.to_json() for d in all_ds) + "\n")
    loaded = load_jsonl(rec)
    assert len(loaded) == len(all_ds)

    l_tex_exact, l_tex_smp, l_accel, l_opaque_tex, l_unknown_res, l_unknown_addr, l_unknown_accel, l_bad_smp = loaded

    assert not_replayable(l_tex_exact) == ""
    assert chained_inputs({}, l_tex_exact)[1] is True

    assert not_replayable(l_tex_smp) == ""
    assert chained_inputs({}, l_tex_smp)[1] is False

    assert raytrace.is_replayable(l_accel) is True
    assert not_replayable(l_accel) == ""

    assert "textures-bound(unsupported)" in not_replayable(l_opaque_tex)
    assert "argument-table-resource(unsupported)" in not_replayable(l_unknown_res)
    assert "unknown-gpu-address(unsupported)" in not_replayable(l_unknown_addr)
    assert not raytrace.is_replayable(l_unknown_accel)
    assert "raytracing(unsupported)" in not_replayable(l_unknown_accel)
    assert "textures-bound(unsupported)" in not_replayable(l_bad_smp)


def test_mtl4_ml_encoder_event_and_reader_handling(tmp_path: Path) -> None:
    """ML encoder events (enc, barrier, ml_dispatch with bufs, end, opaque_pass) parse cleanly
    through load_traces, reader.ml_dispatches, and validate()."""
    rec = tmp_path / "m4_ml.jsonl"
    rec.write_text("")
    meta = Path(f"{rec}.meta.jsonl")
    ev = Path(f"{rec}.events.jsonl")

    meta_lines = [
        {"phase": "start", "pid": 1, "epoch": 0, "format": "airlean-recording",
         "format_version": "2.5", "requires": ["snapshot-validity", "blob-store"], "dispatches": 0},
        {"phase": "ml_dispatch", "pid": 1, "epoch": 0, "cb": 1, "enc": 20,
         "pipeline": 30, "label": "conv_block", "arg_table": 40, "heap": 50},
        {"phase": "exit", "pid": 1, "epoch": 0, "dispatches": 0,
         "unsupported": ["MTL4MachineLearningCommandEncoder (its GPU work is not recorded)"]},
    ]
    meta.write_text("\n".join(json.dumps(x) for x in meta_lines) + "\n")

    ev_lines = [
        {"n": 0, "pid": 1, "epoch": 0, "ev": "mtl4", "q": 10},
        {"n": 1, "pid": 1, "epoch": 0, "ev": "cb", "cb": 1, "q": 0, "mtl4": 1},
        {"n": 2, "pid": 1, "epoch": 0, "ev": "opaque_pass", "cb": 1, "kind": "ml"},
        {"n": 3, "pid": 1, "epoch": 0, "ev": "enc", "enc": 20, "cb": 1, "kind": "ml", "concurrent": False, "mtl4": True},
        {"n": 4, "pid": 1, "epoch": 0, "ev": "ml_dispatch", "cb": 1, "enc": 20,
         "pipeline": 30, "label": "conv_block", "arg_table": 40, "heap": 50,
         "bufs": [["0x1000", 7], ["0x2000", 8]]},
        {"n": 5, "pid": 1, "epoch": 0, "ev": "barrier", "enc": 20, "cb": 1,
         "after": 1 << 30, "before": 1 << 30, "vis": 1},
        {"n": 6, "pid": 1, "epoch": 0, "ev": "end", "enc": 20},
        {"n": 7, "pid": 1, "epoch": 0, "ev": "commit", "cb": 1, "q": 10},
        {"n": 8, "pid": 1, "epoch": 0, "ev": "complete", "cb": 1, "status": 4},
    ]
    ev.write_text("\n".join(json.dumps(x) for x in ev_lines) + "\n")

    rep = validate(str(rec))
    assert not rep.problems, rep.problems

    traces = load_traces(ev)
    tr = traces[(1, 0)]
    assert tr.mtl4 is True
    assert tr.opaque_passes == [(2, 1, "ml")]
    assert len(tr.ml_dispatches) == 1
    assert tr.ml_dispatches[0]["label"] == "conv_block"
    assert tr.ml_dispatches[0]["bufs"] == [["0x1000", 7], ["0x2000", 8]]

    mls = ml_dispatches(rec)
    assert len(mls) == 1
    assert mls[0]["cb"] == 1 and mls[0]["enc"] == 20 and mls[0]["heap"] == 50
    assert mls[0]["bufs"] == [["0x1000", 7], ["0x2000", 8]]

    # Meta fallback when events file is absent
    ev.unlink()
    mls_meta = ml_dispatches(rec)
    assert len(mls_meta) == 1
    assert mls_meta[0]["label"] == "conv_block" and mls_meta[0]["n"] is None


# --------------------------------------------------------------------------- Live GPU tests

_M4_TEX_OBJCPP = r"""
#import <Foundation/Foundation.h>
#import <Metal/Metal.h>
#include <cstdio>
#include <cstring>

static const char *kCleanMSL = R"MSL(
#include <metal_stdlib>
using namespace metal;
kernel void tex_to_buf_clean(texture2d<float, access::read> tex [[texture(0)]],
                             device float* out [[buffer(0)]],
                             uint i [[thread_position_in_grid]]) {
    out[i] = tex.read(uint2(i, 0)).x * 2.0f + 1.0f;
}
)MSL";

static const char *kBuggyMSL = R"MSL(
#include <metal_stdlib>
using namespace metal;
kernel void tex_to_buf_oob(texture2d<float, access::read> tex [[texture(0)]],
                           device float* out [[buffer(0)]],
                           uint i [[thread_position_in_grid]]) {
    float v = tex.read(uint2(i, 0)).x;
    out[i + 64] = v * 2.0f + 1.0f;
}
)MSL";

int main(int argc, char **argv) {
    @autoreleasepool {
        if (@available(macOS 26.0, *)) {
            bool buggy = (argc > 1 && std::strcmp(argv[1], "buggy") == 0);
            id<MTLDevice> dev = MTLCreateSystemDefaultDevice();
            if (!dev || ![dev respondsToSelector:@selector(newMTL4CommandQueue)]) {
                std::fprintf(stderr, "no Metal 4 device\n");
                return 2;
            }
            NSError *err = nil;
            id<MTL4Compiler> comp = [dev newCompilerWithDescriptor:[MTL4CompilerDescriptor new] error:&err];
            if (!comp) { std::fprintf(stderr, "compiler failed: %s\n", err.localizedDescription.UTF8String); return 3; }

            MTL4LibraryDescriptor *ld = [MTL4LibraryDescriptor new];
            ld.source = buggy ? [NSString stringWithUTF8String:kBuggyMSL]
                              : [NSString stringWithUTF8String:kCleanMSL];
            id<MTLLibrary> lib = [comp newLibraryWithDescriptor:ld error:&err];
            if (!lib) { std::fprintf(stderr, "lib failed: %s\n", err.localizedDescription.UTF8String); return 4; }

            MTL4LibraryFunctionDescriptor *fd = [MTL4LibraryFunctionDescriptor new];
            fd.library = lib;
            fd.name = buggy ? @"tex_to_buf_oob" : @"tex_to_buf_clean";
            MTL4ComputePipelineDescriptor *pd = [MTL4ComputePipelineDescriptor new];
            pd.computeFunctionDescriptor = fd;
            id<MTLComputePipelineState> pso = [comp newComputePipelineStateWithDescriptor:pd
                                                                      compilerTaskOptions:nil
                                                                                    error:&err];
            if (!pso) { std::fprintf(stderr, "pso failed: %s\n", err.localizedDescription.UTF8String); return 5; }

            const NSUInteger N = 16;
            const NSUInteger bpr = 256; // aligned bytesPerRow for R32Float 16x1
            id<MTLBuffer> tbuf = [dev newBufferWithLength:bpr options:MTLResourceStorageModeShared];
            float *tp = (float *)tbuf.contents;
            for (NSUInteger i = 0; i < N; i++) tp[i] = (float)(i + 1);
            MTLTextureDescriptor *td = [MTLTextureDescriptor texture2DDescriptorWithPixelFormat:MTLPixelFormatR32Float
                                                                                          width:N
                                                                                         height:1
                                                                                      mipmapped:NO];
            td.storageMode = MTLStorageModeShared;
            td.usage = MTLTextureUsageShaderRead;
            id<MTLTexture> tex = [tbuf newTextureWithDescriptor:td offset:0 bytesPerRow:bpr];
            if (!tex) { std::fprintf(stderr, "buffer-backed texture failed\n"); return 6; }

            id<MTLBuffer> out = [dev newBufferWithLength:N * sizeof(float) options:MTLResourceStorageModeShared];
            std::memset(out.contents, 0, N * sizeof(float));

            id<MTL4CommandQueue> q = [dev newMTL4CommandQueue];
            id<MTL4CommandAllocator> alloc = [dev newCommandAllocator];
            MTL4ArgumentTableDescriptor *atd = [MTL4ArgumentTableDescriptor new];
            atd.maxBufferBindCount = 4;
            atd.maxTextureBindCount = 2;
            id<MTL4ArgumentTable> at = [dev newArgumentTableWithDescriptor:atd error:&err];
            if (!at) { std::fprintf(stderr, "argtable failed: %s\n", err.localizedDescription.UTF8String); return 7; }

            id<MTLResidencySet> rs = [dev newResidencySetWithDescriptor:[MTLResidencySetDescriptor new] error:&err];
            [rs addAllocation:tbuf];
            [rs addAllocation:tex];
            [rs addAllocation:out];
            [rs commit];
            [q addResidencySet:rs];

            id<MTL4CommandBuffer> cb = [dev newCommandBuffer];
            [cb beginCommandBufferWithAllocator:alloc];
            id<MTL4ComputeCommandEncoder> enc = [cb computeCommandEncoder];
            [enc setComputePipelineState:pso];
            [enc setArgumentTable:at];
            [at setTexture:tex.gpuResourceID atIndex:0];
            [at setAddress:out.gpuAddress atIndex:0];
            [enc dispatchThreads:MTLSizeMake(N, 1, 1) threadsPerThreadgroup:MTLSizeMake(N, 1, 1)];
            [enc endEncoding];
            [cb endCommandBuffer];

            id<MTLSharedEvent> ev = [dev newSharedEvent];
            [q commit:&cb count:1];
            [q signalEvent:ev value:1];
            if (![ev waitUntilSignaledValue:1 timeoutMS:5000]) {
                std::fprintf(stderr, "timeout\n");
                return 8;
            }
            usleep(150000);
            float *op = (float *)out.contents;
            std::printf("ok %.1f %.1f\n", op[0], op[N - 1]);
            return 0;
        }
        std::fprintf(stderr, "macOS 26+ required\n");
        return 2;
    }
}
"""


@pytest.mark.gpu
def test_live_mtl4_objcpp_argtable_texture_clean_and_oob_confirmed(tmp_path: Path) -> None:
    """Compile and run an ObjC++ Metal 4 binary binding a buffer-backed texture + output buffer
    via MTL4ArgumentTable, record via airlean, and verify Stage A replays natively via Metal 4,
    confirms OOB write (CONFIRMED), and produces 0 findings on the clean variant."""
    if not _has_mtl4():
        pytest.skip("Metal 4 not available")
    ensure_built()

    src_path = tmp_path / "m4_tex.mm"
    bin_path = tmp_path / "m4_tex"
    src_path.write_text(_M4_TEX_OBJCPP)
    comp = subprocess.run(
        ["clang++", "-std=c++17", "-fobjc-arc", "-O2",
         "-framework", "Foundation", "-framework", "Metal",
         str(src_path), "-o", str(bin_path)],
        capture_output=True, text=True, timeout=60,
    )
    assert comp.returncode == 0, f"clang++ failed:\n{comp.stderr}"

    # 1. Clean variant: full texture descriptor captured, native Metal 4 replay, 0 findings
    rec_clean = tmp_path / "clean.jsonl"
    env_clean = recorder_env(rec_clean, os.environ, snapshot=True)
    p_clean = subprocess.run([str(bin_path), "clean"], env=env_clean, capture_output=True, text=True, timeout=60)
    assert p_clean.returncode == 0, f"clean binary failed:\nstdout={p_clean.stdout}\nstderr={p_clean.stderr}"
    assert not validate(str(rec_clean)).problems
    ds_clean = load_jsonl(rec_clean)
    assert len(ds_clean) == 1
    d_clean = ds_clean[0]
    assert "mtl4" in d_clean.origin.split()
    assert "argument-table-resource(unsupported)" not in d_clean.origin
    assert "unknown-gpu-address(unsupported)" not in d_clean.origin
    texs = d_clean.extra.get("textures") or []
    assert len(texs) == 1
    assert texs[0]["index"] == 0 and texs[0]["pixel_format"] == 55 and texs[0]["width"] == 16
    assert texs[0].get("buffer") and texs[0].get("bytes_per_row") == 256
    assert not_replayable(d_clean) == ""
    assert chained_inputs({}, d_clean)[1] is True

    g = run_on_gpu(d_clean, isolate=False)
    assert g.status == "ok", g.error
    got = struct.unpack("<16f", g.buffers_out[0])
    assert got == tuple(float(i + 1) * 2.0 + 1.0 for i in range(16))

    res_clean = check_dispatches([d_clean], validate=True, workers=1, timeout_s=30)
    assert res_clean[0].status == "ok" and not res_clean[0].findings, res_clean[0]

    # 2. Buggy OOB variant: Stage A catches OOB write as CONFIRMED
    rec_bug = tmp_path / "buggy.jsonl"
    env_bug = recorder_env(rec_bug, os.environ, snapshot=True)
    p_bug = subprocess.run([str(bin_path), "buggy"], env=env_bug, capture_output=True, text=True, timeout=60)
    assert p_bug.returncode == 0, f"buggy binary failed:\nstdout={p_bug.stdout}\nstderr={p_bug.stderr}"
    ds_bug = load_jsonl(rec_bug)
    assert len(ds_bug) == 1
    assert not_replayable(ds_bug[0]) == ""
    assert chained_inputs({}, ds_bug[0])[1] is True
    res_bug = check_dispatches(ds_bug, validate=True, workers=1, timeout_s=30)
    assert any(f.tier == CONFIRMED and f.kind == "oob-write" for f in res_bug[0].findings), res_bug[0]


_M4_SAMPLER_SCRIPT = """
import struct, sys, time
import Metal

buggy = sys.argv[1] == "buggy"
SRC = '''
#include <metal_stdlib>
using namespace metal;
kernel void sample_k(texture2d<float, access::sample> t [[texture(0)]],
                     sampler s [[sampler(0)]],
                     device float* out [[buffer(0)]],
                     uint i [[thread_position_in_grid]]) {
    float4 c = t.sample(s, float2((float(i) + 0.5f) / 8.0f, 0.5f));
    out[i + (BUGGY ? 64u : 0u)] = c.x;
}
'''.replace("BUGGY", "true" if buggy else "false")

dev = Metal.MTLCreateSystemDefaultDevice()
comp, err = dev.newCompilerWithDescriptor_error_(Metal.MTL4CompilerDescriptor.new(), None)
ld = Metal.MTL4LibraryDescriptor.new()
ld.setSource_(SRC)
lib, err = comp.newLibraryWithDescriptor_error_(ld, None)
assert lib is not None, err
fd = Metal.MTL4LibraryFunctionDescriptor.new()
fd.setLibrary_(lib)
fd.setName_("sample_k")
pd = Metal.MTL4ComputePipelineDescriptor.new()
pd.setComputeFunctionDescriptor_(fd)
pso, err = comp.newComputePipelineStateWithDescriptor_compilerTaskOptions_error_(pd, None, None)
assert pso is not None, err

N = 8
td = Metal.MTLTextureDescriptor.texture2DDescriptorWithPixelFormat_width_height_mipmapped_(
    Metal.MTLPixelFormatR32Float, N, 1, False)
td.setUsage_(Metal.MTLTextureUsageShaderRead)
tex = dev.newTextureWithDescriptor_(td)
sd = Metal.MTLSamplerDescriptor.new()
sd.setSupportArgumentBuffers_(True)
smp = dev.newSamplerStateWithDescriptor_(sd)
out = dev.newBufferWithLength_options_(N * 4, Metal.MTLResourceStorageModeShared)

q = dev.newMTL4CommandQueue()
alloc = dev.newCommandAllocator()
atd = Metal.MTL4ArgumentTableDescriptor.new()
atd.setMaxBufferBindCount_(4)
atd.setMaxTextureBindCount_(2)
atd.setMaxSamplerStateBindCount_(2)
at, err = dev.newArgumentTableWithDescriptor_error_(atd, None)
rs, err = dev.newResidencySetWithDescriptor_error_(Metal.MTLResidencySetDescriptor.new(), None)
rs.addAllocation_(tex)
rs.addAllocation_(out)
rs.commit()
q.addResidencySet_(rs)

cb = dev.newCommandBuffer()
cb.beginCommandBufferWithAllocator_(alloc)
enc = cb.computeCommandEncoder()
enc.setComputePipelineState_(pso)
enc.setArgumentTable_(at)
at.setTexture_atIndex_(tex.gpuResourceID(), 0)
at.setSamplerState_atIndex_(smp.gpuResourceID(), 0)
at.setAddress_atIndex_(out.gpuAddress(), 0)
enc.dispatchThreads_threadsPerThreadgroup_(Metal.MTLSizeMake(N, 1, 1), Metal.MTLSizeMake(N, 1, 1))
enc.endEncoding()
cb.endCommandBuffer()
ev = dev.newSharedEvent()
q.commit_count_([cb], 1)
q.signalEvent_value_(ev, 1)
assert ev.waitUntilSignaledValue_timeoutMS_(1, 5000)
time.sleep(0.15)
"""


@pytest.mark.gpu
def test_live_mtl4_argtable_standalone_texture_and_sampler_inexact_no_fp(tmp_path: Path) -> None:
    """Metal 4 standalone texture + sampler replay natively via MTL4ArgumentTable; standalone
    texels + sampler stay marked inexact so any OOB stays SUSPECT (0% FP) and clean has 0 findings."""
    if not _has_mtl4():
        pytest.skip("Metal 4 not available")
    ensure_built()

    for mode in ("clean", "buggy"):
        rec = tmp_path / f"smp_{mode}.jsonl"
        env = recorder_env(rec, os.environ, snapshot=True)
        proc = subprocess.run([sys.executable, "-c", _M4_SAMPLER_SCRIPT, mode],
                              env=env, capture_output=True, text=True, timeout=60)
        assert proc.returncode == 0, f"{mode} failed:\nstdout={proc.stdout}\nstderr={proc.stderr}"
        ds = load_jsonl(rec)
        assert len(ds) == 1
        d = ds[0]
        assert d.extra.get("samplers") == [0]
        assert len(d.extra.get("textures") or ()) == 1
        assert d.extra["textures"][0]["pixel_format"] == 55
        assert not_replayable(d) == ""
        assert chained_inputs({}, d)[1] is False

        res = check_dispatches([d], validate=True, workers=1, timeout_s=30)
        if mode == "clean":
            assert res[0].status == "ok" and not res[0].findings, res[0]
        else:
            assert res[0].findings and all(f.tier == SUSPECT for f in res[0].findings), res[0]


_M4_RT_SCRIPT = """
import struct, sys, time
import Metal

buggy = sys.argv[1] == "buggy"
SRC = '''
#include <metal_stdlib>
using namespace metal;
using namespace metal::raytracing;
kernel void rt_m4_k(primitive_acceleration_structure accel [[buffer(0)]],
                    device float* out [[buffer(1)]],
                    uint i [[thread_position_in_grid]]) {
    ray r;
    r.origin = float3(0.25f, 0.25f, -1.0f);
    r.direction = float3(0.0f, 0.0f, 1.0f);
    r.min_distance = 0.001f;
    r.max_distance = 10.0f;
    intersector<triangle_data> inter;
    auto hit = inter.intersect(r, accel);
    if (hit.type == intersection_type::triangle) {
        out[i + (BUGGY ? 64u : 0u)] = hit.distance;
    }
}
'''.replace("BUGGY", "true" if buggy else "false")

dev = Metal.MTLCreateSystemDefaultDevice()
if not dev.supportsRaytracing():
    sys.exit(0)
lib, err = dev.newLibraryWithSource_options_error_(SRC, None, None)
assert lib is not None, err
pso, err = dev.newComputePipelineStateWithFunction_error_(lib.newFunctionWithName_("rt_m4_k"), None)
assert pso is not None, err

vbuf = dev.newBufferWithLength_options_(36, Metal.MTLResourceStorageModeShared)
vbuf.contents().as_buffer(36)[:] = struct.pack("<9f", 0, 0, 0, 1, 0, 0, 0, 1, 0)
gd = Metal.MTL4AccelerationStructureTriangleGeometryDescriptor.new()
gd.setVertexBuffer_(Metal.MTL4BufferRangeMake(vbuf.gpuAddress(), 36))
gd.setVertexStride_(12)
gd.setVertexFormat_(Metal.MTLAttributeFormatFloat3)
gd.setTriangleCount_(1)
ad = Metal.MTL4PrimitiveAccelerationStructureDescriptor.new()
ad.setGeometryDescriptors_([gd])
sz = dev.accelerationStructureSizesWithDescriptor_(ad)
accel = dev.newAccelerationStructureWithSize_(sz.accelerationStructureSize)
scratch = dev.newBufferWithLength_options_(max(16, int(sz.buildScratchBufferSize)), Metal.MTLResourceStorageModePrivate)
out = dev.newBufferWithLength_options_(16, Metal.MTLResourceStorageModeShared)
out.contents().as_buffer(16)[:] = bytes(16)

q = dev.newMTL4CommandQueue()
alloc = dev.newCommandAllocator()
atd = Metal.MTL4ArgumentTableDescriptor.new()
atd.setMaxBufferBindCount_(4)
at, err = dev.newArgumentTableWithDescriptor_error_(atd, None)
rs, err = dev.newResidencySetWithDescriptor_error_(Metal.MTLResidencySetDescriptor.new(), None)
for r in (vbuf, accel, scratch, out):
    rs.addAllocation_(r)
rs.commit()
q.addResidencySet_(rs)

cb = dev.newCommandBuffer()
cb.beginCommandBufferWithAllocator_(alloc)
enc = cb.computeCommandEncoder()
enc.buildAccelerationStructure_descriptor_scratchBuffer_(
    accel, ad, Metal.MTL4BufferRangeMake(scratch.gpuAddress(), scratch.length()))
enc.barrierAfterEncoderStages_beforeEncoderStages_visibilityOptions_(
    Metal.MTLStageAccelerationStructure, Metal.MTLStageDispatch, Metal.MTL4VisibilityOptionDevice)
enc.setComputePipelineState_(pso)
enc.setArgumentTable_(at)
at.setResource_atBufferIndex_(accel.gpuResourceID(), 0)
at.setAddress_atIndex_(out.gpuAddress(), 1)
enc.dispatchThreads_threadsPerThreadgroup_(Metal.MTLSizeMake(4, 1, 1), Metal.MTLSizeMake(4, 1, 1))
enc.endEncoding()
cb.endCommandBuffer()
ev = dev.newSharedEvent()
q.commit_count_([cb], 1)
q.signalEvent_value_(ev, 1)
assert ev.waitUntilSignaledValue_timeoutMS_(1, 5000)
time.sleep(0.15)
"""


@pytest.mark.gpu
def test_live_mtl4_argtable_acceleration_structure_capture_and_replay(tmp_path: Path) -> None:
    """Metal 4 acceleration structure built on MTL4ComputeCommandEncoder and bound via
    MTL4ArgumentTable setResource:atBufferIndex: is captured into acceleration_structures,
    replays natively via Metal 4, confirms hit-guarded OOB write, and has 0 findings when clean."""
    if not _has_mtl4():
        pytest.skip("Metal 4 not available")
    import Metal
    if not Metal.MTLCreateSystemDefaultDevice().supportsRaytracing():
        pytest.skip("Raytracing not supported on this device")
    ensure_built()

    rec_clean = tmp_path / "rt_clean.jsonl"
    env = recorder_env(rec_clean, os.environ, snapshot=True)
    p = subprocess.run([sys.executable, "-c", _M4_RT_SCRIPT, "clean"],
                       env=env, capture_output=True, text=True, timeout=60)
    assert p.returncode == 0, f"rt clean failed:\nstdout={p.stdout}\nstderr={p.stderr}"
    ds = load_jsonl(rec_clean)
    assert len(ds) == 1
    d = ds[0]
    assert "mtl4" in d.origin.split()
    assert "argument-table-resource(unsupported)" not in d.origin, d.origin
    assert raytrace.is_replayable(d), d.extra
    assert not_replayable(d) == ""

    g = run_on_gpu(d, isolate=False)
    assert g.status == "ok", g.error
    assert struct.unpack("<4f", g.buffers_out[1]) == (1.0, 1.0, 1.0, 1.0)
    res_clean = check_dispatches([d], validate=True, workers=1, timeout_s=30)
    assert res_clean[0].status == "ok" and not res_clean[0].findings, res_clean[0]

    rec_bug = tmp_path / "rt_buggy.jsonl"
    env_b = recorder_env(rec_bug, os.environ, snapshot=True)
    pb = subprocess.run([sys.executable, "-c", _M4_RT_SCRIPT, "buggy"],
                        env=env_b, capture_output=True, text=True, timeout=60)
    assert pb.returncode == 0, f"rt buggy failed:\nstdout={pb.stdout}\nstderr={pb.stderr}"
    ds_b = load_jsonl(rec_bug)
    assert len(ds_b) == 1 and not_replayable(ds_b[0]) == ""
    res_b = check_dispatches(ds_b, validate=True, workers=1, timeout_s=30)
    assert any(f.tier == CONFIRMED and f.kind == "oob-write" for f in res_b[0].findings), res_b[0]


_M4_ML_ENC_SCRIPT = """
import time
import Metal

dev = Metal.MTLCreateSystemDefaultDevice()
q = dev.newMTL4CommandQueue()
alloc = dev.newCommandAllocator()
atd = Metal.MTL4ArgumentTableDescriptor.new()
atd.setMaxBufferBindCount_(4)
at, err = dev.newArgumentTableWithDescriptor_error_(atd, None)
buf = dev.newBufferWithLength_options_(64, Metal.MTLResourceStorageModeShared)
at.setAddress_atIndex_(buf.gpuAddress(), 0)

cb = dev.newCommandBuffer()
cb.beginCommandBufferWithAllocator_(alloc)
ml = cb.machineLearningCommandEncoder()
if ml is not None:
    ml.setArgumentTable_(at)
    ml.barrierAfterEncoderStages_beforeEncoderStages_visibilityOptions_(
        Metal.MTLStageMachineLearning, Metal.MTLStageMachineLearning, Metal.MTL4VisibilityOptionDevice)
    ml.endEncoding()
cb.endCommandBuffer()
ev = dev.newSharedEvent()
q.commit_count_([cb], 1)
q.signalEvent_value_(ev, 1)
assert ev.waitUntilSignaledValue_timeoutMS_(1, 5000)
time.sleep(0.15)
"""


@pytest.mark.gpu
def test_live_mtl4_ml_encoder_events_and_opaque_gating(tmp_path: Path) -> None:
    """Live MTL4MachineLearningCommandEncoder records enc(kind=ml), opaque_pass(kind=ml),
    barrier, and end events while conservatively noting unrecorded ML GPU work."""
    if not _has_mtl4():
        pytest.skip("Metal 4 not available")
    ensure_built()
    rec = tmp_path / "m4_ml_live.jsonl"
    env = recorder_env(rec, os.environ, snapshot=True)
    proc = subprocess.run([sys.executable, "-c", _M4_ML_ENC_SCRIPT],
                          env=env, capture_output=True, text=True, timeout=60)
    assert proc.returncode == 0, f"ml enc script failed:\nstdout={proc.stdout}\nstderr={proc.stderr}"
    assert not validate(str(rec)).problems

    ev_path = Path(f"{rec}.events.jsonl")
    tr = next(iter(load_traces(ev_path).values()))
    assert tr.mtl4 is True
    assert any(kind == "ml" for _n, _cb, kind in tr.opaque_passes)
    assert any(e.get("kind") == "ml" for e in tr.encs.values())
