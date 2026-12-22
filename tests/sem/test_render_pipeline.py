"""Tests for Metal Graphics Pipeline Support (Vertex / Fragment / Mesh / Object + stage-in).

Covers:
1. Stage B Lean semantics (`AIRLean.Sem.Render`, `IR.Parse`, `Sem.EvalDriver`, `Check.Replay`):
   - Vertex shader deterministic `[[vertex_id]]` OOB write -> DEFINITE + VERIFIED vs fixed (0 findings)
   - Vertex shader `[[stage_in]]`-dependent OOB -> SUSPECT (zero FP)
   - Fragment shader interpolated `[[stage_in]]` / `[[position]]`-dependent OOB -> SUSPECT (zero FP)
   - Fragment shader unconditional OOB -> DEFINITE + VERIFIED vs clean (0 findings)
   - Object and Mesh shaders with `[[payload]]` / `mesh_grid_properties` / `mesh<...>` -> DEFINITE + VERIFIED vs clean
2. Stage A validation message parsing & offscreen render replay helpers (`airlean.gpu.render_replay`)
3. Live `@pytest.mark.gpu` E2E test:
   - Compiles and runs a native ObjC++ Metal offscreen render pass (vertex `[[stage_in]]` buggy vs fixed,
     and fragment shader OOB buggy vs fixed), records with `airlean record`, and verifies Stage A
     CONFIRMED `oob-write` on buggy draws and 0 findings on clean draws.
"""
from __future__ import annotations

import json
import subprocess
import sys

import numpy as np
import pytest

from airlean.air.compile import compile_metal
from airlean.dispatch import CONFIRMED, DEFINITE, SUSPECT, BufferBinding, Dispatch
from airlean.engine import verify
from airlean.gpu import check as gpucheck
from airlean.gpu import render_replay
from airlean.lean import stageb as leanstageb
from airlean.record import reader as recreader


def _buf(index: int, arr: np.ndarray) -> BufferBinding:
    raw = np.ascontiguousarray(arr).tobytes()
    return BufferBinding(
        index=index,
        buffer_id=f"b{index}",
        length=len(raw),
        data=raw,
        data_valid=True,
    )


def _dispatch(
    kernel: str,
    grid: tuple[int, ...],
    tpt: tuple[int, ...],
    buffers: list[BufferBinding] | None = None,
) -> Dispatch:
    g = (grid + (1, 1))[:3]
    t = (tpt + (1, 1))[:3]
    return Dispatch(
        kernel=kernel,
        dispatch_kind="threads",
        grid=g,
        threads_per_threadgroup=t,
        buffers=buffers or [],
    )


def _verify_definite(tmp_path, tag: str, finding, d: Dispatch, ll: str) -> None:
    rec = tmp_path / f"{tag}.jsonl"
    rec.write_text(d.to_json() + "\n")
    lines = verify.dispatch_lines(rec, {d.key()})
    cert = verify.certificate(finding, d, d, ll, rec, lines[d.key()])
    cp = tmp_path / f"{tag}.cert.json"
    cp.write_text(json.dumps(cert))
    verdict, why = verify.lean_check(cp)
    assert verdict == verify.VERIFIED, why


_GRAPHICS_SHADERS_SRC = """
#include <metal_stdlib>
using namespace metal;

struct VertexIn {
    float4 pos [[attribute(0)]];
    float2 uv  [[attribute(1)]];
};

struct VertexOut {
    float4 position [[position]];
    float2 uv;
};

vertex VertexOut vs_oob_bug(
    VertexIn in [[stage_in]],
    uint vid [[vertex_id]],
    device float* out [[buffer(0)]]
) {
    out[vid + 4] = 1.0f;
    VertexOut o;
    o.position = in.pos;
    o.uv = in.uv;
    return o;
}

vertex VertexOut vs_oob_ok(
    VertexIn in [[stage_in]],
    uint vid [[vertex_id]],
    device float* out [[buffer(0)]]
) {
    out[vid] = 1.0f;
    VertexOut o;
    o.position = in.pos;
    o.uv = in.uv;
    return o;
}

vertex VertexOut vs_stagein_dep_oob(
    VertexIn in [[stage_in]],
    uint vid [[vertex_id]],
    device float* out [[buffer(0)]]
) {
    // Depends on stage_in attribute -> MUST be SUSPECT (not DEFINITE)
    uint idx = uint(in.pos.x) + 10u;
    out[idx] = float(vid);
    VertexOut o;
    o.position = in.pos;
    o.uv = in.uv;
    return o;
}

fragment float4 fs_interp_dep_oob(
    VertexOut in [[stage_in]],
    device float* out [[buffer(0)]]
) {
    // Address depends on interpolated stage_in uv -> MUST be SUSPECT (zero FP)
    uint idx = uint(in.uv.x) + 10u;
    out[idx] = 1.0f;
    return float4(1.0f);
}

fragment float4 fs_interp_branch_oob(
    VertexOut in [[stage_in]],
    device float* out [[buffer(0)]]
) {
    // Branch condition depends on interpolated screen-space position -> MUST be SUSPECT (zero FP)
    if (in.position.x == 0.0f) {
        out[10] = 1.0f;
    }
    return float4(1.0f);
}

fragment float4 fs_uncond_oob_bug(
    VertexOut in [[stage_in]],
    device float* out [[buffer(0)]]
) {
    // Unconditional OOB independent of raster interpolation -> DEFINITE + VERIFIED
    out[10] = 1.0f;
    return in.position;
}

fragment float4 fs_ok(
    VertexOut in [[stage_in]],
    device float* out [[buffer(0)]]
) {
    out[0] = in.uv.x;
    return float4(1.0f);
}

struct MeshPayload { float scale; };
using TriMesh = mesh<VertexOut, void, 3, 1, topology::triangle>;

[[object]] void os_oob_bug(
    uint tid [[thread_position_in_grid]],
    object_data MeshPayload& payload [[payload]],
    mesh_grid_properties mgp,
    device float* out [[buffer(0)]]
) {
    payload.scale = 1.0f;
    mgp.set_threadgroups_per_grid(uint3(1, 1, 1));
    out[tid + 4] = 2.0f;
}

[[object]] void os_ok(
    uint tid [[thread_position_in_grid]],
    object_data MeshPayload& payload [[payload]],
    mesh_grid_properties mgp,
    device float* out [[buffer(0)]]
) {
    payload.scale = 1.0f;
    mgp.set_threadgroups_per_grid(uint3(1, 1, 1));
    out[tid] = 2.0f;
}

[[mesh]] void ms_oob_bug(
    TriMesh output,
    const object_data MeshPayload& payload [[payload]],
    uint tid [[thread_position_in_threadgroup]],
    device float* out [[buffer(0)]]
) {
    VertexOut v;
    v.position = float4(0.0f, 0.0f, 0.0f, 1.0f);
    v.uv = float2(0.0f, 0.0f);
    if (tid < 3u) output.set_vertex(tid, v);
    if (tid == 0u) {
        output.set_index(0, 0);
        output.set_index(1, 1);
        output.set_index(2, 2);
        output.set_primitive_count(1);
    }
    out[tid + 4] = 3.0f;
}

[[mesh]] void ms_ok(
    TriMesh output,
    const object_data MeshPayload& payload [[payload]],
    uint tid [[thread_position_in_threadgroup]],
    device float* out [[buffer(0)]]
) {
    VertexOut v;
    v.position = float4(0.0f, 0.0f, 0.0f, 1.0f);
    v.uv = float2(0.0f, 0.0f);
    if (tid < 3u) output.set_vertex(tid, v);
    if (tid == 0u) {
        output.set_index(0, 0);
        output.set_index(1, 1);
        output.set_index(2, 2);
        output.set_primitive_count(1);
    }
    out[tid] = payload.scale;
}
"""


# --------------------------------------------------------------------------- Stage B tests (no GPU)
@pytest.mark.toolchain
@pytest.mark.parametrize("k", ["vs_oob_bug", "vs_oob_ok", "vs_stagein_dep_oob"])
def test_stage_b_vertex_shader_bug_fixed_and_stagein_taint(tmp_path, k):
    """Vertex shader: deterministic vertex_id OOB is DEFINITE + VERIFIED, fixed twin is clean,
    and stage_in-dependent OOB is safely downgraded to SUSPECT (0 FP)."""
    src = tmp_path / "gfx.metal"
    src.write_text(_GRAPHICS_SHADERS_SRC)
    ll = str(compile_metal(src, std="metal3.0"))
    d = _dispatch(k, (4,), (4,), buffers=[_buf(0, np.zeros(4, dtype=np.float32))])
    r = leanstageb.run_dispatch(ll, d)
    assert r.unsupported is None, r.unsupported
    if k == "vs_oob_bug":
        oobs = [f for f in r.findings if f.kind == "oob-write"]
        assert len(oobs) == 1 and oobs[0].tier == DEFINITE, r.findings
        _verify_definite(tmp_path, k, oobs[0], d, ll)
    elif k == "vs_stagein_dep_oob":
        oobs = [f for f in r.findings if f.kind == "oob-write"]
        assert oobs and all(f.tier == SUSPECT for f in oobs), r.findings
    else:
        assert r.findings == [], r.findings


@pytest.mark.toolchain
@pytest.mark.parametrize("k", ["fs_interp_dep_oob", "fs_interp_branch_oob", "fs_uncond_oob_bug", "fs_ok"])
def test_stage_b_fragment_shader_interpolation_taint_and_uncond_oob(tmp_path, k):
    """Fragment shader: interpolated stage_in/position-dependent accesses stay SUSPECT (0 FP),
    unconditional OOB is DEFINITE + VERIFIED, and clean fragment shader produces 0 findings."""
    src = tmp_path / "gfx.metal"
    src.write_text(_GRAPHICS_SHADERS_SRC)
    ll = str(compile_metal(src, std="metal3.0"))
    d = _dispatch(k, (1,), (1,), buffers=[_buf(0, np.zeros(4, dtype=np.float32))])
    r = leanstageb.run_dispatch(ll, d)
    assert r.unsupported is None, r.unsupported
    if k == "fs_uncond_oob_bug":
        oobs = [f for f in r.findings if f.kind == "oob-write"]
        assert len(oobs) == 1 and oobs[0].tier == DEFINITE, r.findings
        _verify_definite(tmp_path, k, oobs[0], d, ll)
    elif k in ("fs_interp_dep_oob", "fs_interp_branch_oob"):
        oobs = [f for f in r.findings if f.kind == "oob-write"]
        assert oobs and all(f.tier == SUSPECT for f in oobs), r.findings
    else:
        assert r.findings == [], r.findings


@pytest.mark.toolchain
@pytest.mark.parametrize("k", ["os_oob_bug", "os_ok", "ms_oob_bug", "ms_ok"])
def test_stage_b_object_and_mesh_shaders(tmp_path, k):
    """Object and mesh shaders (`!air.object`, `!air.mesh`) parse, evaluate, and verify cleanly."""
    src = tmp_path / "gfx.metal"
    src.write_text(_GRAPHICS_SHADERS_SRC)
    ll = str(compile_metal(src, std="metal3.0"))
    d = _dispatch(k, (4,), (4,), buffers=[_buf(0, np.zeros(4, dtype=np.float32))])
    r = leanstageb.run_dispatch(ll, d)
    assert r.unsupported is None, r.unsupported
    if k.endswith("_bug"):
        oobs = [f for f in r.findings if f.kind == "oob-write"]
        assert len(oobs) == 1 and oobs[0].tier == DEFINITE, r.findings
        _verify_definite(tmp_path, k, oobs[0], d, ll)
    else:
        assert r.findings == [], r.findings


def test_stage_a_validation_parser_matches_graphics_shader_stages():
    """Stage A validation parser recognizes vertex, fragment, mesh, and object function names."""
    for stage, fn in [("vertex", "vs_main"), ("fragment", "fs_main"), ("mesh", "ms_main"), ("object", "os_main")]:
        msg = f"Invalid store in 'device' address space at offset 16 executing {stage} function \"{fn}\""
        parsed = gpucheck._parse_validation([msg])
        assert len(parsed) == 1
        assert parsed[0]["op"] == "store"
        assert parsed[0]["offset"] == 16
        assert parsed[0]["function"] == fn

    d = Dispatch(
        kernel="vs_main",
        dispatch_kind="render",
        extra={
            "stage": "render",
            "render": {
                "draw_kind": "primitives",
                "vertex_function": {"kernel": "vs_main", "source": "vertex void vs_main() {}"},
                "fragment_function": {"kernel": "fs_main", "source": "fragment float4 fs_main() { return 0; }"},
                "vertex_buffers": [],
                "fragment_buffers": [],
            },
        },
    )
    assert render_replay.is_render_dispatch(d)
    assert render_replay.render_function_names(d) == ["vs_main", "fs_main"]
    assert render_replay.render_not_replayable(d) == ""
    assert render_replay.render_inputs_exact(d) is True
    assert gpucheck.about({"function": "fs_main"}, d) is True
    assert gpucheck.about({"function": "other_fn"}, d) is False


# --------------------------------------------------------------------------- Live GPU E2E test
_LIVE_RENDER_OBJCPP = r"""
#import <Foundation/Foundation.h>
#import <Metal/Metal.h>
#include <cstdio>

static NSString *const kShaderSrc = @R"MSL(
#include <metal_stdlib>
using namespace metal;

struct VertexIn {
    float4 pos [[attribute(0)]];
};

struct VertexOut {
    float4 position [[position]];
};

// 1. Vertex shader with [[stage_in]] + device buffer OOB write (buggy)
vertex VertexOut vs_stagein_bug(
    VertexIn in [[stage_in]],
    uint vid [[vertex_id]],
    device float* out [[buffer(0)]]
) {
    out[vid + 4] = in.pos.x;   // out has 4 floats (16B): writes offsets 16, 20, 24 -> OOB!
    VertexOut o;
    o.position = in.pos;
    return o;
}

// 2. Vertex shader with [[stage_in]] + device buffer in-bounds write (fixed)
vertex VertexOut vs_stagein_ok(
    VertexIn in [[stage_in]],
    uint vid [[vertex_id]],
    device float* out [[buffer(0)]]
) {
    out[vid] = in.pos.x;       // in bounds for vid in {0, 1, 2}
    VertexOut o;
    o.position = in.pos;
    return o;
}

fragment float4 fs_noop(VertexOut in [[stage_in]]) {
    return float4(0.25f, 0.5f, 0.75f, 1.0f);
}

// Fullscreen triangle vertex shader (no stage_in) for fragment shader tests
vertex VertexOut vs_fullscreen(uint vid [[vertex_id]]) {
    float2 positions[3] = {
        float2(-1.0f, -1.0f),
        float2( 3.0f, -1.0f),
        float2(-1.0f,  3.0f)
    };
    VertexOut o;
    o.position = float4(positions[vid], 0.0f, 1.0f);
    return o;
}

// 3. Fragment shader with device buffer OOB write (buggy)
fragment float4 fs_oob_bug(
    VertexOut in [[stage_in]],
    device float* out [[buffer(0)]]
) {
    out[16] = 1.0f;            // out has 4 floats (16B): writes offset 64 -> OOB!
    return float4(1.0f, 0.0f, 0.0f, 1.0f);
}

// 4. Fragment shader with device buffer in-bounds write (fixed)
fragment float4 fs_oob_ok(
    VertexOut in [[stage_in]],
    device float* out [[buffer(0)]]
) {
    out[0] = 1.0f;             // in bounds
    return float4(0.0f, 1.0f, 0.0f, 1.0f);
}
)MSL";

static id<MTLRenderPipelineState> makePSO(
    id<MTLDevice> dev, id<MTLLibrary> lib, NSString *vsName, NSString *fsName, bool withStageIn
) {
    MTLRenderPipelineDescriptor *desc = [MTLRenderPipelineDescriptor new];
    desc.vertexFunction = [lib newFunctionWithName:vsName];
    desc.fragmentFunction = [lib newFunctionWithName:fsName];
    desc.colorAttachments[0].pixelFormat = MTLPixelFormatRGBA8Unorm;
    if (withStageIn) {
        MTLVertexDescriptor *vd = [MTLVertexDescriptor vertexDescriptor];
        vd.attributes[0].format = MTLVertexFormatFloat4;
        vd.attributes[0].offset = 0;
        vd.attributes[0].bufferIndex = 1;
        vd.layouts[1].stride = sizeof(float) * 4;
        vd.layouts[1].stepFunction = MTLVertexStepFunctionPerVertex;
        vd.layouts[1].stepRate = 1;
        desc.vertexDescriptor = vd;
    }
    NSError *err = nil;
    id<MTLRenderPipelineState> pso = [dev newRenderPipelineStateWithDescriptor:desc error:&err];
    if (!pso) {
        fprintf(stderr, "PSO error (%s/%s): %s\n", vsName.UTF8String, fsName.UTF8String,
                err.localizedDescription.UTF8String);
        exit(1);
    }
    return pso;
}

int main() {
    @autoreleasepool {
        id<MTLDevice> dev = MTLCreateSystemDefaultDevice();
        if (!dev) { fprintf(stderr, "no Metal device\n"); return 1; }
        NSError *err = nil;
        id<MTLLibrary> lib = [dev newLibraryWithSource:kShaderSrc options:nil error:&err];
        if (!lib) { fprintf(stderr, "lib error: %s\n", err.localizedDescription.UTF8String); return 1; }
        id<MTLCommandQueue> q = [dev newCommandQueue];

        MTLTextureDescriptor *td = [MTLTextureDescriptor texture2DDescriptorWithPixelFormat:MTLPixelFormatRGBA8Unorm
                                                                                      width:16
                                                                                     height:16
                                                                                  mipmapped:NO];
        td.usage = MTLTextureUsageRenderTarget;
        td.storageMode = MTLStorageModePrivate;
        id<MTLTexture> colorTex = [dev newTextureWithDescriptor:td];

        float verts[3 * 4] = {
            -1.0f, -1.0f, 0.0f, 1.0f,
             3.0f, -1.0f, 0.0f, 1.0f,
            -1.0f,  3.0f, 0.0f, 1.0f,
        };
        id<MTLBuffer> vbuf = [dev newBufferWithBytes:verts length:sizeof(verts) options:MTLResourceStorageModeShared];

        id<MTLRenderPipelineState> psoVsBug = makePSO(dev, lib, @"vs_stagein_bug", @"fs_noop", true);
        id<MTLRenderPipelineState> psoVsOk  = makePSO(dev, lib, @"vs_stagein_ok",  @"fs_noop", true);
        id<MTLRenderPipelineState> psoFsBug = makePSO(dev, lib, @"vs_fullscreen",  @"fs_oob_bug", false);
        id<MTLRenderPipelineState> psoFsOk  = makePSO(dev, lib, @"vs_fullscreen",  @"fs_oob_ok",  false);

        auto runDraw = [&](id<MTLRenderPipelineState> pso, bool bindVertexStage, bool bindFragStage) {
            id<MTLBuffer> outBuf = [dev newBufferWithLength:4 * sizeof(float) options:MTLResourceStorageModeShared];
            id<MTLCommandBuffer> cb = [q commandBuffer];
            MTLRenderPassDescriptor *rpd = [MTLRenderPassDescriptor renderPassDescriptor];
            rpd.colorAttachments[0].texture = colorTex;
            rpd.colorAttachments[0].loadAction = MTLLoadActionClear;
            rpd.colorAttachments[0].storeAction = MTLStoreActionDontCare;
            id<MTLRenderCommandEncoder> enc = [cb renderCommandEncoderWithDescriptor:rpd];
            [enc setRenderPipelineState:pso];
            if (bindVertexStage) {
                [enc setVertexBuffer:outBuf offset:0 atIndex:0];
                [enc setVertexBuffer:vbuf offset:0 atIndex:1];
            }
            if (bindFragStage) {
                [enc setFragmentBuffer:outBuf offset:0 atIndex:0];
            }
            [enc drawPrimitives:MTLPrimitiveTypeTriangle vertexStart:0 vertexCount:3];
            [enc endEncoding];
            [cb commit];
            [cb waitUntilCompleted];
        };

        runDraw(psoVsBug, true, false);
        runDraw(psoVsOk,  true, false);
        runDraw(psoFsBug, false, true);
        runDraw(psoFsOk,  false, true);
        printf("RENDER_DONE\n");
        return 0;
    }
}
"""


@pytest.mark.gpu
def test_live_gpu_render_record_and_stage_a_confirm(tmp_path):
    """End-to-end Apple Silicon GPU test for Metal Graphics pipelines:
    1. Compiles and runs an ObjC++ offscreen Metal render binary with vertex ([[stage_in]] +
       device buffer OOB buggy vs fixed) and fragment (OOB buffer write buggy vs fixed) passes.
    2. Records with `airlean record`, verifying render metadata (`stage == 'render'`,
       `vertex_descriptor`, attachment pixel formats/dimensions, stage buffers).
    3. Replays via Stage A (`check_dispatches`) under Metal Shader Validation and asserts
       CONFIRMED `oob-write` on both buggy draws and 0 findings on both clean draws."""
    mm = tmp_path / "render_live.mm"
    exe = tmp_path / "render_live"
    rec = tmp_path / "render_live.jsonl"
    mm.write_text(_LIVE_RENDER_OBJCPP)
    subprocess.run(
        ["clang++", "-std=c++17", "-fobjc-arc", str(mm),
         "-framework", "Metal", "-framework", "Foundation", "-o", str(exe)],
        check=True,
    )
    proc = subprocess.run(
        [sys.executable, "-m", "airlean", "record", str(rec), "--", str(exe)],
        capture_output=True,
        text=True,
        check=True,
    )
    assert "RENDER_DONE" in proc.stdout, proc.stderr

    dispatches = recreader.read_dispatches(rec)
    assert len(dispatches) == 4, [(d.kernel, d.dispatch_kind, d.extra.get("stage")) for d in dispatches]

    # Verify structured render metadata captured by interpose.m
    vs_bug, vs_ok, fs_bug, fs_ok = dispatches
    for d in dispatches:
        assert render_replay.is_render_dispatch(d)
        r = d.extra["render"]
        assert r["draw_kind"] == "primitives"
        assert r["pass"]["width"] == 16 and r["pass"]["height"] == 16
        assert r["pipeline"]["color_attachments"][0]["pixel_format"] == 70  # MTLPixelFormatRGBA8Unorm
        assert render_replay.render_inputs_exact(d), d.extra["render"]

    assert vs_bug.extra["render"]["vertex_function"]["kernel"] == "vs_stagein_bug"
    assert vs_bug.extra["render"]["vertex_descriptor"]["attributes"][0]["buffer_index"] == 1
    assert vs_ok.extra["render"]["vertex_function"]["kernel"] == "vs_stagein_ok"
    assert fs_bug.extra["render"]["fragment_function"]["kernel"] == "fs_oob_bug"
    assert fs_ok.extra["render"]["fragment_function"]["kernel"] == "fs_oob_ok"

    # Stage A hardware GPU validation replay
    checks = gpucheck.check_dispatches(dispatches, workers=1, dedupe=False)
    chk_vs_bug, chk_vs_ok, chk_fs_bug, chk_fs_ok = checks

    assert chk_vs_bug.inputs_exact, chk_vs_bug
    assert any(f.tier == CONFIRMED and f.kind == "oob-write" for f in chk_vs_bug.findings), chk_vs_bug

    assert chk_vs_ok.status == "ok", chk_vs_ok
    assert chk_vs_ok.findings == [], chk_vs_ok

    assert chk_fs_bug.inputs_exact, chk_fs_bug
    assert any(f.tier == CONFIRMED and f.kind == "oob-write" for f in chk_fs_bug.findings), chk_fs_bug

    assert chk_fs_ok.status == "ok", chk_fs_ok
    assert chk_fs_ok.findings == [], chk_fs_ok
