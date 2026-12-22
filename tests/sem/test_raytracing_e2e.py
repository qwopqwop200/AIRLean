"""Phase 3 tests: software Möller-Trumbore ray-triangle / TLAS intersection, hitting-ray
candidate generation, recorder acceleration-structure geometry capture, and Stage A hardware
MTLAccelerationStructure reconstruction & GPU validation replay."""
from __future__ import annotations

import base64
import struct
import subprocess

import numpy as np
import pytest

from airlean.dispatch import CONFIRMED, Dispatch
from airlean.gpu import check as gpucheck
from airlean.gpu import raytrace as rt
from airlean.record import reader as recreader


def _pack_transform4x3(mat3x4: np.ndarray) -> str:
    """Encode a (3, 4) matrix into Metal column-major MTLPackedFloat4x3 base64."""
    cols = np.ascontiguousarray(mat3x4.T, dtype="<f4")
    return base64.b64encode(cols.tobytes()).decode("ascii")


def _make_primitive_desc(
    verts: np.ndarray,
    indices: np.ndarray | None = None,
    *,
    vfmt: int = rt.MTL_ATTR_FLOAT3,
    stride: int | None = None,
    transform: np.ndarray | None = None,
) -> dict:
    dt = np.dtype("<f2") if vfmt in (rt.MTL_ATTR_HALF3, rt.MTL_ATTR_HALF4) else np.dtype("<f4")
    comps = 4 if vfmt in (rt.MTL_ATTR_FLOAT4, rt.MTL_ATTR_HALF4) else 3
    arr = np.asarray(verts, dtype=dt)
    if arr.shape[1] < comps:
        pad = np.zeros((arr.shape[0], comps - arr.shape[1]), dtype=dt)
        arr = np.concatenate([arr, pad], axis=1)
    elem_bytes = dt.itemsize * comps
    st = stride if stride is not None else elem_bytes
    if st > elem_bytes:
        raw_rows = np.zeros((arr.shape[0], st), dtype=np.uint8)
        raw_rows[:, :elem_bytes] = np.frombuffer(np.ascontiguousarray(arr).tobytes(), dtype=np.uint8).reshape(
            arr.shape[0], elem_bytes
        )
        vbytes = raw_rows.tobytes()
    else:
        vbytes = np.ascontiguousarray(arr).tobytes()

    tri_count = (len(indices) // 3) if indices is not None else (len(verts) // 3)
    g: dict = {
        "triangle_count": tri_count,
        "vertex_stride": st,
        "vertex_format": vfmt,
        "vertex_b64": base64.b64encode(vbytes).decode("ascii"),
        "opaque": True,
    }
    if indices is not None:
        itype = rt.MTL_INDEX_UINT16 if indices.dtype == np.uint16 else rt.MTL_INDEX_UINT32
        g["index_type"] = itype
        g["index_b64"] = base64.b64encode(np.ascontiguousarray(indices).tobytes()).decode("ascii")
    if transform is not None:
        g["transform_b64"] = _pack_transform4x3(transform)
    return {"kind": "primitive", "geometries": [g]}


def _make_instance_desc(blases: list[dict], instances: list[tuple[np.ndarray, int, int, int]]) -> dict:
    """instances: list of (3x4 transform, options, mask, blas_index)."""
    chunks = []
    for mat, opts, mask, blas_idx in instances:
        cols = np.ascontiguousarray(mat.T, dtype="<f4").tobytes()
        meta = struct.pack("<IIII", opts, mask, 0, blas_idx)
        chunks.append(cols + meta)
    return {
        "kind": "instance",
        "instance_count": len(instances),
        "instance_stride": 64,
        "instance_type": 0,
        "instances_b64": base64.b64encode(b"".join(chunks)).decode("ascii"),
        "blases": blases,
    }


def test_software_blas_intersection_formats_indices_and_transforms():
    """Software Möller-Trumbore handles Float3/Float4/Half3, indexed/unindexed, transforms,
    closest-hit selection, and min/max distance bounds."""
    # Two stacked triangles at z = 2.0 (prim 0) and z = 5.0 (prim 1)
    verts = np.array(
        [
            [-1.0, -1.0, 2.0],
            [1.0, -1.0, 2.0],
            [0.0, 1.0, 2.0],
            [-1.0, -1.0, 5.0],
            [1.0, -1.0, 5.0],
            [0.0, 1.0, 5.0],
        ],
        dtype=np.float32,
    )
    for vfmt, stride in [(rt.MTL_ATTR_FLOAT3, 12), (rt.MTL_ATTR_FLOAT4, 16), (rt.MTL_ATTR_HALF3, 8)]:
        idx = np.array([0, 1, 2, 3, 4, 5], dtype=np.uint16)
        desc = _make_primitive_desc(verts, idx, vfmt=vfmt, stride=stride)
        r = rt.Ray(np.array([0.0, 0.0, 0.0]), np.array([0.0, 0.0, 1.0]), min_distance=0.1, max_distance=10.0)
        h = rt.intersect_scene(r, desc)
        assert h.hit and h.primitive_id == 0 and abs(h.distance - 2.0) < 1e-3

        # Clip past prim 0 -> must hit prim 1 at z = 5.0
        r2 = rt.Ray(np.array([0.0, 0.0, 0.0]), np.array([0.0, 0.0, 1.0]), min_distance=3.0, max_distance=10.0)
        h2 = rt.intersect_scene(r2, desc)
        assert h2.hit and h2.primitive_id == 1 and abs(h2.distance - 5.0) < 1e-3

        # Miss ray
        rmiss = rt.Ray(np.array([5.0, 5.0, 0.0]), np.array([0.0, 0.0, 1.0]))
        assert not rt.intersect_scene(rmiss, desc).hit

    # Geometry 4x3 transform shifting z by +3.0 -> prim 0 moves to z = 5.0
    xf = np.array([[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 3]], dtype=np.float32)
    desc_xf = _make_primitive_desc(verts[:3], None, transform=xf)
    h_xf = rt.intersect_scene(rt.Ray(np.array([0.0, 0.0, 0.0]), np.array([0.0, 0.0, 1.0])), desc_xf)
    assert h_xf.hit and abs(h_xf.distance - 5.0) < 1e-5


def test_software_tlas_instances_masks_and_hitting_rays():
    """Software TLAS handles multiple transformed instances, ray masks, and hitting-ray generation."""
    tri = np.array([[-1.0, -1.0, 0.0], [1.0, -1.0, 0.0], [0.0, 1.0, 0.0]], dtype=np.float32)
    blas = _make_primitive_desc(tri)
    xf0 = np.array([[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 4]], dtype=np.float32)  # z = 4, mask 0x01
    xf1 = np.array([[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 7]], dtype=np.float32)  # z = 7, mask 0x02
    tlas = _make_instance_desc([blas], [(xf0, 0, 0x01, 0), (xf1, 0, 0x02, 0)])

    h_all = rt.intersect_scene(rt.Ray(np.array([0.0, 0.0, 0.0]), np.array([0.0, 0.0, 1.0]), mask=0xFF), tlas)
    assert h_all.hit and h_all.instance_id == 0 and abs(h_all.distance - 4.0) < 1e-5

    h_m2 = rt.intersect_scene(rt.Ray(np.array([0.0, 0.0, 0.0]), np.array([0.0, 0.0, 1.0]), mask=0x02), tlas)
    assert h_m2.hit and h_m2.instance_id == 1 and abs(h_m2.distance - 7.0) < 1e-5

    cands = rt.generate_hitting_rays(tlas, max_rays=4)
    assert len(cands) == 2
    assert all(h.hit for _, h in cands)


def test_raytracing_replayable_gating():
    """Stage A accepts raytracing launches only when geometry is captured and no custom IFT is bound."""
    tri = np.array([[0, 0, 1], [1, 0, 1], [0, 1, 1]], dtype=np.float32)
    blas = _make_primitive_desc(tri)
    d = Dispatch(
        kernel="k",
        source="kernel void k() {}",
        dispatch_kind="threads",
        grid=(1, 1, 1),
        threads_per_threadgroup=(1, 1, 1),
        origin="rec:pid=1 raytracing(unsupported)",
        extra={"acceleration_structures": [{"index": 0, "descriptor": blas}]},
    )
    assert rt.is_replayable(d)
    assert gpucheck.not_replayable(d) == ""

    # Custom IFT -> refused by Stage A
    d_ift = Dispatch(
        kernel="k",
        source="kernel void k() {}",
        dispatch_kind="threads",
        grid=(1, 1, 1),
        threads_per_threadgroup=(1, 1, 1),
        origin="rec:pid=1 raytracing(unsupported)",
        extra={"acceleration_structures": [{"index": 0, "descriptor": blas}], "rt_has_ift": True},
    )
    assert not rt.is_replayable(d_ift)
    assert "raytracing(unsupported)" in gpucheck.not_replayable(d_ift)

    # Missing geometry -> refused by Stage A
    d_none = Dispatch(
        kernel="k",
        source="kernel void k() {}",
        dispatch_kind="threads",
        grid=(1, 1, 1),
        threads_per_threadgroup=(1, 1, 1),
        origin="rec:pid=1 raytracing(unsupported)",
    )
    assert not rt.is_replayable(d_none)
    assert "raytracing(unsupported)" in gpucheck.not_replayable(d_none)


_LIVE_RT_OBJCPP = r"""
#import <Foundation/Foundation.h>
#import <Metal/Metal.h>
#include <cstdio>
#include <cstring>

static const char *kMSL = R"MSL(
#include <metal_stdlib>
using namespace metal;
using namespace metal::raytracing;

struct HitOut {
    uint hit;
    float dist;
    uint prim;
    uint inst;
    float u;
    float v;
};

kernel void rt_probe_tlas(
    instance_acceleration_structure accel [[buffer(0)]],
    device const float4* origins [[buffer(1)]],
    device HitOut* out [[buffer(2)]],
    uint gid [[thread_position_in_grid]])
{
    ray r;
    r.origin = origins[gid].xyz;
    r.direction = float3(0.0f, 0.0f, 1.0f);
    r.min_distance = 0.001f;
    r.max_distance = 100.0f;

    intersector<triangle_data, instancing> inter;
    auto res = inter.intersect(r, accel, 0xFFu);
    if (res.type == intersection_type::triangle) {
        out[gid].hit = 1u;
        out[gid].dist = res.distance;
        out[gid].prim = res.primitive_id;
        out[gid].inst = res.instance_id;
        out[gid].u = res.triangle_barycentric_coord.x;
        out[gid].v = res.triangle_barycentric_coord.y;
    } else {
        out[gid].hit = 0u;
        out[gid].dist = -1.0f;
        out[gid].prim = 0u;
        out[gid].inst = 0u;
        out[gid].u = 0.0f;
        out[gid].v = 0.0f;
    }
}

kernel void rt_hit_oob_bug(
    instance_acceleration_structure accel [[buffer(0)]],
    device const float4* origins [[buffer(1)]],
    device float* out [[buffer(2)]],
    uint gid [[thread_position_in_grid]])
{
    ray r;
    r.origin = origins[gid].xyz;
    r.direction = float3(0.0f, 0.0f, 1.0f);
    r.min_distance = 0.001f;
    r.max_distance = 100.0f;

    intersector<triangle_data, instancing> inter;
    auto res = inter.intersect(r, accel, 0xFFu);
    if (res.type == intersection_type::triangle) {
        // RT-dependent OOB write triggered only when ray actually hits triangle
        out[res.primitive_id + 16] = res.distance;
    }
}

kernel void rt_hit_oob_ok(
    instance_acceleration_structure accel [[buffer(0)]],
    device const float4* origins [[buffer(1)]],
    device float* out [[buffer(2)]],
    uint gid [[thread_position_in_grid]])
{
    ray r;
    r.origin = origins[gid].xyz;
    r.direction = float3(0.0f, 0.0f, 1.0f);
    r.min_distance = 0.001f;
    r.max_distance = 100.0f;

    intersector<triangle_data, instancing> inter;
    auto res = inter.intersect(r, accel, 0xFFu);
    if (res.type == intersection_type::triangle && gid < 4u) {
        out[gid] = res.distance;
    }
}
)MSL";

int main() {
    @autoreleasepool {
        id<MTLDevice> dev = MTLCreateSystemDefaultDevice();
        if (!dev || !dev.supportsRaytracing) return 2;
        id<MTLCommandQueue> q = [dev newCommandQueue];
        NSError *err = nil;
        MTLCompileOptions *opts = [MTLCompileOptions new];
        opts.languageVersion = MTLLanguageVersion3_2;
        id<MTLLibrary> lib = [dev newLibraryWithSource:[NSString stringWithUTF8String:kMSL] options:opts error:&err];
        if (!lib) { fprintf(stderr, "compile: %s\n", err.localizedDescription.UTF8String); return 3; }

        // Build 2-triangle BLAS
        float verts[18] = {
            -1.0f, -1.0f, 0.0f,   1.0f, -1.0f, 0.0f,   0.0f, 1.0f, 0.0f,
            -1.0f, -1.0f, 2.0f,   1.0f, -1.0f, 2.0f,   0.0f, 1.0f, 2.0f,
        };
        id<MTLBuffer> vbuf = [dev newBufferWithBytes:verts length:sizeof(verts) options:MTLResourceStorageModeShared];
        MTLAccelerationStructureTriangleGeometryDescriptor *gd = [MTLAccelerationStructureTriangleGeometryDescriptor descriptor];
        gd.vertexBuffer = vbuf;
        gd.vertexStride = 12;
        gd.vertexFormat = MTLAttributeFormatFloat3;
        gd.triangleCount = 2;
        gd.opaque = YES;
        MTLPrimitiveAccelerationStructureDescriptor *pd = [MTLPrimitiveAccelerationStructureDescriptor descriptor];
        pd.geometryDescriptors = @[gd];
        MTLAccelerationStructureSizes bs = [dev accelerationStructureSizesWithDescriptor:pd];
        id<MTLAccelerationStructure> blas = [dev newAccelerationStructureWithSize:bs.accelerationStructureSize];
        id<MTLBuffer> bscratch = [dev newBufferWithLength:bs.buildScratchBufferSize options:MTLResourceStorageModePrivate];

        // Build 2-instance TLAS (inst 0 at z=3, inst 1 at x=10, z=5)
        MTLAccelerationStructureInstanceDescriptor insts[2];
        memset(insts, 0, sizeof(insts));
        insts[0].transformationMatrix = MTLPackedFloat4x3(
            MTLPackedFloat3Make(1,0,0), MTLPackedFloat3Make(0,1,0),
            MTLPackedFloat3Make(0,0,1), MTLPackedFloat3Make(0,0,3));
        insts[0].mask = 0xFF;
        insts[0].accelerationStructureIndex = 0;
        insts[1].transformationMatrix = MTLPackedFloat4x3(
            MTLPackedFloat3Make(1,0,0), MTLPackedFloat3Make(0,1,0),
            MTLPackedFloat3Make(0,0,1), MTLPackedFloat3Make(10,0,5));
        insts[1].mask = 0xFF;
        insts[1].accelerationStructureIndex = 0;
        id<MTLBuffer> ibuf = [dev newBufferWithBytes:insts length:sizeof(insts) options:MTLResourceStorageModeShared];
        MTLInstanceAccelerationStructureDescriptor *td = [MTLInstanceAccelerationStructureDescriptor descriptor];
        td.instancedAccelerationStructures = @[blas];
        td.instanceCount = 2;
        td.instanceDescriptorBuffer = ibuf;
        MTLAccelerationStructureSizes ts = [dev accelerationStructureSizesWithDescriptor:td];
        id<MTLAccelerationStructure> tlas = [dev newAccelerationStructureWithSize:ts.accelerationStructureSize];
        id<MTLBuffer> tscratch = [dev newBufferWithLength:ts.buildScratchBufferSize options:MTLResourceStorageModePrivate];

        id<MTLCommandBuffer> cb0 = [q commandBuffer];
        id<MTLAccelerationStructureCommandEncoder> aenc = [cb0 accelerationStructureCommandEncoder];
        [aenc buildAccelerationStructure:blas descriptor:pd scratchBuffer:bscratch scratchBufferOffset:0];
        [aenc buildAccelerationStructure:tlas descriptor:td scratchBuffer:tscratch scratchBufferOffset:0];
        [aenc endEncoding];
        [cb0 commit];
        [cb0 waitUntilCompleted];

        // 4 rays: hit inst 0, hit inst 1, miss, hit inst 0 off-center
        float origins[16] = {
            0.0f,  0.0f, 0.0f, 0.0f,
            10.0f, 0.0f, 0.0f, 0.0f,
            50.0f, 50.0f, 0.0f, 0.0f,
            0.25f, -0.25f, 0.0f, 0.0f,
        };
        id<MTLBuffer> obuf = [dev newBufferWithBytes:origins length:sizeof(origins) options:MTLResourceStorageModeShared];
        id<MTLBuffer> hout = [dev newBufferWithLength:4 * 24 options:MTLResourceStorageModeShared];
        id<MTLBuffer> fout = [dev newBufferWithLength:4 * sizeof(float) options:MTLResourceStorageModeShared];

        for (NSString *kname in @[@"rt_probe_tlas", @"rt_hit_oob_bug", @"rt_hit_oob_ok"]) {
            id<MTLFunction> fn = [lib newFunctionWithName:kname];
            id<MTLComputePipelineState> pso = [dev newComputePipelineStateWithFunction:fn error:&err];
            id<MTLCommandBuffer> cb = [q commandBuffer];
            id<MTLComputeCommandEncoder> enc = [cb computeCommandEncoder];
            [enc setComputePipelineState:pso];
            [enc setAccelerationStructure:tlas atBufferIndex:0];
            [enc setBuffer:obuf offset:0 atIndex:1];
            [enc setBuffer:([kname isEqualToString:@"rt_probe_tlas"] ? hout : fout) offset:0 atIndex:2];
            [enc useResource:blas usage:MTLResourceUsageRead];
            [enc dispatchThreads:MTLSizeMake(4, 1, 1) threadsPerThreadgroup:MTLSizeMake(4, 1, 1)];
            [enc endEncoding];
            [cb commit];
            [cb waitUntilCompleted];
        }

        const uint32_t *h = (const uint32_t *)hout.contents;
        for (int i = 0; i < 4; i++) {
            float d, u, v;
            memcpy(&d, &h[i*6 + 1], 4);
            memcpy(&u, &h[i*6 + 4], 4);
            memcpy(&v, &h[i*6 + 5], 4);
            printf("HIT %d %u %.6f %u %u %.6f %.6f\n", i, h[i*6], d, h[i*6+2], h[i*6+3], u, v);
        }
        return 0;
    }
}
"""


@pytest.mark.gpu
def test_live_record_software_vs_hardware_rt_and_stage_a_confirm(tmp_path):
    """End-to-end Apple Silicon GPU test:
    1. Records a real Metal raytracing binary via `airlean record` (interpose.m geometry capture).
    2. Verifies software Möller-Trumbore matches real M4/Apple RT hardware output.
    3. Verifies Stage A reconstructs MTLAccelerationStructure & catches RT-dependent OOB as
       CONFIRMED while reporting zero findings on the fixed twin."""
    import sys

    mm = tmp_path / "rt_live.mm"
    exe = tmp_path / "rt_live"
    rec = tmp_path / "rt_live.jsonl"
    mm.write_text(_LIVE_RT_OBJCPP)
    subprocess.run(
        ["clang++", "-std=c++17", "-fobjc-arc", str(mm), "-framework", "Metal", "-framework", "Foundation", "-o", str(exe)],
        check=True,
    )
    proc = subprocess.run(
        [sys.executable, "-m", "airlean", "record", str(rec), "--", str(exe)],
        capture_output=True,
        text=True,
        check=True,
    )
    hw_hits = {}
    for line in proc.stdout.splitlines():
        if line.startswith("HIT "):
            parts = line.split()
            hw_hits[int(parts[1])] = (
                bool(int(parts[2])), float(parts[3]), int(parts[4]), int(parts[5]), float(parts[6]), float(parts[7])
            )
    assert len(hw_hits) == 4

    dispatches = recreader.read_dispatches(rec)
    by_name = {d.kernel: d for d in dispatches}
    assert set(by_name) >= {"rt_probe_tlas", "rt_hit_oob_bug", "rt_hit_oob_ok"}

    # 1. Verify recorder captured TLAS + child BLAS geometry
    probe = by_name["rt_probe_tlas"]
    assert rt.is_replayable(probe), probe.extra
    tlas_desc = probe.extra["acceleration_structures"][0]["descriptor"]
    assert tlas_desc["kind"] == "instance" and tlas_desc["instance_count"] == 2

    # 2. Differential check: software Möller-Trumbore vs Apple Silicon hardware RT cores
    origins = np.frombuffer(probe.buffer(1).data, dtype="<f4").reshape(4, 4)[:, :3]
    for i in range(4):
        sw = rt.intersect_scene(
            rt.Ray(origins[i], np.array([0.0, 0.0, 1.0], dtype=np.float32), min_distance=0.001, max_distance=100.0),
            tlas_desc,
        )
        hw_hit, hw_d, hw_prim, hw_inst, hw_u, hw_v = hw_hits[i]
        assert sw.hit == hw_hit, f"ray {i}: sw={sw} hw={hw_hits[i]}"
        if hw_hit:
            assert sw.primitive_id == hw_prim
            assert sw.instance_id == hw_inst
            assert abs(sw.distance - hw_d) < 1e-4
            assert abs(sw.barycentrics[0] - hw_u) < 1e-4
            assert abs(sw.barycentrics[1] - hw_v) < 1e-4

    # 3. Stage A hardware GPU validation replay on RT-dependent buggy/fixed pair
    checks = gpucheck.check_dispatches(
        [by_name["rt_hit_oob_bug"], by_name["rt_hit_oob_ok"]],
        workers=1,
        dedupe=False,
    )
    bug_res, ok_res = checks
    assert bug_res.inputs_exact, bug_res
    assert any(f.tier == CONFIRMED and f.kind == "oob-write" for f in bug_res.findings), bug_res

    assert ok_res.status == "ok", ok_res
    assert ok_res.findings == [], ok_res
