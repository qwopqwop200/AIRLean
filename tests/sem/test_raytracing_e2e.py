"""Phase 3 tests: software Möller-Trumbore ray-triangle / TLAS intersection, hitting-ray
candidate generation, recorder acceleration-structure geometry capture, and Stage A hardware
MTLAccelerationStructure reconstruction & GPU validation replay."""
from __future__ import annotations

import base64
import struct
import subprocess

import numpy as np
import pytest

from airlean.dispatch import CONFIRMED, SUSPECT, BufferBinding, Dispatch, Finding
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


# --------------------------------------------------------------------------- Phase 2 tests


def _make_user_id_instance_desc(
    blases: list[dict],
    instances: list[tuple[np.ndarray, int, int, int, int]],
    *,
    stride: int = 68,
) -> dict:
    """instances: list of (3x4 transform, options, mask, blas_index, user_id)."""
    chunks = []
    for mat, opts, mask, blas_idx, uid in instances:
        cols = np.ascontiguousarray(mat.T, dtype="<f4").tobytes()
        meta = struct.pack("<IIIII", opts, mask, 0, blas_idx, uid)
        pad = b"\x00" * max(0, stride - 68)
        chunks.append(cols + meta + pad)
    return {
        "kind": "instance",
        "instance_count": len(instances),
        "instance_stride": stride,
        "instance_type": rt.MTL_INSTANCE_TYPE_USER_ID,
        "instances_b64": base64.b64encode(b"".join(chunks)).decode("ascii"),
        "blases": blases,
    }


def _make_bbox_desc(boxes: np.ndarray, *, stride: int = 24) -> dict:
    """boxes: shape (N, 2, 3) float32 min/max corners."""
    arr = np.asarray(boxes, dtype="<f4").reshape(-1, 6)
    n = arr.shape[0]
    if stride > 24:
        rows = np.zeros((n, stride), dtype=np.uint8)
        rows[:, :24] = np.frombuffer(np.ascontiguousarray(arr).tobytes(), dtype=np.uint8).reshape(n, 24)
        raw = rows.tobytes()
    else:
        raw = np.ascontiguousarray(arr).tobytes()
    return {
        "kind": "primitive",
        "geometries": [
            {
                "geom_type": "bounding_box",
                "bounding_box_count": n,
                "bounding_box_stride": stride,
                "bounding_box_b64": base64.b64encode(raw).decode("ascii"),
                "opaque": True,
            }
        ],
    }


def _make_curve_desc(
    cps: np.ndarray,
    radii: np.ndarray,
    indices: np.ndarray,
    *,
    seg_cp_count: int = 2,
    private_buf: bool = False,
) -> dict:
    cp_arr = np.ascontiguousarray(cps, dtype="<f4")
    r_arr = np.ascontiguousarray(radii, dtype="<f4")
    i_arr = np.ascontiguousarray(indices, dtype="<u4")
    g: dict = {
        "geom_type": "curve",
        "control_point_count": len(cp_arr),
        "control_point_stride": 12,
        "control_point_format": rt.MTL_ATTR_FLOAT3,
        "radius_format": rt.MTL_ATTR_FLOAT,
        "radius_stride": 4,
        "index_type": rt.MTL_INDEX_UINT32,
        "segment_count": len(i_arr),
        "segment_control_point_count": seg_cp_count,
        "curve_type": 0,
        "curve_basis": 2,
        "curve_end_caps": 0,
        "opaque": True,
    }
    if private_buf:
        g["private_buf"] = True
    else:
        g["control_point_b64"] = base64.b64encode(cp_arr.tobytes()).decode("ascii")
        g["radius_b64"] = base64.b64encode(r_arr.tobytes()).decode("ascii")
        g["index_b64"] = base64.b64encode(i_arr.tobytes()).decode("ascii")
    return {"kind": "primitive", "geometries": [g]}


def test_user_id_instances_decode_and_intersect():
    """User-ID TLAS (instance_type=1) preserves userID across decode, intersection, and replayability."""
    tri = np.array([[-1.0, -1.0, 0.0], [1.0, -1.0, 0.0], [0.0, 1.0, 0.0]], dtype=np.float32)
    blas = _make_primitive_desc(tri)
    xf0 = np.array([[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 3]], dtype=np.float32)
    xf1 = np.array([[1, 0, 0, 5], [0, 1, 0, 0], [0, 0, 1, 6]], dtype=np.float32)
    tlas = _make_user_id_instance_desc([blas], [(xf0, 0, 0xFF, 0, 101), (xf1, 0, 0xFF, 0, 202)], stride=72)

    insts, _ = rt.decode_tlas(tlas)
    assert [i.user_id for i in insts] == [101, 202]

    h0 = rt.intersect_scene(rt.Ray(np.array([0.0, 0.0, 0.0]), np.array([0.0, 0.0, 1.0])), tlas)
    assert h0.hit and h0.instance_id == 0 and h0.user_id == 101 and abs(h0.distance - 3.0) < 1e-5

    h1 = rt.intersect_scene(rt.Ray(np.array([5.0, 0.0, 0.0]), np.array([0.0, 0.0, 1.0])), tlas)
    assert h1.hit and h1.instance_id == 1 and h1.user_id == 202 and abs(h1.distance - 6.0) < 1e-5

    d = Dispatch(
        kernel="k_uid",
        source="kernel void k_uid() {}",
        dispatch_kind="threads",
        grid=(1, 1, 1),
        threads_per_threadgroup=(1, 1, 1),
        origin="rec:pid=1 raytracing(unsupported)",
        extra={"acceleration_structures": [{"index": 0, "descriptor": tlas}]},
    )
    assert rt.is_replayable(d)
    assert not rt.has_motion_accel(d)
    assert gpucheck.not_replayable(d) == ""


def test_bounding_box_and_curve_blas_intersection_and_replayability():
    """Bounding-box BLAS slab intersection, curve metadata/AABB decoding, hitting rays, and Stage A gating."""
    boxes = np.array(
        [
            [[-1.0, -1.0, 2.0], [1.0, 1.0, 4.0]],
            [[-1.0, -1.0, 6.0], [1.0, 1.0, 8.0]],
        ],
        dtype=np.float32,
    )
    for stride in (24, 32):
        bdesc = _make_bbox_desc(boxes, stride=stride)
        h0 = rt.intersect_scene(rt.Ray(np.array([0.0, 0.0, 0.0]), np.array([0.0, 0.0, 1.0])), bdesc)
        assert h0.hit and h0.hit_type == "bounding_box" and h0.primitive_id == 0 and abs(h0.distance - 2.0) < 1e-5

        h1 = rt.intersect_scene(
            rt.Ray(np.array([0.0, 0.0, 0.0]), np.array([0.0, 0.0, 1.0]), min_distance=5.0, max_distance=10.0),
            bdesc,
        )
        assert h1.hit and h1.primitive_id == 1 and abs(h1.distance - 6.0) < 1e-5

        # Origin inside box 0 -> hits at min_distance
        hin = rt.intersect_scene(
            rt.Ray(np.array([0.0, 0.0, 3.0]), np.array([0.0, 0.0, 1.0]), min_distance=0.1, max_distance=10.0),
            bdesc,
        )
        assert hin.hit and hin.primitive_id == 0 and abs(hin.distance - 0.1) < 1e-5

        # Miss
        assert not rt.intersect_scene(rt.Ray(np.array([5.0, 5.0, 0.0]), np.array([0.0, 0.0, 1.0])), bdesc).hit

        cands = rt.generate_hitting_rays(bdesc, max_rays=4)
        assert len(cands) == 2 and all(h.hit and h.hit_type == "bounding_box" for _, h in cands)

        d = Dispatch(
            kernel="k_bb",
            source="kernel void k_bb() {}",
            dispatch_kind="threads",
            grid=(1, 1, 1),
            threads_per_threadgroup=(1, 1, 1),
            origin="rec:pid=1 raytracing(unsupported)",
            extra={"acceleration_structures": [{"index": 0, "descriptor": bdesc}]},
        )
        assert rt.is_replayable(d)
        assert gpucheck.not_replayable(d) == ""

    # Curve BLAS capture & replayability
    cps = np.array([[0.0, 0.0, 3.0], [1.0, 0.0, 3.0]], dtype=np.float32)
    radii = np.array([0.5, 0.5], dtype=np.float32)
    idx = np.array([0], dtype=np.uint32)
    cdesc = _make_curve_desc(cps, radii, idx)
    hc = rt.intersect_scene(rt.Ray(np.array([0.5, 0.0, 0.0]), np.array([0.0, 0.0, 1.0])), cdesc)
    assert hc.hit and hc.hit_type == "curve" and abs(hc.distance - 2.5) < 1e-5
    ccands = rt.generate_hitting_rays(cdesc, max_rays=2)
    assert len(ccands) == 1 and ccands[0][1].hit

    dc = Dispatch(
        kernel="k_curve",
        source="kernel void k_curve() {}",
        dispatch_kind="threads",
        grid=(1, 1, 1),
        threads_per_threadgroup=(1, 1, 1),
        origin="rec:pid=1 raytracing(unsupported)",
        extra={"acceleration_structures": [{"index": 0, "descriptor": cdesc}]},
    )
    assert rt.is_replayable(dc)

    dc_priv = Dispatch(
        kernel="k_curve_priv",
        source="kernel void k_curve_priv() {}",
        dispatch_kind="threads",
        grid=(1, 1, 1),
        threads_per_threadgroup=(1, 1, 1),
        origin="rec:pid=1 raytracing(unsupported)",
        extra={"acceleration_structures": [{"index": 0, "descriptor": _make_curve_desc(cps, radii, idx, private_buf=True)}]},
    )
    assert not rt.is_replayable(dc_priv)


def test_motion_keyframe_capture_and_conservative_exactness():
    """Motion triangle BLAS and motion TLAS decode t=0 keyframe and mark inputs inexact (zero-FP)."""
    tri = np.array([[-1.0, -1.0, 4.0], [1.0, -1.0, 4.0], [0.0, 1.0, 4.0]], dtype=np.float32)
    base_blas = _make_primitive_desc(tri)
    base_blas["motion"] = True
    base_blas["motion_keyframe_count"] = 2
    base_blas["geometries"][0]["geom_type"] = "motion_triangle"
    base_blas["geometries"][0]["motion"] = True
    base_blas["geometries"][0]["keyframe_count"] = 2

    hm = rt.intersect_scene(rt.Ray(np.array([0.0, 0.0, 0.0]), np.array([0.0, 0.0, 1.0])), base_blas)
    assert hm.hit and abs(hm.distance - 4.0) < 1e-5

    d_mblas = Dispatch(
        kernel="k_mblas",
        source="kernel void k_mblas() {}",
        dispatch_kind="threads",
        grid=(1, 1, 1),
        threads_per_threadgroup=(1, 1, 1),
        origin="rec:pid=1 raytracing(unsupported)",
        buffers=[BufferBinding(index=1, length=16, data=b"\x00" * 16, data_valid=True)],
        extra={"acceleration_structures": [{"index": 0, "descriptor": base_blas}]},
    )
    assert rt.is_replayable(d_mblas)
    assert rt.has_motion_accel(d_mblas)
    _, exact_mblas = gpucheck.chained_inputs({}, d_mblas)
    assert exact_mblas is False

    # Motion TLAS (instance_type=2) with PackedFloat4x3 transforms (t=0 at z=3, t=1 at z=8)
    static_blas = _make_primitive_desc(
        np.array([[-1.0, -1.0, 0.0], [1.0, -1.0, 0.0], [0.0, 1.0, 0.0]], dtype=np.float32)
    )
    inst_chunk = struct.pack("<IIIIIIIIIff", 0, 0xFF, 0, 0, 555, 0, 2, 0, 0, 0.0, 1.0)
    xf_t0 = np.array([[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 3]], dtype=np.float32)
    xf_t1 = np.array([[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 8]], dtype=np.float32)
    mt_bytes = np.ascontiguousarray(xf_t0.T, dtype="<f4").tobytes() + np.ascontiguousarray(xf_t1.T, dtype="<f4").tobytes()
    mtlas = {
        "kind": "instance",
        "motion": True,
        "instance_count": 1,
        "instance_stride": 44,
        "instance_type": rt.MTL_INSTANCE_TYPE_MOTION,
        "instances_b64": base64.b64encode(inst_chunk).decode("ascii"),
        "motion_transform_count": 2,
        "motion_transform_stride": 48,
        "motion_transform_type": rt.MTL_TRANSFORM_PACKED_FLOAT4X3,
        "motion_transforms_b64": base64.b64encode(mt_bytes).decode("ascii"),
        "blases": [static_blas],
    }
    ht = rt.intersect_scene(rt.Ray(np.array([0.0, 0.0, 0.0]), np.array([0.0, 0.0, 1.0])), mtlas)
    assert ht.hit and ht.user_id == 555 and abs(ht.distance - 3.0) < 1e-5

    # Component transform motion TLAS (scale=1, shear=0, pivot=0, quat=(0,0,0,1), trans=(0,0,7))
    comp_t0 = struct.pack("<16f", 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 7)
    mtlas_comp = dict(
        mtlas,
        motion_transform_count=1,
        motion_transform_stride=64,
        motion_transform_type=rt.MTL_TRANSFORM_COMPONENT,
        motion_transforms_b64=base64.b64encode(comp_t0).decode("ascii"),
    )
    inst_chunk_1 = struct.pack("<IIIIIIIIIff", 0, 0xFF, 0, 0, 888, 0, 1, 0, 0, 0.0, 1.0)
    mtlas_comp["instances_b64"] = base64.b64encode(inst_chunk_1).decode("ascii")
    hc = rt.intersect_scene(rt.Ray(np.array([0.0, 0.0, 0.0]), np.array([0.0, 0.0, 1.0])), mtlas_comp)
    assert hc.hit and hc.user_id == 888 and abs(hc.distance - 7.0) < 1e-5

    d_mtlas = Dispatch(
        kernel="k_mtlas",
        source="kernel void k_mtlas() {}",
        dispatch_kind="threads",
        grid=(1, 1, 1),
        threads_per_threadgroup=(1, 1, 1),
        origin="rec:pid=1 raytracing(unsupported)",
        buffers=[BufferBinding(index=1, length=16, data=b"\x00" * 16, data_valid=True)],
        extra={"acceleration_structures": [{"index": 0, "descriptor": mtlas}]},
    )
    assert rt.is_replayable(d_mtlas) and rt.has_motion_accel(d_mtlas)
    _, exact_mtlas = gpucheck.chained_inputs({}, d_mtlas)
    assert exact_mtlas is False


def test_fuzz_ray_buffers_synthesis_and_suspect_tier(monkeypatch):
    """fuzz_ray_buffers detects ray layouts, synthesizes guaranteed-hit ray buffers, and
    strictly enforces SUSPECT tier (never CONFIRMED/DEFINITE)."""
    tri = np.array([[-1.0, -1.0, 3.0], [1.0, -1.0, 3.0], [0.0, 1.0, 3.0]], dtype=np.float32)
    blas = _make_primitive_desc(tri)

    # 1. 32-byte RayIn (origin+min_d, direction+max_d) buffer with all-miss recorded rays
    miss_raw = struct.pack("<8f", 500.0, 500.0, 0.0, 0.001, 0.0, 0.0, 1.0, 100.0) * 4
    d_struct = Dispatch(
        kernel="k_ray32",
        source=(
            "struct RayIn { float3 o; float tmin; float3 d; float tmax; };\n"
            "kernel void k_ray32(primitive_acceleration_structure a [[buffer(0)]], "
            "device const RayIn* rays [[buffer(1)]], device float* out [[buffer(2)]]) {}"
        ),
        dispatch_kind="threads",
        grid=(4, 1, 1),
        threads_per_threadgroup=(4, 1, 1),
        origin="rec:pid=1 raytracing(unsupported)",
        buffers=[
            BufferBinding(index=1, length=len(miss_raw), data=miss_raw, data_valid=True),
            BufferBinding(index=2, length=16, data=b"\x00" * 16, data_valid=True),
        ],
        extra={"acceleration_structures": [{"index": 0, "descriptor": blas}]},
    )
    variants = rt.synthesize_hit_ray_inputs(d_struct)
    assert variants and variants[0]["layout"] == "ray_f4_f4" and variants[0]["buffers"] == [1]
    syn = variants[0]["inputs"][1]
    assert len(syn) == len(miss_raw)
    ox, oy, oz, tmin, dx, dy, dz, tmax = struct.unpack_from("<8f", syn, 0)
    h = rt.intersect_scene(rt.Ray(np.array([ox, oy, oz]), np.array([dx, dy, dz]), tmin, tmax), blas)
    assert h.hit, f"synthesized ray did not hit: {(ox, oy, oz)} -> {(dx, dy, dz)}"

    # 2. 24-byte packed_float3 origin+direction buffer
    miss24 = struct.pack("<6f", 500.0, 500.0, 0.0, 0.0, 0.0, 1.0) * 2
    d_p24 = Dispatch(
        kernel="k_ray24",
        source=(
            "kernel void k_ray24(primitive_acceleration_structure a [[buffer(0)]], "
            "device const float* rays [[buffer(1)]], device float* out [[buffer(2)]]) {}"
        ),
        dispatch_kind="threads",
        grid=(2, 1, 1),
        threads_per_threadgroup=(2, 1, 1),
        origin="rec:pid=1 raytracing(unsupported)",
        buffers=[
            BufferBinding(index=1, length=len(miss24), data=miss24, data_valid=True),
            BufferBinding(index=2, length=8, data=b"\x00" * 8, data_valid=True),
        ],
        extra={"acceleration_structures": [{"index": 0, "descriptor": blas}]},
    )
    v24 = rt.synthesize_hit_ray_inputs(d_p24)
    assert v24 and v24[0]["layout"] == "ray_f3_f3"
    ox, oy, oz, dx, dy, dz = struct.unpack_from("<6f", v24[0]["inputs"][1], 0)
    assert rt.intersect_scene(rt.Ray(np.array([ox, oy, oz]), np.array([dx, dy, dz]), 0.001, 100.0), blas).hit

    # 3. Separate origin + direction buffers via auto-detection
    d_split = Dispatch(
        kernel="k_split",
        source=(
            "kernel void k_split(primitive_acceleration_structure a [[buffer(0)]], "
            "device const float4* origins [[buffer(1)]], device const float4* directions [[buffer(2)]], "
            "device float* out [[buffer(3)]]) {}"
        ),
        dispatch_kind="threads",
        grid=(2, 1, 1),
        threads_per_threadgroup=(2, 1, 1),
        origin="rec:pid=1 raytracing(unsupported)",
        buffers=[
            BufferBinding(index=1, length=32, data=b"\x00" * 32, data_valid=True),
            BufferBinding(index=2, length=32, data=b"\x00" * 32, data_valid=True),
            BufferBinding(index=3, length=8, data=b"\x00" * 8, data_valid=True),
        ],
        extra={"acceleration_structures": [{"index": 0, "descriptor": blas}]},
    )
    vsplit = rt.synthesize_hit_ray_inputs(d_split)
    assert vsplit and vsplit[0]["layout"] == "split_f4" and vsplit[0]["buffers"] == [1, 2]
    o = np.frombuffer(vsplit[0]["inputs"][1][:12], dtype="<f4")
    dr = np.frombuffer(vsplit[0]["inputs"][2][:12], dtype="<f4")
    assert rt.intersect_scene(rt.Ray(o, dr, 0.001, 100.0), blas).hit

    # 4. Defense-in-depth: fuzz_ray_buffers MUST ALWAYS emit SUSPECT (never CONFIRMED)
    from airlean.gpu import runner as gpurunner

    monkeypatch.setattr(
        gpurunner,
        "run_on_gpu",
        lambda *a, **kw: gpurunner.GpuResult(
            status="validation",
            validation_messages=["Invalid store in 'device' address space at offset 64"],
        ),
    )
    monkeypatch.setattr(
        gpucheck,
        "validation_findings",
        lambda d, val, exact, plain_status="ok": [
            Finding(kind="oob-write", tier=CONFIRMED if exact else SUSPECT, kernel=d.kernel, message="oob")
        ],
    )
    fuzz_finds = rt.fuzz_ray_buffers(d_struct)
    assert len(fuzz_finds) == 1
    assert fuzz_finds[0].tier == SUSPECT
    assert fuzz_finds[0].kind == "oob-write"
    assert fuzz_finds[0].details["synthetic_rays"] is True
    assert fuzz_finds[0].details["inputs_exact"] is False
    assert "[rt-hit-fuzz]" in fuzz_finds[0].message


_LIVE_RT_PHASE2_OBJCPP = r"""
#import <Foundation/Foundation.h>
#import <Metal/Metal.h>
#include <cstdio>
#include <cstring>

static const char *kMSL = R"MSL(
#include <metal_stdlib>
using namespace metal;
using namespace metal::raytracing;

struct UserHitOut {
    uint hit;
    float dist;
    uint prim;
    uint inst;
    uint user_id;
};

struct RayIn {
    packed_float3 origin;
    float min_dist;
    packed_float3 direction;
    float max_dist;
};

kernel void rt_probe_userid_tlas(
    instance_acceleration_structure accel [[buffer(0)]],
    device const float4* origins [[buffer(1)]],
    device UserHitOut* out [[buffer(2)]],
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
        out[gid].user_id = res.user_instance_id;
    } else {
        out[gid].hit = 0u;
        out[gid].dist = -1.0f;
        out[gid].prim = 0u;
        out[gid].inst = 0u;
        out[gid].user_id = 0u;
    }
}

kernel void rt_miss_to_hit_oob_bug(
    instance_acceleration_structure accel [[buffer(0)]],
    device const RayIn* rays [[buffer(1)]],
    device float* out [[buffer(2)]],
    uint gid [[thread_position_in_grid]])
{
    ray r;
    r.origin = rays[gid].origin;
    r.direction = rays[gid].direction;
    r.min_distance = rays[gid].min_dist;
    r.max_distance = rays[gid].max_dist;

    intersector<triangle_data, instancing> inter;
    auto res = inter.intersect(r, accel, 0xFFu);
    if (res.type == intersection_type::triangle) {
        // OOB write reachable ONLY when a ray hits geometry (all recorded rays miss!)
        out[res.primitive_id + 16] = res.distance;
    }
}

kernel void rt_miss_to_hit_oob_ok(
    instance_acceleration_structure accel [[buffer(0)]],
    device const RayIn* rays [[buffer(1)]],
    device float* out [[buffer(2)]],
    uint gid [[thread_position_in_grid]])
{
    ray r;
    r.origin = rays[gid].origin;
    r.direction = rays[gid].direction;
    r.min_distance = rays[gid].min_dist;
    r.max_distance = rays[gid].max_dist;

    intersector<triangle_data, instancing> inter;
    auto res = inter.intersect(r, accel, 0xFFu);
    if (res.type == intersection_type::triangle && gid < 4u) {
        out[gid] = res.distance;
    }
}

kernel void rt_bbox_query_ok(
    primitive_acceleration_structure accel [[buffer(0)]],
    device const float4* origins [[buffer(1)]],
    device uint* out [[buffer(2)]],
    uint gid [[thread_position_in_grid]])
{
    ray r;
    r.origin = origins[gid].xyz;
    r.direction = float3(0.0f, 0.0f, 1.0f);
    r.min_distance = 0.001f;
    r.max_distance = 100.0f;

    intersection_query<> q;
    q.reset(r, accel);
    uint hits = 0u;
    while (q.next()) {
        if (q.get_candidate_intersection_type() == intersection_type::bounding_box) {
            q.commit_bounding_box_intersection(1.0f);
            hits += 1u;
        }
    }
    if (gid < 4u) {
        out[gid] = hits;
    }
}

kernel void rt_motion_tri_ok(
    acceleration_structure<primitive_motion> accel [[buffer(0)]],
    device const float4* origins [[buffer(1)]],
    device float* out [[buffer(2)]],
    uint gid [[thread_position_in_grid]])
{
    ray r;
    r.origin = origins[gid].xyz;
    r.direction = float3(0.0f, 0.0f, 1.0f);
    r.min_distance = 0.001f;
    r.max_distance = 100.0f;

    intersector<triangle_data, primitive_motion> inter;
    auto res = inter.intersect(r, accel, 0.0f);
    if (gid < 4u) {
        out[gid] = (res.type == intersection_type::triangle) ? res.distance : -1.0f;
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

        // 1. Static triangle BLAS
        float verts[18] = {
            -1.0f, -1.0f, 0.0f,   1.0f, -1.0f, 0.0f,   0.0f, 1.0f, 0.0f,
            -1.0f, -1.0f, 2.0f,   1.0f, -1.0f, 2.0f,   0.0f, 1.0f, 2.0f,
        };
        id<MTLBuffer> vbuf = [dev newBufferWithBytes:verts length:sizeof(verts) options:MTLResourceStorageModeShared];
        MTLAccelerationStructureTriangleGeometryDescriptor *gd =
            [MTLAccelerationStructureTriangleGeometryDescriptor descriptor];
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

        // 2. User-ID TLAS (instanceDescriptorType = UserID, userID = 42 and 777)
        MTLAccelerationStructureUserIDInstanceDescriptor insts[2];
        memset(insts, 0, sizeof(insts));
        insts[0].transformationMatrix = MTLPackedFloat4x3(
            MTLPackedFloat3Make(1,0,0), MTLPackedFloat3Make(0,1,0),
            MTLPackedFloat3Make(0,0,1), MTLPackedFloat3Make(0,0,3));
        insts[0].mask = 0xFF;
        insts[0].accelerationStructureIndex = 0;
        insts[0].userID = 42u;
        insts[1].transformationMatrix = MTLPackedFloat4x3(
            MTLPackedFloat3Make(1,0,0), MTLPackedFloat3Make(0,1,0),
            MTLPackedFloat3Make(0,0,1), MTLPackedFloat3Make(10,0,5));
        insts[1].mask = 0xFF;
        insts[1].accelerationStructureIndex = 0;
        insts[1].userID = 777u;
        id<MTLBuffer> ibuf = [dev newBufferWithBytes:insts length:sizeof(insts) options:MTLResourceStorageModeShared];
        MTLInstanceAccelerationStructureDescriptor *td = [MTLInstanceAccelerationStructureDescriptor descriptor];
        td.instancedAccelerationStructures = @[blas];
        td.instanceCount = 2;
        td.instanceDescriptorType = MTLAccelerationStructureInstanceDescriptorTypeUserID;
        td.instanceDescriptorBuffer = ibuf;
        MTLAccelerationStructureSizes ts = [dev accelerationStructureSizesWithDescriptor:td];
        id<MTLAccelerationStructure> tlas = [dev newAccelerationStructureWithSize:ts.accelerationStructureSize];
        id<MTLBuffer> tscratch = [dev newBufferWithLength:ts.buildScratchBufferSize options:MTLResourceStorageModePrivate];

        // 3. Bounding-box BLAS
        MTLAxisAlignedBoundingBox bboxes[2] = {
            MTLAxisAlignedBoundingBox(MTLPackedFloat3Make(-1,-1,2), MTLPackedFloat3Make(1,1,4)),
            MTLAxisAlignedBoundingBox(MTLPackedFloat3Make(9,-1,4),  MTLPackedFloat3Make(11,1,6)),
        };
        id<MTLBuffer> bbbuf = [dev newBufferWithBytes:bboxes length:sizeof(bboxes) options:MTLResourceStorageModeShared];
        MTLAccelerationStructureBoundingBoxGeometryDescriptor *bgd =
            [MTLAccelerationStructureBoundingBoxGeometryDescriptor descriptor];
        bgd.boundingBoxBuffer = bbbuf;
        bgd.boundingBoxCount = 2;
        bgd.boundingBoxStride = sizeof(MTLAxisAlignedBoundingBox);
        bgd.opaque = YES;
        MTLPrimitiveAccelerationStructureDescriptor *bpd = [MTLPrimitiveAccelerationStructureDescriptor descriptor];
        bpd.geometryDescriptors = @[bgd];
        MTLAccelerationStructureSizes bbs = [dev accelerationStructureSizesWithDescriptor:bpd];
        id<MTLAccelerationStructure> bblas = [dev newAccelerationStructureWithSize:bbs.accelerationStructureSize];
        id<MTLBuffer> bbscratch = [dev newBufferWithLength:bbs.buildScratchBufferSize options:MTLResourceStorageModePrivate];

        // 4. Motion triangle BLAS (2 keyframes: t=0 at z=3, t=1 at z=6)
        float mverts0[9] = { -1.0f, -1.0f, 3.0f,  1.0f, -1.0f, 3.0f,  0.0f, 1.0f, 3.0f };
        float mverts1[9] = { -1.0f, -1.0f, 6.0f,  1.0f, -1.0f, 6.0f,  0.0f, 1.0f, 6.0f };
        id<MTLBuffer> mv0 = [dev newBufferWithBytes:mverts0 length:sizeof(mverts0) options:MTLResourceStorageModeShared];
        id<MTLBuffer> mv1 = [dev newBufferWithBytes:mverts1 length:sizeof(mverts1) options:MTLResourceStorageModeShared];
        MTLMotionKeyframeData *kf0 = [MTLMotionKeyframeData data]; kf0.buffer = mv0; kf0.offset = 0;
        MTLMotionKeyframeData *kf1 = [MTLMotionKeyframeData data]; kf1.buffer = mv1; kf1.offset = 0;
        MTLAccelerationStructureMotionTriangleGeometryDescriptor *mgd =
            [MTLAccelerationStructureMotionTriangleGeometryDescriptor descriptor];
        mgd.vertexBuffers = @[kf0, kf1];
        mgd.vertexStride = 12;
        mgd.vertexFormat = MTLAttributeFormatFloat3;
        mgd.triangleCount = 1;
        mgd.opaque = YES;
        MTLPrimitiveAccelerationStructureDescriptor *mpd = [MTLPrimitiveAccelerationStructureDescriptor descriptor];
        mpd.geometryDescriptors = @[mgd];
        mpd.motionKeyframeCount = 2;
        mpd.motionStartTime = 0.0f;
        mpd.motionEndTime = 1.0f;
        MTLAccelerationStructureSizes ms = [dev accelerationStructureSizesWithDescriptor:mpd];
        id<MTLAccelerationStructure> mblas = [dev newAccelerationStructureWithSize:ms.accelerationStructureSize];
        id<MTLBuffer> mscratch = [dev newBufferWithLength:ms.buildScratchBufferSize options:MTLResourceStorageModePrivate];

        id<MTLCommandBuffer> cb0 = [q commandBuffer];
        id<MTLAccelerationStructureCommandEncoder> aenc = [cb0 accelerationStructureCommandEncoder];
        [aenc buildAccelerationStructure:blas  descriptor:pd  scratchBuffer:bscratch  scratchBufferOffset:0];
        [aenc buildAccelerationStructure:tlas  descriptor:td  scratchBuffer:tscratch  scratchBufferOffset:0];
        [aenc buildAccelerationStructure:bblas descriptor:bpd scratchBuffer:bbscratch scratchBufferOffset:0];
        [aenc buildAccelerationStructure:mblas descriptor:mpd scratchBuffer:mscratch  scratchBufferOffset:0];
        [aenc endEncoding];
        [cb0 commit];
        [cb0 waitUntilCompleted];

        // Origins for probe/bbox/motion (hit inst 0, hit inst 1, miss, hit inst 0)
        float origins[16] = {
            0.0f,  0.0f, 0.0f, 0.0f,
            10.0f, 0.0f, 0.0f, 0.0f,
            50.0f, 50.0f, 0.0f, 0.0f,
            0.25f, -0.25f, 0.0f, 0.0f,
        };
        id<MTLBuffer> obuf = [dev newBufferWithBytes:origins length:sizeof(origins) options:MTLResourceStorageModeShared];

        // All-miss 32-byte RayIn buffer for fuzzing test
        float missRays[32] = {
            500.0f, 500.0f, 0.0f, 0.001f,  0.0f, 0.0f, 1.0f, 100.0f,
            600.0f, 600.0f, 0.0f, 0.001f,  0.0f, 0.0f, 1.0f, 100.0f,
            700.0f, 700.0f, 0.0f, 0.001f,  0.0f, 0.0f, 1.0f, 100.0f,
            800.0f, 800.0f, 0.0f, 0.001f,  0.0f, 0.0f, 1.0f, 100.0f,
        };
        id<MTLBuffer> mrbuf = [dev newBufferWithBytes:missRays length:sizeof(missRays) options:MTLResourceStorageModeShared];
        id<MTLBuffer> hout = [dev newBufferWithLength:4 * 20 options:MTLResourceStorageModeShared];
        id<MTLBuffer> fout = [dev newBufferWithLength:4 * sizeof(float) options:MTLResourceStorageModeShared];
        id<MTLBuffer> uout = [dev newBufferWithLength:4 * sizeof(uint32_t) options:MTLResourceStorageModeShared];

        auto runKernel = [&](NSString *kname, id<MTLAccelerationStructure> as, id<MTLBuffer> inbuf, id<MTLBuffer> outbuf, BOOL useBlas) {
            id<MTLFunction> fn = [lib newFunctionWithName:kname];
            id<MTLComputePipelineState> pso = [dev newComputePipelineStateWithFunction:fn error:&err];
            id<MTLCommandBuffer> cb = [q commandBuffer];
            id<MTLComputeCommandEncoder> enc = [cb computeCommandEncoder];
            [enc setComputePipelineState:pso];
            [enc setAccelerationStructure:as atBufferIndex:0];
            [enc setBuffer:inbuf offset:0 atIndex:1];
            [enc setBuffer:outbuf offset:0 atIndex:2];
            if (useBlas) [enc useResource:blas usage:MTLResourceUsageRead];
            [enc dispatchThreads:MTLSizeMake(4, 1, 1) threadsPerThreadgroup:MTLSizeMake(4, 1, 1)];
            [enc endEncoding];
            [cb commit];
            [cb waitUntilCompleted];
        };

        runKernel(@"rt_probe_userid_tlas",   tlas,  obuf,  hout, YES);
        runKernel(@"rt_miss_to_hit_oob_bug", tlas,  mrbuf, fout, YES);
        runKernel(@"rt_miss_to_hit_oob_ok",  tlas,  mrbuf, fout, YES);
        runKernel(@"rt_bbox_query_ok",       bblas, obuf,  uout, NO);
        runKernel(@"rt_motion_tri_ok",       mblas, obuf,  fout, NO);

        const uint32_t *h = (const uint32_t *)hout.contents;
        for (int i = 0; i < 4; i++) {
            float d;
            memcpy(&d, &h[i * 5 + 1], 4);
            printf("UHIT %d %u %.6f %u %u %u\n", i, h[i * 5], d, h[i * 5 + 2], h[i * 5 + 3], h[i * 5 + 4]);
        }
        return 0;
    }
}
"""


@pytest.mark.gpu
def test_live_user_id_tlas_and_hit_guided_ray_fuzzing(tmp_path):
    """End-to-end Apple Silicon GPU test (Phase 2):
    1. Records User-ID TLAS, Bounding-Box BLAS, Motion Triangle BLAS, and all-miss RT kernels.
    2. Verifies software TLAS matches real hardware RT cores on user_id + instance_id + distance.
    3. Verifies Bounding-Box BLAS replays cleanly in Stage A, and Motion BLAS stays inexact (zero-FP).
    4. Verifies normal Stage A reports 0 findings when recorded rays all MISS, while
       `fuzz_ray_buffers` synthesizes hitting rays and triggers a SUSPECT `oob-write` on real
       Metal shader validation (and 0 findings on the clean twin)."""
    import sys

    mm = tmp_path / "rt_live_p2.mm"
    exe = tmp_path / "rt_live_p2"
    rec = tmp_path / "rt_live_p2.jsonl"
    mm.write_text(_LIVE_RT_PHASE2_OBJCPP)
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
        if line.startswith("UHIT "):
            parts = line.split()
            hw_hits[int(parts[1])] = (
                bool(int(parts[2])), float(parts[3]), int(parts[4]), int(parts[5]), int(parts[6])
            )
    assert len(hw_hits) == 4

    dispatches = recreader.read_dispatches(rec)
    by_name = {d.kernel: d for d in dispatches}
    assert set(by_name) >= {
        "rt_probe_userid_tlas",
        "rt_miss_to_hit_oob_bug",
        "rt_miss_to_hit_oob_ok",
        "rt_bbox_query_ok",
        "rt_motion_tri_ok",
    }

    # 1. User-ID TLAS capture + software vs hardware RT match (user_id + instance_id + distance)
    probe = by_name["rt_probe_userid_tlas"]
    assert rt.is_replayable(probe), probe.extra
    tlas_desc = probe.extra["acceleration_structures"][0]["descriptor"]
    assert tlas_desc["kind"] == "instance"
    assert tlas_desc["instance_type"] == rt.MTL_INSTANCE_TYPE_USER_ID
    assert tlas_desc["instance_count"] == 2

    origins = np.frombuffer(probe.buffer(1).data, dtype="<f4").reshape(4, 4)[:, :3]
    for i in range(4):
        sw = rt.intersect_scene(
            rt.Ray(origins[i], np.array([0.0, 0.0, 1.0], dtype=np.float32), min_distance=0.001, max_distance=100.0),
            tlas_desc,
        )
        hw_hit, hw_d, hw_prim, hw_inst, hw_uid = hw_hits[i]
        assert sw.hit == hw_hit, f"ray {i}: sw={sw} hw={hw_hits[i]}"
        if hw_hit:
            assert sw.user_id == hw_uid
            assert sw.instance_id == hw_inst
            assert sw.primitive_id == hw_prim
            assert abs(sw.distance - hw_d) < 1e-4
    assert hw_hits[0][4] == 42 and hw_hits[1][4] == 777

    # 2. Bounding-box BLAS capture + Stage A replay
    bb_d = by_name["rt_bbox_query_ok"]
    assert rt.is_replayable(bb_d), bb_d.extra
    bb_desc = bb_d.extra["acceleration_structures"][0]["descriptor"]
    assert bb_desc["geometries"][0]["geom_type"] == "bounding_box"
    (bb_chk,) = gpucheck.check_dispatches([bb_d], workers=1, dedupe=False)
    assert bb_chk.status == "ok" and bb_chk.findings == [], bb_chk

    # 3. Motion triangle BLAS capture + conservative zero-FP exactness
    mot_d = by_name["rt_motion_tri_ok"]
    assert rt.is_replayable(mot_d), mot_d.extra
    assert rt.has_motion_accel(mot_d)
    mot_desc = mot_d.extra["acceleration_structures"][0]["descriptor"]
    assert mot_desc.get("motion") is True and mot_desc["geometries"][0]["geom_type"] == "motion_triangle"
    (mot_chk,) = gpucheck.check_dispatches([mot_d], workers=1, dedupe=False)
    assert mot_chk.inputs_exact is False, mot_chk
    assert mot_chk.status == "ok" and mot_chk.findings == [], mot_chk

    # 4. Hit-guided ray fuzzing: all recorded rays MISS -> normal Stage A reports 0 findings
    bug_d = by_name["rt_miss_to_hit_oob_bug"]
    ok_d = by_name["rt_miss_to_hit_oob_ok"]
    normal_checks = gpucheck.check_dispatches([bug_d, ok_d], workers=1, dedupe=False)
    assert normal_checks[0].status == "ok" and normal_checks[0].findings == [], normal_checks[0]
    assert normal_checks[1].status == "ok" and normal_checks[1].findings == [], normal_checks[1]

    # Direct fuzz_ray_buffers call triggers SUSPECT oob-write on buggy kernel, 0 on clean kernel
    fuzz_bug = rt.fuzz_ray_buffers(bug_d)
    assert any(f.tier == SUSPECT and f.kind == "oob-write" for f in fuzz_bug), fuzz_bug
    assert all(f.tier == SUSPECT for f in fuzz_bug), fuzz_bug
    assert all(f.details.get("synthetic_rays") is True and f.details.get("inputs_exact") is False for f in fuzz_bug)

    fuzz_ok = rt.fuzz_ray_buffers(ok_d)
    assert fuzz_ok == [], fuzz_ok

    # Stage A integrated hook (`rt_fuzz=True`) also surfaces SUSPECT on bug_d and 0 on ok_d
    fuzz_checks = gpucheck.check_dispatches([bug_d, ok_d], workers=1, dedupe=False, rt_fuzz=True)
    assert any(f.tier == SUSPECT and f.kind == "oob-write" for f in fuzz_checks[0].findings), fuzz_checks[0]
    assert all(f.tier == SUSPECT for f in fuzz_checks[0].findings), fuzz_checks[0]
    assert fuzz_checks[1].findings == [], fuzz_checks[1]
