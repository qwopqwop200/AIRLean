"""Hybrid software ray-triangle intersection, hitting-ray candidate generation, and
hardware MTLAccelerationStructure reconstruction for Stage A GPU replay.

Zero-FP invariant:
  Software Möller-Trumbore intersection here is strictly for candidate ray generation,
  offline differential inspection, and Stage C / Stage A exploration — NEVER a standalone
  oracle for promoting a finding to DEFINITE. Real bugs on RT-dependent paths are
  confirmed on Apple Silicon hardware RT cores via Stage A GPU replay with reconstructed
  MTLAccelerationStructures (`build_metal_accel_structures`).
"""
from __future__ import annotations

import base64
from dataclasses import dataclass
from typing import Any

import numpy as np

from airlean.dispatch import Dispatch

# Metal MTLAttributeFormat values supported for triangle vertex buffers
MTL_ATTR_FLOAT3 = 30
MTL_ATTR_FLOAT4 = 31
MTL_ATTR_HALF3 = 43
MTL_ATTR_HALF4 = 44

# Metal MTLIndexType values
MTL_INDEX_UINT16 = 0
MTL_INDEX_UINT32 = 1

_FMT_SPEC: dict[int, tuple[np.dtype, int]] = {
    MTL_ATTR_FLOAT3: (np.dtype("<f4"), 3),
    MTL_ATTR_FLOAT4: (np.dtype("<f4"), 4),
    MTL_ATTR_HALF3: (np.dtype("<f2"), 3),
    MTL_ATTR_HALF4: (np.dtype("<f2"), 4),
}


@dataclass(frozen=True)
class Ray:
    origin: np.ndarray  # shape (3,), float64/float32
    direction: np.ndarray  # shape (3,), float64/float32
    min_distance: float = 0.0
    max_distance: float = 1e30
    mask: int = 0xFF


@dataclass(frozen=True)
class Hit:
    hit: bool
    distance: float = float("inf")
    primitive_id: int = 0
    geometry_id: int = 0
    instance_id: int = 0
    barycentrics: tuple[float, float] = (0.0, 0.0)
    front_facing: bool = True


@dataclass
class TriangleMesh:
    """Decoded triangles of one primitive geometry: v0, v1, v2 each shape (N, 3) float64."""

    v0: np.ndarray
    v1: np.ndarray
    v2: np.ndarray
    bmin: np.ndarray  # shape (3,)
    bmax: np.ndarray  # shape (3,)


@dataclass
class InstanceEntry:
    transform: np.ndarray  # shape (3, 4), world = M[:, :3] @ obj + M[:, 3]
    inv_linear: np.ndarray  # shape (3, 3)
    translation: np.ndarray  # shape (3,)
    options: int
    mask: int
    ift_offset: int
    blas_index: int


def _decode_transform4x3(raw: bytes) -> np.ndarray:
    """Decode Metal column-major MTLPackedFloat4x3 (4 columns of float3 -> 3x4 matrix)."""
    cols = np.frombuffer(raw[:48], dtype="<f4").reshape(4, 3).astype(np.float64)
    return cols.T.copy()  # shape (3, 4)


def decode_blas_geometries(desc: dict[str, Any]) -> list[TriangleMesh]:
    """Decode a recorded primitive acceleration structure descriptor into TriangleMeshes."""
    if not isinstance(desc, dict) or desc.get("kind") != "primitive":
        raise ValueError(f"expected primitive acceleration structure, got {desc.get('kind')!r}")
    meshes: list[TriangleMesh] = []
    for g in desc.get("geometries") or ():
        tri_count = int(g["triangle_count"])
        if tri_count == 0:
            z = np.zeros((0, 3), dtype=np.float64)
            meshes.append(TriangleMesh(z, z, z, np.zeros(3), np.zeros(3)))
            continue
        vfmt = int(g["vertex_format"])
        if vfmt not in _FMT_SPEC:
            raise ValueError(f"unsupported vertex_format {vfmt}")
        dt, comps = _FMT_SPEC[vfmt]
        stride = int(g["vertex_stride"])
        vraw = base64.b64decode(g["vertex_b64"])
        if stride < dt.itemsize * comps:
            raise ValueError(f"invalid vertex_stride {stride} for format {vfmt}")
        nverts = len(vraw) // stride
        # Strided view over packed vertices
        vbytes = np.frombuffer(vraw[: nverts * stride], dtype=np.uint8).reshape(nverts, stride)
        verts = np.frombuffer(
            np.ascontiguousarray(vbytes[:, : dt.itemsize * 3]), dtype=dt
        ).reshape(nverts, 3).astype(np.float64)

        if "index_b64" in g:
            iraw = base64.b64decode(g["index_b64"])
            idt = np.dtype("<u2") if int(g.get("index_type", MTL_INDEX_UINT32)) == MTL_INDEX_UINT16 else np.dtype("<u4")
            idx = np.frombuffer(iraw[: tri_count * 3 * idt.itemsize], dtype=idt).reshape(tri_count, 3)
            v0 = verts[idx[:, 0]]
            v1 = verts[idx[:, 1]]
            v2 = verts[idx[:, 2]]
        else:
            tris = verts[: tri_count * 3].reshape(tri_count, 3, 3)
            v0, v1, v2 = tris[:, 0].copy(), tris[:, 1].copy(), tris[:, 2].copy()

        if "transform_b64" in g:
            xf = _decode_transform4x3(base64.b64decode(g["transform_b64"]))
            lin, tr = xf[:, :3], xf[:, 3]
            v0 = v0 @ lin.T + tr
            v1 = v1 @ lin.T + tr
            v2 = v2 @ lin.T + tr

        pts = np.concatenate([v0, v1, v2], axis=0)
        meshes.append(TriangleMesh(v0, v1, v2, pts.min(axis=0), pts.max(axis=0)))
    return meshes


def decode_tlas(desc: dict[str, Any]) -> tuple[list[InstanceEntry], list[list[TriangleMesh]]]:
    """Decode a recorded instance acceleration structure descriptor into instances + child BLASes."""
    if not isinstance(desc, dict) or desc.get("kind") != "instance":
        raise ValueError(f"expected instance acceleration structure, got {desc.get('kind')!r}")
    if int(desc.get("instance_type", 0)) != 0:
        raise ValueError(f"unsupported instance_descriptor_type {desc.get('instance_type')!r}")
    blases = [decode_blas_geometries(b) for b in (desc.get("blases") or ())]
    ic = int(desc["instance_count"])
    stride = int(desc.get("instance_stride", 64))
    raw = base64.b64decode(desc.get("instances_b64", ""))
    instances: list[InstanceEntry] = []
    for i in range(ic):
        chunk = raw[i * stride : i * stride + 64]
        if len(chunk) < 64:
            raise ValueError(f"truncated instance descriptor {i}")
        xf = _decode_transform4x3(chunk[:48])
        lin = xf[:, :3]
        tr = xf[:, 3]
        try:
            inv_lin = np.linalg.inv(lin)
        except np.linalg.LinAlgError:
            inv_lin = np.full((3, 3), np.nan, dtype=np.float64)
        meta = np.frombuffer(chunk[48:64], dtype="<u4")
        instances.append(
            InstanceEntry(
                transform=xf,
                inv_linear=inv_lin,
                translation=tr,
                options=int(meta[0]),
                mask=int(meta[1]),
                ift_offset=int(meta[2]),
                blas_index=int(meta[3]),
            )
        )
    return instances, blases


def _ray_hits_aabb(orig: np.ndarray, direc: np.ndarray, bmin: np.ndarray, bmax: np.ndarray,
                   tmin: float, tmax: float) -> bool:
    """Slab AABB pre-culling test (returns True conservatively on parallel/degenerate rays)."""
    lo, hi = tmin, tmax
    for k in range(3):
        d = float(direc[k])
        o = float(orig[k])
        if d == 0.0:
            if o < float(bmin[k]) or o > float(bmax[k]):
                return False
            continue
        inv = 1.0 / d
        t0 = (float(bmin[k]) - o) * inv
        t1 = (float(bmax[k]) - o) * inv
        if t0 > t1:
            t0, t1 = t1, t0
        if t0 > lo:
            lo = t0
        if t1 < hi:
            hi = t1
        if hi < lo:
            return False
    return True


def intersect_blas(ray: Ray, meshes: list[TriangleMesh], instance_id: int = 0) -> Hit:
    """Vectorized Möller-Trumbore ray-triangle intersection against a BLAS."""
    orig = np.asarray(ray.origin, dtype=np.float64)
    direc = np.asarray(ray.direction, dtype=np.float64)
    best_t = float(ray.max_distance)
    best = Hit(hit=False)
    tmin = float(ray.min_distance)

    for gid, mesh in enumerate(meshes):
        if mesh.v0.shape[0] == 0:
            continue
        if not _ray_hits_aabb(orig, direc, mesh.bmin, mesh.bmax, tmin, best_t):
            continue
        e1 = mesh.v1 - mesh.v0
        e2 = mesh.v2 - mesh.v0
        pvec = np.cross(direc, e2)
        det = np.einsum("ij,ij->i", e1, pvec)
        nz = np.abs(det) > 1e-12
        if not np.any(nz):
            continue
        inv_det = np.zeros_like(det)
        inv_det[nz] = 1.0 / det[nz]
        tvec = orig - mesh.v0
        u = np.einsum("ij,ij->i", tvec, pvec) * inv_det
        qvec = np.cross(tvec, e1)
        v = np.einsum("j,ij->i", direc, qvec) * inv_det
        t = np.einsum("ij,ij->i", e2, qvec) * inv_det

        valid = nz & (u >= 0.0) & (v >= 0.0) & ((u + v) <= 1.0) & (t >= tmin) & (t <= best_t)
        if not np.any(valid):
            continue
        cand_idx = np.flatnonzero(valid)
        local_best = cand_idx[int(np.argmin(t[cand_idx]))]
        hit_t = float(t[local_best])
        if hit_t < best_t or (not best.hit and hit_t <= best_t):
            best_t = hit_t
            best = Hit(
                hit=True,
                distance=hit_t,
                primitive_id=int(local_best),
                geometry_id=gid,
                instance_id=instance_id,
                barycentrics=(float(u[local_best]), float(v[local_best])),
                front_facing=bool(det[local_best] > 0.0),
            )
    return best


def intersect_tlas(ray: Ray, instances: list[InstanceEntry], blases: list[list[TriangleMesh]]) -> Hit:
    """Intersect a world-space ray against an instanced TLAS."""
    orig = np.asarray(ray.origin, dtype=np.float64)
    direc = np.asarray(ray.direction, dtype=np.float64)
    best_t = float(ray.max_distance)
    best = Hit(hit=False)

    for iid, inst in enumerate(instances):
        if (inst.mask & ray.mask) == 0:
            continue
        if inst.blas_index < 0 or inst.blas_index >= len(blases):
            continue
        if np.isnan(inst.inv_linear).any():
            continue
        obj_orig = inst.inv_linear @ (orig - inst.translation)
        obj_dir = inst.inv_linear @ direc
        local_ray = Ray(
            origin=obj_orig,
            direction=obj_dir,
            min_distance=ray.min_distance,
            max_distance=best_t,
            mask=ray.mask,
        )
        h = intersect_blas(local_ray, blases[inst.blas_index], instance_id=iid)
        if h.hit and (h.distance < best_t or (not best.hit and h.distance <= best_t)):
            best_t = h.distance
            best = h
    return best


def intersect_scene(ray: Ray, desc: dict[str, Any]) -> Hit:
    """Intersect a ray against a captured primitive or instance acceleration structure descriptor."""
    kind = desc.get("kind")
    if kind == "primitive":
        return intersect_blas(ray, decode_blas_geometries(desc))
    if kind == "instance":
        instances, blases = decode_tlas(desc)
        return intersect_tlas(ray, instances, blases)
    raise ValueError(f"unsupported acceleration structure kind {kind!r}")


def generate_hitting_rays(desc: dict[str, Any], max_rays: int = 16) -> list[tuple[Ray, Hit]]:
    """Generate concrete rays guaranteed to intersect triangles in `desc` (for Stage A / fuzzing
    candidate exploration; never used as a standalone DEFINITE oracle)."""
    candidates: list[tuple[np.ndarray, np.ndarray]] = []  # (centroid, normal)
    kind = desc.get("kind")
    if kind == "primitive":
        for mesh in decode_blas_geometries(desc):
            for i in range(mesh.v0.shape[0]):
                if len(candidates) >= max_rays:
                    break
                c = (mesh.v0[i] + mesh.v1[i] + mesh.v2[i]) / 3.0
                n = np.cross(mesh.v1[i] - mesh.v0[i], mesh.v2[i] - mesh.v0[i])
                nrm = float(np.linalg.norm(n))
                if nrm > 1e-9:
                    candidates.append((c, n / nrm))
    elif kind == "instance":
        instances, blases = decode_tlas(desc)
        for inst in instances:
            if inst.mask == 0 or inst.blas_index >= len(blases):
                continue
            lin, tr = inst.transform[:, :3], inst.transform[:, 3]
            for mesh in blases[inst.blas_index]:
                for i in range(mesh.v0.shape[0]):
                    if len(candidates) >= max_rays:
                        break
                    w0 = lin @ mesh.v0[i] + tr
                    w1 = lin @ mesh.v1[i] + tr
                    w2 = lin @ mesh.v2[i] + tr
                    c = (w0 + w1 + w2) / 3.0
                    n = np.cross(w1 - w0, w2 - w0)
                    nrm = float(np.linalg.norm(n))
                    if nrm > 1e-9:
                        candidates.append((c, n / nrm))

    out: list[tuple[Ray, Hit]] = []
    for centroid, normal in candidates[:max_rays]:
        origin = centroid + normal * 2.0
        direction = -normal
        ray = Ray(origin=origin.astype(np.float32), direction=direction.astype(np.float32),
                  min_distance=0.001, max_distance=100.0)
        hit = intersect_scene(ray, desc)
        if hit.hit:
            out.append((ray, hit))
    return out


def _desc_replayable(desc: Any) -> bool:
    if not isinstance(desc, dict):
        return False
    kind = desc.get("kind")
    if kind == "primitive":
        geoms = desc.get("geometries")
        if not isinstance(geoms, list) or not geoms:
            return False
        for g in geoms:
            if not isinstance(g, dict):
                return False
            if int(g.get("vertex_format", -1)) not in _FMT_SPEC:
                return False
            if int(g.get("triangle_count", 0)) > 0 and not g.get("vertex_b64"):
                return False
        return True
    if kind == "instance":
        if int(desc.get("instance_type", -1)) != 0:
            return False
        blases = desc.get("blases")
        if not isinstance(blases, list) or not blases:
            return False
        if int(desc.get("instance_count", 0)) > 0 and not desc.get("instances_b64"):
            return False
        return all(_desc_replayable(b) for b in blases)
    return False


def is_replayable(d: Dispatch) -> bool:
    """Whether Stage A can reconstruct every recorded MTLAccelerationStructure of `d`."""
    ex = d.extra or {}
    if ex.get("rt_has_ift"):
        return False
    accels = ex.get("acceleration_structures")
    if not isinstance(accels, list) or not accels:
        return False
    return all(isinstance(a, dict) and "index" in a and _desc_replayable(a.get("descriptor")) for a in accels)


def _new_shared_buf(Metal, dev, raw: bytes):
    n = max(16, len(raw))
    buf = dev.newBufferWithLength_options_(n, Metal.MTLResourceStorageModeShared)
    if buf is None:
        raise RuntimeError(f"failed to allocate {n}-byte Metal buffer for acceleration structure")
    if raw:
        mv = buf.contents().as_buffer(n)
        mv[: len(raw)] = raw
    return buf


def _build_one_accel(Metal, dev, queue, desc: dict[str, Any], keep: list[Any], child_blases: list[Any]):
    """Build one hardware MTLAccelerationStructure (BLAS or TLAS) on `dev`."""
    kind = desc["kind"]
    if kind == "primitive":
        gdescs = []
        for g in desc["geometries"]:
            gd = Metal.MTLAccelerationStructureTriangleGeometryDescriptor.descriptor()
            tri_count = int(g["triangle_count"])
            vraw = base64.b64decode(g.get("vertex_b64", ""))
            vbuf = _new_shared_buf(Metal, dev, vraw)
            keep.append(vbuf)
            gd.setVertexBuffer_(vbuf)
            gd.setVertexBufferOffset_(0)
            gd.setVertexStride_(int(g["vertex_stride"]))
            gd.setVertexFormat_(int(g["vertex_format"]))
            gd.setTriangleCount_(tri_count)
            gd.setOpaque_(bool(g.get("opaque", True)))
            if "index_b64" in g:
                iraw = base64.b64decode(g["index_b64"])
                ibuf = _new_shared_buf(Metal, dev, iraw)
                keep.append(ibuf)
                gd.setIndexBuffer_(ibuf)
                gd.setIndexBufferOffset_(0)
                gd.setIndexType_(int(g.get("index_type", MTL_INDEX_UINT32)))
            if "transform_b64" in g and hasattr(gd, "setTransformationMatrixBuffer_"):
                xraw = base64.b64decode(g["transform_b64"])
                xbuf = _new_shared_buf(Metal, dev, xraw)
                keep.append(xbuf)
                gd.setTransformationMatrixBuffer_(xbuf)
                gd.setTransformationMatrixBufferOffset_(0)
            gdescs.append(gd)
        ad = Metal.MTLPrimitiveAccelerationStructureDescriptor.descriptor()
        ad.setGeometryDescriptors_(gdescs)
    elif kind == "instance":
        built_blases = []
        for bdesc in desc["blases"]:
            b = _build_one_accel(Metal, dev, queue, bdesc, keep, child_blases)
            built_blases.append(b)
            child_blases.append(b)
        iraw = base64.b64decode(desc.get("instances_b64", ""))
        ibuf = _new_shared_buf(Metal, dev, iraw)
        keep.append(ibuf)
        ad = Metal.MTLInstanceAccelerationStructureDescriptor.descriptor()
        ad.setInstancedAccelerationStructures_(built_blases)
        ad.setInstanceCount_(int(desc["instance_count"]))
        ad.setInstanceDescriptorBuffer_(ibuf)
        ad.setInstanceDescriptorBufferOffset_(0)
        if hasattr(ad, "setInstanceDescriptorStride_"):
            ad.setInstanceDescriptorStride_(int(desc.get("instance_stride", 64)))
    else:
        raise RuntimeError(f"unsupported acceleration structure kind {kind!r}")

    sizes = dev.accelerationStructureSizesWithDescriptor_(ad)
    accel = dev.newAccelerationStructureWithSize_(sizes.accelerationStructureSize)
    if accel is None:
        raise RuntimeError("newAccelerationStructureWithSize_ returned nil")
    scratch = dev.newBufferWithLength_options_(
        max(16, int(sizes.buildScratchBufferSize)), Metal.MTLResourceStorageModePrivate
    )
    if scratch is None:
        raise RuntimeError("failed to allocate acceleration structure scratch buffer")
    keep.extend([accel, scratch])
    cb = queue.commandBuffer()
    enc = cb.accelerationStructureCommandEncoder()
    enc.buildAccelerationStructure_descriptor_scratchBuffer_scratchBufferOffset_(accel, ad, scratch, 0)
    enc.endEncoding()
    cb.commit()
    cb.waitUntilCompleted()
    if cb.error() is not None:
        raise RuntimeError(f"acceleration structure build failed: {cb.error()}")
    return accel


def bind_metal_accel_structures(Metal, dev, queue, enc, d: Dispatch) -> tuple[str | None, list[Any]]:
    """Build and bind every recorded MTLAccelerationStructure of `d` onto compute encoder `enc`.
    Returns `(error_or_none, keep_alive_objects)`."""
    accels = (d.extra or {}).get("acceleration_structures") or ()
    if not accels:
        return None, []
    if not dev.supportsRaytracing():
        return "Metal device does not support raytracing", []
    keep: list[Any] = []
    child_blases: list[Any] = []
    try:
        for entry in accels:
            idx = int(entry["index"])
            accel = _build_one_accel(Metal, dev, queue, entry["descriptor"], keep, child_blases)
            enc.setAccelerationStructure_atBufferIndex_(accel, idx)
        for blas in child_blases:
            enc.useResource_usage_(blas, Metal.MTLResourceUsageRead)
    except Exception as exc:
        return f"acceleration structure replay setup failed: {exc}", keep
    return None, keep
