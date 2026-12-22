"""Hybrid software ray-geometry intersection, hitting-ray candidate generation, hit-guided
ray fuzzing, and hardware MTLAccelerationStructure reconstruction for Stage A GPU replay.

Zero-FP invariant:
  1. Software intersection (Möller-Trumbore for triangles, slab AABB for bounding boxes /
     curve segments) is strictly for candidate ray generation, offline differential
     inspection, and Stage C / Stage A exploration — NEVER a standalone oracle for promoting
     a finding to DEFINITE. Real bugs on RT-dependent paths are confirmed on Apple Silicon
     hardware RT cores via Stage A GPU replay with reconstructed MTLAccelerationStructures
     (`bind_metal_accel_structures`).
  2. Motion acceleration structures capture the t=0 keyframe only; `has_motion_accel(d)`
     marks Stage A replay inputs as inexact so any finding on motion geometry stays SUSPECT.
  3. Hit-guided ray fuzzing (`fuzz_ray_buffers`) mutates ray input buffers away from the
     recorded launch; every finding discovered on synthetic hitting rays is emitted strictly
     as SUSPECT (never CONFIRMED or DEFINITE).
"""
from __future__ import annotations

import base64
import re
import struct
from dataclasses import dataclass
from typing import Any

import numpy as np

from airlean.dispatch import SUSPECT, Dispatch, Finding

# Metal MTLAttributeFormat values (matching <Metal/MTLStageInputOutputDescriptor.h>)
MTL_ATTR_HALF2 = 25
MTL_ATTR_HALF3 = 26
MTL_ATTR_HALF4 = 27
MTL_ATTR_FLOAT = 28
MTL_ATTR_FLOAT2 = 29
MTL_ATTR_FLOAT3 = 30
MTL_ATTR_FLOAT4 = 31
MTL_ATTR_HALF = 53

# Metal MTLIndexType values
MTL_INDEX_UINT16 = 0
MTL_INDEX_UINT32 = 1

# Metal MTLAccelerationStructureInstanceDescriptorType values
MTL_INSTANCE_TYPE_DEFAULT = 0
MTL_INSTANCE_TYPE_USER_ID = 1
MTL_INSTANCE_TYPE_MOTION = 2

# Metal MTLTransformType values (for motion instance transform buffers)
MTL_TRANSFORM_PACKED_FLOAT4X3 = 0
MTL_TRANSFORM_COMPONENT = 1

_FMT_SPEC: dict[int, tuple[np.dtype, int]] = {
    MTL_ATTR_FLOAT3: (np.dtype("<f4"), 3),
    MTL_ATTR_FLOAT4: (np.dtype("<f4"), 4),
    MTL_ATTR_HALF3: (np.dtype("<f2"), 3),
    MTL_ATTR_HALF4: (np.dtype("<f2"), 4),
}

_RAD_FMT_SPEC: dict[int, np.dtype] = {
    MTL_ATTR_FLOAT: np.dtype("<f4"),
    MTL_ATTR_HALF: np.dtype("<f2"),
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
    user_id: int = 0
    hit_type: str = "triangle"


@dataclass
class TriangleMesh:
    """Decoded triangles of one primitive geometry: v0, v1, v2 each shape (N, 3) float64."""

    v0: np.ndarray
    v1: np.ndarray
    v2: np.ndarray
    bmin: np.ndarray  # shape (3,)
    bmax: np.ndarray  # shape (3,)


@dataclass
class BoundingBoxSet:
    """Decoded AABBs of one bounding-box primitive geometry: mins, maxs shape (N, 3) float64."""

    mins: np.ndarray
    maxs: np.ndarray
    bmin: np.ndarray  # shape (3,)
    bmax: np.ndarray  # shape (3,)


@dataclass
class CurveGeometry:
    """Decoded curve control points, radii, and per-segment AABBs for software ray tests."""

    control_points: np.ndarray  # shape (M, 3) float64
    radii: np.ndarray  # shape (M,) float64
    indices: np.ndarray  # shape (S,) uint32
    segment_cp_count: int
    seg_mins: np.ndarray  # shape (S, 3) float64
    seg_maxs: np.ndarray  # shape (S, 3) float64
    bmin: np.ndarray  # shape (3,)
    bmax: np.ndarray  # shape (3,)


Geometry = TriangleMesh | BoundingBoxSet | CurveGeometry


@dataclass
class InstanceEntry:
    transform: np.ndarray  # shape (3, 4), world = M[:, :3] @ obj + M[:, 3]
    inv_linear: np.ndarray  # shape (3, 3)
    translation: np.ndarray  # shape (3,)
    options: int
    mask: int
    ift_offset: int
    blas_index: int
    user_id: int = 0
    motion: bool = False
    motion_start_time: float = 0.0
    motion_end_time: float = 1.0


def _decode_transform4x3(raw: bytes, *, row_major: bool = False) -> np.ndarray:
    """Decode Metal 3x4 transform (column-major MTLPackedFloat4x3 by default, or row-major)."""
    vals = np.frombuffer(raw[:48], dtype="<f4").astype(np.float64)
    if row_major:
        return vals.reshape(3, 4).copy()
    return vals.reshape(4, 3).T.copy()  # shape (3, 4)


def _decode_component_transform(raw: bytes) -> np.ndarray:
    """Decode 64-byte MTLComponentTransform (scale, shear, pivot, quat(xyzw), translation) -> (3, 4)."""
    vals = np.frombuffer(raw[:64], dtype="<f4").astype(np.float64)
    sx, sy, sz = vals[0:3]
    sh_xy, sh_xz, sh_yz = vals[3:6]
    pivot = vals[6:9]
    qx, qy, qz, qw = vals[9:13]
    trans = vals[13:16]

    qnorm = float(np.sqrt(qx * qx + qy * qy + qz * qz + qw * qw))
    if qnorm > 1e-12:
        qx, qy, qz, qw = qx / qnorm, qy / qnorm, qz / qnorm, qw / qnorm
    else:
        qx, qy, qz, qw = 0.0, 0.0, 0.0, 1.0

    rot = np.array(
        [
            [1.0 - 2.0 * (qy * qy + qz * qz), 2.0 * (qx * qy - qz * qw), 2.0 * (qx * qz + qy * qw)],
            [2.0 * (qx * qy + qz * qw), 1.0 - 2.0 * (qx * qx + qz * qz), 2.0 * (qy * qz - qx * qw)],
            [2.0 * (qx * qz - qy * qw), 2.0 * (qy * qz + qx * qw), 1.0 - 2.0 * (qx * qx + qy * qy)],
        ],
        dtype=np.float64,
    )
    shear_scale = np.array(
        [
            [sx, sh_xy, sh_xz],
            [0.0, sy, sh_yz],
            [0.0, 0.0, sz],
        ],
        dtype=np.float64,
    )
    lin = rot @ shear_scale
    tr = rot @ pivot + trans
    out = np.empty((3, 4), dtype=np.float64)
    out[:, :3] = lin
    out[:, 3] = tr
    return out


def _decode_strided_vec3(raw: bytes, fmt: int, stride: int, max_count: int | None = None) -> np.ndarray:
    """Decode strided Float3/Float4/Half3/Half4 vertex or control-point array into shape (N, 3) float64."""
    if fmt not in _FMT_SPEC:
        raise ValueError(f"unsupported attribute format {fmt}")
    dt, comps = _FMT_SPEC[fmt]
    if stride < dt.itemsize * comps:
        raise ValueError(f"invalid stride {stride} for format {fmt}")
    n = len(raw) // stride
    if max_count is not None:
        n = min(n, max_count)
    if n == 0:
        return np.zeros((0, 3), dtype=np.float64)
    vbytes = np.frombuffer(raw[: n * stride], dtype=np.uint8).reshape(n, stride)
    return (
        np.frombuffer(np.ascontiguousarray(vbytes[:, : dt.itemsize * 3]), dtype=dt)
        .reshape(n, 3)
        .astype(np.float64)
    )


def _is_indexed_triangle(g: dict[str, Any]) -> bool:
    return g.get("index_type") is not None or ("index_b64" in g and g["index_b64"] is not None)


def _req_int(d: dict[str, Any], key: str) -> int | None:
    if key not in d:
        return None
    v = d[key]
    if v is None or isinstance(v, bool) or not isinstance(v, (int, np.integer)):
        return None
    return int(v)


def _decode_triangle_geom(g: dict[str, Any]) -> TriangleMesh:
    tri_count = int(g["triangle_count"])
    if tri_count == 0:
        z = np.zeros((0, 3), dtype=np.float64)
        return TriangleMesh(z, z, z, np.zeros(3), np.zeros(3))
    vfmt = int(g["vertex_format"])
    stride = int(g["vertex_stride"])
    vraw = base64.b64decode(g["vertex_b64"])
    verts = _decode_strided_vec3(vraw, vfmt, stride)

    if _is_indexed_triangle(g):
        if not g.get("index_b64"):
            raise ValueError("indexed triangle geometry missing index_b64")
        iraw = base64.b64decode(g["index_b64"])
        idt = np.dtype("<u2") if int(g.get("index_type", MTL_INDEX_UINT32)) == MTL_INDEX_UINT16 else np.dtype("<u4")
        idx = np.frombuffer(iraw[: tri_count * 3 * idt.itemsize], dtype=idt).reshape(tri_count, 3)
        v0 = verts[idx[:, 0]]
        v1 = verts[idx[:, 1]]
        v2 = verts[idx[:, 2]]
    else:
        tris = verts[: tri_count * 3].reshape(tri_count, 3, 3)
        v0, v1, v2 = tris[:, 0].copy(), tris[:, 1].copy(), tris[:, 2].copy()

    if g.get("transform_b64"):
        row_major = int(g.get("transform_layout", 0)) == 1
        xf = _decode_transform4x3(base64.b64decode(g["transform_b64"]), row_major=row_major)
        lin, tr = xf[:, :3], xf[:, 3]
        v0 = v0 @ lin.T + tr
        v1 = v1 @ lin.T + tr
        v2 = v2 @ lin.T + tr

    pts = np.concatenate([v0, v1, v2], axis=0)
    return TriangleMesh(v0, v1, v2, pts.min(axis=0), pts.max(axis=0))


def _decode_bbox_geom(g: dict[str, Any]) -> BoundingBoxSet:
    count = int(g["bounding_box_count"])
    if count == 0:
        z = np.zeros((0, 3), dtype=np.float64)
        return BoundingBoxSet(z, z, np.zeros(3), np.zeros(3))
    stride = int(g.get("bounding_box_stride", 24))
    if stride < 24:
        raise ValueError(f"invalid bounding_box_stride {stride}")
    raw = base64.b64decode(g["bounding_box_b64"])
    if len(raw) < count * stride:
        raise ValueError(f"truncated bounding box buffer: {len(raw)} < {count * stride}")
    rows = np.frombuffer(raw[: count * stride], dtype=np.uint8).reshape(count, stride)
    boxes = (
        np.frombuffer(np.ascontiguousarray(rows[:, :24]), dtype="<f4")
        .reshape(count, 2, 3)
        .astype(np.float64)
    )
    mins = np.minimum(boxes[:, 0], boxes[:, 1])
    maxs = np.maximum(boxes[:, 0], boxes[:, 1])
    return BoundingBoxSet(mins, maxs, mins.min(axis=0), maxs.max(axis=0))


def _decode_curve_geom(g: dict[str, Any]) -> CurveGeometry:
    cp_count = int(g.get("control_point_count", 0))
    seg_count = int(g.get("segment_count", 0))
    seg_cp_count = max(2, int(g.get("segment_control_point_count", 2)))
    if cp_count == 0 or seg_count == 0 or not g.get("control_point_b64") or not g.get("radius_b64"):
        z = np.zeros((0, 3), dtype=np.float64)
        return CurveGeometry(
            z, np.zeros(0, dtype=np.float64), np.zeros(0, dtype=np.uint32),
            seg_cp_count, z, z, np.zeros(3), np.zeros(3),
        )
    cp_fmt = int(g.get("control_point_format", MTL_ATTR_FLOAT3))
    if cp_fmt not in _FMT_SPEC:
        raise ValueError(f"unsupported curve control_point_format {cp_fmt}")
    cp_dt, cp_comps = _FMT_SPEC[cp_fmt]
    raw_cp_stride = g.get("control_point_stride")
    cp_stride = cp_dt.itemsize * cp_comps if raw_cp_stride is None else int(raw_cp_stride)
    cps = _decode_strided_vec3(base64.b64decode(g["control_point_b64"]), cp_fmt, cp_stride, max_count=cp_count)

    rad_fmt = int(g.get("radius_format", MTL_ATTR_FLOAT))
    if rad_fmt not in _RAD_FMT_SPEC:
        raise ValueError(f"unsupported curve radius_format {rad_fmt}")
    rdt = _RAD_FMT_SPEC[rad_fmt]
    rad_stride = int(g.get("radius_stride", rdt.itemsize))
    if rad_stride < rdt.itemsize:
        raise ValueError(f"invalid curve radius_stride {rad_stride}")
    rraw = base64.b64decode(g["radius_b64"])
    rn = min(cp_count, len(rraw) // rad_stride)
    rrows = np.frombuffer(rraw[: rn * rad_stride], dtype=np.uint8).reshape(rn, rad_stride)
    radii = np.abs(
        np.frombuffer(np.ascontiguousarray(rrows[:, : rdt.itemsize]), dtype=rdt).astype(np.float64)
    )

    if g.get("index_b64"):
        iraw = base64.b64decode(g["index_b64"])
        idt = np.dtype("<u2") if int(g.get("index_type", MTL_INDEX_UINT32)) == MTL_INDEX_UINT16 else np.dtype("<u4")
        indices = np.frombuffer(iraw[: seg_count * idt.itemsize], dtype=idt).astype(np.uint32)
    else:
        indices = np.arange(seg_count, dtype=np.uint32)

    seg_mins = np.empty((len(indices), 3), dtype=np.float64)
    seg_maxs = np.empty((len(indices), 3), dtype=np.float64)
    for si, start in enumerate(indices):
        lo_i = int(start)
        hi_i = min(len(cps), lo_i + seg_cp_count)
        if lo_i >= hi_i:
            seg_mins[si] = 0.0
            seg_maxs[si] = 0.0
            continue
        pts = cps[lo_i:hi_i]
        r_slice = radii[lo_i : min(len(radii), hi_i)]
        pad = float(r_slice.max()) if len(r_slice) else 0.0
        seg_mins[si] = pts.min(axis=0) - pad
        seg_maxs[si] = pts.max(axis=0) + pad
    bmin = seg_mins.min(axis=0) if len(seg_mins) else np.zeros(3)
    bmax = seg_maxs.max(axis=0) if len(seg_maxs) else np.zeros(3)
    return CurveGeometry(cps, radii, indices, seg_cp_count, seg_mins, seg_maxs, bmin, bmax)


def decode_blas_geometries(desc: dict[str, Any]) -> list[Geometry]:
    """Decode a recorded primitive acceleration structure descriptor into geometries
    (TriangleMesh, BoundingBoxSet, or CurveGeometry)."""
    if not isinstance(desc, dict) or desc.get("kind") != "primitive":
        raise ValueError(f"expected primitive acceleration structure, got {desc.get('kind')!r}")
    geoms: list[Geometry] = []
    for g in desc.get("geometries") or ():
        gtype = g.get("geom_type", "triangle")
        if gtype in ("triangle", "motion_triangle"):
            geoms.append(_decode_triangle_geom(g))
        elif gtype in ("bounding_box", "motion_bounding_box"):
            geoms.append(_decode_bbox_geom(g))
        elif gtype in ("curve", "motion_curve"):
            geoms.append(_decode_curve_geom(g))
        else:
            raise ValueError(f"unsupported geometry type {gtype!r}")
    return geoms


def _invert_linear(lin: np.ndarray) -> np.ndarray:
    try:
        return np.linalg.inv(lin)
    except np.linalg.LinAlgError:
        return np.full((3, 3), np.nan, dtype=np.float64)


def decode_tlas(desc: dict[str, Any]) -> tuple[list[InstanceEntry], list[list[Geometry]]]:
    """Decode a recorded instance acceleration structure descriptor (Default, UserID, or
    Motion t=0 keyframe) into instances + child BLASes."""
    if not isinstance(desc, dict) or desc.get("kind") != "instance":
        raise ValueError(f"expected instance acceleration structure, got {desc.get('kind')!r}")
    itype = int(desc.get("instance_type", MTL_INSTANCE_TYPE_DEFAULT))
    if itype not in (MTL_INSTANCE_TYPE_DEFAULT, MTL_INSTANCE_TYPE_USER_ID, MTL_INSTANCE_TYPE_MOTION):
        raise ValueError(f"unsupported instance_descriptor_type {itype!r}")
    blases = [decode_blas_geometries(b) for b in (desc.get("blases") or ())]
    ic = int(desc["instance_count"])
    raw = base64.b64decode(desc.get("instances_b64", ""))
    row_major = int(desc.get("matrix_layout", 0)) == 1
    instances: list[InstanceEntry] = []

    if itype == MTL_INSTANCE_TYPE_DEFAULT:
        stride = int(desc.get("instance_stride", 64))
        for i in range(ic):
            chunk = raw[i * stride : i * stride + 64]
            if len(chunk) < 64:
                raise ValueError(f"truncated instance descriptor {i}")
            xf = _decode_transform4x3(chunk[:48], row_major=row_major)
            meta = np.frombuffer(chunk[48:64], dtype="<u4")
            instances.append(
                InstanceEntry(
                    transform=xf,
                    inv_linear=_invert_linear(xf[:, :3]),
                    translation=xf[:, 3],
                    options=int(meta[0]),
                    mask=int(meta[1]),
                    ift_offset=int(meta[2]),
                    blas_index=int(meta[3]),
                    user_id=0,
                )
            )
    elif itype == MTL_INSTANCE_TYPE_USER_ID:
        stride = int(desc.get("instance_stride", 68))
        for i in range(ic):
            chunk = raw[i * stride : i * stride + 68]
            if len(chunk) < 68:
                raise ValueError(f"truncated user-ID instance descriptor {i}")
            xf = _decode_transform4x3(chunk[:48], row_major=row_major)
            meta = np.frombuffer(chunk[48:68], dtype="<u4")
            instances.append(
                InstanceEntry(
                    transform=xf,
                    inv_linear=_invert_linear(xf[:, :3]),
                    translation=xf[:, 3],
                    options=int(meta[0]),
                    mask=int(meta[1]),
                    ift_offset=int(meta[2]),
                    blas_index=int(meta[3]),
                    user_id=int(meta[4]),
                )
            )
    else:  # MTL_INSTANCE_TYPE_MOTION (t=0 keyframe transform)
        stride = int(desc.get("instance_stride", 44))
        mt_raw = base64.b64decode(desc.get("motion_transforms_b64", ""))
        mt_type = int(desc.get("motion_transform_type", MTL_TRANSFORM_PACKED_FLOAT4X3))
        mt_elem = 64 if mt_type == MTL_TRANSFORM_COMPONENT else 48
        mt_stride = int(desc.get("motion_transform_stride", mt_elem)) or mt_elem
        for i in range(ic):
            chunk = raw[i * stride : i * stride + 44]
            if len(chunk) < 44:
                raise ValueError(f"truncated motion instance descriptor {i}")
            (
                opts, mask, ift_off, blas_idx, user_id,
                mt_start, mt_cnt, _bstart, _bend, t_start, t_end,
            ) = struct.unpack("<IIIIIIIIIff", chunk)
            if mt_cnt > 0:
                off = mt_start * mt_stride
                tchunk = mt_raw[off : off + mt_elem]
                if len(tchunk) < mt_elem:
                    raise ValueError(f"truncated motion transform {mt_start} for instance {i}")
                xf = (
                    _decode_component_transform(tchunk)
                    if mt_type == MTL_TRANSFORM_COMPONENT
                    else _decode_transform4x3(tchunk, row_major=row_major)
                )
            else:
                xf = np.hstack([np.eye(3, dtype=np.float64), np.zeros((3, 1), dtype=np.float64)])
            instances.append(
                InstanceEntry(
                    transform=xf,
                    inv_linear=_invert_linear(xf[:, :3]),
                    translation=xf[:, 3],
                    options=int(opts),
                    mask=int(mask),
                    ift_offset=int(ift_off),
                    blas_index=int(blas_idx),
                    user_id=int(user_id),
                    motion=True,
                    motion_start_time=float(t_start),
                    motion_end_time=float(t_end),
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


def _intersect_aabbs(
    orig: np.ndarray, direc: np.ndarray, mins: np.ndarray, maxs: np.ndarray, tmin: float, best_t: float
) -> tuple[int, float] | None:
    """Vectorized slab AABB intersection against N boxes; returns `(prim_idx, hit_t)` or None."""
    n = mins.shape[0]
    if n == 0:
        return None
    lo = np.full(n, tmin, dtype=np.float64)
    hi = np.full(n, best_t, dtype=np.float64)
    valid = np.ones(n, dtype=bool)
    for k in range(3):
        d = float(direc[k])
        o = float(orig[k])
        if d == 0.0:
            valid &= (o >= mins[:, k]) & (o <= maxs[:, k])
            continue
        inv = 1.0 / d
        t0 = (mins[:, k] - o) * inv
        t1 = (maxs[:, k] - o) * inv
        lo = np.maximum(lo, np.minimum(t0, t1))
        hi = np.minimum(hi, np.maximum(t0, t1))
    valid &= lo <= hi
    if not np.any(valid):
        return None
    cand = np.flatnonzero(valid)
    local_best = cand[int(np.argmin(lo[cand]))]
    return int(local_best), float(lo[local_best])


def intersect_blas(
    ray: Ray, meshes: list[Geometry], instance_id: int = 0, user_id: int = 0
) -> Hit:
    """Vectorized software intersection against a BLAS (TriangleMesh, BoundingBoxSet, CurveGeometry)."""
    orig = np.asarray(ray.origin, dtype=np.float64)
    direc = np.asarray(ray.direction, dtype=np.float64)
    best_t = float(ray.max_distance)
    best = Hit(hit=False)
    tmin = float(ray.min_distance)

    for gid, geom in enumerate(meshes):
        if isinstance(geom, BoundingBoxSet):
            if geom.mins.shape[0] == 0:
                continue
            if not _ray_hits_aabb(orig, direc, geom.bmin, geom.bmax, tmin, best_t):
                continue
            res = _intersect_aabbs(orig, direc, geom.mins, geom.maxs, tmin, best_t)
            if res is None:
                continue
            prim_id, hit_t = res
            if hit_t < best_t or (not best.hit and hit_t <= best_t):
                best_t = hit_t
                best = Hit(
                    hit=True,
                    distance=hit_t,
                    primitive_id=prim_id,
                    geometry_id=gid,
                    instance_id=instance_id,
                    user_id=user_id,
                    hit_type="bounding_box",
                )
            continue

        if isinstance(geom, CurveGeometry):
            if geom.seg_mins.shape[0] == 0:
                continue
            if not _ray_hits_aabb(orig, direc, geom.bmin, geom.bmax, tmin, best_t):
                continue
            res = _intersect_aabbs(orig, direc, geom.seg_mins, geom.seg_maxs, tmin, best_t)
            if res is None:
                continue
            prim_id, hit_t = res
            if hit_t < best_t or (not best.hit and hit_t <= best_t):
                best_t = hit_t
                best = Hit(
                    hit=True,
                    distance=hit_t,
                    primitive_id=prim_id,
                    geometry_id=gid,
                    instance_id=instance_id,
                    user_id=user_id,
                    hit_type="curve",
                )
            continue

        if geom.v0.shape[0] == 0:
            continue
        if not _ray_hits_aabb(orig, direc, geom.bmin, geom.bmax, tmin, best_t):
            continue
        e1 = geom.v1 - geom.v0
        e2 = geom.v2 - geom.v0
        pvec = np.cross(direc, e2)
        det = np.einsum("ij,ij->i", e1, pvec)
        nz = np.abs(det) > 1e-12
        if not np.any(nz):
            continue
        inv_det = np.zeros_like(det)
        inv_det[nz] = 1.0 / det[nz]
        tvec = orig - geom.v0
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
                user_id=user_id,
                hit_type="triangle",
            )
    return best


def intersect_tlas(ray: Ray, instances: list[InstanceEntry], blases: list[list[Geometry]]) -> Hit:
    """Intersect a world-space ray against an instanced TLAS (propagating instance user_id)."""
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
        h = intersect_blas(local_ray, blases[inst.blas_index], instance_id=iid, user_id=inst.user_id)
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


def _geom_target_points(
    geom: Geometry,
    lin: np.ndarray | None,
    tr: np.ndarray | None,
    limit: int,
) -> list[tuple[np.ndarray, np.ndarray, float]]:
    """Extract up to `limit` `(center, approach_normal, standoff)` targets in world space."""
    targets: list[tuple[np.ndarray, np.ndarray, float]] = []
    if isinstance(geom, TriangleMesh):
        for i in range(geom.v0.shape[0]):
            if len(targets) >= limit:
                break
            v0, v1, v2 = geom.v0[i], geom.v1[i], geom.v2[i]
            if lin is not None and tr is not None:
                v0 = lin @ v0 + tr
                v1 = lin @ v1 + tr
                v2 = lin @ v2 + tr
            c = (v0 + v1 + v2) / 3.0
            n = np.cross(v1 - v0, v2 - v0)
            nrm = float(np.linalg.norm(n))
            if nrm > 1e-9:
                targets.append((c, n / nrm, 2.0))
    elif isinstance(geom, (BoundingBoxSet, CurveGeometry)):
        mins = geom.mins if isinstance(geom, BoundingBoxSet) else geom.seg_mins
        maxs = geom.maxs if isinstance(geom, BoundingBoxSet) else geom.seg_maxs
        for i in range(mins.shape[0]):
            if len(targets) >= limit:
                break
            c = 0.5 * (mins[i] + maxs[i])
            ext = maxs[i] - mins[i]
            axis = np.array([0.0, 0.0, 1.0], dtype=np.float64)
            if lin is not None and tr is not None:
                c = lin @ c + tr
                waxis = lin @ axis
                wn = float(np.linalg.norm(waxis))
                axis = (waxis / wn) if wn > 1e-9 else axis
                standoff = max(2.0, float(np.linalg.norm(lin @ ext)) + 1.0)
            else:
                standoff = max(2.0, float(np.linalg.norm(ext)) + 1.0)
            targets.append((c, axis, standoff))
    return targets


def _scene_targets(desc: dict[str, Any], max_rays: int) -> list[tuple[np.ndarray, np.ndarray, float]]:
    candidates: list[tuple[np.ndarray, np.ndarray, float]] = []
    kind = desc.get("kind")
    if kind == "primitive":
        for geom in decode_blas_geometries(desc):
            if len(candidates) >= max_rays:
                break
            candidates.extend(_geom_target_points(geom, None, None, max_rays - len(candidates)))
    elif kind == "instance":
        instances, blases = decode_tlas(desc)
        for inst in instances:
            if len(candidates) >= max_rays:
                break
            if inst.mask == 0 or inst.blas_index < 0 or inst.blas_index >= len(blases):
                continue
            lin, tr = inst.transform[:, :3], inst.transform[:, 3]
            for geom in blases[inst.blas_index]:
                if len(candidates) >= max_rays:
                    break
                candidates.extend(_geom_target_points(geom, lin, tr, max_rays - len(candidates)))
    return candidates[:max_rays]


def generate_hitting_rays(desc: dict[str, Any], max_rays: int = 16) -> list[tuple[Ray, Hit]]:
    """Generate concrete rays guaranteed to intersect geometry in `desc` (triangles, bounding
    boxes, curve segments, and instanced TLASes) for Stage A / fuzzing candidate exploration;
    never used as a standalone DEFINITE oracle."""
    out: list[tuple[Ray, Hit]] = []
    for center, normal, standoff in _scene_targets(desc, max_rays):
        origin = center + normal * standoff
        direction = -normal
        ray = Ray(
            origin=origin.astype(np.float32),
            direction=direction.astype(np.float32),
            min_distance=0.001,
            max_distance=max(100.0, standoff * 4.0),
        )
        hit = intersect_scene(ray, desc)
        if hit.hit:
            out.append((ray, hit))
    return out


def _desc_has_motion(desc: Any) -> bool:
    if not isinstance(desc, dict):
        return False
    if desc.get("motion"):
        return True
    kind = desc.get("kind")
    if kind == "primitive":
        if int(desc.get("motion_keyframe_count", 1)) > 1:
            return True
        for g in desc.get("geometries") or ():
            if isinstance(g, dict) and (g.get("motion") or str(g.get("geom_type", "")).startswith("motion_")):
                return True
        return False
    if kind == "instance":
        if int(desc.get("instance_type", 0)) == MTL_INSTANCE_TYPE_MOTION:
            return True
        return any(_desc_has_motion(b) for b in (desc.get("blases") or ()))
    return False


def has_motion_accel(d: Dispatch) -> bool:
    """Whether any recorded acceleration structure on `d` uses motion geometry or motion instances
    (for which only the t=0 keyframe is reconstructed, so Stage A treats inputs as inexact)."""
    accels = (d.extra or {}).get("acceleration_structures") or ()
    return any(isinstance(a, dict) and _desc_has_motion(a.get("descriptor")) for a in accels)


def _geom_replayable(g: Any) -> bool:
    if not isinstance(g, dict):
        return False
    if g.get("private_buf"):
        return False
    gtype = g.get("geom_type", "triangle")
    if gtype in ("triangle", "motion_triangle"):
        vfmt = _req_int(g, "vertex_format")
        if vfmt is None or vfmt not in _FMT_SPEC:
            return False
        dt, comps = _FMT_SPEC[vfmt]
        tri_count = _req_int(g, "triangle_count")
        if tri_count is None or tri_count < 0:
            return False
        vstride = _req_int(g, "vertex_stride")
        if vstride is None or vstride < dt.itemsize * comps:
            return False
        if tri_count > 0 and not g.get("vertex_b64"):
            return False
        if tri_count > 0 and _is_indexed_triangle(g) and not g.get("index_b64"):
            return False
        return True
    if gtype in ("bounding_box", "motion_bounding_box"):
        bb_count = _req_int(g, "bounding_box_count")
        if bb_count is None or bb_count < 0:
            return False
        if int(g.get("bounding_box_stride", 24)) < 24:
            return False
        if bb_count > 0 and not g.get("bounding_box_b64"):
            return False
        return True
    if gtype in ("curve", "motion_curve"):
        if int(g.get("control_point_format", -1)) not in _FMT_SPEC:
            return False
        if int(g.get("radius_format", -1)) not in _RAD_FMT_SPEC:
            return False
        if int(g.get("control_point_count", 0)) > 0 and (
            not g.get("control_point_b64") or not g.get("radius_b64")
        ):
            return False
        if int(g.get("segment_count", 0)) > 0 and not g.get("index_b64"):
            return False
        return True
    return False


def _desc_replayable(desc: Any) -> bool:
    if not isinstance(desc, dict):
        return False
    kind = desc.get("kind")
    if kind == "primitive":
        geoms = desc.get("geometries")
        if not isinstance(geoms, list) or not geoms:
            return False
        return all(_geom_replayable(g) for g in geoms)
    if kind == "instance":
        itype = _req_int(desc, "instance_type")
        if itype is None or itype not in (
            MTL_INSTANCE_TYPE_DEFAULT, MTL_INSTANCE_TYPE_USER_ID, MTL_INSTANCE_TYPE_MOTION
        ):
            return False
        blases = desc.get("blases")
        if not isinstance(blases, list) or not blases:
            return False
        icount = _req_int(desc, "instance_count")
        if icount is None or icount < 0:
            return False
        if icount > 0 and not desc.get("instances_b64"):
            return False
        if itype == MTL_INSTANCE_TYPE_MOTION and int(desc.get("motion_transform_count", 0)) > 0:
            if not desc.get("motion_transforms_b64"):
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


def _make_motion_kfs(Metal, buf, count: int) -> list[Any]:
    kfs = []
    for _ in range(max(1, count)):
        kf = Metal.MTLMotionKeyframeData.data()
        kf.setBuffer_(buf)
        kf.setOffset_(0)
        kfs.append(kf)
    return kfs


def _build_primitive_geom_desc(Metal, dev, g: dict[str, Any], keep: list[Any], *, prim_motion: bool, kf_count: int):
    gtype = g.get("geom_type", "triangle")
    if gtype in ("triangle", "motion_triangle"):
        tri_count = int(g["triangle_count"])
        vraw = base64.b64decode(g.get("vertex_b64", ""))
        vbuf = _new_shared_buf(Metal, dev, vraw)
        keep.append(vbuf)
        if prim_motion:
            gd = Metal.MTLAccelerationStructureMotionTriangleGeometryDescriptor.descriptor()
            gd.setVertexBuffers_(_make_motion_kfs(Metal, vbuf, kf_count))
        else:
            gd = Metal.MTLAccelerationStructureTriangleGeometryDescriptor.descriptor()
            gd.setVertexBuffer_(vbuf)
            gd.setVertexBufferOffset_(0)
        gd.setVertexStride_(int(g["vertex_stride"]))
        if hasattr(gd, "setVertexFormat_"):
            gd.setVertexFormat_(int(g["vertex_format"]))
        gd.setTriangleCount_(tri_count)
        gd.setOpaque_(bool(g.get("opaque", True)))
        if _is_indexed_triangle(g) and tri_count > 0 and not g.get("index_b64"):
            raise ValueError("indexed triangle geometry missing index_b64")
        if g.get("index_b64"):
            iraw = base64.b64decode(g["index_b64"])
            ibuf = _new_shared_buf(Metal, dev, iraw)
            keep.append(ibuf)
            gd.setIndexBuffer_(ibuf)
            gd.setIndexBufferOffset_(0)
            gd.setIndexType_(int(g.get("index_type", MTL_INDEX_UINT32)))
        if g.get("transform_b64") and hasattr(gd, "setTransformationMatrixBuffer_"):
            xraw = base64.b64decode(g["transform_b64"])
            xbuf = _new_shared_buf(Metal, dev, xraw)
            keep.append(xbuf)
            gd.setTransformationMatrixBuffer_(xbuf)
            gd.setTransformationMatrixBufferOffset_(0)
            if int(g.get("transform_layout", 0)) != 0 and hasattr(gd, "setTransformationMatrixLayout_"):
                gd.setTransformationMatrixLayout_(int(g["transform_layout"]))
        return gd

    if gtype in ("bounding_box", "motion_bounding_box"):
        bb_count = int(g["bounding_box_count"])
        braw = base64.b64decode(g.get("bounding_box_b64", ""))
        bbuf = _new_shared_buf(Metal, dev, braw)
        keep.append(bbuf)
        if prim_motion:
            gd = Metal.MTLAccelerationStructureMotionBoundingBoxGeometryDescriptor.descriptor()
            gd.setBoundingBoxBuffers_(_make_motion_kfs(Metal, bbuf, kf_count))
        else:
            gd = Metal.MTLAccelerationStructureBoundingBoxGeometryDescriptor.descriptor()
            gd.setBoundingBoxBuffer_(bbuf)
            gd.setBoundingBoxBufferOffset_(0)
        gd.setBoundingBoxStride_(int(g.get("bounding_box_stride", 24)))
        gd.setBoundingBoxCount_(bb_count)
        gd.setOpaque_(bool(g.get("opaque", True)))
        return gd

    if gtype in ("curve", "motion_curve"):
        cpbuf = _new_shared_buf(Metal, dev, base64.b64decode(g.get("control_point_b64", "")))
        rbuf = _new_shared_buf(Metal, dev, base64.b64decode(g.get("radius_b64", "")))
        ibuf = _new_shared_buf(Metal, dev, base64.b64decode(g.get("index_b64", "")))
        keep.extend([cpbuf, rbuf, ibuf])
        if prim_motion:
            gd = Metal.MTLAccelerationStructureMotionCurveGeometryDescriptor.descriptor()
            gd.setControlPointBuffers_(_make_motion_kfs(Metal, cpbuf, kf_count))
            gd.setRadiusBuffers_(_make_motion_kfs(Metal, rbuf, kf_count))
        else:
            gd = Metal.MTLAccelerationStructureCurveGeometryDescriptor.descriptor()
            gd.setControlPointBuffer_(cpbuf)
            gd.setControlPointBufferOffset_(0)
            gd.setRadiusBuffer_(rbuf)
            gd.setRadiusBufferOffset_(0)
        cp_fmt = int(g.get("control_point_format", MTL_ATTR_FLOAT3))
        if cp_fmt not in _FMT_SPEC:
            raise ValueError(f"unsupported curve control_point_format {cp_fmt}")
        cp_dt, cp_comps = _FMT_SPEC[cp_fmt]
        rad_fmt = int(g.get("radius_format", MTL_ATTR_FLOAT))
        if rad_fmt not in _RAD_FMT_SPEC:
            raise ValueError(f"unsupported curve radius_format {rad_fmt}")
        rad_dt = _RAD_FMT_SPEC[rad_fmt]
        raw_cp_stride = g.get("control_point_stride")
        cp_stride = cp_dt.itemsize * cp_comps if raw_cp_stride is None else int(raw_cp_stride)
        raw_rad_stride = g.get("radius_stride")
        rad_stride = rad_dt.itemsize if raw_rad_stride is None else int(raw_rad_stride)
        gd.setControlPointCount_(int(g.get("control_point_count", 0)))
        gd.setControlPointStride_(cp_stride)
        gd.setControlPointFormat_(cp_fmt)
        gd.setRadiusFormat_(rad_fmt)
        gd.setRadiusStride_(rad_stride)
        gd.setIndexBuffer_(ibuf)
        gd.setIndexBufferOffset_(0)
        gd.setIndexType_(int(g.get("index_type", MTL_INDEX_UINT32)))
        gd.setSegmentCount_(int(g.get("segment_count", 0)))
        gd.setSegmentControlPointCount_(int(g.get("segment_control_point_count", 2)))
        gd.setCurveType_(int(g.get("curve_type", 0)))
        gd.setCurveBasis_(int(g.get("curve_basis", 0)))
        gd.setCurveEndCaps_(int(g.get("curve_end_caps", 0)))
        gd.setOpaque_(bool(g.get("opaque", True)))
        return gd

    raise RuntimeError(f"unsupported geometry type {gtype!r}")


def _build_one_accel(Metal, dev, queue, desc: dict[str, Any], keep: list[Any], child_blases: list[Any]):
    """Build one hardware MTLAccelerationStructure (BLAS or TLAS) on `dev`."""
    kind = desc["kind"]
    if kind == "primitive":
        prim_motion = _desc_has_motion(desc)
        kf_count = max(2, int(desc.get("motion_keyframe_count", 2))) if prim_motion else 1
        gdescs = [
            _build_primitive_geom_desc(Metal, dev, g, keep, prim_motion=prim_motion, kf_count=kf_count)
            for g in desc["geometries"]
        ]
        ad = Metal.MTLPrimitiveAccelerationStructureDescriptor.descriptor()
        ad.setGeometryDescriptors_(gdescs)
        if prim_motion and hasattr(ad, "setMotionKeyframeCount_"):
            ad.setMotionKeyframeCount_(kf_count)
            ad.setMotionStartTime_(float(desc.get("motion_start_time", 0.0)))
            ad.setMotionEndTime_(float(desc.get("motion_end_time", 1.0)))
            ad.setMotionStartBorderMode_(int(desc.get("motion_start_border_mode", 0)))
            ad.setMotionEndBorderMode_(int(desc.get("motion_end_border_mode", 0)))
    elif kind == "instance":
        built_blases = []
        for bdesc in desc["blases"]:
            b = _build_one_accel(Metal, dev, queue, bdesc, keep, child_blases)
            built_blases.append(b)
            child_blases.append(b)
        itype = int(desc.get("instance_type", MTL_INSTANCE_TYPE_DEFAULT))
        def_stride = {
            MTL_INSTANCE_TYPE_DEFAULT: 64,
            MTL_INSTANCE_TYPE_USER_ID: 68,
            MTL_INSTANCE_TYPE_MOTION: 44,
        }.get(itype, 64)
        iraw = base64.b64decode(desc.get("instances_b64", ""))
        ibuf = _new_shared_buf(Metal, dev, iraw)
        keep.append(ibuf)
        ad = Metal.MTLInstanceAccelerationStructureDescriptor.descriptor()
        ad.setInstancedAccelerationStructures_(built_blases)
        ad.setInstanceCount_(int(desc["instance_count"]))
        ad.setInstanceDescriptorBuffer_(ibuf)
        ad.setInstanceDescriptorBufferOffset_(0)
        if hasattr(ad, "setInstanceDescriptorType_"):
            ad.setInstanceDescriptorType_(itype)
        if hasattr(ad, "setInstanceDescriptorStride_"):
            ad.setInstanceDescriptorStride_(int(desc.get("instance_stride", def_stride)))
        if int(desc.get("matrix_layout", 0)) != 0 and hasattr(ad, "setInstanceTransformationMatrixLayout_"):
            ad.setInstanceTransformationMatrixLayout_(int(desc["matrix_layout"]))
        if itype == MTL_INSTANCE_TYPE_MOTION:
            mt_raw = base64.b64decode(desc.get("motion_transforms_b64", ""))
            mtbuf = _new_shared_buf(Metal, dev, mt_raw)
            keep.append(mtbuf)
            ad.setMotionTransformBuffer_(mtbuf)
            ad.setMotionTransformBufferOffset_(0)
            ad.setMotionTransformCount_(int(desc.get("motion_transform_count", 0)))
            if hasattr(ad, "setMotionTransformType_"):
                ad.setMotionTransformType_(int(desc.get("motion_transform_type", MTL_TRANSFORM_PACKED_FLOAT4X3)))
            if hasattr(ad, "setMotionTransformStride_") and desc.get("motion_transform_stride"):
                ad.setMotionTransformStride_(int(desc["motion_transform_stride"]))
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


def build_metal_accel_structures(
    Metal, dev, queue, d: Dispatch
) -> tuple[str | None, list[tuple[int, Any]], list[Any], list[Any]]:
    """Build every recorded MTLAccelerationStructure of `d` on `dev`.
    Returns `(error_or_none, [(buffer_index, accel), ...], child_blases, keep_alive_objects)`."""
    accels = (d.extra or {}).get("acceleration_structures") or ()
    if not accels:
        return None, [], [], []
    if not dev.supportsRaytracing():
        return "Metal device does not support raytracing", [], [], []
    bound: list[tuple[int, Any]] = []
    keep: list[Any] = []
    child_blases: list[Any] = []
    try:
        for entry in accels:
            idx = int(entry["index"])
            accel = _build_one_accel(Metal, dev, queue, entry["descriptor"], keep, child_blases)
            bound.append((idx, accel))
    except Exception as exc:
        return f"acceleration structure replay setup failed: {exc}", [], [], keep
    return None, bound, child_blases, keep


def bind_metal_accel_structures(Metal, dev, queue, enc, d: Dispatch) -> tuple[str | None, list[Any]]:
    """Build and bind every recorded MTLAccelerationStructure of `d` onto compute encoder `enc`.
    Returns `(error_or_none, keep_alive_objects)`."""
    err, bound, child_blases, keep = build_metal_accel_structures(Metal, dev, queue, d)
    if err is not None:
        return err, keep
    for idx, accel in bound:
        enc.setAccelerationStructure_atBufferIndex_(accel, idx)
    for blas in child_blases:
        enc.useResource_usage_(blas, Metal.MTLResourceUsageRead)
    return None, keep


# --------------------------------------------------------------------------- hit-guided ray fuzzing

_BUF_PARAM_RE = re.compile(
    r"(?P<decl>[^,()\n]+?)\s*\[\[\s*buffer\s*\(\s*(?P<idx>\d+)\s*\)\s*\]\]"
)


def _source_buffer_hints(d: Dispatch) -> dict[int, dict[str, Any]]:
    """Best-effort parse of `[[buffer(N)]]` kernel parameters from `d.source` (const-ness, name, type)."""
    src = d.source or ""
    if not src:
        return {}
    # Narrow to the kernel signature if we can locate `kernel void <name>(`
    kpat = re.search(rf"\bkernel\s+void\s+{re.escape(d.kernel)}\s*\((.*?)\)", src, re.DOTALL)
    sig = kpat.group(1) if kpat else src
    hints: dict[int, dict[str, Any]] = {}
    for m in _BUF_PARAM_RE.finditer(sig):
        idx = int(m.group("idx"))
        decl = " ".join(m.group("decl").split())
        low = decl.lower()
        is_const = ("const " in low) or ("constant " in low) or (" const*" in low) or (" const *" in low)
        tokens = re.findall(r"[A-Za-z_][A-Za-z0-9_]*", decl)
        name = tokens[-1].lower() if tokens else ""
        hints[idx] = {"decl": decl, "is_const": is_const, "name": name}
    return hints


def _dispatch_threads(d: Dispatch) -> int:
    gx, gy, gz = (max(1, int(x)) for x in d.grid)
    if d.dispatch_kind == "threadgroups":
        tx, ty, tz = (max(1, int(x)) for x in d.threads_per_threadgroup)
        return gx * gy * gz * tx * ty * tz
    return gx * gy * gz


def _infer_buffer_layout(length: int, n_threads: int, raw: bytes | None, hint: dict[str, Any] | None) -> str | None:
    """Infer a single buffer's ray layout: 'ray_f4_f4' (32B), 'ray_f3_f3' (24B),
    'origin_f4' (16B), or 'origin_f3' (12B)."""
    decl = (hint or {}).get("decl", "").lower()
    name = (hint or {}).get("name", "").lower()

    # Exact per-thread byte matches first
    if n_threads > 0:
        if length == n_threads * 32:
            return "ray_f4_f4"
        if length == n_threads * 24:
            return "ray_f3_f3"
        if length == n_threads * 16:
            return "origin_f4"
        if length == n_threads * 12:
            return "origin_f3"

    # Explicit type/name hints when buffer length is a clean multiple
    if ("ray" in name or "ray" in decl) and length >= 32 and length % 32 == 0:
        return "ray_f4_f4"
    if ("ray" in name or "ray" in decl) and length >= 24 and length % 24 == 0:
        return "ray_f3_f3"
    if ("float4" in decl or "float3*" in decl or "float3 *" in decl) and length >= 16 and length % 16 == 0:
        return "origin_f4"
    if "packed_float3" in decl and length >= 12 and length % 12 == 0:
        return "origin_f3"

    # Fallback: check finite float32 stride patterns in recorded bytes
    if raw and len(raw) >= 12 and len(raw) % 4 == 0:
        arr = np.frombuffer(raw[: min(len(raw), 1024)], dtype="<f4")
        if np.all(np.isfinite(arr)):
            if length >= 32 and length % 32 == 0 and len(arr) >= 8:
                n8 = len(arr) // 8
                if n8 > 0:
                    dirs = arr[: n8 * 8].reshape(n8, 8)[:, 4:7]
                    norms = np.linalg.norm(dirs, axis=1)
                    if np.any((norms > 1e-4) & (norms < 1e4)):
                        return "ray_f4_f4"
            if length >= 24 and length % 24 == 0 and len(arr) >= 6:
                n6 = len(arr) // 6
                if n6 > 0:
                    dirs = arr[: n6 * 6].reshape(n6, 6)[:, 3:6]
                    norms = np.linalg.norm(dirs, axis=1)
                    if np.any((norms > 1e-4) & (norms < 1e4)):
                        return "ray_f3_f3"
            if length >= 16 and length % 16 == 0:
                return "origin_f4"
            if length >= 12 and length % 12 == 0:
                return "origin_f3"
    return None


def detect_ray_buffers(d: Dispatch, *, ray_buffers: Any = None) -> list[dict[str, Any]]:
    """Detect likely ray-input buffers on `d`, or normalize an explicit `ray_buffers` spec.

    Explicit `ray_buffers` forms accepted:
      - int or list[int]: buffer index(es) with auto-inferred layout
      - dict or list[dict]: `{"index": idx, "layout": "ray_f4_f4"|"ray_f3_f3"|"origin_f4"|"origin_f3"}`
        or paired `{"origin_index": i, "direction_index": j, "layout": "f4"|"f3"}`
    """
    n_threads = _dispatch_threads(d)
    hints = _source_buffer_hints(d)

    if ray_buffers is not None:
        items = [ray_buffers] if isinstance(ray_buffers, (int, dict)) else list(ray_buffers)
        out: list[dict[str, Any]] = []
        for item in items:
            if isinstance(item, int):
                b = d.buffer(item)
                if b is None:
                    continue
                layout = _infer_buffer_layout(b.length, n_threads, b.data, hints.get(item)) or "ray_f4_f4"
                out.append({"index": item, "layout": layout})
            elif isinstance(item, dict):
                if "origin_index" in item and "direction_index" in item:
                    oi, di = int(item["origin_index"]), int(item["direction_index"])
                    bo, bd = d.buffer(oi), d.buffer(di)
                    if bo is None or bd is None:
                        continue
                    lay = str(item.get("layout", "f4" if bo.length % 16 == 0 else "f3"))
                    out.append({"origin_index": oi, "direction_index": di, "layout": lay})
                elif "index" in item:
                    idx = int(item["index"])
                    b = d.buffer(idx)
                    if b is None:
                        continue
                    lay = str(
                        item.get("layout")
                        or _infer_buffer_layout(b.length, n_threads, b.data, hints.get(idx))
                        or "ray_f4_f4"
                    )
                    out.append({"index": idx, "layout": lay})
        return out

    ex = d.extra or {}
    skip_idx = {int(a["index"]) for a in (ex.get("acceleration_structures") or ()) if isinstance(a, dict) and "index" in a}
    skip_idx |= {int(t["index"]) for t in (ex.get("textures") or ()) if isinstance(t, dict) and "index" in t}

    scored: list[tuple[int, dict[str, Any]]] = []
    origin_like: list[tuple[int, str, str]] = []  # (index, layout 'f4'|'f3', name)

    for b in sorted(d.buffers, key=lambda x: x.index):
        if b.index in skip_idx or b.length < 12:
            continue
        hint = hints.get(b.index)
        layout = _infer_buffer_layout(b.length, n_threads, b.data, hint)
        if layout is None:
            continue
        is_const = bool(hint and hint["is_const"])
        name = (hint or {}).get("name", "")
        decl = (hint or {}).get("decl", "").lower()
        # Score higher for const buffers, ray-named buffers, and full origin+dir layouts
        score = 0
        if is_const:
            score += 40
        elif hints and b.index in hints:
            # Non-const buffer when signature is known -> likely output, deprioritize strongly
            score -= 30
        if any(tok in name or tok in decl for tok in ("ray", "orig", "dir")):
            score += 20
        if layout in ("ray_f4_f4", "ray_f3_f3"):
            score += 15
        if n_threads > 0 and b.length in (n_threads * 32, n_threads * 24, n_threads * 16, n_threads * 12):
            score += 10
        if score >= 0:
            scored.append((score, {"index": b.index, "layout": layout}))
            if layout in ("origin_f4", "origin_f3") and (is_const or not hints):
                origin_like.append((b.index, "f4" if layout == "origin_f4" else "f3", name))

    # Pair separate origin + direction buffers if two matching const float3/float4 buffers exist
    if len(origin_like) >= 2:
        for i in range(len(origin_like)):
            for j in range(len(origin_like)):
                if i == j:
                    continue
                oi, ol, oname = origin_like[i]
                di, dl, dname = origin_like[j]
                if ol != dl:
                    continue
                if d.buffer(oi).length != d.buffer(di).length:
                    continue
                if ("orig" in oname and "dir" in dname) or (not oname and not dname and oi < di):
                    scored.append((90, {"origin_index": oi, "direction_index": di, "layout": ol}))

    scored.sort(key=lambda x: -x[0])
    # Deduplicate specs while preserving priority
    seen: set[tuple] = set()
    specs: list[dict[str, Any]] = []
    for _sc, sp in scored:
        key = tuple(sorted(sp.items()))
        if key not in seen:
            seen.add(key)
            specs.append(sp)
    return specs


def _pack_ray_f4_f4(rays: list[Ray], byte_len: int) -> bytes:
    n = byte_len // 32
    buf = bytearray(byte_len)
    for i in range(n):
        r = rays[i % len(rays)]
        struct.pack_into(
            "<8f", buf, i * 32,
            float(r.origin[0]), float(r.origin[1]), float(r.origin[2]), float(r.min_distance),
            float(r.direction[0]), float(r.direction[1]), float(r.direction[2]), float(r.max_distance),
        )
    return bytes(buf)


def _pack_ray_f3_f3(rays: list[Ray], byte_len: int) -> bytes:
    n = byte_len // 24
    buf = bytearray(byte_len)
    for i in range(n):
        r = rays[i % len(rays)]
        struct.pack_into(
            "<6f", buf, i * 24,
            float(r.origin[0]), float(r.origin[1]), float(r.origin[2]),
            float(r.direction[0]), float(r.direction[1]), float(r.direction[2]),
        )
    return bytes(buf)


def _pack_vec_array(vecs: list[np.ndarray], byte_len: int, stride: int) -> bytes:
    n = byte_len // stride
    buf = bytearray(byte_len)
    fmt = "<4f" if stride >= 16 else "<3f"
    for i in range(n):
        v = vecs[i % len(vecs)]
        if stride >= 16:
            struct.pack_into(fmt, buf, i * stride, float(v[0]), float(v[1]), float(v[2]), 0.0)
        else:
            struct.pack_into(fmt, buf, i * stride, float(v[0]), float(v[1]), float(v[2]))
    return bytes(buf)


def synthesize_hit_ray_inputs(
    d: Dispatch,
    *,
    ray_buffers: Any = None,
    max_rays: int = 16,
    max_variants: int = 4,
) -> list[dict[str, Any]]:
    """Synthesize concrete hit-guided ray buffer mutations for `d` against its captured
    acceleration structures (pure Python; does not invoke the GPU)."""
    accels = (d.extra or {}).get("acceleration_structures") or ()
    if not accels:
        return []

    hit_pairs: list[tuple[Ray, Hit]] = []
    targets: list[tuple[np.ndarray, np.ndarray, float]] = []
    for entry in accels:
        if not isinstance(entry, dict):
            continue
        desc = entry.get("descriptor")
        if not _desc_replayable(desc):
            continue
        try:
            hit_pairs.extend(generate_hitting_rays(desc, max_rays=max_rays))
            targets.extend(_scene_targets(desc, max_rays=max_rays))
        except Exception:  # noqa: BLE001
            continue
    if not hit_pairs:
        return []

    specs = detect_ray_buffers(d, ray_buffers=ray_buffers)
    if not specs:
        return []

    rays = [r for r, _ in hit_pairs]
    variants: list[dict[str, Any]] = []

    for sp in specs:
        if len(variants) >= max_variants:
            break
        if "origin_index" in sp:
            oi, di = int(sp["origin_index"]), int(sp["direction_index"])
            bo, bd = d.buffer(oi), d.buffer(di)
            if bo is None or bd is None:
                continue
            stride = 16 if sp["layout"] == "f4" else 12
            ob = _pack_vec_array([r.origin for r in rays], bo.length, stride)
            db = _pack_vec_array([r.direction for r in rays], bd.length, stride)
            variants.append({
                "inputs": {oi: ob, di: db},
                "layout": f"split_{sp['layout']}",
                "buffers": [oi, di],
                "rays": hit_pairs,
                "summary": f"synthetic hitting rays (layout=split_{sp['layout']}, buffers=[{oi}, {di}], n={len(rays)})",
            })
            continue

        idx = int(sp["index"])
        b = d.buffer(idx)
        if b is None:
            continue
        layout = sp["layout"]
        if layout == "ray_f4_f4" and b.length >= 32:
            variants.append({
                "inputs": {idx: _pack_ray_f4_f4(rays, b.length)},
                "layout": layout,
                "buffers": [idx],
                "rays": hit_pairs,
                "summary": f"synthetic hitting rays (layout={layout}, buffer={idx}, n={len(rays)})",
            })
        elif layout == "ray_f3_f3" and b.length >= 24:
            variants.append({
                "inputs": {idx: _pack_ray_f3_f3(rays, b.length)},
                "layout": layout,
                "buffers": [idx],
                "rays": hit_pairs,
                "summary": f"synthetic hitting rays (layout={layout}, buffer={idx}, n={len(rays)})",
            })
        elif layout in ("origin_f4", "origin_f3"):
            stride = 16 if layout == "origin_f4" else 12
            if b.length < stride:
                continue
            # Origin-only shaders hardcode ray direction (commonly +Z or -Z), so try both
            # front-side (center + normal*standoff) and back-side (center - normal*standoff).
            front_origins = [r.origin for r in rays]
            back_origins = [(c - n * s).astype(np.float32) for c, n, s in targets] or front_origins
            for side_name, origins in (("front", front_origins), ("back", back_origins)):
                if len(variants) >= max_variants:
                    break
                variants.append({
                    "inputs": {idx: _pack_vec_array(origins, b.length, stride)},
                    "layout": f"{layout}_{side_name}",
                    "buffers": [idx],
                    "rays": hit_pairs,
                    "summary": f"synthetic hitting origins ({side_name}, layout={layout}, buffer={idx}, n={len(origins)})",
                })
    return variants[:max_variants]


def fuzz_ray_buffers(
    d: Dispatch,
    *,
    inputs: dict | None = None,
    ray_buffers: Any = None,
    max_rays: int = 16,
    max_variants: int = 4,
    timeout_s: float = 60.0,
    code=None,
    isolate: bool = True,
    stop_on_first: bool = True,
) -> list[Finding]:
    """Hit-guided Stage A ray fuzzer: synthesizes guaranteed-hit ray buffer inputs against
    captured BLAS/TLAS geometry and replays them under Metal shader validation.

    CRITICAL ZERO-FP INVARIANT:
      Synthetic/mutated ray inputs are NOT exact recorded inputs. Every finding produced here
      is strictly `SUSPECT` (never `CONFIRMED` or `DEFINITE`) with evidence recording the
      synthetic hit-ray mutation that triggered Metal shader validation.
    """
    if not is_replayable(d):
        return []
    variants = synthesize_hit_ray_inputs(
        d, ray_buffers=ray_buffers, max_rays=max_rays, max_variants=max_variants
    )
    if not variants:
        return []

    from airlean.gpu.check import replay_view, validation_findings
    from airlean.gpu.runner import run_on_gpu

    rd = replay_view(d)[0]
    base_inputs = dict(inputs or {})
    findings: list[Finding] = []
    seen_keys: set[tuple[str, str, str]] = set()

    for var in variants:
        merged = {**base_inputs, **var["inputs"]}
        val = run_on_gpu(
            rd,
            code=code,
            inputs=merged,
            timeout_s=timeout_s,
            validation=True,
            isolate=isolate,
            outputs=False,
        )
        if val.status != "validation":
            continue
        # Always pass exact=False so Lean's Verdict.validationTier keeps findings SUSPECT,
        # and also enforce tier=SUSPECT explicitly as defense-in-depth.
        vfinds = validation_findings(d, val, exact=False, plain_status="ok")
        sample_ray, sample_hit = var["rays"][0]
        ray_evidence = {
            "origin": [round(float(x), 6) for x in sample_ray.origin],
            "direction": [round(float(x), 6) for x in sample_ray.direction],
            "expected_hit_distance": round(float(sample_hit.distance), 6),
            "expected_primitive_id": int(sample_hit.primitive_id),
            "expected_instance_id": int(sample_hit.instance_id),
            "expected_user_id": int(sample_hit.user_id),
        }
        got_new = False
        for f in vfinds:
            f.tier = SUSPECT  # Zero-FP invariant: synthetic inputs can NEVER be CONFIRMED/DEFINITE
            f.message = (
                f"[rt-hit-fuzz] {f.message} "
                f"(triggered by {var['summary']}; synthetic input — not recorded launch)"
            )
            f.details = dict(
                f.details or {},
                source="rt-hit-fuzz",
                inputs_exact=False,
                synthetic_rays=True,
                fuzz_layout=var["layout"],
                fuzz_buffers=list(var["buffers"]),
                fuzz_ray_sample=ray_evidence,
            )
            dedup_key = (f.kind, f.address, f.src)
            if dedup_key not in seen_keys:
                seen_keys.add(dedup_key)
                findings.append(f)
                got_new = True
        if got_new and stop_on_first:
            break
    return findings
