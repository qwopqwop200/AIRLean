"""Positive and negative coverage test for every rule id in Verdict/RuleIds.lean.

Dynamically queries Lean's `verdictcheck` `tables` (`rule_ids`) and asserts that every rule id
has a positive case (triggers that exact rule id through the Lean decider) and a negative case
(does not trigger that rule id), with 0 uncovered rule ids.
"""
from __future__ import annotations

import struct
from pathlib import Path

import pytest
from rule_ids import rule_ids
from test_lean_tensor_replay import EXTRA as TENSOR_EXTRA
from test_lean_tensor_replay import _body as tensor_body
from test_sem_ir import STORE, mod

from airlean.dispatch import CONFIRMED, DEFINITE, SUSPECT, BufferBinding, Dispatch, Finding
from airlean.engine import findings
from airlean.hazard import apicheck
from airlean.lean import exe as leanexe
from airlean.lean import stageb as leanstageb
from airlean.lean import verdict

pytestmark = pytest.mark.lean


def hazard_ask(req: dict) -> dict:
    return leanexe.ask_json("hazardcheck", "rule-id coverage", [req])[0]


def _write_ll(tmp_path: Path, name: str, ll: str) -> str:
    p = tmp_path / f"{name}.ll"
    p.write_text(ll)
    return str(p)


def _run_lean(tmp_path: Path, name: str, body: str, extra: str = "", *,
              grid=(4, 1, 1), tpt=(4, 1, 1), dispatch_kind: str = "threads",
              buffers=None, resources=None, tgmem=None) -> set[str]:
    ll = _write_ll(tmp_path, name, mod(body, extra).text)
    if buffers is None:
        buffers = [
            BufferBinding(0, 16, buffer_id="0x10", alloc_length=16,
                          data=bytes(16), data_valid=True),
            BufferBinding(1, 16, buffer_id="0x20", alloc_length=16,
                          data=struct.pack("<4i", 0, 1, 2, 3), data_valid=True),
        ]
    d = Dispatch(
        kernel="k",
        dispatch_kind=dispatch_kind,
        grid=grid,
        threads_per_threadgroup=tpt,
        buffers=buffers,
        resources=resources or [],
        threadgroup_memory=tgmem or {},
    )
    res = leanstageb.run_dispatch(ll, d)
    assert not (res.unsupported or "").startswith(leanstageb.NOT_TAKEN), res.unsupported
    return {f.details.get("rule") for f in res.findings if (f.details or {}).get("rule")}


# --------------------------------------------------------------------------- Stage B rules

def _case_out_of_bounds(tmp_path: Path, positive: bool) -> bool:
    idx = "  %i = add i32 %gid, 4\n" if positive else "  %i = and i32 %gid, 3\n"
    body = (idx +
            "  %p = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %i\n"
            "  store i32 1, i32 addrspace(1)* %p, align 4\n  ret void")
    return "out-of-bounds" in _run_lean(tmp_path, f"oob_{positive}", body)


def _case_null_access(tmp_path: Path, positive: bool) -> bool:
    if positive:
        body = ("  store i32 1, i32 addrspace(1)* null, align 4\n  ret void")
    else:
        body = ("  %p = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %gid\n"
                "  store i32 1, i32 addrspace(1)* %p, align 4\n  ret void")
    return "null-access" in _run_lean(tmp_path, f"null_{positive}", body)


def _case_gep_roundtrip(tmp_path: Path, positive: bool) -> bool:
    if positive:
        body = ("  %i = add i32 %gid, 100\n"
                "  %p = getelementptr inbounds i32, i32 addrspace(1)* %in, i32 %i\n"
                "  %j = sub i32 0, %i\n"
                "  %q = getelementptr inbounds i32, i32 addrspace(1)* %p, i32 %j\n"
                "  %v = load i32, i32 addrspace(1)* %q, align 4\n" + STORE)
    else:
        body = ("  %q = getelementptr inbounds i32, i32 addrspace(1)* %in, i32 %gid\n"
                "  %v = load i32, i32 addrspace(1)* %q, align 4\n" + STORE)
    return "gep-roundtrip" in _run_lean(tmp_path, f"geprt_{positive}", body)


def _case_dead_object(tmp_path: Path, positive: bool) -> bool:
    extra = ("\ndeclare void @llvm.lifetime.start.p0i8(i64, i8*)\n"
             "declare void @llvm.lifetime.end.p0i8(i64, i8*)\n")
    if positive:
        body = ("  %a = alloca i32, align 4\n"
                "  %b = bitcast i32* %a to i8*\n"
                "  call void @llvm.lifetime.start.p0i8(i64 4, i8* %b)\n"
                "  store i32 7, i32* %a, align 4\n"
                "  call void @llvm.lifetime.end.p0i8(i64 4, i8* %b)\n"
                "  %v = load i32, i32* %a, align 4\n" + STORE)
    else:
        body = ("  %a = alloca i32, align 4\n"
                "  %b = bitcast i32* %a to i8*\n"
                "  call void @llvm.lifetime.start.p0i8(i64 4, i8* %b)\n"
                "  store i32 7, i32* %a, align 4\n"
                "  %v = load i32, i32* %a, align 4\n"
                "  call void @llvm.lifetime.end.p0i8(i64 4, i8* %b)\n" + STORE)
    return "dead-object" in _run_lean(tmp_path, f"dead_{positive}", body, extra)


def _case_constant_write(tmp_path: Path, positive: bool) -> bool:
    extra = "\n@c = internal addrspace(2) constant [4 x i32] [i32 1, i32 2, i32 3, i32 4], align 4\n"
    if positive:
        body = ("  %p = getelementptr inbounds [4 x i32], [4 x i32] addrspace(2)* @c, i32 0, i32 %gid\n"
                "  store i32 9, i32 addrspace(2)* %p, align 4\n  ret void")
    else:
        body = ("  %p = getelementptr inbounds [4 x i32], [4 x i32] addrspace(2)* @c, i32 0, i32 %gid\n"
                "  %v = load i32, i32 addrspace(2)* %p, align 4\n" + STORE)
    return "constant-write" in _run_lean(tmp_path, f"constw_{positive}", body, extra)


def _case_misaligned(tmp_path: Path, positive: bool) -> bool:
    off = "1" if positive else "0"
    body = (f"  %p = getelementptr inbounds i32, i32 addrspace(1)* %in, i32 {off}\n"
            "  %v = load i32, i32 addrspace(1)* %p, align 16\n" + STORE)
    return "misaligned" in _run_lean(tmp_path, f"mis_{positive}", body)


def _case_race_threadgroup(tmp_path: Path, positive: bool) -> bool:
    extra = "\n@tg = internal addrspace(3) global [4 x i32] undef, align 4\n"
    if not positive:
        extra += "declare void @air.wg.barrier(i32, i32)\n"
    bar = "" if positive else "  call void @air.wg.barrier(i32 2, i32 1)\n"
    body = ("  %p0 = getelementptr inbounds [4 x i32], [4 x i32] addrspace(3)* @tg, i32 0, i32 0\n"
            "  %c = icmp eq i32 %gid, 0\n"
            "  br i1 %c, label %w, label %r\n"
            "w:\n"
            "  store i32 42, i32 addrspace(3)* %p0, align 4\n"
            "  br label %m\n"
            "r:\n"
            "  br label %m\n"
            "m:\n" + bar +
            "  %v = load i32, i32 addrspace(3)* %p0, align 4\n" + STORE)
    # Use 64 threads (2 SIMD groups) so lanes are in different SIMD groups.
    bufs = [
        BufferBinding(0, 256, buffer_id="0x10", alloc_length=256, data=bytes(256), data_valid=True),
        BufferBinding(1, 256, buffer_id="0x20", alloc_length=256, data=bytes(256), data_valid=True),
    ]
    return "race-threadgroup" in _run_lean(
        tmp_path, f"racetg_{positive}", body, extra, grid=(64, 1, 1), tpt=(64, 1, 1), buffers=bufs
    )


def _case_race_device(tmp_path: Path, positive: bool) -> bool:
    idx = "0" if positive else "%gid"
    body = (f"  %p = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 {idx}\n"
            "  store i32 %gid, i32 addrspace(1)* %p, align 4\n  ret void")
    bufs = [
        BufferBinding(0, 256, buffer_id="0x10", alloc_length=256, data=bytes(256), data_valid=True),
        BufferBinding(1, 256, buffer_id="0x20", alloc_length=256, data=bytes(256), data_valid=True),
    ]
    return "race-device" in _run_lean(
        tmp_path, f"racedev_{positive}", body, grid=(64, 1, 1), tpt=(32, 1, 1), buffers=bufs
    )


def _case_race_relaxed_flag(tmp_path: Path, positive: bool) -> bool:
    extra = (
        "\ndeclare void @air.atomic.global.store.i32(i32 addrspace(1)*, i32, i32, i32, i32, i1)\n"
        "declare i32 @air.atomic.global.load.i32(i32 addrspace(1)*, i32, i32, i32, i1)\n"
    )
    rel = "call void @air.atomic.global.store.i32(i32 addrspace(1)* %f, i32 1, i32 0, i32 2, i32 0, i1 false)" if positive else \
          "call void @air.atomic.global.store.i32(i32 addrspace(1)* %f, i32 1, i32 3, i32 2, i32 1, i1 false)"
    acq = "%v = call i32 @air.atomic.global.load.i32(i32 addrspace(1)* %f, i32 0, i32 2, i32 0, i1 false)" if positive else \
          "%v = call i32 @air.atomic.global.load.i32(i32 addrspace(1)* %f, i32 2, i32 2, i32 1, i1 false)"
    body = (
        "  %f = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 0\n"
        "  %d = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 1\n"
        "  %c0 = icmp eq i32 %gid, 0\n"
        "  br i1 %c0, label %w, label %r0\n"
        "w:\n"
        "  store i32 5, i32 addrspace(1)* %d, align 4\n"
        f"  {rel}\n"
        "  br label %e\n"
        "r0:\n"
        "  %c1 = icmp eq i32 %gid, 32\n"
        "  br i1 %c1, label %r, label %e\n"
        "r:\n"
        f"  {acq}\n"
        "  %ok = icmp eq i32 %v, 1\n"
        "  br i1 %ok, label %rd, label %e\n"
        "rd:\n"
        "  %x = load i32, i32 addrspace(1)* %d, align 4\n"
        "  %o = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 2\n"
        "  store i32 %x, i32 addrspace(1)* %o, align 4\n"
        "  br label %e\n"
        "e:\n"
        "  ret void"
    )
    bufs = [
        BufferBinding(0, 256, buffer_id="0x10", alloc_length=256, data=bytes(256), data_valid=True),
        BufferBinding(1, 256, buffer_id="0x20", alloc_length=256, data=bytes(256), data_valid=True),
    ]
    return "race-relaxed-flag" in _run_lean(
        tmp_path, f"racerelax_{positive}", body, extra, grid=(64, 1, 1), tpt=(32, 1, 1), buffers=bufs
    )


def _case_race_texture(tmp_path: Path, positive: bool) -> bool:
    from airlean.air import compile as air_compile
    from airlean.lean import stageb as leanstageb
    barrier = "    tex.fence();\n    threadgroup_barrier(mem_flags::mem_texture);\n" if not positive else ""
    src = (
        "#include <metal_stdlib>\nusing namespace metal;\n"
        f"kernel void texrace_{positive}("
        "texture2d<float, access::read_write> tex [[texture(0)]], "
        "device float *out [[buffer(0)]], uint tid [[thread_position_in_threadgroup]]) {\n"
        "    tex.write(float4(float(tid), 0, 0, 1), uint2(tid, 0));\n"
        + barrier +
        "    out[tid] = tex.read(uint2((tid + 1) % 8, 0)).x;\n"
        "}\n"
    )
    p = tmp_path / f"texrace_{positive}.metal"
    p.write_text(src)
    ll = air_compile.compile_metal(p)
    assert ll is not None
    tex_meta = [{"index": 0, "type": 2, "pixel_format": 125, "width": 8, "height": 1,
                 "depth": 1, "mipmap_levels": 1, "array_length": 1}]
    d = Dispatch(
        kernel=f"texrace_{positive}",
        dispatch_kind="threads",
        grid=(8, 1, 1),
        threads_per_threadgroup=(8, 1, 1),
        buffers=[BufferBinding(0, 32, buffer_id="0x10", alloc_length=32, data=bytes(32), data_valid=True)],
        extra={"textures": tex_meta},
    )
    res = leanstageb.run_dispatch(ll, d)
    assert res.unsupported is None, res.unsupported
    return "race-texture" in {f.details.get("rule") for f in res.findings if f.tier == DEFINITE}


def _case_barrier_divergence(tmp_path: Path, positive: bool) -> bool:
    extra = "\ndeclare void @air.wg.barrier(i32, i32)\n"
    if positive:
        body = ("  %c = icmp eq i32 %gid, 0\n"
                "  br i1 %c, label %a, label %b\n"
                "a:\n  call void @air.wg.barrier(i32 2, i32 1)\n  br label %e\n"
                "b:\n  call void @air.wg.barrier(i32 2, i32 1)\n  br label %e\n"
                "e:\n  ret void")
    else:
        body = "  call void @air.wg.barrier(i32 2, i32 1)\n  ret void"
    return "barrier-divergence" in _run_lean(tmp_path, f"bardiv_{positive}", body, extra)


def _case_simdgroup_barrier_divergence(tmp_path: Path, positive: bool) -> bool:
    extra = "\ndeclare void @air.simdgroup.barrier(i32, i32)\n"
    if positive:
        body = ("  %c = icmp ult i32 %gid, 16\n"
                "  br i1 %c, label %a, label %e\n"
                "a:\n  call void @air.simdgroup.barrier(i32 2, i32 1)\n  br label %e\n"
                "e:\n  ret void")
    else:
        body = ("  %c = icmp ult i32 %gid, 32\n"
                "  br i1 %c, label %a, label %e\n"
                "a:\n  call void @air.simdgroup.barrier(i32 2, i32 1)\n  br label %e\n"
                "e:\n  ret void")
    return "simdgroup-barrier-divergence" in _run_lean(
        tmp_path, f"sgbardiv_{positive}", body, extra, grid=(64, 1, 1), tpt=(64, 1, 1),
    )


def _case_poison_use(tmp_path: Path, positive: bool) -> bool:
    shift = "30" if positive else "1"
    body = (f"  %t = add i32 %gid, {shift}\n"
            "  %q = shl i32 1, %t\n"
            "  %i = and i32 %q, 3\n"
            "  %p = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %i\n"
            "  store i32 1, i32 addrspace(1)* %p, align 4\n  ret void")
    return "poison-use" in _run_lean(tmp_path, f"poison_{positive}", body)


def _case_uninit_use(tmp_path: Path, positive: bool) -> bool:
    extra = "\n@tg = internal addrspace(3) global [4 x i32] undef, align 4\n"
    init = "" if positive else "  store i32 0, i32 addrspace(3)* %q, align 4\n"
    body = ("  %q = getelementptr inbounds [4 x i32], [4 x i32] addrspace(3)* @tg, i32 0, i32 %gid\n"
            + init +
            "  %u = load i32, i32 addrspace(3)* %q, align 4\n"
            "  %i = and i32 %u, 3\n"
            "  %p = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %i\n"
            "  store i32 1, i32 addrspace(1)* %p, align 4\n  ret void")
    return "uninit-use" in _run_lean(tmp_path, f"uninit_{positive}", body, extra)


def _case_inactive_lane_use(tmp_path: Path, positive: bool) -> bool:
    extra = "\ndeclare i32 @air.simd_shuffle.i32(i32, i16)\n"
    if positive:
        body = ("  %c = icmp eq i32 %gid, 0\n"
                "  br i1 %c, label %t, label %e\n"
                "t:\n"
                "  %s = call i32 @air.simd_shuffle.i32(i32 1, i16 1)\n"
                "  %i = and i32 %s, 3\n"
                "  %p = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %i\n"
                "  store i32 1, i32 addrspace(1)* %p, align 4\n"
                "  br label %e\n"
                "e:\n  ret void")
    else:
        body = ("  %s = call i32 @air.simd_shuffle.i32(i32 1, i16 1)\n"
                "  %i = and i32 %s, 3\n"
                "  %p = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %i\n"
                "  store i32 1, i32 addrspace(1)* %p, align 4\n  ret void")
    return "inactive-lane-use" in _run_lean(tmp_path, f"inactive_{positive}", body, extra)


def _case_stale_tensor_use(tmp_path: Path, positive: bool) -> bool:
    idx = "3" if positive else "0"
    body = (f"  %q = getelementptr inbounds i32, i32 addrspace(1)* %in, i32 {idx}\n"
            "  %x = load i32, i32 addrspace(1)* %q, align 4\n"
            "  %p = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %gid\n"
            "  store i32 %x, i32 addrspace(1)* %p, align 4\n  ret void")
    bufs = [
        BufferBinding(0, 16, buffer_id="0x10", alloc_length=16, data=bytes(16), data_valid=True,
                      extent=[0, 16], extent_src="torch-output"),
        BufferBinding(1, 16, buffer_id="0x20", alloc_length=16,
                      data=struct.pack("<4i", 1, 2, 3, 7), data_valid=True,
                      extent=[0, 8], extent_src="torch-input"),
    ]
    return "stale-tensor-use" in _run_lean(
        tmp_path, f"stale_{positive}", body, grid=(4, 1, 1), tpt=(4, 1, 1), buffers=bufs
    )


def _case_div_by_zero(tmp_path: Path, positive: bool) -> bool:
    dval = "0" if positive else "1"
    body = (f"  %c = icmp eq i32 %gid, 3\n  %d = select i1 %c, i32 {dval}, i32 1\n"
            "  %v = udiv i32 7, %d\n" + STORE)
    return "div-by-zero" in _run_lean(tmp_path, f"div0_{positive}", body)


def _case_sdiv_overflow(tmp_path: Path, positive: bool) -> bool:
    dval = "-1" if positive else "2"
    body = (f"  %c = icmp eq i32 %gid, 3\n  %d = select i1 %c, i32 {dval}, i32 1\n"
            "  %v = sdiv i32 -2147483648, %d\n" + STORE)
    return "sdiv-overflow" in _run_lean(tmp_path, f"sdiv_{positive}", body)


def _case_unreachable(tmp_path: Path, positive: bool) -> bool:
    target = "3" if positive else "99"
    body = (f"  %c = icmp eq i32 %gid, {target}\n"
            "  br i1 %c, label %u, label %r\n"
            "u:\n  unreachable\nr:\n  ret void")
    return "unreachable" in _run_lean(tmp_path, f"unreach_{positive}", body)


def _case_non_resident(_tmp_path: Path, positive: bool) -> bool:
    d = Dispatch(kernel="k", pid=1, epoch=0, seq=5)
    f = Finding(kind="non-resident", tier=SUSPECT, kernel="k", message="m", line=3,
                details={"exact_address": True, "buffer": "0xb", "rule": "non-resident"})
    f.witness = d.key()
    census = {"calls": {}, "complete": True} if positive else None
    apicheck.promote_residency([f], {d.key(): d}, {(1, 0): {"census": census, "late_residency": set()}})
    return f.tier == DEFINITE and f.details.get("rule") == "non-resident" and findings.tier_violation(f) is None


def _case_infinite_loop(tmp_path: Path, positive: bool) -> bool:
    if positive:
        body = ("  br label %lp\n"
                "lp:\n"
                "  %v = load i32, i32 addrspace(1)* %in, align 4\n"
                "  %c = icmp eq i32 %v, 0\n"
                "  br i1 %c, label %lp, label %e\n"
                "e:\n  ret void")
    else:
        body = "  ret void"
    return "infinite-loop" in _run_lean(
        tmp_path, f"infloop_{positive}", body, grid=(1, 1, 1), tpt=(1, 1, 1)
    )


# --------------------------------------------------------------------------- Metal 4 Tensor-op rules

def _case_tensor_op_scope(tmp_path: Path, positive: bool) -> bool:
    tpt = 64 if positive else 128
    body = ("  %s = call i32 @air.get_simdgroup_size.i32()\n  %t = shl i32 %s, 2\n"
            "  call void @__tensorops_impl_matmul2d_op_run_cooperative_dv_f32_dv_f32_f32(i8* null, i32 %t)\n"
            "  ret void")
    extra = ("declare i32 @air.get_simdgroup_size.i32()\n"
             "declare void @__tensorops_impl_matmul2d_op_run_cooperative_dv_f32_dv_f32_f32(i8*, i32)\n")
    bufs = [
        BufferBinding(0, 4, buffer_id="0x10", alloc_length=4, data=bytes(4), data_valid=True),
        BufferBinding(1, 4, buffer_id="0x20", alloc_length=4, data=bytes(4), data_valid=True),
    ]
    return "tensor-op-scope" in _run_lean(
        tmp_path, f"tscope_{positive}", body, extra,
        grid=(1, 1, 1), tpt=(tpt, 1, 1), dispatch_kind="threadgroups", buffers=bufs,
    )


def _case_tensor_op_uniform(tmp_path: Path, positive: bool) -> bool:
    body = tensor_body(split="site" if positive else None)
    bufs = [
        BufferBinding(0, 1024, buffer_id="0x10", alloc_length=1024, data=bytes(1024), data_valid=True),
        BufferBinding(1, 2048, buffer_id="0x20", alloc_length=2048, data=bytes(2048), data_valid=True),
    ]
    return "tensor-op-uniform" in _run_lean(
        tmp_path, f"tunif_{positive}", body, TENSOR_EXTRA, grid=(32, 1, 1), tpt=(32, 1, 1), buffers=bufs
    )


# --------------------------------------------------------------------------- Launch & inter-dispatch rules

def _case_grid_axis_wrap(_tmp_path: Path, positive: bool) -> bool:
    grid = [(1 << 26) + 3, 1, 1] if positive else [64, 1, 1]
    ans = verdict.decide("launch", {
        "op": "launch", "kind": "threadgroups", "grid": grid, "tpt": [64, 1, 1], "kernel": "k"
    })
    return bool(ans["losses"])


def _case_launch_threads(_tmp_path: Path, positive: bool) -> bool:
    tpt = [2048, 1, 1] if positive else [256, 1, 1]
    ans = hazard_ask({"launch": [[tpt, 1024, True, 0, 0]]})
    return ans["launch"][0][0] == DEFINITE


def _case_launch_tg_memory(_tmp_path: Path, positive: bool) -> bool:
    dyn = 65540 if positive else 16384
    ans = hazard_ask({"launch": [[[32, 1, 1], 1024, True, 0, dyn]]})
    return ans["launch"][0][1] == DEFINITE


_CONC_TRACE = {
    "cbs": [[1, 10, 10, None, 20, None]],
    "encs": [[100, 1, 0, True, True]],
    "ops": [[1, 100, 1, [7]], [3, 100, 1, [7]]],
    "may_write": [[1, 7], [3, 7]],
    "untracked": [],
    "barriers": [],
    "fence_updates": [],
    "fence_waits": [],
    "signals": [],
    "waits": [],
    "host_events": [],
    "host_signals": [],
    "mlx": [],
}


def _case_dispatch_race(_tmp_path: Path, positive: bool) -> bool:
    tr = dict(_CONC_TRACE, barriers=[] if positive else [[100, 2, False, [7]]])
    # RAW: a writes 1 -> 5, b reads; before=1, after=5.
    byte = [0, 1, 0, 1, 0, 0, True, True, 5, 1, 0, 0, 1, 1, 1, 1]
    ans = hazard_ask({"trace": tr, "race": [[1, 3, 7, [byte]]]})
    return ans["race"][0][2] == DEFINITE


def _case_dispatch_race_war_waw(_tmp_path: Path, positive: bool) -> bool:
    tr = dict(_CONC_TRACE, barriers=[] if positive else [[100, 2, False, [7]]])
    # WAW: a writes 5, b writes 9 (different values, both exact).
    byte = [0, 1, 0, 0, 1, 0, True, True, 5, 1, 9, 1, 1, 1, 1, 1]
    ans = hazard_ask({"trace": tr, "race": [[1, 3, 7, [byte]]]})
    if ans["race"][0][2] != DEFINITE:
        return False
    guard = verdict.decide("guard", {"op": "guard", "finding": {
        "kind": "dispatch-race", "tier": DEFINITE, "kernel": "k", "message": "m",
        "details": {"source": "hazard", "rule": "dispatch-race-war-waw",
                    "relation": "concurrent-encoder", "directions": ["WAW"],
                    "bytes": [[0, 4]], "op_a": "dispatch", "seq_a": 1,
                    "op_b": "dispatch", "seq_b": 3, "lean": "hazardcheck"},
    }})
    return guard["violation"] is None


def _case_host_race(_tmp_path: Path, positive: bool) -> bool:
    tr = {
        "cbs": [[1, 10, 1, None, None if positive else 2, None]],
        "encs": [[100, 1, 0, True, False]],
        "ops": [[0, 100, 1, [7]]],
        "may_write": [[0, 7]],
        "untracked": [],
        "barriers": [],
        "fence_updates": [],
        "fence_waits": [],
        "signals": [],
        "waits": [],
        "host_events": [],
        "host_signals": [],
        "mlx": [],
    }
    row = [5, 0, 1, 2 if positive else 4, False, True, 1, True, True, 9, 1, 1, 1, False, 7]
    ans = hazard_ask({"trace": tr, "host": [row]})
    return ans["host"][0] == DEFINITE


def _case_unwritten_read(_tmp_path: Path, positive: bool) -> bool:
    ans = hazard_ask({"unwritten": [[True, True, False, False, False, positive]]})
    return ans["unwritten"][0] == DEFINITE


def _case_gpu_error(_tmp_path: Path, positive: bool) -> bool:
    tr = {
        "cbs": [[1, 10, 1, None, 2, None], [2, 10, 4, None, 5, None]],
        "encs": [[100, 1, 0, True, False], [200, 2, 3, True, False]],
        "ops": [[0, 100, 1, [7]], [3, 200, 2, [7]]],
        "may_write": [],
        "untracked": [],
        "barriers": [],
        "fence_updates": [],
        "fence_waits": [],
        "signals": [],
        "waits": [],
        "host_events": [],
        "host_signals": [],
        "mlx": [],
    }
    ans = hazard_ask({"trace": tr, "gpu_error": [[1, 3 if positive else 1, True]]})
    return ans["gpu_error"][0] == CONFIRMED


# --------------------------------------------------------------------------- Stage D rules

def _case_gpu_interp_mismatch(_tmp_path: Path, positive: bool) -> bool:
    elems = [[2, 1, 2, True]] if positive else []
    ans = verdict.decide("stage D", {
        "op": "mismatch", "path": "exact", "kind": "half", "caps": [], "full": True,
        "mis": False, "elements": elems,
    })
    return ans["tier"] == CONFIRMED and ans["rule"] == "gpu-interp-mismatch"


def _case_format_signature(_tmp_path: Path, positive: bool) -> bool:
    sig = [2, 0x4200, 0x4040, True]
    elems = [sig, sig] if positive else [[2, 1, 2, True]]
    ans = verdict.decide("stage D", {
        "op": "mismatch", "path": "approx", "kind": "half", "caps": [], "full": True,
        "mis": False, "elements": elems,
    })
    return ans["tier"] == CONFIRMED and ans["rule"] == "format-signature"


def _case_misaligned_merged_load(_tmp_path: Path, positive: bool) -> bool:
    ans = verdict.decide("stage D", {
        "op": "mismatch", "path": "approx", "kind": "half", "caps": [], "full": True,
        "mis": positive, "elements": [[2, 1, 2, True]],
    })
    return ans["tier"] == CONFIRMED and ans["rule"] == "misaligned-merged-load"


CASES = {
    "out-of-bounds": _case_out_of_bounds,
    "null-access": _case_null_access,
    "gep-roundtrip": _case_gep_roundtrip,
    "dead-object": _case_dead_object,
    "constant-write": _case_constant_write,
    "misaligned": _case_misaligned,
    "race-threadgroup": _case_race_threadgroup,
    "race-device": _case_race_device,
    "race-relaxed-flag": _case_race_relaxed_flag,
    "race-texture": _case_race_texture,
    "barrier-divergence": _case_barrier_divergence,
    "simdgroup-barrier-divergence": _case_simdgroup_barrier_divergence,
    "poison-use": _case_poison_use,
    "uninit-use": _case_uninit_use,
    "inactive-lane-use": _case_inactive_lane_use,
    "stale-tensor-use": _case_stale_tensor_use,
    "div-by-zero": _case_div_by_zero,
    "sdiv-overflow": _case_sdiv_overflow,
    "unreachable": _case_unreachable,
    "non-resident": _case_non_resident,
    "infinite-loop": _case_infinite_loop,
    "tensor-op-scope": _case_tensor_op_scope,
    "tensor-op-uniform": _case_tensor_op_uniform,
    "grid-axis-wrap": _case_grid_axis_wrap,
    "launch-threads": _case_launch_threads,
    "launch-tg-memory": _case_launch_tg_memory,
    "dispatch-race": _case_dispatch_race,
    "dispatch-race-war-waw": _case_dispatch_race_war_waw,
    "host-race": _case_host_race,
    "unwritten-read": _case_unwritten_read,
    "gpu-error": _case_gpu_error,
    "gpu-interp-mismatch": _case_gpu_interp_mismatch,
    "format-signature": _case_format_signature,
    "misaligned-merged-load": _case_misaligned_merged_load,
}


def test_zero_uncovered_rule_ids():
    """Every rule id in lean/AIRLean/Verdict/RuleIds.lean has a positive and negative test."""
    table = set(rule_ids().keys())
    uncovered = sorted(table - set(CASES.keys()))
    extra = sorted(set(CASES.keys()) - table)
    assert uncovered == [], f"Uncovered rule ids in RuleIds.lean: {uncovered}"
    assert extra == [], f"Unknown rule ids in CASES: {extra}"


@pytest.mark.parametrize("rule", sorted(CASES.keys()))
def test_rule_id_positive_and_negative(rule: str, tmp_path: Path):
    fn = CASES[rule]
    assert fn(tmp_path, True), f"positive case failed to trigger rule {rule!r}"
    assert not fn(tmp_path, False), f"negative case falsely triggered rule {rule!r}"


def test_c1_trust_theorems_all_in_axiom_audit_and_producers_covered():
    """C1: every theorem string cited in Verdict/Trust.lean exists in lean/AxiomAudit.lean,
    and every producer authorized in Seal.lean has an explicit arm in Trust.forFinding."""
    import re

    repo = Path(__file__).resolve().parents[2]
    trust_text = (repo / "lean" / "AIRLean" / "Verdict" / "Trust.lean").read_text(encoding="utf-8")
    audit_text = (repo / "lean" / "AxiomAudit.lean").read_text(encoding="utf-8")
    cited = sorted(set(re.findall(r'"(AIRLean\.[A-Za-z0-9_.]+)"', trust_text)))
    audited = set(re.findall(r"\b(AIRLean\.[A-Za-z0-9_.]+)\b", audit_text))
    missing = [t for t in cited if t not in audited]
    assert missing == [], f"Trust.lean cites theorems absent from AxiomAudit.lean: {missing}"
    assert len(cited) >= 35

    # Verify live `verdictcheck` trust answers for previously missing/dangling producers
    for src, kind, rule, expect_decider in [
        ("api-lifetime", "use-after-free", "api-uaf", "apicheck"),
        ("api-concurrent", "api-concurrent-use", "api-concurrent-use", "apicheck"),
        ("api-validation", "gpu-validation", "api-validation", "apicheck"),
        ("hazard-sem", "race-threadgroup", "race-threadgroup", "airlean-check"),
        ("api-residency", "non-resident", "non-resident", "airlean-check"),
        ("sem", "non-resident", "non-resident", "airlean-check"),
        ("sem", "infinite-loop", "infinite-loop", "airlean-check"),
        ("gpu-nondeterminism", "race", "gpu-nondeterminism", "verdictcheck"),
        ("diffexec", "gpu-interp-mismatch", "gpu-interp-mismatch", "verdictcheck"),
    ]:
        ans = verdict.ask([{"op": "trust", "source": src, "kind": kind, "rule": rule}])[0]["trust"]
        assert ans["decider"] == expect_decider, (src, ans)
        assert ans["theorems"] and all(t in audited for t in ans["theorems"]), (src, ans)

