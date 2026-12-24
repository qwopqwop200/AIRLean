"""End-to-end tests for compiled native `airlean-bin wavecheck` RPC and `nativecli` extensions.

Covers:
- `wavecheck` `ping` self-discovery across all 57 ops (Waves 1-9)
- Live compiled RPC verification across representative buggy vs fixed cases from ALL 9 Waves
- `airlean-bin nativecli metallib-audit <file.metallib>` and `nativecli wavecheck <op> <json-file>`
- Sub-50ms warm persistent RPC latency verification
"""
from __future__ import annotations

import hashlib
import json
import struct
import subprocess
import time
from pathlib import Path

import pytest

from airlean.lean import exe as leanexe
from airlean.lean import wavecheck

pytestmark = pytest.mark.lean


def _make_synthetic_metallib(fn_name: str = "demo_kernel", *, corrupt_hash: bool = False) -> bytes:
    """Build a minimal valid MTLB v1.2 archive with NAME, TYPE, HASH, MDSZ, OFFT, ENDT tags."""
    bc_payload = b"BC\xc0\xde" + b"\x00" * 16
    digest = hashlib.sha256(bc_payload).digest()
    if corrupt_hash:
        digest = bytes([digest[0] ^ 0xFF]) + digest[1:]

    def tag(fourcc: bytes, payload: bytes) -> bytes:
        return fourcc + struct.pack("<H", len(payload)) + payload

    name_bytes = fn_name.encode("utf-8") + b"\x00"
    tags = (
        tag(b"NAME", name_bytes)
        + tag(b"TYPE", bytes([2]))  # kernel
        + tag(b"HASH", digest)
        + tag(b"MDSZ", struct.pack("<Q", len(bc_payload)))
        + tag(b"OFFT", struct.pack("<QQQ", 0, 0, 0))
        + b"ENDT"
    )
    fn_entry = struct.pack("<I", 4 + len(tags)) + tags
    fn_list_section = struct.pack("<I", 1) + fn_entry
    fn_list_offset = 0x58
    fn_list_size = len(fn_entry)
    bc_offset = fn_list_offset + len(fn_list_section)
    bc_size = len(bc_payload)
    file_size = bc_offset + bc_size

    header = (
        b"MTLB"
        + struct.pack("<HHHBBHH", 0x8001, 1, 2, 0, 1, 15, 0)
        + struct.pack("<Q", file_size)
        + struct.pack("<QQ", fn_list_offset, fn_list_size)
        + struct.pack("<QQ", 0, 0)  # pub md
        + struct.pack("<QQ", 0, 0)  # priv md
        + struct.pack("<QQ", bc_offset, bc_size)
    )
    assert len(header) == 0x58
    return header + fn_list_section + bc_payload


def test_ping_self_discovery_all_waves():
    ops = wavecheck.ping()
    required = {
        "ping",
        # Wave 1
        "abi_layout", "alloc_mismatch", "fast_math_elision", "compiler_triangulate",
        "fc_triangulate", "msl_ub_lint", "partial_tg", "partial_tg_reduction", "metallib_audit",
        # Wave 2
        "portability_check", "opt_trace_gate", "repair_hint", "chain_equiv", "batch_inv",
        # Wave 3
        "fp_extract", "dual_ad", "cancel_cert", "fastmath_div", "blame_cert", "cross_framework",
        # Wave 4
        "tile_mask_lint", "width_guard", "quant_format",
        # Wave 5
        "remanence", "indirect_unwritten", "frame_ring", "mtl4_order", "arg_buf",
        "host_lifecycle", "fence_rules",
        # Wave 6
        "mesh_state", "quad_uniform", "texel_race", "accel_order", "render_feedback",
        "iosurface_check", "sort_check", "algo_oracle", "frontier_lint", "alloc_ring", "cpu_ref_gate",
        # Wave 7
        "spin_deadlock", "exec_budget", "non_term", "bar_uniform", "coll_contract",
        "tg_slice_alias", "determinism_cert", "guard_audit", "robustness_cert", "const_time",
        # Wave 8
        "air_reduce", "wto_check", "multi_dim_bounds",
        # Wave 9
        "litmus_gate", "litmus_kernel",
    }
    assert required <= set(ops), f"missing ops: {sorted(required - set(ops))}"


def test_wave1_ops(tmp_path: Path):
    # abi_layout: float3 12B vs 16B stride mismatch -> definite
    abi = wavecheck.ask(
        "abi_layout",
        host={
            "name": "Vertex",
            "fields": [{"name": "pos", "offset": 0, "size": 12, "align": 4, "isDead": False}],
            "size": 12, "align": 4, "stride": 12,
        },
        air={
            "name": "Vertex",
            "fields": [{"index": 0, "offset": 0, "size": 16, "align": 16, "alloc": 16}],
            "size": 16, "align": 16, "alloc": 16, "packed": False,
        },
    )
    assert abi["ok"] is False
    assert abi["tier"] == "definite"
    assert len(abi["mismatches"]) >= 1

    # alloc_mismatch: CWE-190 32-bit wraparound
    alloc = wavecheck.ask(
        "alloc_mismatch",
        buffer_name="weights",
        alloc_bytes=16,
        offset=0,
        elem_size=4,
        count=(1 << 30) + 4,
        static_extent=0,
    )
    assert alloc["ok"] is False
    assert any(f["kind"] == "wrap32-host-alloc" for f in alloc["findings"])

    # fast_math_elision: strict isnan elided under fast-math
    fme = wavecheck.ask(
        "fast_math_elision",
        strict={"mode": "strict", "sites": [
            {"fn_name": "k", "line": 10, "pred": "uno", "flags": [], "guard_kind": "isnan", "self_compare": True}
        ]},
        fast={"mode": "fast", "sites": [
            {"fn_name": "k", "line": 10, "pred": "uno", "flags": ["nnan"], "guard_kind": "isnan",
             "self_compare": True, "folded": "folded_false"}
        ]},
    )
    assert fme["ok"] is False
    assert fme["findings"][0]["tier"] == "definite"

    # compiler_triangulate & fc_triangulate
    tri = wavecheck.ask(
        "compiler_triangulate",
        lean_hash="aaa", opt_gpu_hash="bbb", unopt_gpu_hash="aaa",
    )
    assert tri["verdict"] == "agx-compiler-miscompile"
    assert tri["is_miscompile"] is True

    fc = wavecheck.ask(
        "fc_triangulate",
        lean_hash="aaa", fc_gpu_hash="ccc", const_gpu_hash="aaa",
    )
    assert fc["verdict"] == "fc-specialization-miscompile"

    # msl_ub_lint: clamp(x, 10, 5) inverted bounds
    ub = wavecheck.ask("msl_ub_lint", check="clamp", function="k", line=7, lo=10, hi=5)
    assert ub["ok"] is False
    assert ub["findings"][0]["rule"] == "msl-clamp-inverted-bounds"

    # partial_tg & partial_tg_reduction
    ptg = wavecheck.ask("partial_tg", grid=4, tpt=32, buf_elems=100, has_guard=False, is_threadgroups=True)
    assert ptg["ok"] is False
    assert ptg["witness"]["gid"] == 100

    ptgr = wavecheck.ask(
        "partial_tg_reduction",
        kernel="red", scope="thread", dispatch_tg_size=64, actual_tg_size=37, read_slots=64, zero_init_tail=False,
    )
    assert ptgr["ok"] is False
    assert ptgr["witness"]["uninit_slot"] == 37

    # metallib_audit (valid vs tampered hash)
    good_mlib = tmp_path / "good.metallib"
    good_mlib.write_bytes(_make_synthetic_metallib("demo_k", corrupt_hash=False))
    res_good = wavecheck.ask("metallib_audit", path=str(good_mlib))
    assert res_good["ok"] is True
    assert res_good["all_hashes_verified"] is True
    assert res_good["function_count"] == 1

    bad_mlib = tmp_path / "bad.metallib"
    bad_mlib.write_bytes(_make_synthetic_metallib("demo_k", corrupt_hash=True))
    res_bad = wavecheck.ask("metallib_audit", path=str(bad_mlib))
    assert res_bad["ok"] is False
    assert res_bad["all_hashes_verified"] is False


def test_wave2_ops():
    # portability_check: >64 KiB TG fails across profiles
    port = wavecheck.ask("portability_check", static_tg_bytes=70000, max_threads_per_tg=256)
    assert port["all_compatible"] is False
    assert len(port["incompatible_profiles"]) >= 1

    # opt_trace_gate: phantom kernel substitution rejected
    trace = {
        "expected_kernel_name": "k",
        "expected_air_sha256": "deadbeef",
        "command_buffers": [{"cb_id": 1, "committed": True, "awaited_before_timing_end": True, "status_ok": True}],
        "dispatches": [{"cb_id": 1, "kernel_name": "k", "executed_air_sha256": "cafebabe"}],
        "sentinels": [{"buffer_slot": 0, "prefill_sha256": "00", "post_run_sha256": "11",
                       "bytes_overwritten": 64, "expected_min_bytes": 64}],
        "receipt": {"expected_receipt_sha256": "aa", "observed_receipt_sha256": "aa",
                    "seal_nonce": "n1", "observed_seal_nonce": "n1", "seal_records_valid": True},
    }
    otg = wavecheck.ask("opt_trace_gate", **trace)
    assert otg["verdict"] == "reject"
    assert "phantom_kernel_substitution" in otg["reasons"]

    # repair_hint: sign flip classification
    rh = wavecheck.ask(
        "repair_hint",
        dtype="f32",
        valid_count=4,
        elements=[{"index": 0, "byte_offset": 0, "base_bits": 0x3F800000, "cand_bits": 0xBF800000}],
    )
    assert rh["dominant_hint"] == "sign_flip"

    # chain_equiv: valid fusion cert
    ce = wavecheck.ask(
        "chain_equiv",
        obs_out_bufs=[2],
        scratch_bufs=[1],
        base_steps=[
            {"name": "s1", "read_bufs": [0], "write_bufs": [1], "safety_ok": True},
            {"name": "s2", "read_bufs": [1], "write_bufs": [2], "safety_ok": True},
        ],
        fused_steps=[
            {"name": "f1", "read_bufs": [0], "write_bufs": [2], "safety_ok": True},
        ],
        equiv_verified=True,
    )
    assert ce["ok"] is True

    # batch_inv: congruent B=1 vs B=2
    bi = wavecheck.ask(
        "batch_inv",
        single_launch=[{"kind": "leaf", "batch_idx": 0, "inner_idx": 0, "dtype": "f32"}],
        batched_launch=[
            [{"kind": "leaf", "batch_idx": 0, "inner_idx": 0, "dtype": "f32"}],
            [{"kind": "leaf", "batch_idx": 1, "inner_idx": 0, "dtype": "f32"}],
        ],
    )
    assert bi["ok"] is True


def test_wave3_ops():
    # fp_extract: parse .ll & extract FP expression + dyadic bound
    ll = """\
target datalayout = "e-p:64:64:64"
target triple = "air64-apple-macosx15.0.0"

define float @add_mul(float %x, float %y) {
entry:
  %t = fadd float %x, %y
  %r = fmul float %t, %x
  ret float %r
}
"""
    fpe = wavecheck.ask(
        "fp_extract",
        text=ll,
        function="add_mul",
        target="r",
        format="float",
        box=[
            {"name": "x", "lo": {"m": 1, "e": 0}, "hi": {"m": 2, "e": 0}},
            {"name": "y", "lo": {"m": 1, "e": 0}, "hi": {"m": 2, "e": 0}},
        ],
    )
    assert fpe["ok"] is True
    assert fpe["expr"]["op"] == "mul"
    assert fpe["bound"] is not None

    # dual_ad: preset valid vs buggy
    ad_ok = wavecheck.ask("dual_ad", preset="rmsnorm")
    ad_bad = wavecheck.ask("dual_ad", preset="rmsnorm_buggy")
    assert ad_ok["adjoint_equiv"] is True
    assert ad_bad["adjoint_equiv"] is False

    # cancel_cert: negative variance refutation
    cc = wavecheck.ask("cancel_cert", kind="variance", xs=[1, 2, 3], computed_var=-1, tol=[1, 100])
    assert cc["refuted"] is True

    # fastmath_div: finite vs NaN -> definite
    fmd = wavecheck.ask(
        "fastmath_div",
        format="float",
        safe_lane={"cls": "fin", "val": 1},
        fast_lane={"cls": "nan"},
    )
    assert fmd["tier"] == "definite"
    assert fmd["kind"] == "finite_vs_nan"

    # blame_cert: minimal blame set verification
    bc = wavecheck.ask(
        "blame_cert",
        tol=[1, 100],
        base_err=[1, 1],
        blame_set=[3],
        promoted_err=[1, 1000],
        drop_evals=[[3, [1, 1]]],
    )
    assert bc["valid"] is True

    # cross_framework: confirmed when peer passes & blamed fails
    cf = wavecheck.ask(
        "cross_framework",
        blamed="mlx",
        kind="value",
        reps=3,
        fresh="REPRODUCED",
        blamed_status="confirmed",
        peers=[{"framework": "torch_mps", "status": "within"}],
    )
    assert cf["confirmed"] is True


def test_wave4_ops():
    # tile_mask_lint: unguarded tile load -> fmul => suspect lead (never definite)
    ll = """\
target datalayout = "e-p:64:64:64"
target triple = "air64-apple-macosx15.0.0"

define void @tiled(float addrspace(1)* %a, float addrspace(1)* %out) {
entry:
  %v = load float, float addrspace(1)* %a
  %p = fmul float %v, 0.0
  store float %p, float addrspace(1)* %out
  ret void
}
"""
    tm = wavecheck.ask("tile_mask_lint", text=ll)
    assert len(tm["kernels"]) == 1
    assert tm["kernels"][0]["leads"][0]["tier"] == "suspect"

    # width_guard: synthesize numel<=i32_max, offset>i32_max bypass witness
    wg = wavecheck.ask("width_guard", mode="synthesize", elem_bytes=4, offset_limit="i32")
    assert wg["bypass"] is True
    assert wg["witness"]["max_offset_bytes"] > 2147483647

    # quant_format: UE4M3 round-trip and FP6 decode
    qf = wavecheck.ask("quant_format", action="ue4m3_to_f32", bits=0x38)  # 1.0 in UE4M3 (exp=7, mant=0)
    assert qf["f32_bits"] == 0x3F800000
    qf6 = wavecheck.ask("quant_format", action="fp6_e2m3_to_f32", bits=0x08)  # 1.0 in E2M3
    assert qf6["f32_bits"] == 0x3F800000


def test_wave5_ops():
    # remanence: uninit alloc -> read -> definite
    rem = wavecheck.ask(
        "remanence",
        init=[],
        chain=[{"kind": "alloc_uninit", "op_n": 1, "uid": 10, "len": 64}],
        consumer_uid=10,
        consumed=[[0, 16]],
    )
    assert rem["tier"] == "definite"

    # indirect_unwritten: unwritten indirect args buffer
    iu = wavecheck.ask(
        "indirect_unwritten",
        init=[],
        chain=[{"kind": "alloc_uninit", "op_n": 1, "uid": 20, "len": 12}],
        args_uid=20,
        args_off=0,
        args_size=12,
    )
    assert iu["tier"] == "definite"

    # frame_ring: unordered slot reuse with overlapping CPU write
    fr = wavecheck.ask(
        "frame_ring",
        edges=[],
        old_use={"frame_idx": 0, "ring_size": 3, "cb_id": 1, "buf_uid": 7,
                 "gpu_read_ivs": [[0, 16]], "cpu_write_ivs": [], "is_cpu_write": False},
        new_use={"frame_idx": 3, "ring_size": 3, "cb_id": 4, "buf_uid": 7,
                 "gpu_read_ivs": [], "cpu_write_ivs": [[0, 16]], "is_cpu_write": True},
    )
    assert fr["ordered"] is False
    assert fr["tier"] != "none"

    # mtl4_order: missing barrier between two ops on same buffer
    m4 = wavecheck.ask(
        "mtl4_order",
        mode="order",
        barriers=[],
        op_a={"n": 1, "enc": 1, "cb": 1, "stage": 1, "buf_uid": 5},
        op_b={"n": 2, "enc": 1, "cb": 1, "stage": 1, "buf_uid": 5},
        has_write=True,
    )
    assert m4["ordered"] is False
    assert m4["tier"] == "definite"

    # arg_buf: freed/evicted bindless resource -> definite UAF
    ab = wavecheck.ask(
        "arg_buf",
        slot={"kind": "buffer", "resident": True, "usage_mask": 1, "freed_or_evicted": True},
        reflected={"expected_kind": "buffer", "required_usage": 1, "arg_access_proven": True, "census_complete": True},
    )
    assert ab["uaf_tier"] == "definite"

    # host_lifecycle: wait-for cycle deadlock
    hl = wavecheck.ask(
        "host_lifecycle",
        check="wait_cycle",
        edges=[
            {"src": {"kind": "cb", "id": 1}, "dst": {"kind": "cb", "id": 2}, "reason": "wait_event"},
            {"src": {"kind": "cb", "id": 2}, "dst": {"kind": "cb", "id": 1}, "reason": "wait_event"},
        ],
        witness=[{"kind": "cb", "id": 1}, {"kind": "cb", "id": 2}, {"kind": "cb", "id": 1}],
    )
    assert hl["tier"] == "definite"

    # fence_rules: Metal 3 intra-encoder self-wait
    fcr = wavecheck.ask(
        "fence_rules",
        check="self_wait",
        ops=[
            {"n": 1, "enc": 10, "fence": 3, "is_update": True},
            {"n": 2, "enc": 10, "fence": 3, "is_update": False},
        ],
    )
    assert fcr["tier"] == "definite"


def test_wave6_ops():
    # mesh_state: primitive count overflow
    ms = wavecheck.ask(
        "mesh_state",
        max_vertices=8, max_primitives=4, topology="triangle",
        ops=[{"kind": "set_primitive_count", "tid": 0, "count": 5}],
    )
    assert ms["ok"] is False
    assert ms["findings"][0]["kind"] == "prim_count_overflow"

    # quad_uniform: dfdx after discard -> definite
    qu = wavecheck.ask(
        "quad_uniform",
        entry=0,
        blocks=[{
            "id": 0,
            "instrs": [{"kind": "discard"}, {"kind": "deriv", "op": "dfdx", "line": 42}],
            "term": {"kind": "ret"},
        }],
    )
    assert qu["ok"] is False
    assert qu["findings"][0]["tier"] == "definite"

    # texel_race: unordered write + read to same texel
    tr = wavecheck.ask(
        "texel_race",
        events=[
            {"pos": 1, "pass_id": 0, "thread_id": 0, "loc": {"tex_id": 9, "x": 3, "y": 4}, "kind": "write"},
            {"pos": 2, "pass_id": 0, "thread_id": 1, "loc": {"tex_id": 9, "x": 3, "y": 4}, "kind": "read"},
        ],
    )
    assert tr["ok"] is False
    assert tr["findings"][0]["hazard"] == "raw"

    # accel_order: build -> trace_ray without fence
    ao = wavecheck.ask(
        "accel_order",
        events=[
            {"id": 1, "pos": 1, "enc_id": 1, "kind": "build", "accel_id": 100},
            {"id": 2, "pos": 2, "enc_id": 2, "kind": "trace_ray", "accel_id": 100},
        ],
    )
    assert ao["ok"] is False
    assert ao["findings"][0]["kind"] == "missing_fence"

    # render_feedback: same texture bound as color attachment & sampled
    rf = wavecheck.ask(
        "render_feedback",
        pass_={"pass_id": 1, "sampled_tex_ids": [5],
               "attachments": [{"tex_id": 5, "kind": "color", "writable": True}]},
    ) if False else wavecheck.ask_batch([{
        "op": "render_feedback",
        "pass": {"pass_id": 1, "sampled_tex_ids": [5],
                 "attachments": [{"tex_id": 5, "kind": "color", "writable": True}]},
    }])[0]
    assert rf["ok"] is False
    assert rf["findings"][0]["kind"] == "feedback_loop"

    # iosurface_check: odd luma chroma underalloc
    ios = wavecheck.ask(
        "iosurface_check",
        format="nv12", luma_width=19, luma_height=19,
        planes=[
            {"plane_idx": 0, "width": 19, "height": 19, "bytes_per_row": 32, "bytes_per_element": 1, "alloc_bytes": 608},
            {"plane_idx": 1, "width": 9, "height": 9, "bytes_per_row": 32, "bytes_per_element": 2, "alloc_bytes": 288},
        ],
    )
    assert ios["ok"] is False
    assert any(f["kind"] == "chroma_underalloc" for f in ios["findings"])

    # sort_check & algo_oracle
    sc = wavecheck.ask(
        "sort_check",
        order="u32",
        input=[{"key_bits": 3, "orig_idx": 0}, {"key_bits": 1, "orig_idx": 1}],
        output=[{"key_bits": 1, "orig_idx": 1}, {"key_bits": 3, "orig_idx": 0}],
    )
    assert sc["ok"] is True

    ao_scan = wavecheck.ask("algo_oracle", algo="scan", kind="inclusive", input=[1, 2, 3], output=[1, 3, 6])
    assert ao_scan["ok"] is True

    # frontier_lint & alloc_ring & cpu_ref_gate
    fl = wavecheck.ask("frontier_lint", text="define void @empty() {\nentry:\n  ret void\n}\n")
    assert fl["ok"] is True

    ar = wavecheck.ask("alloc_ring", mode="ring", cap=2, ops=[
        {"kind": "produce", "tid": 0}, {"kind": "produce", "tid": 1}, {"kind": "produce", "tid": 2},
    ])
    assert ar["ok"] is False
    assert ar["witness"]["kind"] == "ring_wrap_overwrite"

    crg = wavecheck.ask(
        "cpu_ref_gate",
        dtype="bytes",
        gpu_runs=[[1, 2, 3], [1, 2, 3], [1, 2, 3]],
        cpu_out=[1, 2, 4],
    )
    assert crg["verdict"] == "confirmed"
    assert crg["witness"]["offset"] == 2


def test_wave7_ops():
    # spin_deadlock: OBE forward-progress deadlock when co_residency=1 and TG0 waits on TG1
    sd = wavecheck.ask(
        "spin_deadlock",
        num_tgs=2, co_residency=1,
        edges=[{"waiter_tg": 0, "flag_loc": 1, "releaser_tg": 1}],
    )
    assert sd["deadlock"] is True
    assert sd["tier"] == "definite"

    # exec_budget: bounded ascending pure loop passes
    eb = wavecheck.ask(
        "exec_budget",
        max_budget=100,
        tree={
            "kind": "loop",
            "cert": {"dir": "ascending", "init_bound": 0, "step_delta": 1, "exit_bound": 8, "bit_width": 64},
            "exit_slice": {"ops": [{"kind": "pure_arith"}]},
            "body": {"kind": "leaf", "body_ops": 3},
        },
    )
    assert eb["ok"] is True
    assert eb["step_budget"] <= 100

    # non_term: valid self-loop cycle witness
    nt = wavecheck.ask(
        "non_term",
        kernel="spin",
        entry={"pc": 0, "live_regs": [[0, 1]]},
        prefix_steps=[],
        cycle_steps=[{
            "pre": {"pc": 0, "live_regs": [[0, 1]]},
            "post": {"pc": 0, "live_regs": [[0, 1]]},
            "has_external_write": False,
            "reads_volatile": False,
        }],
    )
    assert nt["valid"] is True
    assert nt["tier"] == "definite"

    # bar_uniform: concrete divergent trace witness -> definite
    bu = wavecheck.ask(
        "bar_uniform",
        static_cert_ok=False,
        witness={"scope": "threadgroup", "thread_a": 0, "thread_b": 1, "sites_a": [10, 20], "sites_b": [10]},
    )
    assert bu["tier"] == "definite"

    # coll_contract: partial active mask on simd_sum -> violation
    cc = wavecheck.ask(
        "coll_contract",
        events=[{"sg": 0, "site": 1, "kind": "sum", "active_mask": 0x0000FFFF}],
    )
    assert cc["ok"] is False
    assert len(cc["violations"]) == 1

    # tg_slice_alias: overlapping slices in same epoch
    tga = wavecheck.ask(
        "tg_slice_alias",
        tg_len=1024,
        slices=[
            {"name": "a", "base": 0, "size": 64, "epoch": 0, "access": "read_write"},
            {"name": "b", "base": 32, "size": 64, "epoch": 0, "access": "write_only"},
        ],
    )
    assert tga["ok"] is False
    assert tga["overlap"]["witness_byte"] == 32

    # determinism_cert: float atomic rejected in strict mode
    dc = wavecheck.ask(
        "determinism_cert",
        mode="strict",
        grid_dim=64,
        writes=[{"alloc": 0, "stride_tid": 4, "span_bytes": 4}],
        rmws=[{"kind": "float_add", "u": {"m": 1, "e": -24}, "eta": {"m": 0, "e": 0}, "terms": []}],
    )
    assert dc["ok"] is False

    # guard_audit: min(idx, len-1) with allow_zero_len=True has zero-len underflow
    ga = wavecheck.ask(
        "guard_audit",
        access_name="buf0", guard="min_len_minus_one", allow_zero_len=True, max_len=16, buf_bytes=64,
    )
    assert ga["ok"] is False
    assert ga["defect"] is not None

    # robustness_cert: clean combined cert
    rc = wavecheck.ask(
        "robustness_cert",
        kernel_name="safe_k",
        guards=[{"access_name": "b", "guard": "if_ult_len", "allow_zero_len": True,
                 "stride": 4, "elem_bytes": 4, "max_len": 16, "buf_bytes": 64}],
        loop_tree={"kind": "leaf", "body_ops": 4},
        max_step_budget=10,
        spin_graph={"num_tgs": 4, "co_residency": 4, "edges": []},
    )
    assert rc["ok"] is True

    # const_time: concrete 2-run branch divergence on secret buffer -> definite
    ct = wavecheck.ask(
        "const_time",
        witness={
            "kernel": "aes",
            "secret_bufs": [0],
            "mem1": [[0, 0, 1], [1, 0, 42]],
            "mem2": [[0, 0, 2], [1, 0, 42]],
            "obs1": {"branch_trace": [[10, True]], "addr_trace": []},
            "obs2": {"branch_trace": [[10, False]], "addr_trace": []},
        },
    )
    assert ct["tier"] == "definite"
    assert ct["kind"] == "ct-branch-leak"


def test_wave8_and_wave9_ops():
    # Wave 8: air_reduce eliminates dead instruction and prints valid .ll
    ll = """\
target datalayout = "e-p:64:64:64"
target triple = "air64-apple-macosx15.0.0"

define i32 @k(i32 %a, i32 %b) {
entry:
  %dead = add i32 %a, %b
  %live = mul i32 %a, 2
  ret i32 %live
}
"""
    red = wavecheck.ask("air_reduce", text=ll, mode="elim_dead")
    assert red["ok"] is True
    assert red["after_instrs"] < red["before_instrs"]
    assert "%dead" not in red["text"]

    # Wave 8: wto_check builds & verifies WTO on a simple loop graph 0 -> 1 -> {1, 2}
    wto = wavecheck.ask("wto_check", graph=[[1], [1, 2], []], entry=0)
    assert wto["valid"] is True

    # Wave 8: multi_dim_bounds
    mdb = wavecheck.ask(
        "multi_dim_bounds",
        elem_bytes=4, buf_bytes=64,
        dims=[{"dim": 4, "stride_bound": 16}, {"dim": 4, "stride_bound": 4}],
    )
    assert mdb["in_bounds"] is True
    assert mdb["no_wrap_32"] is True

    # Wave 9: litmus_gate (MP with seq_cst + reproducible weak outcome -> msl-spec-violation confirmed)
    lg = wavecheck.ask(
        "litmus_gate",
        kind="MP", scope="device", order="seq_cst", fence="none",
        total_iterations=1000, weak_count=5, weak_outcome=[1, 0, 0, 0],
        hardware_confirmed=True, reproducible_runs=3,
    )
    assert lg["classification"] == "msl-spec-violation"
    assert lg["tier"] == "confirmed"
    assert lg["flagged"] is True

    # Wave 9: litmus_kernel MSL generation
    lk = wavecheck.ask("litmus_kernel", kind="MP", scope="device", order="relaxed", fence="none", cache_thrash=True)
    assert lk["ok"] is True
    assert lk["kernel_name"] == "litmus_mp_device_relaxed_none"
    assert "kernel void litmus_mp_device_relaxed_none" in lk["source"]
    assert "#include <metal_stdlib>" in lk["source"]


def test_nativecli_metallib_audit_and_wavecheck(tmp_path: Path):
    bin_path = leanexe.path(leanexe.PROD_BIN)
    assert bin_path.is_file()

    # nativecli metallib-audit
    mlib = tmp_path / "cli_demo.metallib"
    mlib.write_bytes(_make_synthetic_metallib("cli_k"))
    p1 = subprocess.run([str(bin_path), "nativecli", "metallib-audit", str(mlib)], capture_output=True, text=True, check=False)
    assert p1.returncode == 0, p1.stderr or p1.stdout
    d1 = json.loads(p1.stdout)
    assert d1["ok"] is True
    assert d1["functions"][0]["name"] == "cli_k"

    # nativecli wavecheck <op> <json-file>
    req_file = tmp_path / "req.json"
    req_file.write_text(json.dumps({"kind": "SB", "scope": "threadgroup", "order": "relaxed", "fence": "none"}))
    p2 = subprocess.run(
        [str(bin_path), "nativecli", "wavecheck", "litmus_kernel", str(req_file)],
        capture_output=True, text=True, check=False,
    )
    assert p2.returncode == 0, p2.stderr or p2.stdout
    d2 = json.loads(p2.stdout)
    assert d2["ok"] is True
    assert d2["kernel_name"] == "litmus_sb_threadgroup_relaxed_none"


def test_warm_rpc_latency_sub_50ms():
    # Warm up persistent worker process
    wavecheck.ping()

    n = 25
    t0 = time.perf_counter()
    for _ in range(n):
        res = wavecheck.ask(
            "compiler_triangulate",
            lean_hash="h1", opt_gpu_hash="h1", unopt_gpu_hash="h1",
        )
        assert res["verdict"] == "agree"
    elapsed_ms = (time.perf_counter() - t0) * 1000.0
    avg_ms = elapsed_ms / n
    assert avg_ms < 50.0, f"warm wavecheck RPC too slow: {avg_ms:.2f} ms/call"
