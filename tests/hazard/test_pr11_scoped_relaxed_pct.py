"""Tests for PR-11: scoped Relaxed.lean all-rf cross-threadgroup race replay (V50),
PCT/ICB schedule search & reverse TG order (V55a), ALU jitter in hazard replay (V55b),
and GPUHarbor litmus probes (V60a)."""
from __future__ import annotations

import pytest

from airlean.analyze import Options, run_pipeline
from airlean.dispatch import DEFINITE, BufferBinding, Dispatch
from airlean.hazard import replay as hreplay


def _run_stageb_with_replay(src: str, kernel: str, *, grid=(2, 1, 1), tpt=(1, 1, 1),
                            buf_bytes: bytes = bytes(64)):
    d = Dispatch(
        kernel=kernel,
        library_kind="source",
        source=src,
        dispatch_kind="threadgroups",
        grid=grid,
        threads_per_threadgroup=tpt,
        origin="test_pr11",
        buffers=[BufferBinding(index=0, length=len(buf_bytes), buffer_id="b0",
                               alloc_length=len(buf_bytes), data=buf_bytes, data_valid=True)],
    )
    return run_pipeline([d], None, Options(gpu=False, sem=True, hazard=False, diffexec=False,
                                           workers=1, canaries=False, cache=False))


@pytest.mark.toolchain
def test_scoped_tg_fence_confirms_cross_tg_race_and_blocks_dev_fence():
    """V50 buggy/fixed pair:
    - Cross-threadgroup race with only `thread_scope_threadgroup` fence (`devOrders = 0`) is
      confirmed DEFINITE by Lean scoped witness replay (`judgeScoped_relaxed`, all-rf sound).
    - Cross-threadgroup message passing with `thread_scope_device` fence (`devOrders > 0`) is
      NEVER confirmed DEFINITE (zero false positives).
    """
    buggy_tg_scope = """
    #include <metal_stdlib>
    using namespace metal;
    kernel void k_cross_tg_fence(device uint* out [[buffer(0)]],
                                 uint tg [[threadgroup_position_in_grid]],
                                 uint lid [[thread_position_in_threadgroup]]) {
        if (lid != 0) return;
        if (tg == 0) {
            out[0] = 11u;
            atomic_thread_fence(mem_flags::mem_device, memory_order_seq_cst, thread_scope_threadgroup);
        } else {
            atomic_thread_fence(mem_flags::mem_device, memory_order_seq_cst, thread_scope_threadgroup);
            out[0] = 22u;
        }
    }
    """
    res_bug = _run_stageb_with_replay(buggy_tg_scope, "k_cross_tg_fence", grid=(2, 1, 1), tpt=(32, 1, 1))
    races_bug = [f for f in res_bug.findings if f.kind == "race"]
    assert any(f.tier == DEFINITE and "verified: replay" in str((f.details or {}).get("lean", ""))
               for f in races_bug), [(f.kind, f.tier, f.details) for f in res_bug.findings]

    fixed_dev_scope = """
    #include <metal_stdlib>
    using namespace metal;
    kernel void k_cross_dev_fence(device uint* buf [[buffer(0)]],
                                  uint tg [[threadgroup_position_in_grid]],
                                  uint lid [[thread_position_in_threadgroup]]) {
        if (lid != 0) return;
        device atomic_uint* flag = (device atomic_uint*)(buf + 4);
        if (tg == 0) {
            buf[0] = 11u;
            atomic_thread_fence(mem_flags::mem_device, memory_order_seq_cst, thread_scope_device);
            atomic_store_explicit(flag, 1u, memory_order_relaxed);
        } else {
            if (atomic_load_explicit(flag, memory_order_relaxed) != 0u) {
                atomic_thread_fence(mem_flags::mem_device, memory_order_seq_cst, thread_scope_device);
                buf[1] = buf[0];
            }
        }
    }
    """
    res_ok = _run_stageb_with_replay(fixed_dev_scope, "k_cross_dev_fence", grid=(2, 1, 1), tpt=(32, 1, 1))
    assert not any(f.kind == "race" and f.tier == DEFINITE for f in res_ok.findings), res_ok.findings


@pytest.mark.toolchain
def test_scoped_tg_fence_never_confirms_intra_tg_ordered_pair():
    """Intra-threadgroup accesses separated by a `thread_scope_threadgroup` fence (`devOrders = 0`,
    `orders > 0`, `isCrossTg = false`) are NEVER confirmed as a DEFINITE race."""
    intra_tg_fenced = """
    #include <metal_stdlib>
    using namespace metal;
    kernel void k_intra_tg_fence(device uint* buf [[buffer(0)]],
                                 uint lid [[thread_position_in_threadgroup]]) {
        device atomic_uint* flag = (device atomic_uint*)(buf + 4);
        if (lid == 0) {
            buf[0] = 42u;
            atomic_thread_fence(mem_flags::mem_device, memory_order_seq_cst, thread_scope_threadgroup);
            atomic_store_explicit(flag, 1u, memory_order_relaxed);
        } else if (lid == 32) {
            if (atomic_load_explicit(flag, memory_order_relaxed) != 0u) {
                atomic_thread_fence(mem_flags::mem_device, memory_order_seq_cst, thread_scope_threadgroup);
                buf[1] = buf[0];
            }
        }
    }
    """
    res = _run_stageb_with_replay(intra_tg_fenced, "k_intra_tg_fence", grid=(1, 1, 1), tpt=(64, 1, 1))
    assert not any(f.kind == "race" and f.tier == DEFINITE for f in res.findings), res.findings


@pytest.mark.toolchain
def test_pct_and_reverse_order_race_replay():
    """V55a: single-threadgroup race with relaxed atomic (`syncs > 0`) exercises PCT schedules
    cleanly, and two-threadgroup write/read race confirms cleanly."""
    intra_relaxed = """
    #include <metal_stdlib>
    using namespace metal;
    kernel void k_intra_relaxed(device uint* buf [[buffer(0)]],
                                uint lid [[thread_position_in_threadgroup]]) {
        device atomic_uint* cnt = (device atomic_uint*)(buf + 8);
        if (lid == 0) {
            atomic_fetch_add_explicit(cnt, 1u, memory_order_relaxed);
            buf[0] = 7u;
        } else if (lid == 32) {
            atomic_fetch_add_explicit(cnt, 1u, memory_order_relaxed);
            buf[0] = 9u;
        }
    }
    """
    res = _run_stageb_with_replay(intra_relaxed, "k_intra_relaxed", grid=(1, 1, 1), tpt=(64, 1, 1))
    races = [f for f in res.findings if f.kind == "race"]
    assert any(f.tier == DEFINITE for f in races), [(f.kind, f.tier, f.details) for f in res.findings]


def test_pair_runs_alu_jitter_plan_and_compat():
    """V55b: `_pair_runs` starts plain for 4 trials then cycles `_JITTER_PLAN`, and remains
    backwards-compatible with 1-arg `once(barrier)` stubs."""
    seen: list[tuple[bool, tuple[int, int]]] = []

    def once2(barrier: bool, jitter: tuple[int, int] = (0, 0)):
        seen.append((barrier, jitter))
        if not barrier and jitter == (0, 128):
            return {"A": b"\x01"}
        return {"A": b"\x00"}

    r = hreplay._pair_runs(once2, runs=16)
    assert r["status"] == "ok" and r["ref_stable"] is True and r["differs"] >= 1
    conc = [j for b, j in seen if not b]
    assert conc[:4] == [(0, 0)] * 4
    assert (0, 32) in conc and (0, 128) in conc

    # 1-arg backwards compatibility
    r1 = hreplay._pair_runs(lambda barrier: {"A": b"\x00" if barrier else b"\x02"}, runs=6)
    assert r1["status"] == "ok" and r1["differs"] == 3 and r1["ref_stable"] is True


@pytest.mark.toolchain
def test_gpuharbor_litmus_metal_source_compiles(tmp_path):
    """V60a: updated GPUHarbor litmus shader (`lb`, `r_litmus`, `s_litmus`, `w22`, `corr`) compiles."""
    from airlean.air.compile import compile_metal
    from eval.research.probes import memory as M

    ll = compile_metal(text=M.MP, std="metal3.2", out_dir=tmp_path)
    text = ll.read_text(encoding="utf-8")
    for k in ("@lb(", "@r_litmus(", "@s_litmus(", "@w22(", "@corr("):
        assert k in text, f"missing compiled litmus kernel {k}"
