"""Buggy/fixed tests for the Lean fence & ordered-atomic race judge (`Check/SyncRace.lean`).

Exercises the full Stage B (`airlean.lean.stageb`) + witness replay (`airlean-check`) pipeline:
- Buggy kernels with broken synchronization (missing acquire/release, one-sided fence,
  mismatched fence scope, inverted fence order, unrelated ordered flag, thread-scope fence)
  must be promoted to `DEFINITE` and confirmed `VERIFIED` by `airlean-check`.
- Fixed kernels with matching release-acquire atomics or matching-scope fences (including
  barrier+fence chains like `last_block_wide`) must report 0 race findings, and forged
  certificates naming the exact real accesses and allocations must be rejected by
  `airlean-check` as ordered (zero false positives).
- Ambiguous/unmodeled cases (tainted branch before a fence, hardware-unobserved `mem_flags`
  mismatch at device scope) must remain conservatively `SUSPECT` / `cannot check`.
"""
from __future__ import annotations

import gzip
import json
import re
from pathlib import Path
from unittest.mock import patch

import numpy as np
import pytest

from airlean.air.compile import std_supported
from airlean.analyze import Options, run_pipeline
from airlean.dispatch import DEFINITE, SUSPECT, BufferBinding, Dispatch, Finding
from airlean.engine import verify

FIXTURE_LL_GZ = Path(__file__).parents[1] / "fixtures" / "fence_atomic_race_judge_metal41.ll.gz"

pytestmark = [pytest.mark.lean, pytest.mark.toolchain]

HEADER = """#include <metal_stdlib>
using namespace metal;

#define REL_DEV(p, v) atomic_store_explicit(p, v, memory_order_release, mem_flags::mem_device)
#define ACQ_DEV(p) atomic_load_explicit(p, memory_order_acquire, mem_flags::mem_device)
#define REL_TG(p, v) atomic_store_explicit(p, v, memory_order_release, mem_flags::mem_threadgroup)
#define ACQ_TG(p) atomic_load_explicit(p, memory_order_acquire, mem_flags::mem_threadgroup)
#define RLX_ST(p, v) atomic_store_explicit(p, v, memory_order_relaxed)
#define RLX_LD(p) atomic_load_explicit(p, memory_order_relaxed)
#define DEV_FENCE() atomic_thread_fence(mem_flags::mem_device, memory_order_seq_cst, thread_scope_device)
#define TG_FENCE_TG() atomic_thread_fence(mem_flags::mem_threadgroup, memory_order_seq_cst, thread_scope_threadgroup)
#define TG_FENCE_DEV() atomic_thread_fence(mem_flags::mem_device, memory_order_seq_cst, thread_scope_threadgroup)
"""

KERNELS = HEADER + """
// ---- Cross-TG buggy variants (must be DEFINITE & VERIFIED) ----

kernel void mp_fence_writer_only(device int* data [[buffer(0)]], device atomic_int* flag [[buffer(1)]],
                                 device int* out [[buffer(2)]], uint tg [[threadgroup_position_in_grid]],
                                 uint l [[thread_position_in_threadgroup]]) {
    if (l != 0) return;
    if (tg == 0) { data[0] = 42; DEV_FENCE(); RLX_ST(flag, 1); }
    else { while (RLX_LD(flag) != 1) {} out[0] = data[0]; }
}

kernel void mp_fence_reader_only(device int* data [[buffer(0)]], device atomic_int* flag [[buffer(1)]],
                                 device int* out [[buffer(2)]], uint tg [[threadgroup_position_in_grid]],
                                 uint l [[thread_position_in_threadgroup]]) {
    if (l != 0) return;
    if (tg == 0) { data[0] = 42; RLX_ST(flag, 1); }
    else { while (RLX_LD(flag) != 1) {} DEV_FENCE(); out[0] = data[0]; }
}

kernel void mp_missing_acq(device int* data [[buffer(0)]], device atomic_int* flag [[buffer(1)]],
                           device int* out [[buffer(2)]], uint tg [[threadgroup_position_in_grid]],
                           uint l [[thread_position_in_threadgroup]]) {
    if (l != 0) return;
    if (tg == 0) { data[0] = 42; REL_DEV(flag, 1); }
    else { while (RLX_LD(flag) != 1) {} out[0] = data[0]; }
}

kernel void mp_missing_rel(device int* data [[buffer(0)]], device atomic_int* flag [[buffer(1)]],
                           device int* out [[buffer(2)]], uint tg [[threadgroup_position_in_grid]],
                           uint l [[thread_position_in_threadgroup]]) {
    if (l != 0) return;
    if (tg == 0) { data[0] = 42; RLX_ST(flag, 1); }
    else { while (ACQ_DEV(flag) != 1) {} out[0] = data[0]; }
}

kernel void mp_wrong_scope_both(device int* data [[buffer(0)]], device atomic_int* flag [[buffer(1)]],
                                device int* out [[buffer(2)]], uint tg [[threadgroup_position_in_grid]],
                                uint l [[thread_position_in_threadgroup]]) {
    if (l != 0) return;
    if (tg == 0) { data[0] = 42; TG_FENCE_TG(); RLX_ST(flag, 1); }
    else { while (RLX_LD(flag) != 1) {} TG_FENCE_TG(); out[0] = data[0]; }
}

kernel void mp_wrong_scope_mixed(device int* data [[buffer(0)]], device atomic_int* flag [[buffer(1)]],
                                 device int* out [[buffer(2)]], uint tg [[threadgroup_position_in_grid]],
                                 uint l [[thread_position_in_threadgroup]]) {
    if (l != 0) return;
    if (tg == 0) { data[0] = 42; DEV_FENCE(); RLX_ST(flag, 1); }
    else { while (RLX_LD(flag) != 1) {} TG_FENCE_DEV(); out[0] = data[0]; }
}

kernel void mp_inverted_order_fence(device int* data [[buffer(0)]], device atomic_int* flag [[buffer(1)]],
                                    device int* out [[buffer(2)]], uint tg [[threadgroup_position_in_grid]],
                                    uint l [[thread_position_in_threadgroup]]) {
    if (l != 0) return;
    if (tg == 0) {
        data[0] = 42;
        atomic_thread_fence(mem_flags::mem_device, memory_order_acquire, thread_scope_device);
        RLX_ST(flag, 1);
    } else {
        while (RLX_LD(flag) != 1) {}
        atomic_thread_fence(mem_flags::mem_device, memory_order_release, thread_scope_device);
        out[0] = data[0];
    }
}

kernel void mp_unrelated_flag_relacq(device int* data [[buffer(0)]], device atomic_int* flags [[buffer(1)]],
                                     device int* out [[buffer(2)]], uint tg [[threadgroup_position_in_grid]],
                                     uint l [[thread_position_in_threadgroup]]) {
    if (l != 0) return;
    if (tg == 0) {
        data[0] = 42;
        REL_DEV(&flags[1], 1);
        RLX_ST(&flags[0], 1);
    } else {
        while (RLX_LD(&flags[0]) != 1) {}
        int dummy = ACQ_DEV(&flags[2]);
        out[0] = data[0] + dummy;
    }
}

// ---- Intra-TG buggy variants (must be DEFINITE & VERIFIED) ----

kernel void intra_tg_missing_acq(device int* out [[buffer(0)]], uint l [[thread_position_in_threadgroup]]) {
    threadgroup int data[1];
    threadgroup atomic_int flag;
    if (l == 0) RLX_ST(&flag, 0);
    threadgroup_barrier(mem_flags::mem_threadgroup);
    if (l == 0) { data[0] = 42; TG_FENCE_TG(); RLX_ST(&flag, 1); }
    else if (l == 32) { while (RLX_LD(&flag) != 1) {} out[0] = data[0]; }
}

kernel void intra_tg_missing_rel(device int* out [[buffer(0)]], uint l [[thread_position_in_threadgroup]]) {
    threadgroup int data[1];
    threadgroup atomic_int flag;
    if (l == 0) RLX_ST(&flag, 0);
    threadgroup_barrier(mem_flags::mem_threadgroup);
    if (l == 0) { data[0] = 42; RLX_ST(&flag, 1); }
    else if (l == 32) { while (RLX_LD(&flag) != 1) {} TG_FENCE_TG(); out[0] = data[0]; }
}

kernel void intra_tg_thread_scope(device int* out [[buffer(0)]], uint l [[thread_position_in_threadgroup]]) {
    threadgroup int data[1];
    threadgroup atomic_int flag;
    if (l == 0) RLX_ST(&flag, 0);
    threadgroup_barrier(mem_flags::mem_threadgroup);
    if (l == 0) {
        data[0] = 42;
        atomic_thread_fence(mem_flags::mem_threadgroup, memory_order_seq_cst, thread_scope_thread);
        RLX_ST(&flag, 1);
    } else if (l == 32) {
        while (RLX_LD(&flag) != 1) {}
        atomic_thread_fence(mem_flags::mem_threadgroup, memory_order_seq_cst, thread_scope_thread);
        out[0] = data[0];
    }
}

// ---- Fixed variants (0 findings, forged certs must NOT be verified) ----

kernel void mp_relacq_fixed(device int* data [[buffer(0)]], device atomic_int* flag [[buffer(1)]],
                            device int* out [[buffer(2)]], uint tg [[threadgroup_position_in_grid]],
                            uint l [[thread_position_in_threadgroup]]) {
    if (l != 0) return;
    if (tg == 0) { data[0] = 42; REL_DEV(flag, 1); }
    else { while (ACQ_DEV(flag) != 1) {} out[0] = data[0]; }
}

kernel void mp_fence_fixed(device int* data [[buffer(0)]], device atomic_int* flag [[buffer(1)]],
                           device int* out [[buffer(2)]], uint tg [[threadgroup_position_in_grid]],
                           uint l [[thread_position_in_threadgroup]]) {
    if (l != 0) return;
    if (tg == 0) { data[0] = 42; DEV_FENCE(); RLX_ST(flag, 1); }
    else { while (RLX_LD(flag) != 1) {} DEV_FENCE(); out[0] = data[0]; }
}

kernel void mp_barrier_relacq_fixed(device int* data [[buffer(0)]], device atomic_int* flag [[buffer(1)]],
                                    device int* out [[buffer(2)]], uint tg [[threadgroup_position_in_grid]],
                                    uint l [[thread_position_in_threadgroup]]) {
    threadgroup int ok;
    if (tg == 0) {
        data[l] = int(l) + 1;
        threadgroup_barrier(mem_flags::mem_device);
        if (l == 0) REL_DEV(flag, 1);
    } else {
        if (l == 0) ok = ACQ_DEV(flag);
        threadgroup_barrier(mem_flags::mem_device | mem_flags::mem_threadgroup);
        if (ok == 1) out[l] = data[l];
    }
}

kernel void intra_tg_fence_fixed(device int* out [[buffer(0)]], uint l [[thread_position_in_threadgroup]]) {
    threadgroup int data[1];
    threadgroup atomic_int flag;
    if (l == 0) RLX_ST(&flag, 0);
    threadgroup_barrier(mem_flags::mem_threadgroup);
    if (l == 0) { data[0] = 42; TG_FENCE_TG(); RLX_ST(&flag, 1); }
    else if (l == 32) { while (RLX_LD(&flag) != 1) {} TG_FENCE_TG(); out[0] = data[0]; }
}

kernel void intra_tg_relacq_fixed(device int* out [[buffer(0)]], uint l [[thread_position_in_threadgroup]]) {
    threadgroup int data[1];
    threadgroup atomic_int flag;
    if (l == 0) RLX_ST(&flag, 0);
    threadgroup_barrier(mem_flags::mem_threadgroup);
    if (l == 0) { data[0] = 42; REL_TG(&flag, 1); }
    else if (l == 32) { while (ACQ_TG(&flag) != 1) {} out[0] = data[0]; }
}

kernel void last_block_wide_fixed(device int* partial [[buffer(0)]], device atomic_int* count [[buffer(1)]],
                                  device int* out [[buffer(2)]], uint tg [[threadgroup_position_in_grid]],
                                  uint ntg [[threadgroups_per_grid]], uint l [[thread_position_in_threadgroup]]) {
    threadgroup bool last;
    partial[tg * 32 + l] = int(tg) + 1;
    DEV_FENCE();
    threadgroup_barrier(mem_flags::mem_device);
    if (l == 0) last = atomic_fetch_add_explicit(count, 1, memory_order_relaxed) == int(ntg) - 1;
    threadgroup_barrier(mem_flags::mem_threadgroup);
    if (last) {
        DEV_FENCE();
        int s = 0;
        for (uint i = 0; i < ntg; ++i) s += partial[i * 32 + l];
        out[l] = s;
    }
}

// ---- Conservative/ambiguous cases (must remain SUSPECT / cannot check) ----

kernel void tainted_branch_before_fence(device int* data [[buffer(0)]], device atomic_int* flag [[buffer(1)]],
                                        device int* out [[buffer(2)]], device const int* idx [[buffer(3)]],
                                        uint tg [[threadgroup_position_in_grid]],
                                        uint l [[thread_position_in_threadgroup]]) {
    threadgroup int tg_cond[2];
    if (l == 1) tg_cond[1] = 1;
    threadgroup_barrier(mem_flags::mem_threadgroup);
    if (l != 0) return;
    if (tg == 0) {
        data[0] = 42;
        if (tg_cond[idx[0]] != 0) DEV_FENCE();
        RLX_ST(flag, 1);
    } else {
        while (RLX_LD(flag) != 1) {}
        DEV_FENCE();
        out[0] = data[0];
    }
}

kernel void cond_fence_on_input(device int* data [[buffer(0)]], device atomic_int* flag [[buffer(1)]],
                                device int* out [[buffer(2)]], device const int* cond [[buffer(3)]],
                                uint tg [[threadgroup_position_in_grid]],
                                uint l [[thread_position_in_threadgroup]]) {
    if (l != 0) return;
    if (tg == 0) {
        data[0] = 42;
        if (cond[0] != 0) DEV_FENCE();
        RLX_ST(flag, 1);
    } else {
        while (RLX_LD(flag) != 1) {}
        DEV_FENCE();
        out[0] = data[0];
    }
}

kernel void wrong_memflags_dev_scope(device int* data [[buffer(0)]], device atomic_int* flag [[buffer(1)]],
                                     device int* out [[buffer(2)]], uint tg [[threadgroup_position_in_grid]],
                                     uint l [[thread_position_in_threadgroup]]) {
    if (l != 0) return;
    if (tg == 0) {
        data[0] = 42;
        atomic_thread_fence(mem_flags::mem_threadgroup, memory_order_seq_cst, thread_scope_device);
        RLX_ST(flag, 1);
    } else {
        while (RLX_LD(flag) != 1) {}
        atomic_thread_fence(mem_flags::mem_threadgroup, memory_order_seq_cst, thread_scope_device);
        out[0] = data[0];
    }
}
"""


def _buf(idx: int, arr: np.ndarray) -> BufferBinding:
    raw = np.ascontiguousarray(arr).tobytes()
    return BufferBinding(index=idx, length=len(raw), buffer_id=f"0x{idx + 1:x}",
                         alloc_length=len(raw), data=raw, data_valid=True)


def _fixture_ll(tmp_path: Path) -> Path:
    out = tmp_path / "fence_atomic_race_judge_metal41.ll"
    if not out.exists():
        out.write_bytes(gzip.decompress(FIXTURE_LL_GZ.read_bytes()))
    return out


def _run(tmp_path: Path, kernel: str, *, grid=(2, 1, 1), tpt=(32, 1, 1), bufs=None):
    if bufs is None:
        bufs = [_buf(0, np.zeros(128, np.int32)), _buf(1, np.zeros(8, np.int32)),
                _buf(2, np.zeros(128, np.int32))]
    d = Dispatch(
        kernel=kernel,
        library_kind="source",
        source=KERNELS,
        compile_options={"language_version": "metal4.1"},
        dispatch_kind="threadgroups",
        grid=grid,
        threads_per_threadgroup=tpt,
        pid=1,
        seq=0,
        buffers=bufs,
    )
    rec = tmp_path / f"{kernel}.jsonl"
    rec.write_text(d.to_json() + "\n", encoding="utf-8")
    # Tag the synthetic recording with a validated Apple9 build so cross-TG relaxed-flag
    # hardware-profile gating is deterministic even on paravirtual/non-Apple9 CI hosts.
    Path(f"{rec}.meta.jsonl").write_text(
        json.dumps({
            "phase": "start",
            "env": {"gpu_family": "Apple9", "macos": "27.2", "macos_build": "26B123", "gpu": "Apple M4 Pro"},
        }) + "\n",
        encoding="utf-8",
    )
    if std_supported("metal4.1"):
        res = run_pipeline([d], rec, Options(gpu=False, hazard=False, workers=1))
    else:
        ll = _fixture_ll(tmp_path)
        with patch("airlean.air.compile.compile_runtime_metal", return_value=ll):
            res = run_pipeline([d], rec, Options(gpu=False, hazard=False, workers=1))
    return d, rec, res


def _fn_lines(ll_text: str, kernel: str) -> list[tuple[int, str]]:
    out: list[tuple[int, str]] = []
    in_fn = False
    for idx, line in enumerate(ll_text.splitlines(), 1):
        if f"@{kernel}(" in line and line.lstrip().startswith("define "):
            in_fn = True
        if in_fn:
            out.append((idx, line))
            if line.strip() == "}":
                break
    return out


@pytest.mark.parametrize("kernel", [
    "mp_fence_writer_only",
    "mp_fence_reader_only",
    "mp_missing_acq",
    "mp_missing_rel",
    "mp_wrong_scope_both",
    "mp_wrong_scope_mixed",
    "mp_inverted_order_fence",
    "mp_unrelated_flag_relacq",
])
def test_cross_tg_unordered_sync_races_are_definite_and_verified(tmp_path, kernel):
    _, _, res = _run(tmp_path, kernel, grid=(2, 1, 1), tpt=(32, 1, 1))
    races = [f for f in res.findings if f.kind == "race"]
    assert races, res.findings
    assert any(
        f.tier == DEFINITE and str((f.details or {}).get("lean", "")).startswith("verified: replay:")
        for f in races
    ), [(f.kind, f.tier, f.details) for f in races]


@pytest.mark.parametrize("kernel", [
    "intra_tg_missing_acq",
    "intra_tg_missing_rel",
    "intra_tg_thread_scope",
])
def test_intra_tg_unordered_sync_races_are_definite_and_verified(tmp_path, kernel):
    bufs = [_buf(0, np.zeros(64, np.int32))]
    _, _, res = _run(tmp_path, kernel, grid=(1, 1, 1), tpt=(64, 1, 1), bufs=bufs)
    races = [f for f in res.findings if f.kind == "race"]
    assert races, res.findings
    assert any(
        f.tier == DEFINITE and str((f.details or {}).get("lean", "")).startswith("verified: replay:")
        for f in races
    ), [(f.kind, f.tier, f.details) for f in races]


@pytest.mark.parametrize("kernel,grid,tpt,wit_tg,wit_th,oth_tg,oth_th,rule,is_tg_mem,allow_suspect", [
    ("mp_relacq_fixed", (2, 1, 1), (32, 1, 1), (1, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), "race-device", False, False),
    ("mp_fence_fixed", (2, 1, 1), (32, 1, 1), (1, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), "race-device", False, False),
    ("mp_barrier_relacq_fixed", (2, 1, 1), (32, 1, 1), (1, 0, 0), (5, 0, 0), (0, 0, 0), (5, 0, 0), "race-device", False, False),
    ("intra_tg_fence_fixed", (1, 1, 1), (64, 1, 1), (0, 0, 0), (32, 0, 0), (0, 0, 0), (0, 0, 0), "race-threadgroup", True, False),
    ("intra_tg_relacq_fixed", (1, 1, 1), (64, 1, 1), (0, 0, 0), (32, 0, 0), (0, 0, 0), (0, 0, 0), "race-threadgroup", True, False),
    ("last_block_wide_fixed", (2, 1, 1), (32, 1, 1), (1, 0, 0), (5, 0, 0), (0, 0, 0), (5, 0, 0), "race-device", False, True),
])
def test_properly_synchronized_kernels_have_zero_fp_and_reject_forged_certs(
    tmp_path, kernel, grid, tpt, wit_tg, wit_th, oth_tg, oth_th, rule, is_tg_mem, allow_suspect
):
    bufs = [_buf(0, np.zeros(64, np.int32))] if is_tg_mem else None
    d, rec, res = _run(tmp_path, kernel, grid=grid, tpt=tpt, bufs=bufs)
    if allow_suspect:
        assert not [f for f in res.findings if f.kind == "race" and f.tier == DEFINITE], res.findings
    else:
        assert not [f for f in res.findings if f.kind == "race"], res.findings

    # Forge a DEFINITE race certificate naming the exact store/load lines and real allocation name:
    # `airlean-check` must prove the pair ordered (never VERIFIED, and not merely noAccess).
    air_path = next(iter(res.air.values()))
    ll_text = Path(air_path).read_text(encoding="utf-8")
    lines = _fn_lines(ll_text, kernel)
    if is_tg_mem:
        st_line, st_txt = next((n, ln) for n, ln in lines if "store i32" in ln and "addrspace(3)" in ln)
        ld_line, _ = next((n, ln) for n, ln in lines if "= load i32" in ln and "addrspace(3)" in ln)
        m = re.search(r"@([A-Za-z0-9_$.]+)", st_txt)
        assert m, st_txt
        addr = f"threadgroup global @{m.group(1)} (size 4) +0"
    else:
        st_line = next(n for n, ln in lines if "store i32" in ln and "addrspace(1)" in ln)
        ld_line = next(n for n, ln in lines if "= load i32" in ln and "addrspace(1)" in ln)
        addr = "buffer(0) 'data' (size 512) +0"

    forged = Finding(
        kind="race", tier=DEFINITE, kernel=kernel, message="forged synced race",
        line=ld_line, thread=(wit_tg, wit_th), other_thread=(oth_tg, oth_th),
        address=addr, details={"source": "sem", "rule": rule, "other_line": st_line},
    )
    cert = verify.certificate(
        forged, d, d, air_path, rec,
        verify.dispatch_lines(rec, {d.key()}).get(d.key()),
    )
    cpath = tmp_path / f"{kernel}.forged.cert.json"
    cpath.write_text(json.dumps(cert), encoding="utf-8")
    verdict, why = verify.lean_check(cpath)
    assert verdict == verify.UNCHECKED, (kernel, verdict, why)
    assert "ordered by barriers, fences or atomics" in why, (kernel, verdict, why)


def test_tainted_branch_before_fence_stays_suspect_not_verified(tmp_path):
    """A branch on uninitialised memory before a fence stops the witness thread before completion,
    so `airlean-check` must conservatively return `cannot check` (zero false positives)."""
    bufs = [
        _buf(0, np.zeros(128, np.int32)),
        _buf(1, np.zeros(8, np.int32)),
        _buf(2, np.zeros(128, np.int32)),
        _buf(3, np.zeros(4, np.int32)),  # idx[0] == 0 selects uninitialised tg_cond[0]
    ]
    d, rec, res = _run(tmp_path, "tainted_branch_before_fence", grid=(2, 1, 1), tpt=(32, 1, 1), bufs=bufs)
    assert not any(f.kind == "race" and f.tier == DEFINITE for f in res.findings), res.findings

    air_path = next(iter(res.air.values()))
    ll_text = Path(air_path).read_text(encoding="utf-8")
    lines = _fn_lines(ll_text, "tainted_branch_before_fence")
    assert sum(1 for _, ln in lines if "air.atomic.fence" in ln) >= 2, lines
    st_line = next(n for n, ln in lines if "store i32 42" in ln and "addrspace(1)" in ln)
    ld_line = next(n for n, ln in lines if "= load i32" in ln and "addrspace(1)" in ln)
    forged = Finding(
        kind="race", tier=DEFINITE, kernel="tainted_branch_before_fence",
        message="forged tainted-fence race", line=ld_line,
        thread=((1, 0, 0), (0, 0, 0)), other_thread=((0, 0, 0), (0, 0, 0)),
        address="buffer(0) 'data' (size 512) +0",
        details={"source": "sem", "rule": "race-device", "other_line": st_line},
    )
    cert = verify.certificate(
        forged, d, d, air_path, rec,
        verify.dispatch_lines(rec, {d.key()}).get(d.key()),
    )
    cpath = tmp_path / "tainted_fence.cert.json"
    cpath.write_text(json.dumps(cert), encoding="utf-8")
    verdict, why = verify.lean_check(cpath)
    assert verdict == verify.UNCHECKED, (verdict, why)


def test_inexact_input_with_conditional_fence_stays_suspect(tmp_path):
    """When inputs are generated/inexact (`data_valid=False`), a conditional fence must NOT be
    promoted to VERIFIED — `airlean-check` conservatively returns `cannot check`."""
    inexact_cond = BufferBinding(
        index=3, length=16, buffer_id="0x4", alloc_length=16,
        data=b"\x00" * 16, data_valid=False,
    )
    bufs = [
        _buf(0, np.zeros(128, np.int32)),
        _buf(1, np.zeros(8, np.int32)),
        _buf(2, np.zeros(128, np.int32)),
        inexact_cond,
    ]
    d, rec, res = _run(tmp_path, "cond_fence_on_input", grid=(2, 1, 1), tpt=(32, 1, 1), bufs=bufs)
    assert not any(f.kind == "race" and f.tier == DEFINITE for f in res.findings), res.findings

    air_path = next(iter(res.air.values()))
    ll_text = Path(air_path).read_text(encoding="utf-8")
    lines = _fn_lines(ll_text, "cond_fence_on_input")
    st_line = next(n for n, ln in lines if "store i32 42" in ln and "addrspace(1)" in ln)
    ld_line = next(n for n, ln in lines if "= load i32" in ln and "addrspace(1)" in ln)
    forged = Finding(
        kind="race", tier=DEFINITE, kernel="cond_fence_on_input",
        message="forged inexact-cond-fence race", line=ld_line,
        thread=((1, 0, 0), (0, 0, 0)), other_thread=((0, 0, 0), (0, 0, 0)),
        address="buffer(0) 'data' (size 512) +0",
        details={"source": "sem", "rule": "race-device", "other_line": st_line},
    )
    cert = verify.certificate(
        forged, d, d, air_path, rec,
        verify.dispatch_lines(rec, {d.key()}).get(d.key()),
    )
    cpath = tmp_path / "inexact_cond_fence.cert.json"
    cpath.write_text(json.dumps(cert), encoding="utf-8")
    verdict, why = verify.lean_check(cpath)
    assert verdict == verify.UNCHECKED, (verdict, why)


def test_wrong_memflags_at_device_scope_stays_suspect(tmp_path):
    """`mem_flags::mem_threadgroup` at `thread_scope_device` on device memory was not observed
    to fail on M4 hardware (`docs/apple-gpu.md`), so both Stage B and `airlean-check` keep it
    conservatively SUSPECT / `cannot check`."""
    d, rec, res = _run(tmp_path, "wrong_memflags_dev_scope", grid=(2, 1, 1), tpt=(32, 1, 1))
    races = [f for f in res.findings if f.kind == "race"]
    assert races and all(f.tier == SUSPECT for f in races), res.findings

    f0 = races[0]
    forged = Finding(
        kind="race", tier=DEFINITE, kernel="wrong_memflags_dev_scope",
        message="forged memflags race", line=f0.line,
        thread=f0.thread, other_thread=f0.other_thread,
        address=f0.address, details={**(f0.details or {}), "source": "sem", "rule": "race-device"},
    )
    cert = verify.certificate(
        forged, d, d, next(iter(res.air.values())), rec,
        verify.dispatch_lines(rec, {d.key()}).get(d.key()),
    )
    cpath = tmp_path / "wrong_memflags.cert.json"
    cpath.write_text(json.dumps(cert), encoding="utf-8")
    verdict, why = verify.lean_check(cpath)
    assert verdict == verify.UNCHECKED, (verdict, why)
    assert "ordered by barriers, fences or atomics" in why, (verdict, why)
