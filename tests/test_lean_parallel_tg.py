"""Parity tests for parallel threadgroup evaluation (`tg_threads > 1`) in `leaneval`."""
from __future__ import annotations

import json
import subprocess

import numpy as np
import pytest

from air_ref import air_file
from airlean import leanexe, leanstageb
from airlean.dispatch import BufferBinding, Dispatch
from airlean.errors import ToolError
from airlean.hazard.access import run_access
from airlean.runopts import SemOptions
from test_sem_ir import STORE, mod

pytestmark = pytest.mark.lean


@pytest.fixture(scope="module", autouse=True)
def built():
    leanstageb.ready()


def _launch(n_tgs=16, tpt=32, *, out_elems=None, in_elems=None, out_init=None,
            out_bid="B0", in_bid="B1"):
    n = n_tgs * tpt
    out_n = n if out_elems is None else out_elems
    in_n = n if in_elems is None else in_elems
    out_arr = np.zeros(out_n, dtype=np.int32) if out_init is None else np.asarray(out_init, np.int32)
    in_arr = np.arange(1, in_n + 1, dtype=np.int32)
    bufs = [
        BufferBinding(0, out_arr.nbytes, buffer_id=out_bid, data=out_arr.tobytes(), data_valid=True),
        BufferBinding(1, in_arr.nbytes, buffer_id=in_bid, data=in_arr.tobytes(), data_valid=True),
    ]
    return Dispatch(kernel="k", dispatch_kind="threads", grid=(n, 1, 1),
                    threads_per_threadgroup=(tpt, 1, 1), buffers=bufs)


def _finding_view(r):
    return [(f.kind, f.tier, f.line, f.thread, f.other_thread, f.address, f.message, f.details)
            for f in r.findings]


def _assert_stageb_parity(ll, d, *, tg_sample="all"):
    r1 = leanstageb.run_dispatch(ll, d, tg_sample=tg_sample, options=SemOptions(tg_threads=1))
    r4 = leanstageb.run_dispatch(ll, d, tg_sample=tg_sample, options=SemOptions(tg_threads=4))
    assert r1.unsupported is None, r1.unsupported
    assert r4.unsupported is None, r4.unsupported
    assert _finding_view(r4) == _finding_view(r1)
    assert r4.steps == r1.steps
    assert r4.threadgroups_run == r1.threadgroups_run
    assert r4.notes == r1.notes
    return r1, r4


def _assert_raw_memory_parity(ll, d, n_tgs, *, expect_rechecked=False):
    tgs = [(i, 0, 0) for i in range(n_tgs)]
    opt = SemOptions()
    a1 = leanstageb.ask(ll, d, tgs, 0, 2_000_000, opt, 60.0, {"findings_only": True, "tg_threads": 1})
    a4 = leanstageb.ask(ll, d, tgs, 0, 2_000_000, opt, 60.0, {"findings_only": True, "tg_threads": 4})
    assert a1["status"] == "ok" and a4["status"] == "ok"
    assert a1.get("seq_rechecked") is None
    assert bool(a4.get("seq_rechecked")) is expect_rechecked
    assert a4["memory"] == a1["memory"]
    assert a4["findings"] == a1["findings"]
    assert a4["steps"] == a1["steps"]
    assert a4["steps_per_threadgroup"] == a1["steps_per_threadgroup"]
    assert a4["threadgroups"] == a1["threadgroups"]


DISJOINT_CLEAN = """  %q = getelementptr inbounds i32, i32 addrspace(1)* %in, i32 %gid
  %x = load i32, i32 addrspace(1)* %q, align 4
  %v = mul i32 %x, 3
""" + STORE

DISJOINT_OOB_READ = """  %idx = add i32 %gid, 16
  %q = getelementptr inbounds i32, i32 addrspace(1)* %in, i32 %idx
  %v = load i32, i32 addrspace(1)* %q, align 4
""" + STORE

DISJOINT_OOB_WRITE = """  %q = getelementptr inbounds i32, i32 addrspace(1)* %in, i32 %gid
  %v = load i32, i32 addrspace(1)* %q, align 4
  %idx = add i32 %gid, 32
  %p = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %idx
  store i32 %v, i32 addrspace(1)* %p, align 4
  ret void"""

INPLACE_DISJOINT_RMW = """  %p = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %gid
  %cur = load i32, i32 addrspace(1)* %p, align 4
  %q = getelementptr inbounds i32, i32 addrspace(1)* %in, i32 %gid
  %x = load i32, i32 addrspace(1)* %q, align 4
  %v = add i32 %cur, %x
  store i32 %v, i32 addrspace(1)* %p, align 4
  ret void"""

XTG_RACE_WR = """  %slot = and i32 %gid, 7
  %p = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %slot
  %cur = load i32, i32 addrspace(1)* %p, align 4
  %v = add i32 %cur, %gid
  store i32 %v, i32 addrspace(1)* %p, align 4
  ret void"""

XTG_SHARED_READ_WRITABLE = """  %s0 = load i32, i32 addrspace(1)* %out, align 4
  %q = getelementptr inbounds i32, i32 addrspace(1)* %in, i32 %gid
  %x = load i32, i32 addrspace(1)* %q, align 4
  %v = add i32 %s0, %x
  %dst = add i32 %gid, 4
  %p = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %dst
  store i32 %v, i32 addrspace(1)* %p, align 4
  ret void"""


def test_parallel_disjoint_clean():
    # 64 TGs * 32 threads = 2048 ints (8192 bytes, spans multiple 4 KiB overlay pages)
    ll = air_file(mod(DISJOINT_CLEAN))
    d = _launch(n_tgs=64, tpt=32)
    r1, _ = _assert_stageb_parity(ll, d)
    assert r1.findings == []
    assert len(r1.threadgroups_run) == 64
    _assert_raw_memory_parity(ll, d, 64)


def test_parallel_disjoint_oob_read():
    ll = air_file(mod(DISJOINT_OOB_READ))
    d = _launch(n_tgs=16, tpt=16)
    r1, _ = _assert_stageb_parity(ll, d)
    assert [f.kind for f in r1.findings] == ["oob-read"]
    _assert_raw_memory_parity(ll, d, 16, expect_rechecked=True)


def test_parallel_oob_write():
    ll = air_file(mod(DISJOINT_OOB_WRITE))
    d = _launch(n_tgs=16, tpt=16)
    r1, _ = _assert_stageb_parity(ll, d)
    assert [f.kind for f in r1.findings] == ["oob-write"]
    _assert_raw_memory_parity(ll, d, 16, expect_rechecked=True)


def test_parallel_inplace_rmw_disjoint():
    n = 32 * 32
    ll = air_file(mod(INPLACE_DISJOINT_RMW))
    d = _launch(n_tgs=32, tpt=32, out_init=np.arange(100, 100 + n, dtype=np.int32))
    r1, _ = _assert_stageb_parity(ll, d)
    assert r1.findings == []
    _assert_raw_memory_parity(ll, d, 32)


def test_parallel_xtg_race_fallback():
    ll = air_file(mod(XTG_RACE_WR))
    d = _launch(n_tgs=16, tpt=8, out_init=np.arange(1, 129, dtype=np.int32))
    r1, _ = _assert_stageb_parity(ll, d)
    assert any(f.kind == "race" for f in r1.findings)
    _assert_raw_memory_parity(ll, d, 16, expect_rechecked=True)


def test_parallel_shared_readonly_word_on_writable_buffer():
    # Every TG reads out[0] (writable buffer -> tracked in rd.dev) and writes disjoint out[gid + 4]
    n_tgs, tpt = 32, 16
    out_init = np.zeros(n_tgs * tpt + 4, dtype=np.int32)
    out_init[0] = 42
    ll = air_file(mod(XTG_SHARED_READ_WRITABLE))
    d = _launch(n_tgs=n_tgs, tpt=tpt, out_init=out_init)
    r1, _ = _assert_stageb_parity(ll, d)
    assert r1.findings == []
    _assert_raw_memory_parity(ll, d, n_tgs)


@pytest.mark.parametrize("body,out_extra", [
    (DISJOINT_CLEAN, 0),
    (INPLACE_DISJOINT_RMW, 0),
    (XTG_RACE_WR, 0),
    (XTG_SHARED_READ_WRITABLE, 4),
], ids=["disjoint", "inplace-rmw", "xtg-race", "shared-ro-writable"])
def test_parallel_access_sets_parity(body, out_extra):
    n_tgs, tpt = 16, 16
    n = n_tgs * tpt
    ll = air_file(mod(body))
    d = _launch(n_tgs=n_tgs, tpt=tpt, out_elems=n + out_extra,
                out_init=np.arange(1, n + out_extra + 1, dtype=np.int32))
    a1 = run_access(d, 60.0, ll=ll, simd=True, tg_threads=1)
    a4 = run_access(d, 60.0, ll=ll, simd=True, tg_threads=4)
    assert a1.error == "" and a4.error == ""
    assert a4.complete == a1.complete and a4.tgs == a1.tgs
    assert a4.generated == a1.generated and a4.saturated == a1.saturated
    assert a4.uses == a1.uses
    assert a4.simd == a1.simd and a4.simd_dropped == a1.simd_dropped
    assert _finding_view(type("R", (), {"findings": a4.races})()) == _finding_view(
        type("R", (), {"findings": a1.races})())
    for name in ("reads", "writes", "atomics"):
        m1, m4 = getattr(a1, name), getattr(a4, name)
        assert set(m4) == set(m1)
        for bid in m1:
            assert np.array_equal(m4[bid], m1[bid]), f"{name}[{bid}]"
    assert set(a4.final) == set(a1.final)
    for bid in a1.final:
        assert np.array_equal(a4.final[bid][0], a1.final[bid][0])
        assert np.array_equal(a4.final[bid][1], a1.final[bid][1])


def test_leaneval_error_exits_4_and_raises_tool_error(tmp_path, monkeypatch):
    missing = tmp_path / "no-such-case"
    p = subprocess.run([str(leanexe.path("leaneval"))], input=f"{missing}\n",
                       capture_output=True, text=True, check=False)
    assert p.returncode == 4
    ans = json.loads(p.stdout.strip())
    assert ans["status"] == "error"

    ll = air_file(mod(DISJOINT_OOB_READ))
    d = _launch(n_tgs=2, tpt=8)
    monkeypatch.setattr(leanstageb, "ask", lambda *a, **kw: {
        "status": "error", "reason": "parallel-tg definite finding disagreed with sequential recheck"})
    with pytest.raises(ToolError, match="sequential recheck"):
        leanstageb.run_dispatch(ll, d, tg_sample="all", options=SemOptions(tg_threads=4))


def test_dynamic_core_redistribution_allocates_spare_cores():
    """Large multi-TG launches receive spare cores; single-TG launches stay at 1 core;
    as remaining launches drop, later launches receive more cores without oversubscribing."""
    from airlean.analyze import _alloc_tg_threads
    big = _launch(n_tgs=64, tpt=32)
    small = _launch(n_tgs=1, tpt=32)
    assert _alloc_tg_threads(small, in_flight=0, remaining=1, workers=8, cpus=14, used_cores=0) == 1
    # 20 big launches queued on 14 cores / 8 workers: largest gets 7 cores, next 7 get 1 each
    c0 = _alloc_tg_threads(big, in_flight=0, remaining=20, workers=8, cpus=14, used_cores=0)
    assert c0 == 7
    used = c0
    for slot in range(1, 8):
        c = _alloc_tg_threads(big, in_flight=slot, remaining=20 - slot, workers=8, cpus=14, used_cores=used)
        assert c == 1
        used += c
    assert used == 14
    # Tail: only 2 launches left (1 in flight using 1 core) -> new big launch gets 13 cores
    assert _alloc_tg_threads(big, in_flight=1, remaining=2, workers=8, cpus=14, used_cores=1) == 13
    # Last launch alone gets all 14 cores
    assert _alloc_tg_threads(big, in_flight=0, remaining=1, workers=8, cpus=14, used_cores=0) == 14
    # Capped by launch's own TG count
    med = _launch(n_tgs=4, tpt=32)
    assert _alloc_tg_threads(med, in_flight=0, remaining=1, workers=8, cpus=14, used_cores=0) == 4


def test_16384_threadgroups_every_threadgroup_analysed(monkeypatch):
    """A 16,384-threadgroup grid (4x past the old 4096 cap) reaches 'every threadgroup
    analysed with exact inputs: 1' within the time limit, and finds an OOB at TG 10,000."""
    from airlean import analyze, cli, pipeline
    n_tgs = 16384
    ll_clean = air_file(mod(DISJOINT_CLEAN))
    d_clean = _launch(n_tgs=n_tgs, tpt=1)
    monkeypatch.setattr(pipeline, "ll_for_dispatch", lambda d, index, prefer_index=False: (ll_clean, "test"))
    res = analyze.run_pipeline([d_clean], None,
                               analyze.Options(gpu=False, hazard=False, threadgroups="all",
                                               sem_time_limit=60, workers=1, cache=False))
    assert res.coverage.full == 1 and res.coverage.sampled == [] and res.coverage.time_limited == []
    assert "  every threadgroup analysed with exact inputs: 1" in cli.coverage_lines(res.coverage)
    assert res.findings == []
    # Also verify a bug past TG 4096 (at TG 10000) is detected
    body_late = """  %is_late = icmp eq i32 %gid, 10000
  br i1 %is_late, label %bad, label %ok
bad:
  %badp = getelementptr inbounds i32, i32 addrspace(1)* %in, i32 20000
  %badv = load i32, i32 addrspace(1)* %badp, align 4
  br label %ok
ok:
  ret void"""
    ll_bad = air_file(mod(body_late))
    r_bad = leanstageb.run_dispatch(ll_bad, _launch(n_tgs=n_tgs, tpt=1), tg_sample="all",
                                    options=SemOptions(time_limit=60, tg_threads=4))
    assert len(r_bad.threadgroups_run) == n_tgs
    assert any(f.kind == "oob-read" and f.tier == "definite" and f.thread == ((10000, 0, 0), (0, 0, 0))
               for f in r_bad.findings), r_bad.findings
