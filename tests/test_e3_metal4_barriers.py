"""Regression tests for E3: stage-exact, intra-encoder position-exact, and visibility-aware
Metal 4 barriers and fences in CmdOrder / HazardRules."""
from __future__ import annotations

import json
import subprocess
import sys
from pathlib import Path

import pytest
from bindings_ref import trace_rows
from conftest import lean_bin

from airlean import analyze, hazard
from airlean.dispatch import SUSPECT
from airlean.record import record

_DISP = 1 << 27
_BLIT = 1 << 28
_VERTEX = 1 << 0
_BYTE = [0, 1, 0, 1, 0, 0, True, True, 2, 1, 0, 0, 1, 1, 0, 0]


@pytest.fixture(scope="module")
def exe() -> Path:
    return lean_bin("hazardcheck") / "hazardcheck"


def _query(exe: Path, tmp_path: Path, name: str, evs: list, pairs_idx: list[tuple[int, int]]):
    """Run hazardcheck both via Python lean_trace (in-memory) and via Lean Rec/Trace.lean
    (events file), verifying identical verdicts on both paths."""
    rec = tmp_path / f"{name}.jsonl"
    rec.write_text('{"meta":"start","version":2,"format":"2.4","requires":["mtl4-order"]}\n')
    evp = tmp_path / f"{name}.jsonl.events.jsonl"
    evp.write_text("".join(json.dumps(dict(e, pid=1, n=i)) + "\n" for i, e in enumerate(evs)))
    (t,) = hazard.load_traces(evp).values()
    mw = lambda _op, _u: True  # noqa: E731
    ops = t.ops
    u = next(iter(ops[0].bufs))
    order_q = [[ops[i].n, ops[j].n, u] for i, j in pairs_idx]
    race_q = [[ops[i].n, ops[j].n, u, [_BYTE]] for i, j in pairs_idx]
    q_mem = {
        "trace": trace_rows(t, mw, {}),
        "ctx": {"blits": [o.n for o in ops if o.kind != "dispatch"], "icb": [], "mtl4": t.mtl4, "efault": False},
        "order": order_q,
        "race": race_q,
    }
    r = subprocess.run([str(exe)], input=json.dumps(q_mem) + "\n", capture_output=True, text=True, timeout=60)
    assert r.returncode == 0, r.stderr
    ans_mem = json.loads(r.stdout.strip())
    assert "error" not in ans_mem, ans_mem

    # Also verify via Lean's own Rec/Trace.lean reader (`events` path)
    q_rec = {
        "events": [str(rec), 1, 0],
        "trace": {"may_write": [[o.n, u] for o in ops], "mlx": []},
        "order": order_q,
        "race": race_q,
    }
    r2 = subprocess.run([str(exe)], input=json.dumps(q_rec) + "\n", capture_output=True, text=True, timeout=60)
    assert r2.returncode == 0, r2.stderr
    ans_rec = json.loads(r2.stdout.strip())
    assert "error" not in ans_rec, ans_rec
    assert ans_mem["order"] == ans_rec["order"]
    assert ans_mem["race"] == ans_rec["race"]
    return list(zip(ans_mem["order"], ans_mem["race"]))


def _disp(enc: int, cb: int) -> dict:
    return {"ev": "dispatch", "enc": enc, "cb": cb, "bufs": [["x", 9]]}


def _blit(enc: int, cb: int) -> dict:
    return {"ev": "blit", "enc": enc, "cb": cb, "op": "fill", "dst": ["x", 9], "dst_off": 0, "size": 4, "value": 1}


@pytest.mark.lean
def test_intra_encoder_stage_and_visibility_exact(exe, tmp_path):
    """Intra-encoder Metal 4 barriers check exact stage masks, transitive stage chains, and
    cache-flushing visibility (Device=1 or ResourceAlias=2; None=0 stays SUSPECT)."""
    tracked = {"ev": "buffer", "uid": 9, "hazard": "tracked"}

    def intra(ops_and_bars):
        return [tracked, {"ev": "mtl4", "q": 100}, {"ev": "cb", "cb": 1, "q": 0, "unretained": 1, "mtl4": 1},
                {"ev": "enc", "enc": 10, "cb": 1, "kind": "compute", "concurrent": 1, "mtl4": 1},
                *ops_and_bars, {"ev": "end", "enc": 10}, {"ev": "commit", "cb": 1, "q": 100}]

    # Wrong stage (DISP->BLIT or BLIT->DISP) between two dispatches -> unordered + SUSPECT
    assert _query(exe, tmp_path, "intra_d2b", intra([
        _disp(10, 1), {"ev": "barrier", "enc": 10, "after": _DISP, "before": _BLIT, "vis": 1}, _disp(10, 1)
    ]), [(0, 1)]) == [("u", ["u", "concurrent-encoder-partial-barrier", "suspect"])]

    assert _query(exe, tmp_path, "intra_b2d", intra([
        _disp(10, 1), {"ev": "barrier", "enc": 10, "after": _BLIT, "before": _DISP, "vis": 1}, _disp(10, 1)
    ]), [(0, 1)]) == [("u", ["u", "concurrent-encoder-partial-barrier", "suspect"])]

    # Exact stage match: blit -> BLIT->DISP -> dispatch => ordered
    assert _query(exe, tmp_path, "intra_blit_disp", intra([
        _blit(10, 1), {"ev": "barrier", "enc": 10, "after": _BLIT, "before": _DISP, "vis": 1}, _disp(10, 1)
    ]), [(0, 1)])[0][0] == "o"

    # Transitive stage chain: DISP->BLIT followed by BLIT->DISP orders dispatch -> dispatch
    assert _query(exe, tmp_path, "intra_chain_ok", intra([
        _disp(10, 1),
        {"ev": "barrier", "enc": 10, "after": _DISP, "before": _BLIT, "vis": 1},
        {"ev": "barrier", "enc": 10, "after": _BLIT, "before": _DISP, "vis": 1},
        _disp(10, 1),
    ]), [(0, 1)])[0][0] == "o"

    # Reversed stage chain (BLIT->DISP then DISP->BLIT) does NOT order dispatch -> dispatch
    assert _query(exe, tmp_path, "intra_chain_rev", intra([
        _disp(10, 1),
        {"ev": "barrier", "enc": 10, "after": _BLIT, "before": _DISP, "vis": 1},
        {"ev": "barrier", "enc": 10, "after": _DISP, "before": _BLIT, "vis": 1},
        _disp(10, 1),
    ]), [(0, 1)]) == [("u", ["u", "concurrent-encoder-partial-barrier", "suspect"])]

    # Visibility: ResourceAlias (2) orders; None (0) stays unordered + SUSPECT
    assert _query(exe, tmp_path, "intra_vis2", intra([
        _disp(10, 1), {"ev": "barrier", "enc": 10, "after": _DISP, "before": _DISP, "vis": 2}, _disp(10, 1)
    ]), [(0, 1)])[0][0] == "o"
    assert _query(exe, tmp_path, "intra_vis0", intra([
        _disp(10, 1), {"ev": "barrier", "enc": 10, "after": _DISP, "before": _DISP, "vis": 0}, _disp(10, 1)
    ]), [(0, 1)]) == [("u", ["u", "concurrent-encoder-partial-barrier", "suspect"])]


@pytest.mark.lean
def test_q_barrier_position_and_stage_exact(exe, tmp_path):
    """Consumer q_barrier in e2 only orders ops AFTER it in e2; producer q_barrier in e1 only
    orders ops BEFORE it in e1; wrong-stage q_barrier does not order compute dispatches."""
    tracked = {"ev": "buffer", "uid": 9, "hazard": "tracked"}
    base = [tracked, {"ev": "mtl4", "q": 100}, {"ev": "cb", "cb": 1, "q": 0, "unretained": 1, "mtl4": 1}]

    # Consumer q_barrier between B1 and B2 in enc 20: (A, B1) is unordered/SUSPECT, (A, B2) is ordered
    cons_pos = base + [
        {"ev": "enc", "enc": 10, "cb": 1, "kind": "compute", "concurrent": 1, "mtl4": 1}, _disp(10, 1),
        {"ev": "end", "enc": 10},
        {"ev": "enc", "enc": 20, "cb": 1, "kind": "compute", "concurrent": 1, "mtl4": 1},
        _disp(20, 1),
        {"ev": "q_barrier", "enc": 20, "cb": 1, "kind": "consumer", "after": _DISP, "before": _DISP, "vis": 1},
        _disp(20, 1),
        {"ev": "end", "enc": 20}, {"ev": "commit", "cb": 1, "q": 100},
    ]
    res = _query(exe, tmp_path, "cons_pos", cons_pos, [(0, 1), (0, 2)])
    assert res[0] == ("u", ["u", "cross-encoder-mtl4", "suspect"])
    assert res[1][0] == "o"

    # Producer q_barrier between A1 and A2 in enc 10: (A1, B) is ordered, (A2, B) is unordered/SUSPECT
    prod_pos = base + [
        {"ev": "enc", "enc": 10, "cb": 1, "kind": "compute", "concurrent": 1, "mtl4": 1},
        _disp(10, 1),
        {"ev": "q_barrier", "enc": 10, "cb": 1, "kind": "producer", "after": _DISP, "before": _DISP, "vis": 1},
        _disp(10, 1),
        {"ev": "end", "enc": 10},
        {"ev": "enc", "enc": 20, "cb": 1, "kind": "compute", "concurrent": 1, "mtl4": 1}, _disp(20, 1),
        {"ev": "end", "enc": 20}, {"ev": "commit", "cb": 1, "q": 100},
    ]
    res = _query(exe, tmp_path, "prod_pos", prod_pos, [(0, 2), (1, 2)])
    assert res[0][0] == "o"
    assert res[1] == ("u", ["u", "cross-encoder-mtl4", "suspect"])

    # Wrong-stage consumer q_barrier (BLIT->DISP) between two dispatches -> unordered/SUSPECT;
    # between blit and dispatch -> ordered
    qbar_stage_bad = base + [
        {"ev": "enc", "enc": 10, "cb": 1, "kind": "compute", "concurrent": 1, "mtl4": 1}, _disp(10, 1),
        {"ev": "end", "enc": 10},
        {"ev": "enc", "enc": 20, "cb": 1, "kind": "compute", "concurrent": 1, "mtl4": 1},
        {"ev": "q_barrier", "enc": 20, "cb": 1, "kind": "consumer", "after": _BLIT, "before": _DISP, "vis": 1},
        _disp(20, 1), {"ev": "end", "enc": 20}, {"ev": "commit", "cb": 1, "q": 100},
    ]
    assert _query(exe, tmp_path, "qbar_stage_bad", qbar_stage_bad, [(0, 1)]) == [
        ("u", ["u", "cross-encoder-mtl4", "suspect"])]

    qbar_stage_ok = base + [
        {"ev": "enc", "enc": 10, "cb": 1, "kind": "compute", "concurrent": 1, "mtl4": 1}, _blit(10, 1),
        {"ev": "end", "enc": 10},
        {"ev": "enc", "enc": 20, "cb": 1, "kind": "compute", "concurrent": 1, "mtl4": 1},
        {"ev": "q_barrier", "enc": 20, "cb": 1, "kind": "consumer", "after": _BLIT, "before": _DISP, "vis": 1},
        _disp(20, 1), {"ev": "end", "enc": 20}, {"ev": "commit", "cb": 1, "q": 100},
    ]
    assert _query(exe, tmp_path, "qbar_stage_ok", qbar_stage_ok, [(0, 1)])[0][0] == "o"


@pytest.mark.lean
def test_metal4_fence_position_stage_and_chains(exe, tmp_path):
    """Metal 4 fences are position-exact, stage-exact, chain across intermediate encoders in order,
    and compose with queue events."""
    tracked = {"ev": "buffer", "uid": 9, "hazard": "tracked"}
    base = [tracked, {"ev": "mtl4", "q": 100}, {"ev": "cb", "cb": 1, "q": 0, "unretained": 1, "mtl4": 1}]

    # e1: A1, upd(f, DISP), A2 ; e2: B1, wait(f, DISP), B2
    # Only (A1, B2) is ordered; (A1, B1), (A2, B1), (A2, B2) are unordered + SUSPECT
    f_pos = base + [
        {"ev": "enc", "enc": 10, "cb": 1, "kind": "compute", "concurrent": 1, "mtl4": 1},
        _disp(10, 1), {"ev": "fence_update", "enc": 10, "fence": 5, "stages": _DISP}, _disp(10, 1),
        {"ev": "end", "enc": 10},
        {"ev": "enc", "enc": 20, "cb": 1, "kind": "compute", "concurrent": 1, "mtl4": 1},
        _disp(20, 1), {"ev": "fence_wait", "enc": 20, "fence": 5, "stages": _DISP}, _disp(20, 1),
        {"ev": "end", "enc": 20}, {"ev": "commit", "cb": 1, "q": 100},
    ]
    res = _query(exe, tmp_path, "fence_pos", f_pos, [(0, 3), (0, 2), (1, 2), (1, 3)])
    assert res[0][0] == "o"
    for r in res[1:]:
        assert r == ("u", ["u", "cross-encoder-mtl4", "suspect"])

    # Wrong-stage fence: update(BLIT) -> wait(DISP) does NOT order dispatch -> dispatch, DOES order blit -> dispatch
    f_bad = base + [
        {"ev": "enc", "enc": 10, "cb": 1, "kind": "compute", "concurrent": 1, "mtl4": 1},
        _disp(10, 1), {"ev": "fence_update", "enc": 10, "fence": 5, "stages": _BLIT}, {"ev": "end", "enc": 10},
        {"ev": "enc", "enc": 20, "cb": 1, "kind": "compute", "concurrent": 1, "mtl4": 1},
        {"ev": "fence_wait", "enc": 20, "fence": 5, "stages": _DISP}, _disp(20, 1), {"ev": "end", "enc": 20},
        {"ev": "commit", "cb": 1, "q": 100},
    ]
    assert _query(exe, tmp_path, "fence_stage_bad", f_bad, [(0, 1)]) == [
        ("u", ["u", "cross-encoder-mtl4", "suspect"])]

    f_blit = base + [
        {"ev": "enc", "enc": 10, "cb": 1, "kind": "compute", "concurrent": 1, "mtl4": 1},
        _blit(10, 1), {"ev": "fence_update", "enc": 10, "fence": 5, "stages": _BLIT}, {"ev": "end", "enc": 10},
        {"ev": "enc", "enc": 20, "cb": 1, "kind": "compute", "concurrent": 1, "mtl4": 1},
        {"ev": "fence_wait", "enc": 20, "fence": 5, "stages": _DISP}, _disp(20, 1), {"ev": "end", "enc": 20},
        {"ev": "commit", "cb": 1, "q": 100},
    ]
    assert _query(exe, tmp_path, "fence_stage_blit", f_blit, [(0, 1)])[0][0] == "o"

    # Multi-hop fence chain: e1(A, upd f1) -> e2(wait f1, upd f2) -> e3(wait f2, B) => ordered
    f_chain = base + [
        {"ev": "enc", "enc": 10, "cb": 1, "kind": "compute", "concurrent": 1, "mtl4": 1},
        _disp(10, 1), {"ev": "fence_update", "enc": 10, "fence": 5, "stages": _DISP}, {"ev": "end", "enc": 10},
        {"ev": "enc", "enc": 20, "cb": 1, "kind": "compute", "concurrent": 1, "mtl4": 1},
        {"ev": "fence_wait", "enc": 20, "fence": 5, "stages": _DISP},
        {"ev": "fence_update", "enc": 20, "fence": 6, "stages": _DISP}, {"ev": "end", "enc": 20},
        {"ev": "enc", "enc": 30, "cb": 1, "kind": "compute", "concurrent": 1, "mtl4": 1},
        {"ev": "fence_wait", "enc": 30, "fence": 6, "stages": _DISP}, _disp(30, 1), {"ev": "end", "enc": 30},
        {"ev": "commit", "cb": 1, "q": 100},
    ]
    assert _query(exe, tmp_path, "fence_chain_ok", f_chain, [(0, 1)])[0][0] == "o"

    # Reversed wait/update in intermediate encoder e2: upd f2 BEFORE wait f1 => unordered
    f_chain_rev = base + [
        {"ev": "enc", "enc": 10, "cb": 1, "kind": "compute", "concurrent": 1, "mtl4": 1},
        _disp(10, 1), {"ev": "fence_update", "enc": 10, "fence": 5, "stages": _DISP}, {"ev": "end", "enc": 10},
        {"ev": "enc", "enc": 20, "cb": 1, "kind": "compute", "concurrent": 1, "mtl4": 1},
        {"ev": "fence_update", "enc": 20, "fence": 6, "stages": _DISP},
        {"ev": "fence_wait", "enc": 20, "fence": 5, "stages": _DISP}, {"ev": "end", "enc": 20},
        {"ev": "enc", "enc": 30, "cb": 1, "kind": "compute", "concurrent": 1, "mtl4": 1},
        {"ev": "fence_wait", "enc": 30, "fence": 6, "stages": _DISP}, _disp(30, 1), {"ev": "end", "enc": 30},
        {"ev": "commit", "cb": 1, "q": 100},
    ]
    assert _query(exe, tmp_path, "fence_chain_rev", f_chain_rev, [(0, 1)]) == [
        ("u", ["u", "cross-encoder-mtl4", "suspect"])]

    # Mixed Metal 4 fence + queue event across two queues => ordered
    f_plus_ev = [
        tracked, {"ev": "mtl4", "q": 100}, {"ev": "mtl4", "q": 200},
        {"ev": "cb", "cb": 1, "q": 0, "unretained": 1, "mtl4": 1},
        {"ev": "enc", "enc": 10, "cb": 1, "kind": "compute", "concurrent": 1, "mtl4": 1},
        _disp(10, 1), {"ev": "fence_update", "enc": 10, "fence": 5, "stages": _DISP}, {"ev": "end", "enc": 10},
        {"ev": "end", "enc": 10}, {"ev": "commit", "cb": 1, "q": 100},
        {"ev": "cb", "cb": 2, "q": 0, "unretained": 1, "mtl4": 1},
        {"ev": "enc", "enc": 20, "cb": 2, "kind": "compute", "concurrent": 1, "mtl4": 1},
        {"ev": "fence_wait", "enc": 20, "fence": 5, "stages": _DISP}, {"ev": "end", "enc": 20},
        {"ev": "commit", "cb": 2, "q": 100},
        {"ev": "q_signal", "q": 100, "event": 7, "value": 1},
        {"ev": "q_wait", "q": 200, "event": 7, "value": 1},
        {"ev": "cb", "cb": 3, "q": 0, "unretained": 1, "mtl4": 1},
        {"ev": "enc", "enc": 30, "cb": 3, "kind": "compute", "concurrent": 1, "mtl4": 1},
        _disp(30, 3), {"ev": "end", "enc": 30}, {"ev": "commit", "cb": 3, "q": 200},
    ]
    assert _query(exe, tmp_path, "fence_plus_ev", f_plus_ev, [(0, 1)])[0][0] == "o"

    # Vertex-stage fence still unordered/SUSPECT
    f_vert = base + [
        {"ev": "enc", "enc": 10, "cb": 1, "kind": "compute", "concurrent": 1, "mtl4": 1},
        _disp(10, 1), {"ev": "fence_update", "enc": 10, "fence": 5, "stages": _VERTEX}, {"ev": "end", "enc": 10},
        {"ev": "enc", "enc": 20, "cb": 1, "kind": "compute", "concurrent": 1, "mtl4": 1},
        {"ev": "fence_wait", "enc": 20, "fence": 5, "stages": _DISP}, _disp(20, 1), {"ev": "end", "enc": 20},
        {"ev": "commit", "cb": 1, "q": 100},
    ]
    assert _query(exe, tmp_path, "fence_vert", f_vert, [(0, 1)]) == [
        ("u", ["u", "cross-encoder-mtl4", "suspect"])]


_E3_GPU_SCRIPT = r'''
import sys, Metal

dev = Metal.MTLCreateSystemDefaultDevice()
if not hasattr(dev, "newMTL4CommandQueue"):
    sys.exit(0)

src = """
#include <metal_stdlib>
using namespace metal;
kernel void write_a(device uint* x [[buffer(0)]], uint i [[thread_position_in_grid]]) { x[i] = 10u + i; }
kernel void write_b1(device uint* x [[buffer(0)]], uint i [[thread_position_in_grid]]) { x[i] = 20u + i; }
kernel void write_b2(device uint* x [[buffer(0)]], uint i [[thread_position_in_grid]]) { x[i] = 30u + i; }
"""
lib, err = dev.newLibraryWithSource_options_error_(src, None, None)
assert err is None, err
pa, _ = dev.newComputePipelineStateWithFunction_error_(lib.newFunctionWithName_("write_a"), None)
pb1, _ = dev.newComputePipelineStateWithFunction_error_(lib.newFunctionWithName_("write_b1"), None)
pb2, _ = dev.newComputePipelineStateWithFunction_error_(lib.newFunctionWithName_("write_b2"), None)

q = dev.newMTL4CommandQueue()
alloc = dev.newCommandAllocator()
ev = dev.newSharedEvent()
atd = Metal.MTL4ArgumentTableDescriptor.alloc().init()
atd.setMaxBufferBindCount_(2)
at, _ = dev.newArgumentTableWithDescriptor_error_(atd, None)

N = 32
buf = dev.newBufferWithLength_options_(N * 4, Metal.MTLResourceStorageModeShared)
buf.contents().as_buffer(N * 4)[:] = b"\x00" * (N * 4)
at.setAddress_atIndex_(buf.gpuAddress(), 0)

rsd = Metal.MTLResidencySetDescriptor.alloc().init()
rsd.setInitialCapacity_(4)
rs, _ = dev.newResidencySetWithDescriptor_error_(rsd, None)
rs.addAllocation_(buf)
rs.commit()
q.addResidencySet_(rs)

G = Metal.MTLSizeMake(N, 1, 1)
DISP = 1 << 27

cb = dev.newCommandBuffer()
cb.beginCommandBufferWithAllocator_(alloc)

e1 = cb.computeCommandEncoder()
e1.setArgumentTable_(at)
e1.setComputePipelineState_(pa)
e1.dispatchThreads_threadsPerThreadgroup_(G, G)
e1.endEncoding()

e2 = cb.computeCommandEncoder()
e2.setArgumentTable_(at)
# write_b1 is BEFORE consumer q_barrier (unordered w.r.t. write_a); write_b2 is AFTER (ordered)
e2.setComputePipelineState_(pb1)
e2.dispatchThreads_threadsPerThreadgroup_(G, G)
e2.barrierAfterQueueStages_beforeStages_visibilityOptions_(DISP, DISP, 1)
e2.setComputePipelineState_(pb2)
e2.dispatchThreads_threadsPerThreadgroup_(G, G)
e2.endEncoding()

cb.endCommandBuffer()
q.commit_count_([cb], 1)
q.signalEvent_value_(ev, 1)
ev.waitUntilSignaledValue_timeoutMS_(1, 5000)
'''


@pytest.mark.gpu
def test_metal4_gpu_position_exact_q_barrier(tmp_path):
    """End-to-end M4 Pro Metal 4 recording: write_b1 before a consumer q_barrier races with
    write_a (SUSPECT), while write_b2 after the consumer q_barrier is ordered (no race with write_a)."""
    import Metal
    if not hasattr(Metal.MTLCreateSystemDefaultDevice(), "newMTL4CommandQueue"):
        pytest.skip("Metal 4 not available on this host")
    rec = tmp_path / "e3_pos.jsonl"
    ds = record([sys.executable, "-c", _E3_GPU_SCRIPT], rec)
    res = analyze.run_pipeline(ds, rec, analyze.Options(gpu=False, sem=True, hazard=True, preview=True))
    races = [f for f in res.findings if f.kind == "dispatch-race"]
    pairs = {(f.details.get("seq_a"), f.details.get("seq_b")): (f.tier, f.message) for f in races}
    # write_a (seq 0) vs write_b1 (seq 1) is reported as SUSPECT (mispositioned consumer q_barrier)
    assert (0, 1) in pairs and pairs[(0, 1)][0] == SUSPECT, pairs
    assert "write_a" in pairs[(0, 1)][1] and "write_b1" in pairs[(0, 1)][1], pairs[(0, 1)]
    # write_a (seq 0) vs write_b2 (seq 2) is ordered by the consumer q_barrier -> NO race finding!
    assert (0, 2) not in pairs, pairs
