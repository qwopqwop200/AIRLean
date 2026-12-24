"""Wave 1 regression tests for:
- Item 1.1: exact atomic-vs-atomic scope/location/size exemption (`SyncRace.atomicSyncExempt`),
- Item 2.1: dual topological order O(1) non-reachability (`CmdOrder.DualRank`),
- Item 2.2: 64-bit batched multi-source reachability (`SyncRace.reachOverHbBatch`).
"""
from __future__ import annotations

import json
import subprocess
from pathlib import Path

import numpy as np
import pytest
from bindings_ref import fence_ops, trace_rows
from conftest import lean_bin

from airlean import hazard
from airlean.analyze import Options, run_pipeline
from airlean.dispatch import DEFINITE, BufferBinding, Dispatch, Finding
from airlean.engine import verify

LEAN_DIR = Path(__file__).resolve().parents[2] / "lean"

pytestmark = pytest.mark.lean


@pytest.fixture(scope="module")
def hazardcheck_exe() -> Path:
    return lean_bin("hazardcheck") / "hazardcheck"


def _ask_hazard(exe: Path, qs: list[dict]) -> list[dict]:
    r = subprocess.run(
        [str(exe)],
        input="".join(json.dumps(q) + "\n" for q in qs),
        capture_output=True,
        text=True,
        timeout=300,
    )
    assert r.returncode == 0, r.stderr
    out = [json.loads(line) for line in r.stdout.splitlines()]
    assert len(out) == len(qs) and not any("error" in o for o in out), out[:3]
    return out


def _run_lean_stdin(snippet: str) -> str:
    lean_bin("AIRLean")
    r = subprocess.run(
        ["lake", "env", "lean", "--stdin"],
        input=snippet,
        cwd=LEAN_DIR,
        capture_output=True,
        text=True,
        timeout=300,
    )
    assert r.returncode == 0, r.stdout + "\n" + r.stderr
    return r.stdout


def test_hazardcheck_concurrent_independent_encoders(hazardcheck_exe, tmp_path):
    """Concurrent independent encoders across queues and forked fence branches must remain
    unordered (`u`) while fence-ordered chains remain ordered (`o`) in `hazardcheck`."""
    # Exact RAW witness byte (values 1 vs 2)
    witness_byte = [0, 1, 0, 1, 0, 0, True, True, 2, 1, 0, 0, 1, 1, 1, 1]
    op = lambda enc, cb: {"ev": "dispatch", "enc": enc, "cb": cb, "bufs": [["x", 9]]}  # noqa: E731

    # Queue 100 (untracked buffer 9):
    #   enc 10 -> fence 1 -> enc 20 -> fence 2 -> enc 30
    #   enc 10 -> fence 3 -> enc 40 -> fence 4 -> enc 50
    # Queue 200 (independent queue):
    #   enc 60 (concurrent with everything on queue 100)
    evs = [
        {"ev": "buffer", "uid": 9, "hazard": "untracked"},
        {"ev": "cb", "cb": 1, "q": 100, "unretained": 1},
        {"ev": "enc", "enc": 10, "cb": 1, "kind": "compute", "concurrent": 0},
        op(10, 1),
        {"ev": "fence_update", "enc": 10, "fence": 1},
        {"ev": "fence_update", "enc": 10, "fence": 3},
        {"ev": "end", "enc": 10},
        {"ev": "commit", "cb": 1},
        {"ev": "cb", "cb": 2, "q": 100, "unretained": 1},
        {"ev": "enc", "enc": 20, "cb": 2, "kind": "compute", "concurrent": 0},
        {"ev": "fence_wait", "enc": 20, "fence": 1},
        op(20, 2),
        {"ev": "fence_update", "enc": 20, "fence": 2},
        {"ev": "end", "enc": 20},
        {"ev": "commit", "cb": 2},
        {"ev": "cb", "cb": 3, "q": 100, "unretained": 1},
        {"ev": "enc", "enc": 40, "cb": 3, "kind": "compute", "concurrent": 0},
        {"ev": "fence_wait", "enc": 40, "fence": 3},
        op(40, 3),
        {"ev": "fence_update", "enc": 40, "fence": 4},
        {"ev": "end", "enc": 40},
        {"ev": "commit", "cb": 3},
        {"ev": "cb", "cb": 4, "q": 100, "unretained": 1},
        {"ev": "enc", "enc": 30, "cb": 4, "kind": "compute", "concurrent": 0},
        {"ev": "fence_wait", "enc": 30, "fence": 2},
        op(30, 4),
        {"ev": "end", "enc": 30},
        {"ev": "commit", "cb": 4},
        {"ev": "cb", "cb": 5, "q": 100, "unretained": 1},
        {"ev": "enc", "enc": 50, "cb": 5, "kind": "compute", "concurrent": 0},
        {"ev": "fence_wait", "enc": 50, "fence": 4},
        op(50, 5),
        {"ev": "end", "enc": 50},
        {"ev": "commit", "cb": 5},
        {"ev": "cb", "cb": 6, "q": 200, "unretained": 1},
        {"ev": "enc", "enc": 60, "cb": 6, "kind": "compute", "concurrent": 0},
        op(60, 6),
        {"ev": "end", "enc": 60},
        {"ev": "commit", "cb": 6},
    ]
    p = tmp_path / "dual_rank_fork.events.jsonl"
    p.write_text("".join(json.dumps(dict(e, pid=1, n=i)) + "\n" for i, e in enumerate(evs)), encoding="utf-8")
    (t,) = hazard.load_traces(p).values()
    mw = lambda _op, _u: True  # noqa: E731
    by_enc = {o.enc: o for o in t.ops}

    ordered_pairs = [(10, 20), (10, 30), (10, 40), (10, 50), (20, 30), (40, 50)]
    unordered_pairs = [(20, 40), (20, 50), (40, 30), (30, 50), (10, 60), (20, 60), (40, 60), (30, 60), (50, 60)]
    all_pairs = ordered_pairs + unordered_pairs

    q = {
        "trace": trace_rows(t, mw, {}),
        "fence_ops": fence_ops({}),
        "ctx": {"blits": [], "icb": [], "mtl4": False, "efault": False},
        "order": [[by_enc[a].n, by_enc[b].n, 9] for a, b in all_pairs],
        "race": [[by_enc[a].n, by_enc[b].n, 9, [witness_byte]] for a, b in all_pairs],
        "pairs": {"modes": []},
    }
    (ans,) = _ask_hazard(hazardcheck_exe, [q])

    n_ord = len(ordered_pairs)
    assert ans["order"][:n_ord] == ["o"] * n_ord, ans["order"]
    assert ans["order"][n_ord:] == ["u"] * len(unordered_pairs), ans["order"]
    assert all(r[2] == "none" for r in ans["race"][:n_ord]), ans["race"][:n_ord]
    assert all(r[2] == "definite" for r in ans["race"][n_ord:]), ans["race"][n_ord:]
    assert ans["pairs"]["trusted"] is True
    found_enc_pairs = {(o_a, o_b) for a_n, b_n, *_ in ans["pairs"]["pairs"]
                       for o_a in [next(o.enc for o in t.ops if o.n == a_n)]
                       for o_b in [next(o.enc for o in t.ops if o.n == b_n)]}
    assert found_enc_pairs == set(unordered_pairs), found_enc_pairs


def test_cmdorder_dual_rank_pruning_and_cyclic_rejection():
    """Verify `topoRankRev`, `checkDualRank`, and `dualRankUnreachable` directly in Lean on
    forked independent encoder branches and cyclic graphs."""
    snippet = """
import AIRLean.Hazard.CmdOrderFast

open AIRLean.CmdOrder

#eval do
  -- Diamond fork (1 -> 2 -> 3, 1 -> 4 -> 5) plus independent encoder chain (10 -> 11)
  let es : List (Node × Node) := [
    (.enc 1, .enc 2), (.enc 2, .enc 3),
    (.enc 1, .enc 4), (.enc 4, .enc 5),
    (.enc 10, .enc 11)
  ]
  let dr : DualRank := { r1 := topoRank es, r2 := topoRankRev es }
  let okDual := checkDualRank es dr
  let ordFalse :=
    !dualRankUnreachable dr (.enc 1) (.enc 2) &&
    !dualRankUnreachable dr (.enc 1) (.enc 3) &&
    !dualRankUnreachable dr (.enc 1) (.enc 5) &&
    !dualRankUnreachable dr (.enc 10) (.enc 11)
  let revTrue :=
    dualRankUnreachable dr (.enc 3) (.enc 1) &&
    dualRankUnreachable dr (.enc 5) (.enc 1) &&
    dualRankUnreachable dr (.enc 11) (.enc 10)
  let sibTrue :=
    dualRankUnreachable dr (.enc 2) (.enc 4) &&
    dualRankUnreachable dr (.enc 4) (.enc 2)
  let cyc : List (Node × Node) := [(.enc 1, .enc 2), (.enc 2, .enc 1)]
  let cycFalse := !checkDualRank cyc { r1 := topoRank cyc, r2 := topoRankRev cyc }
  IO.println s!"RESULT:{okDual},{ordFalse},{revTrue},{sibTrue},{cycFalse}"
"""
    out = _run_lean_stdin(snippet)
    assert "RESULT:true,true,true,true,true" in out, out


def test_sync_race_batching_and_narrow_scope_atomics_lean():
    """Verify `atomicSyncExempt`, narrow-scope atomic races, safe device-scope atomics,
    multi-chunk (>32 pairs) batched `judgeSync`, and `reachOverHbBatch` parity with `reachOverHb`."""
    snippet = """
import AIRLean.Check.SyncRace

open AIRLean.Check.SyncRace AIRLean.Check.Race AIRLean.Sem.Group

#eval do
  let loc0 : Loc := ⟨1, 0, 0⟩
  let loc2 : Loc := ⟨1, 0, 2⟩
  let mkAcc (tg th line : Nat) (loc : Loc) (sz : Nat) (wr at_ : Bool) : Acc :=
    { tg, th, line, loc, size := sz, write := wr, atomic := at_, val := ByteArray.mk #[1, 0, 0, 0], via := 0 }

  -- 1. atomicSyncExempt matrix
  let aDev0 := mkAcc 0 0 10 loc0 4 true true
  let aDev1 := mkAcc 1 0 11 loc0 4 false true
  let aDev1Wide := mkAcc 1 0 11 loc0 8 false true
  let aDev1Off := mkAcc 1 0 11 loc2 4 false true
  let aIntra0 := mkAcc 0 0 10 loc0 4 true true
  let aIntra1 := mkAcc 0 32 11 loc0 4 false true
  let exemptOk :=
    atomicSyncExempt aDev0 aDev1 .device .device &&
    !atomicSyncExempt aDev0 aDev1 .threadgroup .device &&
    !atomicSyncExempt aDev0 aDev1 .threadgroup .threadgroup &&
    !atomicSyncExempt aDev0 aDev1Wide .device .device &&
    !atomicSyncExempt aDev0 aDev1Off .device .device &&
    atomicSyncExempt aIntra0 aIntra1 .threadgroup .threadgroup &&
    !atomicSyncExempt aIntra0 aIntra1 .thread .threadgroup

  -- 2. Narrow-scope cross-TG atomic-vs-atomic race must be confirmed; device-scope must NOT
  let claimScope : Claim := ⟨0, 0, 10, (· == 0), some (0, 1, 11)⟩
  let narrowConfirmed := match judgeSync #[
      .acc aDev0 .release .threadgroup,
      .acc aDev1 .acquire .threadgroup
    ] true claimScope with
    | .confirmed p => p.i == 0 && p.k == 1
    | _ => false
  let deviceSafe := match judgeSync #[
      .acc aDev0 .release .device,
      .acc aDev1 .acquire .device
    ] true claimScope with
    | .confirmed _ => false
    | _ => true

  -- 3. Multi-chunk batching (>32 candidates): 35 ordered 1B pairs + 1 unordered race at #35
  let mkAcc1 (tg th line : Nat) (loc : Loc) (wr : Bool) : Acc :=
    { tg, th, line, loc, size := 1, write := wr, atomic := false, val := ByteArray.mk #[1], via := 0 }
  let mut items : Array SyncItem := #[]
  for idx in [0:35] do
    items := items.push (.acc (mkAcc1 0 0 10 ⟨3, 0, idx⟩ true) .notatomic .device)
  items := items.push (.bar 0)
  for idx in [0:35] do
    items := items.push (.acc (mkAcc1 0 32 20 ⟨3, 0, idx⟩ false) .notatomic .device)
  items := items.push (.acc (mkAcc1 0 0 10 ⟨3, 0, 35⟩ true) .notatomic .device)
  items := items.push (.acc (mkAcc1 0 32 20 ⟨3, 0, 35⟩ false) .notatomic .device)
  let multiChunkConfirmed := match judgeSync items true ⟨0, 0, 10, (· == 0), some (32, 0, 20)⟩ with
    | .confirmed p => p.i == 71 && p.k == 72 && p.x.off == 35
    | _ => false

  -- 4. reachOverHbBatch exact parity with reachOverHb on a fence + sw trace (with duplicate src)
  let flagLoc : Loc := ⟨1, 1, 0⟩
  let uSw : Array SyncItem := #[
    .acc (mkAcc 0 0 1 loc0 4 true false) .notatomic .device,
    .fence 0 0 .seq_cst .device,
    .acc (mkAcc 0 0 2 flagLoc 4 true true) .monotonic .device,
    .acc (mkAcc 1 0 3 flagLoc 4 false true) .monotonic .device,
    .fence 1 0 .seq_cst .device,
    .acc (mkAcc 1 0 4 loc0 4 false false) .notatomic .device
  ]
  let srcs := #[0, 1, 2, 3, 4, 5, 0, 3]
  let bits := reachOverHbBatch uSw srcs
  let mut batchParity := true
  for l in [0:srcs.size] do
    if h : l < srcs.size then
      if extractBatchCut bits l != reachOverHb uSw srcs[l] then
        batchParity := false

  IO.println s!"RESULT:{exemptOk},{narrowConfirmed},{deviceSafe},{multiChunkConfirmed},{batchParity}"
"""
    out = _run_lean_stdin(snippet)
    assert "RESULT:true,true,true,true,true" in out, out


_SYNC_KERNELS = """#include <metal_stdlib>
using namespace metal;

kernel void multi_cand_race_after_bar(device int* out [[buffer(0)]],
                                      uint l [[thread_position_in_threadgroup]]) {
    threadgroup int buf[40];
    threadgroup atomic_int flag;
    if (l == 0) atomic_store_explicit(&flag, 0, memory_order_relaxed);
    threadgroup_barrier(mem_flags::mem_threadgroup);
    if (l == 0) {
        for (int i = 0; i < 36; ++i) buf[i] = i + 1;
        atomic_thread_fence(mem_flags::mem_threadgroup, memory_order_seq_cst, thread_scope_threadgroup);
        atomic_store_explicit(&flag, 1, memory_order_relaxed);
        buf[36] = 99;
    } else if (l == 32) {
        while (atomic_load_explicit(&flag, memory_order_relaxed) != 1) {}
        atomic_thread_fence(mem_flags::mem_threadgroup, memory_order_seq_cst, thread_scope_threadgroup);
        int s = 0;
        for (int i = 0; i < 36; ++i) s += buf[i];
        out[0] = s + buf[36];
    }
}

kernel void multi_cand_fence_fixed(device int* out [[buffer(0)]],
                                   uint l [[thread_position_in_threadgroup]]) {
    threadgroup int buf[40];
    threadgroup atomic_int flag;
    if (l == 0) atomic_store_explicit(&flag, 0, memory_order_relaxed);
    threadgroup_barrier(mem_flags::mem_threadgroup);
    if (l == 0) {
        for (int i = 0; i < 36; ++i) buf[i] = i + 1;
        atomic_thread_fence(mem_flags::mem_threadgroup, memory_order_seq_cst, thread_scope_threadgroup);
        atomic_store_explicit(&flag, 1, memory_order_relaxed);
    } else if (l == 32) {
        while (atomic_load_explicit(&flag, memory_order_relaxed) != 1) {}
        atomic_thread_fence(mem_flags::mem_threadgroup, memory_order_seq_cst, thread_scope_threadgroup);
        int s = 0;
        for (int i = 0; i < 36; ++i) s += buf[i];
        out[0] = s;
    }
}
"""


def _buf(idx: int, arr: np.ndarray) -> BufferBinding:
    raw = np.ascontiguousarray(arr).tobytes()
    return BufferBinding(
        index=idx,
        length=len(raw),
        buffer_id=f"0x{idx + 1:x}",
        alloc_length=len(raw),
        data=raw,
        data_valid=True,
    )


@pytest.mark.toolchain
def test_airlean_check_sync_race_multicandidate_buggy_and_fixed(tmp_path):
    """End-to-end `airlean-check` test with >32 fence-ordered candidates followed by 1 unordered
    race (`multi_cand_race_after_bar`: DEFINITE & VERIFIED) vs fully fence-ordered (`multi_cand_fence_fixed`:
    0 findings and forged certificate rejected as ordered)."""
    lean_bin("airlean-check")

    def run_one(name: str):
        d = Dispatch(
            kernel=name,
            library_kind="source",
            source=_SYNC_KERNELS,
            dispatch_kind="threadgroups",
            grid=(1, 1, 1),
            threads_per_threadgroup=(64, 1, 1),
            pid=1,
            seq=0,
            buffers=[_buf(0, np.zeros(8, np.int32))],
        )
        rec = tmp_path / f"{name}.jsonl"
        rec.write_text(d.to_json() + "\n", encoding="utf-8")
        res = run_pipeline([d], rec, Options(gpu=False, hazard=False, workers=1))
        return d, rec, res

    _, _, buggy_res = run_one("multi_cand_race_after_bar")
    buggy_races = [f for f in buggy_res.findings if f.kind == "race"]
    assert any(
        f.tier == DEFINITE and str((f.details or {}).get("lean", "")).startswith("verified: replay:")
        for f in buggy_races
    ), [(f.kind, f.tier, f.details) for f in buggy_races]

    d_fix, rec_fix, fix_res = run_one("multi_cand_fence_fixed")
    assert not [f for f in fix_res.findings if f.kind == "race"], fix_res.findings

    # Forge a certificate on `multi_cand_fence_fixed` and confirm `airlean-check` rejects it.
    air_path = next(iter(fix_res.air.values()))
    ll_lines = Path(air_path).read_text(encoding="utf-8").splitlines()
    in_fn = False
    fn_lines: list[tuple[int, str]] = []
    for idx, line in enumerate(ll_lines, 1):
        if "@multi_cand_fence_fixed(" in line and line.lstrip().startswith("define "):
            in_fn = True
        if in_fn:
            fn_lines.append((idx, line))
            if line.strip() == "}":
                break
    import re

    st_line, st_txt = next((n, ln) for n, ln in fn_lines if "store i32" in ln and "addrspace(3)" in ln)
    ld_line, _ = next((n, ln) for n, ln in fn_lines if "= load i32" in ln and "addrspace(3)" in ln)
    buf_glob = next(
        (
            re.search(r"@([A-Za-z0-9_$.]+)", ln)
            for ln in ll_lines
            if "addrspace(3)" in ln and "[40 x i32]" in ln and "multi_cand_fence_fixed" in ln
        ),
        None,
    )
    if buf_glob is None:
        buf_glob = re.search(r"@([A-Za-z0-9_$.]+)", st_txt)
    assert buf_glob is not None, fn_lines
    forged = Finding(
        kind="race",
        tier=DEFINITE,
        kernel="multi_cand_fence_fixed",
        message="forged ordered multi-cand race",
        line=ld_line,
        thread=((0, 0, 0), (32, 0, 0)),
        other_thread=((0, 0, 0), (0, 0, 0)),
        address=f"threadgroup global @{buf_glob.group(1)} (size 160) +0",
        details={"source": "sem", "rule": "race-threadgroup", "other_line": st_line},
    )
    cert = verify.certificate(
        forged,
        d_fix,
        d_fix,
        air_path,
        rec_fix,
        verify.dispatch_lines(rec_fix, {d_fix.key()}).get(d_fix.key()),
    )
    cpath = tmp_path / "multi_cand_fence_fixed.forged.cert.json"
    cpath.write_text(json.dumps(cert), encoding="utf-8")
    verdict, why = verify.lean_check(cpath)
    assert verdict == verify.UNCHECKED, (verdict, why)
    assert "ordered by barriers, fences or atomics" in why, (verdict, why)
