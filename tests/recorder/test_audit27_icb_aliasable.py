"""Tests for Wave 1C / P0-13:
- RecICmd in interpose.m uses __weak (not __strong) for buffer bindings and tracks buf_uids.
- makeAliasable in interpose.m emits buffer_released(..., @"aliasable") alongside @"aliasable".
- apicheck Lean decider (AIRLean.ApiRules) handles how="aliasable":
  - standalone in-flight makeAliasable -> SUSPECT (Zero-FP),
  - exact overlapping heap reuse before completion with buffer access -> DEFINITE,
  - clean after completion (no finding / tier "-").
"""
from __future__ import annotations

import json
import re
from pathlib import Path

import pytest

from airlean.dispatch import DEFINITE, SUSPECT, BufferBinding, Dispatch
from airlean.hazard import apicheck, load_traces

ROOT = Path(__file__).resolve().parents[2]
INTERPOSE = ROOT / "airlean" / "record" / "interpose.m"

# Kernel declares buffer arguments 0 and 1 and uses only 0 (argument 1 unused).
_MODES = (set(), {0, 1}, {1}, False, set(), {})


@pytest.fixture
def _mock_air(monkeypatch):
    monkeypatch.setattr("airlean.hazard.host._host_sync", lambda d: d.kernel == "atomic_k")
    monkeypatch.setattr("airlean.hazard.bindings._binding_modes", lambda d: None if d.kernel == "noair" else _MODES)


def _trace(tmp_path: Path, name: str, evs: list[dict]):
    p = tmp_path / f"{name}.jsonl.events.jsonl"
    p.write_text("".join(json.dumps({"pid": 1, "epoch": 0, "n": n, **e}) + "\n" for n, e in enumerate(evs)))
    (t,) = load_traces(p).values()
    return t


def _dmap(t, kernel: str = "k", index: int = 0) -> dict:
    return {
        (1, 0, op.seq): Dispatch(
            kernel=kernel,
            pid=1,
            epoch=0,
            seq=op.seq,
            buffers=[BufferBinding(index=index, length=4096, buffer_id="0xb1")],
        )
        for op in t.ops
        if op.kind == "dispatch"
    }


def test_recicmd_uses_weak_buffers_and_records_buf_uids():
    """RecICmd must never retain Metal buffers strongly (which would mask ICB UAFs) and must
    store buf_uids[MAXB] so executeCommandsInBuffer: still knows the uid after deallocation."""
    src = INTERPOSE.read_text(encoding="utf-8")
    m = re.search(r"@interface\s+RecICmd\s*:\s*NSObject\s*\{(.*?)\}", src, re.S)
    assert m is not None, "RecICmd interface not found in interpose.m"
    body = m.group(1)

    assert "__weak id bufs[MAXB];" in body, f"RecICmd->bufs must be __weak:\n{body}"
    assert "__strong id bufs" not in body, f"RecICmd->bufs must NOT be __strong:\n{body}"
    assert "uint64_t buf_uids[MAXB];" in body, f"RecICmd must record buf_uids[MAXB]:\n{body}"

    # Verify setKernelBuffer hooks record buf_uids, reset clears them, and icb_record copies them.
    assert "cm->buf_uids[idx] = buid;" in src
    assert "c->buf_uids[i] = 0;" in src
    assert "st->buf_uids[k] = cm->buf_uids[k];" in src


def test_make_aliasable_hook_emits_buffer_released():
    """makeAliasable must emit buffer_released(..., @"aliasable") in addition to the @"aliasable"
    event for HeapAlias so ApiRules can observe in-flight aliasable releases."""
    src = INTERPOSE.read_text(encoding="utf-8")
    m = re.search(r'HOOK\(c,\s*"makeAliasable",(.*?)\n    \}\);', src, re.S)
    assert m is not None, "makeAliasable hook not found in interpose.m"
    body = m.group(1)
    assert '@"ev": @"aliasable"' in body
    assert 'buffer_released(t->uid, t->ptr, @"aliasable");' in body


def test_apicheck_aliasable_direct_json_tiers():
    """Direct Lean apicheck decider behavior for how="aliasable":
    - standalone (no exact overlap) -> SUSPECT ("s")
    - exact overlapping heap reuse + access -> DEFINITE ("d")
    - exact overlapping heap reuse without access -> SUSPECT ("s")
    - exact overlapping heap reuse after completion (status 4 / 5 / -1) -> clean ("-")
    - uncommitted CB -> clean ("-")
    """
    cb_retained = [1, 1, False, 5, None, None, 20, False]
    cb_unretained = [2, 2, True, 5, None, None, 20, False]
    cb_sig = [3, 3, False, 5, None, None, 20, True]
    cb_uncommitted = [4, 4, False, None, None, None, None, False]
    cbs = [cb_retained, cb_unretained, cb_sig, cb_uncommitted]

    # Each scenario gets its own table so status=4 badReads in one case do not affect another.
    cases = [
        # 0: standalone in-flight makeAliasable on retained & unretained CBs -> SUSPECT
        ([[7, 10, "aliasable", [[1, 2, True, True], [2, 2, True, True]]]], ["s", "s"]),
        # 1: exact overlapping heap reuse before completion (per-pending flag) + access -> DEFINITE
        ([[7, 10, "aliasable", [[1, 2, True, True, True], [2, 2, True, True, True]]]], ["d", "d"]),
        # 2: exact overlapping heap reuse (release-level flag) + access -> DEFINITE
        ([[7, 10, "aliasable", [[1, 2, True, True]], True]], ["d"]),
        # 3: exact overlapping heap reuse WITHOUT buffer access -> SUSPECT
        ([[7, 10, "aliasable", [[1, 2, True, False, True]]]], ["s"]),
        # 4: exact overlapping heap reuse on signalling CB -> SUSPECT
        ([[7, 10, "aliasable", [[3, 2, True, True, True]]]], ["s"]),
        # 5: completed (status=4), error (status=5), gone (status=-1), uncommitted -> clean ("-")
        (
            [[7, 10, "aliasable", [[1, 4, True, True, True], [1, 5, True, True, True],
                                   [1, -1, True, True, True], [4, 0, False, True, True]]]],
            ["-", "-", "-", "-"],
        ),
    ]

    decs = apicheck.decide([dict(cbs=cbs, releases=rels) for rels, _ in cases])
    for idx, (dec, (_rels, want)) in enumerate(zip(decs, cases)):
        got = [r[2] for r in dec["uaf"]]
        assert got == want, (idx, got, want)


def _aliasable_events(
    *,
    in_flight: bool = True,
    second_alloc: str = "none",
    status: int = 2,
    unretained: bool = False,
) -> list[dict]:
    """Build a recording event sequence with heap buffer uid 7 bound in CB 1 and makeAliasable().

    second_alloc:
      - "none": standalone makeAliasable (no subsequent allocation)
      - "overlap_before_done": exact overlapping heap buffer uid 8 allocated before CB 1 completes
      - "overlap_after_done": exact overlapping heap buffer uid 8 allocated AFTER CB 1 completes
      - "disjoint_before_done": non-overlapping heap buffer uid 8 allocated before CB 1 completes
      - "unknown_addr_before_done": heap buffer uid 8 with gpu_addr=0 on automatic heap (not exact)
    """
    b1_addr = 0 if second_alloc == "unknown_addr_before_done" else 0x100000
    evs: list[dict] = [
        {"ev": "buffer", "buf": "0xb1", "uid": 7, "len": 4096, "heap": True,
         "heap_uid": 500, "heap_type": 0, "gpu_addr": b1_addr, "heap_offset": 0, "aliasable": False},
        {"ev": "cb", "cb": 1, "q": 1, "unretained": 1 if unretained else 0},
        {"ev": "enc", "enc": 2, "cb": 1, "kind": "compute"},
        {"ev": "dispatch", "seq": 0, "enc": 2, "cb": 1, "bufs": [["0xb1", 7]]},
        {"ev": "end", "enc": 2},
        {"ev": "commit", "cb": 1},
    ]
    if not in_flight:
        evs.append({"ev": "complete", "cb": 1, "status": 4})
        evs.append({"ev": "aliasable", "uid": 7, "heap_uid": 500})
        if status == 4:
            evs.append({"ev": "release", "uid": 7, "how": "aliasable", "pending": [[1, 4, True]]})
        return evs

    evs.append({"ev": "aliasable", "uid": 7, "heap_uid": 500})
    evs.append({"ev": "release", "uid": 7, "how": "aliasable", "pending": [[1, status, True]]})

    if second_alloc == "overlap_before_done":
        evs.append({"ev": "buffer", "buf": "0xb2", "uid": 8, "len": 4096, "heap": True,
                    "heap_uid": 500, "heap_type": 0, "gpu_addr": 0x100000, "heap_offset": 0, "aliasable": False})
    elif second_alloc == "disjoint_before_done":
        evs.append({"ev": "buffer", "buf": "0xb2", "uid": 8, "len": 4096, "heap": True,
                    "heap_uid": 500, "heap_type": 0, "gpu_addr": 0x102000, "heap_offset": 0, "aliasable": False})
    elif second_alloc == "unknown_addr_before_done":
        evs.append({"ev": "buffer", "buf": "0xb2", "uid": 8, "len": 4096, "heap": True,
                    "heap_uid": 500, "heap_type": 0, "gpu_addr": 0, "heap_offset": 0, "aliasable": False})

    evs.append({"ev": "complete", "cb": 1, "status": 4})

    if second_alloc == "overlap_after_done":
        evs.append({"ev": "buffer", "buf": "0xb2", "uid": 8, "len": 4096, "heap": True,
                    "heap_uid": 500, "heap_type": 0, "gpu_addr": 0x100000, "heap_offset": 0, "aliasable": False})

    return evs


@pytest.mark.parametrize(
    "case, kw, index, expected_tier",
    [
        ("standalone_inflight", dict(in_flight=True, second_alloc="none"), 0, SUSPECT),
        ("disjoint_before_done", dict(in_flight=True, second_alloc="disjoint_before_done"), 0, SUSPECT),
        ("overlap_after_done", dict(in_flight=True, second_alloc="overlap_after_done"), 0, SUSPECT),
        ("unknown_addr_before_done", dict(in_flight=True, second_alloc="unknown_addr_before_done"), 0, SUSPECT),
        ("overlap_before_done_accessed", dict(in_flight=True, second_alloc="overlap_before_done"), 0, DEFINITE),
        ("overlap_before_done_unused_arg", dict(in_flight=True, second_alloc="overlap_before_done"), 1, SUSPECT),
        ("after_completion_no_release", dict(in_flight=False, status=2), 0, None),
        ("after_completion_status_4", dict(in_flight=False, status=4), 0, None),
    ],
)
def test_apicheck_aliasable_recording_and_inmemory_parity(
    tmp_path: Path, _mock_air, case: str, kw: dict, index: int, expected_tier: str | None
):
    """On-disk recording path (Lean Cmd/ApiCheck.lean using HeapAlias.aliasOverlap) and in-memory
    path (apicheck.table) must agree on every makeAliasable scenario."""
    evs = _aliasable_events(**kw)
    t_rec = _trace(tmp_path, case, evs)
    dmap = _dmap(t_rec, index=index)

    fs_rec = apicheck.check(t_rec, dmap)
    assert [f.tier for f in fs_rec] == ([expected_tier] if expected_tier else []), (case, fs_rec)
    if expected_tier:
        assert fs_rec[0].kind == "use-after-free"
        assert fs_rec[0].details["how"] == "aliasable"
        assert fs_rec[0].details["alias_overlap_exact"] is (
            case in ("overlap_before_done_accessed", "overlap_before_done_unused_arg")
        )

    # In-memory parity check
    t_mem = _trace(tmp_path, f"{case}_mem", evs)
    t_mem.rec = None
    fs_mem = apicheck.check(t_mem, dmap)
    assert [(f.kind, f.tier, f.details["how"], f.details.get("alias_overlap_exact")) for f in fs_mem] == [
        (f.kind, f.tier, f.details["how"], f.details.get("alias_overlap_exact")) for f in fs_rec
    ]
