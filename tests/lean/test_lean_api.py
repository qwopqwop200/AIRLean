"""The Metal API rules in Lean (lean/AIRLean/Api/ApiRules.lean, `lake exe airlean-bin apicheck`,
docs/lean.md "Metal API rules"), by expected values: the tables of random traces and Lean's rows
for them (tests/fixtures/lean_answers/apicheck.json.gz, frozen from the last run in which the
Python mirror of the rules agreed with Lean on every row), and the tables of every ordering
trace in tests/."""
from __future__ import annotations

import gzip
import json
from pathlib import Path

import pytest

from airlean import apicheck
from airlean.hazard import load_traces
from airlean.recording import meta_images

ROOT = Path(__file__).resolve().parents[2]
ANSWERS = ROOT / "tests" / "fixtures" / "lean_answers" / "apicheck.json.gz"
pytestmark = pytest.mark.lean


@pytest.fixture(autouse=True)
def _no_air(monkeypatch):
    """Planted dispatches have no AIR: kernel "atomic_k" may hand data to the CPU; every kernel
    declares arguments 0 and 1 and uses 0 (bindings._binding_modes)."""
    monkeypatch.setattr("airlean.hazard.host._host_sync", lambda d: d.kernel == "atomic_k")
    monkeypatch.setattr("airlean.hazard.bindings._binding_modes", lambda d: (set(), {0, 1}, {1}, False, set(), {}))


def test_recordings():
    """The ordering traces of every recording under tests/ (none has API events yet: the tables
    and the answers are empty)."""
    tables = []
    for p in sorted((ROOT / "tests").rglob("*.events.jsonl")):
        rec = Path(str(p).removesuffix(".events.jsonl"))
        imgs = meta_images(rec) if rec.exists() else {}
        for t in load_traces(p, imgs=imgs).values():
            tables.append(apicheck.table(t, {}, imgs.get((t.pid, t.epoch))))
    assert len(tables) >= 10
    assert apicheck.decide(tables) == [dict(uaf=[], concurrent=[], validation=[], residency=[])] * len(tables)


def test_random_tables():
    """60 tables of random traces (command buffers on two queues and an unknown one, with and
    without unretained references, enqueued or committed in any order, dispatches of plain,
    fence and atomic kernels binding buffers at used, unused and undeclared arguments, blits,
    signals, host waits, completions, releases with any status, encoders used by two threads,
    residency censuses, API-validation messages): Lean's rows are the frozen ones."""
    with gzip.open(ANSWERS, "rt") as f:
        cases = json.load(f)
    tables, want = [c[0] for c in cases], [c[1] for c in cases]
    lean = apicheck.decide(tables)
    bad = [(tb, w, got) for tb, w, got in zip(tables, want, lean) if w != got]
    assert not bad, bad[0]
    uaf = [r for d in lean for r in d["uaf"]]
    assert {(r[2], r[3], r[4]) for r in uaf} >= {("d", False, False), ("s", True, False),
                                                  ("s", False, True), ("-", False, False)}
    assert sum(r[2] == "d" and (r[3] or r[4]) for r in uaf) > 0     # committed after the free
    # a DEFINITE needs a kernel or blit that accesses the buffer; without one, SUSPECT
    acc = [(tb["releases"][r[0]][3][r[1]][3], r[2]) for tb, d in zip(tables, lean) for r in d["uaf"]]
    assert ("d" not in {v for a, v in acc if not a}) and {v for a, v in acc if a} >= {"d", "s"}
    assert {c for d in lean for c in d["concurrent"]} == {"d", "s"}
    assert {w[0] for d in lean for w in d["residency"]} == {"complete", "no-census", "incomplete",
                                                             "unhooked", "late"}
    assert sum(len(d["validation"]) for d in lean) > 40
