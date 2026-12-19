"""Analyzer metamorphic relations: changes to a recording that
keep its meaning must not change the verdicts. Renumbering pids, epochs and seqs; splitting a
recording into one per process or merging them; permuting lines whose order means nothing; the
interpreter's worker count. A1 (per-dispatch state keyed by seq only) and the ggml base-address
false positive were violations of such relations.

The recording is two process images of tests/test_gaps.recording(), whose seqs collide, so a
key that drops the pid or the epoch mixes them up."""
import functools
import json
import struct
import tempfile
from pathlib import Path

import pytest
from hypothesis import given, settings
from hypothesis import strategies as st

from airlean import cli
from airlean.dispatch import CONFIRMED, DEFINITE, SUSPECT
from test_gaps import EPOCH, PID, definite_races, recording, write

FILES = ("", ".events.jsonl", ".meta.jsonl")
P, Q = (PID, EPOCH), (8, 6)


def renumber(files: dict, img: dict, shift: dict | None = None) -> dict:
    """The recording with process image (pid, epoch) renamed to img[(pid, epoch)] and its seqs
    moved up by shift[(pid, epoch)] (its counter then starts there, as in a fork child)."""
    shift = shift or {}

    def one(line: str) -> str:
        x = json.loads(line)
        k = (x["pid"], x["epoch"])
        s = shift.get(k, 0)
        x["pid"], x["epoch"] = img.get(k, k)
        if "origin" in x:
            x["origin"] = x["origin"].replace(f"rec:pid={k[0]}", f"rec:pid={x['pid']}")
        for f in ("seq", "dispatches"):
            if isinstance(x.get(f), int):
                x[f] += s
        return json.dumps(x)
    return {suffix: [one(x) for x in lines] for suffix, lines in files.items()}


def merge(*recs: dict) -> dict:
    return {suffix: [x for r in recs for x in r[suffix]] for suffix in FILES}


def split(files: dict) -> list:
    imgs = sorted({(json.loads(x)["pid"], json.loads(x)["epoch"]) for x in files[""]})
    return [{s: [x for x in lines if (json.loads(x)["pid"], json.loads(x)["epoch"]) == k]
             for s, lines in files.items()} for k in imgs]


def two_images() -> dict:
    return merge(recording(), renumber(recording(), {P: Q}))


def verdicts(files: dict, *args) -> set:
    """Every finding of `airlean analyze --no-gpu` as (tier, kind, pid, epoch, seq, seq_a,
    seq_b, cb, kernel); the run must find no part of the recording missing."""
    with tempfile.TemporaryDirectory() as tmp:
        rec = write(Path(tmp) / "r.jsonl", files)
        js = Path(tmp) / "f.json"
        code = cli.main(["analyze", str(rec), "--no-gpu", *args, "--json", str(js)])
        doc = json.loads(js.read_text())
    assert doc["coverage"]["recording"] == [] and code in (0, 1)
    out = set()
    for f in doc["findings"]:
        det = f["details"]
        if det.get("source", "").startswith("hazard"):
            who = [det.get(k) for k in ("pid", "epoch", "seq", "seq_a", "seq_b", "cb")]
        else:       # the interpreter's: the dispatch it ran (pipeline.tag_code)
            o = f["dispatch_origin"]
            who = [int(o.split("rec:pid=")[1].split()[0]), None, None, None, None, None]
        out.add((f["tier"], f["kind"], *who, f["kernel"]))
    return out


def back(vs: set, img: dict, shift: dict | None = None) -> set:
    """Verdicts of a renumbered recording, named as in the original."""
    inv = {v: k for k, v in img.items()}
    out = set()
    for tier, kind, pid, epoch, *seqs, cb, kernel in vs:
        k = inv.get((pid, epoch), (pid, epoch))
        s = (shift or {}).get(k, 0)
        out.add((tier, kind, *k, *(x - s if x is not None else None for x in seqs), cb, kernel))
    return out


@functools.lru_cache(maxsize=None)
def base() -> frozenset:
    """The verdicts of the two images as recorded (computed once)."""
    with definite_races():
        vs = verdicts(two_images(), "--no-sem")
    want = {(t, kind, *img, *who) for img in (P, Q) for t, kind, *who in (
        (DEFINITE, "dispatch-race", None, 0, 1, None, "reader"),
        (DEFINITE, "launch-limit", 2, None, None, None, "big"),
        (CONFIRMED, "gpu-error", None, None, None, 2, "big"),
        (SUSPECT, "dispatch-race", None, 2, 3, None, "after"))}
    assert vs == want
    return frozenset(vs)


@pytest.mark.parametrize("img,shift", [
    ({Q: (PID, EPOCH + 4)}, None),                    # an exec: the same pid, a later epoch
    ({Q: (8, EPOCH)}, None),                          # two processes started in the same ns
    ({P: Q, Q: P}, None),                             # swapped
    ({P: (4321, 1), Q: (99, 2)}, {P: 100, Q: 7}),     # other names, counters not from 0
], ids=["exec", "same-epoch", "swap", "shift"])
def test_renumbering(img, shift):
    want = base()
    with definite_races():
        got = verdicts(renumber(two_images(), img, shift), "--no-sem")
    assert back(got, img, shift) == want


def test_split_and_merge():
    want = base()
    with definite_races():
        assert set().union(*(verdicts(r, "--no-sem") for r in split(two_images()))) == want


@settings(max_examples=20, deadline=None, database=None)
@given(st.data())
def test_line_order(data):
    """The reader keys every line, so the order of the lines in each file means nothing (the
    recorder's threads and processes append in any order)."""
    files = {s: data.draw(st.permutations(lines)) for s, lines in two_images().items()}
    with definite_races():
        got = verdicts(files, "--no-sem")
    assert got == base()


_OOB = """#include <metal_stdlib>
using namespace metal;
kernel void put(device uint* x [[buffer(0)]], constant uint& off [[buffer(1)]],
                uint i [[thread_position_in_grid]]) { x[i + off] = i; }
"""


@pytest.mark.toolchain
def test_worker_count():
    """The interpreter (stage B) gives the same verdicts with one worker as with a pool. Each
    image's `put` writes past its buffer (offsets 13 and 14: no launch of one image stands for
    one of the other)."""
    from airlean.dispatch import BytesBinding, Dispatch
    files = two_images()
    lines = []
    for x in files[""]:
        d = Dispatch.from_json(x)
        d.source, d.library_kind, d.kernel = _OOB, "source", "put"
        d.bytes_args = [BytesBinding(index=1, data=struct.pack("<I", 13 if d.pid == PID else 14))]
        d.buffers = d.buffers[:1]
        d.buffers[0].data, d.buffers[0].data_valid = bytes(64), True
        lines.append(d.to_json())
    files[""] = lines
    files.pop(".events.jsonl")
    one, pool = verdicts(files, "--no-hazard", "--workers", "1"), verdicts(files, "--no-hazard", "--workers", "2")
    assert one == pool
    assert {(t, k) for t, k, *_ in one} == {(DEFINITE, "oob-write")}
