"""A recording can hold several processes (a program and its multiprocessing workers) and several
images of one process (a fork child, an exec under the same pid). `seq` and `command_buffer`
restart in every image, so per-dispatch state must be keyed by Dispatch.key() = (pid, epoch,
seq): otherwise one process's reconstructed GPU inputs are applied to another process's dispatch,
which gave a false DEFINITE oob-read on a correct program."""
import json

import pytest

from airlean import analyze
from airlean.dispatch import BufferBinding, Dispatch, pid_of_origin
from airlean.gpu.check import GpuCheck

# two process images that number their dispatches alike: two processes, and one pid before and
# after an exec
TWO_IMAGES = pytest.mark.parametrize("a, b", [((100, 0), (101, 0)), ((100, 11), (100, 12))],
                                     ids=["processes", "exec"])


def _gather(pid: int, table_len: int, idx: bytes, epoch: int = 0) -> Dispatch:
    return Dispatch(
        kernel="gather", library_kind="source", source="//", seq=4, command_buffer=1,
        origin=f"rec:pid={pid}", pid=pid, epoch=epoch,
        buffers=[BufferBinding(index=0, length=table_len, buffer_id=f"t{pid}", data=b"\0" * table_len,
                               data_valid=True),
                 BufferBinding(index=1, length=len(idx), buffer_id=f"i{pid}")])


def test_pid_from_origin_and_json_roundtrip():
    assert pid_of_origin("rec:pid=4321 note") == 4321
    assert pid_of_origin("mlx:softmax") == 0
    d = _gather(77, 64, b"\0" * 8, epoch=9)
    d2 = Dispatch.from_json(d.to_json())
    assert d2.pid == 77 and d2.key() == (77, 9, 4)
    # recordings written before the pid field: taken from the recorder's origin; before the
    # epoch field (format 1.0): epoch 0
    js = json.loads(d.to_json())
    del js["pid"], js["epoch"]
    assert Dispatch.from_json(json.dumps(js)).key() == (77, 0, 4)


@TWO_IMAGES
def test_reconstructed_inputs_stay_in_their_process(monkeypatch, a, b):
    parent_idx = (3).to_bytes(4, "little") * 2
    child_idx = (90000).to_bytes(4, "little") * 2
    parent, child = _gather(a[0], 64, parent_idx, a[1]), _gather(b[0], 400000, child_idx, b[1])
    by_image = {a: parent_idx, b: child_idx}

    def fake_check(ds, **kw):
        # the GPU stage reconstructs each process's indices; child last (as in the file order)
        return [GpuCheck(d, "ok", True, inputs={1: by_image[d.key()[:2]]}) for d in ds]

    seen = {}

    def fake_sem(ds, *a, **kw):
        for d in ds:
            seen[d.key()[:2]] = d.buffer(1).data
        return []

    monkeypatch.setattr("airlean.gpu.check.check_dispatches", fake_check)
    monkeypatch.setattr(analyze, "_sem_parallel", fake_sem)
    analyze.analyze_dispatches([parent, child], workers=1)
    assert seen == by_image


@TWO_IMAGES
def test_gpu_chaining_stays_in_its_process(monkeypatch, a, b):
    """Stage A feeds a dispatch the bytes an earlier replay in the same command buffer produced
    (gpucheck state); the same command buffer id and buffer id in another image is another
    buffer."""
    from airlean.gpu import check as gpucheck
    from airlean.gpu.runner import GpuResult

    writer = _gather(a[0], 64, b"\0" * 8, a[1])
    writer.seq = 1
    writer.buffers[1].data, writer.buffers[1].data_valid = b"\1" * 8, True
    reader = _gather(b[0], 64, b"\0" * 8, b[1])                 # index buffer not exact
    reader.buffers[1].buffer_id = writer.buffers[1].buffer_id   # same address, other image
    monkeypatch.setattr("airlean.gpu.runner.run_on_gpu", lambda d, **kw: GpuResult(
        buffers_out={bb.index: b"\7" * bb.length for bb in d.buffers}))
    monkeypatch.setattr(gpucheck, "_producer_uses_atomics", lambda *a, **k: False)
    from airlean.hazard import Op, Trace
    events = {d.key()[:2]: Trace(*d.key()[:2], ops=[Op(0, d.pid, 0, d.command_buffer, "dispatch",
                                                       seq=d.seq)]) for d in (writer, reader)}
    res = {r.dispatch.key(): r for r in gpucheck.check_dispatches([writer, reader], validate=False,
                                                                  repeats=0, workers=1,
                                                                  events=events)}
    assert not res[reader.key()].inputs_exact and 1 not in (res[reader.key()].inputs or {})


@TWO_IMAGES
def test_side_files_key_by_process_image(tmp_path, a, b):
    """After-snapshots (the recorder self-check's oracle), marks and the ordering trace of two
    images with the same seq, n and command buffer ids stay apart."""
    from airlean.hazard import load_traces
    from airlean.record.recorder import load_after, marks, oracle_buffers, since_mark

    p = tmp_path / "r.jsonl"
    ds = [_gather(pid, 64, b"\0" * 8, ep) for pid, ep in (a, b)]
    p.write_text("".join(d.to_json() + "\n" for d in ds))
    img = [dict(pid=pid, epoch=ep) for pid, ep in (a, b)]
    after = [{"seq": 4, "index": 1, "data": "AQ==", **img[0]},
             {"seq": 4, "index": 1, "data": "Ag==", **img[1]}]
    meta = [{"phase": "mark", "label": "pa", "seq": 4, **img[0]},
            {"phase": "mark", "label": "pb", "seq": 5, **img[1]}]
    events = [{"ev": "cb", "cb": 1, "n": 0, **i} for i in img]
    for suffix, lines in ((".after.jsonl", after), (".meta.jsonl", meta), (".events.jsonl", events)):
        (tmp_path / ("r.jsonl" + suffix)).write_text("".join(json.dumps(x) + "\n" for x in lines))
    oracle = oracle_buffers(ds, load_after(p))
    assert {k: v[1] for k, v in oracle.items()} == {ds[0].key(): b"\1", ds[1].key(): b"\2"}
    m = marks(p)
    assert since_mark(ds, m["pa"]) == [ds[0]] and since_mark(ds, m["pb"]) == []
    traces = load_traces(str(p) + ".events.jsonl")
    assert sorted(traces) == [a, b] and all(len(t.cbs) == 1 for t in traces.values())


def test_summarize_keeps_strongest_tier_in_any_order():
    from airlean.dispatch import DEFINITE, SUSPECT, Finding
    from airlean.engine.pipeline import DispatchReport, summarize

    def rep(tier):
        r = DispatchReport(dispatch=_gather(1, 64, b"\0" * 8), ll=None, how="sem")
        r.findings = [Finding(kind="oob-read", tier=tier, kernel="gather", line=25, message="m")]
        return r

    for order in ((DEFINITE, SUSPECT), (SUSPECT, DEFINITE)):
        s = summarize([rep(t) for t in order])
        assert [f.tier for f in s["findings"]] == [DEFINITE], order


def test_diffexec_merge_never_downgrades(monkeypatch):
    import types

    from airlean import analyze
    from airlean.dispatch import CONFIRMED, DEFINITE, SUSPECT, Finding

    def f(tier, kind="oob-read", **det):
        return Finding(kind=kind, tier=tier, kernel="k", line=7, message=tier, details=det)

    stage_d = [f(SUSPECT), f(CONFIRMED, "misaligned", source="diffexec", observed=True, round_to=4)]
    monkeypatch.setattr("airlean.gpu.diffexec.diff_dispatches",
                        lambda *a, **k: [types.SimpleNamespace(status="compared", findings=stage_d)])
    from forged import fault
    res = types.SimpleNamespace(findings=[fault("oob-read", DEFINITE, "k", DEFINITE, line=7), f(SUSPECT, "misaligned")],
                                stats={})
    analyze.run_diffexec([], analyze.Options(diffexec_max=1, diffexec_time_limit=1), res)
    assert sorted((x.kind, x.tier) for x in res.findings) == [("misaligned", CONFIRMED),
                                                             ("oob-read", DEFINITE)]


def test_diffexec_merge_keeps_the_findings_it_had(monkeypatch):
    """Stage D adds its findings; the findings it had are not merged with each other: the
    inter-dispatch launch-limit findings of one kernel (two launches, two limits) share a key."""
    import types

    from airlean import analyze
    from airlean.dispatch import DEFINITE, SUSPECT, Finding

    def lim(tier, what, **det):
        rule = "launch-threads" if what == "threads-per-threadgroup" else "launch-tg-memory"
        return Finding("launch-limit", tier, "k", what,
                       details=dict(source="hazard-launch", what=what, rule=rule, **det))
    had = [lim(DEFINITE, "threads-per-threadgroup", tpt=[2048, 1, 1], seq=1),
           lim(DEFINITE, "threads-per-threadgroup", tpt=[4096, 1, 1], seq=2),
           lim(SUSPECT, "threadgroup-memory", seq=3)]
    monkeypatch.setattr("airlean.gpu.diffexec.diff_dispatches", lambda *a, **k: [])
    res = types.SimpleNamespace(findings=list(had), stats={})
    analyze.run_diffexec([], analyze.Options(diffexec_max=1, diffexec_time_limit=1), res)
    assert sorted(f.details["seq"] for f in res.findings) == [1, 2, 3]


def test_merge_picks_strongest_tier_then_smallest_witness_in_any_order():
    import itertools

    from airlean.dispatch import DEFINITE, SUSPECT, Finding
    from airlean.engine.findings import merge_findings

    def f(tier, witness, line=25, msg=None):
        return Finding(kind="oob-read", tier=tier, kernel="k", line=line,
                       message=msg or f"{tier} {witness}", witness=witness)

    fs = [f(DEFINITE, (2, 9)), f(DEFINITE, (1, 30)), f(SUSPECT, (0, 1)),  # one key
          f(SUSPECT, (3, 4), line=7), f(SUSPECT, None, line=8, msg="b"),
          f(SUSPECT, None, line=9, msg="a")]
    want = [("definite (1, 30)", 25), ("suspect (3, 4)", 7), ("a", 9), ("b", 8)]
    for order in itertools.permutations(fs):
        assert [(x.message, x.line) for x in merge_findings(order)] == want, order


def test_summarize_equal_tiers_keep_smallest_witness():
    from airlean.dispatch import DEFINITE, Finding
    from airlean.engine.pipeline import DispatchReport, summarize, tag_code

    def rep(pid, seq):
        d = _gather(pid, 64, b"\0" * 8)
        d.seq = seq
        r = DispatchReport(dispatch=d, ll=None, how="sem")
        r.findings = tag_code([Finding(kind="oob-read", tier=DEFINITE, kernel="gather", line=25,
                                       message=f"seen in {pid}/{seq}")], d)
        return r

    for keys in (((5, 1), (2, 8), (2, 3)), ((2, 3), (5, 1), (2, 8))):
        s = summarize([rep(*k) for k in keys])
        assert [f.message for f in s["findings"]] == ["seen in 2/3"], keys


def test_shuffled_workers_give_byte_identical_reports(monkeypatch, tmp_path):
    """The interpreter's workers finish in any order, the report
    and the findings file do not change."""
    import itertools

    from airlean import analyze
    from airlean.cli import write_report
    from airlean.dispatch import DEFINITE, SUSPECT, Finding
    from airlean.engine.pipeline import DispatchReport

    def reports():
        out = []
        for pid, seq in ((7, 2), (3, 5), (3, 1), (8, 1), (9, 9)):
            d = _gather(pid, 64, b"\0" * 8)
            d.seq = seq
            r = DispatchReport(dispatch=d, ll=None, how="sem")
            r.findings = [Finding(kind="oob-read", tier=DEFINITE, kernel="gather", line=25,
                                  message=f"read past the end in {pid}/{seq}"),
                          Finding(kind="race", tier=SUSPECT, kernel="gather", line=40 + seq,
                                  message=f"race {seq}")]
            r.symb_findings = []
            out.append(r)
        out[3].findings, out[3].unsupported = [], "sem: not modelled"
        out[4].findings, out[4].error = [], "worker crashed"
        return out

    outs = set()
    for perm in itertools.permutations(range(5)):
        monkeypatch.setattr(analyze, "_sem_parallel",
                            lambda ds, *a, perm=perm, **k: [reports()[i] for i in perm])
        res = analyze.analyze_dispatches([], gpu=False, workers=1)
        write_report(tmp_path / "r.md", res, "t")
        analyze.write_findings(tmp_path / "f.jsonl", res)
        outs.add((tmp_path / "r.md").read_bytes() + (tmp_path / "f.jsonl").read_bytes())
    assert len(outs) == 1
    text = outs.pop().decode()
    assert "read past the end in 3/1" in text and "read past the end in 7/2" not in text


def test_apple_cap_names_the_process_image():
    """An inter-dispatch finding names its dispatches by details pid, epoch and seq: only the
    image whose dispatch runs Apple code is capped."""
    from airlean.dispatch import DEFINITE, SUSPECT, Finding
    from airlean.engine.pipeline import cap_apple

    def race(epoch):
        return Finding("dispatch-race", DEFINITE, "k", "m",
                       details=dict(source="hazard", pid=7, epoch=epoch, seq_a=1, seq_b=3))

    fs = [race(11), race(12)]
    cap_apple(fs, {(7, 11, 3): "library under /System/"})
    assert [f.tier for f in fs] == [SUSPECT, DEFINITE]
