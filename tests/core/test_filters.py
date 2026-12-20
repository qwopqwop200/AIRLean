"""Launch filters: --kernel, --skip-kernel and mark
ranges choose which launches are validated and reported; chaining and the inter-dispatch checks
still see every dispatch, and the launches left out count as "not analysed: filtered"."""
import contextlib
import io
import json
from collections import Counter

import pytest
from test_gaps import EPOCH, PID, definite_races, recording, write

from airlean import analyze, cli
from airlean.analyze import FILTERED, Options, run_pipeline, selected
from airlean.dispatch import CONFIRMED, DEFINITE, BufferBinding, Dispatch
from airlean.errors import UsageError
from airlean.gpu.runner import GpuResult
from airlean.hazard import Op, Trace


def _chain() -> list:
    """Three launches of one command buffer: a writes B, b reads B and writes C, c reads C. The
    snapshots of B in b and of C in c are invalid: only chaining makes their inputs exact."""
    def d(seq, kernel, bufs):
        return Dispatch(kernel=kernel, library_kind="source", source="//", seq=seq, command_buffer=1,
                        pid=PID, epoch=EPOCH, buffers=[
                            BufferBinding(index=i, length=8, buffer_id=b, data=b"\1" * 8, data_valid=v)
                            for i, (b, v) in enumerate(bufs)])
    return [d(0, "a", [("A", True), ("B", True)]), d(1, "b", [("B", False), ("C", True)]),
            d(2, "c", [("C", False)])]


@pytest.fixture
def fake_gpu(monkeypatch):
    """Replays that write every buffer; the validation replay of c reports an invalid load.
    Returns the kernels replayed with validation."""
    validated = Counter()

    def run(d, validation=False, **kw):
        validated[d.kernel] += validation
        bad = validation and d.kernel == "c"
        return GpuResult(buffers_out={b.index: b"\7" * b.length for b in d.buffers},
                         status="validation" if bad else "ok",
                         validation_messages=["Invalid load in 'device' address space at offset 64"] * bad)
    monkeypatch.setattr("airlean.gpu.runner.run_on_gpu", run)
    monkeypatch.setattr(analyze, "recording_events", lambda rec: {(PID, EPOCH): Trace(
        PID, EPOCH, ops=[Op(n, PID, 0, 1, "dispatch", seq=n) for n in range(3)])})
    monkeypatch.setattr("airlean.gpu.check._producer_uses_atomics", lambda *a, **k: False)
    monkeypatch.delenv("AIRLEAN_NO_GPU", raising=False)
    return validated


@pytest.mark.parametrize("skip", [(), ("b",)])
def test_filtering_the_middle_of_a_chain_keeps_the_third_verdict(tmp_path, fake_gpu, skip):
    """Acceptance: without the middle launch, the third keeps its CONFIRMED (its input is still
    chained through the middle one, which runs but is not validated or reported)."""
    res = run_pipeline(_chain(), tmp_path / "r.jsonl",
                       Options(sem=False, repeats=0, gpu_workers=1, skip_kernels=skip))
    assert [(f.kernel, f.kind, f.tier) for f in res.findings] == [("c", "oob-read", CONFIRMED)]
    assert res.findings[0].details["inputs_exact"] is True
    assert fake_gpu == Counter(a=1, b=0 if skip else 1, c=1)
    assert res.coverage.not_analysed.get(FILTERED, 0) == len(skip)


def _rec(tmp_path, marks=()):
    files = recording()      # writer 0, reader 1 (cb 1), big 2 (cb 2, fails), after 3 (cb 3)
    files[".meta.jsonl"] = files[".meta.jsonl"] + [
        json.dumps(dict(phase="mark", label=label, seq=seq, pid=PID, epoch=EPOCH)) for label, seq in marks]
    return write(tmp_path / "r.jsonl", files)


def test_selected(tmp_path):
    from airlean.dispatch import load_jsonl
    rec = _rec(tmp_path, [("warm", 1), ("late", 3)])
    ds = load_jsonl(str(rec))

    def seqs(**kw):
        keys = selected(ds, rec, Options(**kw))
        return None if keys is None else sorted(k[2] for k in keys)
    assert seqs() is None
    assert seqs(kernels=("*er",)) == [0, 1, 3]
    assert seqs(kernels=("*er",), skip_kernels=("r*",)) == [0, 3]
    assert seqs(after_mark="warm") == [1, 2, 3]
    assert seqs(after_mark="warm", before_mark="late") == [1, 2]
    assert seqs(only={ds[2].key()}, kernels=("*",)) == [2]
    with pytest.raises(UsageError, match="unknown mark: lat; valid: late, warm"):
        seqs(before_mark="lat")


def _bugs(tmp_path, *args) -> tuple:
    js = tmp_path / "f.json"
    with definite_races(), contextlib.redirect_stdout(io.StringIO()):
        cli.main(["analyze", str(_rec(tmp_path)), "--no-gpu", "--no-sem", "--json", str(js), *args])
    doc = json.loads(js.read_text())
    return ({(f["kind"], f["tier"]) for f in doc["findings"] if f["tier"] in (CONFIRMED, DEFINITE)},
            doc["coverage"]["not_analysed"])


def test_inter_dispatch_findings_are_reported_for_the_selected_launches(tmp_path):
    race, limit, error = ("dispatch-race", DEFINITE), ("launch-limit", DEFINITE), ("gpu-error", CONFIRMED)
    assert _bugs(tmp_path)[0] == {race, limit, error}
    bugs, na = _bugs(tmp_path, "--kernel", "reader")    # the race's second launch
    assert bugs == {race} and na[FILTERED] == 3
    assert _bugs(tmp_path, "--kernel", "big")[0] == {limit, error}     # its command buffer failed
    assert _bugs(tmp_path, "--skip-kernel", "big", "--skip-kernel", "w*")[0] == {race}


def test_a_kernel_glob_that_matches_nothing_names_the_recorded_kernels(tmp_path, fake_gpu):
    """--kernel 'hadamard*' on MLX, whose kernels are n2hadamard_*: the untrusted reason says
    which glob matched nothing and lists recorded kernels that contain its text."""
    ds = _chain()
    for d, name in zip(ds, ("n2hadamard_8_float32", "copy_x", "mhadamard_8_float32")):
        d.kernel = name
    res = run_pipeline(ds, tmp_path / "r.jsonl",
                       Options(sem=False, repeats=0, gpu_workers=1, kernels=("hadamard*",)))
    assert res.status.untrusted == [
        "none of the 3 recorded launches was analysed; no recorded kernel matches --kernel "
        "'hadamard*' (recorded kernels with 'hadamard': mhadamard_8_float32, n2hadamard_8_float32)"]
