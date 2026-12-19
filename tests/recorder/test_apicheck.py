"""Metal API findings from the ordering trace (airlean/hazard/apicheck.py), GPU-free: each check on a
planted event sequence and its clean twin. The recorder side is in tests/recorder/test_record.py."""
import json

import pytest

from airlean.dispatch import DEFINITE, SUSPECT
from airlean.engine.findings import gate_preview, guard_tiers
from airlean.hazard import apicheck, load_traces
from airlean.record.reader import meta_images


def _trace(tmp_path, evs):
    p = tmp_path / "r.jsonl.events.jsonl"
    p.write_text("".join(json.dumps({"pid": 1, "epoch": 0, "n": n, **e}) + "\n" for n, e in enumerate(evs)))
    (t,) = load_traces(p).values()
    return t


# bindings._binding_modes of the planted kernels: arguments 0 and 1 declared, 1 unused
MODES = (set(), {0, 1}, {1}, False, set(), {})


@pytest.fixture(autouse=True)
def _no_air(monkeypatch):
    """The planted dispatches have no AIR: kernel "atomic_k" may hand data to the CPU; every
    kernel but "noair" declares arguments 0 and 1 and uses 0 (MODES)."""
    monkeypatch.setattr("airlean.hazard.host._host_sync", lambda d: d.kernel == "atomic_k")
    monkeypatch.setattr("airlean.hazard.bindings._binding_modes",
                        lambda d: None if d.kernel == "noair" else MODES)


def _dmap(t, kernel="k", index=0):
    """Each dispatch binds buffer 0xb at argument `index`."""
    from airlean.dispatch import BufferBinding, Dispatch
    return {(1, 0, op.seq): Dispatch(kernel=kernel, pid=1, epoch=0, seq=op.seq,
                                     buffers=[BufferBinding(index=index, length=64, buffer_id="0xb")])
            for op in t.ops if op.kind == "dispatch"}


def _uaf(release_at_end=True, unretained=True, how="free", status=2, signal=False, later=False):
    """One dispatch binding buffer uid 7 in command buffer 1, committed; the buffer goes away
    while it runs (status `status`), or after the program saw it complete (the clean twin)."""
    evs = [{"ev": "buffer", "buf": "0xb", "uid": 7, "len": 64},
           {"ev": "cb", "cb": 1, "q": 1, "unretained": unretained},
           {"ev": "enc", "enc": 2, "cb": 1, "kind": "compute"},
           {"ev": "dispatch", "seq": 0, "enc": 2, "cb": 1, "bufs": [["0xb", 7]]},
           {"ev": "end", "enc": 2}]
    if signal:
        evs.append({"ev": "signal", "cb": 1, "event": 9, "value": 1})
    evs.append({"ev": "commit", "cb": 1})
    if later:
        evs += [{"ev": "cb", "cb": 3, "q": 1, "unretained": True}, {"ev": "commit", "cb": 3},
                {"ev": "host_wait", "cb": 3, "status": 4}]
    rel = {"ev": "release", "uid": 7, "how": how, "pending": [[1, status, True]]}
    done = {"ev": "complete", "cb": 1, "status": 4}
    return evs + ([rel, done] if release_at_end else [done])


def test_use_after_free(tmp_path):
    """A buffer freed while an unretained command buffer that binds it runs is DEFINITE
    (preview); freed after it completed, the recorder writes no release event: nothing."""
    t = _trace(tmp_path, _uaf())
    (f,) = apicheck.check(t, _dmap(t))
    assert (f.kind, f.tier, f.details["source"], f.details["cb"]) == ("use-after-free", DEFINITE, "api-lifetime", 1)
    assert "0xb was freed while command buffer 1 (unretained references)" in f.message
    assert guard_tiers([f], strict=True) == [f]
    gate_preview([f])
    assert (f.tier, f.details["preview_tier"]) == (SUSPECT, DEFINITE)
    assert apicheck.check(_trace(tmp_path, _uaf(release_at_end=False)), {}) == []


@pytest.mark.parametrize("kw, tier", [
    (dict(unretained=False), None),          # a retained command buffer keeps its buffers
    (dict(status=4), None),                  # it had completed
    (dict(status=-1), None),                 # the command buffer object was gone
    (dict(how="empty"), SUSPECT),            # purging may wait for the GPU (not measured)
    (dict(how="volatile", unretained=False), SUSPECT),
    (dict(signal=True), SUSPECT),            # the program may have waited for the event
    (dict(later=True), SUSPECT),             # a later command buffer was seen complete
])
def test_use_after_free_tiers(tmp_path, kw, tier):
    t = _trace(tmp_path, _uaf(**kw))
    fs = apicheck.check(t, _dmap(t))
    assert [f.tier for f in fs] == ([tier] if tier else [])
    assert guard_tiers(fs, strict=True) == fs


def _cb(cb, *evs, q=1):
    return [{"ev": "cb", "cb": cb, "q": q, "unretained": True}, *evs]


@pytest.mark.parametrize("name, evs, tier", [
    # the Lean model (lean/AIRLean/Api/ApiRules.lean, excluded_seen / excluded_signal) found these
    # ways the program may have learnt that command buffer 1 had finished before the free:
    ("enqueued-behind", [{"ev": "enqueue", "cb": 1}, *_cb(3), {"ev": "enqueue", "cb": 3},
                         {"ev": "commit", "cb": 3}, {"ev": "commit", "cb": 1},
                         {"ev": "host_wait", "cb": 3, "status": 4}], SUSPECT),
    ("signal-behind", [{"ev": "commit", "cb": 1}, *_cb(3), {"ev": "signal", "cb": 3, "event": 9, "value": 1},
                       {"ev": "commit", "cb": 3}], SUSPECT),
    ("status-read-behind", [{"ev": "commit", "cb": 1}, *_cb(3), {"ev": "commit", "cb": 3},
                            {"ev": "release", "uid": 8, "how": "free", "pending": [[3, 4, True]]}], SUSPECT),
    ("own-completion", [{"ev": "commit", "cb": 1}, {"ev": "host_wait", "cb": 1, "status": 4}], SUSPECT),
    # other queues tell nothing; a signal committed after the free cannot have been seen
    ("signal-other-queue", [{"ev": "commit", "cb": 1}, *_cb(3, q=2),
                            {"ev": "signal", "cb": 3, "event": 9, "value": 1}, {"ev": "commit", "cb": 3}],
     DEFINITE),
    # committed after the free: its work runs after the free whatever it signals
    ("commit-after-free", [{"ev": "signal", "cb": 1, "event": 9, "value": 1}, "REL",
                           {"ev": "commit", "cb": 1}], DEFINITE),
])
def test_use_after_free_what_the_program_may_know(tmp_path, name, evs, tier):
    """Command buffer 1 (unretained, binds buffer 7, status 2 at the free): DEFINITE only when
    nothing the program saw before the free tells it that 1 had finished."""
    head = [{"ev": "buffer", "buf": "0xb", "uid": 7, "len": 64}, *_cb(1),
            {"ev": "enc", "enc": 2, "cb": 1, "kind": "compute"},
            {"ev": "dispatch", "seq": 0, "enc": 2, "cb": 1, "bufs": [["0xb", 7]]}, {"ev": "end", "enc": 2}]
    rel = {"ev": "release", "uid": 7, "how": "free", "pending": [[1, 2, True]]}
    body = [rel if e == "REL" else e for e in evs]
    t = _trace(tmp_path, head + body + ([] if "REL" in evs else [rel]))
    fs = [f for f in apicheck.check(t, _dmap(t)) if f.details["uid"] == 7]
    assert [f.tier for f in fs] == [tier]
    assert guard_tiers(fs, strict=True) == fs


@pytest.mark.parametrize("kernel, tier", [("k", DEFINITE), ("fence_update", SUSPECT), ("atomic_k", SUSPECT)])
def test_use_after_free_kernel_may_hand_data_to_the_cpu(tmp_path, kernel, tier):
    """A kernel in the command buffer that may hand data to the CPU through memory (an MLX fence
    update, atomics): the program may have polled it before the free (A-OBS)."""
    t = _trace(tmp_path, _uaf())
    (f,) = apicheck.check(t, _dmap(t, kernel))
    assert f.tier == tier


@pytest.mark.parametrize("index, kernel, tier", [
    (0, "k", DEFINITE),          # bound at an argument the kernel declares and uses
    (3, "k", SUSPECT),           # a stale binding: index 3 is not an argument of the kernel
    (1, "k", SUSPECT),           # an argument the kernel declares but does not use
    (0, "noair", SUSPECT),       # no AIR: whether the kernel touches it is not known
])
def test_use_after_free_needs_an_access(tmp_path, index, kernel, tier):
    """Metal keeps encoder state, so a command buffer can still bind a buffer that none of its
    kernels reads or writes. A free under it is DEFINITE only when the kernel's AIR declares and
    uses the argument the buffer is bound at (ApiRules A-ACCESS)."""
    t = _trace(tmp_path, _uaf())
    (f,) = apicheck.check(t, _dmap(t, kernel, index))
    assert (f.tier, f.details["accessed"]) == (tier, tier == DEFINITE)
    assert guard_tiers([f], strict=True) == [f]
    if tier == SUSPECT:
        assert "no kernel of it is known to read or write it" in f.message


@pytest.mark.parametrize("size, tier", [(64, DEFINITE), (0, SUSPECT)])
def test_use_after_free_by_a_blit(tmp_path, size, tier):
    """A blit that copies from the buffer accesses it; an empty copy does not."""
    evs = [e for e in _uaf() if e["ev"] != "dispatch"]
    evs.insert(3, {"ev": "blit", "op": "copy", "enc": 2, "cb": 1, "src": ["0xb", 7], "src_off": 0,
                   "dst": ["0xc", 8], "dst_off": 0, "size": size})
    t = _trace(tmp_path, evs)
    (f,) = [f for f in apicheck.check(t, {}) if f.details["uid"] == 7]
    assert f.tier == tier


def test_lean_decides(tmp_path, monkeypatch):
    """`lake exe apicheck` is the only decider: without it the run stops (ToolError, exit 4)."""
    from airlean.errors import ToolError
    t = _trace(tmp_path, _uaf())
    monkeypatch.setattr("airlean.lean.exe.BIN", tmp_path / "missing")
    with pytest.raises(ToolError, match="no apicheck .run `airlean setup --lean`"):
        apicheck.check(t, _dmap(t))


def test_concurrent_encoder_use(tmp_path):
    """Two threads inside one encoder at once is DEFINITE (preview); a trace without the
    recorder's "concurrent" event has nothing."""
    evs = [{"ev": "cb", "cb": 1, "q": 1}, {"ev": "enc", "enc": 2, "cb": 1, "kind": "compute"}]
    assert apicheck.check(_trace(tmp_path, evs), {}) == []
    evs.append({"ev": "concurrent", "enc": 2, "cb": 1, "sel": "setBytes:length:atIndex:",
                "other_sel": "dispatchThreads:threadsPerThreadgroup:", "tid": 11, "other_tid": 12})
    (f,) = apicheck.check(_trace(tmp_path, evs), {})
    assert (f.kind, f.tier, f.details["tids"]) == ("api-concurrent-use", DEFINITE, [11, 12])
    assert guard_tiers([f], strict=True) == [f]
    f.details["tids"] = [11, 11]
    with pytest.raises(Exception, match="not two different threads"):
        guard_tiers([f], strict=True)


UAF_LOG = """2026-12-13 07:28:14.569 python[16221:4635560] Metal API Validation Enabled
2026-12-13 07:28:14.715 python[16221:4635560] The following Metal object is being destroyed while still required to be alive by the command buffer 0x10d0b6e00 (label: <no label set>):
<MTLToolsObject: 0x10c7460d0> -> <AGXG16XFamilyBuffer: 0x10c745ea0>
2026-12-13 07:28:15.148 python[16221:4635829] unused binding in compute encoder at Buffer index 5.
2026-12-13 07:28:15.200 python[16221:4635829] Compute Function(max_pool_float): missing Buffer binding at index 2 for indices[0].
"""


def test_api_validation_messages(tmp_path):
    """The curated messages of Metal's API validation layer are findings (DEFINITE,
    preview), once per message; style warnings (unused bindings) are not."""
    msgs = apicheck.validation_messages(UAF_LOG)
    assert [(pid, m[:40]) for pid, m in msgs] == [
        (16221, "The following Metal object is being dest"),
        (16221, "Compute Function(max_pool_float): missin"),
    ]
    t = _trace(tmp_path, [{"ev": "cb", "cb": 1, "q": 1}])
    # Lean reads the messages from the meta file's notes
    (tmp_path / "r.jsonl.meta.jsonl").write_text("".join(
        json.dumps({"phase": "note", "what": "api-validation", "pid": 1, "message": m}) + "\n"
        for m in (msgs[0][1], msgs[0][1].replace("0x10d0b6e00", "0x2"), msgs[1][1], msgs[1][1])))
    fs = apicheck.check(t, {}, meta_images(tmp_path / "r.jsonl")[(1, 0)])
    assert [(f.kind, f.tier, f.kernel, f.details["source"]) for f in fs] == [
        ("use-after-free", DEFINITE, "<command buffer>", "api-validation"),
        ("gpu-validation", DEFINITE, "max_pool_float", "api-validation"),
    ]
    assert guard_tiers(fs, strict=True) == fs
    assert apicheck.validation_messages(
        UAF_LOG.replace("being destroyed", "kept").replace("missing Buffer binding", "ok")) == []


@pytest.mark.parametrize("census,late,tier", [
    ({"calls": {}, "complete": True}, set(), DEFINITE),
    (None, set(), SUSPECT),                                               # no census
    ({"calls": {("X", "useResidencySet:"): 1}, "complete": True}, set(), SUSPECT),  # unhooked call
    ({"calls": {}, "complete": True}, {5}, SUSPECT)])                     # useResource after the launch
def test_non_resident_needs_complete_residency_information(census, late, tier):
    """The interpreter's SUSPECT non-resident through an exact address becomes DEFINITE
    (preview) only when the process image's residency information is complete."""
    from airlean.dispatch import Dispatch, Finding
    d = Dispatch(kernel="k", pid=1, epoch=0, seq=5)
    f = Finding(kind="non-resident", tier=SUSPECT, kernel="k", message="m", line=3,
                details={"exact_address": True, "buffer": "0xb"})
    f.witness = d.key()
    apicheck.promote_residency([f], {d.key(): d}, {(1, 0): {"census": census, "late_residency": late}})
    assert f.tier == tier
    assert guard_tiers([f], strict=True) == [f]
    gate_preview([f])
    assert f.tier == SUSPECT
