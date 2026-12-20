"""Regression tests for GPU audit bugs BUG070-BUG077."""
from __future__ import annotations

import io
import json
import subprocess
import sys
import zipfile
from pathlib import Path
from types import SimpleNamespace

import numpy as np
import pytest

from airlean.dispatch import CONFIRMED, SUSPECT, BufferBinding, Dispatch, Finding
from airlean.gpu import check as gpucheck
from airlean.gpu import diffexec, noninterference, opcheck, runner


def _simple_dispatch(
    *,
    kernel: str = "k",
    seq: int = 1,
    cb: str = "cb1",
    buffers=None,
    resources=None,
    extra=None,
    source: str = "kernel void k() {}",
) -> Dispatch:
    return Dispatch(
        pid=1,
        epoch=0,
        seq=seq,
        kernel=kernel,
        dispatch_kind="threads",
        grid=(4, 1, 1),
        threads_per_threadgroup=(4, 1, 1),
        command_buffer=cb,
        source=source,
        buffers=list(buffers) if buffers is not None else [],
        resources=list(resources) if resources is not None else [],
        extra=dict(extra) if extra is not None else {},
    )


# --------------------------------------------------------------------------- BUG070

@pytest.mark.parametrize("extra_key,extra_val", [
    ("textures", [{"index": 0, "type": 2, "pixel_format": 70, "width": 4, "height": 1, "buffer": "b0", "bytes_per_row": 16}]),
    ("samplers", [{"index": 0}]),
    ("linked_functions", ["helper_fn"]),
])
def test_bug070_noninterference_bails_out_on_textures_samplers_linked_functions(extra_key, extra_val):
    raw_in = np.arange(8, dtype=np.int32).tobytes()
    raw_out = np.zeros(4, dtype=np.int32).tobytes()
    views = {0: [{"offset": 0, "shape": [4], "strides": [8], "itemsize": 4, "dtype": "int32"}]}
    d = _simple_dispatch(
        buffers=[
            BufferBinding(index=0, length=len(raw_in), buffer_id="b0", data=raw_in, data_valid=True),
            BufferBinding(index=1, length=len(raw_out), buffer_id="b1", data=raw_out, data_valid=True),
        ],
        extra={"views": views, extra_key: extra_val},
    )
    inputs = {0: raw_in, 1: raw_out}
    plain_out = {0: raw_in, 1: np.arange(4, dtype=np.int32).tobytes()}

    def _fail_run(*_a, **_kw):
        pytest.fail("check_dispatch_noninterference must bail out before running GPU")

    assert noninterference.check_dispatch_noninterference(
        d, inputs, plain_out, inputs_exact=True, run_fn=_fail_run
    ) == []


# --------------------------------------------------------------------------- BUG071

def test_bug071_neighbour_fill_bails_out_on_aliased_sibling_past_end(monkeypatch):
    monkeypatch.setattr(gpucheck, "replay_view", lambda d: (d, True))
    monkeypatch.setattr(runner, "run_on_gpu", lambda *_a, **_kw: pytest.fail("must not run GPU"))

    b0 = BufferBinding(index=0, offset=0, length=100, alloc_length=0, buffer_id="X", data=bytes(100), data_valid=True)
    b1 = BufferBinding(index=1, offset=100, length=64, alloc_length=0, buffer_id="X", data=bytes(64), data_valid=True)
    d_buf = _simple_dispatch(buffers=[b0, b1])
    assert gpucheck._has_sibling_past_end(d_buf, b0, 100) is True
    assert gpucheck.fill_applies(d_buf, 0, 100, 4) is False
    assert gpucheck.neighbour_fill(d_buf, 0, 100, 4, True) is None

    # Sibling in d.resources extending past b0's end must also bail out.
    r1 = BufferBinding(index=-1, offset=80, length=64, alloc_length=0, buffer_id="X", data=bytes(64), data_valid=True)
    d_res = _simple_dispatch(buffers=[b0], resources=[r1])
    assert gpucheck._has_sibling_past_end(d_res, b0, 100) is True
    assert gpucheck.fill_applies(d_res, 0, 100, 4) is False
    assert gpucheck.neighbour_fill(d_res, 0, 100, 4, False) is None

    # Identical-span sibling does not extend past b0's end.
    b_same = BufferBinding(index=1, offset=0, length=100, alloc_length=100, buffer_id="X",
                           data=bytes(100), data_valid=True)
    d_same = _simple_dispatch(buffers=[b0, b_same])
    assert gpucheck._has_sibling_past_end(d_same, b0, 100) is False


# --------------------------------------------------------------------------- BUG072

@pytest.mark.parametrize("workers", [1, 2])
def test_bug072_chained_forgets_texture_backed_resources_after_plain_and_unreplayable(monkeypatch, workers):
    tex_meta = [{"index": 0, "type": 2, "pixel_format": 70, "width": 4, "height": 1,
                 "buffer": "T", "bytes_per_row": 16}]
    d_prod = _simple_dispatch(
        kernel="prod", seq=1, cb="cb1",
        buffers=[BufferBinding(index=0, length=16, alloc_length=16, buffer_id="T",
                               data=b"\x01" * 16, data_valid=True)],
    )
    # Writes T through a 2D texture whose backing buffer is in d.resources (not d.buffers).
    d_tex_writer = _simple_dispatch(
        kernel="tex_w", seq=2, cb="cb1",
        buffers=[BufferBinding(index=0, length=16, alloc_length=16, buffer_id="aux",
                               data=bytes(16), data_valid=True)],
        resources=[BufferBinding(index=-1, length=16, alloc_length=16, buffer_id="T",
                                 data=None, data_valid=False)],
        extra={"textures": tex_meta},
    )
    d_cons = _simple_dispatch(
        kernel="cons", seq=3, cb="cb1",
        buffers=[BufferBinding(index=0, length=16, alloc_length=16, buffer_id="T",
                               data=None, data_valid=False)],
    )

    monkeypatch.setattr(gpucheck, "_producer_uses_atomics", lambda *a, **k: False)
    monkeypatch.setattr(gpucheck, "_writable_indices", lambda *a, **k: None)
    monkeypatch.setattr(gpucheck, "replay_view", lambda d: (d, True))
    monkeypatch.setattr(
        runner, "run_on_gpu",
        lambda rd, **kw: runner.GpuResult(
            status="ok", buffers_out={b.index: b"\x02" * b.length for b in rd.buffers}
        ),
    )

    ops = [SimpleNamespace(kind="dispatch", seq=s, cb="cb1", n=s) for s in (1, 2, 3)]
    events = {(1, 0): SimpleNamespace(pid=1, epoch=0, ops=ops, lost=[], cbs={"cb1": {"committed": True}})}
    chks = gpucheck.check_dispatches([d_prod, d_tex_writer, d_cons], events=events, validate=False,
                                     workers=workers, dedupe=False)
    by_k = {c.dispatch.kernel: c for c in chks}
    assert by_k["tex_w"].inputs_exact is True
    assert by_k["cons"].inputs_exact is False

    # Same if the texture dispatch is not replayable.
    d_tex_unrep = _simple_dispatch(
        kernel="tex_w", seq=2, cb="cb1", source="",
        buffers=[],
        resources=[BufferBinding(index=-1, length=16, alloc_length=16, buffer_id="T",
                                 data=None, data_valid=False)],
        extra={"textures": tex_meta},
    )
    chks2 = gpucheck.check_dispatches([d_prod, d_tex_unrep, d_cons], events=events, validate=False,
                                      workers=workers, dedupe=False)
    by_k2 = {c.dispatch.kernel: c for c in chks2}
    assert by_k2["tex_w"].status == "not-replayable"
    assert by_k2["cons"].inputs_exact is False


# --------------------------------------------------------------------------- BUG073

def test_bug073_chained_skips_empty_buffer_id(monkeypatch):
    # _update_chained_after_plain must never store an entry under buffer_id == "".
    state: dict = {}
    d_prod = _simple_dispatch(
        kernel="prod", seq=1, cb="cb1",
        buffers=[BufferBinding(index=0, length=4, alloc_length=4, buffer_id="",
                               data=b"\x01\x02\x03\x04", data_valid=True)],
    )
    plain = runner.GpuResult(status="ok", buffers_out={0: b"\x05\x06\x07\x08"})
    gpucheck._update_chained_after_plain(state, d_prod, plain, writable={0})
    assert state == {}

    # Even if state were manually populated under "", chained_inputs must ignore it and not put "" in exact_bids.
    st_fake = gpucheck.Chained(4)
    st_fake.write(0, b"\xaa\xbb\xcc\xdd")
    state[(1, 0, "cb1", "")] = st_fake
    d_cons = _simple_dispatch(
        kernel="cons", seq=2, cb="cb1",
        buffers=[BufferBinding(index=0, length=4, alloc_length=4, buffer_id="", data=None, data_valid=False)],
    )
    inputs, exact = gpucheck.chained_inputs(state, d_cons)
    assert inputs == {}
    assert exact is False

    # Unnamed exact buffer must not satisfy a texture whose buffer is "".
    d_tex_empty = _simple_dispatch(
        kernel="tex", seq=3, cb="cb1",
        buffers=[BufferBinding(index=0, length=16, alloc_length=16, buffer_id="",
                               data=bytes(16), data_valid=True)],
        extra={"textures": [{"index": 0, "type": 2, "pixel_format": 70, "width": 4, "height": 1,
                             "buffer": "", "bytes_per_row": 16}]},
    )
    _, tex_exact = gpucheck.chained_inputs({}, d_tex_empty)
    assert tex_exact is False


# --------------------------------------------------------------------------- BUG074

@pytest.mark.parametrize("pf,want_exact", [
    (250, False),  # Depth16Unorm
    (252, False),  # Depth32Float
    (255, False),  # Depth24Stencil8
    (260, False),  # Depth32Stencil8
    (None, False),
    (70, True),    # RGBA8Unorm
])
def test_bug074_chained_inputs_depth_texture_is_inexact(pf, want_exact):
    d = _simple_dispatch(
        buffers=[BufferBinding(index=0, length=64, alloc_length=64, buffer_id="b0",
                               data=bytes(64), data_valid=True)],
        extra={"textures": [{"index": 0, "type": 2, "pixel_format": pf, "width": 4, "height": 4,
                             "buffer": "b0", "bytes_per_row": 16}]},
    )
    _, exact = gpucheck.chained_inputs({}, d)
    assert exact is want_exact


# --------------------------------------------------------------------------- BUG075

def test_bug075_producer_uses_atomics_conservative_for_non_ll_code_override(monkeypatch):
    d = _simple_dispatch(source="kernel void k(device int* a [[buffer(0)]]) { a[0] = 1; }")
    assert gpucheck._producer_uses_atomics(d, code=Path("/tmp/override.metal")) is True
    assert gpucheck._producer_uses_atomics(d, code="/tmp/override.metallib") is True

    # .ll override continues to consult _atomics(ll).
    seen = []
    monkeypatch.setattr(gpucheck, "_atomics", lambda ll: seen.append(ll) or False)
    assert gpucheck._producer_uses_atomics(d, code="/tmp/override.ll") is False
    assert seen == ["/tmp/override.ll"]

    # code=None with no .ll falls back to d.source check as before.
    monkeypatch.setattr(gpucheck, "_ll_of", lambda _d: None)
    assert gpucheck._producer_uses_atomics(d, code=None) is False


# --------------------------------------------------------------------------- BUG076

def test_bug076a_late_validation_does_not_poison_cb_fault_seq(monkeypatch):
    d1 = _simple_dispatch(
        kernel="prod", seq=1, cb="cb1",
        buffers=[BufferBinding(index=0, length=4, alloc_length=4, buffer_id="b0",
                               data=b"\x01\x00\x00\x00", data_valid=True)],
    )
    d2 = _simple_dispatch(
        kernel="cons", seq=2, cb="cb1",
        buffers=[BufferBinding(index=0, length=4, alloc_length=4, buffer_id="b0",
                               data=None, data_valid=False)],
    )

    monkeypatch.setattr(gpucheck, "_producer_uses_atomics", lambda *a, **k: False)
    monkeypatch.setattr(gpucheck, "_writable_indices", lambda *a, **k: {0})
    monkeypatch.setattr(gpucheck, "replay_view", lambda d: (d, True))
    monkeypatch.setattr(
        runner, "run_on_gpu",
        lambda rd, **kw: runner.GpuResult(status="ok", buffers_out={0: b"\x02\x00\x00\x00"}),
    )

    def fake_val_run(self, rd, **kw):
        if rd.kernel == "prod":
            return runner.GpuResult(
                status="validation",
                validation_messages=['Invalid load in \'device\' address space at offset 4, executing compute function: "prod"'],
                late=True,
            )
        return runner.GpuResult(
            status="validation",
            validation_messages=['Invalid store in \'device\' address space at offset 4, executing compute function: "cons"'],
            late=False,
        )

    monkeypatch.setattr(gpucheck.ValidationWorker, "run", fake_val_run)
    monkeypatch.setattr(gpucheck.ValidationWorker, "close", lambda self: None)
    monkeypatch.setattr(
        gpucheck, "validation_findings",
        lambda d, val, exact, plain_status: [
            Finding(kind="oob-write", tier=SUSPECT if val.late else CONFIRMED, kernel=d.kernel, message="m",
                    details={"observed": "gpu-validation", "inputs_exact": exact})
        ] if val.status == "validation" else [],
    )

    ops = [SimpleNamespace(kind="dispatch", seq=s, cb="cb1", n=s) for s in (1, 2)]
    events = {(1, 0): SimpleNamespace(pid=1, epoch=0, ops=ops, lost=[], cbs={"cb1": {"committed": True}})}
    chks = gpucheck.check_dispatches([d1, d2], events=events, validate=True, workers=2, dedupe=True)
    cons_chk = next(c for c in chks if c.dispatch.kernel == "cons")
    assert cons_chk.inputs_exact is True
    assert cons_chk.findings[0].tier == CONFIRMED


_FAKE_BATCH_WORKER = """
import json, sys
cfg = json.loads(sys.argv[1])
for line in sys.stdin:
    msg = json.loads(line)
    batch = msg["batch"]
    for i, (_req, resp) in enumerate(batch):
        open(resp, "w").write(json.dumps({"status": "ok", "_stderr": cfg["per"][i]}))
    print(json.dumps({"done": True, "tail_stderr": cfg["tail"]}), flush=True)
"""


@pytest.mark.parametrize("per,tail,expect_fresh", [
    # Unclassified validation message in tail_stderr -> re-verify every job in batch.
    (["", ""], "Metal API Validation: Invalid texture access\n", ["k_a", "k_b"]),
    # Unclassified non-empty raw tail_stderr -> re-verify every job in batch.
    (["", ""], "unexpected validation warning\n", ["k_a", "k_b"]),
    # Unclassified validation message in job's own stderr -> re-verify every job in batch.
    (["", "Invalid texture descriptor\n"], "", ["k_a", "k_b"]),
    # Classified message in tail_stderr naming only k_a -> re-verify only k_a.
    (["", ""], 'Invalid store in \'device\' address space at offset 4, executing compute function: "k_a"\n', ["k_a"]),
])
def test_bug076b_run_batch_re_verifies_unclassified_messages_and_tail_stderr(monkeypatch, per, tail, expect_fresh):
    def start(self):
        self.p = subprocess.Popen(
            [sys.executable, "-c", _FAKE_BATCH_WORKER, json.dumps({"per": per, "tail": tail})],
            stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True, bufsize=1,
        )
        self.ran = set()

    fresh_calls: list[str] = []

    def fake_run_on_gpu(d, **kw):
        fresh_calls.append(d.kernel)
        return runner.GpuResult(status="ok")

    monkeypatch.setattr(gpucheck.ValidationWorker, "_start", start)
    monkeypatch.setattr(runner, "run_on_gpu", fake_run_on_gpu)
    w = gpucheck.ValidationWorker()
    try:
        da = _simple_dispatch(kernel="k_a", seq=1, buffers=[BufferBinding(0, 4, data=bytes(4), data_valid=True)])
        db = _simple_dispatch(kernel="k_b", seq=2, buffers=[BufferBinding(0, 4, data=bytes(4), data_valid=True)])
        w.run_batch([(da, None, {}, 10.0), (db, None, {}, 10.0)])
    finally:
        w.close()
    assert fresh_calls == expect_fresh


# --------------------------------------------------------------------------- BUG077

def test_bug077a_flush_validation_queues_flushes_mtl3_and_mtl4():
    events: list[str] = []

    class FakeCB3:
        def commit(self):
            events.append("mtl3.commit")

        def waitUntilCompleted(self):
            events.append("mtl3.wait")

    class FakeQ3:
        def commandBuffer(self):
            events.append("mtl3.cb")
            return FakeCB3()

    class FakeCB4:
        def beginCommandBufferWithAllocator_(self, _alloc):
            events.append("mtl4.begin")

        def endCommandBuffer(self):
            events.append("mtl4.end")

    class FakeEv:
        def waitUntilSignaledValue_timeoutMS_(self, val, ms):
            events.append(f"mtl4.wait({val})")
            return True

    class FakeDev:
        def newCommandAllocator(self):
            return object()

        def newCommandBuffer(self):
            return FakeCB4()

        def newSharedEvent(self):
            return FakeEv()

    class FakeQ4:
        def commit_count_options_(self, cbs, count, _opts):
            events.append(f"mtl4.commit({len(cbs)},{count})")

        def signalEvent_value_(self, _ev, val):
            events.append(f"mtl4.signal({val})")

    class FakeMetal:
        class MTL4CommitOptions:
            @staticmethod
            def new():
                return object()

    st = {"dev": FakeDev(), "Metal": FakeMetal, "queue": FakeQ3(), "mtl4_queue": FakeQ4()}
    runner._flush_validation_queues(st)
    assert events == [
        "mtl3.cb", "mtl3.commit", "mtl3.wait",
        "mtl4.begin", "mtl4.end", "mtl4.commit(1,1)", "mtl4.signal(1)", "mtl4.wait(1)",
    ]

    # Without mtl4_queue initialized, only Metal 3 is flushed.
    events.clear()
    runner._flush_validation_queues({"dev": FakeDev(), "Metal": FakeMetal, "queue": FakeQ3()})
    assert events == ["mtl3.cb", "mtl3.commit", "mtl3.wait"]


def test_bug077b_code_override_forwarded_to_guard_findings_and_noninterference(monkeypatch):
    seen_guard_codes = []

    def fake_run(d, *, code=None, inputs=None, **kw):
        seen_guard_codes.append(code)
        return runner.GpuResult(status="ok", buffers_out={b.index: bytes(inputs[b.index]) for b in d.buffers})

    monkeypatch.setattr(runner, "run_on_gpu", fake_run)
    override = Path("/tmp/override.metallib")
    d = _simple_dispatch(
        buffers=[BufferBinding(0, 16, buffer_id="b0", data=bytes(16), data_valid=True)],
        extra={"caller_image": "/System/Library/Frameworks/MetalPerformanceShadersGraph.framework/MPSGraph"},
    )
    gpucheck.guard_findings(d, {}, code=override)
    assert seen_guard_codes and all(c == override for c in seen_guard_codes)

    # check_dispatch_noninterference forwards code when non-None, omits when None.
    raw_in = np.arange(8, dtype=np.int32).tobytes()
    raw_out = np.zeros(4, dtype=np.int32).tobytes()
    views = {0: [{"offset": 0, "shape": [4], "strides": [8], "itemsize": 4, "dtype": "int32"}]}
    d_ni = _simple_dispatch(
        buffers=[
            BufferBinding(0, len(raw_in), buffer_id="b0", data=raw_in, data_valid=True),
            BufferBinding(1, len(raw_out), buffer_id="b1", data=raw_out, data_valid=True),
        ],
        extra={"views": views},
    )
    ni_codes = []

    def ni_run(_rd, *, code=None, inputs, **_kw):
        ni_codes.append(code)
        return runner.GpuResult(status="ok", buffers_out={0: inputs[0], 1: bytes(len(raw_out))})

    noninterference.check_dispatch_noninterference(
        d_ni, {0: raw_in, 1: raw_out}, {0: raw_in, 1: b"\x01" * len(raw_out)},
        inputs_exact=True, run_fn=ni_run, code=override,
    )
    assert ni_codes and all(c == override for c in ni_codes)

    # check_dispatches forwards code=override when code_for returns non-None.
    got_guard_kw = []
    got_ni_kw = []
    monkeypatch.setattr(gpucheck, "guard_findings", lambda *a, **kw: got_guard_kw.append(kw) or [])
    monkeypatch.setattr(noninterference, "check_dispatch_noninterference", lambda *a, **kw: got_ni_kw.append(kw) or [])
    monkeypatch.setattr(
        runner, "run_on_gpu",
        lambda rd, **kw: runner.GpuResult(status="ok", buffers_out={b.index: bytes(b.length) for b in rd.buffers}),
    )
    d_both = _simple_dispatch(
        buffers=[
            BufferBinding(0, len(raw_in), buffer_id="b0", data=raw_in, data_valid=True),
            BufferBinding(1, len(raw_out), buffer_id="b1", data=raw_out, data_valid=True),
        ],
        extra={
            "views": views,
            "caller_image": "/System/Library/Frameworks/MetalPerformanceShadersGraph.framework/MPSGraph",
        },
    )
    gpucheck.check_dispatches([d_both], workers=1, code_for=lambda _d: override)
    assert got_guard_kw == [{"code": override}]
    assert len(got_ni_kw) == 1 and got_ni_kw[0].get("code") == override


def test_bug077c_diff_dispatches_forwards_deadline_to_check_dispatches(monkeypatch):
    seen = {}

    def fake_check(ds, **kw):
        seen.update(kw)
        return []

    import airlean.analyze as analyze_mod
    monkeypatch.setattr(gpucheck, "check_dispatches", fake_check)
    monkeypatch.setattr(analyze_mod, "recording_events", lambda _rec: None)
    assert diffexec.diff_dispatches([], chain=True, deadline=9876.5) == []
    assert seen["deadline"] == 9876.5


def _make_opcheck_zip(meta: dict, tensors: dict[str, np.ndarray]) -> zipfile.ZipFile:
    buf = io.BytesIO()
    with zipfile.ZipFile(buf, "w") as zf:
        zf.writestr("meta.json", json.dumps(meta))
        for name, arr in tensors.items():
            zf.writestr(f"{name}.bin", np.ascontiguousarray(arr).tobytes())
    buf.seek(0)
    return zipfile.ZipFile(buf, "r")


def _tdesc(name: str, arr: np.ndarray) -> dict:
    itemsize = arr.dtype.itemsize
    return {
        "__tensor__": name,
        "dtype": str(arr.dtype),
        "shape": list(arr.shape),
        "strides": [s // itemsize for s in arr.strides],
        "offset": 0,
    }


def test_bug077d_opcheck_rejects_bool_scale_and_alpha_and_rounding_mode():
    # 1. SDPA: bool at args[7] or kwargs["scale"] must be rejected; float scale accepted.
    q = np.ones((1, 2, 2, 4), dtype=np.float32)
    k = np.ones((1, 2, 2, 4), dtype=np.float32)
    v = np.ones((1, 2, 2, 4), dtype=np.float32)
    out = np.ones((1, 2, 2, 4), dtype=np.float32)
    tensors = {"q": q, "k": k, "v": v, "g": out, "c": out}
    base_sdpa = {
        "op": "aten._scaled_dot_product_attention_math.default",
        "kind": "value",
        "where": [0, 0, 0, 0],
        "gpu_out": _tdesc("g", out),
        "cpu_out": _tdesc("c", out),
    }
    meta_bool_arg = dict(base_sdpa, args=[_tdesc("q", q), _tdesc("k", k), _tdesc("v", v),
                                          None, 0.0, False, None, True], kwargs={})
    with _make_opcheck_zip(meta_bool_arg, tensors) as zf:
        assert opcheck._build_fuzzcheck_line(meta_bool_arg, zf) is None

    meta_bool_kw = dict(base_sdpa, args=[_tdesc("q", q), _tdesc("k", k), _tdesc("v", v)],
                        kwargs={"scale": False})
    with _make_opcheck_zip(meta_bool_kw, tensors) as zf:
        assert opcheck._build_fuzzcheck_line(meta_bool_kw, zf) is None

    meta_float_arg = dict(base_sdpa, args=[_tdesc("q", q), _tdesc("k", k), _tdesc("v", v),
                                           None, 0.0, False, None, 0.25], kwargs={})
    with _make_opcheck_zip(meta_float_arg, tensors) as zf:
        line = opcheck._build_fuzzcheck_line(meta_float_arg, zf)
        assert line is not None and "op=torch.sdpa" in line and "scale=" in line

    # 2. add/sub with alpha != 1 (kwarg or positional) must return None; alpha == 1 allowed.
    a = np.array([1.0, 2.0], dtype=np.float32)
    b = np.array([3.0, 4.0], dtype=np.float32)
    t_bin = {"a": a, "b": b, "g": a, "c": b}
    for op_name in ("aten.add.Tensor", "aten.sub.Tensor"):
        m_kw = {"op": op_name, "kind": "value", "where": [0], "gpu_out": _tdesc("g", a),
                "cpu_out": _tdesc("c", b), "args": [_tdesc("a", a), _tdesc("b", b)], "kwargs": {"alpha": 2.0}}
        with _make_opcheck_zip(m_kw, t_bin) as zf:
            assert opcheck._build_fuzzcheck_line(m_kw, zf) is None
        m_pos = dict(m_kw, args=[_tdesc("a", a), _tdesc("b", b), 0.5], kwargs={})
        with _make_opcheck_zip(m_pos, t_bin) as zf:
            assert opcheck._build_fuzzcheck_line(m_pos, zf) is None
        m_ok = dict(m_kw, kwargs={"alpha": 1})
        with _make_opcheck_zip(m_ok, t_bin) as zf:
            assert opcheck._build_fuzzcheck_line(m_ok, zf) is not None

    # 3. div with rounding_mode set (kwarg or positional) must return None; None allowed.
    for extra_args, extra_kw in (
        ([], {"rounding_mode": "trunc"}),
        (["floor"], {}),
    ):
        m_div = {"op": "aten.div.Tensor_mode", "kind": "value", "where": [0], "gpu_out": _tdesc("g", a),
                 "cpu_out": _tdesc("c", b), "args": [_tdesc("a", a), _tdesc("b", b), *extra_args],
                 "kwargs": extra_kw}
        with _make_opcheck_zip(m_div, t_bin) as zf:
            assert opcheck._build_fuzzcheck_line(m_div, zf) is None

    m_div_ok = {"op": "aten.div.Tensor_mode", "kind": "value", "where": [0], "gpu_out": _tdesc("g", a),
                "cpu_out": _tdesc("c", b), "args": [_tdesc("a", a), _tdesc("b", b)],
                "kwargs": {"rounding_mode": None}}
    with _make_opcheck_zip(m_div_ok, t_bin) as zf:
        line = opcheck._build_fuzzcheck_line(m_div_ok, zf)
        assert line is not None and "op=torch.divide" in line
