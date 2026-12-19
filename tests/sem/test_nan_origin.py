"""`airlean nan-origin` and the model-level triage aids of airlean/checks/nan.py.
Leads only: nothing here makes a finding."""
import struct
import sys

import pytest

from airlean import cli
from airlean.checks.nan import dispatch_origin, nonfinite, slice_minimise
from airlean.dispatch import BufferBinding, Dispatch

SRC = """#include <metal_stdlib>
using namespace metal;
kernel void scale(device float* out [[buffer(0)]], const device float* in [[buffer(1)]],
                  uint i [[thread_position_in_grid]]) {
    out[i] = in[i] * 2.0f;
}
kernel void take_log(device float* out [[buffer(0)]], const device float* in [[buffer(1)]],
                     uint i [[thread_position_in_grid]]) {
    out[i] = log(in[i]);
}
"""
LOG_LINE = 9
NAN = float("nan")


def _f32(*xs):
    return struct.pack(f"<{len(xs)}f", *xs)


def _launch(seq, kernel, out_id, out_data, in_id, in_data, in_exact=True):
    return Dispatch(kernel=kernel, library_kind="source", source=SRC, dispatch_kind="threads",
                    grid=(4, 1, 1), threads_per_threadgroup=(4, 1, 1), seq=seq, pid=1,
                    buffers=[BufferBinding(0, 16, buffer_id=out_id, data=out_data, data_valid=True),
                             BufferBinding(1, 16, buffer_id=in_id, data=in_data, data_valid=in_exact)])


def _chain(tmp_path, log_input_exact=True):
    """A -> scale -> B -> scale -> C -> take_log -> D -> scale -> E; A holds -1, so D[0] is
    NaN. Each launch's snapshot of its input is the previous launch's output."""
    z = _f32(0, 0, 0, 0)
    ds = [_launch(0, "scale", "B", z, "A", _f32(-1, 2, 3, 4)),
          _launch(1, "scale", "C", z, "B", _f32(-2, 4, 6, 8)),
          _launch(2, "take_log", "D", z, "C", _f32(-4, 8, 12, 16), log_input_exact),
          _launch(3, "scale", "E", z, "D", _f32(NAN, 2.0794415, 2.4849067, 2.7725887))]
    p = tmp_path / "chain.jsonl"
    p.write_text("".join(d.to_json() + "\n" for d in ds))
    return p


def _count_ref(kind, raw, changed_from=None):
    """The numpy count `nan.nonfinite` and `nan._first_bad` made before Lean counted (nancheck
    `nonfinite`): (NaN, Inf, first counted element's bits, its bits before)."""
    import numpy as np
    dt, e, m = {"float": ("<u4", 0x7F800000, 0x007FFFFF), "half": ("<u2", 0x7C00, 0x03FF),
                "bfloat": ("<u2", 0x7F80, 0x007F)}[kind]
    w = np.dtype(dt).itemsize
    v = np.frombuffer(raw[:len(raw) // w * w], dtype=dt)
    bad = (v & e) == e
    old = None
    if changed_from is not None:
        old = np.frombuffer(changed_from[:len(changed_from) // w * w], dtype=dt)
        k = min(len(v), len(old))
        bad, v = bad[:k] & (v[:k] != old[:k]), v[:k]
    nan = int((bad & ((v & m) != 0)).sum())
    if not bad.any():
        return nan, int(bad.sum()) - nan, None, None
    i = int(np.flatnonzero(bad)[0])
    return nan, int(bad.sum()) - nan, int(v[i]), (int(old[i]) if old is not None else None)


def test_counts_are_the_numpy_rule():
    """Lean's counts (lean/AIRLean/Nan/Count.lean) equal the numpy rule they replaced on random
    bytes of each format, specials and partial elements included, with and without the bytes
    before."""
    import random

    from airlean.checks.nan import count
    rng = random.Random(3)
    specials = {"float": [0x7F800000, 0xFF800000, 0x7FC00000, 0x7F800001, 0x3F800000],
                "half": [0x7C00, 0xFC00, 0x7E00, 0x7C01, 0x3C00], "bfloat": [0x7F80, 0xFF80, 0x7FC0, 0x7F81, 0x3F80]}
    for t in range(200):
        kind = rng.choice(list(specials))
        w = 4 if kind == "float" else 2
        xs = [rng.choice(specials[kind]) if rng.random() < 0.4 else rng.getrandbits(8 * w) for _ in range(rng.randint(0, 12))]
        raw = b"".join(x.to_bytes(w, "little") for x in xs) + bytes(rng.randint(0, w - 1))
        before = None
        if rng.random() < 0.6:
            ys = [x if rng.random() < 0.5 else rng.choice(specials[kind]) for x in xs][:rng.randint(0, len(xs))]
            before = b"".join(y.to_bytes(w, "little") for y in ys)
        assert count(kind, raw, before) == _count_ref(kind, raw, before), (t, kind, raw, before)


def test_nonfinite_counts_by_type():
    raw = _f32(1, NAN, float("inf"), -float("inf"))
    assert nonfinite("float", raw) == (1, 2)
    assert nonfinite("float", raw, _f32(1, NAN, 0, 0)) == (0, 2)       # only changed elements
    assert nonfinite("half", struct.pack("<3e", 1, NAN, float("inf"))) == (1, 1)
    assert nonfinite("bfloat", struct.pack("<3H", 0x3F80, 0x7FC0, 0xFF80)) == (1, 1)


def test_slice_minimise_finds_the_bad_window():
    np = pytest.importorskip("numpy")
    x = np.ones((6, 10))
    x[4, 7] = -1.0
    small, box = slice_minimise(x, lambda t: bool((t < 0).any()))    # where log(t) is NaN
    assert box == [(4, 5), (7, 8)] and small.shape == (1, 1)
    with pytest.raises(ValueError):
        slice_minimise(np.ones(3), lambda t: False)


@pytest.mark.toolchain
def test_origin_is_the_first_launch_with_finite_inputs(tmp_path):
    (ent,) = dispatch_origin(_chain(tmp_path))
    o = ent["origin"]
    assert (o["d"].seq, o["d"].kernel) == (2, "take_log")
    assert o["outputs"] == [[0, "float", 1, 0, "input of seq 3"]]
    assert ent["first_output"] is None and ent["first_input"] is None


@pytest.mark.toolchain
def test_an_inexact_input_is_never_the_origin(tmp_path):
    """A launch whose input snapshot is not exact may have received the NaN."""
    (ent,) = dispatch_origin(_chain(tmp_path, log_input_exact=False))
    assert ent["origin"] is None
    assert ent["first_output"]["d"].seq == 2
    assert ent["first_output"]["why"] == ["binding 1 is not exact"]
    assert ent["first_input"]["d"].seq == 3          # the NaN seen as an input afterwards


@pytest.mark.toolchain
def test_bindings_without_buffer_ids_do_not_alias(tmp_path):
    """A recording without buffer ids: seq 3's stale output (NaN) is not seq 2's output."""
    z = _f32(0, 0, 0, 0)
    ds = [_launch(2, "take_log", "", z, "", _f32(4, 8, 12, 16)),
          _launch(3, "scale", "", _f32(NAN, 0, 0, 0), "", _f32(1.3862944, 2.0794415, 2.4849067, 2.7725887))]
    p = tmp_path / "noid.jsonl"
    p.write_text("".join(d.to_json() + "\n" for d in ds))
    (ent,) = dispatch_origin(p)
    assert ent["origin"] is None and ent["unobserved"] == 2


@pytest.mark.toolchain
def test_cli_names_the_instruction(tmp_path, capsys):
    rec = _chain(tmp_path)
    assert cli.main(["nan-origin", str(rec), "--instr"]) == 0
    out = capsys.readouterr().out
    assert "NaN/Inf origin: seq 2 take_log" in out
    assert f"(line {LOG_LINE} of the recorded source)" in out and "log" in out
    assert "operands (-4) -> nan" in out
    assert "a lead, not a finding" in out


def test_cli_wants_a_recording_or_a_program(capsys):
    assert cli.main(["nan-origin"]) == 2
    assert cli.main(["nan-origin", "missing.jsonl"]) == 2


MLP = """import mlx.core as mx
import mlx.nn as nn


class Log(nn.Module):
    def __call__(self, x):
        return mx.log(x)


mx.random.seed(0)
layers = [nn.Linear(8, 8), nn.Linear(8, 8), Log(), nn.Linear(8, 8), nn.Linear(8, 4)]
x = mx.random.normal((2, 8))
for layer in layers:
    x = layer(x)
mx.eval(x)
print(mx.isnan(x).sum().item())     # the recorder's last command buffer is not waited for at exit
"""


@pytest.mark.gpu
def test_mlp_log_of_a_negative_in_layer_3(tmp_path, capsys):
    pytest.importorskip("mlx")
    py = tmp_path / "mlp.py"
    py.write_text(MLP)
    assert cli.main(["nan-origin", "-q", "--instr", "--", sys.executable, str(py)]) == 0
    out = capsys.readouterr().out
    assert "NaN/Inf origin: seq" in out and " v_Logfloat32float32 " in out
    assert f"evaluated at {py}:15 (mx.eval)" in out
    assert "@air.log.f32" in out


def test_compare_modules_blames_the_module_not_its_successors():
    torch = pytest.importorskip("torch")
    from airlean.checks.nan import compare_modules

    class Flaky(torch.nn.Module):
        """NaN in the original, the right value in a copy (the reference)."""
        bad = True

        def forward(self, x):
            return torch.log(-x.abs() - 1) if self.bad else x + 1

        def __deepcopy__(self, memo):
            c = Flaky()
            c.bad = False
            return c

    net = torch.nn.Sequential(torch.nn.Linear(3, 3), Flaky(), torch.nn.ReLU(), torch.nn.Linear(3, 2))
    rows = compare_modules(net, torch.ones(2, 3), device="cpu")
    assert [(r["module"], r["differs"]) for r in rows] == [("0", False), ("1", True), ("2", False), ("3", False)]
    assert rows[1]["new_nonfinite"] == 6 and "aten.log.default" in rows[1]["ops"]


def test_nan_watch_names_the_tensors_and_restores_the_step():
    torch = pytest.importorskip("torch")
    from airlean.checks.nan import NanWatch
    net = torch.nn.Linear(2, 1)
    opt = torch.optim.SGD(net.parameters(), lr=0.1)
    watch = NanWatch(net, opt, keep=True)
    w0 = net.weight.detach().clone()
    for x in (torch.ones(1, 2), torch.full((1, 2), float("inf"))):
        watch.before(x)
        opt.zero_grad()
        loss = net(x).sum()
        loss.backward()
        bad = watch.check(loss)
        if bad:
            break
        opt.step()
    assert bad == {"step": 1, "nonfinite": ["loss", "grad weight"]}
    net.weight.data.fill_(7.0)
    batch = watch.restore()
    assert torch.isinf(batch[0]).all() and not torch.equal(net.weight, w0)
    assert not (net.weight == 7.0).any()
