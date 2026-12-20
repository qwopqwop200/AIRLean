"""Reads outside the bound tensor's storage but inside its MTLBuffer (finding kind
`oob-tensor`, BUGS.md K1), and garbage that survives LLVM `freeze` (pytorch/pytorch#207536).

The recorder gives a binding `extent` = [lo, hi) bytes of the MTLBuffer that hold the tensor's
storage (airlean/record/pyhook/_airlean_torch_extents.py). Bytes outside a read-only input's storage read as
'stale' garbage; it is reported only when it reaches a device store inside a tensor, an
address or a branch that controls device stores, like uninitialised / inactive-lane data.
"""
import json
import struct
from pathlib import Path

import pytest

from airlean.dispatch import DEFINITE, SUSPECT, BufferBinding, BytesBinding, Dispatch, load_jsonl
from airlean.paths import VENVS
from airlean.record.reader import read_without_snapshots

SRC = Path(__file__).parents[1] / "kernels" / "sem_extent.metal"


def _f32(xs):
    return struct.pack(f"<{len(xs)}f", *xs)


def _i32(xs):
    return struct.pack(f"<{len(xs)}i", *xs)


def _buf(index, data, alloc, extent=None, src=None, offset=0, bid=None):
    data = data + bytes(alloc - len(data))           # allocator slack (here: zeros)
    return BufferBinding(index, alloc - offset, offset=offset, buffer_id=bid or f"b{index}",
                         alloc_length=alloc, data=data[offset:], data_valid=True,
                         extent=list(extent) if extent else None, extent_src=src)


def _disp(kernel, n, buffers, bytes_args=(), tpt=None):
    return Dispatch(kernel=kernel, dispatch_kind="threads", grid=(n, 1, 1),
                    threads_per_threadgroup=tpt or (n, 1, 1), buffers=buffers,
                    bytes_args=[BytesBinding(i, v) for i, v in bytes_args])


# --------------------------------------------------------------------------- no toolchain

def test_extent_fields_round_trip():
    d = _disp("k", 1, [_buf(0, b"\0" * 8, 16, (0, 8), "torch-input")])
    d2 = Dispatch.from_json(d.to_json())
    assert d2.buffers[0].extent == [0, 8] and d2.buffers[0].extent_src == "torch-input"
    old = json.loads(d.to_json())
    for b in old["buffers"]:
        del b["extent"], b["extent_src"]              # recordings made before extents existed
    assert Dispatch.from_json(old).buffers[0].extent is None


def test_output_extents_attached_from_meta(tmp_path):
    p = tmp_path / "r.jsonl"
    ds = [_disp("k", 1, [_buf(0, b"", 64, bid="0xa"), _buf(1, b"", 64, bid="0xb")])
          for _ in range(3)]
    for i, d in enumerate(ds):
        d.seq, d.pid = i, 7
    ds[1].buffers[1].extent, ds[1].buffers[1].extent_src = [0, 8], "torch-input"
    p.write_text("".join(d.to_json() + "\n" for d in ds))
    meta = [{"phase": "start", "pid": 7},
            {"phase": "extent", "pid": 7, "buffer": "0xa", "nbytes": 40, "seq_lo": 1, "seq_hi": 3},
            {"phase": "extent", "pid": 7, "buffer": "0xb", "nbytes": 24, "seq_lo": 0, "seq_hi": 3}]
    Path(str(p) + ".meta.jsonl").write_text("".join(json.dumps(m) + "\n" for m in meta))
    got = load_jsonl(str(p))
    assert got[0].buffers[0].extent is None                      # before the op began
    assert got[1].buffers[0].extent == [0, 40] and got[1].buffers[0].extent_src == "torch-output"
    assert got[1].buffers[1].extent == [0, 8]                    # an input extent wins
    assert got[1].buffers[1].extent_src == "torch-input"
    assert got[2].buffers[1].extent == [0, 24]


def test_output_extents_stay_in_their_process_image(tmp_path):
    # seq and buffer addresses are per process image (pid, epoch): another process, or the same
    # pid after an exec, with the same seq and address does not get the extent
    p = tmp_path / "r.jsonl"
    ds = [_disp("k", 1, [_buf(0, b"", 64, bid="0xa")]) for _ in range(3)]
    for d, (pid, epoch) in zip(ds, ((1, 5), (2, 5), (1, 6))):
        d.pid, d.epoch = pid, epoch
    p.write_text("".join(d.to_json() + "\n" for d in ds))
    meta = [{"phase": "start", "pid": 1, "epoch": 5}, {"phase": "start", "pid": 2, "epoch": 5},
            {"phase": "extent", "pid": 1, "epoch": 5, "buffer": "0xa", "nbytes": 40, "seq_lo": 0, "seq_hi": 1}]
    Path(str(p) + ".meta.jsonl").write_text("".join(json.dumps(m) + "\n" for m in meta))
    got = load_jsonl(str(p))
    assert [d.buffers[0].extent for d in got] == [[0, 40], None, None]
    # before format 1.1 an exec left a second start line under the same pid and no epoch
    meta = [{"phase": "start", "pid": 1}, {"phase": "start", "pid": 1},
            {"phase": "extent", "pid": 1, "buffer": "0xa", "nbytes": 40, "seq_lo": 0, "seq_hi": 1}]
    Path(str(p) + ".meta.jsonl").write_text("".join(json.dumps(m) + "\n" for m in meta))
    assert all(d.buffers[0].extent is None for d in load_jsonl(str(p)))


KSRC = ("[[kernel]] void custom_kernel_shift_float_float(\n"
        "  const device float* inp [[buffer(0)]],\n"
        "  device float* out [[buffer(1)]],\n"
        "  uint3 thread_position_in_grid [[thread_position_in_grid]]) {}\n")


def _call(name="shift", grid=(64, 1, 1), inp=256, out=256):
    """The record of a call of an mx.fast.metal_kernel kernel (pyhook/_airlean_mlx_kernels.py)."""
    return {"name": name, "grid": list(grid) if grid else None, "args": {"inp": inp, "out": out}}


def _launches(tmp_path, calls, shared=False, source=KSRC):
    """Two launches (seq 1 and 3) of custom kernel `shift`, read from a recording with the
    calls (seq, record) in its meta file; with `shared`, buffer(2) binds the input's MTLBuffer."""
    p = tmp_path / "c.jsonl"
    ds = []
    for seq in (1, 3):
        d = _disp("custom_kernel_shift_float_float", 64, [
            _buf(0, b"", 4096, offset=64, bid="0xa"), _buf(1, b"", 4096, bid="0xb")]
            + ([_buf(2, b"", 4096, bid="0xa")] if shared else []))
        d.source, d.seq, d.pid = source, seq, 7
        ds.append(d)
    p.write_text("".join(d.to_json() + "\n" for d in ds))
    meta = [{"phase": "start", "pid": 7}] + [
        {"phase": "mark", "pid": 7, "seq": s, "label": "airlean:args " + json.dumps(r)} for s, r in calls]
    Path(str(p) + ".meta.jsonl").write_text("".join(json.dumps(m) + "\n" for m in meta))
    return [[b.extent for b in d.buffers] for d in load_jsonl(str(p))]


def _each(r):
    """The record `r` for the call before each launch (seq 0 and 2)."""
    return [(0, r), (2, r)]


def test_kernel_arg_extents_from_the_calls(tmp_path):
    assert _launches(tmp_path, _each(_call())) == [[[64, 320], [0, 256]]] * 2
    d = load_jsonl(str(tmp_path / "c.jsonl"))[0]
    assert [b.extent_src for b in d.buffers] == ["kernel-arg"] * 2
    from airlean.record.recorder import marks
    assert marks(tmp_path / "c.jsonl") == {}           # the hook's marks are not the program's


NONE = [None, None]


KARG_CASES = [
    ([(0, _call(inp=128))] * 2, [[[64, 192], [0, 256]]] * 2),
    (_each(_call(inp=None)), [[None, [0, 256]]] * 2),        # strides unknown
    # MLX evaluates lazily: the second launch may come from either call, which disagree on inp
    ([(0, _call()), (2, _call(inp=512))], [[[64, 320], [0, 256]], [None, [0, 256]]]),
    (_each(_call(grid=(32, 1, 1))), [NONE, NONE]),            # another grid: another call
    (_each(_call(name="shif")), [NONE, NONE]),                # another kernel
    ([(0, _call()), (2, _call(grid=None) | {"args": None})],  # traced by mx.compile
     [[[64, 320], [0, 256]], NONE]),
    (_each(_call()) + [(2, {"name": None, "grid": None, "args": None})],   # any kernel
     [[[64, 320], [0, 256]], NONE]),
    (_each({"name": "shift"}), [NONE, NONE]),                 # a record that cannot be read
    (_each(_call(out=8192)), [[[64, 320], None]] * 2),        # larger than the MTLBuffer
    # a launch without a recorded call (the API taken before the hook) or a call never
    # evaluated: the counts differ, so no launch of the kernel can be matched to its call
    ([(0, _call())], [NONE, NONE]),
    (_each(_call()) + [(2, _call())], [NONE, NONE]),
]


@pytest.mark.parametrize("calls, want", KARG_CASES)
def test_kernel_arg_extents_only_when_every_candidate_call_agrees(tmp_path, calls, want):
    assert _launches(tmp_path, calls) == want
    bare, full = read_without_snapshots(tmp_path / "c.jsonl")   # the hazard checker's reader
    assert [[b.extent for b in d.buffers] for d in bare] == want
    assert [[b.extent for b in full(d).buffers] for d in bare] == want


def test_kernel_arg_extent_needs_every_binding_of_its_buffer(tmp_path):
    # buffer(2), the input's MTLBuffer, is a parameter without a size: no extent for that buffer
    src = KSRC.replace("  uint3", "  device float* inp2 [[buffer(2)]],\n  uint3")
    assert _launches(tmp_path, _each(_call()), shared=True, source=src)[0] == [None, [0, 256], None]
    # bound but not in the kernel's signature (left on the encoder by an earlier kernel)
    assert _launches(tmp_path, _each(_call()), shared=True)[0] == [[64, 320], [0, 256], None]


def test_freeze_keeps_garbage_but_stops_poison():
    from sem_ref.compile import _freeze_shadow
    from sem_ref.state import Bad
    for k in ("inactive", "stale"):
        b = Bad(k, 1, False)
        assert _freeze_shadow(b) is b
        assert _freeze_shadow((0, b))[1] is b
    for k in ("int-overflow", "undef", "uninit", "gep-oob"):
        assert _freeze_shadow(Bad(k, 1, False)) == 1


# --------------------------------------------------------------------------- interpreter

@pytest.fixture(scope="module")
def ll():
    from conftest import metal_toolchain
    if not metal_toolchain():
        pytest.skip("Metal compiler not available")
    from airlean.air.compile import compile_metal
    return str(compile_metal(SRC))


def _run(ll, d):
    from air_ref.parse import load_kernel
    from sem_ref import run_dispatch
    return run_dispatch(load_kernel(ll, d.kernel), d)


def _kinds(r, tier=None):
    return [(f.kind, f.tier) for f in r.findings if tier is None or f.tier == tier]


def _gather(idx, out_extent=(0, 16), w_extent=(0, 37 * 4), w_src="torch-input"):
    w = _f32([float(i) for i in range(37)])          # 37 floats = 148 bytes in a 256-byte buffer
    return _disp("gather_rows", 4, [
        _buf(0, w, 256, w_extent, w_src),
        _buf(1, _i32(idx), 256, (0, 16), "torch-input"),
        _buf(2, b"", 256, out_extent, "torch-output" if out_extent else None)])


@pytest.mark.toolchain
def test_gather_past_tensor_is_definite(ll):
    """K1 shape: index == number of rows reads the slack after the weight and stores it."""
    r = _run(ll, _gather([0, 5, 37, 36]))
    f = [x for x in r.findings if x.kind == "oob-tensor"]
    assert [(x.tier, x.details["offset"]) for x in f] == [(DEFINITE, 148)]
    assert f[0].details["extent"] == [0, 148] and f[0].details["alloc_length"] == 256
    assert "outside the bound tensor's storage" in f[0].message



@pytest.mark.toolchain
def test_gather_past_kernel_arg_is_definite(ll):
    """The extent of an array passed to a custom kernel bounds its reads like a tensor's."""
    r = _run(ll, _gather([0, 5, 37, 36], w_src="kernel-arg"))
    assert [(x.tier, x.details["offset"]) for x in r.findings if x.kind == "oob-tensor"] == [(DEFINITE, 148)]

@pytest.mark.toolchain
def test_gather_past_annotation_is_oob_annotated(ll):
    """An extent the program declared (airlean.client.extent) bounds reads like a tensor's, as
    its own kind, which the preview gate caps at SUSPECT and no rule makes CONFIRMED."""
    from airlean.engine.findings import gate_preview, tier_violation
    r = _run(ll, _gather([0, 5, 37, 36], w_src="annotation"))
    f = [x for x in r.findings if x.kind.startswith("oob-")]
    assert [(x.kind, x.tier, x.details["offset"]) for x in f] == [("oob-annotated", DEFINITE, 148)]
    assert "per the program's annotation" in f[0].message and tier_violation(f[0]) is None
    gate_preview(f)
    assert f[0].tier == SUSPECT and f[0].details["preview_tier"] == DEFINITE
    f[0].tier, f[0].details["observed"], f[0].details["inputs_exact"] = "confirmed", "gpu-validation", True
    assert tier_violation(f[0])


@pytest.mark.toolchain
def test_gather_in_bounds_is_clean(ll):
    r = _run(ll, _gather([0, 5, 36, 36]))
    assert _kinds(r) == []


@pytest.mark.toolchain
def test_no_extent_no_finding(ll):
    """Without host extents (MLX, old recordings) the whole MTLBuffer is the bound."""
    r = _run(ll, _gather([0, 5, 37, 36], out_extent=None, w_extent=None))
    assert _kinds(r) == []


@pytest.mark.toolchain
def test_output_extent_unknown_is_suspect(ll):
    r = _run(ll, _gather([0, 5, 37, 36], out_extent=None))
    assert _kinds(r) == [("oob-tensor", SUSPECT)]


@pytest.mark.toolchain
def test_output_extent_alone_is_not_a_read_bound(ll):
    """An op result's extent (known only after the op) never bounds reads: its buffer may have
    held a freed temporary earlier in the op."""
    r = _run(ll, _gather([0, 5, 37, 36], w_src="torch-output"))
    assert _kinds(r) == []


@pytest.mark.toolchain
def test_masked_vector_tail_is_clean(ll):
    """float4 loads of the last partial vector read slack; the masked lanes are discarded."""
    n = 10
    d = _disp("masked_vec_tail", 3, [
        _buf(0, _f32([1.0] * n), 256, (0, 4 * n), "torch-input"),
        _buf(1, b"", 256, (0, 4 * n), "torch-output")], bytes_args=[(2, struct.pack("<I", n))])
    r = _run(ll, d)
    assert _kinds(r) == []


@pytest.mark.toolchain
def test_vector_copy_slack_to_slack_is_clean(ll):
    """The tail float4 copies slack into the destination's slack only."""
    n = 10
    d = _disp("vec_copy", 3, [
        _buf(0, _f32([1.0] * n), 256, (0, 4 * n), "torch-input"),
        _buf(1, b"", 256, (0, 4 * n), "torch-output")])
    r = _run(ll, d)
    assert _kinds(r) == []


@pytest.mark.toolchain
def test_vector_copy_into_a_bigger_tensor_is_definite(ll):
    n = 10
    d = _disp("vec_copy", 3, [
        _buf(0, _f32([1.0] * n), 256, (0, 4 * n), "torch-input"),
        _buf(1, b"", 256, (0, 48), "torch-output")])
    r = _run(ll, d)
    assert _kinds(r) == [("oob-tensor", DEFINITE)]


@pytest.mark.toolchain
def test_view_reading_before_its_offset_stays_in_storage(ll):
    """A negative-stride view binds the last element and reads backwards: the storage, not the
    view, is the extent."""
    w = _f32([float(i) for i in range(8)])
    d = _disp("reverse_view", 8, [
        _buf(0, w, 256, (0, 32), "torch-input", offset=28),
        _buf(1, b"", 256, (0, 32), "torch-output")])
    r = _run(ll, d)
    assert [k for k in _kinds(r) if k[0] == "oob-tensor"] == []


@pytest.mark.toolchain
def test_stale_value_used_as_address(ll):
    d = _disp("stale_index", 4, [
        _buf(0, _i32([0, 1, 2, 3]), 256, (0, 16), "torch-input"),
        _buf(1, _f32([0.0] * 64), 256, (0, 256), "torch-input"),
        _buf(2, b"", 256, (0, 16), "torch-output")])
    r = _run(ll, d)
    f = [x for x in r.findings if x.kind == "oob-tensor"]
    assert f and all(x.tier == DEFINITE for x in f)
    assert any("memory address" in x.message for x in f)


def _prod64(n):
    return _disp("prod64_tg", n, [
        _buf(0, _i32([2] * n), 256),
        _buf(1, b"", 256)], bytes_args=[(2, struct.pack("<I", n))], tpt=(n, 1, 1))


@pytest.mark.toolchain
def test_inactive_lane_garbage_through_freeze_and_threadgroup_memory(ll):
    """pytorch/pytorch#207536: 33 threads; the second simdgroup's single lane multiplies in
    values shuffled from inactive lanes, and the product reaches out[0] through threadgroup
    memory and the first simdgroup. `freeze` in the shuffle loop used to drop the garbage."""
    src = Path(ll).read_text()
    assert " freeze " in src
    r = _run(ll, _prod64(33))
    assert ("inactive-lane-read", DEFINITE) in _kinds(r)


@pytest.mark.toolchain
def test_full_simdgroups_have_no_inactive_lanes(ll):
    r = _run(ll, _prod64(64))
    assert _kinds(r) == []


# --------------------------------------------------------------------------- recorder (GPU)

TORCH215 = VENVS / "torch215" / "bin" / "python"


def _record(code, path, python=None):
    from airlean.record.recorder import record
    return record(code, path, python=python)


@pytest.mark.gpu
def test_recorded_torch_storage_extents(tmp_path):
    pytest.importorskip("torch")
    code = ("import torch\n"
            "w = torch.randn(37, 8, device='mps')\n"
            "v = w[3:]\n"                                   # a view: the storage is the extent
            "r = v * 2\n"
            "torch.mps.synchronize()\n")
    ds = _record(code, tmp_path / "e.jsonl")
    mul = [d for d in ds if d.kernel.startswith("mul")]
    assert mul, [d.kernel for d in ds]
    bs = mul[0].buffers
    ins = [b for b in bs if b.extent_src == "torch-input"]
    outs = [b for b in bs if b.extent_src == "torch-output"]
    assert [(b.extent, b.offset) for b in ins] == [([0, 37 * 8 * 4], 3 * 8 * 4)]
    assert [b.extent for b in outs] == [[0, 34 * 8 * 4]]
    assert all(b.extent[1] <= b.alloc_length for b in ins + outs)


K1 = """
import torch
import torch.nn.functional as F
torch.manual_seed(0)
w = torch.randn(37, 8, device="mps")
off = torch.tensor([0], device="mps")
torch.mps.synchronize()
r = F.embedding_bag(torch.tensor([1, {idx}], device="mps"), w, off, mode="sum")
torch.mps.synchronize()
"""


@pytest.mark.gpu
@pytest.mark.slow
@pytest.mark.corpus(TORCH215)
@pytest.mark.parametrize("idx,bug", [(37, True), (36, False)])
def test_k1_embedding_bag_index_equal_to_rows(tmp_path, idx, bug):
    """BUGS.md K1: MPS embedding_bag accepts index == num_weights (`>` instead of `>=`) and
    reads the row after the weight, inside the MTLBuffer the allocator rounded up."""
    from airlean.analyze import analyze_dispatches
    ds = _record(K1.format(idx=idx), tmp_path / "k1.jsonl", python=str(TORCH215))
    eb = [d for d in ds if d.kernel.startswith("embedding_bag")]
    assert eb
    a = analyze_dispatches(eb, gpu=False, workers=1)
    got = [(f.kind, f.tier) for f in a.findings if f.kind == "oob-tensor"]
    assert got == ([("oob-tensor", DEFINITE)] if bug else [])


PROD = """
import torch
x = torch.randint(1, 3, (3, 33), dtype=torch.int32, device="mps")
torch.mps.synchronize()
r = torch.compile(lambda a: a.prod(-1))(x)
torch.mps.synchronize()
print(r.cpu().tolist(), x.cpu().prod(-1).tolist())
"""


@pytest.mark.gpu
@pytest.mark.slow
@pytest.mark.corpus(TORCH215)
def test_inductor_int_prod_inactive_lanes(tmp_path):
    """pytorch/pytorch#207536 found by the sanitizer: torch.compile still compiles under the
    extent mode, and the generated reduction's inactive-lane reads reach the output."""
    from airlean.analyze import analyze_dispatches
    ds = _record(PROD, tmp_path / "p.jsonl", python=str(TORCH215))
    gen = [d for d in ds if d.kernel.startswith("generated_kernel")]
    assert gen, [d.kernel for d in ds]
    a = analyze_dispatches(ds, gpu=True, workers=1, repeats=1)
    got = {(f.kind, f.tier) for f in a.findings if f.kernel.startswith("generated_kernel")}
    assert ("inactive-lane-read", DEFINITE) in got


FLEX = """
import torch
from torch.nn.attention.flex_attention import flex_attention
torch.manual_seed(0)
q, k, v = (torch.randn(1, 2, 16, 8) for _ in range(3))
def score_mod(s, b, h, qi, kvi):
    return s + (qi - kvi).to(s.dtype) * 0.1
r = flex_attention(q.to("mps"), k.to("mps"), v.to("mps"), score_mod=score_mod)
torch.mps.synchronize()
import numpy as np
np.save({out!r}, r.cpu().numpy())
"""


@pytest.mark.gpu
@pytest.mark.slow
@pytest.mark.corpus(TORCH215)
def test_extent_mode_is_transparent_to_higher_order_operators(tmp_path):
    """An eager flex_attention (a HigherOrderOperator) must run under the recorder exactly as
    without it: a TorchDispatchMode that does not declare `supports_higher_order_operators`
    makes it raise NotImplementedError ("no rule registered for HigherOrderOperator")."""
    import subprocess

    import numpy as np
    plain = tmp_path / "plain.npy"
    subprocess.run([str(TORCH215), "-c", FLEX.format(out=str(plain))], check=True,
                   capture_output=True, timeout=120)
    rec = tmp_path / "rec.npy"
    ds = _record(FLEX.format(out=str(rec)), tmp_path / "f.jsonl", python=str(TORCH215))
    assert ds
    assert np.array_equal(np.load(plain), np.load(rec))


PINV = """
import torch
torch.manual_seed(0)
a = torch.randn(5, 5, dtype=torch.complex64, device="mps")
r = torch.linalg.pinv(a)
torch.mps.synchronize()
import numpy as np
np.save({out!r}, r.cpu().numpy())
"""


@pytest.mark.gpu
@pytest.mark.corpus(TORCH215)
def test_extent_mode_keeps_conjugate_views_of_composite_ops(tmp_path):
    """Inside __torch_dispatch__ PyTorch excludes the Conjugate, Negative and ZeroTensor keys, and
    the exclusion leaks into the ops a composite kernel calls: complex `linalg.pinv` (U.mH()
    inside) returned wrong values under the recorder (error 1.4; test_mps failed)."""
    import subprocess

    import numpy as np
    plain = tmp_path / "plain.npy"
    subprocess.run([str(TORCH215), "-c", PINV.format(out=str(plain))], check=True,
                   capture_output=True, timeout=120)
    rec = tmp_path / "rec.npy"
    assert _record(PINV.format(out=str(rec)), tmp_path / "p.jsonl", python=str(TORCH215))
    assert np.array_equal(np.load(plain), np.load(rec))


TORCHNIGHTLY = VENVS / "torchnightly" / "bin" / "python"
MODE_PROG = """
import sys
import numpy as np
import torch
torch.manual_seed(0)
a = torch.randn(5, 7).to("mps")
np.save(sys.argv[1], (a * 2 + 1).cumsum(1).cpu().numpy().ravel())
"""


@pytest.mark.gpu
@pytest.mark.parametrize(
    "python",
    [
        pytest.param(TORCH215, marks=pytest.mark.corpus(TORCH215), id="2.15"),
        pytest.param(TORCHNIGHTLY, marks=pytest.mark.corpus(TORCHNIGHTLY), id="nightly"),
    ],
)
def test_no_torch_mode_records_without_the_mode(tmp_path, python):
    """`--no-torch-mode` records without the recorder's TorchDispatchMode (any such mode changes
    a few PyTorch results, docs/usage.md). The meta file says which way each process ran (the
    `mode` of the `airlean:lib` mark); both ways give the plain run's results here."""
    import subprocess

    import numpy as np

    from airlean import cli
    from airlean.record.reader import meta_images
    prog = tmp_path / "prog.py"
    prog.write_text(MODE_PROG)
    subprocess.run([str(python), str(prog), str(tmp_path / "plain.npy")], check=True, capture_output=True, timeout=120)
    plain = np.load(tmp_path / "plain.npy")
    for flag, mode in (([], True), (["--no-torch-mode"], False)):
        rec, res = tmp_path / f"r{mode}.jsonl", tmp_path / f"r{mode}.npy"
        assert cli.main(["record", "-q", str(rec), *flag, "--", str(python), str(prog), str(res)]) == 0
        assert [im.get("torch_mode") for im in meta_images(rec).values()] == [mode]
        assert np.array_equal(plain, np.load(res))


# --------------------------------------------------------------------------- custom kernels (GPU)

MLX0325 = VENVS / "mlx0325" / "bin" / "python"

MLX_KERNEL = """
import mlx.core as mx
k = mx.fast.metal_kernel(name="shift", input_names=["inp"], output_names=["out"],
                         source="uint t = thread_position_in_grid.x;\\n" + {body!r},
                         ensure_row_contiguous={contiguous})
x = mx.arange(8200, dtype=mx.float32)
for inp in {inputs}:
    (y,) = k(inputs=[inp], output_shapes=[(4100,)], output_dtypes=[mx.float32],
             grid=(4100, 1, 1), threadgroup=(256, 1, 1))
    mx.eval(y)
"""
# sliced, strided, broadcast and transposed views of 4100 elements
VIEWS = "[x[3:4103], x[::2], mx.broadcast_to(x[:1], (4100,)), x[:4100].reshape(41, 100).T]"


def _custom(tmp_path, code, python, kernel):
    """(kernel launches, (kind, tier) of their findings) of a recorded program."""
    if not Path(python).exists():
        pytest.skip(f"needs {python}")
    from airlean.analyze import analyze_dispatches
    ds = [d for d in _record(code, tmp_path / "k.jsonl", python=str(python)) if d.kernel.startswith(kernel)]
    assert ds
    return ds, [(f.kind, f.tier) for f in analyze_dispatches(ds, gpu=False, workers=1).findings]


@pytest.mark.gpu
@pytest.mark.corpus(MLX0325)
@pytest.mark.parametrize("body, found", [
    ("out[t] = inp[t + 1];", [("oob-tensor", DEFINITE)]),       # one past the array
    ("out[t] = t + 1 < inp_shape[0] ? inp[t + 1] : 0.0f;", []),
])
def test_mlx_custom_kernel_read_past_its_input(tmp_path, body, found):
    """The array's size bounds a custom kernel's reads, inside MLX's rounded-up buffer."""
    code = MLX_KERNEL.format(body=body, contiguous=True, inputs="[mx.arange(4100, dtype=mx.float32)]")
    ds, got = _custom(tmp_path, code, MLX0325, "custom_kernel_shift")
    assert [b.extent_src for b in ds[0].buffers if b.extent] == ["kernel-arg"] * 2
    assert got == found


@pytest.mark.gpu
@pytest.mark.corpus(MLX0325)
@pytest.mark.parametrize("body, contiguous", [
    ("out[t] = inp[t];", True),                  # MLX copies the inputs that are not row-contiguous
    ("out[t] = inp[elem_to_loc(t, inp_shape, inp_strides, inp_ndim)];", False),
])
def test_mlx_custom_kernel_over_views_is_clean(tmp_path, body, contiguous):
    ds, got = _custom(tmp_path, MLX_KERNEL.format(body=body, contiguous=contiguous, inputs=VIEWS),
                      MLX0325, "custom_kernel_shift")
    assert len(ds) == 4 and got == []
    ins = [d.buffers[0] for d in ds]
    if contiguous:                               # the slice is bound at its offset
        assert (ins[0].offset, ins[0].extent) == (12, [12, 12 + 16400])
    else:                                        # strides unknown to the hook: no extent
        assert all(b.extent is None for b in ins)


TORCH_KERNEL = """
import torch
lib = torch.mps.compile_shader('''
kernel void shift(device float* out [[buffer(0)]], const device float* inp [[buffer(1)]],
                  constant uint& s [[buffer(2)]], uint t [[thread_position_in_grid]]) {{
  {body}
}}''')
x = torch.arange(4103, device="mps", dtype=torch.float32)
for inp, s in {inputs}:
    lib.shift(torch.empty(4100, device="mps"), inp, s)
torch.mps.synchronize()
"""


@pytest.mark.gpu
@pytest.mark.corpus(TORCH215)
@pytest.mark.parametrize("body, inputs, found", [
    ("out[t] = inp[t * s + 1];", "[(x[3:], 1)]", [("oob-tensor", DEFINITE)]),
    ("out[t] = t + 1 < 4100 ? inp[t * s + 1] : 0.0f;", "[(x[3:], 1)]", []),
    # sliced, strided and broadcast: the storage is the extent, the kernel uses the stride
    ("out[t] = inp[t * s];", "[(x[3:], 1), (torch.arange(8200., device='mps')[::2], 2), "
                             "(x[:1].expand(4100), 0)]", []),
])
def test_torch_compile_shader_kernel_read_past_its_input(tmp_path, body, inputs, found):
    ds, got = _custom(tmp_path, TORCH_KERNEL.format(body=body, inputs=inputs), TORCH215, "shift")
    assert all(b.extent_src == "torch-input" for d in ds for b in d.buffers[:2])
    assert got == found


def _reversed(before):
    idx = BufferBinding(0, 4, offset=12, buffer_id="idx", alloc_length=16, data=_i32([3]),
                        data_valid=True, data_before=_i32([0, 1, 2]) if before else None)
    return _disp("scatter_reversed", 4, [idx, _buf(1, b"", 16)])


@pytest.mark.toolchain
def test_bytes_before_the_binding_offset_are_the_recorded_ones(ll):
    # H-mlx4650: idx[::-1] binds the last element; reads before it get data_before
    assert _kinds(_run(ll, _reversed(True))) == []


@pytest.mark.toolchain
def test_generated_bytes_before_the_offset_are_tainted(ll):
    # without data_before those bytes are generated: an index read there is unknown, so an
    # out-of-bounds write through it is at most SUSPECT (the allocation is not `clean`)
    assert DEFINITE not in {t for _k, t in _kinds(_run(ll, _reversed(False)))}


@pytest.mark.toolchain
@pytest.mark.parametrize("kind,grid,tpt", [("threads", (0, 1, 1), (4, 1, 1)),
                                           ("threads", (4, 1, 1), (0, 1, 1)),
                                           ("threadgroups", (1, 1, 1), (0, 1, 1))])
def test_a_launch_without_threads_runs_nothing(ll, kind, grid, tpt):
    # H-ggml28306 launched 0 threads; the interpreter crashed (ZeroDivisionError) or ran one
    d = Dispatch(kernel="scatter_reversed", dispatch_kind=kind, grid=grid,
                 threads_per_threadgroup=tpt, buffers=[_buf(0, _i32([0, 1, 2, 3]), 16),
                                                       _buf(1, b"", 16)])
    r = _run(ll, d)
    assert r.findings == [] and r.unsupported is None and "no threads" in r.notes[-1]


def test_mlx_import_function_keeps_its_return_value():
    """`mx.import_function(path, return_metadata=True)` returns (function, metadata); the pyhook
    wraps the function and keeps the tuple (MLX 0.32.5 test_export_import_metadata failed)."""
    import importlib.util
    import types
    spec = importlib.util.spec_from_file_location(
        "_airlean_mlx_kernels", Path(__file__).parents[2] / "airlean/record/pyhook/_airlean_mlx_kernels.py")
    hook = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(hook)
    marks = []

    def load(path, return_metadata=False):
        fun = lambda x: [x + 1]  # noqa: E731
        return (fun, '{"lr": 0.1}') if return_metadata else fun
    mx = types.SimpleNamespace(import_function=load)
    hook._wrap_import(mx, marks.append)
    fun, meta = mx.import_function("f.mlxfn", return_metadata=True)
    assert (fun(1), meta) == ([2], '{"lr": 0.1}')
    assert mx.import_function("f.mlxfn")(2) == [3]
    assert len(marks) == 2 and marks[0].startswith(b"airlean:args ")
