"""Metal 4 convolution2d (MetalPerformancePrimitives) in the interpreter (tests/sem_ref/tensorops.py,
docs/apple-gpu.md 7). GPU-free: the cooperative destination layout, and the access footprint
(planted out-of-bounds tensors are reported, their correct twins are clean; toolchain only).
GPU: each kernel runs one convolution over strided device tensors whose extents can be smaller
than the operation, into a cooperative destination (`_ct`, loaded and stored for
multiply_accumulate) or a device tensor (`_dv`); the destination, the cooperative elements'
coordinates and the valid elements' values must equal the GPU's bit for bit."""
from __future__ import annotations

import zlib

import numpy as np
import pytest
from conftest import require_gpu_result
from sem_ref.tensorops import conv_layout

from airlean.dispatch import DEFINITE, SUSPECT, BufferBinding, Dispatch
from airlean.paths import VENVS

TORCH215 = VENVS / "torch215" / "bin" / "python"

SRC = r"""
#include <metal_stdlib>
#include <metal_tensor>
#include <MetalPerformancePrimitives/MetalPerformancePrimitives.h>
using namespace metal;
using namespace mpp::tensor_ops;
using ext4 = dextents<int32_t, 4>;
using str4 = array<int, 4>;

// p: extents then strides (innermost first) of A, W, C, then set_offsets(x, y)
template <typename TA, typename TW, typename TD, int O, int W, int H, int N, int C, int SW,
          int SH, int KX, int KY, int SX, int SY, int DX, int DY, int NSG, bool REL, bool ACC,
          bool COOP>
void conv(device TA* a, device TW* w, device TD* c, device const int* p, device int* o,
          device TD* e, uint tid) {
  auto A = tensor<device TA, ext4, tensor_inline>(a, ext4(p[0], p[1], p[2], p[3]),
                                                  str4{p[4], p[5], p[6], p[7]});
  auto B = tensor<device TW, ext4, tensor_inline>(w, ext4(p[8], p[9], p[10], p[11]),
                                                  str4{p[12], p[13], p[14], p[15]});
  auto D = tensor<device TD, ext4, tensor_inline>(c, ext4(p[16], p[17], p[18], p[19]),
                                                  str4{p[20], p[21], p[22], p[23]});
  constexpr auto desc = convolution2d_descriptor(int4(O, W, H, N), int4(C, SW, SH, N),
      int2(KX, KY), convolution2d_activation_layout::nhwc, convolution2d_weights_layout::hwio,
      int2(SX, SY), int2(DX, DY), 1, REL,
      ACC ? convolution2d_descriptor::mode::multiply_accumulate
          : convolution2d_descriptor::mode::multiply);
  convolution2d<desc, execution_simdgroups<NSG>> op;
  op.set_offsets(int2(p[24], p[25]));
  if (!COOP) { op.run(A, B, D); return; }
  auto cT = op.template get_destination_cooperative_tensor<decltype(A), decltype(B), TD>();
  if (ACC) cT.load(D);
  op.run(A, B, cT);
  cT.store(D);
  for (uint16_t i = 0; i < cT.get_capacity(); ++i) {
    auto x = cT.get_multidimensional_index(i);
    for (int j = 0; j < 4; ++j) o[(tid * 32 + i) * 4 + j] = x[j];
    e[tid * 32 + i] = cT.is_valid_element(i) ? cT[i] : TD(0);
  }
}

#define ARGS(TA, TW, TD) (device TA* a [[buffer(0)]], device TW* w [[buffer(1)]], \
  device TD* c [[buffer(2)]], device const int* p [[buffer(3)]], device int* o [[buffer(4)]], \
  device TD* e [[buffer(5)]], uint tid [[thread_index_in_threadgroup]])
#define K(NAME, TA, TW, TD, ...) \
  kernel void NAME##_ct ARGS(TA, TW, TD) { conv<TA, TW, TD, __VA_ARGS__, true>(a, w, c, p, o, e, tid); } \
  kernel void NAME##_dv ARGS(TA, TW, TD) { conv<TA, TW, TD, __VA_ARGS__, false>(a, w, c, p, o, e, tid); }
K(f32, float, float, float, 8, 4, 4, 1, 8, 6, 6, 3, 3, 1, 1, 1, 1, 4, false, false)
K(f32_acc_b2, float, float, float, 8, 4, 4, 2, 8, 6, 6, 3, 3, 1, 1, 1, 1, 2, false, true)
K(f16_torch, half, half, float, 32, 8, 8, 1, -1, 16384, 16384, 3, 3, 1, 1, 1, 1, 2, true, true)
K(f16, half, half, half, 16, 8, 4, 1, 16, 10, 8, 3, 3, 2, 1, 1, 2, 2, true, true)
K(bf16, bfloat, bfloat, bfloat, 16, 8, 4, 1, 16, 12, 9, 5, 3, 1, 2, 2, 1, 2, false, true)
K(bf16_f32, bfloat, bfloat, float, 8, 5, 3, 1, 8, 7, 5, 3, 3, 1, 1, 1, 1, 1, false, true)
K(i8, int8_t, int8_t, int, 8, 8, 8, 1, 8, 16, 16, 1, 1, 2, 2, 1, 1, 2, false, true)
K(u8_i8, uint8_t, int8_t, int, 8, 4, 4, 1, 8, 6, 6, 3, 3, 1, 1, 1, 1, 1, false, true)
"""

NP = {"float": np.float32, "half": np.float16, "bfloat": np.uint16, "int8_t": np.int8,
      "uint8_t": np.uint8, "int": np.int32}
# name: types, destination (O, W, H, N), source channels, kernel (x, y), SIMD-groups
CASES = {
    "f32": ("float", "float", "float", (8, 4, 4, 1), 8, (3, 3), 4),
    "f32_acc_b2": ("float", "float", "float", (8, 4, 4, 2), 8, (3, 3), 2),
    "f16_torch": ("half", "half", "float", (32, 8, 8, 1), 16, (3, 3), 2),
    "f16": ("half", "half", "half", (16, 8, 4, 1), 16, (3, 3), 2),
    "bf16": ("bfloat", "bfloat", "bfloat", (16, 8, 4, 1), 16, (5, 3), 2),
    "bf16_f32": ("bfloat", "bfloat", "float", (8, 5, 3, 1), 8, (3, 3), 1),
    "i8": ("int8_t", "int8_t", "int", (8, 8, 8, 1), 8, (1, 1), 2),
    "u8_i8": ("uint8_t", "int8_t", "int", (8, 4, 4, 1), 8, (3, 3), 1),
}


def _st(shape):
    """Packed strides, innermost first, of an array of shape (N, H, W, C)."""
    return [1, shape[3], shape[3] * shape[2], shape[3] * shape[2] * shape[1]]


def _values(rng, t, shape, special=False):
    if t in ("int8_t", "uint8_t", "int"):
        lo, hi = {"int8_t": (-128, 128), "uint8_t": (0, 256), "int": (-1000, 1000)}[t]
        return rng.integers(lo, hi, shape).astype(NP[t])
    x = (rng.standard_normal(shape) * 3).astype(np.float32)
    if special:
        m = rng.random(shape) < 0.04
        x[m] = rng.choice(np.array([np.nan, np.inf, -np.inf, 1e-40, -1e-40, 1.5e-38, 3e38, 0.0,
                                    -0.0], np.float32), int(m.sum()))
    if t == "bfloat":
        return (x.view(np.uint32) >> 16).astype(np.uint16)
    with np.errstate(over="ignore"):
        return x.astype(NP[t])


def _case(name, kind, edge, special=False, seed=0):
    """(threads, arrays). edge: activation extents short of the buffer, weight extents short
    of the kernel (the GPU reads past them), offsets that reach the padding."""
    ta, tw, td, (O, W, H, N), C, (KX, KY), nsg = CASES[name]
    rng = np.random.default_rng(seed)
    a_full, w_full, c_full = (N, 2 * H + 4, 2 * W + 4, C), (KY, KX, C, O), (N, H, W, O)
    a_ext = (max(1, N - 1), H + 1, W, C - 3) if edge else a_full
    w_ext = (KY - 1, KX, C - 2, O - 3) if edge else w_full
    c_ext = (N, H, W, O - 2) if edge else c_full
    off = (-1, 2) if edge else (0, 0)
    p = np.array([*a_ext[::-1], *_st(a_full), *w_ext[::-1], *_st(w_full), *c_ext[::-1],
                  *_st(c_full), *off], np.int32)
    nt = 32 * nsg
    return nt, [_values(rng, ta, a_full, special), _values(rng, tw, w_full, special),
                _values(rng, td, c_full, special), p, np.zeros(nt * 32 * 4, np.int32),
                np.zeros(nt * 32, NP[td])]


def _dispatch(kernel, arrays, nt, lengths=None):
    bufs = [BufferBinding(index=i, length=(lengths or {}).get(i, a.nbytes),
                          data=a.tobytes()[:(lengths or {}).get(i, a.nbytes)], data_valid=True)
            for i, a in enumerate(arrays)]
    return Dispatch(kernel=kernel, dispatch_kind="threads", grid=(nt, 1, 1),
                    threads_per_threadgroup=(nt, 1, 1), buffers=bufs)


@pytest.fixture(scope="module")
def ll():
    from conftest import metal_toolchain
    if not metal_toolchain():
        pytest.skip("Metal compiler not available")
    from airlean.air.compile import compile_metal, std_supported
    if not std_supported("metal4.0"):
        pytest.skip("Metal 4.0 toolchain required")
    return str(compile_metal(text=SRC, std="metal4.0"))


def _interp(ll, d):
    from air_ref.parse import load_kernel
    from sem_ref import run_dispatch
    return run_dispatch(load_kernel(ll, d.kernel), d)


# --------------------------------------------------------------------------- layout (GPU-free)

def test_conv_layout_measured_points():
    """Measured coordinates of the cooperative destination (docs/apple-gpu.md 7)."""
    # PyTorch 2.15 conv3d_mpp: 32 x 8 x 8 over 2 SIMD-groups; SIMD-group 1 starts at row 4
    lay = conv_layout(32, 8, 8, 1, 2, 0)
    assert len(lay) == 32 and lay[:4] == ((0, 0, 0, 0, True), (1, 0, 0, 0, True),
                                          (8, 0, 0, 0, True), (9, 0, 0, 0, True))
    assert conv_layout(32, 8, 8, 1, 2, 33)[0][:4] == (2, 0, 4, 0)
    # 4 x 4 over 4 SIMD-groups: 4 x 2 pixel blocks, SIMD-groups 2 and 3 hold x = 4..7 (invalid)
    assert conv_layout(8, 4, 4, 1, 4, 31)[0] == (6, 3, 1, 0, True)
    assert conv_layout(8, 4, 4, 1, 4, 64)[0] == (0, 4, 0, 0, False)
    # 64 x 2 over 2: tiles of 2 x 2 blocks dealt round-robin
    assert [e[1:3] for e in conv_layout(12, 64, 2, 1, 2, 0)[::4]][:5] == \
        [(0, 0), (8, 0), (0, 1), (8, 1), (32, 0)]
    assert conv_layout(8, 4, 4, 1, 3, 0) is None


def test_conv_layout_covers_each_position_once():
    for O, W, H, N, nsg in [(8, 4, 4, 1, 4), (20, 7, 5, 2, 8), (3, 64, 24, 1, 2), (16, 1, 16, 1, 16)]:
        valid = [e[:4] for t in range(32 * nsg) for e in conv_layout(O, W, H, N, nsg, t) if e[4]]
        assert sorted(valid) == sorted((o, x, y, n) for o in range(O) for x in range(W)
                                       for y in range(H) for n in range(N))


# --------------------------------------------------------------------------- footprint (toolchain)

def _oob(r):
    return sorted({(f.kind, f.tier) for f in r.findings if f.kind.startswith("oob")})


@pytest.mark.toolchain
@pytest.mark.parametrize("kind", ["ct", "dv"])
def test_conv_correct_kernels_are_clean(ll, kind):
    for name in ("f32_acc_b2", "bf16", "u8_i8"):
        for edge in (False, True):
            nt, arrays = _case(name, kind, edge)
            r = _interp(ll, _dispatch(f"{name}_{kind}", arrays, nt))
            assert r.unsupported is None, r.unsupported
            assert r.findings == [], (name, edge, r.findings[:2])


@pytest.mark.toolchain
@pytest.mark.parametrize("kind", ["ct", "dv"])
@pytest.mark.parametrize("what,binding", [
    ("activation rows past the buffer", 0),
    ("weight rows past the extent and the buffer", 1),
    ("activation batch past the extent and the buffer", 0),
    ("destination past the buffer", 2)])
def test_conv_planted_oob_is_reported(ll, kind, what, binding):
    """Each tensor cut short of what the operation touches (MEASURED footprint) gives an
    out-of-bounds finding; the same launch with the whole buffer is clean (above)."""
    name = "f32_acc_b2"
    nt, arrays = _case(name, kind, edge=False)
    a, w, c, p = arrays[:4]
    if what.startswith("activation rows"):
        cut = 4 * _st(a.shape)[2] * 4           # 4 of the 5 rows the operation reads
    elif what.startswith("weight"):
        p[8 + 3] = 2                            # extent 2 rows of a 3 x 3 kernel: row 2 is read
        cut = 2 * _st(w.shape)[3] * 4
    elif "batch" in what:
        p[3] = 1                                # batch extent 1 of 2: batch 1 is read
        cut = _st(a.shape)[3] * 4
    else:
        cut = c.nbytes - 4 * 8                  # the last pixel's channels
    r = _interp(ll, _dispatch(f"{name}_{kind}", arrays, nt, {binding: cut}))
    assert r.unsupported is None, r.unsupported
    want = "oob-write" if binding == 2 else "oob-read"
    assert (want, DEFINITE) in _oob(r), (what, _oob(r))


# MEASURED: written outside the destination at addresses not modelled: a SUSPECT oob-write
# (MEASURED on Apple's tensor ops), then the launch stops
UNMODELLED = {
    ("f32", "ct", None): "4 SIMD-groups for 4 x 4: two hold no position, and store past it",
    ("bf16_f32", "dv", None): "5 x 3 into a tensor: tiles of 4 x 2 reach past it",
    ("f32", "dv", 17): "a tensor of width 3 for 4",
    ("f32_acc_b2", "dv", 19): "a tensor of 1 batch for 2",
}


@pytest.mark.toolchain
@pytest.mark.parametrize("name,kind,field", list(UNMODELLED))
def test_conv_unmodelled_destination_stops(ll, name, kind, field):
    nt, arrays = _case(name, kind, edge=False)
    if field is not None:
        arrays[3][field] -= 1                   # one destination extent short
    r = _interp(ll, _dispatch(f"{name}_{kind}", arrays, nt))
    assert r.unsupported and "convolution2d" in r.unsupported, UNMODELLED[name, kind, field]
    assert [(f.kind, f.tier) for f in r.findings] == [("oob-write", SUSPECT)], r.findings
    assert "MetalPerformancePrimitives" in r.findings[0].message


# --------------------------------------------------------------------------- GPU

def _run_both(ll, kernel, arrays, nt):
    runner = pytest.importorskip("airlean.gpu.runner")
    d = _dispatch(kernel, arrays, nt)
    g = runner.run_on_gpu(d, code=ll, isolate=False)
    require_gpu_result(g)
    r = _interp(ll, d)
    assert r.unsupported is None, r.unsupported
    assert [f for f in r.findings if f.tier != "SUSPECT"] == []
    return r, g


@pytest.mark.gpu
@pytest.mark.parametrize("name,kind", [(n, k) for n in CASES for k in ("ct", "dv")
                                       if (n, k, None) not in UNMODELLED])
def test_conv_bit_exact(ll, name, kind):
    for edge in (False, True):
        nt, arrays = _case(name, kind, edge, seed=zlib.crc32(f"{name}{kind}{edge}".encode()))
        r, g = _run_both(ll, f"{name}_{kind}", arrays, nt)
        for i in (2, 4, 5):                 # destination, coordinates, valid elements
            assert r.buffers_out[i] == g.buffers_out[i], (edge, i)


@pytest.mark.gpu
@pytest.mark.parametrize("name,kind", [("f32", "dv"), ("f32_acc_b2", "ct"), ("bf16_f32", "ct")])
def test_conv_specials_bit_exact(ll, name, kind):
    """NaN, infinities, fp32 denormals (flushed), overflow; 0 * inf of a padding tap is NaN."""
    nt, arrays = _case(name, kind, edge=True, special=True, seed=5)
    r, g = _run_both(ll, f"{name}_{kind}", arrays, nt)
    assert r.buffers_out[2] == g.buffers_out[2]


@pytest.mark.gpu
def test_conv_reads_past_weight_and_batch_extents(ll):
    """The footprint the model reads past the extents is read by the GPU: an inf planted
    there reaches the result."""
    runner = pytest.importorskip("airlean.gpu.runner")
    for kernel, plant, ext in (("f32_dv", lambda a, w: w.__setitem__(np.s_[2], np.inf), (11, 2)),
                               ("f32_acc_b2_dv", lambda a, w: a.__setitem__(np.s_[1], np.inf),
                                (3, 1))):
        nt, arrays = _case(kernel.rsplit("_", 1)[0], kernel[-2:], edge=False)
        plant(arrays[0], arrays[1])
        arrays[3][ext[0]] = ext[1]
        g = runner.run_on_gpu(_dispatch(kernel, arrays, nt), code=ll, isolate=False)
        require_gpu_result(g)
        assert not np.isfinite(np.frombuffer(g.buffers_out[2], np.float32)).all(), kernel


TORCH_CONV3D = """
import torch
import torch.nn.functional as F
torch.manual_seed(0)
for C, K, s, dt in [(3, (3, 3, 3), 1, torch.float32), (16, (1, 3, 3), 1, torch.float16),
                    (5, (3, 3, 3), 2, torch.bfloat16)]:
    x = torch.randn(1, C, 4, 13, 11, device="mps", dtype=dt)
    w = torch.randn(32, C, *K, device="mps", dtype=dt)
    F.conv3d(x, w, torch.randn(32, device="mps", dtype=dt), stride=s, padding=1)
    torch.mps.synchronize()
"""


@pytest.mark.gpu
@pytest.mark.slow
@pytest.mark.corpus(TORCH215)
def test_torch_conv3d_mpp_bit_exact(tmp_path):
    """PyTorch 2.15's conv3d_mpp kernels (convolution2d into a cooperative destination per
    depth slice, ragged 13 x 11 edges, a dynamic channel count): analysed, clean, and every
    output equal to the GPU's."""
    from air_ref.parse import load_kernel
    from sem_ref import run_dispatch

    from airlean.engine.pipeline import ll_for_dispatch
    from airlean.gpu import runner
    from airlean.record.recorder import record
    ds = [d for d in record(TORCH_CONV3D, tmp_path / "c.jsonl", python=str(TORCH215))
          if d.kernel.startswith("conv3d_mpp")]
    assert len(ds) == 3, [d.kernel for d in ds]
    for d in ds:
        r = run_dispatch(load_kernel(str(ll_for_dispatch(d, None)[0]), d.kernel), d)
        assert r.unsupported is None and r.findings == [], (d.kernel, r.unsupported, r.findings)
        g = runner.run_on_gpu(d, isolate=False)
        assert all(g.buffers_out[k] == r.buffers_out[k] for k in g.buffers_out), d.kernel
