"""Appended known upstream bug signatures for the API fuzzer (`airlean.fuzz.triage`)."""
from __future__ import annotations

import math
import re

import numpy as np

from . import dtypes as D
from . import triage as _triage
from .core import Case
from .triage import KnownBug, _nan_in, _sample_points

APPENDED_KNOWN_BUGS: tuple[KnownBug, ...] = ()

# ----------------------------------------------------------------------------- appended entries

def _torch_sdpa_2pass_finite_sentinel(case: Case, m, info) -> bool:
    # 2.15 sdpa_vector_2pass_1 (DecodeAttention.h:323) pads the per-simdgroup maxima with a finite
    # -1e9, so a query row whose every score is below -1e9 (e.g. an additive mask of finfo.min,
    # or -1e9 rounded down in bfloat16, on every key) returns 0 instead of the softmax over those
    # scores. Decode path only:
    # query length <= 8 and >= 1024 keys. Fixed on main by pytorch/pytorch#201745.
    if case.params.get("mask") not in ("additive", "float") or "m" not in case.inputs:
        return False
    try:
        q, k = case.logical("q"), case.logical("k")
    except Exception:
        return False
    if q.shape[-2] > 8 or k.shape[-2] < 1024:
        return False
    mk = np.asarray(case.logical("m"), np.float64)
    return bool(np.any(np.isfinite(mk) & (mk < -1e9)))


APPENDED_KNOWN_BUGS = APPENDED_KNOWN_BUGS + (
    KnownBug("pytorch#201745", "torch", ("sdpa", "sdpa_layout"),
             "two-pass decode SDPA pads simdgroup maxima with a finite -1e9: rows with all scores below it return 0",
             "fixed on main by pytorch/pytorch#201745 (after 2.15.0)", _torch_sdpa_2pass_finite_sentinel,
             last_affected="2.15.0", kinds=("value", "special")),
)


# MLX families of ops_mlx_extra2 (sdpa_ext / sdpa_vjp / norm_w / complex_unary).

def _note(m) -> str:
    return (m.note or "").lower() if m is not None else ""


def _mlx_norm_w_negative_stride(case: Case, m, info) -> bool:
    # ml-explore/mlx#4605: normalization.cpp passes the weight / bias stride as uint32_t, so a
    # reversed (stride -1) weight or bias is read 4294967295 elements apart.
    return any(op and op[0] == "flip" for nm in ("w", "b") for op in (case.views.get(nm) or []))


APPENDED_KNOWN_BUGS = APPENDED_KNOWN_BUGS + (
    KnownBug("mlx#4605", "mlx", ("rms_norm_wview", "layer_norm_wview", "rms_norm", "layer_norm"),
             "rms_norm / layer_norm narrow the weight / bias stride to uint32_t: a reversed weight is read out of bounds",
             "ml-explore/mlx#4605 (closed, not tracked); fix PR #4610 closed unmerged; AIRLean-bugs/mlx-norm-weight-negative-stride",
             _mlx_norm_w_negative_stride, kinds=("value", "special")),
)


# MLX transformation families of ops_mlx_grad (fft_vjp / irfft_cdc / scan_vjp).

_MLX_FFT_PRIMES = (2, 3, 5, 7, 11, 13)


def _prime_factors(n: int) -> list:
    out, z = [], 2
    while z * z <= n:
        while n % z == 0:
            out.append(z)
            n //= z
        z += 1
    if n > 1:
        out.append(n)
    return out


def mlx_fft_inkernel_bluestein(n: int) -> bool:
    """True if MLX's Metal FFT plan (`plan_fft`, mlx/backend/metal/fft.cpp) runs a length-n
    transform with the single-kernel Bluestein algorithm: n <= 2048 and n has a prime factor
    outside {2, 3, 5, 7, 11, 13} that Rader's algorithm cannot take (a second such factor, or
    p - 1 with a prime factor outside the radix set)."""
    if n <= 1 or n > 2048:
        return False
    rader = False
    for f in _prime_factors(n):
        if f in _MLX_FFT_PRIMES:
            continue
        if rader or any(q not in _MLX_FFT_PRIMES for q in _prime_factors(f - 1)):
            return True
        rader = True
    return False


def _mlx_irfft_bluestein_dc(case: Case, m, info) -> bool:
    # AIRLean-bugs/mlx-irfft-bluestein-dc-imag: ReadWriter<float2, float>::load_padded (the Bluestein
    # irfft loader, kernels/fft/readwrite.h) zeroes the imaginary part of the Nyquist bin but not
    # of the DC bin, so Im(X[0]) leaks into the output; FFT::vjp of rfft runs that irfft on a
    # cotangent whose DC bin is complex.
    p = case.params
    try:
        if case.op == "irfft_cdc":
            n = p["n"] if p.get("n") is not None else 2 * (case.logical("a").shape[p["axis"]] - 1)
        elif case.op == "rfft_vjp":
            n = p["n"] if p.get("n") is not None else case.logical("x").shape[p["axis"]]
        else:
            return False
    except Exception:
        return False
    return mlx_fft_inkernel_bluestein(int(n))


def _mlx_scan_vjp_exclusive(case: Case, m, info) -> bool:
    # ml-explore/mlx#4966 seen through a gradient: the VJP of an exclusive scan runs another
    # exclusive scan on the cotangent, which is a broadcast (non-contiguous) array for a plain
    # sum() loss, or on a strided input view.
    return not case.params.get("inc", True)


APPENDED_KNOWN_BUGS = APPENDED_KNOWN_BUGS + (
    KnownBug("mlx-irfft-bluestein-dc-imag", "mlx", ("irfft_cdc", "rfft_vjp"),
             "GPU irfft on Bluestein lengths keeps Im(X[0]) (wrong irfft of a complex-DC spectrum and wrong rfft gradients)",
             "AIRLean-bugs/mlx-irfft-bluestein-dc-imag (ml-explore/mlx#5108)",
             _mlx_irfft_bluestein_dc, kinds=("value", "special")),
    KnownBug("mlx#4966-vjp", "mlx", ("cumsum_vjp", "cumprod_vjp", "logcumsumexp_vjp"),
             "exclusive scan in place on a copied (non-contiguous) cotangent / input, reached through a scan VJP",
             "ml-explore/mlx#4966 (fixed on main after 0.32.5)", _mlx_scan_vjp_exclusive,
             last_affected="0.32.5", kinds=("value", "special")),
)


# PyTorch backward families of ops_torch_grad.

def _channels_innermost(case: Case, name="x") -> bool:
    # the logical channel axis (1) is the innermost axis of the storage
    for op in case.views.get(name) or []:
        if op and op[0] == "transpose":
            perm = list(op[1])
            return len(perm) >= 3 and perm[1] == len(perm) - 1
    return False


def _torch_maxpool_bwd_restride_indices(case: Case, m, info) -> bool:
    # AIRLean-bugs/torch-max_pool2d-backward-restrides-saved-indices: pool2d_template calls
    # empty_tensor_restride(Contiguous) on the populated channels-last indices passed to
    # max_pool2d_with_indices_backward, so the forward's indices read after the backward are permuted.
    return m is not None and m.out == 1 and _channels_innermost(case, "x")


def _torch_ctc_long_targets(case: Case, m, info) -> bool:
    # pytorch/pytorch#203356: the beta recursion walks threadgroup-sized blocks of the 2S+1
    # extended labels in ascending order; wrong / inf gradients once 2 * max_target_length + 1 > 1024.
    return "tl" in case.inputs and int(np.max(case.logical("tl"), initial=0)) >= 512


def _torch_embedding_bwd_pad_sgf(case: Case, m, info) -> bool:
    # embedding_dense_backward_mps ignored padding_idx and scale_grad_by_freq ("TODO: implement
    # padding_idx & scale_grad_by_freq"); fixed by pytorch/pytorch#185119 (Metal kernel, 2.10+).
    return case.params.get("pad") is not None or bool(case.params.get("sgf"))


def _torch_conv_bwd_big_batch(case: Case, m, info) -> bool:
    # batch >= 2^16 in the MPSGraph convolution weight / bias gradient (fixed on main by
    # pytorch/pytorch#193577).
    return "g" in case.inputs and case.logical("g").shape[0] >= 65536 and m is not None and m.out in (1, 2)


APPENDED_KNOWN_BUGS = APPENDED_KNOWN_BUGS + (
    KnownBug("torch-maxpool-bwd-restrides-indices", "torch", ("grad_max_pool1d", "grad_max_pool2d"),
             "max_pool2d_with_indices backward restrides the caller's channels-last indices in place (values permuted)",
             "AIRLean-bugs/torch-max_pool2d-backward-restrides-saved-indices (no upstream issue; removed on main by "
             "pytorch/pytorch#206683, after 2.15.0)", _torch_maxpool_bwd_restride_indices,
             last_affected="2.15.0", kinds=("exact", "value", "index")),
    KnownBug("pytorch#203356", "torch", ("grad_ctc_loss",),
             "ctc_loss backward wrong / inf for max target length >= 512 (2S+1 > threadgroup size)",
             "pytorch/pytorch#203356; fixed on main by PR #203360 (after 2.15.0)", _torch_ctc_long_targets,
             last_affected="2.15.0", kinds=("value", "special")),
    KnownBug("pytorch-pr185119", "torch", ("grad_embedding",),
             "embedding backward ignores padding_idx and scale_grad_by_freq",
             "fixed by pytorch/pytorch#185119 (2026-05-26, before 2.15.0)", _torch_embedding_bwd_pad_sgf,
             last_affected="2.9.1", kinds=("value", "special")),
    KnownBug("pytorch-pr193577", "torch", ("grad_conv1d", "grad_conv2d"),
             "convolution weight / bias gradient wrong for batch >= 2^16",
             "fixed on main by pytorch/pytorch#193577 (after 2.15.0)", _torch_conv_bwd_big_batch,
             last_affected="2.15.0", kinds=("value", "special")),
)


# torch unsigned-dtype families of ops_torch_big (u_cumsum / u_cumprod / u_sort / u_eq / u_ne).

def _any_input_dtype(case: Case, dts) -> bool:
    return any(case.dt(n) in dts for n in case.inputs)


APPENDED_KNOWN_BUGS = APPENDED_KNOWN_BUGS + (
    KnownBug("torch291-mps-uint-sort-signed", "torch", ("u_sort", "sort", "argsort"),
             "2.9.1 MPSGraph sort orders uint32 / uint64 as signed (values >= 2^31 / 2^63 sort first)",
             "2.9.1 only: correct on 2.15.0 and nightly (Metal sort replaced MPSGraph); not bisected",
             lambda case, m, info: _any_input_dtype(case, ("uint32", "uint64")),
             last_affected="2.9.1", kinds=("exact", "index")),
    KnownBug("torch291-mps-uint-scalar-promotion", "torch", ("u_eq", "u_ne"),
             "2.9.1 MPS raises 'Promotion for uint16, uint32, uint64 types is not supported' for a uint tensor "
             "compared with a Python int (the CPU supports it)",
             "2.9.1 only: works on 2.15.0 and nightly; not bisected",
             lambda case, m, info: case.params.get("s") is not None,
             last_affected="2.9.1", kinds=("crash",)),
)


# BUGS.md bugs that the benchmark used to attribute only by its own predicates (O1,
# ml-explore/mlx#4694 / #4755 / #4775 / #4780, the torch 2.9.1 regressions). Every signature
# checks the op, the dtype / parameters of the root cause and, where the GPU result has a
# recognisable form, that every reported sample has that form.

def _samples_of(m, k=6):
    return list((m.sample or [])[:k]) if m is not None else []


def _bcast_val(case: Case, name, shape, idx) -> float:
    return float(np.broadcast_to(np.asarray(case.logical(name), np.float64), shape)[tuple(int(t) for t in idx)])


def _shift_by_width(case: Case, m, info) -> bool:
    # shifts by >= the bit width (O1 / ml-explore/mlx#4694): every sample has such a shift amount
    smp = _samples_of(m)
    if not smp or case.dtype not in D.INTS:
        return False
    bits = np.dtype(case.dtype).itemsize * 8
    try:
        shape = np.broadcast_shapes(case.logical("x").shape, case.logical("y").shape)
    except ValueError:
        return False
    return all(_bcast_val(case, "y", shape, s[0]) >= bits for s in smp)


def _mlx_quantize_all_negative_group(case: Case, m, info) -> bool:
    # ml-explore/mlx#4775: quantize of a group whose values are all negative: every sample lies in
    # such a group (MLX 0.32.4; fixed in 0.32.5).
    smp = _samples_of(m)
    gs = case.params.get("group_size")
    if not smp or not gs:
        return False
    w = np.asarray(case.logical("w"), np.float64)
    for s in smp:
        idx = tuple(int(t) for t in s[0])
        if len(idx) != w.ndim:
            return False
        g0 = (idx[-1] // gs) * gs
        if not (w[idx[:-1]][g0:g0 + gs] < 0).all():
            return False
    return True


_F32_MAX = float(np.finfo(np.float32).max)
_EXPM1_LOG2_LO = 1.42860677e-6     # the low part of log(2) that the buggy reduction leaves out


def _mlx_expm1_missing_log2_lo(case: Case, m, info) -> bool:
    # ml-explore/mlx#4780 (expm1f.h, as pytorch#202897): the argument reduction f = a - j*log2_hi
    # omits j*log2_lo, so expm1(a) comes out (expm1(a) + 1) * j * 1.4286e-6 too large, j = rint(a / ln 2).
    smp = _samples_of(m)
    if case.dtype not in D.FLOATS or not smp:
        return False
    x = np.asarray(case.logical("x"), np.float64)
    for s in smp:
        idx = tuple(int(t) for t in s[0])
        if len(idx) != x.ndim:
            return False
        xv, g, e = float(x[idx]), float(s[1]), float(s[2])
        j = float(np.rint(np.float32(np.float32(1.442695) * np.float32(xv))))
        if j == 0 or not math.isfinite(e):
            return False
        pred = (e + 1.0) * j * _EXPM1_LOG2_LO
        if math.isinf(g):
            if not (g > 0 and e + pred > _F32_MAX):
                return False
            continue
        tol = 0.1 * abs(pred) + 4 * float(D.ulp(np.array([e]), "float32")[0]) + 2 * float(D.ulp(np.array([e]), case.dtype)[0])
        if not (math.isfinite(g) and abs((g - e) - pred) <= tol):
            return False
    return True


def _torch291_expm1_exp_minus_one(case: Case, m, info) -> bool:
    # torch 2.9.1 MPS expm1 is exp(x) - 1 in float32 (cancellation for small |x|): every sample
    # equals float32(exp(x)) - 1, rounded to the dtype, with the float32 exp up to 2 ulp from the
    # correctly rounded one (measured on 2.9.1: -2 .. +1 ulp over 4e5 inputs with |x| < 0.3).
    smp = _samples_of(m)
    if case.dtype not in D.FLOATS or not smp:
        return False
    x = np.asarray(case.logical("x"), np.float64)
    one = np.float32(1.0)
    for s in smp:
        idx = tuple(int(t) for t in s[0])
        if len(idx) != x.ndim:
            return False
        xv, g = float(x[idx]), float(s[1])
        with np.errstate(all="ignore"):
            e32 = np.float32(math.exp(xv)) if xv < 89 else np.float32(np.inf)
            cands = [e32]
            for d in (np.float32(np.inf), np.float32(-np.inf)):
                c = e32
                for _ in range(2):
                    c = np.nextafter(c, d)
                    cands.append(c)
            vals = [float(D.round_to(np.array([float(np.float32(c - one))]), case.dtype)[0]) for c in cands]
        if not any(v == g for v in vals) or g == float(s[2]):
            return False
    return True


_F32_TINY = float(np.finfo(np.float32).tiny)


def _f32_exp_range(v: float):
    # float32 exp(v), 2 ulp either side (the MPS exp's measured error), results below 2^-126 flushed
    with np.errstate(all="ignore"):
        e = np.float32(math.exp(v)) if v < 89 else np.float32(np.inf)
        if math.isinf(e):
            return (math.inf, math.inf)
        lo, hi = np.nextafter(np.nextafter(e, np.float32(0)), np.float32(0)), \
            np.nextafter(np.nextafter(e, np.float32(np.inf)), np.float32(np.inf))
    return tuple(0.0 if float(t) < _F32_TINY else float(t) for t in (lo, hi))


def _torch291_logaddexp_naive(case: Case, m, info) -> bool:
    # torch 2.9.1 MPS logaddexp is log(exp(x) + exp(y)) in float32 with exp results below 2^-126
    # flushed to zero (measured on 2.9.1: this model gives every special value of 9e5 inputs exactly
    # and every finite value within 4 ulp where it is off from logaddexp): +inf once
    # exp(x) + exp(y) > FLT_MAX, -inf when both terms flush, the smaller term lost when it flushes.
    # Every sample must be what that formula gives, rounded to the dtype, and differ from the reference.
    smp = _samples_of(m)
    if case.dtype not in D.FLOATS or not smp:
        return False
    try:
        shape = np.broadcast_shapes(case.logical("x").shape, case.logical("y").shape)
    except ValueError:
        return False
    for s in smp:
        g, e = float(s[1]), float(s[2])
        xv, yv = _bcast_val(case, "x", shape, s[0]), _bcast_val(case, "y", shape, s[0])
        if not (math.isfinite(e) and math.isfinite(xv) and math.isfinite(yv)) or g == e:
            return False
        (a0, a1), (b0, b1) = _f32_exp_range(xv), _f32_exp_range(yv)
        with np.errstate(all="ignore"):
            s_lo, s_hi = float(np.float32(a0) + np.float32(b0)), float(np.float32(a1) + np.float32(b1))
        if s_lo == math.inf or s_hi == 0.0:      # every candidate overflows / flushes
            if g != (math.inf if s_lo == math.inf else -math.inf):
                return False
            continue
        if not (math.isfinite(g) and s_lo > 0 and math.isfinite(s_hi)):
            return False
        r_lo, r_hi = math.log(s_lo), math.log(s_hi)
        slack = 4 * float(np.spacing(np.float32(max(abs(r_lo), abs(r_hi))))) + \
            float(D.ulp(np.array([max(abs(r_lo), abs(r_hi))]), case.dtype)[0])
        if not (r_lo - slack <= g <= r_hi + slack):
            return False
    return True


def _torch291_int_abs_via_float(case: Case, m, info) -> bool:
    # torch 2.9.1 MPS abs of int32 / int64 goes through float32: every sample equals |x| rounded
    # to float32.
    smp = _samples_of(m)
    if case.dtype not in ("int32", "int64") or not smp:
        return False
    x = case.logical("x")
    for s in smp:
        idx = tuple(int(t) for t in s[0])
        if len(idx) != x.ndim:
            return False
        a = abs(int(x[idx]))
        g = int(s[1])
        if g == a or g != int(np.float32(a)):
            return False
    return True


APPENDED_KNOWN_BUGS = APPENDED_KNOWN_BUGS + (
    KnownBug("O1", "torch", ("left_shift", "right_shift"), "shift by >= the bit width returns garbage",
             "BUGS.md O1; pytorch/pytorch PR #202784 (open)", _shift_by_width, kinds=("exact",)),
    KnownBug("mlx#4694", "mlx", ("left_shift", "right_shift"), "shift by >= the bit width returns garbage",
             "ml-explore/mlx#4694 (fixed in 0.32.5)", _shift_by_width, last_affected="0.32.4", kinds=("exact",)),
    KnownBug("mlx#4755", "mlx", ("any", "all"), "any / all over int8 / uint8 inputs",
             "ml-explore/mlx#4755 (fixed in 0.32.5)", lambda case, m, info: case.dtype in ("int8", "uint8"),
             last_affected="0.32.4", kinds=("exact",)),
    KnownBug("mlx#4775", "mlx", ("quantize",), "quantize of all-negative groups",
             "ml-explore/mlx#4775 (fixed in 0.32.5)", _mlx_quantize_all_negative_group,
             last_affected="0.32.4", kinds=("value", "special")),
    KnownBug("mlx#4780", "mlx", ("expm1",), "expm1 argument reduction drops the low part of log(2)",
             "ml-explore/mlx#4780 (fixed in 0.32.5)", _mlx_expm1_missing_log2_lo,
             last_affected="0.32.4", kinds=("value", "special")),
    KnownBug("torch291-expm1", "torch", ("expm1",), "2.9.1 MPS expm1 computed as exp(x) - 1 (cancellation)",
             "BUGS.md section B (torch 2.9.1, fixed in later releases)", _torch291_expm1_exp_minus_one,
             last_affected="2.9.1", kinds=("value",)),
    KnownBug("torch291-logaddexp", "torch", ("logaddexp",),
             "2.9.1 MPS logaddexp computed as log(exp(x) + exp(y)) in float32 (overflow, flushed terms)",
             "BUGS.md section B (torch 2.9.1, fixed in later releases)", _torch291_logaddexp_naive,
             last_affected="2.9.1", kinds=("special", "value")),
    KnownBug("torch291-int-abs", "torch", ("int_abs",), "2.9.1 MPS integer abs goes through float32",
             "BUGS.md section B (torch 2.9.1, fixed in later releases)", _torch291_int_abs_via_float,
             last_affected="2.9.1", kinds=("exact",)),
)


# pytorch/pytorch#176296: PyTorch MPS kernels without unsigned (ushort / uint / ulong)
# instantiations. The host builds the kernel name from the dtype and the function lookup fails
# ("Failed to create function state object for: mul_dense_uint_uint").
_U_KERNEL = r"(?:ushort|uint|ulong)"
_T176296_KERNEL_RE = re.compile(
    r"failed to create function state object for: (?:mul|bitwise_and|bitwise_or|bitwise_xor)_\w*" + _U_KERNEL)


def _torch_unsigned_binary_missing_kernel(case: Case, m, info) -> bool:
    # pytorch/pytorch#176296 (comments): mul / bitwise ops on uint16/32/64, tensor or scalar operand
    return case.dtype in ("uint16", "uint32", "uint64") and bool(_T176296_KERNEL_RE.search(_note(m)))


APPENDED_KNOWN_BUGS = APPENDED_KNOWN_BUGS + (
    KnownBug("pytorch#176296", "torch", ("u_mul", "u_bitwise_and", "u_bitwise_or", "u_bitwise_xor"),
             "no uint16/32/64 instantiation of the MPS mul / bitwise kernels (Failed to create function state object)",
             "pytorch/pytorch#176296 (comments; closed, follow-up PRs unmerged)", _torch_unsigned_binary_missing_kernel,
             kinds=("crash",)),
)


def _elem_strides(case: Case, name):
    """(shape, element strides) of the logical view of input `name`."""
    from .backends import np_view
    a = np_view(np.asarray(case.inputs[name]), case.views.get(name))
    return a.shape, tuple(s // a.itemsize for s in a.strides)


def _torch_contiguous(shape, strides) -> bool:
    """torch.Tensor.is_contiguous(): size-1 (and size-0) dims are ignored."""
    if any(s == 0 for s in shape):
        return True
    exp = 1
    for n, st in zip(reversed(shape), reversed(strides)):
        if n != 1 and st != exp:
            return False
        exp *= n
    return True



def _torch_hardtanh_bwd_boundary(case: Case, m, info) -> bool:
    # BUGS N56 (AIRLean-bugs/torch-hardtanh-backward-boundary): hardtanh_backward_out_mps masks with
    # strict comparisons (x > max, x < min), so x == min / x == max (and x == -0 for relu6) keep
    # the gradient where CPU / CUDA return 0.
    if m is None or m.where is None or "x" not in case.inputs:
        return False
    lo, hi = case.params.get("lo", 0.0), case.params.get("hi", 6.0)
    xs = np.asarray(case.logical("x"), dtype=np.float64)
    pts = [(m.where, m.got, m.exp)] + [tuple(s) for s in (_samples_of(m) or [])]
    try:
        for pos, got, exp in pts:      # every sampled mismatch: x on a boundary, expected 0, got != 0
            if not (float(xs[tuple(int(t) for t in pos)]) in (lo, hi) and float(exp) == 0.0 and float(got) != 0.0):
                return False
    except Exception:
        return False
    return True


APPENDED_KNOWN_BUGS = APPENDED_KNOWN_BUGS + (
    KnownBug("N56", "torch", ("grad_hardtanh", "grad_relu6"),
             "hardtanh / relu6 backward passes the gradient at x == min / max (strict comparisons in the MPSGraph mask)",
             "BUGS.md N56; AIRLean-bugs/torch-hardtanh-backward-boundary (fixed on main by a performance PR, after 2.15.0)",
             _torch_hardtanh_bwd_boundary, last_affected="2.15.0", kinds=("exact",)),
)


def _mlx_neg_batch_stride(case: Case, m, info) -> bool:
    # AIRLean-bugs/mlx-matmul-negative-batch-stride: 0.32.5 gemv.h / steel_gemm_fused.h compute batch
    # offsets with elem_to_loc(tid.z, ...) in uint arithmetic, so a negative stride in one of two
    # or more batch dims wraps (fixed on main by ml-explore/mlx#5060).
    # gather_mm: the gather kernels index every batch through elem_to_loc, so one batch dim suffices.
    try:
        nd = max(len(_elem_strides(case, n)[0]) for n in ("a", "b") if n in case.inputs)
        if nd < (3 if case.op == "gather_mm" else 4):
            return False
        for n in ("a", "b", "c"):
            if n not in case.inputs:
                continue
            shape, st = _elem_strides(case, n)
            if any(s < 0 and k > 1 for k, s in zip(shape[:-2], st[:-2])):
                return True
    except Exception:
        return False
    return False


APPENDED_KNOWN_BUGS = APPENDED_KNOWN_BUGS + (
    KnownBug("mlx#5060", "mlx", ("matmul", "addmm", "gather_mm"),
             "negative batch stride over >= 2 batch dims wraps in the 32-bit elem_to_loc batch offset (gemv, steel C)",
             "fixed on main by ml-explore/mlx#5060 (merged 2026-12-09, unreleased); AIRLean-bugs/mlx-matmul-negative-batch-stride",
             _mlx_neg_batch_stride, last_affected="0.32.5", kinds=("value", "exact", "special")),
)



# Large-stride family (airlean/fuzz/large_stride.py): 32-bit index overflow reached through a view
# whose row / sequence / head stride puts one offset just past INT32_MAX / UINT32_MAX. The "case"
# is the large_stride.Probe (op = "ls_" + family; kind / params name the operand and path). A
# signature names the kernel code whose 32-bit product wraps, not the probe that found it.

def _ls(kinds, **params):
    def match(probe, m, info) -> bool:
        if probe.kind not in kinds:
            return False
        for k, ok in params.items():
            if not ok(probe.P(k)):
                return False
        return True
    return match





# PyTorch 2.15 numerics found by the boundary engine's size source (2026-12-13): upstream-known
# MPS bugs (BUGS.md section B).
def _cx_samples(case: Case, m):
    """(a, b, got, exp) at the sampled elements of a complex op (inputs a, b)."""
    a, b = np.broadcast_arrays(np.asarray(case.logical("a"), np.float64), np.asarray(case.logical("b"), np.float64))
    return [(a[tuple(s[0])], b[tuple(s[0])], complex(*s[1]) if isinstance(s[1], list) else complex(s[1]),
             complex(*s[2]) if isinstance(s[2], list) else complex(s[2])) for s in (m.sample or [])[:6]]


def _torch_complex_sqrt_cancel(case: Case, m, info) -> bool:
    # sqrt((|z| -+ Re z) / 2) cancels when |Im z| << |Re z| (pytorch PR #200736)
    pts = _cx_samples(case, m)
    return bool(pts) and all(abs(b) <= 0.01 * abs(a) for a, b, _, _ in pts)


def _torch_complex_small_real_cancel(case: Case, m, info) -> bool:
    # log1p: log(hypot(1 + x, y)) (pytorch PR #201093); expm1: exp(x) cos(y) - 1 (#200952 xfail):
    # the real part cancels for small |z|
    pts = _cx_samples(case, m)
    return bool(pts) and all(abs(complex(a, b)) < 1.0 and abs(g.real - e.real) >= abs(g.imag - e.imag)
                             for a, b, g, e in pts)


def _torch_digamma_fract(case: Case, m, info) -> bool:
    # reflection formula with tan(pi * fract(x)) for x < 0 (fixed by pytorch PR #200952)
    pts = _sample_points(m)
    x = np.asarray(case.logical("x"), np.float64)
    return bool(pts) and all(x[i] < 0 for i in pts)


_PR_200952 = "pytorch/pytorch PR #200952"
APPENDED_KNOWN_BUGS = APPENDED_KNOWN_BUGS + (
    KnownBug("pytorch#200736", "torch", ("c_sqrt", "c_rsqrt"),
             "complex sqrt as sqrt((|z| -+ Re z) / 2) cancels when |Im z| << |Re z|",
             "pytorch/pytorch PR #200736 (landed; nightly 2.17.0.dev20261209 correct)", _torch_complex_sqrt_cancel,
             last_affected="2.15.0", kinds=("value",)),
    KnownBug("pytorch#200902", "torch", ("c_asin", "c_acosh"),
             "complex asin / acos / acosh by textbook log formulas: wrong branch on and near the real axis "
             "(asin(-3+0j) = 1.57+1.76j), cancellation near the imaginary axis",
             "pytorch/pytorch PR #200902 (FreeBSD catrig port, landed; nightly 2.17.0.dev20261209 correct)",
             lambda case, m, info: True, last_affected="2.15.0", kinds=("value", "special")),
    KnownBug("pytorch#201093", "torch", ("c_log1p",),
             "complex log1p as log(hypot(1 + x, y)): the real part cancels for small |z|",
             "pytorch/pytorch PR #201093 (merged after nightly 2.17.0.dev20261209, which still shows it)",
             _torch_complex_small_real_cancel, kinds=("value",)),
    KnownBug("pytorch#200952-expm1", "torch", ("c_expm1",),
             "complex expm1 as exp(x) cos(y) - 1: the real part cancels for small |z|",
             _PR_200952 + " lists it as an MPS bug (UNARY_UFUNCS_XFAILLIST); unfixed on nightly 2.17.0.dev20261209",
             _torch_complex_small_real_cancel, kinds=("value",)),
    KnownBug("pytorch#200952-digamma", "torch", ("digamma",),
             "digamma reflection formula with tan(pi * fract(x)): wrong for tiny negative x (digamma(-2e-7) "
             "= 8.07e6 instead of 4.91e6), imprecise near poles",
             _PR_200952 + " (precise::tanpi; nightly 2.17.0.dev20261209 correct)", _torch_digamma_fract,
             last_affected="2.15.0", kinds=("value", "special")),
    KnownBug("pytorch#201148", "torch", ("index_reduce_",),
             "float16 / float32 index_reduce amax / amin drops NaN",
             "pytorch/pytorch#201148 (closed; fixed by PR #202890, nightly 2.17.0.dev20261209 propagates NaN)",
             lambda case, m, info: _nan_in(case, "v") or _nan_in(case, "x"), last_affected="2.15.0",
             kinds=("exact",)),
)


def _mlx_gather_qmm_sorted_bcast(case: Case, m, info) -> bool:
    # AIRLean-bugs/mlx-gather-qmm-sorted-broadcast-x: GatherQMM::eval_gpu takes the sorted
    # gather_qmm_rhs path when M == 1, B >= 16, sorted indices and B / E >= 4 (B = out.size() /
    # M / N, E = experts), but passes x.size() / K rows instead of B: when x's batch broadcasts
    # against rhs_indices (lhs_indices omitted), the rows past x's own batch are never written.
    p = case.params
    if not p.get("sorted") or not (p.get("bcast") or p.get("kind") == "bcast"):
        return False
    x, ri, w = (np.asarray(case.logical(k)) for k in ("x", "ri", "wq"))
    if x.ndim < 2 or w.ndim < 3:
        return False
    M, E = x.shape[-2], int(np.prod(w.shape[:-2]))
    B = int(np.prod(np.broadcast_shapes(x.shape[:-2], ri.shape)))
    return M == 1 and B >= 16 and B // E >= 4 and int(np.prod(x.shape[:-2])) < B


def _mlx_qmv_batch_limit(K: int, N: int) -> int:
    """The fewest rows that take MLX's qmm path for transposed quantized weights on this GPU
    (`get_qmv_batch_limit`, mlx/backend/metal/quantized.cpp, 0.32.5 and main b38ebf4): 13 or 15 on
    M3 / M4 class GPUs other than Max / Ultra (architecture applegpu_g15* / g16*, last letter not
    'd'); otherwise the largest value of the table, 33, which every GPU's qmm path covers."""
    try:
        import mlx.core as mx
        arch = mx.device_info()["architecture"]
    except Exception:  # noqa: BLE001  (no MLX here, or another API: the bound for every GPU)
        return 33
    if arch[-1] != "d" and arch[-3:-1] in ("15", "16"):
        return 15 if 2048 < max(K, N) <= 4096 else 13
    return 33


def _mlx_nvfp4_qmm_t_column_overread(case: Case, m, info) -> bool:
    # AIRLean-bugs/mlx-fp-quantized-loader-column-oob: QuantizedBlockLoader::load_safe checks rows only,
    # so the float32 nvfp4 qmm_t K tail (K % 32 == 16) reads one group past each weight row; for
    # the last row that is past `scales`, and a NaN (E4M3 0xFF) byte there turns the last output
    # column into NaN. The qmm path runs from _mlx_qmv_batch_limit rows on (gather_qmm: rows of
    # one matrix; measured on M4 Pro, 0.32.5 and main b38ebf4: 13 rows NaN, 12 finite).
    # quantized_matmul loads bfloat16 nvfp4 weights with Fp4HalfLoader (checks columns), gather_qmm
    # with QuantizedBlockLoader: bfloat16 NaN in the last column there too (measured, same versions).
    p, x = case.params, np.asarray(case.logical("x"))
    dts = ("float32", "bfloat16") if case.op == "fp_gather_qmm" else ("float32",)
    if p.get("mode") != "nvfp4" or not p.get("transpose") or case.dtype not in dts or m is None:
        return False
    K, N = x.shape[-1], np.asarray(case.logical("wq")).shape[-2]
    rows = x.shape[-2] if case.op == "fp_gather_qmm" else x.size // K
    if K % 32 != 16 or rows < _triage._mlx_qmv_batch_limit(K, N):
        return False
    return _nan_in_last_column(m, N)


def _nan_in_last_column(m, N) -> bool:
    try:     # the first NaN and every NaN among the samples are in the last column
        nans = [i for i, g, *_ in [(m.where, m.got)] + list(m.sample) if np.isnan(float(g))]
        return bool(np.isnan(float(m.got))) and all(i[-1] == N - 1 for i in nans)
    except (TypeError, ValueError, IndexError):
        return False


def _mlx_nvfp4_gather_qmm_rhs_column_overread(case: Case, m, info) -> bool:
    # AIRLean-bugs/mlx-fp-gather-qmm-loader-column-oob: GatherQMM::eval_gpu takes gather_qmm_rhs for
    # sorted indices with M == 1, B >= 16 and B / E >= 4 (see _mlx_gather_qmm_sorted_bcast); its
    # loader is N81's column-blind one in every dtype, so a K tail of 16 reads past the last
    # weight row's scales: NaN in the last column (measured: float32, 0.32.5 and main b38ebf4).
    p = case.params
    if p.get("mode") != "nvfp4" or not p.get("transpose") or not p.get("sorted") or m is None:
        return False
    x, w, ri = (np.asarray(case.logical(k)) for k in ("x", "wq", "ri"))
    idx = x.shape[:-2] if p.get("bcast") else np.asarray(case.logical("li")).shape
    K, M, N, E = x.shape[-1], x.shape[-2], w.shape[-2], int(np.prod(w.shape[:-2]))
    B = int(np.prod(np.broadcast_shapes(idx, ri.shape)))
    return K % 32 == 16 and M == 1 and B >= 16 and B // E >= 4 and _nan_in_last_column(m, N)


APPENDED_KNOWN_BUGS = APPENDED_KNOWN_BUGS + (
    KnownBug("N80", "mlx", ("gather_qmm", "fp_gather_qmm"),
             "gather_qmm with sorted_indices and x broadcast against rhs_indices: the sorted path computes only "
             "x's own rows, the other broadcast rows are never written",
             "BUGS.md N80; AIRLean-bugs/mlx-gather-qmm-sorted-broadcast-x (PR ml-explore/mlx#5107 closed unmerged)",
             _mlx_gather_qmm_sorted_bcast, kinds=("value", "special", "exact", "unwritten")),
    KnownBug("N81", "mlx", ("fp_quantized_matmul", "fp_gather_qmm"),
             "nvfp4 qmm_t (float32, K % 32 == 16) reads past the last weight row's scales: NaN in the last column",
             "BUGS.md N81; AIRLean-bugs/mlx-fp-quantized-loader-column-oob (PR ml-explore/mlx#5107 closed unmerged)",
             _mlx_nvfp4_qmm_t_column_overread, kinds=("special",)),
    KnownBug("N81", "mlx", ("fp_gather_qmm",),
             "nvfp4 gather_qmm_rhs (sorted indices, K % 32 == 16) reads past the last weight row's scales: "
             "NaN in the last column",
             "BUGS.md N81; AIRLean-bugs/mlx-fp-gather-qmm-loader-column-oob (PR ml-explore/mlx#5107 closed unmerged)",
             _mlx_nvfp4_gather_qmm_rhs_column_overread, kinds=("special",)),
)


