"""Triage: turn a candidate mismatch into a CONFIRMED or SUSPECT Finding.

CONFIRMED requires ALL of:
  (a) the candidate mismatch reproduces deterministically on the GPU, 3/3 runs (original case)
      and 3/3 runs (minimised case);
  (b) it is a hard mismatch (wrong special value, wrong index, exact-semantics mismatch,
      sentinel left in the output) or a value error >= MARGIN (10x) the bound;
  (c) automatic minimisation terminates with a case that still fails (the minimised case is
      what the repro script uses);
  (d) the library's own CPU backend, on the same inputs and dtype, has NO candidate-level
      mismatch against the same reference (otherwise our reference semantics may be wrong, or the
      behaviour is shared by design -> SUSPECT).
Soft kinds (tie-breaking where the order is undocumented, fully-masked-row conventions) are
never CONFIRMED.

Two further routes to CONFIRMED (both keep every rule above):

* GPU exceptions (`_error_path`). A GPU-only exception is CONFIRMED when ALL of: it is raised
  3/3 on the GPU with the same exception type and error class, the standalone repro raises it
  again in a fresh process, the CPU backend runs the same inputs without raising, and the error
  is a library-internal failure (`classify_gpu_error`: INTERNAL_ERR_ALLOW, or a KnownBug whose
  `internal_error` text names a triaged internal error) and not an intended rejection
  (REJECTION_DENY / REJECTION_TYPES; the denylist always wins). Everything else stays SUSPECT.
* float64 reference arbiter (`arbiter_subset`). When the CPU backend fails the reference too
  (so rule (d) refuses) and the GPU or the CPU mismatch is a special value, an element-wise op
  with an independent float64 NumPy reference (`OpSpec.ref_float64`) is re-judged per element:
  the elements where the GPU gives a wrong special value AND the CPU matches the float64
  reference form a sub-case, which then has to pass the whole triage above on its own
  (3/3, CPU clean, minimisation, fresh process). Elements where both backends disagree with the
  reference are dropped; if none remain the finding stays SUSPECT.

Lean decides the tier (docs/lean.md "The fuzz gate"). Python runs the GPU and
the CPU and reports what they did; verdictcheck's `fuzz` rule
(lean/AIRLean/Verdict/FuzzGate.lean) decides (a), (b), (d) and the fresh-process repro from those
observations, and its last condition is Lean's own check of the failing elements: `fuzzcheck`
(`leanfuzz`) must confirm an element of the minimised case wrong by the exact reference and the
op's proved bound, and find the CPU backend's value of that element within the same bound. Python's comparators (airlean/fuzz/tolerance.py) and float64
references only choose the candidates and the elements to send: a wrong one loses a finding or
leaves it SUSPECT, never makes one CONFIRMED. The other CONFIRMED records are decided by Lean
from their observations (airlean/lean/observed.py). A Lean failure is a tool failure (ToolError,
exit 4).
"""
from __future__ import annotations

import functools
import hashlib
import json
import math
import os
import time
from collections.abc import Callable
from dataclasses import dataclass, replace

import numpy as np

from airlean.lean import observed, verdict

from .. import dispatch as DP
from . import dtypes as D
from . import leanfuzz
from .core import Case, OpSpec, compute_refs, evaluate
from .repro import write_repro
from .tolerance import MARGIN, Mismatch, worst

BENIGN_ERR = ("not implemented", "not supported", "not yet support", "does not yet", "notimplemented", "unsupported", "does not support",
              "only supports", "expected", "must be", "invalid", "should be", "cannot", "can't", "dtype",
              "out of range", "too large", "not available", "type promotion")
FAULT_ERR = ("gpu address fault", "command buffer execution failed", "page fault", "internal error",
             "kiogpucommandbuffercallback", "execution of the command buffer was aborted")

# ----------------------------------------------------------------------------- GPU exception classes
#
# A GPU-only exception can be CONFIRMED only if it is a library-internal failure. Matching is on
# the lower-cased "<ExceptionType>: <message>" text (or, for a dead process, the signal and the
# output tail). The denylist is checked first and always wins.

# library-internal failures: the library selected something it cannot build or run
INTERNAL_ERR_ALLOW = (
    "unable to load kernel",          # MLX: kernel not in the metallib / failed to build
    "unable to load function",        # MLX / Metal: function not found in a library
    "failed to create pipeline",      # PyTorch MPS / MLX: compute pipeline state creation failed
    "failed to create function state object",   # PyTorch MPS: kernel missing from the metallib
    "mtlcompiler",                    # Metal compiler service errors (MTLCompilerService)
    "program_source",                 # runtime Metal source compile error (program_source:L:C: error)
    "internal assert failed",         # PyTorch TORCH_INTERNAL_ASSERT
    "failed assertion",               # Metal / MPSGraph assertion text ("failed assertion `...'")
)
# intended rejections: never promoted
REJECTION_DENY = (
    "not supported on mps", "not implemented for", "not implemented", "notimplemented", "not supported",
    "unsupported", "not yet supported", "nyi:", "nyi ",
    "out of memory", "outofmemory", "insufficient memory", "bad_alloc", "failed to allocate",
    "memory allocation", "cannot allocate",
)
REJECTION_TYPES = ("NotImplementedError", "ValueError", "TypeError", "MemoryError", "IndexError", "KeyError")
# process deaths that are library-internal (a dead fuzz worker; see driver.crash_triage)
INTERNAL_SIGNALS = {11: "SIGSEGV", 10: "SIGBUS", 6: "SIGABRT"}

INTERNAL, REJECTION, UNKNOWN = "internal", "rejection", "unknown"


def _etype(err: str) -> str:
    head = (err or "").split(":", 1)[0].strip()
    return head if head.replace("_", "").replace(".", "").isalnum() else ""


def classify_gpu_error(err: str, kb=None, signal: int | None = None) -> tuple:
    """(class, token) of a GPU-side failure: (INTERNAL, allowlist token), (REJECTION, denylist
    token) or (UNKNOWN, ""). `err` is "<ExceptionType>: <message>" (core.evaluate) or the output
    tail of a dead process; `signal` is the signal that killed the process, if any; `kb` a
    KnownBug matched to the failure (its `internal_error` text marks a triaged internal error)."""
    text = (err or "").lower()
    et = _etype(err or "")
    if signal is None and et in REJECTION_TYPES:
        return REJECTION, et
    for t in REJECTION_DENY:
        if t in text:
            return REJECTION, t.strip()
    if signal is not None:
        name = INTERNAL_SIGNALS.get(abs(int(signal)))
        return (INTERNAL, name) if name else (UNKNOWN, "")
    for t in INTERNAL_ERR_ALLOW:
        if t in text:
            return INTERNAL, t
    if kb is not None and getattr(kb, "internal_error", "") and kb.internal_error.lower() in text:
        return INTERNAL, kb.internal_error.lower()
    return UNKNOWN, ""


def versions(lib):
    if lib == "mlx":
        try:
            import mlx.core as mx
            return {"mlx": mx.__version__}
        except ImportError:
            return {"mlx": "unavailable"}
    if lib == "candle":
        return {"candle": "bridge"}
    try:
        import torch
        return {"torch": torch.__version__}
    except ImportError:
        return {"torch": "unavailable"}


# ----------------------------------------------------------------------------- known bugs
#
# Signatures of root causes that are already known (fixed upstream after the release under test,
# reported upstream, or ledger entries in BUGS.md). A finding that matches is labelled
# "known: <id>" and deduplicated under that id instead of being reported as new.
#
# Matching is deliberately conservative: every signature checks the op AND the parameters that
# distinguish the root cause (view layout, padding, kernel shape, the mismatching values), and is
# restricted to the versions known to be affected. A finding that matches nothing stays "new".

def _dense_positive(view) -> bool:
    """True if the logical view covers its memory without gaps, overlaps or negative strides
    (a full array in some axis order). MLX scans run in place on a copy otherwise."""
    shp = [s for s in view.shape]
    st = [s // view.itemsize for s in view.strides]
    dims = sorted((s, n) for s, n in zip(st, shp) if n > 1)
    if any(s <= 0 for s, _ in dims):
        return False
    expect = 1
    for s, n in dims:
        if s != expect:
            return False
        expect *= n
    return True


def _axis(case: Case):
    ax = case.params.get("axis")
    return ax if isinstance(ax, int) else None


def _mlx_scan_exclusive_copy(case: Case, m, info) -> bool:
    # mlx#4966: Scan::eval_gpu copies a non-contiguous input (or one with stride 0 along the axis)
    # into `out` and scans in place; the exclusive kernels write one position ahead, so the last
    # value of a block overwrites the first input of the next block before it is read.
    if case.params.get("inclusive", True) or not case.views.get("x"):
        return False
    ax = _axis(case)
    v = case.logical("x")
    if ax is None or v.ndim == 0:
        return False
    axn = ax % v.ndim
    n = v.shape[axn]
    if _dense_positive(v) and v.strides[axn] != 0:
        return False
    if math.prod(v.shape[axn + 1:]) == 1:       # contig_scan on the row-contiguous copy
        n_reads = 2 if case.dtype in ("int64", "uint64") else 4
        return n > n_reads * 1024               # more than one pass over the row
    return n > 32                               # strided_scan: more than one BM=32 row block


def _mlx_depthwise_conv1d_hi_pad(case: Case, m, info) -> bool:
    # mlx#4962 (PR #4965): depthwise conv1d fast path ignores the high padding; the last pad_hi
    # outputs read past the sequence / the buffer.
    p = case.params
    if not p.get("asym") or len(p.get("pad_lo", [])) != 1:
        return False
    x, w = case.logical("x"), case.logical("w")
    cin, cout = x.shape[-1], w.shape[0]
    return (p["groups"] == cin == cout and w.shape[-1] == 1 and list(p["stride"]) == [1]
            and list(p["kdil"]) == [1] and list(p["idil"]) == [1] and p["pad_lo"][0] == 0 < p["pad_hi"][0])


def _torch_remainder_floor_formula(case: Case, m, info) -> bool:
    # pytorch#200266: float remainder on MPS <= 2.15 computes x - y*floor(x/y) in float32.
    # Matches only if every reported sample equals that formula (with or without FMA
    # contraction) up to float32 rounding of the formula, so other remainder errors stay new.
    if case.dtype not in D.FLOATS or m is None or not m.sample:
        return False
    try:
        shape = np.broadcast_shapes(case.logical("x").shape, case.logical("y").shape)
    except ValueError:
        return False
    f32 = np.float32
    for s in m.sample[:6]:
        idx, g = s[0], s[1]
        try:
            g = float(g)
        except (TypeError, ValueError):
            return False
        xv, yv = f32(_bcast_val(case, "x", shape, idx)), f32(_bcast_val(case, "y", shape, idx))
        if not _remainder_formula_explains(xv, yv, g, case.dtype):
            return False
    return True


def _remainder_formula_explains(xv, yv, g, d) -> bool:
    f32 = np.float32
    with np.errstate(all="ignore"):
        quo = f32(xv / yv)
        qs = {float(np.floor(quo)), float(np.floor(f32(D.flush_subnormals(np.array([float(quo)]), "float32")[0])))}
        for q in qs:
            q = f32(q)
            prod = f32(yv * q)
            cands = (float(f32(xv - prod)),                                              # unfused
                     float(f32(np.float64(xv) - np.float64(yv) * np.float64(q))))       # FMA
            for c in cands:
                r = float(D.round_to(np.array([c]), d)[0])
                if (math.isnan(r) and math.isnan(g)) or r == g:
                    return True
                if math.isfinite(r) and math.isfinite(g):
                    # rounding of the formula's own result only (not of x): a tolerance scaled by
                    # |x| would accept anything when x is huge
                    tol = 4 * float(D.ulp(np.array([abs(c)]), "float32")[0]) + 2 * float(D.ulp(np.array([r]), d)[0])
                    if abs(g - r) <= tol:
                        return True
    return False


def _torch_scan_size1_dim(case: Case, m, info) -> bool:
    # pytorch#202600: scan along a size-1 dim whose stride differs from the contiguous stride
    # (e.g. a transposed view): the MPS kernel steps with stride(dim) and runs out of bounds.
    ax = _axis(case)
    v = case.logical("x")
    if ax is None or v.ndim == 0:
        return False
    axn = ax % v.ndim
    if v.shape[axn] != 1:
        return False
    return v.strides[axn] // v.itemsize != math.prod(v.shape[axn + 1:])


def _torch_float_cas_zero(case: Case, m, info) -> bool:
    # BUGS N11: the shipped 2.15 float32 CAS loop exits on a float-equal compare, so an update
    # racing with a location that holds a zero of the other sign or a subnormal (equal to 0
    # after flush-to-zero) is lost. Needs such values among self/src.
    if case.dtype != "float32" or case.params.get("reduce") not in ("amin", "amax", "prod", "mean"):
        return False
    tiny = D.min_normal("float32")
    zeroish = 0
    for n in ("x", "v"):
        a = np.asarray(case.logical(n), dtype=np.float64) if n in case.inputs else None
        if a is not None:
            zeroish += int((np.abs(a) < tiny).sum())
    return zeroish >= 2


def _mlx_conv3d_small_kd_hi_pad(case: Case, m, info) -> bool:
    # mlx PR #5079: the per-frame 2-D decomposition of 3-D convolutions (small_kd_conv_3D_gpu)
    # checks only the low depth padding, so a high-only depth padding reads past the last frame.
    p = case.params
    if "pad_lo" not in p:
        return False
    x, w = case.logical("x"), case.logical("w")
    if x.ndim != 5:
        return False
    C, O = x.shape[-1], w.shape[0]
    mod16 = C % 16 == 0 and (O <= 16 or O % 16 == 0)
    return (all(v == 1 for v in p["idil"]) and mod16 and p["groups"] == 1 and x.shape[0] == 1
            and w.shape[1] <= 7 and p["stride"][0] == 1 and p["kdil"][0] == 1 and p["pad_lo"][0] == 0 < p["pad_hi"][0])


def _sample_points(m, k=6):
    return [tuple(int(v) for v in smp[0]) for smp in (m.sample or [])[:k]] if m is not None else []


def _pool_empty_positions(case: Case):
    """Per spatial dim, the output positions whose window lies entirely in the padding; None if
    the case is not a pooling case."""
    from .ops_torch_extra import pool_empty_sets
    p = case.params
    if not all(k in p for k in ("k", "st", "pad", "dil")):
        return None
    return pool_empty_sets(case.logical("x").shape[-len(p["k"]):], p)


def _nan_in(case: Case, name="x") -> bool:
    return name in case.inputs and bool(np.isnan(np.asarray(case.logical(name), np.float64)).any())


def _exp_is_nan(m) -> bool:
    try:
        return m is not None and m.exp is not None and bool(np.isnan(complex(m.exp).real))
    except (TypeError, ValueError):
        return False


def _torch_pool_neginf_zero(case: Case, m, info) -> bool:
    # pytorch#200789: MPS max_pool1d / 2d with stride 1 return 0 for an all -inf window. Every
    # sample must expect -inf and get 0, on a case with -inf in its input.
    smp = _samples_of(m)
    x = np.asarray(case.logical("x"), np.float64) if "x" in case.inputs else np.zeros(0)
    return bool(smp) and bool(np.isneginf(x).any()) and all(
        float(np.real(s[2])) == -np.inf and float(np.real(s[1])) == 0.0 for s in smp)


@dataclass(frozen=True)
class KnownBug:
    id: str
    lib: str
    ops: tuple
    title: str
    upstream: str
    match: Callable                 # (case, mismatch, info) -> bool
    last_affected: str | None = None   # newest affected release; newer versions never match
    kinds: tuple = ()               # API-level mismatch kinds this bug produces (empty: any but
    #                                 'hang'); 'crash' / 'hang': it can kill or hang the fuzz worker
    # crash signatures only: text of an exception that triage showed to be library-internal
    # (the library raised from a code path its own dispatch selected, not an API-level check);
    # classify_gpu_error treats it like an INTERNAL_ERR_ALLOW entry (the denylist still wins)
    internal_error: str = ""


SCANS = ("cumsum", "cumprod", "cummax", "cummin", "logcumsumexp")

# Signatures of bugs kept in a bug folder (airlean/engine/bugdb.py; fuzz_known.py: KNOWN, KERNEL and
# KERNEL_BINDINGS, each entry with its position in the full table) are merged in at the end of
# this module.
KNOWN_BUGS = (
    KnownBug("mlx#4966", "mlx", SCANS, "exclusive scan in place on a copied (non-contiguous) input",
             "ml-explore/mlx#4966 (merged 2026-11-27, after 0.32.5)", _mlx_scan_exclusive_copy,
             last_affected="0.32.5", kinds=("value", "special", "exact", "index")),
    KnownBug("mlx#4962", "mlx", ("conv1d",), "depthwise conv1d with high-only padding reads past the sequence",
             "ml-explore/mlx#4962 (merged 2026-11-27, after 0.32.5); PR #4965", _mlx_depthwise_conv1d_hi_pad,
             last_affected="0.32.5", kinds=("value", "special")),
    KnownBug("pytorch#200266", "torch", ("remainder",), "float remainder computed as x - y*floor(x/y)",
             "pytorch/pytorch#200266, fixed by #200267 (after 2.15.0)", _torch_remainder_floor_formula,
             last_affected="2.15.0", kinds=("value", "special")),
    KnownBug("pytorch#202600", "torch", SCANS, "scan over a size-1 dim with a non-contiguous stride",
             "pytorch/pytorch#202600 (fixed on main after 2.15.0)", _torch_scan_size1_dim,
             last_affected="2.15.0", kinds=("value", "special", "exact", "index", "unwritten", "crash")),
    KnownBug("N11", "torch", ("scatter_reduce", "index_reduce"), "float32 atomic CAS loop decided by a float compare loses updates at +-0 / subnormals",
             "BUGS.md N11; fixed on main by pytorch/pytorch#202890 (after 2.15.0)", _torch_float_cas_zero,
             last_affected="2.15.0", kinds=("exact", "value", "special")),
    KnownBug("pytorch#207842", "torch", ("scatter_reduce",), "int64 scatter_reduce(prod) has no Metal kernel (pipeline creation fails)",
             "pytorch/pytorch#207842 (open)",
             lambda case, m, info: case.dtype == "int64" and case.params.get("reduce") == "prod",
             kinds=("crash",)),
    KnownBug("mlx#5079", "mlx", ("conv_general3d",), "3-D conv per-frame path ignores high-only depth padding",
             "ml-explore/mlx PR #5079 (merged 2026-12-08, after 0.32.5); BUGS.md section B",
             _mlx_conv3d_small_kd_hi_pad, last_affected="0.32.5", kinds=("value", "special")),
    KnownBug("pytorch#200910", "torch", ("max_pool1d", "max_pool2d", "max_pool3d", "adaptive_max_pool1d",
                                         "adaptive_max_pool2d", "adaptive_max_pool3d"),
             "max pooling drops NaN unless it is the first element of the window",
             "pytorch/pytorch#200910 / #200789 (closed; NaN propagates on nightly 2.17.0.dev20261209)",
             lambda case, m, info: _nan_in(case) and _exp_is_nan(m), kinds=("exact", "special")),
    KnownBug("pytorch#200789", "torch", ("max_pool1d", "max_pool2d"),
             "max pooling with stride 1 returns 0 for an all -inf window",
             "pytorch/pytorch#200789 (closed; -inf on nightly 2.17.0.dev20261209)",
             _torch_pool_neginf_zero, kinds=("exact", "special"), last_affected="2.15.0"),
    KnownBug("pytorch#200928", "torch", ("prelu", "threshold", "rrelu_eval"),
             "prelu / threshold map NaN to a finite value",
             "pytorch/pytorch PR #200928 (closed; NaN propagates on nightly 2.17.0.dev20261209)",
             lambda case, m, info: _nan_in(case) and _exp_is_nan(m), kinds=("special",)),
)


def _version_ok(kb: KnownBug, version) -> bool:
    """last_affected is the newest affected release; for PyTorch, whose patch releases come
    from release branches, the whole release line (2.15.x) stays affected."""
    if kb.last_affected is None or not version:
        return True
    from airlean.engine.findings import affected, first_fixed
    return affected(version, (first_fixed(kb.lib, kb.last_affected),)) is True


def known_bug(lib, op, case: Case, m: Mismatch | None = None, version=None, info=None) -> KnownBug | None:
    """The known root cause that explains this (case, mismatch), or None."""
    info = info or {}
    for kb in KNOWN_BUGS:
        if kb.lib != lib or op not in kb.ops or not _version_ok(kb, version):
            continue
        # a hang has no values to check: only a signature that lists it explains one
        if m is not None and (kb.kinds or m.kind == "hang") and m.kind not in kb.kinds:
            continue
        try:
            if kb.match(case, m, info):
                return kb
        except Exception:   # a signature must never break triage; no match
            continue
    return None


# Kernel-level findings (fuzzsan: GPU validation / AIR interpreter): (id, lib, ops, kernel prefix,
# finding kind, required message substring, upstream)
KNOWN_KERNEL_BUGS = tuple(
    ("N81", "mlx", ("fp_quantized_matmul", "fp_gather_qmm"), k, "oob-read", "", "BUGS.md N81")
    for k in ("nvfp4_qmm_t_float_", "nvfp4_qmm_n_", "nvfp4_gather_qmm_t_float_", "nvfp4_gather_qmm_t_bfloat16_",
              "nvfp4_gather_qmm_n_", "nvfp4_gather_qmm_rhs_"))
# the bindings an interpreter finding of a kernel-level known bug may name (N81: the weight and
# scales loads)
KERNEL_BUG_BINDINGS = {"N81": ("'w'", "'scales'")}


def known_kernel_bug(lib, op, finding) -> tuple | None:
    """(id, upstream) of the known root cause of a kernel-level finding (dict or DP.Finding)."""
    f = finding if isinstance(finding, dict) else finding.to_dict()
    kernel, kind, msg, addr = f.get("kernel", ""), f.get("kind", ""), f.get("message", ""), f.get("address") or ""
    for kid, klib, ops, prefix, fkind, sub, up in KNOWN_KERNEL_BUGS:
        if lib != klib or op not in ops or not kernel.startswith(prefix) or kind != fkind or sub not in msg:
            continue
        # if the interpreter names the accessed binding, it must be one of the bug's
        named = addr.split(";")[0]
        if kid in KERNEL_BUG_BINDINGS and "buffer(" in named and not any(
                b in named for b in KERNEL_BUG_BINDINGS[kid]):
            continue
        return kid, up
    return None


def candidate(ms):
    c = [m for m in ms if m.is_candidate()]
    return worst(c) if c else None


def soft(ms):
    c = [m for m in ms if m.kind in ("tie", "semantics")]
    return worst(c) if c else None


def same_failure(m0: Mismatch, ms) -> bool:
    c = candidate(ms)
    if c is None:
        return False
    if m0.kind == "value":
        return c.kind == "value" and c.ratio >= MARGIN
    return c.kind == m0.kind


# ----------------------------------------------------------------------------- shrinkers

def _contig(case: Case) -> Case:
    ins = {n: np.asarray(case.logical(n), order="C") for n in case.inputs}
    return replace(case, inputs=ins, views={}, tag=case.tag + "+contig")


def _elementwise_subset(case: Case, m: Mismatch, k: int):
    """subset_case of the first k sampled output elements (element-wise ops)."""
    idxs = [tuple(s[0]) for s in m.sample][:k] or ([tuple(m.where)] if m.where else [])
    try:
        shp, _ = _broadcast_inputs(case)
        flat = [int(np.ravel_multi_index(i, shp)) for i in idxs]
    except ValueError:      # inputs that do not broadcast, or an index outside their shape
        return None
    return subset_case(case, flat, tag=f"+subset{len(idxs)}") if flat else None


def _reduce_row(case: Case, m: Mismatch):
    ax = case.params.get("axis")
    if not isinstance(ax, int) or m.where is None or "x" not in case.inputs:
        return None
    x = case.logical("x")
    axn = ax % x.ndim
    w = list(m.where)
    if not case.params.get("keepdims"):
        w.insert(axn, 0)
    if len(w) != x.ndim:
        return None
    idx = tuple(slice(None) if i == axn else w[i] for i in range(x.ndim))
    row = np.ascontiguousarray(x[idx])
    p = dict(case.params)
    p["axis"] = 0
    p["keepdims"] = False
    return replace(case, inputs={"x": row}, views={}, params=p, tag=case.tag + "+row")


def _halve_row(case: Case):
    if set(case.inputs) != {"x"} or case.params.get("axis") != 0:
        return None
    x = case.inputs["x"]
    if x.ndim != 1 or x.size < 2:
        return None
    return [replace(case, inputs={"x": x[: x.size // 2 + (x.size % 2)]}, tag=case.tag + "+half"),
            replace(case, inputs={"x": x[x.size // 2:]}, tag=case.tag + "+half2")]


def shrink_candidates(spec: OpSpec, case: Case, m: Mismatch):
    from .minimise import dd_param_candidates, dd_shape_candidates
    out = []
    if any(case.views.values()):
        out.append(_contig(case))
    if spec.family in ("unary", "unary_exact", "binary", "int") and m.where is not None:
        for k in (1, 3, 8):
            c = _elementwise_subset(case, m, k)
            if c is not None:
                out.append(c)
    if spec.family in ("reduce", "scan"):
        c = _reduce_row(case, m)
        if c is not None:
            out.append(c)
            out += _halve_row(c) or []
    out += dd_shape_candidates(case, m)
    out += dd_param_candidates(case)
    return out


def minimise(spec: OpSpec, case: Case, m0: Mismatch, max_evals=36, log=None):
    from .leanfuzz import MAX_VALUES
    from .minimise import case_complexity
    cur, cur_m = case, m0
    evals = 0
    progress = True
    while progress and (evals < max_evals or (cur.nelem() > MAX_VALUES and evals < max_evals + 16)):
        progress = False
        cur_score = case_complexity(cur)
        cands = sorted(shrink_candidates(spec, cur, cur_m), key=case_complexity)
        for c in cands:
            if evals >= max_evals and not (cur.nelem() > MAX_VALUES and evals < max_evals + 16):
                break
            if case_complexity(c) >= cur_score:
                continue
            evals += 1
            try:
                r = evaluate(spec, c)
            except Exception:
                continue
            if r.error or r.ref_error or not same_failure(m0, r.mismatches):
                continue
            try:
                rc = evaluate(spec, c, dev="cpu", sentinel=False)
            except Exception:
                continue
            if rc.error or rc.ref_error or candidate(rc.mismatches) is not None:
                continue
            cur, cur_m = c, candidate(r.mismatches)
            progress = True
            break
    return cur, cur_m, evals


# ----------------------------------------------------------------------------- classification

def classify(spec: OpSpec, case: Case, m: Mismatch, minimised_n: int) -> str:
    if m.kind == "unwritten":
        return "uninitialized memory/unwritten output"
    if m.kind == "crash":
        return "memory access error" if any(k in (m.note or "").lower() for k in FAULT_ERR) else "crash"
    if minimised_n >= (1 << 24):
        return "memory access error (large-size only; suspected index overflow)"
    if m.kind in ("index", "exact", "shape", "invalid"):
        return "incorrect algorithm"
    if m.kind == "special":
        return "numerical (special-value handling)"
    return spec.category


def finding_kind(m: Mismatch) -> str:
    if m.kind == "unwritten":
        return "output-not-written"
    if m.kind == "special":
        g = m.got
        try:
            gv = complex(g) if not isinstance(g, (list, tuple)) else 0
            if (not np.isfinite(gv)) and (m.exp is not None) and np.isfinite(complex(m.exp)):
                return "nan-introduced"
        except Exception:
            pass
    return "numeric"


def _samples(m: Mismatch):
    """(output, index, expected, tolerance or None=exact) for the repro script."""
    out = []
    for s in m.sample[:6]:
        i, _g, e = s[0], s[1], s[2]
        b = s[3] if len(s) > 3 else None
        tol = b * MARGIN if b is not None and math.isfinite(b) else None   # the candidate margin
        out.append([m.out, [int(v) for v in i], _jsonable(e), tol])
    if not out and m.where is not None:
        out.append([m.out, list(m.where), _jsonable(m.exp), (m.bound * MARGIN) if m.bound else None])
    return out


def _jsonable(v):
    if isinstance(v, dict):
        return {k: ([_jsonable(t) for t in x] if isinstance(x, list) else _jsonable(x)) for k, x in v.items()}
    if isinstance(v, np.generic):
        v = v.item()
    if isinstance(v, complex):
        return [v.real, v.imag]
    if isinstance(v, float) and not math.isfinite(v):
        return repr(v)
    return v


def run_repro_fresh(path, timeout=900):
    import subprocess
    import sys
    if not isinstance(path, str) or not path.endswith(".py") or not os.path.exists(path):
        return "NO REPRO"
    try:
        p = subprocess.run([sys.executable, os.path.basename(path)], cwd=os.path.dirname(path), capture_output=True,
                           text=True, timeout=timeout)
    except subprocess.TimeoutExpired:
        return "TIMEOUT"
    lines = (p.stdout or "").strip().splitlines()
    if lines and lines[-1] in ("REPRODUCED", "NOT REPRODUCED"):
        return lines[-1]
    return "ERROR " + (p.stderr or "")[-200:]


def _as_float32(case: Case):
    try:
        ins = {}
        dts = dict(case.dtypes)
        for n, a in case.inputs.items():
            if case.dt(n) in ("float16", "bfloat16"):
                ins[n] = a.astype(np.float32)
                dts[n] = "float32"
            else:
                ins[n] = a
        return replace(case, inputs=ins, dtype="float32", dtypes=dts)
    except Exception:
        return None


def _agree(g_outs, c_outs, m: Mismatch, d) -> bool:
    from .tolerance import ftz
    try:
        g = np.asarray(g_outs[m.out])
        c = np.asarray(c_outs[m.out])
        if g.shape != c.shape:
            return False
        idxs = [tuple(s[0]) for s in m.sample] or [tuple(m.where)]
        for i in idxs:
            a, b = g[i], c[i]
            if np.iscomplexobj(a) or np.iscomplexobj(b):
                if a != b:
                    return False
                continue
            a = float(ftz(a, d)) if g.dtype.kind == "f" else a
            b = float(ftz(b, d)) if c.dtype.kind == "f" else b
            if not (a == b or (isinstance(a, float) and isinstance(b, float) and np.isnan(a) and np.isnan(b))):
                return False
        return True
    except Exception:
        return False


# ----------------------------------------------------------------------------- float64 arbiter

ARBITER_MAX_ELEMS = 512     # differing elements judged one by one
ARBITER_SUBSET = 8          # elements kept in the arbitrated sub-case


@dataclass
class Arbitration:
    case: Case                  # sub-case of the arbitrated elements (1-D, contiguous)
    res: object                 # its GPU EvalResult (a special-value candidate)
    n_diff: int                 # elements where GPU and CPU outputs differ (judged: <= ARBITER_MAX_ELEMS)
    n_cpu_bad: int              # judged elements where the CPU disagrees with the float64 reference
    n_gpu_only: int             # judged elements: GPU wrong special value, CPU matches the reference
    note: str = ""


def _broadcast_inputs(case: Case):
    shp = np.broadcast_shapes(*[case.logical(n).shape for n in case.inputs])
    return shp, {n: np.broadcast_to(case.logical(n), shp) for n in case.inputs}


def subset_case(case: Case, flat_idxs, tag="+arb") -> Case:
    """Element-wise sub-case: the broadcast inputs at the given flat output positions, as 1-D
    contiguous arrays (valid only for element-wise ops)."""
    shp, b = _broadcast_inputs(case)
    pos = [np.unravel_index(int(i), shp) for i in flat_idxs]
    ins = {n: np.ascontiguousarray(np.array([a[p] for p in pos], dtype=a.dtype)) for n, a in b.items()}
    return replace(case, inputs=ins, views={}, tag=case.tag + tag)


def _elem_candidate(spec: OpSpec, sub: Case, vals, variants) -> Mismatch | None:
    try:
        ms = spec.check([np.asarray(v).reshape(1) for v in vals], variants, sub)
    except Exception:   # noqa: BLE001  (a check that cannot judge one element: no verdict)
        return Mismatch("invalid", note="check failed")
    return candidate(ms)


def arbiter_subset(spec: OpSpec, case: Case, gres, cres, log=None) -> Arbitration | None:
    """float64 reference as the arbiter between GPU and CPU on special values (element-wise ops
    with OpSpec.ref_float64 only). Returns the sub-case of the elements where the GPU output is a
    wrong special value while the CPU output matches the float64 reference, if the GPU still
    shows a special-value candidate on that sub-case and the CPU none; else None."""
    if not getattr(spec, "ref_float64", False) or gres.outputs is None or cres.outputs is None:
        return None
    try:
        shp, _ = _broadcast_inputs(case)
    except ValueError:
        return None
    g_outs = [np.asarray(o) for o in gres.outputs]
    c_outs = [np.asarray(o) for o in cres.outputs]
    if len(g_outs) != len(c_outs) or any(o.shape != tuple(shp) for o in g_outs + c_outs):
        return None
    diff = np.zeros(int(np.prod(shp)), bool)
    for g, c in zip(g_outs, c_outs):
        gf, cf = g.reshape(-1), c.reshape(-1)
        if gf.dtype.kind in "fc" or cf.dtype.kind in "fc":
            gd, cd = gf.astype(np.complex128), cf.astype(np.complex128)
            same = ((gd == cd) & (np.signbit(gd.real) == np.signbit(cd.real))) | (np.isnan(gd) & np.isnan(cd))
        else:
            same = gf == cf
        diff |= ~same
    idxs = np.flatnonzero(diff)
    judged = idxs[:ARBITER_MAX_ELEMS]
    n_cpu_bad, keep = 0, []
    for i in judged:
        one = subset_case(case, [int(i)], tag="+elem")
        try:
            variants = compute_refs(spec, one)
        except Exception:  # noqa: BLE001
            n_cpu_bad += 1
            continue
        mg = _elem_candidate(spec, one, [o.reshape(-1)[i] for o in g_outs], variants)
        mc = _elem_candidate(spec, one, [o.reshape(-1)[i] for o in c_outs], variants)
        if mc is not None:
            n_cpu_bad += 1
            continue
        if mg is not None and mg.kind == "special":
            keep.append(int(i))
    n_gpu_only = len(keep)
    if not keep:
        return None
    sub = subset_case(case, keep[:ARBITER_SUBSET])
    rg = evaluate(spec, sub)
    mg = candidate(rg.mismatches) if rg.error is None and rg.ref_error is None else None
    if mg is None or mg.kind != "special":
        return None
    rc = evaluate(spec, sub, dev="cpu", sentinel=False)
    if rc.error is not None or rc.ref_error is not None or candidate(rc.mismatches) is not None:
        return None
    note = (f"float64 reference arbiter: GPU and CPU outputs differ on {len(idxs)} element(s); of the "
            f"{len(judged)} judged, the CPU disagrees with the float64 reference on {n_cpu_bad} (dropped) and "
            f"the GPU alone gives a wrong special value on {n_gpu_only}; triaged on a sub-case of "
            f"{len(keep[:ARBITER_SUBSET])} of them")
    return Arbitration(sub, rg, len(idxs), n_cpu_bad, n_gpu_only, note)


# ----------------------------------------------------------------------------- half-precision arbitration

HALF = ("float16", "bfloat16")
STALL_N = 4096      # a sum of 4096 ones: exact in a float32 accumulator, 2048 / 256 in a float16 / bfloat16 one
_STALL = {          # op -> the stall design on the CPU backend (L: mx | torch, dt: the dtype)
    ("torch", "sum"): lambda L, dt: L.ones(STALL_N, dtype=dt).sum(),
    ("torch", "cumsum"): lambda L, dt: L.ones(STALL_N, dtype=dt).cumsum(0)[-1],
    ("torch", "matmul"): lambda L, dt: L.ones(1, STALL_N, dtype=dt) @ L.ones(STALL_N, 1, dtype=dt),
    ("torch", "addmm"): lambda L, dt: L.addmm(L.zeros(1, 1, dtype=dt), L.ones(1, STALL_N, dtype=dt),
                                              L.ones(STALL_N, 1, dtype=dt)),
    ("mlx", "sum"): lambda L, dt: L.sum(L.ones(STALL_N, dtype=dt), stream=L.cpu),
    ("mlx", "cumsum"): lambda L, dt: L.cumsum(L.ones(STALL_N, dtype=dt), stream=L.cpu)[-1],
    ("mlx", "matmul"): lambda L, dt: L.matmul(L.ones((1, STALL_N), dtype=dt), L.ones((STALL_N, 1), dtype=dt),
                                              stream=L.cpu),
    ("mlx", "addmm"): lambda L, dt: L.addmm(L.zeros((1, 1), dtype=dt), L.ones((1, STALL_N), dtype=dt),
                                            L.ones((STALL_N, 1), dtype=dt), stream=L.cpu),
}
_HALF_ACC: dict = {}


def cpu_half_accumulates(lib: str, op: str, dtype: str) -> bool | None:
    """Whether the library's CPU backend accumulates `op` in `dtype` (float16 / bfloat16): its
    stall design (STALL_N ones) does not come out as STALL_N. None: no design for the op, or it
    did not run. Measured once per process (MLX's CPU cumsum stalls at 2048 / 256)."""
    key = (lib, op, dtype)
    if key not in _HALF_ACC:
        f = _STALL.get((lib, op))
        try:
            if f is None:
                raise LookupError(op)
            from . import backends
            B = backends.get(lib)
            L = B.mx if lib == "mlx" else B.torch
            v = float(np.asarray(B.to_numpy(f(L, getattr(L, dtype)))).reshape(-1)[0])
            _HALF_ACC[key] = v != STALL_N
        except Exception:  # noqa: BLE001  (no profile: the policy does not apply)
            _HALF_ACC[key] = None
    return _HALF_ACC[key]


class Triage:
    def __init__(self, outdir: str, log=print):
        self.outdir = outdir
        os.makedirs(os.path.join(outdir, "repros"), exist_ok=True)
        self.log = log
        self.seen = {}          # dedup key -> finding record
        self._versions = {}
        self._last_case = {}    # (lib, op) -> most recent prior Case (for call-order follow-up)

    def _version(self, lib):
        if lib not in self._versions:
            try:
                self._versions[lib] = versions(lib).get(lib)
            except Exception:
                self._versions[lib] = None
        return self._versions[lib]

    @staticmethod
    def known_key(spec, kb):
        return (spec.lib, spec.name, "known", kb.id)

    @staticmethod
    def _label_known(rec, kb):
        if kb is None:
            return
        rec["known"] = kb.id
        rec["root_cause"] = f"known: {kb.id}"
        rec["upstream"] = kb.upstream
        rec["reason"] = (rec.get("reason", "") + f"; known: {kb.id} ({kb.title})").lstrip("; ")

    @staticmethod
    def _layout_bucket(case: Case) -> str:
        """Canonical layout class of `case`: 'contig' without view ops, else sorted unique view
        kinds across its inputs (e.g. 'transpose', 'slice', 'broadcast', 'slice+transpose')."""
        kinds = sorted({op[0] for ops in (case.views or {}).values() for op in (ops or ()) if op})
        return "+".join(kinds) if kinds else "contig"

    @staticmethod
    def _size_bucket(case: Case) -> str:
        """Coarse element-count class matching GPU kernel dispatch regimes."""
        n = case.nelem()
        if n == 0:
            return "empty"
        if n <= 32:
            return "tiny"
        if n <= 1024:
            return "small"
        if n <= 65536:
            return "medium"
        return "large"

    def key(self, spec, case, m):
        if m.kind in ("tie", "semantics"):
            return (spec.lib, spec.name, "*", m.kind)
        return (spec.lib, spec.name, case.dtype, m.kind,
                self._layout_bucket(case), self._size_bucket(case))

    def record_case(self, spec: OpSpec, case: Case) -> None:
        """Remember the most recent case run for `(spec.lib, spec.name)` so a later
        `state-dependent?` failure can be checked with the two-call call-order oracle."""
        self._last_case[(spec.lib, spec.name)] = case

    def run(self, spec: OpSpec, case: Case, res, _arbiter=None, prev_case: Case | None = None):
        """Returns a finding dict (or None if dropped). `_arbiter`: (Arbitration, original case,
        original mismatch) when `case` is the sub-case chosen by the float64 arbiter."""
        t0 = time.time()
        if res.error:
            return self._error_path(spec, case, res)
        m0 = candidate(res.mismatches)
        if m0 is None:
            s = soft(res.mismatches)
            if s is None:
                return None
            m0 = s
        ver = self._version(spec.lib)
        kb = known_bug(spec.lib, spec.name, case, m0, ver)
        k = self.known_key(spec, kb) if kb else self.key(spec, case, m0)
        if k in self.seen:
            self.seen[k]["hits"] += 1
            return None
        # (a) reproduce 3/3 on the original case (first run counts)
        reps = 1
        for _ in range(2):
            r = evaluate(spec, case)
            if r.error is None and (same_failure(m0, r.mismatches) if m0.kind not in ("tie", "semantics")
                                    else soft(r.mismatches) is not None):
                reps += 1
        if kb is None:   # signatures that need the reproduction count (races)
            kb = known_bug(spec.lib, spec.name, case, m0, ver, info={"reps": reps})
            if kb is not None:
                k = self.known_key(spec, kb)
                if k in self.seen:
                    self.seen[k]["hits"] += 1
                    return None
        # (d) the CPU backend on the same inputs, and for a float16 / bfloat16 special value or
        # exact design the library's float32 CPU path on the same values: observations of the
        # gate, which Lean decides (lean/AIRLean/Verdict/FuzzGate.lean)
        rc = evaluate(spec, case, dev="cpu", sentinel=False)
        cpu_c = candidate(rc.mismatches)
        if cpu_c is None and m0.kind in ("tie", "semantics"):   # a soft m0 needs a CPU free of its kind too
            cpu_c = next((m for m in rc.mismatches if m.kind == m0.kind), None)
        rc_err = rc.error or rc.ref_error
        cpu_desc = rc_err or (cpu_c.to_dict() if cpu_c else "pass")
        obs = {"kind": m0.kind, "dtype": case.dtype, "tie_documented": bool(spec.tie_documented), "reps": reps,
               "cpu": "error" if rc_err else (cpu_c.kind if cpu_c else "pass"), "cpu32": None,
               "exact_ref": bool(case.exact_ref), "half_acc": None, "fresh": None, "lean": []}
        r32 = None
        if case.dtype in HALF and m0.kind in ("special", "exact"):
            c32 = _as_float32(case)
            r32 = evaluate(spec, c32, dev="cpu", sentinel=False) if c32 is not None else None
            if r32 is not None:
                c32m = candidate(r32.mismatches)
                obs["cpu32"] = "error" if (r32.error or r32.ref_error) else (c32m.kind if c32m else "pass")
                if obs["cpu"] == "pass" and obs["cpu32"] == "special":
                    cpu_desc = "CPU float32 path shows the same special-value behaviour: " + str(c32m.to_dict())[:200]
        missing = self._gate(obs)
        # float64 arbiter: the CPU fails the reference too; re-judge per element (special values,
        # element-wise ops with an independent float64 reference only) and triage the elements
        # where the GPU alone is wrong as a case of their own
        if (_arbiter is None and "cpu" in missing and not rc_err and getattr(spec, "ref_float64", False)
                and m0.kind not in ("tie", "semantics")):
            cc = candidate(rc.mismatches)
            if m0.kind == "special" or (cc is not None and cc.kind == "special"):
                try:
                    arb = arbiter_subset(spec, case, res, rc)
                except Exception:  # noqa: BLE001  (the arbiter must never break triage)
                    arb = None
                if arb is not None:
                    # None: the sub-case deduplicates to a finding already recorded
                    return self.run(spec, arb.case, arb.res, _arbiter=(arb, case, m0, str(cpu_desc)[:200]))
        cpu_vals = None
        if rc.outputs is not None and m0.where is not None and m0.out < len(rc.outputs):
            try:
                cpu_vals = _jsonable(np.asarray(rc.outputs[m0.out])[tuple(m0.where)])
            except Exception:
                cpu_vals = None
        # GPU and CPU agree exactly on the failing elements: our reference semantics differ from the
        # library's (or a shared CPU/GPU behaviour) -> not a GPU finding; recorded separately.
        if "cpu" in missing and not rc_err and res.outputs is not None and rc.outputs is not None \
                and _agree(res.outputs, rc.outputs, m0, case.dtype):
            k2 = ("agree",) + k
            if k2 in self.seen:
                self.seen[k2]["hits"] += 1
                return None
            rec = {"id": self._fid(spec, case, m0), "tier": "agree", "lib": spec.lib, "op": spec.name, "dtype": case.dtype,
                   "layout_bucket": self._layout_bucket(case), "size_bucket": self._size_bucket(case),
                   "case": case.describe()[:400], "mismatch": m0.to_dict(), "hits": 1, "seed": case.seed,
                   "reason": "GPU output equals CPU output on the mismatching elements (reference semantics differ)"}
            self._label_known(rec, kb)
            self.seen[k2] = rec
            return rec
        # half-precision arbitration: on an exact design (Case.exact_ref, every
        # partial sum exact in the dtype) a CPU path that accumulates in half precision is no
        # arbiter; the gate takes the library's float32 CPU path on the same values instead
        arbitrated = False
        if "cpu" in missing and m0.kind == "exact" and case.exact_ref and case.dtype in HALF and not rc_err:
            obs["half_acc"] = cpu_half_accumulates(spec.lib, spec.name, case.dtype)
            missing = self._gate(obs)
            if "cpu" not in missing:
                arbitrated = True
                cpu_desc = (f"CPU {case.dtype} path accumulates in {case.dtype} (stall design) and fails: "
                            f"{str(cpu_desc)[:120]}; its float32 path passes the exact design")
        # the rest needs only the fresh-process repro and Lean's element check: minimise (c), then
        # re-verify the minimised case 3/3
        late = {"fresh", "lean element"}
        mcase, mm, nev, mres = case, m0, 0, res
        if set(missing) <= late and m0.kind not in ("tie", "semantics"):
            mcase, mm, nev = minimise(spec, case, m0, log=self.log)
            ok = 0
            for _ in range(3):
                r = evaluate(spec, mcase)
                if r.error is None and same_failure(m0, r.mismatches):
                    ok += 1
                    mm, mres = candidate(r.mismatches), r
            if ok < 3:
                mcase, mm, mres = case, m0, res
        if "hard kind" in missing:
            reason = [f"soft mismatch ({m0.kind}): behaviour not specified by the library docs"]
        elif "3/3" in missing:
            reason = [f"not deterministic ({reps}/3)"]
        elif "cpu" in missing:
            reason = [f"CPU backend shows the same discrepancy or fails: {str(cpu_desc)[:200]}"]
        elif m0.kind == "tie":
            reason = ["tie broken differently from the documented first-occurrence rule"]
        else:
            reason = ["reproduced 3/3 on GPU, " + ("the CPU float32 path passes the exact design (half-precision "
                                                 "arbitration)" if arbitrated else "CPU backend within tolerance")
                      + ", minimised"]
        category = classify(spec, mcase, mm, mcase.nelem())
        fid = self._fid(spec, mcase, mm)
        msg = self._message(spec, mcase, mm)
        f = DP.Finding(kind=finding_kind(mm), tier=DP.SUSPECT, kernel=f"{spec.lib}.{spec.name}", message=msg,
                       dispatch_origin=mcase.describe(), details={})
        rec = f.to_dict()
        rec.update({
            "id": fid, "lib": spec.lib, "op": spec.name, "dtype": mcase.dtype, "category": category,
            "layout_bucket": self._layout_bucket(case), "size_bucket": self._size_bucket(case),
            "versions": versions(spec.lib), "reason": "; ".join(reason), "reproductions": f"{reps}/3",
            "mismatch": mm.to_dict(), "original_mismatch": m0.to_dict(), "original_case": case.describe(),
            "original_seed": case.seed, "minimised_case": mcase.describe(), "minimise_evals": nev,
            "cpu": cpu_desc, "cpu_value_at_worst": cpu_vals, "kind_detail": mm.kind, "hits": 1,
            "samples": _samples(mm), "time": time.strftime("%Y-%m-%d %H:%M:%S"),
            "triage_seconds": round(time.time() - t0, 2),
        })
        if _arbiter is not None:
            arb, ocase, om, ocpu = _arbiter
            rec["reason"] = arb.note + "; " + rec["reason"]
            rec.update({"original_case": ocase.describe(), "original_mismatch": om.to_dict(),
                        "arbiter": {"n_diff": arb.n_diff, "n_cpu_bad": arb.n_cpu_bad, "n_gpu_only": arb.n_gpu_only,
                                    "original_cpu": ocpu}})
        self._label_known(rec, kb)
        if mm.kind == "unwritten":
            rec["out_shape"] = list(np.asarray(mres.refs[mm.out]).shape) if mres.refs is not None else None
            rec["sentinel"] = _jsonable(mm.got)
            rec["sentinel_dtype"] = mcase.dtype
        try:
            rec["repro"] = write_repro(os.path.join(self.outdir, "repros", fid + ".py"), spec, mcase, rec)
        except Exception as e:
            rec["repro"] = f"repro writer failed: {e}"
        if set(missing) <= late:
            # (e) the standalone repro must reproduce in a FRESH process (rules out state-dependent
            # artefacts of the long-running fuzz process, e.g. allocator/graph-cache reuse)
            obs["fresh"] = rec["fresh_process"] = run_repro_fresh(rec.get("repro"))
            if obs["fresh"] != "REPRODUCED":
                rec["reason"] += f"; standalone repro in a fresh process: {obs['fresh']} (state-dependent?)"
                prior = prev_case if prev_case is not None else self._last_case.get((spec.lib, spec.name))
                if prior is not None:
                    from . import call_order
                    co = call_order.check_pair(spec, prior, mcase, outdir=self.outdir)
                    if (co is None or co.get("tier") != DP.CONFIRMED) and mcase is not case:
                        co = call_order.check_pair(spec, prior, case, outdir=self.outdir)
                    if co is not None and co.get("tier") == DP.CONFIRMED:
                        rec["tier"] = DP.CONFIRMED
                        if co.get("kind"):
                            rec["kind"] = co["kind"]
                        if co.get("message"):
                            rec["message"] = co["message"]
                        rec["repro"] = co["repro"]
                        rec["fresh_process"] = co["fresh_process"]
                        rec["call_order"] = co["details"]
                        rec["details"]["lean_gate"] = co["details"]["lean"]
                        rec["reason"] += f"; confirmed by two-call call-order oracle ({co['details']['lean']})"
                        self.seen[k] = rec
                        return rec
            else:
                obs["lean"] = self._lean(spec, mcase, mres, mm, rec, case, rc, r32 if arbitrated else None)
            missing = self._gate(obs)
            rec["details"]["lean_gate"] = ("verified: verdictcheck fuzz" if not missing
                                           else f"refuted: {', '.join(missing)} does not hold")
        if not missing:
            rec["tier"] = DP.CONFIRMED
        self.seen[k] = rec
        return rec

    def _gate(self, obs: dict) -> list:
        """The conditions of the fuzz gate that do not hold on the observations `obs`, as
        verdictcheck decides them (lean/AIRLean/Verdict/FuzzGate.lean; ToolError when it cannot)."""
        got = verdict.decide("the fuzz gate", dict(obs, op="observed", path="fuzz"))
        return list(got.get("missing") or [])

    def _lean(self, spec, case, res, m, rec, case0, rc0, r32) -> list:
        """fuzzcheck's answers on the failing elements of the (minimised) `case`, each with its
        verdict on the CPU backend's value of the element (leanfuzz): [GPU, CPU] verdict pairs
        for the gate's `lean element`. The CPU outputs are those of the CPU run of `case`, or of
        its float32 path (`r32`, the run of `case0` when `case` is `case0`) under half-precision
        arbitration; `rc0`: the CPU run of `case0`. details.lean holds fuzzcheck's text. A
        fuzzcheck failure is a ToolError (exit 4)."""
        if r32 is not None:
            if case is case0:
                cpu = r32
            else:
                c32 = _as_float32(case)
                if c32 is None:
                    text = "unchecked: failed to promote minimised case to float32"
                    rec["details"]["lean"] = text
                    rec["reason"] += f"; Lean: {text}"
                    return []
                cpu = evaluate(spec, c32, dev="cpu", sentinel=False)
        else:
            cpu = rc0 if case is case0 else evaluate(spec, case, dev="cpu", sentinel=False)
        ok, text, ans = leanfuzz.decide(spec, case, res.outputs, res.refs, m, cpu=cpu.outputs)
        pairs = [[a["verdict"], a.get("cpu")] for a in ans]
        if ok and ["confirmed", "within"] not in pairs:
            text = ("unchecked: the CPU backend's value is not within the bound at the elements Lean confirms "
                    f"({', '.join(str(p[1]) for p in pairs if p[0] == 'confirmed')})")
        rec["details"]["lean"] = text
        if ["confirmed", "within"] not in pairs:
            rec["reason"] += f"; Lean: {text}"
            if text.startswith("refuted"):
                self.log(f"[lean] {rec['id']}: Lean refutes the finding (tool bug?): {text}")
        return pairs

    def _error_path(self, spec, case, res):
        """GPU run raised. CONFIRMED only for a deterministic (3/3 + fresh process) GPU-only
        library-internal failure (classify_gpu_error); see the module docstring."""
        err = res.error or ""
        msg = err.lower()
        m = Mismatch("crash", note=err[:300])
        kb = known_bug(spec.lib, spec.name, case, m, self._version(spec.lib))
        ecls, token = classify_gpu_error(err, kb=kb)
        fault = any(f in msg for f in FAULT_ERR)
        if ecls != INTERNAL and any(b in msg for b in BENIGN_ERR) and not fault:
            return None
        r2 = evaluate(spec, case, sentinel=False)
        if r2.error is None:
            if candidate(r2.mismatches) is None:
                return None
            return self.run(spec, case, r2)
        rc = evaluate(spec, case, dev="cpu", sentinel=False)
        if rc.error is not None:
            return None   # unsupported on both backends
        k = self.known_key(spec, kb) if kb else self.key(spec, case, m)
        if k in self.seen:
            self.seen[k]["hits"] += 1
            return None
        # (a) the same failure 3/3: run 1 (res), run 2 (r2), run 3
        r3 = evaluate(spec, case, sentinel=False)
        errs = [err, r2.error, r3.error]
        same = [e is not None and _etype(e) == _etype(err) and classify_gpu_error(e, kb=kb) == (ecls, token)
                for e in errs]
        reps = sum(same)
        cpu_c = candidate(rc.mismatches)
        cpu_desc = "pass" if cpu_c is None else "ran without error (differs from the reference: " + \
            str(cpu_c.to_dict())[:160] + ")"
        tier = DP.SUSPECT
        if ecls == INTERNAL and reps == 3:
            tier = DP.CONFIRMED
            reason = (f"GPU raises a library-internal error ({token}) 3/3 while the CPU backend runs the same "
                      "inputs without raising")
        elif ecls == INTERNAL:
            reason = f"library-internal error ({token}) but not deterministic ({reps}/3)"
        elif ecls == REJECTION:
            reason = f"GPU raises while CPU backend succeeds; the error reads as an intended rejection ({token})"
        else:
            reason = "GPU raises while CPU backend succeeds" + \
                ("" if fault else " (python-level exception; may be a documented limitation)")
        fid = self._fid(spec, case, m)
        f = DP.Finding(kind="numeric", tier=tier, kernel=f"{spec.lib}.{spec.name}",
                       message=f"GPU run raised: {err[:300]}", dispatch_origin=case.describe())
        rec = f.to_dict()
        rec.update({"id": fid, "lib": spec.lib, "op": spec.name, "dtype": case.dtype,
                    "layout_bucket": self._layout_bucket(case), "size_bucket": self._size_bucket(case),
                    "category": classify(spec, case, m, case.nelem()), "versions": versions(spec.lib),
                    "reason": reason, "reproductions": f"{reps}/3", "mismatch": m.to_dict(), "kind_detail": "crash",
                    "error_class": ecls, "error_token": token, "error_type": _etype(err),
                    "cpu": cpu_desc, "original_case": case.describe(), "original_seed": case.seed, "hits": 1,
                    "minimised_case": case.describe(), "samples": [], "time": time.strftime("%Y-%m-%d %H:%M:%S")})
        self._label_known(rec, kb)
        if ecls == INTERNAL:
            try:
                rec["repro"] = write_repro(os.path.join(self.outdir, "repros", fid + ".py"), spec, case, rec)
            except Exception as e:  # noqa: BLE001
                rec["repro"] = f"repro writer failed: {e}"
        # (e) the standalone repro must raise the same error again in a FRESH process (and the
        # CPU there must not raise)
        if rec["tier"] == DP.CONFIRMED:
            fresh = run_repro_fresh(rec.get("repro"))
            rec["fresh_process"] = fresh
            if fresh != "REPRODUCED":
                rec["tier"] = DP.SUSPECT
                rec["reason"] += f"; standalone repro in a fresh process: {fresh}"
            else:
                rec["reason"] += "; reproduced in a fresh process"
        observed.check(rec, "gpu-error", {"errors": errs, "kb_internal": getattr(kb, "internal_error", "") or "",
                                          "cpu_error": rc.error, "fresh": rec.get("fresh_process")})
        self.seen[k] = rec
        return rec

    def _fid(self, spec, case, m):
        h = hashlib.sha1(json.dumps([spec.lib, spec.name, case.dtype, m.kind, case.seed, case.describe()]).encode()).hexdigest()[:8]
        return f"{spec.lib}-{spec.name}-{case.dtype}-{m.kind}-{h}"

    def _message(self, spec, case, m):
        if m.kind == "value":
            return (f"{spec.lib}.{spec.name} ({case.dtype}): |gpu-ref| = {abs(float(np.real(m.got)) - float(np.real(m.exp))):.4g} "
                    f"is {m.ratio:.1f}x the error bound {m.bound:.3g} at {m.where} (got {m.got!r}, expected {m.exp!r}); "
                    f"{m.n_bad}/{m.n_total} elements over bound")
        return (f"{spec.lib}.{spec.name} ({case.dtype}): {m.kind} mismatch at {m.where}: got {m.got!r}, expected {m.exp!r}; "
                f"{m.n_bad}/{m.n_total} elements. {m.note}")


# ----------------------------------------------------------------------------- appended entries
from . import known_bugs as _known_bugs  # noqa: E402
from .known_bugs import APPENDED_KNOWN_BUGS, _bcast_val, _samples_of  # noqa: E402, F401

globals().update({k: v for k, v in vars(_known_bugs).items() if k.startswith("_") and not k.startswith("__")})
KNOWN_BUGS = KNOWN_BUGS + APPENDED_KNOWN_BUGS


# ----------------------------------------------------------------------------- bugdb entries

@functools.cache
def _fuzz_known_modules() -> tuple:
    from airlean.engine import bugdb
    return tuple(mod for _, mod in bugdb.modules("fuzz_known"))


def bugdb_entries(attr: str) -> list:
    """The entries `attr` of every bug folder's fuzz_known.py (airlean/engine/bugdb.py), in folder order."""
    return [e for mod in _fuzz_known_modules() for e in getattr(mod, attr, ())]


def with_positions(table, extra) -> tuple:
    """`table` with each (position, entry) of `extra` put back at its position in the full table:
    the first matching signature wins, so a bug kept in a bug folder keeps its place."""
    out = list(table)
    for pos, e in sorted(extra, key=lambda pe: pe[0]):
        out.insert(pos, e)
    return tuple(out)


KNOWN_BUGS = with_positions(KNOWN_BUGS, bugdb_entries("KNOWN"))
KNOWN_KERNEL_BUGS = with_positions(KNOWN_KERNEL_BUGS, bugdb_entries("KERNEL"))
KERNEL_BUG_BINDINGS.update(bugdb_entries("KERNEL_BINDINGS"))
