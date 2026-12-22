"""Metamorphic oracles for the API fuzzer: the GPU compared against the GPU.

The differential fuzzer (runner.py) judges the GPU against a float64 reference and the library's
CPU backend. That misses bugs when the reference is loose (a wrong element that happens to be
close), when the CPU backend shares the bug or lacks the dtype (unsigned ints). The oracles
here run the SAME op twice (or more) on the GPU on inputs related so that the outputs must be
related exactly, and report a violation of that relation.

Relations (`MetaRel.name`):

  layout    op(contiguous x) == op(view of x with the same logical values): transposed storage
            (incl. column-major and torch channels_last), an offset slice of a larger buffer,
            strided slices, padded rows, a negative stride (MLX: a flipped copy viewed flipped
            back), a broadcast (stride-0) view. The bytes outside the view are filler (NaN for
            float data whose logical values are free of NaN, so a read outside the view shows).
  batch     op(X)[sel] == op(X[sel]) along an axis the op treats independently (batch, rows,
            heads, query rows), sliced down to a sub-range or doubled with a copy (kernel
            selection often depends on that size: gemv vs gemm, vector vs full attention, ...).
  widen     op on int8/int16/uint8/uint16/int32/uint32 data == the same op on the same values in
            a wider int dtype, at every element whose wide result fits the narrow output dtype.
  identity  algebraic identities that hold exactly in floating point: x*1, x+0 (no -0), -(-x),
            transpose twice, concatenate-then-split, take/gather with arange, scatter of a
            permutation then gather back (pseudo-ops `id_*`, `identity_specs`).

Exactness classes (`MetaRel.cls`, resolved per case by `resolve_cls`):

  exact     the relation holds bit for bit by the op's semantics for every dtype: the op moves
            or selects values (copy, gather, sort values, max/min, comparisons), does exact
            integer arithmetic (wraparound), or a per-element function with no rounding
            (abs, floor, sign, negation, bitwise ops). The comparator treats NaN == NaN (any
            payload), +0 == -0, and float32/bfloat16 values below the smallest normal as equal
            (Apple GPUs flush subnormals). Exact-class inputs are sanitised (subnormals -> 0,
            integer divisors 0 -> 1, shift amounts into [0, bits), casts into range).
  int       exact only for integer/bool data (e.g. atomics-based scatter-add: the float order is
            unspecified, documented nondeterminism); float data -> the relation is skipped.
  intify    linear ops (sum, cumsum, matmul, addmm): float data are replaced by small integers
            such that every partial sum, in any order, is exactly representable in the input
            dtype (bound: the op's own float64 reference on |inputs| < 2^p, p = significand bits;
            addmm only with alpha/beta in {0, +-2^k}, each scale taken as at least 1 in the bound
            and 2^p shrunk to the grid of the smallest one). Then any summation order, tiling or
            split-K gives the identical result and the relation is exact; otherwise 'round'.
  round     the relation holds only up to rounding (different kernels may round differently):
            a violation is never CONFIRMED by the relation. Each variant is judged against the
            float64 reference instead; a variant that fails it goes through the standard
            triage (3/3, CPU cross-check, minimisation, fresh process: triage.Triage.run), so the
            relation only contributes the layouts / batch sizes the generator would not draw.
            If both variants pass the reference but differ by more than SIG_ULPS, a SUSPECT note
            is recorded.

A violation of an exact relation is CONFIRMED only if ALL of these hold (`MetaTriage.run`):
  (a) it reproduces 3/3 on the GPU (all variants re-run);
  (b) the relation is exact for this op and case (class 'exact', or 'int'/'intify' resolved to
      exact; the rationale is in RELATIONS / IDENTITIES);
  (c) no variant's logical inputs contain NaN or +-Inf (specials can make max/min, sort and
      arithmetic order dependent), and the violation is not a shape difference;
  (d) the library's CPU backend, running the same variants, satisfies the relation (if the CPU
      backend raises on the variants, the float64 reference must judge at least one GPU variant
      wrong instead);
  (e) the standalone repro (repro.write_meta_repro) reproduces it in a fresh process.
Otherwise SUSPECT. Violations matching a KnownBug signature (on any variant case) are labelled.
A variant that raises on the GPU while the contiguous / narrow variant does not goes through the
standard exception triage (triage.Triage._error_path rules).
"""
from __future__ import annotations

import gc
import hashlib
import json
import math
import os
import time
import traceback
from dataclasses import dataclass, field, replace

import numpy as np

from airlean.lean import observed

from .. import dispatch as DP
from ..errors import ToolError
from . import dtypes as D
from . import gen as G
from .core import Case, OpSpec, compute_refs, evaluate, run_device
from .opbase import exact_check, mkcall
from .tolerance import Mismatch
from .triage import Triage, _jsonable, candidate, known_bug, run_repro_fresh, versions

SIG_ULPS = 16          # round class: differences above this (in ulps of the output) are noted (SUSPECT)
MAX_ELEMS = 1 << 22    # cap for constructed variants (largest tensor)
WIDE = {"int8": "int32", "uint8": "int32", "int16": "int32", "uint16": "int32",
        "int32": "int64", "uint32": "int64"}
INDEX_NAMES = ("i", "ia", "i0", "i1", "i2", "idx", "o", "off", "li", "ri", "seg", "bounds", "r", "m", "kp",
               "mo", "ml", "mr")


# ----------------------------------------------------------------------------- relation table

@dataclass(frozen=True)
class MetaRel:
    name: str                      # layout | batch | widen | identity
    cls: str                       # exact | int | intify | round
    why: str = ""                  # why the relation holds (exactly) for this op
    tie_outs: tuple = ()           # outputs whose value depends on tie-breaking (excluded on ties)
    sort_outs: tuple = ()          # outputs compared after sorting along the op axis (order unspecified)


_r = MetaRel


W_ELEM = ("element-wise: output i is f(x_i) computed by the same per-element functor whatever the "
          "kernel the layout selects")
W_MOVE = "the op only moves / selects / compares input values; no rounding"
W_INT = "integer arithmetic is exact (two's-complement wraparound), independent of the kernel"
W_ROUND = "float arithmetic: kernels chosen per layout / size may round differently"
W_ATOMIC = "atomics-based accumulation: float order unspecified (documented nondeterminism), integers exact"
W_SUM = "sum of integer-valued floats with all partial sums < 2^p is exact in any order (intify)"
W_TIE = "values are unique given the input; indices only without ties (or stable / documented first occurrence)"
W_WIDEN = "the same integer math on the same values in a wider dtype; compared where the result fits"

# family -> relations (lib None = both); per-op overrides below take precedence
FAMILY_RELS = {
    "unary_exact": (_r("layout", "exact", "abs/ceil/floor/negative/round/sign/trunc are exact per element; " + W_ELEM),),
    "unary": (_r("layout", "round", W_ROUND),),
    "binary": (_r("layout", "round", W_ROUND),),
    "special": (_r("layout", "round", W_ROUND),),
    "int": (_r("layout", "exact", W_INT + "; " + W_ELEM), _r("widen", "exact", W_WIDEN)),
    "uint": (_r("layout", "exact", W_INT + "; " + W_MOVE), _r("widen", "exact", W_WIDEN)),
    "cast": (_r("layout", "exact", "conversion of in-range values is a fixed per-element function; " + W_ELEM),),
    "shape": (_r("layout", "exact", W_MOVE), _r("widen", "exact", W_WIDEN)),
    "gather": (_r("layout", "exact", W_MOVE), _r("batch", "exact", W_MOVE), _r("widen", "exact", W_WIDEN)),
    "sort": (_r("layout", "exact", W_TIE, tie_outs=(0,)), _r("batch", "exact", W_TIE, tie_outs=(0,)),
             _r("widen", "exact", W_TIE + "; " + W_WIDEN, tie_outs=(0,))),
    "search": (_r("layout", "exact", "comparisons only: " + W_MOVE), _r("batch", "exact", W_MOVE)),
    "order": (_r("layout", "exact", W_TIE, tie_outs=(1,)), _r("batch", "exact", W_TIE, tie_outs=(1,))),
    "stats": (_r("layout", "exact", W_MOVE), _r("batch", "exact", W_MOVE)),
    "embedding": (_r("layout", "exact", W_MOVE), _r("batch", "exact", W_MOVE)),
    "matmul": (_r("layout", "intify", W_SUM), _r("batch", "intify", W_SUM)),
    "conv": (_r("layout", "intify", W_SUM), _r("batch", "intify", W_SUM)),
    "conv_t": (_r("layout", "intify", W_SUM), _r("batch", "intify", W_SUM)),
    "norm": (_r("layout", "round", W_ROUND), _r("batch", "round", W_ROUND)),
    "norm_w": (_r("layout", "round", W_ROUND), _r("batch", "round", W_ROUND)),
    "norm2": (_r("layout", "round", W_ROUND), _r("batch", "round", W_ROUND)),
    "softmax": (_r("layout", "round", W_ROUND), _r("batch", "round", W_ROUND)),
    "sdpa": (_r("layout", "round", W_ROUND), _r("batch", "round", W_ROUND)),
    "sdpa_ext": (_r("layout", "round", W_ROUND), _r("batch", "round", W_ROUND)),
    "attention": (_r("layout", "round", W_ROUND), _r("batch", "round", W_ROUND)),
    "rope": (_r("layout", "round", W_ROUND),),
    "pool": (_r("layout", "round", W_ROUND), _r("batch", "round", W_ROUND)),
    "upsample": (_r("layout", "round", W_ROUND), _r("batch", "round", W_ROUND)),
    "grid_sample": (_r("layout", "round", W_ROUND), _r("batch", "round", W_ROUND)),
    "fft": (_r("layout", "round", W_ROUND),),
    "masked_mm": (_r("layout", "round", W_ROUND),),
    "segmented": (_r("layout", "round", W_ROUND),),
    "gather_mm": (_r("layout", "round", W_ROUND),),
    "quant": (_r("layout", "round", W_ROUND),),
    "hadamard": (_r("layout", "round", W_ROUND),),
    "distance": (_r("layout", "round", W_ROUND),),
    "loss": (_r("layout", "round", W_ROUND),),
    "xent": (_r("layout", "round", W_ROUND),),
    "inplace": (_r("layout", "exact", "in-place copy / fill / select through the view's strides; unique indices: " + W_MOVE),),
    # ops_cov_torch / ops_cov_mlx
    "cmp": (_r("layout", "exact", "comparisons, logical ops, gcd / lcm and concatenation are exact per element; " + W_ELEM),
            _r("widen", "exact", W_WIDEN)),
    "ternary": (_r("layout", "round", W_ROUND),),
    "grad_act2": (_r("layout", "round", W_ROUND),),
    "grad_misc": (_r("layout", "round", W_ROUND),),
    "unpool": (_r("layout", "exact", "unique indices: each value is written to one position; " + W_MOVE),),
    "select": (_r("layout", "exact", "where selects one input value per element; " + W_ELEM),),
    "index_dt": (_r("layout", "exact", "gather / scatter with unique float indices (one write per element) or integer data "
                                       "(exact wraparound); max / min are order free; " + W_MOVE),),
    "gated_delta": (_r("layout", "round", W_ROUND),),
}

_SUMINT = "sum / prod of integers is exact (wraparound); "
OP_RELS = {
    # unary_exact: square is a rounded multiply
    ("*", "square"): (_r("layout", "round", W_ROUND),),
    # binary / special ops that only select or compare
    ("*", "maximum"): (_r("layout", "exact", "selects one input value per element; " + W_ELEM),),
    ("*", "minimum"): (_r("layout", "exact", "selects one input value per element; " + W_ELEM),),
    ("torch", "fmax"): (_r("layout", "exact", "selects one input value per element; " + W_ELEM),),
    ("torch", "fmin"): (_r("layout", "exact", "selects one input value per element; " + W_ELEM),),
    ("torch", "copysign"): (_r("layout", "exact", "sign-bit transfer; " + W_ELEM),),
    ("torch", "nextafter"): (_r("layout", "exact", "bit-level successor; " + W_ELEM),),
    ("torch", "signbit"): (_r("layout", "exact", W_ELEM),),
    ("torch", "isfinite"): (_r("layout", "exact", W_ELEM),),
    ("torch", "logical_not"): (_r("layout", "exact", W_ELEM),),
    ("torch", "heaviside"): (_r("layout", "exact", "selects 0 / 1 / y per element; " + W_ELEM),),
    ("torch", "sgn"): (_r("layout", "exact", W_ELEM),),
    # shifts: shift amounts are sanitised into [0, bits); semantics differ by width -> no widen
    ("*", "left_shift"): (_r("layout", "exact", W_INT + "; shift amounts in [0, bits)"),),
    ("*", "right_shift"): (_r("layout", "exact", W_INT + "; shift amounts in [0, bits)"),),
    ("torch", "lshift"): (_r("layout", "exact", W_INT + "; shift amounts in [0, bits)"),),
    ("torch", "rshift"): (_r("layout", "exact", W_INT + "; shift amounts in [0, bits)"),),
    # storage-dependent / nondeterministic data movement
    ("mlx", "as_strided"): (),          # strides refer to the storage, not the logical array
    ("torch", "fold"): (_r("layout", "round", "overlapping patches are summed: " + W_ROUND),),
    ("torch", "index_put"): (),          # duplicate indices: which write wins is unspecified
    ("torch", "put"): (_r("layout", "int", W_ATOMIC),),
    ("torch", "index_put_acc"): (_r("layout", "intify", W_ATOMIC + "; " + W_SUM),),
    ("torch", "scatter"): (),            # duplicate indices: unspecified winner (identity id_scatter_gather covers scatter)
    ("mlx", "put_along_axis"): (),       # idem
    ("torch", "u_scatter"): (),          # idem
    ("mlx", "at_add"): (_r("layout", "intify", W_ATOMIC + "; " + W_SUM), _r("widen", "exact", W_WIDEN)),
    ("torch", "index_add"): (_r("layout", "intify", W_ATOMIC + "; " + W_SUM), _r("widen", "exact", W_WIDEN)),
    ("torch", "scatter_add"): (_r("layout", "intify", W_ATOMIC + "; " + W_SUM), _r("widen", "exact", W_WIDEN)),
    ("mlx", "scatter_reduce"): (_r("layout", "int", W_ATOMIC + "; amax/amin exact (see resolve_cls)"),
                                _r("widen", "exact", W_WIDEN)),
    ("torch", "scatter_reduce"): (_r("layout", "int", W_ATOMIC + "; amax/amin exact (see resolve_cls)"),
                                  _r("widen", "exact", W_WIDEN)),
    # gather family: batch relations only where the batch axis is well defined
    ("mlx", "take_flat"): (_r("layout", "exact", W_MOVE), _r("widen", "exact", W_WIDEN)),
    # sort family
    ("mlx", "argpartition"): (),         # only the kth position is specified
    ("mlx", "topk"): (_r("layout", "exact", "the multiset of the k largest is unique; order unspecified (compared sorted)", sort_outs=(0,)),
                      _r("batch", "exact", "idem", sort_outs=(0,))),
    ("torch", "topk"): (_r("layout", "exact", W_TIE, tie_outs=(1,)), _r("batch", "exact", W_TIE, tie_outs=(1,)),
                        _r("widen", "exact", W_TIE, tie_outs=(1,))),
    ("torch", "sort"): (_r("layout", "exact", W_TIE, tie_outs=(1,)), _r("batch", "exact", W_TIE, tie_outs=(1,)),
                        _r("widen", "exact", W_TIE + "; " + W_WIDEN, tie_outs=(1,))),
    ("mlx", "sort"): (_r("layout", "exact", "sorted values are unique"), _r("batch", "exact", "sorted values are unique"),
                      _r("widen", "exact", "sorted values are unique; " + W_WIDEN)),
    ("torch", "unique"): (_r("layout", "exact", W_MOVE),),
    ("torch", "histc"): (_r("layout", "exact", "same per-element bin formula, integer counts"),),
    ("torch", "mode"): (),               # several modes: which is returned is unspecified
    ("torch", "median"): (_r("layout", "exact", W_MOVE),),
    # reductions
    ("*", "max"): (_r("layout", "exact", "max is order independent (+-0 compared equal)"), _r("batch", "exact", "idem"),
                   _r("widen", "exact", W_WIDEN)),
    ("*", "min"): (_r("layout", "exact", "min is order independent (+-0 compared equal)"), _r("batch", "exact", "idem"),
                   _r("widen", "exact", W_WIDEN)),
    ("*", "any"): (_r("layout", "exact", "boolean reduction"), _r("batch", "exact", "boolean reduction"), _r("widen", "exact", W_WIDEN)),
    ("*", "all"): (_r("layout", "exact", "boolean reduction"), _r("batch", "exact", "boolean reduction"), _r("widen", "exact", W_WIDEN)),
    ("*", "argmax"): (_r("layout", "exact", W_TIE, tie_outs=(0,)), _r("batch", "exact", W_TIE, tie_outs=(0,)),
                      _r("widen", "exact", W_TIE, tie_outs=(0,))),
    ("*", "argmin"): (_r("layout", "exact", W_TIE, tie_outs=(0,)), _r("batch", "exact", W_TIE, tie_outs=(0,)),
                      _r("widen", "exact", W_TIE, tie_outs=(0,))),
    ("*", "sum"): (_r("layout", "intify", _SUMINT + W_SUM), _r("batch", "intify", _SUMINT + W_SUM),
                   _r("widen", "exact", W_WIDEN)),
    ("*", "prod"): (_r("layout", "int", _SUMINT + "float products round in an order-dependent way"),
                    _r("batch", "int", _SUMINT), _r("widen", "exact", W_WIDEN)),
    ("*", "mean"): (_r("layout", "intify", "power-of-two mean of small integers with sum < 2^p is exact (intify)"),
                    _r("batch", "intify", "power-of-two mean of small integers with sum < 2^p is exact (intify)")),
    ("*", "logsumexp"): (_r("batch", "round", W_ROUND),),
    ("*", "var"): (_r("batch", "round", W_ROUND),),
    ("*", "std"): (_r("batch", "round", W_ROUND),),
    ("*", "norm"): (_r("batch", "round", W_ROUND),),
    ("mlx", "count_nonzero"): (_r("layout", "exact", "integer count"), _r("batch", "exact", "integer count")),
    ("torch", "count_nonzero"): (_r("layout", "exact", "integer count"), _r("widen", "exact", W_WIDEN)),
    # scans
    ("*", "cumsum"): (_r("layout", "intify", _SUMINT + W_SUM), _r("batch", "intify", _SUMINT + W_SUM),
                      _r("widen", "exact", W_WIDEN)),
    ("*", "cumprod"): (_r("layout", "int", _SUMINT), _r("batch", "int", _SUMINT), _r("widen", "exact", W_WIDEN)),
    ("mlx", "cummax"): (_r("layout", "exact", "running max is exact"), _r("batch", "exact", "idem"), _r("widen", "exact", W_WIDEN)),
    ("mlx", "cummin"): (_r("layout", "exact", "running min is exact"), _r("batch", "exact", "idem"), _r("widen", "exact", W_WIDEN)),
    ("torch", "cummax"): (_r("layout", "exact", W_TIE, tie_outs=(1,)), _r("batch", "exact", W_TIE, tie_outs=(1,)),
                          _r("widen", "exact", W_TIE, tie_outs=(1,))),
    ("torch", "cummin"): (_r("layout", "exact", W_TIE, tie_outs=(1,)), _r("batch", "exact", W_TIE, tie_outs=(1,)),
                          _r("widen", "exact", W_TIE, tie_outs=(1,))),
    ("*", "logcumsumexp"): (_r("batch", "round", W_ROUND),),
    # norms: batch_norm in training mode uses batch statistics (not per sample)
    ("torch", "batch_norm"): (),         # training mode updates the running stats in place (inputs)
    # embedding_bag: max is exact, sum/mean are float reductions (resolve_cls)
    ("torch", "embedding_bag"): (_r("layout", "exact", "mode=max selects values; sum/mean resolved to round"),),
    # pooling: max pools select (indices tie-sensitive), avg pools round (resolve_cls)
    ("torch", "max_pool1d"): (_r("layout", "exact", W_TIE, tie_outs=(1,)), _r("batch", "exact", W_TIE, tie_outs=(1,))),
    ("torch", "max_pool2d"): (_r("layout", "exact", W_TIE, tie_outs=(1,)), _r("batch", "exact", W_TIE, tie_outs=(1,))),
    ("torch", "max_pool3d"): (_r("layout", "exact", W_TIE, tie_outs=(1,)), _r("batch", "exact", W_TIE, tie_outs=(1,))),
    ("torch", "adaptive_max_pool1d"): (_r("layout", "exact", W_TIE, tie_outs=(1,)), _r("batch", "exact", W_TIE, tie_outs=(1,))),
    ("torch", "adaptive_max_pool2d"): (_r("layout", "exact", W_TIE, tie_outs=(1,)), _r("batch", "exact", W_TIE, tie_outs=(1,))),
    ("torch", "adaptive_max_pool3d"): (_r("layout", "exact", W_TIE, tie_outs=(1,)), _r("batch", "exact", W_TIE, tie_outs=(1,))),
    # mlx shape ops
    ("mlx", "kron"): (_r("layout", "exact", "one rounded multiply per element, same instruction"), _r("widen", "exact", W_WIDEN)),
    ("mlx", "outer"): (_r("layout", "exact", "one rounded multiply per element, same instruction"), _r("widen", "exact", W_WIDEN)),
    ("torch", "triu_indices"): (),       # no tensor input
    ("torch", "sort_dt"): (_r("layout", "exact", W_TIE, tie_outs=(1,)), _r("batch", "exact", W_TIE, tie_outs=(1,)),
                           _r("widen", "exact", W_TIE + "; " + W_WIDEN, tie_outs=(1,))),
    ("torch", "topk_dt"): (_r("layout", "exact", W_TIE, tie_outs=(1,)), _r("batch", "exact", W_TIE, tie_outs=(1,)),
                           _r("widen", "exact", W_TIE, tie_outs=(1,))),
    ("torch", "t_gcd"): (_r("layout", "exact", W_INT + "; " + W_ELEM),),
    ("torch", "t_lcm"): (_r("layout", "exact", W_INT + "; " + W_ELEM),),   # overflow wraps per width: no widen
    ("torch", "avg_pool1d"): (_r("layout", "intify", "power-of-two window average of small integers with sum < 2^p is exact (intify)"),
                              _r("batch", "intify", "power-of-two window average of small integers with sum < 2^p is exact (intify)")),
    ("torch", "avg_pool2d"): (_r("layout", "intify", "power-of-two window average of small integers with sum < 2^p is exact (intify)"),
                              _r("batch", "intify", "power-of-two window average of small integers with sum < 2^p is exact (intify)")),
    ("torch", "avg_pool3d"): (_r("layout", "intify", "power-of-two window average of small integers with sum < 2^p is exact (intify)"),
                              _r("batch", "intify", "power-of-two window average of small integers with sum < 2^p is exact (intify)")),
    ("torch", "index_add_"): (_r("layout", "intify", W_ATOMIC + "; " + W_SUM),),
}


def relations_for(spec: OpSpec) -> tuple:
    for key in ((spec.lib, spec.name), ("*", spec.name)):
        if key in OP_RELS:
            return OP_RELS[key]
    return FAMILY_RELS.get(spec.family, ())


def annotate(reg: dict) -> dict:
    """Fill OpSpec.metamorphic (the relations that hold) for every spec of the registry."""
    for spec in reg.values():
        if not spec.metamorphic:
            spec.metamorphic = relations_for(spec)
    return reg


# ----------------------------------------------------------------------------- data helpers

def _is_float(d):
    return d in D.FLOATS


def _logical(case: Case) -> dict:
    return {n: np.asarray(case.logical(n), order="C") for n in case.inputs}


def _store(a: np.ndarray, d: str) -> np.ndarray:
    """Host storage array of dtype d holding the values of a (values representable in d)."""
    if d == "bfloat16":
        return np.asarray(a, dtype=np.float32, order="C")
    if d == "bool":
        return np.asarray(a, dtype=np.bool_, order="C")
    return np.asarray(a, order="C").astype(D.storage_np(d))


def _with_inputs(case: Case, ins: dict, views=None, dtypes=None, tag="") -> Case:
    return replace(case, inputs=ins, views=dict(views or {}), dtypes=dict(case.dtypes if dtypes is None else dtypes),
                   params=dict(case.params), tag=case.tag + tag)


def _nonfinite(case: Case) -> bool:
    for n in case.inputs:
        if _is_float(case.dt(n)) or case.dt(n) == "complex64":
            a = case.logical(n)
            if a.size and not np.all(np.isfinite(a)):
                return True
    return False


def _has_ties(case: Case) -> bool:
    """Duplicate values in the data input (x, or the first float/int input): tie-breaking matters."""
    names = [n for n in ("x", "a", "w") if n in case.inputs] or list(case.inputs)
    a = np.asarray(case.logical(names[0])).reshape(-1)
    if a.size < 2:
        return False
    if a.dtype.kind == "f":
        a64 = a.astype(np.float64)
        if np.isnan(a64).sum() > 1:
            return True
        a64 = a64[~np.isnan(a64)]
        return np.unique(a64).size < a64.size
    return np.unique(a).size < a.size


def _sanitize(spec: OpSpec, case: Case, rng, cls: str, drop_specials: bool) -> Case:
    """Inputs for which the relation is exact by the op's semantics (see module docstring)."""
    lg = _logical(case)
    out = {}
    for n, a in lg.items():
        d = case.dt(n)
        a = np.array(a, copy=True)
        if _is_float(d):
            a64 = a.astype(np.float64)
            if cls == "exact" and d in ("float32", "bfloat16"):
                sub = (np.abs(a64) < D.min_normal(d)) & (a64 != 0)
                a64[sub] = 0.0
            if drop_specials:
                bad = ~np.isfinite(a64)
                if bad.any():
                    a64[bad] = rng.integers(-3, 4, int(bad.sum())).astype(np.float64)
            a = D.round_to(a64, d)
        elif d == "complex64":
            re = a.real.astype(np.float64, copy=True)
            im = a.imag.astype(np.float64, copy=True)
            for comp in (re, im):
                if cls == "exact":
                    sub = (np.abs(comp) < D.min_normal("float32")) & (comp != 0)
                    comp[sub] = 0.0
                if drop_specials:
                    bad = ~np.isfinite(comp)
                    if bad.any():
                        comp[bad] = rng.integers(-3, 4, int(bad.sum())).astype(np.float64)
            c = np.empty(a.shape, dtype=np.complex64)
            c.real = D.round_to(re, "float32")
            c.imag = D.round_to(im, "float32")
            a = c
        out[n] = a
    nm = spec.name
    # integer division: divisor 0 and INT_MIN / -1 are undefined behaviour in the kernels
    if nm in ("int_floor_divide", "int_remainder") or (spec.family in ("binary", "special") and
                                                       nm in ("floor_divide", "remainder", "fmod")):
        if "y" in out and out["y"].dtype.kind in "iu":
            y = out["y"]
            y[y == 0] = 1
            if y.dtype.kind == "i":
                y[y == -1] = 1          # INT_MIN / -1 overflows
    if nm in ("left_shift", "right_shift", "lshift", "rshift") and "y" in out and out["y"].dtype.kind in "iu":
        bits = np.dtype(out["x"].dtype).itemsize * 8 if "x" in out else 8
        y = out["y"].astype(np.int64)
        out["y"] = (np.abs(y) % bits).astype(out["y"].dtype)
    if spec.family == "cast" or nm == "u_cast":
        dst = case.params.get("dst") or case.params.get("to")
        x = out.get("x")
        if x is not None and dst in D.INTS and x.dtype.kind == "f":
            info = np.iinfo(np.dtype(dst))
            x64 = np.nan_to_num(x.astype(np.float64), nan=0.0, posinf=0.0, neginf=0.0)
            x64 = np.where((x64 > info.min - 1) & (x64 < info.max + 1), x64, 0.0)
            if dst in D.UINTS:
                x64 = np.where(x64 > -1, x64, 0.0)
            out["x"] = D.round_to(x64, case.dt("x"))
    return _with_inputs(case, out, views={}, tag="+san")


def _pow2_mean_divisor(spec: OpSpec, case: Case, dtype: str) -> int | None:
    """For `mean` and `avg_pool*`, return the exact divisor N iff every output divides by the
    same positive power of two with `1 / N` normal in `dtype`; else None."""
    nm = spec.name
    if nm == "mean":
        x = case.logical("x")
        ax = case.params.get("axis")
        if ax is None:
            axes = tuple(range(x.ndim))
        elif isinstance(ax, int):
            axes = (ax,)
        else:
            axes = tuple(ax)
        n = 1
        for a in axes:
            n *= int(x.shape[a])
    elif nm in ("avg_pool1d", "avg_pool2d", "avg_pool3d"):
        if case.params.get("ceil", False):
            return None
        div = case.params.get("div")
        if div is not None:
            n = int(div)
        else:
            pad = case.params.get("pad") or ()
            if not case.params.get("cip", True) and any(int(p) != 0 for p in pad):
                return None
            n = 1
            for kv in case.params.get("k") or ():
                n *= int(kv)
    else:
        return None
    if n <= 0 or (n & (n - 1)) != 0:
        return None
    if (1.0 / n) < float(D.min_normal(dtype)):
        return None
    return n


def intify(spec: OpSpec, case: Case, rng):
    """Replace float data by small integers so that every partial sum is exact. Returns
    (case, exact: bool)."""
    fl = [n for n in case.inputs if _is_float(case.dt(n))]
    if not fl:
        return case, True
    if spec.name == "scatter_reduce" and case.params.get("reduce") != "sum":
        return case, False
    d = case.dt(fl[0])
    p = D._P.get(d, 24)
    mean_div = 1
    if spec.name in ("mean", "avg_pool1d", "avg_pool2d", "avg_pool3d"):
        div = _pow2_mean_divisor(spec, case, d)
        if div is None:
            return case, False
        mean_div = div
    # alpha / beta (powers of two): a kernel may accumulate a@b unscaled, scale each term, or
    # start from beta*c, so the bound takes each scale as at least 1 and the partial sums lie on
    # the grid of the smallest scale: exact while below 2^p times that grid
    p_ab, grid = dict(case.params), 1.0
    for k in ("alpha", "beta"):
        if k in p_ab:
            v = float(p_ab[k])
            if v != 0 and (not math.isfinite(v) or 2.0 ** round(math.log2(abs(v))) != abs(v)):
                return case, False
            p_ab[k] = max(abs(v), 1.0) if v else 0.0
            grid = min(grid, abs(v) or 1.0)
    lg = _logical(case)
    for R in (8, 4, 2, 1):
        ins = dict(lg)
        for n in fl:
            ins[n] = D.round_to(rng.integers(-R, R + 1, lg[n].shape).astype(np.float64), case.dt(n))
        c = _with_inputs(case, ins, views={}, tag=f"+int{R}")
        try:
            xa = {n: np.abs(np.asarray(ins[n], dtype=np.float64)) if _is_float(case.dt(n)) else
                  np.asarray(ins[n]) for n in ins}
            with np.errstate(all="ignore"):
                bnd = spec.ref(xa, p_ab, replace(c, params=p_ab))
            mx_ = max([float(np.max(np.abs(np.asarray(b, dtype=np.float64)))) if np.asarray(b).size else 0.0
                       for b in bnd] + [0.0])
        except Exception:
            return c, False
        if mx_ * mean_div < 2.0 ** p * grid:
            return c, True
    return c, False


def resolve_cls(spec: OpSpec, rel: MetaRel, case: Case) -> str | None:
    """Exactness class of `rel` for this case: exact | round | None (relation does not apply)."""
    cls = rel.cls
    nm = spec.name
    if nm in ("scatter_reduce",) and case.params.get("reduce") in ("amax", "amin"):
        return "exact"
    if nm == "embedding_bag" and case.params.get("mode") != "max":
        return "round"
    if nm == "instance_norm" and case.params.get("stats"):
        return None                      # running stats are updated in place (inputs)
    if cls in ("int", "intify"):
        data = [n for n in case.inputs if n not in INDEX_NAMES] or list(case.inputs)
        if all(case.dt(n) in D.INTS or case.dt(n) == "bool" for n in data):
            return "exact"
        return None if cls == "int" else "intify"
    return cls


# ----------------------------------------------------------------------------- layouts

def _filler(rng, shape, d, nan_ok):
    n = int(math.prod(shape))
    if d == "bool":
        return rng.random(n).reshape(shape) < 0.5
    if d in D.INTS:
        info = np.iinfo(np.dtype(d))
        return rng.integers(max(info.min, -(1 << 30)), min(info.max, 1 << 30), n, endpoint=True).astype(np.dtype(d)).reshape(shape)
    if nan_ok:
        return D.round_to(np.full(n, np.nan), d).reshape(shape)
    return D.round_to(rng.standard_normal(n) * 1e3, d).reshape(shape)


def layout_kinds(lib: str, nd: int) -> list:
    ks = []
    if nd >= 2:
        ks += ["transpose", "colmajor"]
        if lib == "torch" and nd in (3, 4, 5):
            ks.append("channels_last")
    if nd >= 1:
        ks += ["offset", "stride", "padded_rows", "broadcast"]
        if lib == "mlx":
            ks.append("flip2")
    return ks


def relayout(rng, a: np.ndarray, d: str, lib: str, kind: str, nan_fill: bool):
    """(base, ops) with np_view(base, ops) == a (same values), using view kind `kind`.
    Returns None if the kind does not apply. 'broadcast' is handled by `broadcastify`."""
    a = np.ascontiguousarray(a)
    nd = a.ndim
    if a.size == 0 or nd == 0:
        return None
    cur = a
    if kind in ("transpose", "colmajor", "channels_last"):
        if nd < 2 or (kind == "channels_last" and nd not in (3, 4, 5)):
            return None
        if kind == "colmajor":
            p = list(range(nd))[::-1]
        elif kind == "channels_last":
            p = [0, nd - 1] + list(range(1, nd - 1))         # NHWC storage viewed as NCHW
        else:
            p = list(rng.permutation(nd))
            if p == list(range(nd)):
                p[-1], p[-2] = p[-2], p[-1]
        q = [int(v) for v in np.argsort(p)]
        base = np.ascontiguousarray(cur.transpose(q))       # base.transpose(p) == cur
        return base, [("transpose", [int(v) for v in p])]
    if kind == "flip2":
        if lib != "mlx":
            return None
        ax = int(rng.integers(nd))
        return np.ascontiguousarray(np.flip(cur, ax)), [("flip", ax)]
    if kind in ("offset", "stride", "padded_rows"):
        sl = [[None, None, None] for _ in range(nd)]
        shape = list(cur.shape)
        bshape = list(shape)
        if kind == "padded_rows":
            axes = [nd - 1]
            starts, steps = [0], [1]
        elif kind == "offset":
            axes = [int(rng.integers(nd))]
            starts, steps = [int(rng.choice([1, 2, 3, 7]))], [1]
        else:
            axes = list({int(rng.integers(nd)) for _ in range(int(rng.integers(1, 3)))})
            starts = [int(rng.choice([0, 1])) for _ in axes]
            steps = [int(rng.choice([2, 3])) for _ in axes]
        for ax, st, sp in zip(axes, starts, steps):
            n = shape[ax]
            extra = int(rng.choice([1, 2, 3, 5, 16])) if kind != "stride" else int(rng.choice([0, 1]))
            bshape[ax] = st + (n - 1) * sp + 1 + extra
            sl[ax] = [st, st + (n - 1) * sp + 1, sp]
        if math.prod(bshape) > MAX_ELEMS:
            return None
        base = _filler(rng, bshape, d, nan_fill)
        base[tuple(slice(*s) for s in sl)] = cur
        return base, [("slice", sl)]
    return None


def broadcastify(rng, a: np.ndarray):
    """(values, base, ops): values constant along some axes, base the collapsed array, ops a
    broadcast view of base giving values. None if no axis has size > 1."""
    nd = a.ndim
    cand = [i for i in range(nd) if a.shape[i] > 1]
    if not cand:
        return None
    axes = [i for i in cand if rng.random() < 0.5] or [int(rng.choice(cand))]
    base = a
    for ax in axes:
        base = np.take(base, [0], axis=ax)
    base = np.ascontiguousarray(base)
    vals = np.ascontiguousarray(np.broadcast_to(base, a.shape))
    return vals, base, [("broadcast", list(a.shape))]


# ----------------------------------------------------------------------------- relation cases

@dataclass
class Variant:
    label: str
    spec: OpSpec
    case: Case


@dataclass
class Compare:
    a: tuple                      # (variant index, output index, selection [(axis, start, stop)])
    b: tuple
    fits: str | None = None    # 'a': compare only where b lies in the range of a's dtype
    sort_axis: int | None = None


@dataclass
class MetaCase:
    relation: str
    kind: str
    spec: OpSpec
    cls: str                      # exact | round
    rel: MetaRel
    variants: list
    compares: list = field(default_factory=list)   # filled once output counts are known
    note: str = ""
    skip_outs: tuple = ()         # outputs excluded from the comparison (tie-sensitive)
    sort_outs: tuple = ()
    sort_axis: int | None = None

    def describe(self) -> str:
        return f"[{self.relation}:{self.kind}/{self.cls}] " + " | ".join(
            f"{v.label}: {v.case.describe()[:300]}" for v in self.variants)


def _op_axis(case: Case):
    for k in ("axis", "dim"):
        if k in case.params:
            return case.params[k]
    return None


def _tie_policy(spec, rel, case, mc: MetaCase):
    if rel.tie_outs and _has_ties(case):
        stable = bool(case.params.get("stable")) or spec.name in ("u_sort",)
        if not (stable or spec.tie_documented):
            mc.skip_outs = tuple(rel.tie_outs)
    if rel.sort_outs:
        mc.sort_outs = tuple(rel.sort_outs)
        ax = _op_axis(case)
        mc.sort_axis = -1 if ax is None else int(ax)


def build_layout(spec: OpSpec, case: Case, rel: MetaRel, rng) -> MetaCase | None:
    cls = resolve_cls(spec, rel, case)
    if cls is None:
        return None
    drop = rng.random() < 0.7
    base = _sanitize(spec, case, rng, cls, drop)
    if cls == "intify":
        base, ok = intify(spec, base, rng)
        cls = "exact" if ok else "round"
    lg = _logical(base)
    names = [n for n in lg if lg[n].size > 0 and lg[n].ndim > 0]
    if not names:
        return None
    nan_free = not _nonfinite(base)
    # pick a layout per input; at least one non-trivial
    picks = {}
    for n in names:
        if rng.random() < 0.6:
            ks = layout_kinds(spec.lib, lg[n].ndim)
            if ks:
                picks[n] = str(rng.choice(ks))
    if not picks:
        n = names[int(rng.integers(len(names)))]
        ks = layout_kinds(spec.lib, lg[n].ndim)
        if not ks:
            return None
        picks[n] = str(rng.choice(ks))
    # broadcast changes the values: apply it to the base first (float / data inputs only)
    bcast_ok = spec.family in ("int", "uint", "unary_exact", "unary", "binary", "special", "cast", "shape")
    ins_b, views_b = {}, {}
    base_vals = dict(lg)
    for n, k in list(picks.items()):
        if k == "broadcast" and spec.family == "inplace" and n == "x":
            picks[n] = "padded_rows"      # an in-place target must not alias itself
        if picks[n] == "broadcast":
            d = base.dt(n)
            if n in INDEX_NAMES or not (_is_float(d) or bcast_ok):
                picks[n] = "offset"
                continue
            r = broadcastify(rng, lg[n])
            if r is None:
                picks[n] = "offset"
                continue
            base_vals[n], ins_b[n], views_b[n] = r
    base = _with_inputs(base, {n: _store(base_vals[n], base.dt(n)) for n in base_vals}, views={})
    for n, k in picks.items():
        if k == "broadcast":
            continue
        r = relayout(rng, base_vals[n], base.dt(n), spec.lib, k, nan_fill=nan_free and _is_float(base.dt(n)))
        if r is None:
            continue
        ins_b[n] = _store(r[0], base.dt(n))
        views_b[n] = r[1]
    if not views_b:
        return None
    vins = {n: ins_b.get(n, base.inputs[n]) for n in base.inputs}
    var = _with_inputs(base, vins, views=views_b, tag="+layout")
    for n in views_b:  # the view must give the same logical values
        if not _same_values(var.logical(n), base.logical(n)):
            raise AssertionError(f"layout construction broke {n}: {views_b[n]}")
    kind = ",".join(f"{n}:{picks[n]}" for n in sorted(views_b))
    mc = MetaCase("layout", kind, spec, cls, rel, [Variant("contiguous", spec, base), Variant("view", spec, var)])
    _tie_policy(spec, rel, base, mc)
    return mc


def _same_values(a, b) -> bool:
    a, b = np.asarray(a), np.asarray(b)
    if a.shape != b.shape:
        return False
    if a.dtype.kind == "c" or b.dtype.kind == "c":     # complex: NaN == NaN per component
        return _same_values(a.real, b.real) and _same_values(np.imag(a), np.imag(b))
    if a.dtype.kind == "f":
        return bool(np.all((a == b) | (np.isnan(a) & np.isnan(b))))
    return bool(np.all(a == b))


# ---- batch axes

def _bshape_axis(shape, out_nd, oax):
    """Axis of an input that is right-aligned-broadcast to an output of out_nd dims, for output
    axis oax (non-negative): its index if the input has that dim with size > 1, None if it is
    absent or 1 (broadcast)."""
    i = len(shape) - (out_nd - oax)
    if i < 0 or shape[i] == 1:
        return None
    return i


def batch_options(spec: OpSpec, case: Case) -> list:
    """[(in_axes {name: axis or None}, out_axis (signed index into every output), size B)]."""
    nm, fam, lib = spec.name, spec.family, spec.lib
    p = case.params
    sh = {n: case.logical(n).shape for n in case.inputs}
    opts = []

    def add(ins, oax):
        sizes = {sh[n][a] for n, a in ins.items() if a is not None}
        if len(sizes) == 1:
            B = sizes.pop()
            if B >= 1:
                opts.append((ins, oax, B))

    if fam in ("reduce", "stats", "order") or nm in ("u_sum", "u_prod", "u_any", "u_all", "u_count_nonzero"):
        if "x" not in sh or nm == "median" and lib == "torch":
            return []
        nd = len(sh["x"])
        ax = _op_axis(case)
        if ax is None or nd == 0:
            return []
        axes = [a % nd for a in (ax if isinstance(ax, (list, tuple)) else [ax])]
        keep = bool(p.get("keepdims", p.get("keepdim", p.get("kd", False))))
        for b in range(nd):
            if b in axes:
                continue
            ob = b if keep else b - sum(1 for a in axes if a < b)
            add({"x": b}, ob)
        return opts
    if fam in ("scan", "softmax", "sort") and "x" in sh:
        nd = len(sh["x"])
        ax = _op_axis(case)
        if ax is None or nd == 0:
            return []
        axes = [a % nd for a in (ax if isinstance(ax, (list, tuple)) else [ax])]
        for b in range(nd):
            if b not in axes:
                add({"x": b}, b)
        return opts
    if fam in ("norm", "norm_w") and "x" in sh:
        nd = len(sh["x"])
        for b in range(nd - 1):
            add({"x": b, **{n: None for n in sh if n != "x"}}, b)
        return opts
    if fam == "matmul":
        a, b = sh.get("a"), sh.get("b")
        if a is None or b is None or len(a) < 2 or len(b) < 2:
            return []
        out_nd = max(len(a), len(b))
        rest = {n: None for n in sh if n not in ("a", "b", "c")}
        c = sh.get("c")

        def cax(oax):
            return _bshape_axis(c, out_nd, oax) if c is not None else None
        add({"a": len(a) - 2, "b": None, **({"c": cax(out_nd - 2)} if c is not None else {}), **rest}, -2)
        add({"a": None, "b": len(b) - 1, **({"c": cax(out_nd - 1)} if c is not None else {}), **rest}, -1)
        for oax in range(out_nd - 2):
            ia = len(a) - (out_nd - oax)
            ib = len(b) - (out_nd - oax)
            ins = {"a": ia if ia >= 0 and a[ia] > 1 else None, "b": ib if ib >= 0 and b[ib] > 1 else None, **rest}
            if c is not None:
                ins["c"] = cax(oax)
            if any(v is not None for v in ins.values()):
                add(ins, oax)
        return opts
    if fam in ("conv", "conv_t", "pool", "upsample", "grid_sample") or nm in ("group_norm", "layer_norm") or \
            (nm == "instance_norm" and not p.get("stats")):
        if "x" not in sh or len(sh["x"]) < 2:
            return []
        ins = {n: None for n in sh}
        ins["x"] = 0
        if "g" in sh:
            ins["g"] = 0
        add(ins, 0)
        return opts
    if fam in ("sdpa", "sdpa_ext", "attention") and nm != "mha":
        q, k = sh.get("q"), sh.get("k")
        if q is None or k is None or len(q) != 4:
            return []
        m = sh.get("m")
        mask_kind = p.get("mask")
        for ax in (0, 1, 2):
            if ax == 1 and (k[1] != q[1]):
                continue          # grouped-query attention: heads do not map 1:1
            if ax == 2 and (mask_kind == "causal" or p.get("window", -1) not in (-1, None)):
                continue          # causal / sliding-window masks are aligned to the query position
            ins = {n: None for n in sh}
            ins["q"] = ax
            if ax < 2:
                ins["k"], ins["v"] = ax, ax
            if "sk" in sh and ax == 1:
                ins["sk"] = 0
            if m is not None and mask_kind not in ("none", "causal", None):
                mi = _bshape_axis(m, 4, ax)
                if mi is not None and m[mi] != q[ax]:
                    continue
                ins["m"] = mi
            elif "m" in sh:
                ins["m"] = None
            add(ins, ax)
        return opts
    if nm in ("take_along_axis", "gather", "u_gather"):
        x, i = sh.get("x"), sh.get("i")
        ax = _op_axis(case)
        if x is None or i is None or ax is None or len(x) != len(i):
            return []
        nd = len(x)
        for b in range(nd):
            if b == ax % nd:
                continue
            if x[b] == i[b]:
                add({"x": b, "i": b}, b)
            elif i[b] == 1 and nm == "take_along_axis":
                add({"x": b, "i": None}, b)
        return opts
    if nm in ("index_select", "take") and lib in ("torch", "mlx") and "i" in sh and "x" in sh:
        ax = _op_axis(case)
        if ax is None:
            return []
        nd = len(sh["x"])
        ax = ax % nd
        ni = len(sh["i"]) if nm == "take" else 1
        for b in range(nd):
            if b != ax:
                add({"x": b, "i": None}, b if b < ax else b + ni - 1)
        return opts
    if nm == "embedding" and len(sh.get("i", ())) >= 1:
        add({"i": 0, "w": None}, 0)
        return opts
    if nm == "searchsorted_batched":
        add({"s": 0, "v": 0}, 0)
        return opts
    return []


def _take(a, ax, s, e):
    idx = [slice(None)] * a.ndim
    idx[ax] = slice(s, e)
    return np.ascontiguousarray(a[tuple(idx)])


def build_batch(spec: OpSpec, case: Case, rel: MetaRel, rng) -> MetaCase | None:
    cls = resolve_cls(spec, rel, case)
    if cls is None:
        return None
    base = _sanitize(spec, case, rng, cls if cls != "intify" else "exact", rng.random() < 0.7)
    if cls == "intify":
        base, ok = intify(spec, base, rng)
        cls = "exact" if ok else "round"
    opts = batch_options(spec, base)
    if not opts:
        return None
    ins_ax, oax, B = opts[int(rng.integers(len(opts)))]
    lg = _logical(base)
    mode = "slice" if (B >= 2 and rng.random() < 0.6) else "dup"
    if mode == "slice":
        if rng.random() < 0.5:
            s = int(rng.integers(B))
            e = s + 1
        else:
            s = int(rng.integers(B - 1))
            e = int(rng.integers(s + 1, B + 1))
            if (s, e) == (0, B):
                e = B - 1
        big = base
        small_in = {n: (_store(_take(lg[n], a, s, e), base.dt(n)) if a is not None else base.inputs[n])
                    for n, a in ((n, ins_ax.get(n)) for n in lg)}
        small = _with_inputs(base, small_in, views={}, tag=f"+b[{s}:{e}]")
        sel = (oax, s, e)
    else:
        if any(lg[n].size * 2 > MAX_ELEMS for n, a in ins_ax.items() if a is not None):
            return None
        perm = rng.permutation(B)
        big_in = {}
        for n in lg:
            a = ins_ax.get(n)
            if a is None:
                big_in[n] = base.inputs[n]
            else:
                extra = np.take(lg[n], perm, axis=a)
                big_in[n] = _store(np.concatenate([lg[n], extra], axis=a), base.dt(n))
        big = _with_inputs(base, big_in, views={}, tag="+dup")
        small = base
        sel = (oax, 0, B)
    for n, a in ins_ax.items():   # unbatched inputs must not depend on the batch size
        if a is None and n in lg and n in big.inputs and big.logical(n).shape != small.logical(n).shape:
            return None
    mc = MetaCase("batch", f"{mode}:{'/'.join(f'{n}@{a}' for n, a in sorted(ins_ax.items()) if a is not None)}->out@{oax}",
                  spec, cls, rel, [Variant("big", spec, big), Variant("small", spec, small)])
    mc.note = json.dumps({"sel": sel})
    _tie_policy(spec, rel, base, mc)
    return mc


def build_widen(spec: OpSpec, case: Case, rel: MetaRel, rng) -> MetaCase | None:
    narrow = [n for n in case.inputs if case.dt(n) in WIDE and n not in INDEX_NAMES]
    if not narrow:
        return None
    base = _sanitize(spec, case, rng, "exact", True)
    lg = _logical(base)
    dts = dict(base.dtypes)
    ins = dict(base.inputs)
    for n in narrow:
        w = WIDE[base.dt(n)]
        dts[n] = w
        ins[n] = lg[n].astype(np.dtype(w))
    wd = base.dtype
    if wd in WIDE and any(base.dt(n) == wd for n in narrow):
        wd = WIDE[wd]
    for n in base.inputs:       # inputs that inherited the primary dtype keep their own
        if n not in dts:
            dts[n] = base.dt(n)
    wide = replace(base, inputs=ins, dtypes=dts, dtype=wd, views={}, params=dict(base.params), tag=base.tag + "+wide")
    kind = ",".join(f"{n}:{base.dt(n)}->{dts[n]}" for n in narrow)
    mc = MetaCase("widen", kind, spec, "exact", rel, [Variant("narrow", spec, base), Variant("wide", spec, wide)])
    _tie_policy(spec, rel, base, mc)
    return mc


BUILDERS = {"layout": build_layout, "batch": build_batch, "widen": build_widen}


def make_compares(mc: MetaCase, nouts: list) -> list:
    """Default comparisons: output o of variant 0 vs output o of variant 1 (with selections)."""
    if mc.compares:
        return mc.compares
    out = []
    n = min(nouts)
    sel = json.loads(mc.note).get("sel") if mc.relation == "batch" else None
    for o in range(n):
        if o in mc.skip_outs:
            continue
        sa = [list(sel)] if sel else []
        sa_axis = mc.sort_axis if o in mc.sort_outs else None
        out.append(Compare((0, o, sa), (1, o, []), fits="a" if mc.relation == "widen" else None, sort_axis=sa_axis))
    return out


# ----------------------------------------------------------------------------- identities

def _id_gen(lib, name, dtypes):
    def g(ctx: G.Ctx) -> Case:
        d = ctx.choice(dtypes)
        nd = int(ctx.choice([1, 2, 2, 3, 4]))
        shape = ctx.shape(nd, pool=G.MED, cap=1 << 20)
        params = {}
        ins, views, dts = {}, {}, {}
        if name in ("concat_split",):
            ax = int(ctx.rng.integers(nd))
            sb = list(shape)
            sb[ax] = int(ctx.choice(G.MED))
            params["ax"] = ax
            for n, s in (("a", shape), ("b", tuple(sb))):
                ins[n], views[n] = G.make_input(ctx, s, d)
            return Case(f"id_{name}", lib, d, ins, {}, views, params)
        ins["x"], views["x"] = G.make_input(ctx, shape, d)
        if name in ("mul_one", "add_zero"):
            params["scalar"] = bool(ctx.coin(0.3))
            bshape, ops = G.layout_for(ctx, shape)
            ins["o"] = np.full(bshape, 1 if name == "mul_one" else 0, dtype=D.storage_np(d) if d != "bfloat16" else np.float32)
            views["o"] = ops
        elif name == "transpose2":
            perm = [int(v) for v in ctx.rng.permutation(nd)]
            params["p"] = perm
            params["q"] = [int(v) for v in np.argsort(perm)]
        elif name in ("take_arange", "scatter_gather"):
            ax = int(ctx.rng.integers(nd))
            params["ax"] = ax
            n = shape[ax]
            itype = "int64" if lib == "torch" else ctx.choice(["uint32", "int32", "int64"])
            if name == "take_arange":
                ins["i1"] = np.arange(n).astype(np.dtype(itype))
                ia = np.broadcast_to(np.arange(n).reshape([-1 if k == ax else 1 for k in range(nd)]), shape)
                ins["ia"] = np.ascontiguousarray(ia).astype(np.dtype(itype))
            else:
                keys = ctx.rng.random(shape)
                ins["ia"] = np.argsort(keys, axis=ax).astype(np.dtype(itype))
                ins["i1"] = ctx.rng.permutation(n).astype(np.dtype(itype))
            dts["i1"] = dts["ia"] = itype
        return Case(f"id_{name}", lib, d, ins, dts, views, params)
    return g


_ID_CODE = {
    "mlx": {
        "mul_one": "(x * 1 if p['scalar'] else mx.multiply(x, o), x)",
        "add_zero": "(x + 0 if p['scalar'] else mx.add(x, o), x)",
        "neg_neg": "(mx.negative(mx.negative(x)), x)",
        "transpose2": "(mx.contiguous(mx.transpose(mx.contiguous(mx.transpose(x, p['p'])), p['q'])), x)",
        "concat_split": "tuple(mx.split(mx.concatenate([a, b], axis=p['ax']), [a.shape[p['ax']]], axis=p['ax'])) + (a, b)",
        "take_arange": "(mx.take(x, i1, axis=p['ax']), mx.take_along_axis(x, ia, axis=p['ax']), x)",
        "scatter_gather": "(mx.take_along_axis(mx.put_along_axis(mx.zeros_like(x), ia, x, axis=p['ax']), ia, axis=p['ax']), x)",
    },
    "torch": {
        "mul_one": "(x * 1 if p['scalar'] else torch.mul(x, o), x.clone())",
        "add_zero": "(x + 0 if p['scalar'] else torch.add(x, o), x.clone())",
        "neg_neg": "(torch.neg(torch.neg(x)), x.clone())",
        "transpose2": "(x.permute(*p['p']).contiguous().permute(*p['q']).contiguous(), x.clone())",
        "concat_split": "tuple(t.contiguous() for t in torch.split(torch.cat([a, b], p['ax']), [a.shape[p['ax']], b.shape[p['ax']]], p['ax'])) + (a.clone(), b.clone())",
        "take_arange": "(torch.index_select(x, p['ax'], i1), torch.gather(x, p['ax'], ia), x.clone())",
        "scatter_gather": "(torch.gather(torch.zeros_like(x).scatter(p['ax'], ia, x), p['ax'], ia), torch.index_select(torch.zeros_like(x).index_copy(p['ax'], i1, x), p['ax'], i1), x.clone())",
    },
}
# (output pairs that must be equal, why the identity is exact)
_ID_PAIRS = {
    "mul_one": ([(0, 1)], "x*1 == x exactly for every float (NaN compared as NaN) and int; subnormals sanitised (FTZ)"),
    "add_zero": ([(0, 1)], "x+0 == x exactly except x = -0 (sanitised to +0); subnormals sanitised (FTZ)"),
    "neg_neg": ([(0, 1)], "negation is exact (sign flip), twice is the identity"),
    "transpose2": ([(0, 1)], "two transposed contiguous copies only move values"),
    "concat_split": ([(0, 2), (1, 3)], "concatenate then split at the same boundary only moves values"),
    "take_arange": ([(0, 2), (1, 2)], "gathering with arange along an axis is the identity"),
    "scatter_gather": ([(0, 2), (1, 2)], "scatter of a permutation (unique indices) then gather with the same "
                                         "indices is the identity"),
}
_ID_PAIRS_MLX = {"scatter_gather": ([(0, 1)], _ID_PAIRS["scatter_gather"][1])}


def _pairs(lib, name):
    return (_ID_PAIRS_MLX.get(name) if lib == "mlx" else None) or _ID_PAIRS[name]
_ID_DTYPES = {
    "mul_one": ("float32", "float16", "bfloat16", "int8", "int16", "int32", "int64", "uint8"),
    "add_zero": ("float32", "float16", "bfloat16", "int8", "int16", "int32", "int64", "uint8"),
    "neg_neg": ("float32", "float16", "bfloat16", "int8", "int16", "int32", "int64"),
    "transpose2": ("float32", "float16", "bfloat16", "int8", "int32", "int64", "uint8", "bool"),
    "concat_split": ("float32", "float16", "bfloat16", "int8", "int32", "int64", "uint8", "bool"),
    "take_arange": ("float32", "float16", "bfloat16", "int8", "int32", "int64", "uint8", "bool"),
    "scatter_gather": ("float32", "float16", "bfloat16", "int8", "int32", "int64", "uint8"),
}
_ID_SPECS = {}


def _id_ref(lib, name):
    def ref(x, p, case):
        if name == "concat_split":
            return [x["a"], x["b"], x["a"], x["b"]]
        k = max(max(i, j) for i, j in _pairs(lib, name)[0]) + 1
        return [x["x"]] * k
    return ref


def identity_specs(lib: str) -> list:
    if lib not in _ID_SPECS:
        out = []
        for name, code in _ID_CODE[lib].items():
            dts = _ID_DTYPES[name]
            if lib == "mlx":
                dts = tuple(d for d in dts) + (("uint32",) if name not in ("neg_neg",) else ())
            s = OpSpec(f"id_{name}", lib, "identity", _id_gen(lib, name, dts), mkcall(lib, code), _id_ref(lib, name),
                       exact_check(), code=code, dtypes=dts, weight=1.0, category="incorrect algorithm")
            s.metamorphic = (MetaRel("identity", "exact", _pairs(lib, name)[1]),)
            out.append(s)
        _ID_SPECS[lib] = out
    return _ID_SPECS[lib]


def build_identity(spec: OpSpec, case: Case, rel: MetaRel, rng) -> MetaCase | None:
    name = spec.name[3:]
    c = case
    lg = _logical(case)
    ins = {}
    for n, a in lg.items():
        d = case.dt(n)
        a = np.array(a, copy=True)
        if _is_float(d):
            a64 = a.astype(np.float64)
            if d in ("float32", "bfloat16"):
                a64[(np.abs(a64) < D.min_normal(d)) & (a64 != 0)] = 0.0
            if name == "add_zero":
                a64[a64 == 0] = 0.0          # -0 + 0 = +0: the identity does not hold for -0
            if rng.random() < 0.7:
                bad = ~np.isfinite(a64)
                a64[bad] = 1.0
            a = D.round_to(a64, d)
        ins[n] = a
    # keep the generated layouts: re-embed the sanitised logical values into the same views
    ins_b, views = {}, {}
    for n in case.inputs:
        ops = case.views.get(n)
        if ops and not any(o[0] == "broadcast" for o in ops):
            base = np.array(case.inputs[n], copy=True)
            try:
                tgt = base
                for o in ops:
                    if o[0] == "transpose":
                        tgt = np.transpose(tgt, o[1])
                    elif o[0] == "slice":
                        tgt = tgt[tuple(slice(*s) for s in o[1])]
                    elif o[0] == "flip":
                        tgt = np.flip(tgt, o[1])
                    elif o[0] == "expand_dims":
                        tgt = np.expand_dims(tgt, o[1])
                tgt[...] = ins[n]
                ins_b[n], views[n] = base, ops
                continue
            except Exception:
                pass
        ins_b[n] = _store(ins[n], case.dt(n))
    c = _with_inputs(case, ins_b, views=views, tag="+id")
    mc = MetaCase("identity", name, spec, "exact", rel, [Variant("program", spec, c)])
    mc.compares = [Compare((0, i, []), (0, j, [])) for i, j in _pairs(spec.lib, name)[0]]
    return mc


BUILDERS["identity"] = build_identity


def _build_alias(spec: OpSpec, case: Case, rel: MetaRel, rng) -> MetaCase | None:
    from .aliasing import build_alias
    return build_alias(spec, case, rel, rng)


BUILDERS["alias"] = _build_alias


# ----------------------------------------------------------------------------- execution & comparison

def run_variants(mc: MetaCase, dev: str):
    """Returns (outputs per variant, errors per variant)."""
    outs, errs = [], []
    for v in mc.variants:
        try:
            o, _ = run_device(v.spec, v.case, dev, None)
            outs.append(o)
            errs.append(None)
        except Exception as e:  # noqa: BLE001
            outs.append(None)
            errs.append(f"{type(e).__name__}: {str(e)[:500]}")
    return outs, errs


def _select(a, sel):
    a = np.asarray(a)
    idx = [slice(None)] * a.ndim
    for ax, s, e in sel or []:
        if a.ndim == 0:
            return a
        idx[ax] = slice(s, e)
    return a[tuple(idx)]


def _flush_eq(a, b, dt):
    if dt in ("float32", "bfloat16"):
        mn = D.min_normal(dt)
        return (np.abs(a) < mn) & (np.abs(b) < mn)
    return np.zeros(np.broadcast_shapes(a.shape, b.shape), bool)


def _out_float_dtype(arr, case: Case):
    """dtype name to judge flush-equality / ulps for a float output."""
    if arr.dtype == np.float16:
        return "float16"
    if case.dtype == "bfloat16":
        return "bfloat16"
    return "float32"


def compare_outputs(mc: MetaCase, outs: list) -> Mismatch | None:
    """Worst relation violation (Mismatch, kind 'exact' / 'shape') or None. Mismatch.note
    carries max ulps for float outputs; sample triples are (index, a, b)."""
    cmps = make_compares(mc, [len(o) for o in outs])
    mc.compares = cmps
    worst = None
    for ci, cp in enumerate(cmps):
        va, oa, sa = cp.a
        vb, ob, sb = cp.b
        A = _select(outs[va][oa], sa)
        Bv = _select(outs[vb][ob], sb)
        if cp.sort_axis is not None and A.ndim:
            A = np.sort(A, axis=cp.sort_axis)
            Bv = np.sort(Bv, axis=cp.sort_axis)
        if A.shape != Bv.shape:
            m = Mismatch("shape", note=f"compare {ci}: shapes {A.shape} vs {Bv.shape}", out=oa)
            return m
        mask = np.ones(A.shape, bool)
        if cp.fits == "a" and A.dtype.kind in "iu":
            info = np.iinfo(A.dtype)
            b64 = Bv.astype(object) if Bv.dtype == np.uint64 else Bv.astype(np.int64) if Bv.dtype.kind in "iub" else Bv
            mask = np.asarray((b64 >= info.min) & (b64 <= info.max), bool)
        if A.dtype.kind in "fc" or Bv.dtype.kind in "fc":
            a = A.astype(np.complex128 if (A.dtype.kind == "c" or Bv.dtype.kind == "c") else np.float64)
            b = Bv.astype(a.dtype)
            if a.dtype.kind == "c":
                eq = (a == b) | ((np.isnan(a.real) | np.isnan(a.imag)) & (np.isnan(b.real) | np.isnan(b.imag)))
                ul = np.where(eq, 0.0, np.inf)
            else:
                dt = _out_float_dtype(A, mc.variants[va].case)
                eq = (a == b) | (np.isnan(a) & np.isnan(b)) | _flush_eq(a, b, dt)
                with np.errstate(all="ignore"):
                    # normwise: the difference in ulps of the largest finite magnitude of the output
                    fin = np.concatenate([np.abs(a[np.isfinite(a)]), np.abs(b[np.isfinite(b)]), [0.0]])
                    ul = np.where(eq, 0.0, np.abs(a - b) / D.ulp(np.max(fin), dt))
                ul = np.where(np.isnan(ul), np.inf, ul)
        else:
            if A.dtype != Bv.dtype and np.uint64 in (A.dtype, Bv.dtype):
                eq = np.asarray(A.astype(object) == Bv.astype(object), bool)
            else:
                eq = A.astype(np.int64) == Bv.astype(np.int64)
            ul = np.where(eq, 0.0, np.inf)
        bad = ~eq & mask
        nb = int(bad.sum())
        if nb == 0:
            continue
        flat = np.flatnonzero(bad.reshape(-1))
        idxs = [tuple(int(v) for v in np.unravel_index(int(i), bad.shape)) for i in flat[:6]]
        mu = float(np.max(ul[bad])) if ul.size else float("inf")
        m = Mismatch("exact", n_bad=nb, n_total=int(mask.sum()), where=list(idxs[0]) if idxs else None,
                     got=A[idxs[0]] if idxs else None, exp=Bv[idxs[0]] if idxs else None, out=oa,
                     ratio=mu, note=f"compare {ci}: {mc.variants[va].label}[{oa}]{sa or ''} vs "
                                    f"{mc.variants[vb].label}[{ob}]{sb or ''}; max ulps {mu:.3g}",
                     sample=[(i, A[i], Bv[i]) for i in idxs])
        if worst is None or (m.ratio > worst.ratio):
            worst = m
    return worst


# ----------------------------------------------------------------------------- triage

def _meta_key(mc: MetaCase):
    return (mc.spec.lib, mc.spec.name, "meta", mc.relation, mc.variants[0].case.dtype, mc.cls)


class MetaTriage:
    def __init__(self, outdir: str, log=print, tri: Triage = None):
        self.outdir = outdir
        self.log = log
        self.tri = tri or Triage(outdir, log=log)
        os.makedirs(os.path.join(outdir, "repros"), exist_ok=True)

    @property
    def seen(self):
        return self.tri.seen

    def _known(self, mc: MetaCase, m: Mismatch, prefer=None, ref_ms=None):
        ver = self.tri._version(mc.spec.lib)
        # first: a variant's own mismatch against the float64 reference (what signatures describe)
        for i, rm in enumerate(ref_ms or []):
            if rm is not None:
                kb = known_bug(mc.spec.lib, mc.spec.name, mc.variants[i].case, rm, ver)
                if kb is not None:
                    return kb
        order = list(prefer or []) + [i for i in range(len(mc.variants)) if i not in (prefer or [])]
        for i in order:
            vc = mc.variants[i].case
            for kind in ("value", "exact", "special", "index"):
                mm = Mismatch(kind, ratio=float("inf"), n_bad=m.n_bad, n_total=m.n_total, where=m.where,
                              got=m.got, exp=m.exp, out=m.out, note=m.note, sample=m.sample)
                kb = known_bug(mc.spec.lib, mc.spec.name, vc, mm, ver)
                if kb is not None:
                    return kb
        return None

    def ref_verdicts(self, mc: MetaCase, outs, with_mismatches=False):
        """Per variant: 'pass' | 'fail <kind> ratio' | 'n/a' against the float64 reference
        (and the candidate Mismatch per variant if with_mismatches)."""
        res, cms = [], []
        for v, o in zip(mc.variants, outs):
            c = None
            if o is None:
                res.append("error")
            else:
                try:
                    variants = compute_refs(v.spec, v.case)
                    with np.errstate(all="ignore"):
                        ms = v.spec.check(o, variants, v.case)
                    c = candidate(ms)
                    res.append("pass" if c is None else f"fail {c.kind} ratio={c.ratio:.3g} at {c.where}")
                except Exception as e:  # noqa: BLE001
                    res.append(f"n/a ({type(e).__name__})")
            cms.append(c)
        return (res, cms) if with_mismatches else res

    def run(self, mc: MetaCase, outs, m0: Mismatch):
        """Triage a relation violation of an exact-class MetaCase; returns a finding dict or None."""
        t0 = time.time()
        spec = mc.spec
        verd, ref_ms = self.ref_verdicts(mc, outs, with_mismatches=True)
        wrong = [i for i, v in enumerate(verd) if v.startswith("fail")]
        kb = self._known(mc, m0, prefer=wrong, ref_ms=ref_ms)
        k = self.tri.known_key(spec, kb) if kb else _meta_key(mc)
        if k in self.seen:
            self.seen[k]["hits"] += 1
            return None
        reps = 1
        for _ in range(2):
            o2, e2 = run_variants(mc, "gpu")
            if all(e is None for e in e2) and compare_outputs(mc, o2) is not None:
                reps += 1
        oc, ec = run_variants(mc, "cpu")
        if any(e is not None for e in ec):
            cpu_status = "error: " + next(e for e in ec if e)[:200]
            mcpu = None
        else:
            mcpu = compare_outputs(mc, oc)
            cpu_status = "holds" if mcpu is None else f"violated ({mcpu.n_bad}/{mcpu.n_total}; {mcpu.note})"
        specials = any(_nonfinite(v.case) for v in mc.variants)
        reason = []
        tier = DP.SUSPECT
        if mc.cls != "exact":
            reason.append(f"relation class {mc.cls}: not exact for this case")
        elif m0.kind == "shape":
            reason.append("output shapes differ between the variants (checked by hand only)")
        elif reps < 3:
            reason.append(f"not deterministic ({reps}/3)")
        elif specials:
            reason.append("inputs contain NaN/Inf: the relation may not hold for special values")
        elif cpu_status.startswith("violated"):
            reason.append("CPU backend violates the relation too (library semantics, or the relation does not hold)")
        elif cpu_status.startswith("error") and not wrong:
            reason.append("CPU backend cannot run the variants and the float64 reference does not judge any GPU variant wrong")
        else:
            tier = DP.CONFIRMED
            reason.append(f"relation violated 3/3 on the GPU; CPU backend {'satisfies it' if cpu_status == 'holds' else 'cannot run it; reference judges variant(s) ' + str(wrong) + ' wrong'}")
        fid = self._fid(mc, m0)
        mmc, mm, mevals = mc, m0, 0
        if tier == DP.CONFIRMED:
            from .minimise import minimise_meta
            mmc, mm, mevals = minimise_meta(mc, m0, require_cpu_holds=(cpu_status == "holds"))
        msg = (f"{spec.lib}.{spec.name} ({mmc.variants[0].case.dtype}): {mmc.relation} relation violated "
               f"[{mmc.kind}]: {mm.n_bad}/{mm.n_total} elements differ; {mm.note}; e.g. at {mm.where}: "
               f"{_jsonable(mm.got)!r} vs {_jsonable(mm.exp)!r}")
        f = DP.Finding(kind="numeric", tier=tier, kernel=f"{spec.lib}.{spec.name}", message=msg,
                       dispatch_origin=mmc.variants[-1].case.describe(), details={})
        rec = f.to_dict()
        rec.update({
            "id": fid, "lib": spec.lib, "op": spec.name, "dtype": mc.variants[0].case.dtype,
            "category": "incorrect algorithm", "versions": versions(spec.lib), "reason": "; ".join(reason),
            "reproductions": f"{reps}/3", "mismatch": mm.to_dict(), "original_case": mc.describe()[:1500],
            "original_seed": mc.variants[0].case.seed, "minimised_case": mmc.describe()[:1500], "minimise_evals": mevals,
            "cpu": cpu_status, "kind_detail": "metamorphic", "hits": 1, "samples": [],
            "oracle": "metamorphic", "relation": mc.relation, "relation_kind": mc.kind, "relation_class": mc.cls,
            "relation_why": mc.rel.why, "reference": verd, "time": time.strftime("%Y-%m-%d %H:%M:%S"),
        })
        if kb is not None:
            self.tri._label_known(rec, kb)
        if tier == DP.CONFIRMED or rec.get("known"):
            try:
                from .repro import write_meta_repro
                rec["repro"] = write_meta_repro(os.path.join(self.outdir, "repros", fid + ".py"), mmc, rec)
            except Exception as e:  # noqa: BLE001
                rec["repro"] = f"repro writer failed: {e}"
        if rec["tier"] == DP.CONFIRMED:
            fresh = run_repro_fresh(rec.get("repro"))
            rec["fresh_process"] = fresh
            if fresh != "REPRODUCED":
                rec["tier"] = DP.SUSPECT
                rec["reason"] += f"; standalone repro in a fresh process: {fresh}"
            else:
                rec["reason"] += "; reproduced in a fresh process"
        observed.check(rec, "metamorphic", {"relation_class": mc.cls, "mismatch_kind": m0.kind, "reps": reps,
                                            "specials": specials, "cpu": cpu_status, "wrong": wrong,
                                            "fresh": rec.get("fresh_process")})
        rec["triage_seconds"] = round(time.time() - t0, 2)
        self.seen[k] = rec
        return rec

    def round_note(self, mc: MetaCase, m0: Mismatch, verd):
        """Round-class relation violated beyond SIG_ULPS while every variant passes the reference."""
        k = _meta_key(mc) + ("round",)
        if k in self.seen:
            self.seen[k]["hits"] += 1
            return None
        fid = self._fid(mc, m0)
        rec = {"id": fid, "tier": DP.SUSPECT, "lib": mc.spec.lib, "op": mc.spec.name, "dtype": mc.variants[0].case.dtype,
               "category": mc.spec.category, "kind": "numeric", "oracle": "metamorphic", "relation": mc.relation,
               "relation_kind": mc.kind, "relation_class": mc.cls,
               "message": (f"{mc.spec.lib}.{mc.spec.name}: {mc.relation} relation differs by {m0.ratio:.3g} ulps "
                           f"({m0.n_bad}/{m0.n_total} elements; {m0.note}); every variant is within the reference bound"),
               "reason": "relation holds only up to rounding for this op (class round); both variants pass the float64 reference",
               "reference": verd, "mismatch": m0.to_dict(), "original_case": mc.describe()[:1500],
               "original_seed": mc.variants[0].case.seed, "hits": 1, "time": time.strftime("%Y-%m-%d %H:%M:%S")}
        self.seen[k] = rec
        return rec

    def _fid(self, mc, m):
        h = hashlib.sha1(json.dumps([mc.spec.lib, mc.spec.name, mc.relation, mc.kind, m.kind,
                                     mc.variants[0].case.seed, mc.describe()[:2000]]).encode()).hexdigest()[:8]
        return f"{mc.spec.lib}-{mc.spec.name}-{mc.variants[0].case.dtype}-meta-{mc.relation}-{h}"


# ----------------------------------------------------------------------------- driver

def select(lib, ops=None) -> list:
    from .ops import registry
    reg = annotate(registry())
    out = []
    for (l, n), s in sorted(reg.items()):
        if l != lib or not s.metamorphic:
            continue
        if ops and n not in ops and s.family not in ops:
            continue
        out.append(s)
    for s in identity_specs(lib):
        if ops and s.name not in ops and "identity" not in ops:
            continue
        out.append(s)
    from .aliasing import alias_specs
    for s in alias_specs(lib):
        if ops and s.name not in ops and "alias" not in ops:
            continue
        out.append(s)
    return out


def make_meta_case(spec: OpSpec, seed: int, lib: str, relation: str | None = None) -> MetaCase | None:
    """Deterministic in (spec, seed): the base case comes from spec.gen, the relation and its
    variants from an RNG derived from the seed."""
    from .runner import make_case
    case = make_case(spec, seed, lib)
    rng = np.random.default_rng([seed & ((1 << 63) - 1), 0x6D657461])
    rels = list(spec.metamorphic)
    if relation:
        rels = [r for r in rels if r.name == relation]
    if not rels:
        return None
    rel = rels[int(rng.integers(len(rels)))]
    mc = BUILDERS[rel.name](spec, case, rel, rng)
    if mc is not None:
        for v in mc.variants:
            v.case.seed = int(seed)
            if max(v.case.nelem(), 0) > MAX_ELEMS * 2:
                return None
    return mc


def evaluate_meta(mc: MetaCase, mt: MetaTriage, stats=None, log=print):
    """Run one MetaCase; returns a finding dict or None."""
    def st(k):
        if stats is not None:
            stats.add(mc.spec.name, k)
    outs, errs = run_variants(mc, "gpu")
    if errs[0] is not None:
        st("base_error")
        return None
    if any(e is not None for e in errs):
        # a variant raises where the base does not: standard exception triage on that variant
        i = next(j for j, e in enumerate(errs) if e is not None)
        st("variant_error")
        v = mc.variants[i]
        res = evaluate(v.spec, v.case)
        if res.error is None and candidate(res.mismatches) is None:
            return None
        rec = mt.tri.run(v.spec, v.case, res)
        return _tag(rec, mc)
    m = compare_outputs(mc, outs)
    if m is None:
        st("holds")
        return None
    st("violation")
    if mc.cls == "exact":
        return mt.run(mc, outs, m)
    # round class: judge each variant against the float64 reference with the standard pipeline
    verd = []
    for v in mc.variants:
        res = evaluate(v.spec, v.case)
        c = candidate(res.mismatches) if not res.error else None
        verd.append("error" if res.error else ("pass" if c is None else f"fail {c.kind}"))
        if res.error or c is not None:
            rec = mt.tri.run(v.spec, v.case, res)
            return _tag(rec, mc)
    if m.kind == "shape" or m.ratio > SIG_ULPS:
        return mt.round_note(mc, m, verd)
    return None


def _tag(rec, mc: MetaCase):
    if rec is not None:
        rec.setdefault("oracle", "metamorphic")
        rec.setdefault("relation", mc.relation)
        rec.setdefault("relation_kind", mc.kind)
        rec.setdefault("relation_class", mc.cls)
    return rec


def run(lib, ops=None, budget_s=600.0, seed=0, outdir=None, tag="", log=print):
    from .runner import Stats, _set_current, _write_progress, load_seen
    if outdir is None:
        from airlean.paths import results
        outdir = str(results("fuzz"))
    os.makedirs(outdir, exist_ok=True)
    specs = select(lib, ops)
    if not specs:
        raise SystemExit(f"no ops with metamorphic relations selected for {lib}: {ops}")
    # exact-class relations first: they are what the relation can CONFIRM on its own
    w = np.array([s.weight * (2.0 if any(r.cls != "round" for r in s.metamorphic) else 0.5) for s in specs], float)
    w /= w.sum()
    rng = np.random.default_rng(seed)
    mt = MetaTriage(outdir, log=log)
    stats = Stats()
    fpath = os.path.join(outdir, f"findings{tag}.jsonl")
    cur_path = os.path.join(outdir, f"current{tag}.json")
    prog_path = os.path.join(outdir, f"progress{tag}.json")
    load_seen(mt.seen, outdir, tag)
    t_end = time.time() + budget_s
    n = 0
    last_prog = 0
    from airlean.lean import seal

    from .runner import finalize_fuzz_record
    with seal.ensure_session() as (seal_log, _owned):
        while time.time() < t_end:
            spec = specs[int(rng.choice(len(specs), p=w))]
            cseed = int(rng.integers(1 << 62))
            try:
                mc = make_meta_case(spec, cseed, lib)
            except Exception as e:  # noqa: BLE001
                stats.add(spec.name, "gen_error")
                log(f"meta gen error {spec.name}: {type(e).__name__}: {e} {traceback.format_exc()[-300:]}")
                continue
            if mc is None:
                stats.add(spec.name, "no_relation")
                continue
            if sum(v.case.nbytes() for v in mc.variants) > (1 << 30):
                stats.add(spec.name, "too_big")
                continue
            # evaluate_meta also triages (fresh-process repro included): the supervisor's longer limit
            _set_current(cur_path, {"lib": lib, "op": spec.name, "seed": cseed, "oracle": "metamorphic",
                                    "desc": mc.describe()[:500]}, "triage")
            n += 1
            stats.add(spec.name, "cases")
            stats.add(spec.name, f"rel_{mc.relation}_{mc.cls}")
            try:
                rec = evaluate_meta(mc, mt, stats, log)
            except ToolError:
                raise
            except Exception:  # noqa: BLE001
                stats.add(spec.name, "eval_exception")
                log(f"meta exception {spec.name}: {traceback.format_exc()[-800:]}")
                rec = None
            if rec is not None and rec.get("tier") == "agree":
                with open(os.path.join(outdir, f"agree{tag}.jsonl"), "a") as f:
                    f.write(json.dumps(rec, default=str) + "\n")
                stats.add(spec.name, "agree")
                rec = None
            if rec is not None:
                rec_source = "metamorphic" if rec.get("kind_detail") == "metamorphic" else "fuzz"
                finalize_fuzz_record(rec, seal_log, source=rec_source)
                with open(fpath, "a") as f:
                    f.write(json.dumps(rec, default=str) + "\n")
                stats.add(spec.name, rec["tier"])
                kn = f" known: {rec['known']}" if rec.get("known") else ""
                log(f"[{rec['tier'].upper()}{kn}] {rec['id']}: {rec['message'][:250]} ({rec.get('reason', '')[:150]})")
            if n % 50 == 0:
                gc.collect()
            if time.time() - last_prog > 20:
                last_prog = time.time()
                _write_progress(prog_path, lib, n, stats, t_end, mt.tri)
    _write_progress(prog_path, lib, n, stats, t_end, mt.tri)
    return stats, mt


def meta_case(lib, op, seed) -> MetaCase | None:
    """The metamorphic case of (op, seed), as the worker built it."""
    from .ops import registry
    reg = annotate(registry())
    from .aliasing import alias_specs
    spec = (reg.get((lib, op))
            or next((s for s in identity_specs(lib) if s.name == op), None)
            or next((s for s in alias_specs(lib) if s.name == op), None))
    return make_meta_case(spec, seed, lib)


def replay(lib, op, seed, dev="gpu"):
    """Re-run one metamorphic case (driver crash triage); prints a JSON line."""
    mc = meta_case(lib, op, seed)
    if mc is None:
        print(json.dumps({"error": None, "candidate": None, "note": "no relation"}))
        return
    outs, errs = run_variants(mc, dev)
    err = next((e for e in errs if e), None)
    m = compare_outputs(mc, outs) if err is None else None
    print(json.dumps({"error": err, "candidate": m.to_dict() if m else None}, default=str))
