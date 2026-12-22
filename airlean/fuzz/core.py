"""Core data model: Case, OpSpec, execution on a device, evaluation against the reference."""
from __future__ import annotations

import math
import time
import traceback
from collections.abc import Callable
from dataclasses import dataclass, field, replace
from typing import Any

import numpy as np

from . import backends
from . import dtypes as D
from .tolerance import Mismatch, check_unwritten, cmp_exact


@dataclass
class Case:
    op: str                       # OpSpec.name
    lib: str
    dtype: str                    # primary dtype
    inputs: dict                  # name -> host base array (storage repr)
    dtypes: dict = field(default_factory=dict)   # name -> dtype (default: self.dtype)
    views: dict = field(default_factory=dict)    # name -> list of view ops
    params: dict = field(default_factory=dict)
    tag: str = ""
    seed: int = 0
    # the float64 reference is exact and representable (integer data whose partial sums all fit
    # the dtype, metamorphic.intify): float outputs are also compared bitwise with it
    exact_ref: bool = False

    def dt(self, name):
        return self.dtypes.get(name, self.dtype)

    def logical(self, name) -> np.ndarray:
        return backends.np_view(self.inputs[name], self.views.get(name))

    def nelem(self) -> int:
        return max([int(np.prod(self.logical(n).shape)) for n in self.inputs] + [0])

    def nbytes(self) -> int:
        return sum(int(a.nbytes) for a in self.inputs.values())

    def describe(self) -> str:
        parts = []
        for n in self.inputs:
            v = self.views.get(n)
            parts.append(f"{n}:{self.dt(n)}{list(self.logical(n).shape)}" + (f"{v}" if v else ""))
        return f"{self.lib}.{self.op} " + " ".join(parts) + f" params={self.params}"


@dataclass
class OpSpec:
    name: str
    lib: str
    family: str
    gen: Callable                     # (ctx) -> Case
    call: Callable                    # (L, args: dict, params: dict, dev: str, out=None) -> tensor | tuple
    ref: Callable                     # (x: dict of logical float64/int arrays, params, case) -> list[np.ndarray]
    check: Callable                   # (got: list, variants: list[(x, ref)], case) -> list[Mismatch]
    code: str = ""                    # repro expression using input names, `p` (params), and L (mx|torch)
    dtypes: tuple = ("float32",)
    weight: float = 1.0
    out_sentinel: bool = False        # torch: op accepts out= (prefilled with a sentinel)
    category: str = "numerical"       # default TensorLean category for value mismatches
    tie_documented: bool = False      # tie-breaking (first index) documented by the library
    note: str = ""
    # `ref` is an independent float64 NumPy evaluation of an element-wise op (output element i
    # depends only on input element i after broadcasting). Triage may then use it as the arbiter
    # when the CPU backend and the GPU disagree on special values (triage.arbiter_subset).
    ref_float64: bool = False
    # Metamorphic relations that hold for this op (airlean.fuzz.metamorphic.MetaRel: layout /
    # batch / widen / identity, with the exactness class and the reason). Filled from the table
    # in metamorphic.py by metamorphic.annotate(); used by `airlean dev fuzz --oracle metamorphic`.
    metamorphic: tuple = ()
    # NaN inputs: 'propagate' (the float64 reference's NaN semantics are the
    # library's: a NaN difference is a hard 'special' mismatch), 'ignore' (the op skips NaN, e.g.
    # nanmax; the reference does too), 'unspecified' (the library documents no NaN behaviour:
    # value mismatches of a case with a NaN input are SOFT 'semantics')
    nan_semantics: str = "propagate"


def logical_inputs(case: Case, flush=False) -> dict:
    x = {}
    for n in case.inputs:
        a = case.logical(n)
        d = case.dt(n)
        if d in D.FLOATS:
            with np.errstate(invalid="ignore"):
                a = a.astype(np.float64)
            if flush:
                a = D.flush_subnormals(a, d)
        x[n] = a
    return x


NAN_SOFT = ("special", "exact", "index", "value", "tie")   # value kinds a NaN input can explain


def has_nan(case: Case) -> bool:
    with np.errstate(invalid="ignore"):
        return any((case.dt(n) in D.FLOATS or case.dt(n) == "complex64")
                   and bool(np.isnan(np.asarray(case.logical(n))).any())
                   for n in case.inputs)


def has_subnormals(case: Case) -> bool:
    for n, a in case.inputs.items():
        d = case.dt(n)
        if d in ("float32", "bfloat16") and a.size:
            with np.errstate(invalid="ignore"):
                b = np.abs(a.astype(np.float64))
            if np.any((b > 0) & (b < D.min_normal(d))):
                return True
    return False


def run_device(spec: OpSpec, case: Case, dev: str, sentinel_shapes=None):
    """Execute on 'gpu' or 'cpu'. Returns (outputs list[np.ndarray], sentinel or None)."""
    B = backends.get(spec.lib)
    L = B.mx if spec.lib == "mlx" else (B.torch if spec.lib == "torch" else B)
    devname = B.devname(dev) if spec.lib == "torch" else dev
    sent = None
    with B.device_ctx(dev):
        args = {}
        for n in case.inputs:
            a = B.array(case.inputs[n], case.dt(n), dev)
            args[n] = B.view(a, case.views.get(n), dev)
        out = None
        if sentinel_shapes is not None and dev == "gpu":
            if spec.lib == "torch" and spec.out_sentinel:
                sd = sentinel_shapes[0][1]
                sent = sd
                host = backends.sentinel_array(tuple(sentinel_shapes[0][0]), sd)
                if sd == "bfloat16":
                    t = L.from_numpy(host.view(np.int16)).view(L.bfloat16)
                else:
                    t = L.from_numpy(host.view(np.dtype(sd)) if sd in backends.SENT_BITS else host)
                out = t.to("mps")
            elif spec.lib == "mlx":
                for shp, sd in sentinel_shapes:
                    B.poison(int(math.prod(shp)) * D.itemsize(sd))
        res = spec.call(L, args, case.params, devname, out=out) if out is not None else \
            spec.call(L, args, case.params, devname)
        if out is not None:
            res = out
        if not isinstance(res, (tuple, list)):
            res = [res]
        outs = [B.to_numpy(r) for r in res]
    return outs, sent


@dataclass
class EvalResult:
    mismatches: list
    error: str | None = None       # exception text from the device run
    ref_error: str | None = None
    seconds: float = 0.0
    outputs: Any = None
    refs: Any = None


def compute_refs(spec: OpSpec, case: Case):
    x = logical_inputs(case)
    variants = []
    with np.errstate(all="ignore"):
        r = spec.ref(x, case.params, case)
        variants.append((x, [np.asarray(v) for v in r]))
        if has_subnormals(case):
            xf = logical_inputs(case, flush=True)
            rf = spec.ref(xf, case.params, case)
            variants.append((xf, [np.asarray(v) for v in rf]))
    return variants


def evaluate(spec: OpSpec, case: Case, dev: str = "gpu", sentinel: bool = True, variants=None) -> EvalResult:
    t0 = time.time()
    if variants is None:
        try:
            variants = compute_refs(spec, case)
        except Exception as e:  # reference cannot be computed -> case is skipped
            return EvalResult([], ref_error=f"{type(e).__name__}: {e}")
    refs = variants[0][1]
    sshapes = None
    if sentinel:
        sshapes = [(tuple(r.shape), case.dtype if r.dtype.kind == "f" else r.dtype.name) for r in refs]
        if spec.lib == "torch":
            sshapes = sshapes[:1] if spec.out_sentinel and len(refs) == 1 else None
    try:
        outs, sent = run_device(spec, case, dev, sshapes)
    except Exception as e:
        return EvalResult([], error=f"{type(e).__name__}: {str(e)[:500]}", seconds=time.time() - t0)
    if len(outs) != len(refs):
        return EvalResult([Mismatch("shape", note=f"{len(outs)} outputs, expected {len(refs)}")],
                          seconds=time.time() - t0)
    with np.errstate(all="ignore"):
        try:
            ms = spec.check(outs, variants, case)
        except Exception:
            return EvalResult([], ref_error="check failed: " + traceback.format_exc()[-800:],
                              seconds=time.time() - t0)
        if sent is not None:
            for i, (o, r) in enumerate(zip(outs, refs)):
                if o.shape == r.shape:
                    ms = check_unwritten(o, sent, r, out=i) + ms
        if case.exact_ref:
            ms += exact_outputs(outs, refs, case.dtype)
        if spec.nan_semantics == "unspecified" and any(m.kind in NAN_SOFT for m in ms) and has_nan(case):
            ms = [replace(m, kind="semantics", note="NaN input; NaN behaviour not specified by the library")
                  if m.kind in NAN_SOFT else m for m in ms]
    return EvalResult(ms, seconds=time.time() - t0, outputs=outs, refs=refs)


def exact_outputs(outs, refs, d) -> list:
    """Bitwise comparison of the float outputs with an exact reference (Case.exact_ref). An
    output whose reference is not representable in the dtype `d` is skipped."""
    ms = []
    for i, (o, r) in enumerate(zip(outs, refs)):
        o, r = np.asarray(o), np.asarray(r)
        if o.dtype.kind != "f" or r.dtype.kind != "f" or o.shape != r.shape:
            continue
        if np.array_equal(D.round_to(r, d), r, equal_nan=True):
            ms += cmp_exact(o, r, out=i, d=d, note="integer data: the float64 reference is exact")
    return ms
