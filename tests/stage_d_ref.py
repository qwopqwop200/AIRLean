"""Stage D's comparison of bytes as Python decided it before Lean did (`airlean/gpu/diffexec.py`
at 0e5d86d3): the element types, the bytes compared, the aliasing order, the floor and
Monte-Carlo tolerances, the caps and the merged-load model counts. Production asks verdictcheck
(`stage_d`, lean/AIRLean/Verdict/StageD.lean), which reads the same bytes from files; this is
the reference tests/lean/test_lean_premises.py compares Lean's answers with.

`answer` mirrors one `stage_d` request: the classification of run `a` (`classify`), the tainted
bytes, the approximate path with run `b` and the perturbed runs `mc`, the caps, and the
merged-load models (`model_stats`).
"""
from __future__ import annotations

import math
import struct

from airlean.dispatch import SUSPECT, Dispatch
from airlean.gpu.diffexec import DiffOptions, InterpRun, View

_SCALARS = {"float": 4, "half": 2, "bfloat": 2}      # float element type -> size in bytes


_INT_SIZES = {"char": 1, "uchar": 1, "bool": 1, "int8_t": 1, "uint8_t": 1,
              "short": 2, "ushort": 2, "int16_t": 2, "uint16_t": 2,
              "int": 4, "uint": 4, "int32_t": 4, "uint32_t": 4, "atomic_int": 4,
              "atomic_uint": 4, "long": 8, "ulong": 8, "int64_t": 8, "uint64_t": 8,
              "size_t": 8}


def elem_type(type_name: str | None) -> str:
    """The scalar element type of an MSL buffer type name (air.arg_type_name), without
    qualifiers and vector width: 'const packed_half4' -> 'half'."""
    tn = type_name or ""
    for q in ("const", "volatile", "packed_"):
        tn = tn.replace(q, "")
    return tn.strip().rstrip("0123456789")


def _buffer_types(module, kernel: str) -> dict:
    """binding index -> elem_type of each buffer argument of `kernel`."""
    ki = (module.kernels or {}).get(kernel)
    return {ka.location_index: elem_type(ka.type_name) for ka in (ki.args if ki else [])
            if ka.kind == "buffer" and ka.location_index is not None}


def binding_elem_sizes(module, kernel: str) -> dict:
    """binding index -> element size in bytes (scalar or vector element) when the MSL type name
    is a known scalar type."""
    return {i: _SCALARS.get(t) or _INT_SIZES[t] for i, t in _buffer_types(module, kernel).items()
            if t in _SCALARS or t in _INT_SIZES}


def binding_float_kinds(module, kernel: str) -> dict:
    """binding index -> 'float' | 'half' | 'bfloat' for buffer arguments whose MSL element
    type is a float scalar or vector."""
    return {i: t for i, t in _buffer_types(module, kernel).items() if t in _SCALARS}


_BYTE_TYPES = frozenset(("char", "uchar", "int8_t", "uint8_t", "void", ""))


_READ_ONLY_CALL = ("llvm.lifetime", "llvm.prefetch", "llvm.assume", "llvm.dbg")


def _alloca_ptrs(fn) -> set[str]:
    """Local pointer names proven to originate exclusively from local `alloca` instructions."""
    from air_ref.ast import Local
    deps = []
    cand = set()
    for b in fn.blocks:
        for ins in b.instrs:
            if ins.res is None:
                continue
            ds = None
            if ins.op == "alloca":
                ds = []
            elif ins.op == "getelementptr" and ins.args:
                ds = [ins.args[0]]
            elif ins.op in ("bitcast", "addrspacecast", "freeze") and ins.args:
                ds = [ins.args[0]]
            elif ins.op == "select" and len(ins.args) >= 3:
                ds = [ins.args[1], ins.args[2]]
            elif ins.op == "phi":
                inc = ins.extra.get("incoming") or []
                if inc:
                    ds = [v for v, _lbl in inc]
            if ds is not None:
                deps.append((ins.res, ds))
                cand.add(ins.res)
    for _ in range(len(deps)):
        changed = False
        for r, ds in deps:
            if r in cand and not all(isinstance(v, Local) and v.name in cand for v in ds):
                cand.remove(r)
                changed = True
        if not changed:
            break
    return cand


def device_store_kind(module) -> str | None:
    """'float' | 'half' | 'bfloat' when every write to device memory the module can make is a
    store of that one float type (scalar or vector); None when there is any other device write
    (an integer / struct / pointer store, memcpy/memset, atomics, an intrinsic taking a device
    pointer, or a store/call through an addrspace 0/4 pointer not proven to come from a local
    `alloca`) or none."""
    from air_ref.ast import FloatType, Local, PtrType, VecType
    kinds, other = set(), False

    def dev_ptr(v):
        t = getattr(v, "ty", None)
        return isinstance(t, PtrType) and t.addrspace == 1

    def ambiguous_dev_ptr(allocas, v):
        t = getattr(v, "ty", None)
        return (isinstance(t, PtrType) and t.addrspace in (0, 4)
                and not (isinstance(v, Local) and v.name in allocas))

    for fn in module.functions.values():
        if fn.is_decl:
            continue
        allocas = _alloca_ptrs(fn)
        for b in fn.blocks:
            for ins in b.instrs:
                if ins.op == "store":
                    if dev_ptr(ins.args[1]):
                        t = getattr(ins.args[0], "ty", None)
                        if isinstance(t, VecType):
                            t = t.elem
                        if isinstance(t, FloatType) and t.kind in _SCALARS:
                            kinds.add(t.kind)
                        else:
                            other = True
                    elif ambiguous_dev_ptr(allocas, ins.args[1]):
                        other = True
                elif ins.op in ("atomicrmw", "cmpxchg"):
                    other = True
                elif ins.op == "call":
                    callee = ins.extra.get("callee", "") or ""
                    f = module.functions.get(callee)
                    if (f is None or f.is_decl) and any(
                            dev_ptr(a) or ambiguous_dev_ptr(allocas, a) for a in ins.args) and not (
                            callee.startswith(_READ_ONLY_CALL)
                            or (callee.startswith("air.") and ".load" in callee
                                and "atomic" not in callee)):
                        other = True
    return next(iter(kinds)) if not other and len(kinds) == 1 else None


def binding_store_kinds(module, kernel: str) -> dict:
    """binding index -> float kind for buffers declared as bytes (`device char*`: ggml binds
    every tensor this way), inferred from the code (device_store_kind): when every device write
    is a store of one float type, the bytes of such a binding can only hold values of that type.
    The caller still checks that the written bytes form whole elements (`_whole_elements`)."""
    k = device_store_kind(module)
    if k is None:
        return {}
    ki = (module.kernels or {}).get(kernel)
    out = {}
    for ka in (ki.args if ki else []):
        if ka.kind != "buffer" or ka.location_index is None:
            continue
        tn = (ka.type_name or "").replace("const", "").replace("volatile", "").strip()
        if tn in _BYTE_TYPES:
            out[ka.location_index] = k
    return out


def _whole_elements(view, esz: int) -> bool:
    """True if every element (binding-relative, esz bytes) is written entirely or not at all."""
    import numpy as np
    w = np.frombuffer(bytes(view.written), np.uint8)
    n = len(w) // esz * esz
    if len(w) != n and w[n:].any():
        return False
    r = w[:n].reshape(-1, esz)
    return bool((r.all(1) | ~r.any(1)).all())


def _decode(kind: str, raw: bytes) -> float:
    if kind == "float":
        return struct.unpack("<f", raw)[0]
    if kind == "half":
        return struct.unpack("<e", raw)[0]
    return struct.unpack("<f", b"\0\0" + raw)[0]


def _ulp(kind: str, v: float) -> float:
    p, emin = {"float": (24, -126), "half": (11, -14), "bfloat": (8, -126)}[kind]
    if v != v or v in (math.inf, -math.inf):
        return math.inf
    v = abs(v)
    e = math.frexp(v)[1] - 1 if v else emin
    return 2.0 ** (max(e, emin) - (p - 1))


_ABS_FLOOR = {"float": 2.0 ** -100, "half": 2.0 ** -24, "bfloat": 2.0 ** -100}


def _is_nan_pair(a: bytes, b: bytes) -> bool:
    """Both sides are NaN in some float encoding of this width (payloads may differ)."""
    if len(a) == 4:
        x, y = struct.unpack("<I", a)[0], struct.unpack("<I", b)[0]
        return (x & 0x7f800000) == 0x7f800000 and x & 0x7fffff and \
            (y & 0x7f800000) == 0x7f800000 and y & 0x7fffff
    if len(a) == 2:
        x, y = struct.unpack("<H", a)[0], struct.unpack("<H", b)[0]
        h = lambda z: (z & 0x7c00) == 0x7c00 and z & 0x3ff      # noqa: E731
        bf = lambda z: (z & 0x7f80) == 0x7f80 and z & 0x7f      # noqa: E731
        return bool((h(x) and h(y)) or (bf(x) and bf(y)))
    return False


def _elem_aligned_misaligned(f) -> bool:
    """sem's SUSPECT `misaligned` finding for an access whose elements are naturally aligned
    (only the vector's alignment is violated: a half4 at +2)."""
    return (f.kind == "misaligned" and f.tier == SUSPECT
            and bool((f.details or {}).get("element_aligned")))


def _caps(d: Dispatch, run: InterpRun, has_atomics: bool, ignore_misaligned=False) -> list:
    """Reasons the run cannot CONFIRM a mismatch. ignore_misaligned: leave out element-aligned
    misaligned findings (judged by the misaligned-load models instead)."""
    caps = []
    if has_atomics:
        caps.append("atomics: final values may depend on the order of atomic operations")
    if d.pointer_fixups:     # d is gpu_view_of_dispatch(d): the fixups both sides apply
        caps.append("pointer fixups: memory reached through recorded GPU pointers is only "
                    "partly snapshotted")
    if run.branch is not None:
        caps.append(f"tainted branch controls device stores (line {run.branch}): the GPU may "
                    f"take the other side")
    if run.tainted_dst is not None:
        caps.append(f"store through a tainted address (line {run.tainted_dst})")
    if run.nonterminating:
        caps.append("interpreter stopped a nonterminating thread")
    if run.tensor_ops:
        caps.append("tensor operations: preview model (lean/AIRLean/Sem/Tensor.lean)")
    bad = [f for f in run.findings
           if not (f.kind == "race" and (f.details or {}).get("benign"))
           and not (f.kind == "int-overflow" and f.tier == SUSPECT)
           and not (ignore_misaligned and _elem_aligned_misaligned(f))]
    if bad:
        kinds = sorted({f"{f.kind}/{f.tier}" for f in bad})
        caps.append("interpreter findings: " + ", ".join(kinds))
    return caps


def _report_order(d: Dispatch, A: InterpRun, dets) -> list:
    """Bindings to compare, each written MTLBuffer byte once. Aliasing bindings (same
    MTLBuffer: ggml binds src0, src1 and dst at three offsets of one buffer) see the same
    written bytes; the binding with the largest offset is kept (the one the kernel most likely
    wrote through), then any other binding only if it has written bytes not seen yet."""
    import numpy as np
    seen: dict = {}
    order = []

    def start(idx):
        b = d.buffer(idx)
        return b.offset if b is not None else 0
    for idx in sorted(dets, key=lambda i: (-start(i), i)):
        b = d.buffer(idx)
        if b is None or not b.buffer_id:
            order.append(idx)
            continue
        w = np.nonzero(np.frombuffer(bytes(A.views[idx].written), np.uint8))[0] + b.offset
        got = seen.setdefault(b.buffer_id, set())
        ws = set(w.tolist())
        if ws and ws <= got:
            continue
        if not ws and any(start(j) == b.offset and d.buffer(j).buffer_id == b.buffer_id
                          for j in order if d.buffer(j) is not None):
            continue
        got |= ws
        order.append(idx)
    return sorted(order)


def _det_mask(outs, idx, n):
    """1 for bytes that are identical in every GPU run."""
    import numpy as np
    base = outs[0].get(idx, b"")
    if len(base) < n:
        return None
    b0 = np.frombuffer(base, np.uint8)[:n]
    det = np.ones(n, bool)
    for g in outs[1:]:
        o = g.get(idx, b"")
        if len(o) < n:
            return None
        if o != base:
            det &= np.frombuffer(o, np.uint8)[:n] == b0
    return det


def _elements(n, esz):
    """(start, end) of the binding-relative elements: full ones, then a partial tail."""
    full = n // esz * esz
    return full, ([(full, n)] if full < n else [])


def _exact_mismatches(view: View, gbytes: bytes, det, ekind: str | None,
                      esz: int | None = None):
    """Elements (binding-relative, aligned to the element size) whose written bytes are all
    exact and deterministic and differ between the interpreter and the GPU. An element with a
    tainted or nondeterministic written byte is not compared at all."""
    import numpy as np
    n = len(view.data)
    esz = _SCALARS[ekind] if ekind else (esz or (4 if n % 4 == 0 else 1))
    wr = np.frombuffer(bytes(view.written), np.uint8).astype(bool)
    ok = ~wr | ((np.frombuffer(view.state, np.uint8) == 1) & det)
    neq = (np.frombuffer(view.data, np.uint8) != np.frombuffer(gbytes, np.uint8)[:n]) & wr
    full, tail = _elements(n, esz)
    compared, bad = 0, []
    if full:
        okE = ok[:full].reshape(-1, esz).all(1) & wr[:full].reshape(-1, esz).any(1)
        compared += int(wr[:full].reshape(-1, esz)[okE].sum())
        badE = np.nonzero(okE & neq[:full].reshape(-1, esz).any(1))[0]
        bad = [(int(k) * esz, int(k) * esz + esz) for k in badE]
    for e0, e1 in tail:
        if ok[e0:e1].all() and wr[e0:e1].any():
            compared += int(wr[e0:e1].sum())
            if neq[e0:e1].any():
                bad.append((e0, e1))
    out = []
    a = view.data
    for e0, e1 in bad:
        whole = bool(wr[e0:e1].all()) and e1 - e0 == esz
        if whole and _is_nan_pair(a[e0:e1], gbytes[e0:e1]):
            continue
        out.append((e0, e1, whole))
    return compared, out


def _approx_candidates(view: View, noapx: View, gbytes: bytes, det, kind: str,
                       opts: DiffOptions):
    """Elements whose bytes are all approx-only (not exact in the strict run, exact in the
    'noapprox' run, written in both, deterministic on the GPU) and whose GPU value is outside
    the floor tolerance (before Monte Carlo). A byte the strict run takes as generated too (a
    store under a branch on an approximate value: the finder's region taint does not tell
    approximate from unknown) is approx-only when the 'noapprox' run has it exact."""
    import numpy as np
    esz = _SCALARS[kind]
    n = len(view.data) // esz * esz
    if not n:
        return 0, []
    u8 = lambda b: np.frombuffer(bytes(b), np.uint8)[:n]     # noqa: E731
    ok = (u8(view.written).astype(bool) & det[:n] & (u8(view.state) >= 2)
          & (u8(noapx.state) == 1) & u8(noapx.written).astype(bool))
    okE = ok.reshape(-1, esz).all(1)
    compared = int(okE.sum())
    neqE = (u8(view.data) != u8(gbytes)).reshape(-1, esz).any(1)
    out = []
    for k in np.nonzero(okE & neqE)[0]:
        e0 = int(k) * esz
        e1 = e0 + esz
        ai, gi = view.data[e0:e1], gbytes[e0:e1]
        if _is_nan_pair(ai, gi):
            continue
        A, G = _decode(kind, ai), _decode(kind, gi)
        if A == G:                       # +0 / -0
            continue
        if A == A and G == G and not math.isinf(A) and not math.isinf(G):
            floor = max(opts.tol_ulps * _ulp(kind, A), opts.tol_rel * abs(A), _ABS_FLOOR[kind])
            if abs(G - A) <= floor:
                continue
        out.append(e0)
    return compared, out


_MAX = {"float": 3.4028234663852886e38, "half": 65504.0, "bfloat": 3.3895313892515355e38}


def _mc_tolerance(kind: str, Av: float, Gv: float, spread: float, opts: DiffOptions):
    """The tolerance Gv is outside of, or None when Gv is within it (neither is NaN). An
    infinity counts as the largest finite value of its sign, the nearest value that could
    have rounded to it; an infinite Av has a finite tolerance only when no perturbed run
    moved it (spread 0)."""
    def clamp(v):
        return math.copysign(_MAX[kind], v) if math.isinf(v) else v
    A, G = clamp(Av), clamp(Gv)
    tol = max(opts.tol_spread * spread, opts.tol_ulps * _ulp(kind, A),
              opts.tol_rel * abs(A), _ABS_FLOOR[kind])
    return tol if abs(G - A) > tol else None


def _module_uses_atomics(module) -> bool:
    for fn in module.functions.values():
        if fn.is_decl:
            if fn.name.startswith(("air.atomic.", "air.load.system_coherent",
                                   "air.store.system_coherent")):
                return True
            continue
        for b in fn.blocks:
            for ins in b.instrs:
                if ins.op in ("atomicrmw", "cmpxchg"):
                    return True
    return False


def uses_atomics_text(text: str) -> bool:
    """The former `gpucheck._uses_atomics`: a text test of the whole `.ll` file."""
    return "@air.atomic." in text


def mc_judge(view, g: bytes, mcs: list, cand: list, kind: str, opts) -> list:
    """`diffexec._mc_judge` for one binding: (offset, spread, tolerance) of the candidates outside
    the tolerance the perturbed runs' views `mcs` (None: the run has no view) give."""
    esz = _SCALARS[kind]
    bad = []
    for e0 in cand:
        Av = _decode(kind, view.data[e0:e0 + esz])
        Gv = _decode(kind, g[e0:e0 + esz])
        spread = 0.0
        for cv in mcs:
            if cv is None or not all(cv.written[e0:e0 + esz]):
                spread = math.inf
                break
            Cv = _decode(kind, cv.data[e0:e0 + esz])
            if (Cv != Cv) != (Av != Av):
                spread = math.inf
                break
            if Cv == Cv and Av == Av:
                dlt = abs(Cv - Av) if not (math.isinf(Cv) or math.isinf(Av)) else (
                    0.0 if Cv == Av else math.inf)
                spread = max(spread, dlt)
        if (Av != Av) or (Gv != Gv):
            if spread == 0.0 and (Av == Av) != (Gv == Gv):
                bad.append((e0, spread, math.nan))
            continue
        tol = _mc_tolerance(kind, Av, Gv, spread, opts)
        if tol is not None:
            bad.append((e0, spread, tol))
    return bad


def classify(module, kernel, d, run, outs):
    """`diff_dispatch`'s dets and `classify`: (kinds, inferred, order, exact_bytes, nondet_bytes,
    exact mismatches per binding, dets)."""
    import numpy as np
    dets = {}
    for idx, v in run.views.items():
        g = outs[0].get(idx)
        if g is not None and len(g) == len(v.data):
            det = _det_mask(outs, idx, len(v.data))
            if det is not None:
                dets[idx] = det
    kinds = binding_float_kinds(module, kernel)
    inferred = {}
    for idx, k in binding_store_kinds(module, kernel).items():
        if idx not in kinds and idx in run.views and _whole_elements(run.views[idx], _SCALARS[k]):
            kinds[idx] = k
            inferred[idx] = k
    order = _report_order(d, run, dets)
    sizes = binding_elem_sizes(module, kernel)
    exact, nexact = {}, 0
    nondet = sum(int((~det & np.frombuffer(bytes(run.views[idx].written), np.uint8).astype(bool)).sum())
                 for idx, det in dets.items())
    for idx in order:
        c, bad = _exact_mismatches(run.views[idx], outs[0][idx], dets[idx], kinds.get(idx), sizes.get(idx))
        nexact += c
        if bad:
            exact[idx] = bad
    return kinds, inferred, order, nexact, nondet, exact, dets
