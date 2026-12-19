"""What a dispatch's AIR says about its buffer bindings, without running it. The facts are
Lean's: hazardcheck `air` (lean/AIRLean/Hazard/HazardAir.lean) reads a kernel's AIR, and hazardcheck
reads the dispatch lines itself and combines the two (lean/AIRLean/Hazard/HazardBind.lean: pointer
targets, may-write, no-access and read-only bindings, the pair codes, MLX fence kernels, the
outputs of custom kernels, the GPU copies made exact). Python names each kernel's AIR file
(`kernel_air`; Lean parses what the kernel uses of it) and reads the answers; the Python rules these replaced are tests/bindings_ref.py."""
from __future__ import annotations

import dataclasses
import json
from pathlib import Path
from typing import Optional

from ..dispatch import Dispatch, stored


_FACTS: dict = {}
_PATHS: dict = {}


def air_facts(ll, kernel: str, fcs=None) -> Optional[dict]:
    """hazardcheck's AIR facts of `kernel` in the AIR file `ll` (lean/AIRLean/Hazard/HazardAir.lean, of
    what the kernel uses of the file: lean/AIRLean/Hazard/HazardAirFile.lean): a dict with
    `forms_pointers`, `host_sync` and `modes` (the bindings' facts, or "!why"), or None when Lean
    cannot read or parse it."""
    from . import lean
    (a,) = lean._run({"air_file": [[str(Path(ll).resolve()), kernel, fcs or {}]]})["air_file"]
    return None if isinstance(a, str) else a


def _key(d: Dispatch) -> tuple:
    from ..pipeline import code_id
    return code_id(d), d.kernel, json.dumps(d.function_constants or {}, sort_keys=True, default=str)


def air_path(d: Dispatch) -> Optional[str]:
    """The AIR file of launch d's kernel, which hazardcheck parses what the kernel uses of
    (lean/AIRLean/Hazard/HazardAirFile.lean), once per code, kernel and function constants; None when
    there is none."""
    key = _key(d)
    if key not in _PATHS:
        try:
            from ..pipeline import ll_for_dispatch
            ll, _how = ll_for_dispatch(d, None)
        except Exception:  # noqa: BLE001 - no AIR: unknown
            ll = None
        _PATHS[key] = str(Path(ll).resolve()) if ll is not None else None
    return _PATHS[key]


def _air_facts(d: Dispatch) -> Optional[dict]:
    """air_facts of launch d's kernel with its function constants (None: unknown), once per
    code, kernel and function constants."""
    key = _key(d)
    if key not in _FACTS:
        ll = air_path(d)
        _FACTS[key] = air_facts(ll, d.kernel, d.function_constants) if ll is not None else None
    return _FACTS[key]


def kernel_air(ds: dict) -> dict:
    """hazardcheck's `kernel_air` of the dispatches `ds` ((pid, epoch, seq) -> Dispatch): each
    kernel's AIR file once (`air_path`), and which one each dispatch runs."""
    files, at, of = [], {}, []
    for k, d in ds.items():
        if d is None:
            continue
        key = _key(d)
        if key not in at:
            ll = air_path(d)
            at[key] = None if ll is None else len(files)
            if ll is not None:
                files.append([ll, d.kernel, d.function_constants or {}])
        if at[key] is not None:
            of.append([*k, at[key]])
    return {"files": files, "of": of}


def line(d: Dispatch) -> dict:
    """Dispatch d's line as hazardcheck reads one (`HazardBindRead.givenLines`), for dispatches
    that are not in a recording: without the bytes of its snapshots (a binding that holds some
    keeps an empty one)."""
    def bare(b):
        return dataclasses.replace(b, data=b"" if stored(b) is not None else None, data_before=None)
    return dataclasses.replace(d, buffers=[bare(b) for b in d.buffers],
                               resources=[bare(b) for b in d.resources]).to_dict()


def untaint(ds: list, rec=None, peers: Optional[list] = None) -> int:
    """Make the GPU copies of `ds` read with "unordered" (recording.apply_gpu_snapshots) exact
    where Lean finds that none of the dispatches that may have run in between may write their
    bytes (hazardcheck `untaint`, HazardBind.untaint, `untaint_disjoint`): a binding keeps the
    bytes from its offset up to the first one such a dispatch's MTLBuffer covers, and the bytes
    before its offset only when none is there. rec: the recording ds were read from (Lean reads
    the lines there; None: they are sent); peers: the recording's dispatches the "unordered"
    seqs name (default: ds). Returns the bindings made exact."""
    from ..recording import sub
    from . import lean
    todo = [d for d in ds if any(b.extra.get("unordered") for b in d.buffers + d.resources)]
    if not todo:
        return 0
    by_key = {d.key(): d for d in (ds if peers is None else peers)}
    named = {(d.pid, d.epoch, q): by_key.get((d.pid, d.epoch, q)) for d in todo
             for b in d.buffers + d.resources for q in b.extra.get("unordered") or ()}
    q = {"kernel_air": kernel_air(named), "untaint": {"rec": str(rec) if rec else None,
                                                     "keys": [list(d.key()) for d in todo]}}
    if not rec:
        q["lines"] = [[*k, line(x)] for k, x in {**named, **{d.key(): d for d in todo}}.items()
                      if x is not None]
    of = {}
    for d in todo:
        of.setdefault(d.key(), d)
    n = 0
    for pid, epoch, seq, kind, i, keep, before, bid in lean._run(q)["untaint"]:
        d = of.get((pid, epoch, seq))
        bs = (d.buffers, d.resources)[kind] if d is not None else ()
        b = bs[i] if i < len(bs) else None
        if b is None or b.buffer_id != bid or not b.extra.get("unordered") or stored(b) is None:
            continue
        b.data = sub(stored(b), 0, keep)
        if not before:
            b.data_before = None
        b.data_valid = True
        b.extra = {k: v for k, v in b.extra.items() if k != "unordered"}  # may be shared (replace())
        n += 1
    return n


def _binding_modes(d: Dispatch) -> Optional[tuple]:
    """(read-only binding indices, declared buffer binding indices, unused binding indices,
    can the kernel form a pointer from data?, binding indices declared read-only, buffer binding
    index -> element type name) of the kernel, from the AIR without running it (read-only: AIR
    `readonly` / kernel-arg access "read" / constant address space; a declared but unused
    argument, or one guarded by a [[function_constant]] that is false in this dispatch, counts
    as read-only; declared read-only: access "read" or constant address space only, what Metal's
    hazard tracking goes by). None when unknown. Buffers a dispatch can reach through stored GPU
    pointers are excluded by the callers (Lean's `HazardBind.pointerTargets`)."""
    if d is None or "(unsupported)" in (d.origin or ""):
        return None
    f = _air_facts(d)
    m = f and f["modes"]
    if not isinstance(m, dict):
        return None
    return (set(m["ro"]), set(m["declared"]), set(m["unused"]), f["forms_pointers"],
            set(m["declared_ro"]), {int(k): v for k, v in m["types"].items()})


def host_sync(d: Dispatch) -> bool:
    """The kernel uses atomics, fences, or coherent or volatile memory accesses: it may hand data
    to the CPU through a flag the CPU polls. Unknown -> True."""
    f = _air_facts(d)
    return f is None or f["host_sync"]


def declared_tg(d: Dispatch) -> Optional[set]:
    """The threadgroup argument indices the kernel declares and uses; None when unknown."""
    f = _air_facts(d)
    m = f and f["modes"]
    return set(m["tg_declared"]) if isinstance(m, dict) else None


def _forms_pointers(ll, kernel: str) -> bool:
    """Can `kernel` (or a function it calls) obtain a pointer other than by deriving it from its
    arguments, globals and allocas (a load of a pointer-typed value, `inttoptr`, an atomic or an
    external function returning one; HazardAir.formsPointers)? A kernel for which this is False
    can only touch the MTLBuffers bound at its buffer indices: a GPU address the recorder found
    in its bound bytes or setBytes blob is just data to it. Unknown -> True."""
    f = air_facts(ll, kernel)
    return f is None or f["forms_pointers"]


def kernel_extents(rec, notes: Optional[list] = None) -> dict:
    """{byte offset of a line of recording rec: [(position, index, lo, hi)]}: the bindings of
    `mx.fast.metal_kernel` launches that get the extent of the array passed for their parameter
    ("kernel-arg"), as Lean reads them from the pyhook's call marks (hazardcheck
    `kernel_extents`, Rec.attachKernelExtents, KernelExtent.rows_sound). When Lean cannot answer,
    none (a note says so): a missing extent only loses findings."""
    from ..errors import ToolError
    from . import lean
    try:
        rows = lean._run({"kernel_extents": str(rec)})["kernel_extents"]
    except ToolError as e:
        if notes is not None:
            notes.append(f"{rec}: the extents of custom-kernel arrays were not read: {e}")
        return {}
    out: dict = {}
    for at, k, i, lo, hi in rows:
        out.setdefault(at, []).append((k, i, lo, hi))
    return out
