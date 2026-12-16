"""Primitive and input-controllability labeling for DEFINITE OOB findings (#57 / B8).

For each `DEFINITE` out-of-bounds finding (`oob-read`, `oob-write`, `oob-tensor`, `oob-annotated`),
attaches:

* `details["primitive"]`: the OOB memory primitive (`device-oob-write`, `device-oob-read`,
  `threadgroup-oob-write`, `threadgroup-oob-read`, `setbytes-oob-read`, `tensor-oob-read`,
  `annotated-oob-read`).
* `details["input_controllable"]`: `True` iff perturbing a single input byte (in a bound buffer
  or `setBytes` argument) and re-running the witness threadgroup in Lean (`leaneval`) moves the
  fault address of the same `(kind, line)` to a different address. `False` otherwise.
* `details["input_controllable_witness"]`: present when `input_controllable` is `True`, naming
  the binding, byte offset, byte flip, and original vs perturbed fault addresses.

Never changes `finding.tier`.
"""
from __future__ import annotations

import copy
import re
from typing import Optional

from . import leanstageb
from .dispatch import DEFINITE, BufferBinding, BytesBinding, Dispatch, Finding
from .runopts import SemOptions

OOB_KINDS = ("oob-read", "oob-write", "oob-tensor", "oob-annotated")
_BUF_RE = re.compile(r"\bbuffer\((\d+)\)")


def primitive_of(f: Finding) -> str:
    """Classify the OOB memory primitive from a finding's kind and message/address."""
    if f.kind == "oob-tensor":
        return "tensor-oob-read"
    if f.kind == "oob-annotated":
        return "annotated-oob-read"
    op = "oob-write" if f.kind == "oob-write" else "oob-read"
    text = f"{f.address or ''} {f.message or ''}".lower()
    if "threadgroup" in text or "tg[" in text:
        return f"threadgroup-{op}"
    if "setbytes" in text:
        return f"setbytes-{op}"
    return f"device-{op}"


def _fault_buffer_index(f: Finding) -> Optional[int]:
    m = _BUF_RE.search(f"{f.address or ''} {f.message or ''}")
    return int(m.group(1)) if m else None


def _witness_tid(f: Finding, d: Dispatch) -> Optional[int]:
    """Linear thread id of `f.thread` = (tg, lid) if available."""
    t = f.thread
    if not t or len(t) < 2:
        return None
    tg, lid = t[0], t[1]
    tpt = d.threads_per_threadgroup or (1, 1, 1)
    try:
        gx = int(tg[0]) * int(tpt[0]) + int(lid[0])
        return gx if gx >= 0 else None
    except (TypeError, ValueError, IndexError):
        return None


def _candidate_probes(d: Dispatch, f: Finding, max_probes: int) -> list[tuple[str, int, int]]:
    """Ordered single-byte perturbation probes `(kind, binding_index, byte_offset)`."""
    probes: list[tuple[str, int, int]] = []
    seen: set[tuple[str, int, int]] = set()

    def add(kind: str, idx: int, off: int, length: int) -> None:
        if 0 <= off < length and (kind, idx, off) not in seen and len(probes) < max_probes:
            seen.add((kind, idx, off))
            probes.append((kind, idx, off))

    # 1. setBytes arguments (scalars / strides / offsets often live here)
    for ba in d.bytes_args or ():
        data = ba.data
        if not data:
            continue
        n = len(data)
        for off in range(0, min(n, 64), 4):
            add("bytes", ba.index, off, n)

    # 2. Input buffers with snapshot data (prioritize non-faulting buffers first, e.g. index arrays)
    fault_idx = _fault_buffer_index(f)
    tid = _witness_tid(f, d)
    bufs = [b for b in (d.buffers or ()) if b.data]
    bufs.sort(key=lambda b: (1 if b.index == fault_idx else 0, len(b.data or b""), b.index))
    for b in bufs:
        data = b.data
        if not data:
            continue
        n = len(data)
        if tid is not None:
            for stride in (4, 8, 2, 1):
                add("buffer", b.index, tid * stride, n)
        for off in range(0, min(n, 32), 4):
            add("buffer", b.index, off, n)

    return probes


def _clone_with_flipped_byte(d: Dispatch, kind: str, idx: int, off: int) -> tuple[Dispatch, int, int]:
    """Return `(perturbed_dispatch, old_byte, new_byte)` changing exactly 1 byte."""
    if kind == "bytes":
        new_ba = []
        old_b = new_b = 0
        for ba in d.bytes_args:
            if ba.index == idx and ba.data and 0 <= off < len(ba.data):
                buf = bytearray(ba.data)
                old_b = buf[off]
                new_b = old_b ^ 0x01
                buf[off] = new_b
                new_ba.append(BytesBinding(index=ba.index, data=bytes(buf)))
            else:
                new_ba.append(ba)
        d2 = copy.copy(d)
        d2.bytes_args = new_ba
        return d2, old_b, new_b

    new_bufs = []
    old_b = new_b = 0
    for b in d.buffers:
        if b.index == idx and b.data and 0 <= off < len(b.data):
            buf = bytearray(b.data)
            old_b = buf[off]
            new_b = old_b ^ 0x01
            buf[off] = new_b
            b2 = copy.copy(b)
            b2.data = bytes(buf)
            new_bufs.append(b2)
        else:
            new_bufs.append(b)
    d2 = copy.copy(d)
    d2.buffers = new_bufs
    return d2, old_b, new_b


def check_finding(f: Finding, d: Dispatch, ll: str, *, max_probes: int = 20,
                  probe_timeout: float = 2.0) -> dict:
    """Test whether perturbing a single input byte moves the fault address of `f` on its witness
    threadgroup. Returns a dict of additive `details` fields (`primitive`, `input_controllable`,
    and optionally `input_controllable_witness`). Never alters `f.tier`."""
    prim = primitive_of(f)
    out: dict = {"primitive": prim, "input_controllable": False}
    if not ll or f.thread is None or f.address is None:
        return out
    try:
        tg = tuple(int(x) for x in f.thread[0])
    except (TypeError, ValueError, IndexError):
        return out
    orig_addr = f.address
    opt = SemOptions(time_limit=probe_timeout)
    for kind, idx, off in _candidate_probes(d, f, max_probes):
        d2, old_b, new_b = _clone_with_flipped_byte(d, kind, idx, off)
        try:
            res = leanstageb.run_dispatch(str(ll), d2, tg_sample=[tg], options=opt)
        except Exception:  # noqa: BLE001 - best-effort advisory label only
            continue
        for f2 in res.findings:
            if (f2.kind == f.kind and f2.line == f.line
                    and f2.address is not None and f2.address != orig_addr):
                out["input_controllable"] = True
                out["input_controllable_witness"] = {
                    "binding": f"{'setBytes' if kind == 'bytes' else 'buffer'}({idx})",
                    "byte_offset": off,
                    "original_byte": old_b,
                    "perturbed_byte": new_b,
                    "original_address": orig_addr,
                    "perturbed_address": f2.address,
                }
                return out
    return out


def label_oob(findings: list[Finding], dispatches: list[Dispatch], reports: list, *,
              max_findings: int = 16, max_probes: int = 20) -> None:
    """Attach `primitive` and `input_controllable` labels to every `DEFINITE` OOB finding in
    `findings` (without changing any finding's tier)."""
    by_key = {d.key(): d for d in dispatches}
    ll_by_key = {r.dispatch.key(): r.ll for r in reports if getattr(r, "ll", None)}
    checked = 0
    for f in findings:
        if f.tier != DEFINITE or f.kind not in OOB_KINDS:
            continue
        det = dict(f.details or {})
        det["primitive"] = primitive_of(f)
        if checked < max_findings and f.witness is not None:
            d = by_key.get(f.witness)
            ll = ll_by_key.get(f.witness)
            if d is not None and ll:
                det.update(check_finding(f, d, ll, max_probes=max_probes))
                checked += 1
            else:
                det.setdefault("input_controllable", False)
        else:
            det.setdefault("input_controllable", False)
        f.details = det
