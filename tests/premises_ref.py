"""Premises of CONFIRMED that Python decided before Lean did, kept as the reference
tests/lean/test_lean_premises.py compares verdictcheck with (lean/AIRLean/Verdict/AirFacts.lean,
Replays.lean); `gpucheck._uses_atomics`, the text test of the `.ll` file that decided whether
the nondeterminism repeats run, is stage_d_ref.uses_atomics_text:

  * `validation_verdict`: `analyze._validation_verdict` with the gate of `triage_suspects` (c);
  * `fill_observed`: what `gpucheck.neighbour_fill` concluded from its four runs;
  * `live_tier`: `live.findings`' tier of one parsed report.
"""
from __future__ import annotations

import re

from airlean.dispatch import CONFIRMED, SUSPECT, Dispatch

_OOB = ("oob-read", "oob-write")


def inputs_exact(d: Dispatch) -> bool:
    """`analyze._inputs_exact`."""
    ids = {b.buffer_id for b in d.buffers}
    return all(b.exact() for b in d.buffers) and all(r.exact() for r in d.pointer_targets()) and \
        all(t.get("type") == 2 and t.get("buffer") in ids for t in (d.extra or {}).get("textures") or ())


def triage_applies(f, d: Dispatch) -> bool:
    """`triage_suspects` (c) runs the validation replay for f (with a GPU)."""
    m = re.match(r"buffer\((\d+)\)", str((f.details or {}).get("alloc", "")))
    return f.kind in ("oob-read", "oob-write") and inputs_exact(d) and bool(m) \
        and d.buffer(int(m.group(1))) is not None


def validation_verdict(f, d: Dispatch, status: str, msgs: list, sure: bool) -> str | None:
    """`analyze._validation_verdict` after the replay: 'confirmed' | 'clean' | None."""
    from airlean.gpu.check import _parse_validation, about
    if not triage_applies(f, d):
        return None
    det = f.details or {}
    b = d.buffer(int(re.match(r"buffer\((\d+)\)", str(det.get("alloc", ""))).group(1)))
    if status == "validation" and sure:
        want = "store" if f.kind == "oob-write" else "load"
        off = det.get("offset")
        others = [o for o in d.buffers + d.pointer_targets()
                  if o is not b and not (o.buffer_id and o.buffer_id == b.buffer_id)]
        for v in _parse_validation(msgs):
            spaces = v["space"].split("/")
            device = bool(spaces) and all(s in ("device", "constant") for s in spaces)
            if v["op"] == want and device and about(v, d) and v["offset"] is not None and off is not None \
                    and v["offset"] in (off, off + (b.offset or 0)) \
                    and not any(v["offset"] + o.offset >= max(o.alloc_length or 0, o.offset + o.length)
                                for o in others):
                return "confirmed"
        return None
    if status == "ok":
        off, n, size = det.get("offset"), det.get("bytes") or 1, det.get("size")
        whole = max(b.alloc_length or 0, b.offset + b.length)
        if off is not None and size is not None and size >= whole and (off < 0 or off + n > size):
            return "clean"
    return None


def fill_applies(b, offset: int, nbytes: int) -> bool:
    """`neighbour_fill`'s checks before its runs (without the size limit FILL_MAX_PAD)."""
    return b.exact() and (b.alloc_length or 0) <= b.offset + b.length and offset >= b.length and nbytes > 0


def fill_observed(write: bool, nbytes: int, runs: list, sentinels=(0xA5, 0x5A)) -> dict:
    """`neighbour_fill`'s conclusion from runs (own bytes, claimed bytes, other buffers) of fills
    A, B, A, B."""
    a1, b1 = runs[:2]
    if write:
        return {"observed": a1[1] != bytes([sentinels[0]]) * nbytes or b1[1] != bytes([sentinels[1]]) * nbytes}
    out = [(x[0], x[2]) for x in runs]
    stable = out[0] == out[2] and out[1] == out[3]
    differs = out[0] != out[1]
    return {"observed": stable and differs, "stable": stable, "differs": differs}


def live_tier(order: int, kind: str, apple: bool, codes: set) -> str:
    """`live.findings`' tier of a parsed report of kind `kind`, the `order`-th of the run."""
    return CONFIRMED if order == 0 and kind in _OOB and not apple and len(codes) == 1 else SUSPECT
