"""Variant query generator driven by Lean identity-sentinel lint leads.

The Lean lint (`verdictcheck` `sentinel-leads`, `lean/AIRLean/Verdict/SentinelLint.lean`) emits
SUSPECT leads whenever a float max/min reduction is seeded with a large finite constant instead of
+-inf. This module turns each lead into concrete inputs whose every element in a row lies strictly
beyond that finite sentinel, and hands them to the existing fuzz `Triage` gate so Lean `fuzzcheck`
and `verdictcheck` decide confirmation.
"""
from __future__ import annotations

import math
from pathlib import Path

import numpy as np

from . import dtypes as D
from .opbase import Case

_FKIND_TO_DTYPE = {
    "half": "float16",
    "bfloat": "bfloat16",
    "float": "float32",
    "double": "float32",
}


def beyond_sentinel(sentinel: float, direction: str, dtype: str) -> float | None:
    """Return a finite value representable in `dtype` strictly beyond `sentinel` (smaller than
    `sentinel` for `direction == "max"`, larger for `"min"`). Prefers an exact power of two so the
    value rounds identically across float32 / bfloat16 / float16 when in range."""
    if not math.isfinite(sentinel):
        return None
    mx = float(D.max_finite(dtype))
    mag = abs(sentinel)
    if direction == "max":
        if sentinel >= 0 or -mx >= sentinel:
            return None
        exp = math.floor(math.log2(mag)) + 1 if mag > 0 else 14
        cand = -float(2 ** exp)
        if cand < sentinel and abs(cand) <= mx:
            return cand
        return -mx if -mx < sentinel else None
    if direction == "min":
        if sentinel <= 0 or mx <= sentinel:
            return None
        exp = math.floor(math.log2(mag)) + 1 if mag > 0 else 14
        cand = float(2 ** exp)
        if cand > sentinel and cand <= mx:
            return cand
        return mx if mx > sentinel else None
    return None


def _dtype_for_lead(lead) -> str:
    det = getattr(lead, "details", None) or {}
    k = (getattr(lead, "kernel", "") or "").lower()
    if "bfloat" in k or "bf16" in k:
        return "bfloat16"
    if "half" in k or "fp16" in k or "f16" in k:
        return "float16"
    return _FKIND_TO_DTYPE.get(det.get("fkind", "float"), "float32")


def cases_for_lead(lead, lib: str = "torch", dtype: str | None = None) -> list[Case]:
    """Build targeted variant `Case`s whose rows all lie strictly beyond a `sentinel-leads` finding."""
    det = getattr(lead, "details", None) or {}
    if det.get("rule") != "identity-sentinel":
        return []
    direction = det.get("dir", "")
    sentinel = det.get("sentinel")
    if sentinel is None or not math.isfinite(float(sentinel)):
        return []
    dt = dtype or _dtype_for_lead(lead)
    target = beyond_sentinel(float(sentinel), direction, dt)
    if target is None:
        return []
    kname = (getattr(lead, "kernel", "") or "").lower()
    out: list[Case] = []
    if direction == "max" and ("sdpa" in kname or "attn" in kname or "attention" in kname):
        # Decode-shaped SDPA (qL=1, kL=1024, Dh=64) with identically zero Q/K and uniform additive
        # mask `target < sentinel`: every score is exact `0 + target = target`, so a correct kernel
        # returns `mean(V) = 2.5` while a kernel padded with `sentinel` returns 0.
        q = np.zeros((1, 2, 1, 64), dtype=np.float32)
        k = np.zeros((1, 2, 1024, 64), dtype=np.float32)
        v = np.full((1, 2, 1024, 64), 2.5, dtype=np.float32)
        m = np.full((1, 2, 1, 1024), target, dtype=np.float32)
        out.append(Case(
            "sdpa", lib, dt, {"q": q, "k": k, "v": v, "m": m},
            params={"scale": 0.125, "mask": "additive"},
            tag=f"sentinel-variant:{direction}:{sentinel:g}"))
    elif direction == "max":
        x = np.full((2, 1024), target, dtype=np.float32)
        out.append(Case(
            "max", lib, dt, {"x": x},
            params={"axis": -1, "keepdims": False},
            tag=f"sentinel-variant:{direction}:{sentinel:g}"))
    elif direction == "min":
        x = np.full((2, 1024), target, dtype=np.float32)
        out.append(Case(
            "min", lib, dt, {"x": x},
            params={"axis": -1, "keepdims": False},
            tag=f"sentinel-variant:{direction}:{sentinel:g}"))
    return out


def leads_from_dispatches(dispatches, index=None) -> list:
    """Run Lean `sentinel-leads` on every unique kernel in `dispatches`; return SUSPECT leads."""
    from airlean.engine.pipeline import ll_for_dispatch

    from ..air.lint import sentinel_leads

    seen: set[tuple] = set()
    leads: list = []
    for d in dispatches:
        ll, _ = ll_for_dispatch(d, index)
        if ll is None:
            continue
        key = (str(ll), d.kernel)
        if key in seen:
            continue
        seen.add(key)
        try:
            got = sentinel_leads(Path(ll).read_text(), d.kernel)
        except (OSError, ValueError):
            continue
        for fs in got.values():
            leads.extend(fs)
    return leads


def run_variant_cases(cases: list[Case], lib: str, outdir: str) -> list[dict]:
    """Evaluate derived variant `Case`s through the existing fuzz `Triage` gate."""
    from airlean.lean import seal

    from . import ops
    from .runner import evaluate, finalize_fuzz_record
    from .triage import Triage, candidate

    reg = ops.registry()
    tri = Triage(outdir, log=lambda _s: None)
    recs: list[dict] = []
    with seal.ensure_session() as (seal_log, _owned):
        for case in cases:
            spec = reg.get((lib, case.op))
            if spec is None:
                continue
            res = evaluate(spec, case)
            if res.ref_error:
                continue
            c = candidate(res.mismatches) if not res.error else None
            if not (res.error or c is not None):
                continue
            rec = tri.run(spec, case, res)
            if rec is not None:
                finalize_fuzz_record(rec, seal_log, source="fuzz")
                recs.append(rec)
    return recs
