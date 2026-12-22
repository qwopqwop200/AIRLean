"""Custom and JIT kernel identity check.

Reads `airlean:kcall` marks written by `pyhook` (`torch.mps.compile_shader`,
`mx.fast.metal_kernel`) from `<rec>.meta.jsonl` and checks whether the Metal pipeline
source of the dispatched kernel actually contains the source passed to the call.

Lean (`verdictcheck` `op="kernel-identity"`, `AIRLean.Verdict.KernelIdentity`) decides
the verdict:

* `DEFINITE`: eager call with an unambiguous single-dispatch bracket `[s0, s1)`, non-Apple
  pipeline, both sources present, and the pipeline source does not contain the call's source.
* `SUSPECT`: mismatch under lazy evaluation (`mx.fast.metal_kernel`), overlapping/multi-dispatch
  mark bracket, or Apple pipeline.
* No finding (`clean`): pipeline source contains the call's source, or either source is absent,
  or (under lazy evaluation) the dispatched pipeline matches any pending call for that kernel.
"""
from __future__ import annotations

import json
import re
from pathlib import Path

from airlean.dispatch import DEFINITE, SUSPECT, Finding
from airlean.engine.pipeline import apple_origin
from airlean.lean import verdict
from airlean.record.reader import iter_meta

_PREFIX = "airlean:kcall "
_ORIGIN_RE = re.compile(r"pid=(\d+)\s+seq=(\d+)")


def _pid_epoch_seq(d) -> tuple[int, int, int] | None:
    epoch = int(getattr(d, "epoch", 0) or 0)
    m = _ORIGIN_RE.search(getattr(d, "origin", "") or "")
    if m:
        return int(m.group(1)), epoch, int(m.group(2))
    pid = getattr(d, "pid", None)
    seq = getattr(d, "seq", None)
    if pid is not None and seq is not None:
        return int(pid), epoch, int(seq)
    return None


def _pipeline_source(d) -> str:
    extra = getattr(d, "extra", None) or {}
    return str(extra.get("original_source") or getattr(d, "source", None) or "")


def _pipeline_kernel(d) -> str:
    extra = getattr(d, "extra", None) or {}
    return str(extra.get("original_kernel") or getattr(d, "kernel", None) or "")


def _matches_lazy_kernel(kernel: str, name: str) -> bool:
    if not name:
        return False
    return (kernel == name
            or kernel == f"custom_kernel_{name}"
            or kernel.startswith(f"custom_kernel_{name}_"))


def findings(rec: str | Path, dispatches: list) -> list[Finding]:
    """Return `kernel-identity-mismatch` findings for recorded `airlean:kcall` marks."""
    if not rec or not dispatches:
        return []
    meta_path = Path(str(rec) + ".meta.jsonl")
    if not meta_path.is_file():
        return []

    eager_calls: list[dict] = []
    lazy_calls: list[dict] = []
    for m in iter_meta(rec):
        if m.get("phase") != "mark":
            continue
        label = m.get("label") or ""
        if not isinstance(label, str) or not label.startswith(_PREFIX):
            continue
        try:
            payload = json.loads(label[len(_PREFIX):])
        except ValueError:
            continue
        if not isinstance(payload, dict) or not payload.get("source"):
            continue
        entry = dict(payload)
        entry["pid"] = int(m.get("pid", 0))
        entry["epoch"] = int(m.get("epoch", 0))
        entry["seq"] = int(m.get("seq", 0))
        if entry.get("lazy"):
            lazy_calls.append(entry)
        elif isinstance(entry.get("s0"), int) and isinstance(entry.get("s1"), int):
            eager_calls.append(entry)

    if not eager_calls and not lazy_calls:
        return []

    by_pid_epoch: dict[tuple[int, int], list[tuple[int, object]]] = {}
    for d in dispatches:
        pes = _pid_epoch_seq(d)
        if pes is None:
            continue
        by_pid_epoch.setdefault((pes[0], pes[1]), []).append((pes[2], d))
    for items in by_pid_epoch.values():
        items.sort(key=lambda x: x[0])

    out: list[Finding] = []
    seen: set[tuple] = set()

    # 1. Eager calls (e.g. torch.mps.compile_shader): bracketed [s0, s1)
    by_pe_eager: dict[tuple[int, int], list[dict]] = {}
    for c in eager_calls:
        by_pe_eager.setdefault((c["pid"], c["epoch"]), []).append(c)

    for pe, calls in by_pe_eager.items():
        pid_ds = by_pid_epoch.get(pe, [])
        if not pid_ds:
            continue
        for idx, c in enumerate(calls):
            s0, s1 = int(c["s0"]), int(c["s1"])
            if s1 <= s0:
                continue
            overlapped = any(
                j != idx and int(o["s0"]) < s1 and s0 < int(o["s1"])
                for j, o in enumerate(calls)
            )
            bracket = [d for seq, d in pid_ds if s0 <= seq < s1]
            if not bracket:
                continue
            ambiguous = overlapped or bool(c.get("concurrent")) or len(bracket) != 1
            for d in bracket:
                psrc = _pipeline_source(d)
                if not psrc:
                    continue
                dedup = ("eager", d.key(), c.get("name") or "", c["source"][:120])
                if dedup in seen:
                    continue
                seen.add(dedup)
                is_apple = bool(apple_origin(d))
                ans = verdict.decide("the kernel identity check", {
                    "op": "kernel-identity",
                    "kernel": d.kernel,
                    "expected_source": c["source"],
                    "pipeline_source": psrc,
                    "lazy": False,
                    "ambiguous": ambiguous,
                    "apple": is_apple,
                    "dispatches_in_call": len(bracket),
                })
                tstr = str(ans.get("tier") or "clean").lower()
                if tstr == "clean":
                    continue
                tier = DEFINITE if tstr == DEFINITE else SUSPECT
                why = str(ans.get("why") or "")
                out.append(Finding(
                    kind="kernel-identity-mismatch",
                    tier=tier,
                    kernel=d.kernel,
                    dispatch_origin=d.origin,
                    message=(f"dispatched pipeline '{d.kernel}' ({c.get('api', 'custom')}) "
                             f"does not contain the source passed to call '{c.get('name', '')}': {why}"),
                    details={
                        "source": "kernel-identity",
                        "api": c.get("api", ""),
                        "call_name": c.get("name", ""),
                        "lazy": False,
                        "ambiguous": ambiguous,
                        "dispatches_in_call": len(bracket),
                        "apple_code": is_apple,
                        "lean": f"verified: verdictcheck kernel-identity ({why})",
                    },
                ))

    # 2. Lazy calls (e.g. mx.fast.metal_kernel): never DEFINITE; no false finding on reordering/deferred eval
    if lazy_calls:
        lazy_by_pe_name: dict[tuple[tuple[int, int], str], list[dict]] = {}
        for c in lazy_calls:
            nm = str(c.get("name") or "")
            if nm:
                lazy_by_pe_name.setdefault(((c["pid"], c["epoch"]), nm), []).append(c)
        for pe, pid_ds in by_pid_epoch.items():
            names = [nm for (p_ep, nm) in lazy_by_pe_name if p_ep == pe]
            if not names:
                continue
            for seq, d in pid_ds:
                psrc = _pipeline_source(d)
                if not psrc:
                    continue
                matched_names = [nm for nm in names if _matches_lazy_kernel(_pipeline_kernel(d), nm)]
                if not matched_names:
                    continue
                pending = [
                    c for nm in matched_names
                    for c in lazy_by_pe_name[(pe, nm)]
                    if int(c["seq"]) <= seq
                ]
                if not pending:
                    continue
                # If the dispatched pipeline source contains ANY pending call's source for this
                # kernel name, lazy reordering / batching / deferred eval is clean.
                if any(c["source"] in psrc for c in pending):
                    continue
                is_apple = bool(apple_origin(d))
                matched_clean = False
                last_ans: dict | None = None
                for cand in pending:
                    ans = verdict.decide("the kernel identity check", {
                        "op": "kernel-identity",
                        "kernel": d.kernel,
                        "expected_source": cand["source"],
                        "pipeline_source": psrc,
                        "lazy": True,
                        "ambiguous": True,
                        "apple": is_apple,
                        "dispatches_in_call": 1,
                    })
                    if str(ans.get("tier") or "clean").lower() == "clean":
                        matched_clean = True
                        break
                    last_ans = ans
                if matched_clean:
                    continue
                c = pending[-1]
                dedup = ("lazy", d.key(), c.get("name") or "")
                if dedup in seen:
                    continue
                seen.add(dedup)
                why = str((last_ans or {}).get("why") or "")
                out.append(Finding(
                    kind="kernel-identity-mismatch",
                    tier=SUSPECT,
                    kernel=d.kernel,
                    dispatch_origin=d.origin,
                    message=(f"dispatched pipeline '{d.kernel}' ({c.get('api', 'metal_kernel')}) "
                             f"does not contain any pending call source for '{c.get('name', '')}': {why}"),
                    details={
                        "source": "kernel-identity",
                        "api": c.get("api", ""),
                        "call_name": c.get("name", ""),
                        "lazy": True,
                        "ambiguous": True,
                        "dispatches_in_call": 1,
                        "apple_code": is_apple,
                        "lean": f"verified: verdictcheck kernel-identity ({why})",
                    },
                ))
    return out
