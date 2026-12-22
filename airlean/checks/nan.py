"""Where a NaN or Inf comes from, and other model-level triage aids.

These are leads for a person, never findings: nothing here changes a tier or the exit code of
`check` / `analyze`. A NaN that is a library bug becomes CONFIRMED only through the fuzzer's GPU
re-run rule (airlean/fuzz/triage.py, Triage.run: 3 of 3 runs, the CPU passes, a fresh process).

* `dispatch_origin(rec)` (`airlean nan-origin`): per process image, the first dispatch whose
  inputs are exact and finite and whose output has NaN or Inf. Element types come from the
  kernel's AIR (argument types; a store-only output of unknown type takes the one float type
  the kernel stores), never from a guess, so Apple code (no AIR without --apple-air) and
  byte buffers of unknown type are not judged. The output is read from the after-snapshot of
  the command buffer when no later dispatch or blit of it overwrites the binding's byte range,
  else from the exact snapshot of the next dispatch that reads that byte range (following
  recorded blit copies from `<rec>.events.jsonl` and matching sub-allocated pooled buffers by
  byte interval rather than buffer id alone). A binding without a buffer id is read only from
  the after-snapshot, and only when its dispatch is the last of the command buffer.
  Only elements whose bytes changed count when the dispatch's own snapshot of that binding is
  exact. Every binding the kernel may read (all but write-only ones; constant-space structs are
  host parameters and are not checked) must be exact and finite, or the dispatch is not
  named: a NaN that came in through an input is not born there. Each image entry also carries
  `lineage`, the multi-hop compute and blit propagation chain forward from the origin.
* `nan_births(d)` (`--instr`): the origin dispatch run again in the Lean evaluator on its exact
  inputs (`leaneval --births`), naming the first instructions that make NaN or Inf from finite
  operands and, for arithmetic, conversions, sqrt and fma, the cause (0/0, division or
  remainder by zero, square root of a negative, overflow); a NaN that IEEE arithmetic cannot
  make from finite operands (from fadd, say) is a tool failure.
* `compare_modules(model, *args)`: per-layer localisation of "MPS differs from CPU" for a
  PyTorch model: each leaf module runs again on the CPU with the inputs it got on the device,
  so a difference is the module's own and not one it inherited.
* `slice_minimise(x, fails)`: the smallest slice of an input along each axis that still fails.
* `NanWatch`: a training NaN watch, one finite check per step on the loss, the gradients and the
  parameters, with an optional checkpoint of the step before.

The origin rule, the NaN and Inf counts of the snapshots and the causes are decided by Lean
(`nancheck` (`airlean-bin`), airlean.lean.nan, lean/AIRLean/Nan/), and Lean searches the instructions;
Python reads the snapshots and sends their bytes. What else is Python here is no rule:
`binding_kinds` sorts the element types the AIR declares, as Lean reads them (`airinfo.kernel`;
an unknown type is not judged), `compare_modules`, `slice_minimise` and `NanWatch` run PyTorch
and report numbers for a person (a difference above the caller's tolerances, the smallest
failing slice, the first step with a non-finite value) without deciding anything.
"""
from __future__ import annotations

import base64
import json
import math
import numbers
from collections.abc import Callable
from pathlib import Path

from airlean.dispatch import Dispatch

FLOATS = ("float", "half", "bfloat", "fp8_e4m3", "fp8_e5m2", "fp8_ue8m0", "fp4_e2m1")     # float & OCP packed-float formats
INT, PARAM = "int", "param"


# =========================================================================== element types

def binding_kinds(info: dict) -> dict:
    """buffer index -> (kind, access, address space) of a kernel's buffer arguments, from Lean's
    reading of its AIR (`airinfo.kernel`). kind: 'float' | 'half' | 'bfloat' | 'fp8_e4m3' |
    'fp8_e5m2' | 'fp8_ue8m0' | 'fp4_e2m1'; INT (integer or
    bool elements: never NaN); PARAM (a struct in the constant address space: host parameters,
    not checked); None (unknown). A device argument of unknown type that the kernel may write
    takes the one float type every device store of the kernel has (`store_kind`), if any."""
    out = {}
    for ka in info["args"]:
        if ka["kind"] != "buffer" or ka["location_index"] is None:
            continue
        if ka["elem"] is not None:
            kind = ka["elem"]
        elif ka["address_space"] == 2:
            kind = PARAM
        elif ka["access"] in ("read_write", "write"):
            kind = info["store_kind"]
        else:
            kind = None
        out[ka["location_index"]] = (kind, ka["access"], ka["address_space"])
    return out


def count(kind: str, raw: bytes, changed_from: bytes | None = None) -> tuple:
    """(NaN count, Inf count, first counted element's bits, its bits before or None) among the
    `kind` elements of `raw`; with changed_from (the bytes before), only elements whose bits
    differ from it. Lean counts (nancheck `nonfinite`, lean/AIRLean/Nan/Count.lean)."""
    import tempfile

    from airlean.lean import nan as nanlean
    with tempfile.TemporaryDirectory(prefix="airlean-nan-") as tmp:
        files = []
        for name, x in (("data", raw), ("before", changed_from)):
            if x is not None:
                Path(tmp, name).write_bytes(bytes(x))
            files.append(None if x is None else str(Path(tmp, name)))
        (a,) = nanlean.ask([{"op": "nonfinite", "kind": kind, "data": files[0], "before": files[1]}])
    return a["nan"], a["inf"], a["new"], a["old"]


def nonfinite(kind: str, raw: bytes, changed_from: bytes | None = None) -> tuple:
    """(NaN count, Inf count) of `count`."""
    return count(kind, raw, changed_from)[:2]


# =========================================================================== dispatch level

def _span(b) -> tuple | None:
    """(start, bytes): the bytes of b's MTLBuffer its snapshot holds, from byte `start`."""
    if b.data is None:
        return None
    if b.offset and b.data_before is not None and len(b.data_before) == b.offset:
        return 0, b.data_before + b.data
    return b.offset, b.data


def _window(span: tuple | None, lo: int, hi: int) -> bytes | None:
    """Bytes [lo, hi) of an MTLBuffer from a _span, None when it does not cover them."""
    if span is None:
        return None
    start, data = span
    if lo < start or hi > start + len(data):
        return None
    return data[lo - start:hi - start]


def _region(b) -> tuple:
    """[lo, hi) of b's MTLBuffer the binding shows, cut to the host tensor's extent if known."""
    lo, hi = b.offset, b.offset + b.length
    if b.extent:
        lo, hi = max(lo, b.extent[0]), min(hi, b.extent[1])
    return lo, max(lo, hi)


class _After:
    """The after-snapshots of a recording (`<rec>.after.jsonl`), read one line at a time by
    byte offset: they can be as large as the recording."""

    def __init__(self, rec):
        from airlean.record.reader import open_store, read_lines
        self.rec = rec
        self.path = Path(str(rec) + ".after.jsonl")
        self.at: dict = {}
        self._store = None
        self._store_open = False
        self._open_store = open_store
        if self.path.exists():
            for _no, r, at in read_lines(self.path, [], offsets=True):
                key = (r.get("pid", 0), r.get("epoch", 0), r.get("seq"))
                self.at.setdefault(key, {})[r.get("index")] = at

    def get(self, key, index) -> bytes | None:
        at = self.at.get(key, {}).get(index)
        if at is None:
            return None
        with open(self.path, "rb") as f:
            f.seek(at)
            r = json.loads(f.readline())
        if r.get("status", 4) != 4:     # 4: completed
            return None
        if r.get("blob") is not None:
            if not self._store_open:
                self._store = self._open_store(self.rec, [])
                self._store_open = True
            if self._store is None:
                return None
            bid = bytes.fromhex(r["blob"])
            return self._store.read(bid, 0, self._store.size(bid))
        if r.get("data") is None:
            return None
        return base64.b64decode(r["data"])


def _types(d: Dispatch, cache: dict) -> dict | None:
    """binding_kinds of d's kernel from its AIR (cached by code); None without AIR."""
    from airlean.engine.pipeline import code_id, linked_ll_for_dispatch
    from airlean.errors import ToolError
    from airlean.lean import airinfo
    from airlean.lean.exe import Mismatch
    k = (code_id(d), d.kernel)
    if k not in cache:
        try:
            ll, _how = linked_ll_for_dispatch(d, None)
            cache[k] = binding_kinds(airinfo.kernel(ll, d.kernel)) if ll else None
        except (ToolError, Mismatch):
            raise
        except Exception:  # noqa: BLE001 - this kernel is not judged
            cache[k] = None
    return cache[k]


def _observe(d: Dispatch, kinds: dict, observe: Callable) -> list:
    """What dispatch d (with snapshots) shows, per binding (the origin rule's observations,
    lean/AIRLean/Nan/Origin.lean `Bind`): [index, kind, access, exact, NaN count, Inf count of
    the exact input, output] with output None or [NaN count, Inf count, first changed NaN/Inf
    element's bits after, before (None without an exact input), where it was seen]."""
    obs = []
    for b in d.buffers:
        kind, access, _space = kinds.get(b.index, (None, None, None))
        if kind == PARAM:
            obs.append([b.index, kind, access, False, 0, 0, None])
            continue
        lo, hi = _region(b)
        before = _window(_span(b), lo, hi) if b.exact() else None
        n_in = nonfinite(kind, before) if kind in FLOATS and before is not None and access != "write" \
            else (0, 0)
        out = None
        if access in ("read_write", "write") and kind in FLOATS:
            seen, via = observe(b, lo, hi)
            if seen is not None:
                out = [*count(kind, seen, before), via]
        obs.append([b.index, kind, access, before is not None, *n_in, out])
    return obs


def _origin(images: list) -> list:
    """nancheck's origin rule (lean/AIRLean/Nan/Origin.lean `origin`) on each process image's
    launches in recording order, each (seq, why not judged or None, observations): {"judged",
    "origin", "first_output", "first_input"}, the last three None or [seq, {"outputs",
    "inputs_bad", "inputs_nan"}]."""
    from airlean.lean import nan as nanlean
    return nanlean.ask([{"op": "origin", "launches": [{"seq": s, "skip": k, "binds": o} for s, k, o in ls]}
                        for ls in images])


def _overlaps(lo1: int, hi1: int, lo2: int, hi2: int) -> bool:
    return lo1 < hi2 and lo2 < hi1


def _read_timeline_events(rec) -> dict:
    """Read dispatch and blit events from `<rec>.events.jsonl`, grouped by `(pid, epoch)`."""
    from airlean.record.reader import read_lines
    path = Path(str(rec) + ".events.jsonl")
    if not path.exists():
        return {}
    by_image: dict = {}
    for _no, r in read_lines(path, []):
        ev = r.get("ev")
        if ev not in ("dispatch", "blit"):
            continue
        img = (r.get("pid", 0), r.get("epoch", 0))
        by_image.setdefault(img, []).append(r)
    for evs in by_image.values():
        if all(isinstance(r.get("n"), int) for r in evs):
            evs.sort(key=lambda r: r["n"])
    return by_image


def _build_timeline(xs: list, raw_events: list) -> tuple[list, dict]:
    """Unified ordered list of compute dispatches and blits for one process image, plus
    `seq -> timeline index`."""
    seq_set = {d.seq for d in xs}
    timeline: list = []
    pos_of_seq: dict = {}
    if raw_events:
        for r in raw_events:
            ev = r.get("ev")
            if ev == "dispatch":
                seq = r.get("seq")
                if seq in seq_set and seq not in pos_of_seq:
                    pos_of_seq[seq] = len(timeline)
                    timeline.append(("dispatch", seq, r.get("cb", 0)))
            elif ev == "blit":
                src = r.get("src") or [None, 0]
                dst = r.get("dst") or [None, 0]
                src_bid = src[0] if isinstance(src, (list, tuple)) and src else None
                dst_bid = dst[0] if isinstance(dst, (list, tuple)) and dst else None
                timeline.append((
                    "blit",
                    str(r.get("op", "copy")),
                    src_bid or "",
                    int(r.get("src_off", 0) or 0),
                    dst_bid or "",
                    int(r.get("dst_off", 0) or 0),
                    int(r.get("size", 0) or 0),
                    r.get("cb", 0),
                ))
    for d in xs:
        if d.seq not in pos_of_seq:
            pos_of_seq[d.seq] = len(timeline)
            timeline.append(("dispatch", d.seq, d.command_buffer))
    return timeline, pos_of_seq


def _may_write_region(d: Dispatch, bid: str, lo: int, hi: int, types: dict) -> bool:
    """True when dispatch `d` binds `bid` at an interval overlapping `[lo, hi)` with write or
    unknown access."""
    if not bid or lo >= hi:
        return False
    overlapping = [b for b in d.buffers if b.buffer_id == bid and _overlaps(*_region(b), lo, hi)]
    if not overlapping:
        return False
    kinds = _types(d, types)
    if kinds is None:
        return True
    return any(kinds.get(b.index, (None, None, None))[1] != "read" for b in overlapping)


def _after_valid_for_region(timeline: list, start_pos: int, cb, bid: str, lo: int, hi: int,
                            seq_map: dict, types: dict) -> bool:
    """True when no later operation in command buffer `cb` overwrites `(bid, [lo, hi))`."""
    for item in timeline[start_pos + 1:]:
        if item[0] == "dispatch":
            _, eseq, ecb = item
            if ecb != cb:
                continue
            if not bid:
                return False
            e = seq_map.get(eseq)
            if e is not None and _may_write_region(e, bid, lo, hi, types):
                return False
        else:
            _, _op, _sbid, _soff, dbid, doff, size, bcb = item
            if bcb != cb or size <= 0:
                continue
            if not bid or not dbid:
                return False
            if dbid == bid and _overlaps(lo, hi, doff, doff + size):
                return False
    return True


def _observe_region(d: Dispatch, b, lo: int, hi: int, *, timeline: list, pos_of_seq: dict,
                    seq_map: dict, full: Callable, after: _After, types: dict) -> tuple:
    """Observe the output bytes of binding `b` on `[lo, hi)` after dispatch `d`, checking
    after-snapshots when unoverwritten in `d.command_buffer`, then following disjoint-offset
    suballocations and recorded blit copies forward to the first exact reading snapshot."""
    pos = pos_of_seq[d.seq]
    if _after_valid_for_region(timeline, pos, d.command_buffer, b.buffer_id, lo, hi, seq_map, types):
        a = after.get(d.key(), b.index)
        if a is not None:
            w = _window((b.offset, a), lo, hi)
            if w is not None:
                return w, "after-snapshot"
    if not b.buffer_id or lo >= hi:
        return None, None
    aliases: list[tuple[str, int, int, tuple[str, ...]]] = [(b.buffer_id, lo, hi, ())]
    for item in timeline[pos + 1:]:
        if not aliases:
            break
        if item[0] == "blit":
            _, op, sbid, soff, dbid, doff, size, _bcb = item
            if size <= 0:
                continue
            added: list[tuple[str, int, int, tuple[str, ...]]] = []
            if op == "copy" and sbid and dbid:
                for abid, alo, ahi, chain in aliases:
                    if abid == sbid and soff <= alo and ahi <= soff + size:
                        dlo = doff + (alo - soff)
                        dhi = doff + (ahi - soff)
                        cand = (dbid, dlo, dhi, chain + (f"blit copy to {dbid}+{dlo}",))
                        if len(aliases) + len(added) < 16 and not any(
                            x[:3] == cand[:3] for x in (*aliases, *added)
                        ):
                            added.append(cand)
            if dbid:
                aliases = [
                    x for x in aliases
                    if not (x[0] == dbid and _overlaps(x[1], x[2], doff, doff + size))
                ]
            aliases.extend(added)
        else:
            _, eseq, _ecb = item
            e = seq_map.get(eseq)
            if e is None:
                continue
            # Fast metadata check before loading snapshots from disk.
            touched = [
                (abid, alo, ahi, chain)
                for abid, alo, ahi, chain in aliases
                if any(eb.buffer_id == abid and _overlaps(*_region(eb), alo, ahi) for eb in e.buffers)
            ]
            if not touched:
                continue
            fe = full(e)
            for abid, alo, ahi, chain in touched:
                for eb in fe.buffers:
                    if eb.buffer_id == abid and eb.exact():
                        w = _window(_span(eb), alo, ahi)
                        if w is not None:
                            prefix = f"{' -> '.join(chain)} -> " if chain else ""
                            return w, f"{prefix}input of seq {e.seq}"
            aliases = [
                x for x in aliases
                if not _may_write_region(e, x[0], x[1], x[2], types)
            ]
    return None, None


def _trace_lineage(anchor: dict, role: str, *, timeline: list, pos_of_seq: dict,
                   seq_map: dict, full: Callable, types: dict, max_hops: int = 32) -> list:
    """Trace multi-hop NaN/Inf propagation forward from `anchor` through compute dispatches
    (matched by buffer id + overlapping byte interval) and recorded blit copies."""
    d0: Dispatch = anchor["d"]
    tainted: list[tuple[str, int, int, str | None]] = []
    if role in ("origin", "first_output"):
        out_kinds = {i: k for i, k, _n, _inf, _via in anchor["outputs"]}
        for b in d0.buffers:
            if b.index in out_kinds and b.buffer_id:
                lo, hi = _region(b)
                if lo < hi:
                    tainted.append((b.buffer_id, lo, hi, out_kinds[b.index]))
    else:
        kinds0 = _types(d0, types) or {}
        in_set = set(anchor["inputs_nan"])
        for b in d0.buffers:
            if b.index in in_set and b.buffer_id:
                lo, hi = _region(b)
                if lo < hi:
                    tainted.append((b.buffer_id, lo, hi, kinds0.get(b.index, (None, None, None))[0]))

    lineage: list[dict] = [{
        "kind": "dispatch",
        "role": role,
        "seq": d0.seq,
        "kernel": d0.kernel,
        "outputs": anchor["outputs"],
        "inputs_nan": anchor["inputs_nan"],
    }]
    if not tainted:
        return lineage

    for item in timeline[pos_of_seq[d0.seq] + 1:]:
        if len(lineage) >= max_hops or not tainted:
            break
        if item[0] == "blit":
            _, op, sbid, soff, dbid, doff, size, _bcb = item
            if size <= 0:
                continue
            added: list[tuple[str, int, int, str | None]] = []
            if op == "copy" and sbid and dbid:
                for tbid, tlo, thi, tkind in tainted:
                    if tbid == sbid and _overlaps(tlo, thi, soff, soff + size):
                        clo, chi = max(tlo, soff), min(thi, soff + size)
                        dlo, dhi = doff + (clo - soff), doff + (chi - soff)
                        added.append((dbid, dlo, dhi, tkind))
            if dbid:
                tainted = [
                    x for x in tainted
                    if not (x[0] == dbid and _overlaps(x[1], x[2], doff, doff + size))
                ]
            if added:
                for x in added:
                    if x[:3] not in {t[:3] for t in tainted}:
                        tainted.append(x)
                lineage.append({
                    "kind": "blit",
                    "op": op,
                    "src": sbid,
                    "src_offset": soff,
                    "dst": dbid,
                    "dst_offset": doff,
                    "size": size,
                })
        else:
            _, eseq, _ecb = item
            e = seq_map.get(eseq)
            if e is None:
                continue
            ekinds = _types(e, types)
            matched_in: list[tuple] = []
            for eb in e.buffers:
                if not eb.buffer_id:
                    continue
                elo, ehi = _region(eb)
                if elo >= ehi:
                    continue
                eaccess = ekinds.get(eb.index, (None, None, None))[1] if ekinds else None
                if eaccess == "write":
                    continue
                for tbid, tlo, thi, tkind in tainted:
                    if eb.buffer_id == tbid and _overlaps(elo, ehi, tlo, thi):
                        matched_in.append((eb, max(elo, tlo), min(ehi, thi), tkind))
                        break
            if not matched_in:
                tainted = [
                    x for x in tainted
                    if not _may_write_region(e, x[0], x[1], x[2], types)
                ]
                continue
            # If every matched binding has an exact snapshot of a known float kind and none holds
            # NaN/Inf on the overlapping slice, the NaN did not propagate into this dispatch.
            fe = full(e)
            fb_by_idx = {fb.index: fb for fb in fe.buffers}
            verified_in: list[int] = []
            confirmed_nan = 0
            confirmed_inf = 0
            all_exact_clean = True
            for eb, olo, ohi, tkind in matched_in:
                fb = fb_by_idx.get(eb.index)
                ekind = (ekinds.get(eb.index, (None, None, None))[0] if ekinds else None) or tkind
                if fb is not None and fb.exact() and ekind in FLOATS:
                    w = _window(_span(fb), olo, ohi)
                    if w is not None:
                        nn, ni = nonfinite(ekind, w)
                        if nn or ni:
                            verified_in.append(eb.index)
                            confirmed_nan += nn
                            confirmed_inf += ni
                            all_exact_clean = False
                        continue
                verified_in.append(eb.index)
                all_exact_clean = False
            if all_exact_clean:
                tainted = [
                    x for x in tainted
                    if not _may_write_region(e, x[0], x[1], x[2], types)
                ]
                continue
            out_bindings: list[int] = []
            new_tainted: list[tuple[str, int, int, str | None]] = []
            for eb in e.buffers:
                if not eb.buffer_id:
                    continue
                elo, ehi = _region(eb)
                if elo >= ehi:
                    continue
                ekind, eaccess, _ = ekinds.get(eb.index, (None, None, None)) if ekinds else (None, None, None)
                if eaccess in ("write", "read_write") or (ekinds is None and eb.index not in verified_in):
                    out_bindings.append(eb.index)
                    new_tainted.append((eb.buffer_id, elo, ehi, ekind if ekind in FLOATS else None))
            tainted = [
                x for x in tainted
                if not _may_write_region(e, x[0], x[1], x[2], types)
            ]
            for nt in new_tainted:
                if nt[:3] not in {t[:3] for t in tainted}:
                    tainted.append(nt)
            lineage.append({
                "kind": "dispatch",
                "role": "propagated",
                "seq": e.seq,
                "kernel": e.kernel,
                "in_bindings": sorted(set(verified_in)),
                "out_bindings": sorted(set(out_bindings)),
                "nan_in": confirmed_nan,
                "inf_in": confirmed_inf,
            })
    return lineage


def dispatch_origin(rec, notes: list | None = None) -> list:
    """One entry per process image of the recording, in file order: {"image", "launches",
    "judged", "not_judged" {reason: n}, "unobserved", "origin", "first_output", "first_input",
    "lineage"}, the origin and first ones a dispatch entry {"d", "outputs", "inputs_bad",
    "inputs_nan"} or None:
      * origin: the first dispatch with exact, finite inputs and NaN/Inf in an output;
      * first_output: the first dispatch with NaN/Inf in an output, when it is not the origin
        ("why": its inputs were not all exact and finite);
      * first_input: the first dispatch with NaN/Inf in an exact input, when before the origin
        (the NaN was made by a dispatch that could not be judged);
      * lineage: multi-hop compute + blit propagation chain forward from the origin (or first
        output/input when no origin is named).
    Lean decides the rule (airlean.lean.nan)."""
    from airlean.engine.pipeline import apple_air, apple_origin
    from airlean.record.reader import read_without_snapshots
    ds, full = read_without_snapshots(rec, notes)
    after = _After(rec)
    raw_events = _read_timeline_events(rec)
    images: dict = {}
    for d in ds:
        images.setdefault(d.key()[:2], []).append(d)
    types: dict = {}
    res, seen = [], []
    for image, xs in images.items():
        xs.sort(key=lambda d: d.seq)
        seq_map = {d.seq: d for d in xs}
        timeline, pos_of_seq = _build_timeline(xs, raw_events.get(image, []))
        ent = {"image": image, "launches": len(xs), "not_judged": {}, "unobserved": 0, "lineage": []}
        res.append(ent)
        launches, by_seq = [], {}
        for d in xs:
            if not apple_air() and apple_origin(d):
                skip = "Apple code"
            elif (kinds := _types(d, types)) is None:
                skip = "no AIR"
            else:
                skip = None
            if skip is not None:
                ent["not_judged"][skip] = ent["not_judged"].get(skip, 0) + 1
                launches.append((d.seq, skip, []))
                continue
            fd = full(d)
            unobserved = []

            def observe(b, lo, hi, d=d, unobserved=unobserved):
                w, via = _observe_region(
                    d, b, lo, hi,
                    timeline=timeline, pos_of_seq=pos_of_seq, seq_map=seq_map,
                    full=full, after=after, types=types,
                )
                if w is not None:
                    return w, via
                unobserved.append(b.index)
                return None, None
            obs = _observe(fd, kinds, observe)
            launches.append((d.seq, None, obs))
            by_seq.setdefault(d.seq, d)
            ent["unobserved"] += bool(unobserved)
            cur_ans = _origin([launches])[0]
            if cur_ans["origin"] is not None:
                seen.append((ent, launches, by_seq, timeline, pos_of_seq, seq_map, cur_ans))
                break                                   # the origin: the rest is not read
        else:
            seen.append((ent, launches, by_seq, timeline, pos_of_seq, seq_map, None))
    need_idx = [i for i, row in enumerate(seen) if row[6] is None]
    fetched = dict(zip(need_idx, _origin([seen[i][1] for i in need_idx]))) if need_idx else {}
    for i, (ent, _ls, by_seq, timeline, pos_of_seq, seq_map, cached_a) in enumerate(seen):
        a = cached_a if cached_a is not None else fetched[i]
        ent["judged"] = a["judged"]
        for k in ("origin", "first_output", "first_input"):
            ent[k] = None if a[k] is None else dict(a[k][1], d=by_seq[a[k][0]])
        if ent["first_output"] is not None:
            fo = ent["first_output"]
            fo["why"] = fo["inputs_bad"] + [f"binding {i} holds NaN/Inf" for i in fo["inputs_nan"]]
        if ent["origin"] is not None:
            ent["origin"]["d"] = full(ent["origin"]["d"])      # with its snapshots, for nan_births
        anchor_role = next((r for r in ("origin", "first_output", "first_input") if ent[r] is not None), None)
        if anchor_role is not None:
            ent["lineage"] = _trace_lineage(
                ent[anchor_role], anchor_role,
                timeline=timeline, pos_of_seq=pos_of_seq, seq_map=seq_map, full=full, types=types,
            )
    return res


# =========================================================================== instruction level

def nan_births(d: Dispatch, ll, time_limit: float = 60.0,
               failures: list | None = None) -> tuple:
    """(births, notes): run dispatch d (with exact snapshots) of AIR file `ll` in the Lean evaluator (`leaneval
    --births`, lean/AIRLean/Nan/BirthRun.lean) and name the instructions that made NaN or Inf
    from finite operands, in the order first seen: dicts {"line", "count", "thread", "operands",
    "result", "exact", "cause"} (exact: no operand depends on generated data or an approximate
    result; cause: `birth_causes`). The run stops after 8 distinct lines. A birth IEEE
    arithmetic cannot make is appended to failures; a launch Lean cannot take gives no births
    and a note."""
    from airlean.lean import nan as nanlean
    try:
        r = nanlean.observe(ll, d, "births", "all", time_limit=time_limit)
    except nanlean.NotRun as e:
        return [], [f"the run did not happen: {e}"]
    out = [{**b, "thread": tuple(tuple(c) for c in b["thread"]),
            "operands": [nanlean.value(v) for v in b["operands"]], "result": nanlean.value(b["result"])}
           for b in r["births"]]
    birth_causes(out, failures if failures is not None else [])
    return out, r["notes"] + ([f"the run stopped: {r['stopped']}"] if r["stopped"] else [])


def _lanes(v) -> list:
    return list(v) if isinstance(v, tuple) else [v]


def birth_causes(births: list, failures: list) -> None:
    """Set each birth's "cause" (nancheck's `birth`, lean/AIRLean/Nan/Birth.lean): "0/0",
    "division by zero", "remainder by zero", "square root of a negative", "overflow", or ""
    when the IEEE facts say nothing (another intrinsic); a birth IEEE arithmetic cannot make
    (cause None) is a tool failure: the evaluator's result is wrong."""
    from airlean.hw.registry import default_ftz_for
    from airlean.lean import nan as nanlean
    hw_ftz = default_ftz_for()
    eff_ftz = True if hw_ftz is None else hw_ftz
    reqs = [{"op": "birth", "inst": b["inst"], "callee": b["callee"], "kind": b["kind"],
             "fast": bool(b.get("fast", False)), "ftz": eff_ftz,
             "operands": [[nanlean.bits(x) for x in _lanes(v)] for v in b["operands"]],
             "result": [nanlean.bits(x) for x in _lanes(b["result"])]} for b in births]
    for b, a in zip(births, nanlean.ask(reqs)):
        b["cause"] = a["cause"]
        if a["cause"] is None:
            failures.append(f"the evaluator made a NaN/Inf at AIR line {b['line']} ({b['inst']} "
                            f"{b['callee']}) that IEEE arithmetic cannot make from its operands "
                            f"{b['operands']}")


# =========================================================================== report

def _owner_and_site(d: Dispatch) -> str:
    from airlean.engine.pipeline import owner
    from airlean.record.reader import python_site
    site = python_site((d.extra or {}).get("python"))
    return f" [{owner(d)}]" + (f"\n  python: {site}" if site else "")


def _outputs(outs) -> str:
    return "; ".join(f"binding {i} ({k}): {n} NaN, {inf} Inf (seen in the {via})" for i, k, n, inf, via in outs)


def _fmt_lineage(lineage: list) -> str:
    parts = []
    for hop in lineage:
        if hop["kind"] == "blit":
            parts.append(f"blit {hop['op']} {hop['src']}+{hop['src_offset']}->{hop['dst']}+{hop['dst_offset']}")
        else:
            parts.append(f"seq {hop['seq']} {hop['kernel']}")
    return " -> ".join(parts)


def report_lines(res: list, instr: bool = False, failures: list | None = None) -> list:
    """The text of `airlean nan-origin` for dispatch_origin's result; with instr, the origin's
    first NaN/Inf-making instructions (nan_births, whose tool failures go to failures)."""
    out = []
    multi = len(res) > 1
    for ent in res:
        head = f"process {ent['image'][0]}: " if multi else ""
        nj = ", ".join(f"{k} {n}" for k, n in sorted(ent["not_judged"].items()))
        upto = " up to the origin" if ent["origin"] else ""
        out.append(f"{head}{ent['launches']} launches, {ent['judged']} judged{upto}"
                   + (f" (not judged: {nj})" if nj else "")
                   + (f"; {ent['unobserved']} with an output no snapshot shows" if ent["unobserved"] else ""))
        o, fo, fi = ent["origin"], ent["first_output"], ent["first_input"]
        if fi is not None and (o is None or fi["d"].seq < o["d"].seq) and (fo is None or fi["d"].seq < fo["d"].seq):
            d = fi["d"]
            out.append(f"NaN/Inf first seen in an input: seq {d.seq} {d.kernel} (bindings "
                       f"{', '.join(map(str, fi['inputs_nan']))}){_owner_and_site(d)}")
            out.append("  it was made by an earlier launch that could not be judged (see above), "
                       "or it came from the host")
        if fo is not None:
            d = fo["d"]
            out.append(f"first NaN/Inf output: seq {d.seq} {d.kernel}{_owner_and_site(d)}")
            out.append(f"  {_outputs(fo['outputs'])}")
            out.append(f"  not named as the origin: {'; '.join(fo['why'])}")
        if o is None:
            if fo is None and fi is None:
                out.append("no NaN or Inf in the outputs of the judged launches")
            else:
                out.append("no launch with exact, finite inputs made NaN or Inf")
            if len(ent.get("lineage") or []) > 1:
                out.append(f"  propagation ({len(ent['lineage'])} hops): {_fmt_lineage(ent['lineage'])}")
            continue
        d = o["d"]
        out.append(f"NaN/Inf origin: seq {d.seq} {d.kernel}{_owner_and_site(d)}")
        out.append(f"  {_outputs(o['outputs'])}, from exact inputs without NaN or Inf")
        if len(ent.get("lineage") or []) > 1:
            out.append(f"  propagation ({len(ent['lineage'])} hops): {_fmt_lineage(ent['lineage'])}")
        if instr:
            out += _instr_lines(d, failures)
    out.append("a lead, not a finding: a library bug is CONFIRMED only by the fuzzer's GPU re-run "
               "(docs/usage.md#airlean-nan-origin)")
    return out


def _instr_lines(d: Dispatch, failures: list | None = None) -> list:
    """The lines of nan_births for dispatch d (with its snapshots)."""
    from airlean.engine.pipeline import source_place
    from airlean.report.explain import fmt_value, ll_text, load_air
    try:
        ll = load_air(d)
    except Exception as e:  # noqa: BLE001
        return [f"  instructions: not run ({e})"]
    births, notes = nan_births(d, ll, failures=failures)
    place = source_place(d, ll) or (lambda n: None)
    out = []
    for b in births:
        src = place(b["line"])
        tg, tid = b["thread"]
        ops = ", ".join(fmt_value(v) for v in b["operands"])
        out.append(f"  first {'NaN' if _has_nan(b['result']) else 'Inf'} made at AIR line {b['line']}"
                   + (f" ({src})" if src else "") + f": {ll_text(ll, b['line'])}")
        out.append(f"    operands ({ops}) -> {fmt_value(b['result'])}"
                   + (f" ({b['cause']})" if b["cause"] else "")
                   + f"; thread {tid} of threadgroup {tg}; {b['count']} time(s)"
                   + ("" if b["exact"] else "; operands from generated data"))
    if not births:
        out.append("  the evaluator made no NaN/Inf from finite operands in this launch "
                   "(the GPU's result differs from the AIR's: `analyze --diffexec` compares them)")
    out += [f"  note: {n}" for n in notes]
    return out


def _has_nan(v) -> bool:
    if isinstance(v, tuple):
        return any(_has_nan(x) for x in v)
    return isinstance(v, float) and v != v


def cmd_nan_origin(a) -> int:
    """`airlean nan-origin REC` or `airlean nan-origin -- PROGRAM`."""
    import shutil
    import subprocess
    import sys

    from airlean.cli import check_program, new_check_recording, program_status, tidy
    from airlean.errors import UsageError
    from airlean.record.recorder import record
    words = ([a.input] if a.input else []) + list(a.cmd or [])
    rec = None
    if words and words[0].endswith(".jsonl"):
        rec = Path(words[0])
        if words[1:]:                       # options after the recording: `REC.jsonl --instr`
            a.usage_parser.parse_args(words[1:], namespace=a)
        words = []
    cmd = a.code if a.code is not None else words
    if bool(cmd) == bool(rec):
        raise UsageError("give a recording (REC.jsonl) or a program (-c CODE or -- COMMAND)")
    failed = []
    out = None
    if cmd:
        check_program(cmd, "nan-origin")
        out = new_check_recording(cmd)
        tee = (subprocess.DEVNULL,) * 2 if a.quiet else True
        record(cmd, out, after=True, check=False, partial=True, tee=tee, timeout=a.timeout)
        failed = program_status(record.last_status, a)
        rec = out
    elif not rec.exists():
        raise UsageError(f"no recording {rec}")
    failures: list = []
    try:
        for line in report_lines(dispatch_origin(rec), instr=a.instr, failures=failures):
            print(tidy(line))
    finally:
        if out is not None:
            if a.keep:
                print(f"recording kept: {out}")
            else:
                shutil.rmtree(out.parent, ignore_errors=True)
    if failures:
        for f in failures:
            print(f"airlean: tool failure: {f}", file=sys.stderr)
        return 4
    if failed:
        print(f"airlean: exit 3: {failed[0]}", file=sys.stderr)
        return 3
    return 0


# =========================================================================== PyTorch modules

def _tensors(x) -> list:
    import torch
    if isinstance(x, torch.Tensor):
        return [x]
    if isinstance(x, (list, tuple)):
        return [t for v in x for t in _tensors(v)]
    if isinstance(x, dict):
        return [t for v in x.values() for t in _tensors(v)]
    return []


def _moved(x, device):
    """x with every tensor detached, copied and moved to `device`."""
    import torch
    if isinstance(x, torch.Tensor):
        return x.detach().to(device, copy=True)
    if isinstance(x, (list, tuple)):
        return type(x)(_moved(v, device) for v in x)
    if isinstance(x, dict):
        return {k: _moved(v, device) for k, v in x.items()}
    return x


def _difference(got, want, rtol: float, atol: float) -> dict:
    """How tensor `got` (moved to want's device) differs from `want`."""
    import torch
    g = got.detach().to(want.device)
    if g.shape != want.shape or g.dtype != want.dtype:
        return {"new_nonfinite": 0, "over": 1, "max_abs": float("inf"), "shape": True}
    if not g.is_floating_point():
        return {"new_nonfinite": 0, "over": int((g != want).sum()), "max_abs": 0.0}
    if g.device.type == "mps":
        g, want = g.cpu(), want.cpu()
    gf, wf = torch.isfinite(g), torch.isfinite(want)
    both = gf & wf
    g64, w64 = g.double(), want.double()
    diff = (g64 - w64).abs()
    over = both & (diff > atol + rtol * w64.abs())
    nf_mismatch = (~gf & ~wf) & ~((torch.isnan(g) & torch.isnan(want)) | (g == want))
    has_nf_mismatch = bool(nf_mismatch.any())
    max_abs = float("inf") if has_nf_mismatch else (float(diff[both].max()) if both.any() else 0.0)
    return {
        "new_nonfinite": int((~gf & wf).sum()),
        "over": int(over.sum()) + int((gf & ~wf).sum()) + int(nf_mismatch.sum()),
        "max_abs": max_abs,
    }


def compare_modules(model, *args, device: str = "mps", reference: str = "cpu",
                    rtol: float = 1e-3, atol: float = 1e-5, **kwargs) -> list:
    """Per-layer localisation of "MPS differs from CPU" (at module level).
    Runs model(*args, **kwargs) on `device` (where model and args are); each leaf module is
    run again on `reference` (a copy of the model) with the inputs it got on the device, so a
    difference is the module's own, not inherited from the layers before it. Returns one row
    per leaf module call in execution order: {"module", "ops" (aten ops it ran), "new_nonfinite"
    (elements finite on the reference, not on the device), "over" (elements beyond atol + rtol
    x |reference|), "max_abs", "differs"}. The first row with "differs" is the module to look
    at. Functional code between modules is not compared; dropout and other random layers
    differ by design (call model.eval() first). A lead, not a finding."""
    import copy

    import torch
    from torch.utils._python_dispatch import TorchDispatchMode
    ref = copy.deepcopy(model).to(reference)
    ref_mods = dict(ref.named_modules())
    rows, stack = [], []

    class Ops(TorchDispatchMode):
        def __torch_dispatch__(self, func, types, args=(), kwargs=None):
            if stack:
                stack[-1][2].append(str(func))
            return func(*args, **(kwargs or {}))

    def pre(name):
        def hook(mod, inp, kw=None):
            stack.append((_moved(inp, reference), _moved(kw or {}, reference), []))
        return hook

    def post(name):
        def hook(mod, inp, *rest):
            out = rest[-1]
            ref_in, ref_kw, ops = stack.pop()
            with torch.no_grad():
                want = ref_mods[name](*ref_in, **ref_kw)
            row = {"module": name or type(model).__name__, "ops": list(dict.fromkeys(ops)),
                   "new_nonfinite": 0, "over": 0, "max_abs": 0.0}
            for g, w in zip(_tensors(out), _tensors(want)):
                dd = _difference(g, w, rtol, atol)
                row["new_nonfinite"] += dd["new_nonfinite"]
                row["over"] += dd["over"]
                row["max_abs"] = max(row["max_abs"], dd["max_abs"])
            row["differs"] = bool(row["new_nonfinite"] or row["over"])
            rows.append(row)
        return hook

    handles = []
    for name, mod in model.named_modules():
        if next(mod.children(), None) is None:
            handles.append(mod.register_forward_pre_hook(pre(name), with_kwargs=True))
            handles.append(mod.register_forward_hook(post(name), with_kwargs=True))
    try:
        with torch.no_grad(), Ops():
            model(*args, **kwargs)
    finally:
        for h in handles:
            h.remove()
    return rows


def format_rows(rows: list) -> list:
    """Text lines for compare_modules' rows: the first module that differs, then every row."""
    first = next((r for r in rows if r["differs"]), None)
    out = [f"first module that differs: {first['module']} ({', '.join(first['ops']) or 'no aten ops'})"
           if first else "no module differs"]
    for r in rows:
        out.append(f"  {'DIFFERS' if r['differs'] else 'same   '} {r['module']}: {r['new_nonfinite']} new "
                   f"NaN/Inf, {r['over']} beyond tolerance, max |diff| {r['max_abs']:.3g}")
    return out


# =========================================================================== data slicing

def slice_minimise(x, fails: Callable, axes=None) -> tuple:
    """(smallest slice of x, [(lo, hi) per axis]) that still fails. `x` is any
    array with .shape and slicing (NumPy, PyTorch, MLX); fails(slice) -> bool, and fails(x)
    must hold. Along each axis in `axes` (default all), halves are tried first, then one
    element off either end, so the result is a window none of whose halves or one-shorter
    windows fails."""
    if not fails(x):
        raise ValueError("fails(x) is False: nothing to minimise")
    nd = len(x.shape)
    box = [(0, int(n)) for n in x.shape]

    def cut(ax, lo, hi):
        return x[tuple(slice(*box[i]) if i != ax else slice(lo, hi) for i in range(nd))]

    for ax in (range(nd) if axes is None else axes):
        while box[ax][1] - box[ax][0] > 1:
            lo, hi = box[ax]
            h = (lo + hi) // 2
            for c in ((lo, h), (h, hi), (lo + 1, hi), (lo, hi - 1)):
                if fails(cut(ax, *c)):
                    box[ax] = c
                    break
            else:
                break
    return x[tuple(slice(*b) for b in box)], box


# =========================================================================== training watch

class NanWatch:
    """Training NaN watch, without recording: `check` is one finite test per
    step on the loss, the gradients and the parameters (one host sync). PyTorch models; for
    MLX pass the gradient tree to `check` and keep=False.

        watch = NanWatch(model, optimizer, keep=True)
        for batch in data:
            watch.before(batch)
            loss = step(batch); loss.backward()
            if (bad := watch.check(loss)):
                print(bad); batch = watch.restore()     # the state before this step
                rows = compare_modules(model, batch)     # which layer differs from the CPU
                break
            optimizer.step()

    keep=True copies the model, the optimizer state, the RNG states and the batch to the CPU
    before each step (costly for a large model); restore() puts them back."""

    def __init__(self, model, optimizer=None, keep: bool = False):
        self.model, self.optimizer, self.keep = model, optimizer, keep
        self.step = 0
        self.saved = None

    def before(self, *batch) -> None:
        if not self.keep:
            return
        import torch
        rng = {"cpu": torch.get_rng_state()}
        if torch.backends.mps.is_available():
            rng["mps"] = torch.mps.get_rng_state()
        self.saved = {"model": _moved(self.model.state_dict(), "cpu"),
                      "optimizer": _moved(self.optimizer.state_dict(), "cpu") if self.optimizer else None,
                      "rng": rng, "batch": _moved(batch, "cpu")}

    def _named(self, grads) -> list:
        if grads is not None:
            from mlx.utils import tree_flatten
            return ([("param " + k, v) for k, v in tree_flatten(self.model.parameters())]
                    + [("grad " + k, v) for k, v in tree_flatten(grads)])
        out = []
        for k, p in self.model.named_parameters():
            out.append(("param " + k, p))
            if p.grad is not None:
                out.append(("grad " + k, p.grad))
        return out

    def check(self, loss, grads=None) -> dict | None:
        """None while the loss, gradients and parameters are finite; else {"step", "nonfinite":
        [names]} for the first step that is not (step counts the calls, from 0)."""
        named = [("loss", loss)] + self._named(grads)
        step, self.step = self.step, self.step + 1
        if _all_finite([v for _k, v in named]):
            return None
        return {"step": step, "nonfinite": [k for k, v in named if not _all_finite([v])]}

    def restore(self):
        """Put back the state saved by before() (keep=True); returns the batch it saved."""
        import torch
        if self.saved is None:
            raise RuntimeError("nothing saved: NanWatch(keep=True) and before(batch) each step")
        s = self.saved
        self.model.load_state_dict(s["model"])
        if self.optimizer is not None:
            self.optimizer.load_state_dict(s["optimizer"])
        torch.set_rng_state(s["rng"]["cpu"])
        if "mps" in s["rng"]:
            torch.mps.set_rng_state(s["rng"]["mps"])
        dev = next(self.model.parameters()).device
        return _moved(s["batch"], dev)


def _all_finite(xs) -> bool:
    """Every element of every array in xs is finite, with one host sync."""
    if not xs:
        return True
    rest = []
    for x in xs:
        if isinstance(x, numbers.Integral):
            continue
        if isinstance(x, numbers.Real):
            if not math.isfinite(x):
                return False
        else:
            rest.append(x)
    if not rest:
        return True
    if type(rest[0]).__module__.startswith("torch"):
        import torch
        return bool(torch.stack([torch.isfinite(x).all() for x in rest]).all())
    import mlx.core as mx
    return bool(mx.all(mx.stack([mx.isfinite(x).all() for x in rest])).item())
