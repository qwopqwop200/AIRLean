"""The Python rules hazardcheck's binding facts replaced (lean/AIRLean/Hazard/HazardBind.lean),
kept as the reference of tests/hazard/test_hazard_bind.py: `hazard.bindings` (pointer targets,
no-access, read-only and may-write bindings, the pair codes, the buffers a dispatch may write),
`order.fence_kernels`, `unwritten._custom` / `_outputs` and `recording.untaint_unordered`. Each
takes `modes(d)`, what `bindings._binding_modes` gave: (read-only, declared, unused, can form
pointers, declared read-only, index -> element type) of a dispatch's AIR, or None."""
from __future__ import annotations

from airlean.dispatch import Dispatch, stored
from airlean.record.reader import sub

FENCE_KERNELS = ("fence_update", "fence_wait")


def _has_other_unsupported(origin: str) -> bool:
    return any(w.endswith("(unsupported)") and w != "textures-bound(unsupported)"
               for w in (origin or "").split())


def binding_modes(d, facts) -> tuple | None:
    """`bindings._binding_modes` of d from its AIR facts `facts` (hazardcheck `air`'s answer)."""
    if d is None or _has_other_unsupported(d.origin or ""):
        return None
    m = facts and facts["modes"]
    if not isinstance(m, dict):
        return None
    return (set(m["ro"]), set(m["declared"]), set(m["unused"]), facts["forms_pointers"],
            set(m["declared_ro"]), {int(k): v for k, v in m["types"].items()},
            set(m.get("tex_ro", ())), set(m.get("tex_declared", ())),
            set(m.get("tex_unused", ())), set(m.get("tex_declared_ro", ())))


def pointer_targets(d: Dispatch, modes) -> set:
    m = modes(d)
    declared = m[1] if m else None
    if m is not None and not m[3]:
        return set()
    out = set()
    for f in (d.pointer_fixups or []):
        if not isinstance(f, dict):
            continue
        if (declared is not None and f.get("in") == "buffer" and f.get("index") is not None
                and f["index"] not in declared):
            continue
        out.add(f.get("target"))
    if out or declared is None:
        for r in (getattr(d, "resources", None) or []):
            bid = r.get("buffer_id") if isinstance(r, dict) else getattr(r, "buffer_id", None)
            if bid:
                out.add(bid)
    out.discard(None)
    return out


def may_write_buffers(d: Dispatch, modes) -> set | None:
    if any(w in (d.origin or "") for w in ("useHeap", "textures-bound")):
        return None
    m = modes(d)
    if m is None or m[3]:
        return None
    declared, unused, declared_ro = m[1], m[2], m[4]
    return {b.buffer_id for b in d.buffers
            if b.index in declared and b.index not in unused and b.index not in declared_ro}


def _tex_idx(d, bid: str) -> list[int]:
    if d is None or not bid:
        return []
    texs = (getattr(d, "extra", None) or {}).get("textures") or []
    return [t["index"] for t in texs
            if isinstance(t, dict) and isinstance(t.get("index"), int)
            and (t.get("buffer") == bid or t.get("tex_id") == bid)]


def only_reads(d, bid: str, modes) -> bool:
    if d is None or bid in pointer_targets(d, modes):
        return False
    m = modes(d)
    if m is None:
        return False
    ro, declared = m[0], m[1]
    tex_ro, tex_declared = m[6], m[7]
    idx = [b.index for b in d.buffers if b.buffer_id == bid]
    tidx = _tex_idx(d, bid)
    return (bool(idx) or bool(tidx)) and all(i in ro or i not in declared for i in idx) \
        and all(j in tex_ro or j not in tex_declared for j in tidx)


def no_access(d, bid: str, modes) -> bool:
    if d is None or not bid or bid == "\x00" or bid in pointer_targets(d, modes):
        return False
    m = modes(d)
    if m is None:
        return False
    declared, unused = m[1], m[2]
    tex_declared, tex_unused = m[7], m[8]
    idx = [b.index for b in d.buffers if b.buffer_id == bid]
    tidx = _tex_idx(d, bid)
    return all(i not in declared or i in unused for i in idx) \
        and all(j not in tex_declared or j in tex_unused for j in tidx)


def may_write(op, uid: int, d, modes) -> bool:
    if op.kind != "dispatch":
        return uid in op.writes
    m = modes(d) if d is not None else None
    if m is None:
        return True
    bid = op.bufs.get(uid)
    if bid in pointer_targets(d, modes):
        return True
    idx = [b.index for b in d.buffers if b.buffer_id == bid]
    tidx = _tex_idx(d, bid)
    return (not idx and not tidx) or not all(i in m[4] for i in idx) or not all(j in m[9] for j in tidx)


def race_mode(op, uid: int, d, modes) -> int:
    bid = op.bufs.get(uid)
    if op.kind == "dispatch" and no_access(d, bid, modes):
        return 0
    return 1 + 2 * may_write(op, uid, d, modes) + 4 * (op.kind == "dispatch" and only_reads(d, bid, modes))


def fence_kernels(t, dmap: dict) -> dict:
    """op.n -> (kernel, fence buffer uid, value) for the MLX fast-synch fence kernels of a trace."""
    out = {}
    for op in t.ops:
        d = dmap.get((t.pid, t.epoch, op.seq)) if op.kind == "dispatch" else None
        if d is None or d.kernel not in FENCE_KERNELS:
            continue
        bid = next((b.buffer_id for b in d.buffers if b.index == 0), None)
        uids = [u for u, b in op.bufs.items() if b == bid]
        v = d.bytes_at(1)
        out[op.n] = (d.kernel, uids[0] if len(uids) == 1 else None,
                     int.from_bytes(v[:4], "little") if v and len(v) >= 4 else None)
    return out


def custom(d) -> bool:
    return d is not None and d.kernel.startswith("custom_kernel_") and bool(d.source)


def outputs(d: Dispatch, modes) -> dict:
    m = modes(d)
    if m is None or m[3]:
        return {}
    declared, declared_ro, types = m[1], m[4], m[5]
    out = {}
    for b in d.buffers:
        if b.index in declared and b.index not in declared_ro and b.buffer_id \
                and b.buffer_id not in out:
            lo, hi = (b.extent if b.extent_src == "kernel-arg" else
                      (b.offset, b.alloc_length or b.offset + b.length))
            out[b.buffer_id] = (b.index, lo, hi, types.get(b.index))
    if any(sum(1 for b in d.buffers if b.buffer_id == bid) > 1 or bool(_tex_idx(d, bid)) for bid in out):
        return {}
    return out


def _extent(b) -> tuple | None:
    if b.gpu_address is None:
        return None
    lo = b.gpu_address - b.offset
    return lo, lo + max(b.alloc_length or 0, b.offset + b.length)


def _written(q, writes) -> list | None:
    bids = writes(q) if q is not None else None
    if bids is None:
        return None
    out = []
    for x in q.buffers + q.resources:
        if x.buffer_id in bids:
            r = _extent(x)
            if r is None:
                return None
            out.append(r)
    return out


def untaint_unordered(ds: list, writes, peers: list | None = None) -> int:
    """`recording.untaint_unordered`: writes(d) the buffer ids d may write (None: unknown)."""
    by_key = {d.key(): d for d in (ds if peers is None else peers)}
    n = 0
    for d in ds:
        for b in d.buffers + d.resources:
            u = b.extra.get("unordered")
            ext = _extent(b)
            if not u or stored(b) is None or ext is None or -1 in u:
                continue
            ranges = []
            for q in u:
                r = _written(by_key.get((d.pid, d.epoch, q)), writes)
                if r is None:
                    break
                ranges += r
            else:
                at = ext[0] + b.offset
                cut = min((lo for lo, hi in ranges if hi > ext[0] and lo < ext[1] and hi > at), default=ext[1])
                if cut <= at:
                    continue
                b.data = sub(stored(b), 0, cut - at)
                if any(lo < at and hi > ext[0] for lo, hi in ranges):
                    b.data_before = None
                b.data_valid = True
                b.extra = {k: v for k, v in b.extra.items() if k != "unordered"}
                n += 1
    return n


def trace_rows(t, mw, fences: dict) -> dict:
    """`hazard.lean.lean_trace` with the rows Python gave before Lean read the binding facts
    (mw(op, uid): the binding may write; fences: fence_kernels), for questions about the
    ordering on given facts: a request without `kernel_air` keeps them."""
    from airlean.hazard.lean import lean_trace
    enc_of = {op.n: op.enc for op in t.ops}
    return dict(lean_trace(t), may_write=[[op.n, u] for op in t.ops for u in op.bufs if mw(op, u)],
                mlx=[[enc_of[n], k == "fence_update", u, v, n] for n, (k, u, v) in fences.items()])


def fence_ops(fences: dict) -> list:
    """The operations that hold an MLX fence word (hazardcheck `fence_ops`) of fence_kernels."""
    return [[n, u] for n, (_k, u, _v) in fences.items() if u is not None]


def pairs(t, mw, fences: dict, modes: dict, notes: list) -> list:
    """`hazard.lean.pairs` on given facts (modes: (op.n, uid) -> race_mode)."""
    from airlean.hazard import lean
    from airlean.hazard.order import Pair
    ans = lean._run({"trace": trace_rows(t, mw, fences), "fence_ops": fence_ops(fences),
                     "pairs": {"modes": [[n, u, m] for (n, u), m in modes.items() if m != 3],
                               "cap": lean.PAIR_CAP, "budget": lean._budget(t)}})["pairs"]
    if not ans["trusted"] or ans["found"] > len(ans["pairs"]):
        notes.append(("pairing", False))
    op = {o.n: o for o in t.ops}
    return [Pair(op[a], op[b], u, rel + "-serialized" * (v == "s"), why)
            for a, b, u, v, rel, why in ans["pairs"]]
