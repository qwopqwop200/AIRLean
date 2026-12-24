"""Multi-hop cross-dispatch data-remanence & indirect-args extractor backed by `hazardextcmd`."""
from __future__ import annotations

from dataclasses import field, make_dataclass
from functools import reduce
from typing import Any

from airlean.dispatch import SUSPECT, Finding
from airlean.lean import corecmd, wavecheck

from .trace import Trace

VALID_INDIRECT_SIZES: frozenset[int] = frozenset({8, 12, 24})
Interval = tuple[int, int]
Ivs = list[Interval]


def ivs_from_runs(runs: list[Interval]) -> Ivs:
    out: Ivs = []
    for lo, hi in sorted((a, b) for a, b in runs if a < b):
        if out and lo <= out[-1][1]:
            out[-1] = (out[-1][0], max(out[-1][1], hi))
        else:
            out.append((lo, hi))
    return out
ivs_insert = lambda xs, lo, hi: ivs_from_runs([*xs, (lo, hi)]) if lo < hi else list(xs)
ivs_union = lambda xs, ys: ivs_from_runs([*xs, *ys])
ivs_inter = lambda xs, ys: ivs_from_runs([(max(a, c), min(b, d)) for a, b in xs for c, d in ys if a < d and c < b])
ivs_subtract = lambda xs, lo, hi: (
    list(xs) if lo >= hi else
    [p for a, b in xs for p in (((a, b),) if hi <= a or b <= lo else ((a, lo),) * (a < lo) + ((hi, b),) * (hi < b))])
ivs_clear = lambda dirty, written: reduce(lambda a, iv: ivs_subtract(a, *iv), written, list(dirty))
ivs_shift_slice = lambda xs, s, d, sz: (
    [] if sz <= 0 else ivs_from_runs([(a - s + d, b - s + d) for a, b in ivs_inter(xs, [(s, s + sz)])]))


def _hop_rpc(s) -> dict[str, Any]:
    lo, hi = s.ranges[0] if s.ranges else (s.dst_off, s.dst_off + s.size)
    return {"kind": s.kind, "op_n": s.op_n, **{
        "alloc_uninit": {"uid": s.uid, "len": s.size},
        "dispatch_write": {"uid": s.uid, "written": [list(iv) for iv in s.ranges]},
        "blit_fill": {"uid": s.uid, "lo": lo, "hi": hi},
        "blit_copy": {"src_uid": s.src_uid or 0, "dst_uid": s.uid,
                      "src_off": s.src_off, "dst_off": s.dst_off, "size": s.size},
    }.get(s.kind, {"kind": "heap_alias",
                   "prior": s.prior_buf.to_rpc() if s.prior_buf else {"uid": s.src_uid or 0, "len": s.size},
                   "new": s.new_buf.to_rpc() if s.new_buf else {"uid": s.uid, "len": s.size}})}


HeapBufRange = make_dataclass(
    "HeapBufRange", ["uid", "heap_uid", "heap_type", "addr", "heap_off", "length",
                     ("aliasable", bool, False), ("untracked", bool, False)],
    frozen=True, namespace={"to_rpc": lambda s: {("len" if k == "length" else k): v for k, v in s.__dict__.items()}})
HeapOverlap = make_dataclass("HeapOverlap", "u1 u2 heap_uid exact off_a off_b span".split(), frozen=True)
HopStepRecord = make_dataclass(
    "HopStepRecord", ["op_n", "kind", "uid", ("src_uid", Any, None), ("ranges", Ivs, field(default_factory=list)),
                      ("src_off", int, 0), ("dst_off", int, 0), ("size", int, 0), ("exact", bool, True),
                      ("prior_buf", Any, None), ("new_buf", Any, None)],
    frozen=True, namespace={"to_rpc": _hop_rpc})
RemanenceObligation = make_dataclass(
    "RemanenceObligation", ["kind", "consumer_op_n", "consumer_uid", "consumed_ranges", "remaining_dirty",
                            "chain", "exact_chain", "proven_origin", ("indirect_size", Any, None)],
    frozen=True, namespace={
        "dirty_bytes": property(lambda s: sum(hi - lo for lo, hi in s.remaining_dirty)),
        "to_lean_payload": lambda s: {
            "kind": s.kind, "consumer_op_n": s.consumer_op_n, "consumer_uid": s.consumer_uid,
            "consumed": [list(iv) for iv in s.consumed_ranges], "exact_chain": s.exact_chain,
            "remaining_dirty": [list(iv) for iv in s.remaining_dirty], "proven_origin": s.proven_origin,
            "indirect_size": s.indirect_size, "chain": [h.to_rpc() for h in s.chain]}})


def alias_overlap(r1: HeapBufRange, r2: HeapBufRange) -> HeapOverlap | None:
    if r1.uid == r2.uid or not r1.heap_uid or r1.heap_uid != r2.heap_uid or r1.length <= 0 or r2.length <= 0:
        return None
    b = ((r1.addr, r2.addr) if r1.addr and r2.addr
         else (r1.heap_off, r2.heap_off) if r1.heap_type == 1 and r2.heap_type == 1 else None)
    if b is not None:
        lo, hi = max(b[0], b[1]), min(b[0] + r1.length, b[1] + r2.length)
        return HeapOverlap(r1.uid, r2.uid, r1.heap_uid, True, lo - b[0], lo - b[1], hi - lo) if lo < hi else None
    return (HeapOverlap(r1.uid, r2.uid, r1.heap_uid, False, 0, 0, min(r1.length, r2.length))
            if r1.aliasable or r2.aliasable else None)


def decide_remanence_lean(ob: RemanenceObligation) -> str:
    ch = [h.to_rpc() for h in ob.chain]
    ans = (wavecheck.ask("indirect_unwritten", init=[], chain=ch, args_uid=ob.consumer_uid,
                         args_off=ob.consumed_ranges[0][0] if ob.consumed_ranges else 0,
                         args_size=ob.indirect_size or 0, exact_chain=ob.exact_chain)
           if ob.kind == "indirect-unwritten-read" else
           wavecheck.ask("remanence", init=[], chain=ch, consumer_uid=ob.consumer_uid,
                         consumed=[list(iv) for iv in ob.consumed_ranges],
                         exact_chain=ob.exact_chain, proven_origin=ob.proven_origin))
    return str(ans.get("tier", "none"))


def _hop_from_rpc(h: dict[str, Any]) -> HopStepRecord:
    k, n = h["kind"], h["op_n"]
    if k == "heap_alias":
        p, q = (HeapBufRange(d["uid"], d["heap_uid"], d["heap_type"], d["addr"], d["heap_off"], d["len"],
                             bool(d["aliasable"]), bool(d["untracked"])) for d in (h["prior"], h["new"]))
        return HopStepRecord(n, k, q.uid, p.uid, prior_buf=p, new_buf=q)
    if k == "alloc_uninit":
        return HopStepRecord(n, k, h["uid"], ranges=[(0, h["len"])], size=h["len"])
    if k == "dispatch_write":
        return HopStepRecord(n, k, h["uid"], ranges=[(a, b) for a, b in h["written"]])
    if k == "blit_fill":
        return HopStepRecord(n, k, h["uid"], ranges=[(h["lo"], h["hi"])], dst_off=h["lo"], size=h["hi"] - h["lo"])
    return HopStepRecord(n, k, h["dst_uid"], h["src_uid"], [(h["dst_off"], h["dst_off"] + h["size"])],
                         h["src_off"], h["dst_off"], h["size"])


def extract_remanence_obligations(
    trace: Trace, *, written_by_op: dict[int, dict[int, list[Interval]]] | None = None,
    read_by_op: dict[int, dict[int, list[Interval]]] | None = None,
    uninit_uids: set[int] | None = None, exact_ops: set[int] | None = None,
) -> list[RemanenceObligation]:
    evs: list[dict[str, Any]] = [
        {"ev": "buffer", "n": int(i.get("n") or 0), "uid": int(u), "heap_uid": int(i.get("heap_uid") or 0),
         "heap_type": int(i.get("heap_type") or 0), "gpu_addr": int(i.get("gpu_addr") or 0),
         "heap_offset": int(i.get("heap_offset") or 0), "len": int(i.get("len") or i.get("length") or 0),
         "aliasable": bool(i.get("aliasable")), "hazard": str(i.get("hazard") or ""), "uninit": bool(i.get("uninit"))}
        for u, i in sorted(trace.buffers.items())]
    for op in sorted(trace.ops, key=lambda o: o.n):
        h = {"n": op.n, "cb": op.cb, "enc": op.enc}
        if op.kind == "fill":
            evs += [{"ev": "blit", **h, "op": "fill", "dst": [str(op.bufs.get(u) or ""), u],
                     "dst_off": lo, "size": max(0, hi - lo)} for u, r in op.writes.items() for lo, hi in r]
        elif op.kind == "copy" and op.reads and op.writes:
            (su, sr), (du, dr) = next(iter(op.reads.items())), next(iter(op.writes.items()))
            if sr and dr and (sz := min(sr[0][1] - sr[0][0], dr[0][1] - dr[0][0])) > 0:
                evs.append({"ev": "blit", **h, "op": "copy", "src": [str(op.bufs.get(su) or ""), su],
                            "src_off": sr[0][0], "dst": [str(op.bufs.get(du) or ""), du],
                            "dst_off": dr[0][0], "size": sz})
        elif op.kind in ("indirect_args", "icb_range"):
            evs += [{"ev": "indirect_read", **h, "op": op.kind, "src": [str(op.bufs.get(u) or ""), u],
                     "src_off": lo, "size": max(0, hi - lo)} for u, r in op.reads.items() for lo, hi in r]
        elif op.kind == "dispatch":
            evs.append({"ev": "dispatch", **h, "bufs": [[str(b or ""), u] for u, b in op.bufs.items()]})
    om = lambda m: {str(k): {str(u): [[a, b] for a, b in r] for u, r in um.items()} for k, um in (m or {}).items()}
    ans = corecmd.ask("hazardextcmd", "extract_remanence", events=evs, written_by_op=om(written_by_op),
                      read_by_op=om(read_by_op), uninit_uids=sorted(uninit_uids or ()),
                      exact_ops=sorted(exact_ops) if exact_ops is not None else None)
    return [RemanenceObligation(o["kind"], o["consumer_op_n"], o["consumer_uid"], [(a, b) for a, b in o["consumed"]],
                                [(a, b) for a, b in o["remaining_dirty"]], [_hop_from_rpc(c) for c in o["chain"]],
                                bool(o["exact_chain"]), bool(o["proven_origin"]), o.get("indirect_size"))
            for o in ans["obligations"]]


def to_suspect_findings(obligations: list[RemanenceObligation], *,
                        kernel_by_op: dict[int, str] | None = None) -> list[Finding]:
    km = kernel_by_op or {}
    return [Finding(
        kind=ob.kind, tier=SUSPECT, kernel=km.get(ob.consumer_op_n, f"<op {ob.consumer_op_n}>"),
        address=f"uid:{ob.consumer_uid} " + ", ".join(f"[{a}, {b})" for a, b in ob.remaining_dirty[:8]),
        message=(f"{ob.kind} at op {ob.consumer_op_n}: {ob.dirty_bytes} unwritten/remanent byte(s) "
                 f"in uid {ob.consumer_uid}"),
        details={"source": "hazard-remanence", "consumer_op_n": ob.consumer_op_n, "consumer_uid": ob.consumer_uid,
                 "dirty_bytes": ob.dirty_bytes, "indirect_size": ob.indirect_size,
                 "exact_chain": ob.exact_chain, "proven_origin": ob.proven_origin},
        obs={"remanence": ob.to_lean_payload()}) for ob in obligations if ob.remaining_dirty]
