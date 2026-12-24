"""Multi-hop cross-dispatch data-remanence & indirect-args extractor gated by `wavecheck`."""
from __future__ import annotations

from dataclasses import dataclass, field
from typing import Any

from airlean.dispatch import SUSPECT, Finding
from airlean.lean import wavecheck

from .trace import Trace

VALID_INDIRECT_SIZES: frozenset[int] = frozenset({8, 12, 24})
Interval = tuple[int, int]
Ivs = list[Interval]


def ivs_insert(xs: Ivs, lo: int, hi: int) -> Ivs:
    if lo >= hi:
        return list(xs)
    out, cur_lo, cur_hi, placed = [], lo, hi, False
    for a, b in xs:
        if cur_hi < a:
            if not placed:
                out.append((cur_lo, cur_hi))
                placed = True
            out.append((a, b))
        elif b < cur_lo:
            out.append((a, b))
        else:
            cur_lo, cur_hi = min(cur_lo, a), max(cur_hi, b)
    if not placed:
        out.append((cur_lo, cur_hi))
    return out


def ivs_from_runs(runs: list[Interval]) -> Ivs:
    acc: Ivs = []
    for lo, hi in runs:
        acc = ivs_insert(acc, lo, hi)
    return acc


def ivs_subtract(xs: Ivs, lo: int, hi: int) -> Ivs:
    if lo >= hi:
        return list(xs)
    out: Ivs = []
    for a, b in xs:
        if hi <= a or b <= lo:
            out.append((a, b))
        else:
            if a < lo:
                out.append((a, lo))
            if hi < b:
                out.append((hi, b))
    return out


def ivs_clear(dirty: Ivs, written: Ivs) -> Ivs:
    acc = list(dirty)
    for lo, hi in written:
        acc = ivs_subtract(acc, lo, hi)
    return acc


def ivs_union(xs: Ivs, ys: Ivs) -> Ivs:
    acc = list(xs)
    for lo, hi in ys:
        acc = ivs_insert(acc, lo, hi)
    return acc


def ivs_inter(xs: Ivs, ys: Ivs) -> Ivs:
    out, i, j = [], 0, 0
    while i < len(xs) and j < len(ys):
        (a, b), (c, d) = xs[i], ys[j]
        if b <= c:
            i += 1
        elif d <= a:
            j += 1
        else:
            if (lo := max(a, c)) < (hi := min(b, d)):
                out.append((lo, hi))
            if b <= d:
                i += 1
            else:
                j += 1
    return out


def ivs_shift_slice(xs: Ivs, src_off: int, dst_off: int, size: int) -> Ivs:
    if size <= 0:
        return []
    return ivs_from_runs([(a - src_off + dst_off, b - src_off + dst_off) for a, b in ivs_inter(xs, [(src_off, src_off + size)])])


@dataclass(frozen=True)
class HeapBufRange:
    uid: int
    heap_uid: int
    heap_type: int
    addr: int
    heap_off: int
    length: int
    aliasable: bool = False
    untracked: bool = False

    def to_rpc(self) -> dict[str, Any]:
        return {
            "uid": self.uid, "heap_uid": self.heap_uid, "heap_type": self.heap_type, "addr": self.addr,
            "heap_off": self.heap_off, "len": self.length, "aliasable": self.aliasable, "untracked": self.untracked,
        }


@dataclass(frozen=True)
class HeapOverlap:
    u1: int
    u2: int
    heap_uid: int
    exact: bool
    off_a: int
    off_b: int
    span: int


def alias_overlap(r1: HeapBufRange, r2: HeapBufRange) -> HeapOverlap | None:
    if r1.uid == r2.uid or r1.heap_uid == 0 or r1.heap_uid != r2.heap_uid or r1.length <= 0 or r2.length <= 0:
        return None
    bases = ((r1.addr, r2.addr) if r1.addr and r2.addr
             else (r1.heap_off, r2.heap_off) if r1.heap_type == 1 and r2.heap_type == 1 else None)
    if bases is not None:
        lo, hi = max(bases[0], bases[1]), min(bases[0] + r1.length, bases[1] + r2.length)
        return HeapOverlap(r1.uid, r2.uid, r1.heap_uid, True, lo - bases[0], lo - bases[1], hi - lo) if lo < hi else None
    if r1.aliasable or r2.aliasable:
        return HeapOverlap(r1.uid, r2.uid, r1.heap_uid, False, 0, 0, min(r1.length, r2.length))
    return None


@dataclass(frozen=True)
class HopStepRecord:
    op_n: int
    kind: str
    uid: int
    src_uid: int | None = None
    ranges: Ivs = field(default_factory=list)
    src_off: int = 0
    dst_off: int = 0
    size: int = 0
    exact: bool = True
    prior_buf: HeapBufRange | None = None
    new_buf: HeapBufRange | None = None

    def to_rpc(self) -> dict[str, Any]:
        if self.kind == "alloc_uninit":
            return {"kind": "alloc_uninit", "op_n": self.op_n, "uid": self.uid, "len": self.size}
        if self.kind == "dispatch_write":
            return {"kind": "dispatch_write", "op_n": self.op_n, "uid": self.uid, "written": [list(iv) for iv in self.ranges]}
        if self.kind == "blit_fill":
            lo, hi = self.ranges[0] if self.ranges else (self.dst_off, self.dst_off + self.size)
            return {"kind": "blit_fill", "op_n": self.op_n, "uid": self.uid, "lo": lo, "hi": hi}
        if self.kind == "blit_copy":
            return {"kind": "blit_copy", "op_n": self.op_n, "src_uid": self.src_uid or 0, "dst_uid": self.uid,
                    "src_off": self.src_off, "dst_off": self.dst_off, "size": self.size}
        return {"kind": "heap_alias", "op_n": self.op_n,
                "prior": self.prior_buf.to_rpc() if self.prior_buf else {"uid": self.src_uid or 0, "len": self.size},
                "new": self.new_buf.to_rpc() if self.new_buf else {"uid": self.uid, "len": self.size}}


@dataclass(frozen=True)
class RemanenceObligation:
    kind: str
    consumer_op_n: int
    consumer_uid: int
    consumed_ranges: Ivs
    remaining_dirty: Ivs
    chain: list[HopStepRecord]
    exact_chain: bool
    proven_origin: bool
    indirect_size: int | None = None

    @property
    def dirty_bytes(self) -> int:
        return sum(hi - lo for lo, hi in self.remaining_dirty)

    def to_lean_payload(self) -> dict[str, Any]:
        return {
            "kind": self.kind, "consumer_op_n": self.consumer_op_n, "consumer_uid": self.consumer_uid,
            "consumed": [list(iv) for iv in self.consumed_ranges], "remaining_dirty": [list(iv) for iv in self.remaining_dirty],
            "exact_chain": self.exact_chain, "proven_origin": self.proven_origin,
            "indirect_size": self.indirect_size, "chain": [h.to_rpc() for h in self.chain],
        }


def decide_remanence_lean(ob: RemanenceObligation) -> str:
    chain_rpc = [h.to_rpc() for h in ob.chain]
    if ob.kind == "indirect-unwritten-read":
        lo = ob.consumed_ranges[0][0] if ob.consumed_ranges else 0
        ans = wavecheck.ask("indirect_unwritten", init=[], chain=chain_rpc, args_uid=ob.consumer_uid,
                            args_off=lo, args_size=ob.indirect_size or 0, exact_chain=ob.exact_chain)
    else:
        ans = wavecheck.ask("remanence", init=[], chain=chain_rpc, consumer_uid=ob.consumer_uid,
                            consumed=[list(iv) for iv in ob.consumed_ranges],
                            exact_chain=ob.exact_chain, proven_origin=ob.proven_origin)
    return str(ans.get("tier", "none"))


def extract_remanence_obligations(
    trace: Trace, *, written_by_op: dict[int, dict[int, list[Interval]]] | None = None,
    read_by_op: dict[int, dict[int, list[Interval]]] | None = None,
    uninit_uids: set[int] | None = None, exact_ops: set[int] | None = None,
) -> list[RemanenceObligation]:
    written_by_op, read_by_op, uninit_set = written_by_op or {}, read_by_op or {}, set(uninit_uids or ())
    dirty: dict[int, Ivs] = {}
    proven, exact, hops = {}, {}, []
    bufs = [
        HeapBufRange(int(u), int(i.get("heap_uid") or 0), int(i.get("heap_type") or 0), int(i.get("gpu_addr") or 0),
                     int(i.get("heap_offset") or 0), int(i.get("len") or i.get("length") or 0),
                     bool(i.get("aliasable")), i.get("hazard") == "untracked")
        for u, i in sorted(trace.buffers.items())
    ]
    for r in bufs:
        info = trace.buffers.get(r.uid) or {}
        if (r.uid in uninit_set or bool(info.get("uninit"))) and r.length > 0:
            dirty[r.uid], proven[r.uid], exact[r.uid] = [(0, r.length)], True, True
            hops.append(HopStepRecord(int(info.get("n") or 0), "alloc_uninit", r.uid, ranges=[(0, r.length)], size=r.length))
    heap_bufs = sorted((r for r in bufs if r.heap_uid and r.length > 0),
                       key=lambda r: (int((trace.buffers.get(r.uid) or {}).get("n") or 0), r.uid))
    for i, rp in enumerate(heap_bufs):
        for rn in heap_bufs[i + 1 :]:
            if (ov := alias_overlap(rp, rn)) is not None:
                iv = (ov.off_b, ov.off_b + ov.span)
                dirty[rn.uid] = ivs_insert(dirty.get(rn.uid, []), iv[0], iv[1])
                proven[rn.uid] = proven.get(rn.uid, False) or ov.exact
                exact[rn.uid] = exact.get(rn.uid, True) and ov.exact
                hops.append(HopStepRecord(int((trace.buffers.get(rn.uid) or {}).get("n") or 0), "heap_alias",
                                          rn.uid, rp.uid, [iv], ov.off_a, ov.off_b, ov.span, ov.exact, rp, rn))
    obs: list[RemanenceObligation] = []
    for op in sorted(trace.ops, key=lambda o: o.n):
        if op.kind == "fill":
            for uid, runs in op.writes.items():
                w = ivs_from_runs(runs)
                dirty[uid] = ivs_clear(dirty.get(uid, []), w)
                hops.extend(HopStepRecord(op.n, "blit_fill", uid, ranges=[(a, b)], dst_off=a, size=b - a) for a, b in w)
        elif op.kind == "copy" and op.reads and op.writes:
            (su, sr), (du, dr) = next(iter(op.reads.items())), next(iter(op.writes.items()))
            if sr and dr and (sz := min(sr[0][1] - sr[0][0], dr[0][1] - dr[0][0])) > 0:
                copied = ivs_shift_slice(dirty.get(su, []), sr[0][0], dr[0][0], sz)
                dirty[du] = ivs_union(ivs_subtract(dirty.get(du, []), dr[0][0], dr[0][0] + sz), copied)
                if copied:
                    proven[du], exact[du] = proven.get(du, False) or proven.get(su, False), exact.get(du, True) and exact.get(su, True)
                hops.append(HopStepRecord(op.n, "blit_copy", du, su, [(dr[0][0], dr[0][0] + sz)], sr[0][0], dr[0][0], sz))
        elif op.kind in ("indirect_args", "icb_range"):
            for uid, runs in op.reads.items():
                for lo, hi in runs:
                    if (sz := hi - lo) in VALID_INDIRECT_SIZES and (rem := ivs_inter(dirty.get(uid, []), [(lo, hi)])):
                        obs.append(RemanenceObligation("indirect-unwritten-read", op.n, uid, [(lo, hi)], rem, list(hops),
                                                       exact.get(uid, False) and (exact_ops is None or op.n in exact_ops),
                                                       proven.get(uid, False), sz))
        elif op.kind == "dispatch":
            op_ex = exact_ops is None or op.n in exact_ops
            for uid, runs in read_by_op.get(op.n, {}).items():
                cons = ivs_from_runs(runs)
                if rem := ivs_inter(dirty.get(uid, []), cons):
                    obs.append(RemanenceObligation("remanence-chain", op.n, uid, cons, rem, list(hops),
                                                   exact.get(uid, False) and op_ex, proven.get(uid, False)))
            for uid, runs in written_by_op.get(op.n, {}).items():
                w = ivs_from_runs(runs)
                dirty[uid] = ivs_clear(dirty.get(uid, []), w)
                hops.append(HopStepRecord(op.n, "dispatch_write", uid, ranges=w, exact=op_ex))
    return obs


def to_suspect_findings(
    obligations: list[RemanenceObligation], *, kernel_by_op: dict[int, str] | None = None
) -> list[Finding]:
    kmap = kernel_by_op or {}
    return [
        Finding(
            kind=ob.kind, tier=SUSPECT, kernel=kmap.get(ob.consumer_op_n, f"<op {ob.consumer_op_n}>"),
            address=f"uid:{ob.consumer_uid} " + ", ".join(f"[{a}, {b})" for a, b in ob.remaining_dirty[:8]),
            message=f"{ob.kind} at op {ob.consumer_op_n}: {ob.dirty_bytes} unwritten/remanent byte(s) in uid {ob.consumer_uid}",
            details={"source": "hazard-remanence", "consumer_op_n": ob.consumer_op_n, "consumer_uid": ob.consumer_uid,
                     "dirty_bytes": ob.dirty_bytes, "indirect_size": ob.indirect_size,
                     "exact_chain": ob.exact_chain, "proven_origin": ob.proven_origin},
            obs={"remanence": ob.to_lean_payload()},
        )
        for ob in obligations if ob.remaining_dirty
    ]
