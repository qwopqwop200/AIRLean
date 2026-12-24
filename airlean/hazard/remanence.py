"""Multi-hop cross-dispatch data-remanence, recycled-heap & indirect-args provenance tracker.

Extracts multi-hop dispatch/blit/heap/indirect-arg byte-interval provenance chains from recorded
`Trace` objects and evaluates remanence and indirect-args unwritten-read obligations mirroring
`lean/AIRLean/Hazard/Remanence.lean`.

Zero-FP rule ("Python searches, Lean decides"):
  - Interval algebra matches `AIRLean.Hazard.Ivs` (canonical sorted disjoint half-open `[lo, hi)`).
  - Physical heap overlap matching mirrors `AIRLean.HeapAlias.aliasOverlap`.
  - `to_suspect_findings` ONLY emits `SUSPECT` findings; promotion to `DEFINITE` is solely decided
    by `AIRLean.Hazard.Remanence.remanenceTier` / `indirectUnwrittenTier`.
"""
from __future__ import annotations

from dataclasses import dataclass, field

from airlean.dispatch import SUSPECT, Finding

from .trace import Trace

VALID_INDIRECT_SIZES: frozenset[int] = frozenset({8, 12, 24})
Interval = tuple[int, int]
Ivs = list[Interval]


# --- Canonical sorted disjoint half-open interval sets (mirror of AIRLean.Hazard.Ivs) ---


def ivs_insert(xs: Ivs, lo: int, hi: int) -> Ivs:
    """Insert `[lo, hi)` into canonical interval set `xs`, coalescing overlapping/adjacent spans."""
    if lo >= hi:
        return list(xs)
    out: Ivs = []
    cur_lo, cur_hi = lo, hi
    placed = False
    for a, b in xs:
        if cur_hi < a:
            if not placed:
                out.append((cur_lo, cur_hi))
                placed = True
            out.append((a, b))
        elif b < cur_lo:
            out.append((a, b))
        else:
            cur_lo = min(cur_lo, a)
            cur_hi = max(cur_hi, b)
    if not placed:
        out.append((cur_lo, cur_hi))
    return out


def ivs_from_runs(runs: list[Interval]) -> Ivs:
    """Build a canonical interval set from an arbitrary list of `(lo, hi)` half-open runs."""
    acc: Ivs = []
    for lo, hi in runs:
        acc = ivs_insert(acc, lo, hi)
    return acc


def ivs_subtract(xs: Ivs, lo: int, hi: int) -> Ivs:
    """Remove `[lo, hi)` from canonical interval set `xs`."""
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
    """Remove every interval in `written` from `dirty`."""
    acc = list(dirty)
    for lo, hi in written:
        acc = ivs_subtract(acc, lo, hi)
    return acc


def ivs_union(xs: Ivs, ys: Ivs) -> Ivs:
    """Set union of two canonical interval sets."""
    acc = list(xs)
    for lo, hi in ys:
        acc = ivs_insert(acc, lo, hi)
    return acc


def ivs_inter(xs: Ivs, ys: Ivs) -> Ivs:
    """Linear-time intersection of two canonical interval sets."""
    out: Ivs = []
    i = j = 0
    while i < len(xs) and j < len(ys):
        a, b = xs[i]
        c, d = ys[j]
        if b <= c:
            i += 1
        elif d <= a:
            j += 1
        else:
            lo = max(a, c)
            hi = min(b, d)
            if lo < hi:
                out.append((lo, hi))
            if b <= d:
                i += 1
            else:
                j += 1
    return out


def ivs_shift_slice(xs: Ivs, src_off: int, dst_off: int, size: int) -> Ivs:
    """Intersect `xs` with `[src_off, src_off + size)` and shift into `[dst_off, dst_off + size)`."""
    if size <= 0:
        return []
    sliced = ivs_inter(xs, [(src_off, src_off + size)])
    acc: Ivs = []
    for a, b in sliced:
        acc = ivs_insert(acc, a - src_off + dst_off, b - src_off + dst_off)
    return acc


# --- Physical MTLHeap alias overlap (mirror of AIRLean.HeapAlias) ---


@dataclass(frozen=True)
class HeapBufRange:
    uid: int
    heap_uid: int
    heap_type: int  # 0 = automatic, 1 = placement
    addr: int
    heap_off: int
    length: int
    aliasable: bool = False
    untracked: bool = False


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
    """Compute exact or approximate physical overlap between two distinct heap buffers."""
    if (
        r1.uid == r2.uid
        or r1.heap_uid == 0
        or r1.heap_uid != r2.heap_uid
        or r1.length <= 0
        or r2.length <= 0
    ):
        return None
    bases: tuple[int, int] | None = None
    if r1.addr != 0 and r2.addr != 0:
        bases = (r1.addr, r2.addr)
    elif r1.heap_type == 1 and r2.heap_type == 1:
        bases = (r1.heap_off, r2.heap_off)
    if bases is not None:
        b1, b2 = bases
        lo = max(b1, b2)
        hi = min(b1 + r1.length, b2 + r2.length)
        if lo < hi:
            return HeapOverlap(r1.uid, r2.uid, r1.heap_uid, True, lo - b1, lo - b2, hi - lo)
        return None
    if r1.aliasable or r2.aliasable:
        return HeapOverlap(r1.uid, r2.uid, r1.heap_uid, False, 0, 0, min(r1.length, r2.length))
    return None


# --- Multi-hop provenance chain records ---


@dataclass(frozen=True)
class HopStepRecord:
    op_n: int
    kind: str  # alloc_uninit | dispatch_write | blit_fill | blit_copy | heap_alias
    uid: int
    src_uid: int | None = None
    ranges: Ivs = field(default_factory=list)
    src_off: int = 0
    dst_off: int = 0
    size: int = 0
    exact: bool = True


@dataclass(frozen=True)
class RemanenceObligation:
    kind: str  # remanence-chain | indirect-unwritten-read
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

    def to_lean_payload(self) -> dict:
        """Serialize obligation for `AIRLean.Hazard.Remanence` verification."""
        return {
            "kind": self.kind,
            "consumer_op_n": self.consumer_op_n,
            "consumer_uid": self.consumer_uid,
            "consumed_ranges": [list(iv) for iv in self.consumed_ranges],
            "remaining_dirty": [list(iv) for iv in self.remaining_dirty],
            "exact_chain": self.exact_chain,
            "proven_origin": self.proven_origin,
            "indirect_size": self.indirect_size,
            "hops": [
                {
                    "op_n": h.op_n,
                    "kind": h.kind,
                    "uid": h.uid,
                    "src_uid": h.src_uid,
                    "ranges": [list(iv) for iv in h.ranges],
                    "src_off": h.src_off,
                    "dst_off": h.dst_off,
                    "size": h.size,
                    "exact": h.exact,
                }
                for h in self.chain
            ],
        }


def _buf_ranges_from_trace(trace: Trace) -> list[HeapBufRange]:
    out: list[HeapBufRange] = []
    for uid, info in sorted(trace.buffers.items()):
        length = int(info.get("len") or info.get("length") or 0)
        out.append(
            HeapBufRange(
                uid=int(uid),
                heap_uid=int(info.get("heap_uid") or 0),
                heap_type=int(info.get("heap_type") or 0),
                addr=int(info.get("gpu_addr") or 0),
                heap_off=int(info.get("heap_offset") or 0),
                length=length,
                aliasable=bool(info.get("aliasable")),
                untracked=(info.get("hazard") == "untracked"),
            )
        )
    return out


def extract_remanence_obligations(
    trace: Trace,
    *,
    written_by_op: dict[int, dict[int, list[Interval]]] | None = None,
    read_by_op: dict[int, dict[int, list[Interval]]] | None = None,
    uninit_uids: set[int] | None = None,
    exact_ops: set[int] | None = None,
) -> list[RemanenceObligation]:
    """Extract multi-hop remanence and indirect-args unwritten-read obligations from `trace`.

    Args:
        trace: Recorded `Trace` for one process image.
        written_by_op: Optional map `op.n -> {uid -> [(lo, hi), ...]}` of exact complete writes.
        read_by_op: Optional map `op.n -> {uid -> [(lo, hi), ...]}` of exact reads per dispatch.
        uninit_uids: Buffer uids known allocated uninitialized (in addition to `info["uninit"]`).
        exact_ops: Optional set of `op.n` whose access sets are complete and untainted.
    """
    written_by_op = written_by_op or {}
    read_by_op = read_by_op or {}
    uninit_set = set(uninit_uids or ())

    dirty: dict[int, Ivs] = {}
    proven_origin: dict[int, bool] = {}
    chain_exact: dict[int, bool] = {}
    hops: list[HopStepRecord] = []

    buf_ranges = _buf_ranges_from_trace(trace)
    for r in buf_ranges:
        info = trace.buffers.get(r.uid) or {}
        if (r.uid in uninit_set or bool(info.get("uninit"))) and r.length > 0:
            dirty[r.uid] = [(0, r.length)]
            proven_origin[r.uid] = True
            chain_exact[r.uid] = True
            hops.append(
                HopStepRecord(
                    op_n=int(info.get("n") or 0),
                    kind="alloc_uninit",
                    uid=r.uid,
                    ranges=[(0, r.length)],
                    size=r.length,
                    exact=True,
                )
            )

    # Seed recycled-heap / placement-heap alias overlaps in allocation order
    ordered_heap = sorted(
        (r for r in buf_ranges if r.heap_uid != 0 and r.length > 0),
        key=lambda r: (int((trace.buffers.get(r.uid) or {}).get("n") or 0), r.uid),
    )
    for i, r_prior in enumerate(ordered_heap):
        for r_new in ordered_heap[i + 1 :]:
            ov = alias_overlap(r_prior, r_new)
            if ov is None:
                continue
            new_iv = (ov.off_b, ov.off_b + ov.span)
            dirty[r_new.uid] = ivs_insert(dirty.get(r_new.uid, []), new_iv[0], new_iv[1])
            proven_origin[r_new.uid] = proven_origin.get(r_new.uid, False) or ov.exact
            chain_exact[r_new.uid] = chain_exact.get(r_new.uid, True) and ov.exact
            hops.append(
                HopStepRecord(
                    op_n=int((trace.buffers.get(r_new.uid) or {}).get("n") or 0),
                    kind="heap_alias",
                    uid=r_new.uid,
                    src_uid=r_prior.uid,
                    ranges=[new_iv],
                    src_off=ov.off_a,
                    dst_off=ov.off_b,
                    size=ov.span,
                    exact=ov.exact,
                )
            )

    obligations: list[RemanenceObligation] = []
    ops = sorted(trace.ops, key=lambda o: o.n)
    for op in ops:
        if op.kind == "fill":
            for dst_uid, w_runs in op.writes.items():
                w_ivs = ivs_from_runs(w_runs)
                dirty[dst_uid] = ivs_clear(dirty.get(dst_uid, []), w_ivs)
                for lo, hi in w_ivs:
                    hops.append(
                        HopStepRecord(
                            op_n=op.n,
                            kind="blit_fill",
                            uid=dst_uid,
                            ranges=[(lo, hi)],
                            dst_off=lo,
                            size=hi - lo,
                            exact=True,
                        )
                    )
        elif op.kind == "copy":
            src_items = list(op.reads.items())
            dst_items = list(op.writes.items())
            if src_items and dst_items:
                src_uid, src_runs = src_items[0]
                dst_uid, dst_runs = dst_items[0]
                if src_runs and dst_runs:
                    src_lo, src_hi = src_runs[0]
                    dst_lo, dst_hi = dst_runs[0]
                    size = min(src_hi - src_lo, dst_hi - dst_lo)
                    if size > 0:
                        cleared = ivs_subtract(dirty.get(dst_uid, []), dst_lo, dst_lo + size)
                        copied = ivs_shift_slice(dirty.get(src_uid, []), src_lo, dst_lo, size)
                        dirty[dst_uid] = ivs_union(cleared, copied)
                        if copied:
                            proven_origin[dst_uid] = proven_origin.get(dst_uid, False) or proven_origin.get(
                                src_uid, False
                            )
                            chain_exact[dst_uid] = chain_exact.get(dst_uid, True) and chain_exact.get(src_uid, True)
                        hops.append(
                            HopStepRecord(
                                op_n=op.n,
                                kind="blit_copy",
                                uid=dst_uid,
                                src_uid=src_uid,
                                ranges=[(dst_lo, dst_lo + size)],
                                src_off=src_lo,
                                dst_off=dst_lo,
                                size=size,
                                exact=True,
                            )
                        )
        elif op.kind in ("indirect_args", "icb_range"):
            for src_uid, r_runs in op.reads.items():
                for lo, hi in r_runs:
                    sz = hi - lo
                    if sz not in VALID_INDIRECT_SIZES:
                        continue
                    consumed = [(lo, hi)]
                    rem = ivs_inter(dirty.get(src_uid, []), consumed)
                    if rem:
                        op_exact = exact_ops is None or op.n in exact_ops
                        obligations.append(
                            RemanenceObligation(
                                kind="indirect-unwritten-read",
                                consumer_op_n=op.n,
                                consumer_uid=src_uid,
                                consumed_ranges=consumed,
                                remaining_dirty=rem,
                                chain=list(hops),
                                exact_chain=chain_exact.get(src_uid, False) and op_exact,
                                proven_origin=proven_origin.get(src_uid, False),
                                indirect_size=sz,
                            )
                        )
        elif op.kind == "dispatch":
            op_exact = exact_ops is None or op.n in exact_ops
            for uid, r_runs in read_by_op.get(op.n, {}).items():
                consumed = ivs_from_runs(r_runs)
                rem = ivs_inter(dirty.get(uid, []), consumed)
                if rem:
                    obligations.append(
                        RemanenceObligation(
                            kind="remanence-chain",
                            consumer_op_n=op.n,
                            consumer_uid=uid,
                            consumed_ranges=consumed,
                            remaining_dirty=rem,
                            chain=list(hops),
                            exact_chain=chain_exact.get(uid, False) and op_exact,
                            proven_origin=proven_origin.get(uid, False),
                        )
                    )
            for uid, w_runs in written_by_op.get(op.n, {}).items():
                w_ivs = ivs_from_runs(w_runs)
                dirty[uid] = ivs_clear(dirty.get(uid, []), w_ivs)
                hops.append(
                    HopStepRecord(
                        op_n=op.n,
                        kind="dispatch_write",
                        uid=uid,
                        ranges=w_ivs,
                        exact=op_exact,
                    )
                )

    return obligations


def to_suspect_findings(
    obligations: list[RemanenceObligation],
    *,
    kernel_by_op: dict[int, str] | None = None,
) -> list[Finding]:
    """Convert remanence obligations into strictly `SUSPECT` findings.

    Zero-FP rule: never emits `DEFINITE` directly from Python; Lean decides promotion.
    """
    kernel_by_op = kernel_by_op or {}
    findings: list[Finding] = []
    for ob in obligations:
        if not ob.remaining_dirty:
            continue
        kern = kernel_by_op.get(ob.consumer_op_n, f"<op {ob.consumer_op_n}>")
        spans_s = ", ".join(f"[{lo}, {hi})" for lo, hi in ob.remaining_dirty[:8])
        if ob.kind == "indirect-unwritten-read":
            msg = (
                f"indirect dispatch/ICB read ({ob.indirect_size} B) at op {ob.consumer_op_n} "
                f"consumes {ob.dirty_bytes} unwritten/remanent byte(s) in buffer uid {ob.consumer_uid} "
                f"at {spans_s}"
            )
        else:
            msg = (
                f"multi-hop remanence chain reaches op {ob.consumer_op_n} ({kern}): "
                f"{ob.dirty_bytes} uninitialized/remanent byte(s) in buffer uid {ob.consumer_uid} "
                f"at {spans_s}"
            )
        findings.append(
            Finding(
                kind=ob.kind,
                tier=SUSPECT,
                kernel=kern,
                address=f"uid:{ob.consumer_uid} {spans_s}",
                message=msg,
                details={
                    "source": "hazard-remanence",
                    "consumer_op_n": ob.consumer_op_n,
                    "consumer_uid": ob.consumer_uid,
                    "dirty_bytes": ob.dirty_bytes,
                    "indirect_size": ob.indirect_size,
                    "exact_chain": ob.exact_chain,
                    "proven_origin": ob.proven_origin,
                },
                obs={"remanence": ob.to_lean_payload()},
            )
        )
    return findings
