"""The performance channel (docs/usage.md "Performance channel").

Facts about speed, kept apart from correctness. A PerfNote is not a Finding: it has no tier, is
never added to the findings, and never changes the exit status, --fail-on, a baseline or the
findings document. Notes go to `<rec>.perf.jsonl` (a header line, then one note per line) and to
a section of their own on the terminal. Nothing here runs unless asked for: `airlean perf REC`,
`airlean analyze --perf`, `airlean export --gputrace`.

  perf-time        GPU time of one launch signature replayed alone: recorded inputs,
                   shader validation off, one dispatch per command buffer, a warm-up run, then
                   TIME_RUNS timed runs (median and range of GPUEndTime - GPUStartTime). Ranked
                   by the median times the number of launches with that signature, so the user
                   knows which launches to export with `--gputrace` for Xcode.
  perf-dead-write  bytes a launch (or blit) wrote that a later operation of the same
                   command buffer overwrote before any operation read them.
  perf-noop-write  a launch whose every written byte already held the value it wrote.
  perf-access      per kernel and IR line, the SIMD accesses of device memory with their
                   64-byte segments and the minimum, and of threadgroup memory with every lane
                   on one word mod 32 (the two effects measured on M4, docs/apple-gpu.md 11).
  perf-occupancy   exact MTLComputePipelineState runtime facts (maxTotalThreadsPerThreadgroup,
                   threadExecutionWidth, staticThreadgroupMemoryLength) combined with recorded
                   dynamic threadgroup memory and threads_per_threadgroup.
  perf-simd-util   exact SIMD lane utilization when threads_per_threadgroup is not a multiple of
                   MTLComputePipelineState.threadExecutionWidth (active, total, and idle lanes).
  perf-redundant-barrier
                   advisory threadgroup barrier site whose adjacent intervals were checked for
                   race-free merging (`AIRLean.Prove.RedundantBarrier`); strictly non-tiered.
The facts come from the Lean finder's access-set run of every threadgroup (the race checker's,
hazard.access.run_access), which with `simd` also groups lane accesses and counts them per IR
line (lean/AIRLean/Sem/PerfFacts.lean), at most FACT_MAX_LAUNCHES launches per recording. Lean
compares those access sets too (hazardcheck `perf_dead`, `perf_noop`,
lean/AIRLean/Access/PerfWrites.lean); Python picks the launches, sends the sets and prints the notes.
Only untainted addresses count; a dead or no-op write needs complete access sets. They say what
happened in this recording, never that code is slow.
"""
from __future__ import annotations

import json
import statistics
import sys
import threading
from collections.abc import Sequence
from dataclasses import asdict, dataclass, field
from pathlib import Path

from airlean.dispatch import Dispatch
from airlean.errors import ToolError

TIME_RUNS = 5           # timed runs per launch signature, after one warm-up run
TIME_BATCH = 8          # launches timed per worker process
TIME_TIMEOUT = 30.0     # seconds for one run of one launch
SCHEMA = ("airlean-perf", 1)
_WORKER_LOCAL = threading.local()


@dataclass
class PerfNote:
    # perf-time, perf-dead-write, perf-noop-write, perf-access,
    # perf-occupancy, perf-simd-util, perf-redundant-barrier
    kind: str
    kernel: str
    quantity: dict              # what was measured or counted, with units in the key names
    method: str                 # how
    seq: int | None = None   # the launch it was measured on
    pid: int = 0
    coverage: str = ""          # what part of the work the numbers cover
    extra: dict = field(default_factory=dict)

    def to_dict(self) -> dict:
        return {k: v for k, v in asdict(self).items() if v not in (None, "", {})}


def path_of(rec) -> Path:
    """`<rec>.perf.jsonl`, named like the recording's side files (airlean.record.reader.SIDE_FILES)."""
    return Path(f"{rec}.perf.jsonl")


def write(rec, notes: list, skipped: list, environment: dict) -> Path:
    """`<rec>.perf.jsonl`: a header (schema, environment, what was not measured), then the notes."""
    from airlean.cli.formatting import tidy
    p = path_of(rec)
    head = {"schema": SCHEMA[0], "schema_version": SCHEMA[1], "recording": tidy(str(rec)),
            "environment": environment, "not_measured": skipped}
    p.write_text("".join(json.dumps(x) + "\n" for x in [head] + [n.to_dict() for n in notes]))
    return p


def load(path: Path | str) -> tuple[dict, list[PerfNote]]:
    """Read a `<rec>.perf.jsonl` file: `(header, [PerfNote, ...])`."""
    from airlean.errors import UsageError
    p = Path(path)
    if not p.exists():
        raise UsageError(f"no perf file {p}")
    lines = [ln for ln in p.read_text(encoding="utf-8", errors="replace").splitlines() if ln.strip()]
    if not lines:
        raise UsageError(f"{p}: empty perf file")
    try:
        head = json.loads(lines[0])
    except ValueError as e:
        raise UsageError(f"{p}: invalid perf header: {e}") from None
    if not isinstance(head, dict) or head.get("schema") != SCHEMA[0]:
        raise UsageError(f"{p}: not an airlean-perf file")
    notes: list[PerfNote] = []
    for i, ln in enumerate(lines[1:], 2):
        try:
            row = json.loads(ln)
        except ValueError as e:
            raise UsageError(f"{p}:{i}: invalid perf note: {e}") from None
        if not isinstance(row, dict) or "kind" not in row or "kernel" not in row:
            continue
        notes.append(PerfNote(
            kind=str(row["kind"]),
            kernel=str(row["kernel"]),
            quantity=dict(row.get("quantity") or {}),
            method=str(row.get("method") or ""),
            seq=row.get("seq"),
            pid=int(row.get("pid", 0) or 0),
            coverage=str(row.get("coverage") or ""),
            extra=dict(row.get("extra") or {}),
        ))
    return head, notes


def diff(old_path: Path | str, new_path: Path | str) -> dict:
    """Factual comparison between two `.perf.jsonl` files (no tier, no pass/fail, exit 0)."""
    old_head, old_notes = load(old_path)
    new_head, new_notes = load(new_path)

    def _time_by_kernel(notes: list[PerfNote]) -> dict[str, dict]:
        agg: dict[str, dict] = {}
        for n in notes:
            if n.kind != "perf-time":
                continue
            q = n.quantity
            cur = agg.setdefault(n.kernel, {"total_s": 0.0, "launches": 0, "medians": []})
            cur["total_s"] += float(q.get("total_s", 0.0))
            cur["launches"] += int(q.get("launches", 0))
            cur["medians"].append(float(q.get("median_s", 0.0)))
        for cur in agg.values():
            cur["median_s"] = statistics.median(cur["medians"]) if cur["medians"] else 0.0
            del cur["medians"]
        return agg

    def _bytes_by_kernel(notes: list[PerfNote], kind: str) -> dict[str, int]:
        agg: dict[str, int] = {}
        for n in notes:
            if n.kind == kind:
                agg[n.kernel] = agg.get(n.kernel, 0) + int(n.quantity.get("bytes", 0))
        return agg

    def _access_by_site(notes: list[PerfNote]) -> dict[tuple, dict]:
        agg: dict[tuple, dict] = {}
        for n in notes:
            if n.kind != "perf-access":
                continue
            x = n.extra
            key = (n.kernel, int(x.get("line", 0)), str(x.get("space", "")), str(x.get("access", "")))
            agg[key] = n.quantity
        return agg

    def _opt_int(q: dict, key: str) -> int | None:
        v = q.get(key)
        if v is None or isinstance(v, bool):
            return None
        try:
            return int(v)
        except (TypeError, ValueError):
            return None

    def _occ_by_kernel(notes: list[PerfNote]) -> dict[str, dict]:
        agg: dict[str, dict] = {}
        for n in notes:
            if n.kind != "perf-occupancy":
                continue
            q = n.quantity
            cur = agg.setdefault(n.kernel, {
                "max_total_threads_per_threadgroup": None,
                "thread_execution_width": None,
                "static_threadgroup_memory_length": None,
                "dynamic_threadgroup_memory_bytes": None,
                "total_threadgroup_memory_bytes": None,
                "aligned_only": True,
            })
            mt = _opt_int(q, "max_total_threads_per_threadgroup")
            if mt is not None:
                prev = cur["max_total_threads_per_threadgroup"]
                cur["max_total_threads_per_threadgroup"] = mt if prev is None else min(prev, mt)
            w = _opt_int(q, "thread_execution_width")
            if w is not None:
                prev = cur["thread_execution_width"]
                cur["thread_execution_width"] = w if prev is None else min(prev, w)
            st = _opt_int(q, "static_threadgroup_memory_length")
            if st is not None:
                prev = cur["static_threadgroup_memory_length"]
                cur["static_threadgroup_memory_length"] = st if prev is None else max(prev, st)
            dy = _opt_int(q, "dynamic_threadgroup_memory_bytes")
            if dy is not None:
                prev = cur["dynamic_threadgroup_memory_bytes"]
                cur["dynamic_threadgroup_memory_bytes"] = dy if prev is None else max(prev, dy)
            tot = _opt_int(q, "total_threadgroup_memory_bytes")
            if tot is None and st is not None and dy is not None:
                tot = st + dy
            if tot is not None:
                prev = cur["total_threadgroup_memory_bytes"]
                cur["total_threadgroup_memory_bytes"] = tot if prev is None else max(prev, tot)
            tg = _opt_int(q, "tg_threads")
            if not (tg is not None and tg > 0 and w is not None and w > 0 and tg % w == 0):
                cur["aligned_only"] = False
        return agg

    def _simd_by_kernel(notes: list[PerfNote]) -> dict[str, dict]:
        agg: dict[str, dict] = {}
        for n in notes:
            if n.kind != "perf-simd-util":
                continue
            q = n.quantity
            util = q.get("utilization")
            wasted = _opt_int(q, "wasted_lanes")
            if util is None or wasted is None:
                continue
            util_f = float(util)
            cand = {
                "utilization": util_f,
                "wasted_lanes": wasted,
                "active_lanes": _opt_int(q, "active_lanes"),
                "total_lanes": _opt_int(q, "total_lanes"),
                "thread_execution_width": _opt_int(q, "thread_execution_width"),
            }
            prev = agg.get(n.kernel)
            if prev is None or (util_f, -wasted) < (prev["utilization"], -prev["wasted_lanes"]):
                agg[n.kernel] = cand
        return agg

    ot, nt = _time_by_kernel(old_notes), _time_by_kernel(new_notes)
    timing_rows = []
    for k in sorted(set(ot) | set(nt)):
        a, b = ot.get(k), nt.get(k)
        old_tot = a["total_s"] if a else 0.0
        new_tot = b["total_s"] if b else 0.0
        old_med = a["median_s"] if a else 0.0
        new_med = b["median_s"] if b else 0.0
        timing_rows.append({
            "kernel": k,
            "status": "both" if (a and b) else ("added" if b else "removed"),
            "old_launches": a["launches"] if a else 0,
            "new_launches": b["launches"] if b else 0,
            "old_median_s": old_med,
            "new_median_s": new_med,
            "delta_median_s": new_med - old_med,
            "ratio_median": (new_med / old_med) if old_med > 0 and new_med > 0 else None,
            "old_total_s": old_tot,
            "new_total_s": new_tot,
            "delta_total_s": new_tot - old_tot,
            "ratio_total": (new_tot / old_tot) if old_tot > 0 and new_tot > 0 else None,
        })
    timing_rows.sort(key=lambda r: -abs(r["delta_total_s"]))

    def _diff_bytes(kind: str) -> list[dict]:
        oa, nb = _bytes_by_kernel(old_notes, kind), _bytes_by_kernel(new_notes, kind)
        rows = []
        for k in sorted(set(oa) | set(nb)):
            o, n = oa.get(k, 0), nb.get(k, 0)
            if o != n:
                rows.append({"kernel": k, "old_bytes": o, "new_bytes": n, "delta_bytes": n - o})
        rows.sort(key=lambda r: -abs(r["delta_bytes"]))
        return rows

    oa, na = _access_by_site(old_notes), _access_by_site(new_notes)
    access_rows = []
    for key in sorted(set(oa) | set(na)):
        k, line, space, access = key
        qa, qb = oa.get(key), na.get(key)
        if space == "device":
            old_v = (qa["segments_64B"] / max(1, qa["simd_accesses"])) if qa else None
            new_v = (qb["segments_64B"] / max(1, qb["simd_accesses"])) if qb else None
            metric = "segments_64B_per_simd_access"
        else:
            old_v = int(qa.get("same_word_mod_32", 0)) if qa else None
            new_v = int(qb.get("same_word_mod_32", 0)) if qb else None
            metric = "same_word_mod_32"
        if old_v != new_v:
            access_rows.append({
                "kernel": k, "line": line, "space": space, "access": access,
                "metric": metric, "old": old_v, "new": new_v,
                "delta": (new_v - old_v) if (old_v is not None and new_v is not None) else None,
            })

    oo, no = _occ_by_kernel(old_notes), _occ_by_kernel(new_notes)
    occupancy_rows = []
    for k in sorted(set(oo) | set(no)):
        a, b = oo.get(k), no.get(k)
        old_mt = a["max_total_threads_per_threadgroup"] if a else None
        new_mt = b["max_total_threads_per_threadgroup"] if b else None
        old_w = a["thread_execution_width"] if a else None
        new_w = b["thread_execution_width"] if b else None
        old_st = a["static_threadgroup_memory_length"] if a else None
        new_st = b["static_threadgroup_memory_length"] if b else None
        old_dy = a["dynamic_threadgroup_memory_bytes"] if a else None
        new_dy = b["dynamic_threadgroup_memory_bytes"] if b else None
        old_tot_tg = a["total_threadgroup_memory_bytes"] if a else None
        new_tot_tg = b["total_threadgroup_memory_bytes"] if b else None
        changes = []
        if old_mt != new_mt:
            changes.append("max_total_threads_per_threadgroup")
        if old_w != new_w:
            changes.append("thread_execution_width")
        if old_tot_tg != new_tot_tg:
            changes.append("total_threadgroup_memory_bytes")
        elif old_st != new_st or old_dy != new_dy:
            changes.append("threadgroup_memory_split")
        if a and b and not changes:
            continue
        occupancy_rows.append({
            "kernel": k,
            "status": "both" if (a and b) else ("added" if b else "removed"),
            "old_max_total_threads_per_threadgroup": old_mt,
            "new_max_total_threads_per_threadgroup": new_mt,
            "delta_max_total_threads_per_threadgroup": (new_mt - old_mt)
            if (old_mt is not None and new_mt is not None) else None,
            "old_thread_execution_width": old_w,
            "new_thread_execution_width": new_w,
            "old_static_threadgroup_memory_length": old_st,
            "new_static_threadgroup_memory_length": new_st,
            "old_dynamic_threadgroup_memory_bytes": old_dy,
            "new_dynamic_threadgroup_memory_bytes": new_dy,
            "old_total_threadgroup_memory_bytes": old_tot_tg,
            "new_total_threadgroup_memory_bytes": new_tot_tg,
            "delta_total_threadgroup_memory_bytes": (new_tot_tg - old_tot_tg)
            if (old_tot_tg is not None and new_tot_tg is not None) else None,
            "changes": changes,
        })

    os_, ns_ = _simd_by_kernel(old_notes), _simd_by_kernel(new_notes)
    simd_util_rows = []
    for k in sorted(set(os_) | set(ns_)):
        a, b = os_.get(k), ns_.get(k)
        # If one side had no perf-simd-util note but perf-occupancy proves 100% aligned launches,
        # compare against exact 1.0 utilization (0 wasted lanes).
        if a is None and k in oo and oo[k]["aligned_only"]:
            a = {"utilization": 1.0, "wasted_lanes": 0, "active_lanes": None, "total_lanes": None,
                 "thread_execution_width": oo[k]["thread_execution_width"]}
        if b is None and k in no and no[k]["aligned_only"]:
            b = {"utilization": 1.0, "wasted_lanes": 0, "active_lanes": None, "total_lanes": None,
                 "thread_execution_width": no[k]["thread_execution_width"]}
        ou = a["utilization"] if a else None
        nu = b["utilization"] if b else None
        ow = a["wasted_lanes"] if a else None
        nw = b["wasted_lanes"] if b else None
        if a and b and abs(ou - nu) <= 1e-12 and ow == nw:
            continue
        simd_util_rows.append({
            "kernel": k,
            "status": "both" if (a and b) else ("added" if b else "removed"),
            "old_utilization": ou,
            "new_utilization": nu,
            "delta_utilization": (nu - ou) if (ou is not None and nu is not None) else None,
            "old_wasted_lanes": ow,
            "new_wasted_lanes": nw,
            "delta_wasted_lanes": (nw - ow) if (ow is not None and nw is not None) else None,
        })

    old_env = old_head.get("environment") or {}
    new_env = new_head.get("environment") or {}
    env_diffs = {
        k: {"old": old_env.get(k), "new": new_env.get(k)}
        for k in ("gpu", "macos", "macos_build")
        if old_env.get(k) != new_env.get(k)
    }

    from airlean.cli.formatting import tidy
    old_total = sum(r["old_total_s"] for r in timing_rows)
    new_total = sum(r["new_total_s"] for r in timing_rows)
    return {
        "schema": "airlean-perf-diff",
        "schema_version": 1,
        "tiered": False,
        "old": tidy(str(old_path)),
        "new": tidy(str(new_path)),
        "environment_diffs": env_diffs,
        "old_total_s": old_total,
        "new_total_s": new_total,
        "delta_total_s": new_total - old_total,
        "timing": timing_rows,
        "dead_writes": _diff_bytes("perf-dead-write"),
        "noop_writes": _diff_bytes("perf-noop-write"),
        "access": access_rows,
        "occupancy": occupancy_rows,
        "simd_util": simd_util_rows,
    }


def format_diff(res: dict, old_label: str | None = None, new_label: str | None = None) -> list[str]:
    """Human-readable factual perf diff lines (never tiered, always exit 0)."""
    out = [
        "performance diff (facts, not findings: no tier, no effect on the exit status)",
        f"  old: {old_label or res['old']}",
        f"  new: {new_label or res['new']}",
    ]
    if res.get("environment_diffs"):
        bits = ", ".join(f"{k}: {v['old']} -> {v['new']}" for k, v in res["environment_diffs"].items())
        out.append(f"  note: environments differ ({bits})")
    timing_rows = res.get("timing") or []
    if timing_rows:
        out.append(
            f"  total GPU time: {res['old_total_s'] * 1e3:.3f} ms -> {res['new_total_s'] * 1e3:.3f} ms "
            f"({res['delta_total_s'] * 1e3:+.3f} ms)"
        )
        out.append(f"  {'old ms':>9} {'new ms':>9} {'delta ms':>10} {'ratio':>7}  {'status':>7}  kernel")
        for r in timing_rows[:20]:
            ratio = f"{r['ratio_total']:.2f}x" if r["ratio_total"] is not None else "-"
            out.append(
                f"  {r['old_total_s'] * 1e3:9.3f} {r['new_total_s'] * 1e3:9.3f} "
                f"{r['delta_total_s'] * 1e3:+10.3f} {ratio:>7}  {r['status']:>7}  {r['kernel']}"
            )
    for r in (res.get("dead_writes") or [])[:10]:
        out.append(f"  dead write {r['kernel']}: {r['old_bytes']} B -> {r['new_bytes']} B ({r['delta_bytes']:+d} B)")
    for r in (res.get("noop_writes") or [])[:10]:
        out.append(f"  no-op write {r['kernel']}: {r['old_bytes']} B -> {r['new_bytes']} B ({r['delta_bytes']:+d} B)")
    for r in (res.get("access") or [])[:10]:
        out.append(
            f"  access {r['kernel']} line {r['line']} ({r['space']} {r['access']} {r['metric']}): "
            f"{r['old']} -> {r['new']}"
        )
    for r in (res.get("occupancy") or [])[:15]:
        bits = []
        if r["old_max_total_threads_per_threadgroup"] != r["new_max_total_threads_per_threadgroup"]:
            o, n = r["old_max_total_threads_per_threadgroup"], r["new_max_total_threads_per_threadgroup"]
            d = r["delta_max_total_threads_per_threadgroup"]
            delta_s = f" ({d:+d})" if d is not None else ""
            bits.append(f"max_threads/tg {o} -> {n}{delta_s}")
        if r["old_total_threadgroup_memory_bytes"] != r["new_total_threadgroup_memory_bytes"]:
            o, n = r["old_total_threadgroup_memory_bytes"], r["new_total_threadgroup_memory_bytes"]
            d = r["delta_total_threadgroup_memory_bytes"]
            delta_s = f" ({d:+d} B)" if d is not None else ""
            bits.append(f"tg_mem {o} B -> {n} B{delta_s}")
        elif (
            r["old_static_threadgroup_memory_length"] != r["new_static_threadgroup_memory_length"]
            or r["old_dynamic_threadgroup_memory_bytes"] != r["new_dynamic_threadgroup_memory_bytes"]
        ):
            bits.append(
                f"tg_mem split static {r['old_static_threadgroup_memory_length']} -> "
                f"{r['new_static_threadgroup_memory_length']} B, "
                f"dynamic {r['old_dynamic_threadgroup_memory_bytes']} -> "
                f"{r['new_dynamic_threadgroup_memory_bytes']} B"
            )
        if r["old_thread_execution_width"] != r["new_thread_execution_width"]:
            bits.append(f"simd_width {r['old_thread_execution_width']} -> {r['new_thread_execution_width']}")
        if not bits:
            bits.append(", ".join(r.get("changes") or []) or r["status"])
        out.append(f"  occupancy {r['kernel']} ({r['status']}): {'; '.join(bits)}")
    for r in (res.get("simd_util") or [])[:15]:
        ou, nu = r["old_utilization"], r["new_utilization"]
        ow, nw = r["old_wasted_lanes"], r["new_wasted_lanes"]
        o_s = f"{ou:.1%} ({ow} idle)" if ou is not None else "-"
        n_s = f"{nu:.1%} ({nw} idle)" if nu is not None else "-"
        du = r["delta_utilization"]
        d_s = f" ({du:+.1%})" if du is not None else ""
        out.append(f"  simd util {r['kernel']} ({r['status']}): {o_s} -> {n_s}{d_s}")
    if not (
        timing_rows
        or res.get("dead_writes")
        or res.get("noop_writes")
        or res.get("access")
        or res.get("occupancy")
        or res.get("simd_util")
    ):
        out.append("  no measured differences")
    return out


def run(rec, *, gpu: bool = True, log=print) -> Path:
    """The whole channel on recording `rec`: compute the notes, write the perf file, print the
    section. gpu=False: no timing replay."""
    from airlean.cli import host_environment
    from airlean.record.reader import read_without_snapshots
    ds, full = read_without_snapshots(rec)
    notes, skipped = facts(rec, ds, full, log=log)
    live_stats: dict = {}
    if gpu:
        n, s, live_stats = _timing(ds, full, log=log)
        notes += n
        skipped += s
    notes += occupancy(ds, fallback_stats=live_stats)
    p = write(rec, notes, skipped, host_environment())
    for line in section(notes, skipped):
        log(line)
    log(f"perf notes: {p}")
    return p


def _who(n: PerfNote) -> str:
    return f"{n.kernel} (seq {n.seq})" if n.seq is not None else n.kernel


def _where(n: PerfNote) -> str:
    src = n.extra.get("src")
    return f"{n.kernel} AIR line {n.extra['line']}" + (f" ({src})" if src else "")


def section(notes: list, skipped: list) -> list:
    """The terminal section: the largest facts of each kind, the timed signatures most total
    time first."""
    out = ["performance (facts, not findings: no tier, no effect on the exit status)"]
    dead = sorted((n for n in notes if n.kind == "perf-dead-write"), key=lambda n: -n.quantity["bytes"])
    for n in dead[:10]:
        x = n.extra
        out.append(f"  dead write: {_who(n)} wrote {n.quantity['bytes']} bytes of buffer {x['buffer']} "
                   f"that {x['overwritten_by']} (seq {x['overwritten_by_seq']}) overwrote before "
                   f"anything read them ({n.coverage})")
    for n in sorted((n for n in notes if n.kind == "perf-noop-write"), key=lambda n: -n.quantity["bytes"])[:10]:
        out.append(f"  no-op write: {_who(n)} wrote {n.quantity['bytes']} bytes, each with the value "
                   f"it already held")
    acc = [n for n in notes if n.kind == "perf-access"]
    dev = sorted((n for n in acc if n.extra["space"] == "device"
                  and n.quantity["unshared_segments_64B"] > n.quantity["minimum_segments_64B"]),
                 key=lambda n: n.quantity["minimum_segments_64B"] - n.quantity["unshared_segments_64B"])
    for n in dev[:10]:
        q, x = n.quantity, n.extra
        k = max(1, int(q.get("simd_accesses") or 0))
        out.append(f"  {_where(n)}, device {x['access']}: {q['segments_64B'] / k:.1f} segments of 64 "
                   f"bytes per SIMD access ({q['unshared_segments_64B'] / k:.1f} that no other access of "
                   f"its SIMD group touches), minimum {q['minimum_segments_64B'] / k:.1f} ({q.get('simd_accesses', 0)} SIMD "
                   f"accesses; {n.coverage})")
    for n in [n for n in acc if n.extra["space"] == "threadgroup" and n.quantity["same_word_mod_32"]][:10]:
        q, x = n.quantity, n.extra
        out.append(f"  {_where(n)}, threadgroup {x['access']}: in {q['same_word_mod_32']} of {q['simd_accesses']} SIMD "
                   f"accesses the lanes use up to {q['most_words_same_mod_32']} different words, all "
                   f"the same word mod 32 ({n.coverage})")
    for n in [n for n in notes if n.kind == "perf-occupancy"][:15]:
        q = n.quantity
        parts = []
        if "max_total_threads_per_threadgroup" in q:
            parts.append(f"max_threads/tg={q['max_total_threads_per_threadgroup']}")
        if "thread_execution_width" in q:
            parts.append(f"simd_width={q['thread_execution_width']}")
        if "total_threadgroup_memory_bytes" in q:
            parts.append(
                f"tg_mem={q['total_threadgroup_memory_bytes']} B "
                f"(static {q.get('static_threadgroup_memory_length', 0)} B + "
                f"dynamic {q.get('dynamic_threadgroup_memory_bytes', 0)} B)"
            )
        elif "dynamic_threadgroup_memory_bytes" in q:
            parts.append(f"dynamic_tg_mem={q['dynamic_threadgroup_memory_bytes']} B")
        if "tg_threads" in q:
            parts.append(f"tg_threads={q['tg_threads']}")
        out.append(f"  occupancy: {_who(n)}: {', '.join(parts)} ({n.coverage})")
    simd_u = sorted(
        (n for n in notes if n.kind == "perf-simd-util"),
        key=lambda n: (float(n.quantity.get("utilization", 1.0)), -int(n.quantity.get("wasted_lanes", 0))),
    )
    for n in simd_u[:15]:
        q = n.quantity
        out.append(
            f"  simd util: {_who(n)}: {q['active_lanes']}/{q['total_lanes']} active lanes "
            f"({q['utilization']:.1%}, {q['wasted_lanes']} idle lanes across {q['simd_groups']} "
            f"SIMD group(s) of width {q['thread_execution_width']}; {n.coverage})"
        )
    for n in [n for n in notes if n.kind == "perf-redundant-barrier"][:15]:
        q = n.quantity
        status = "proved" if q.get("proved") else "candidate"
        src = n.extra.get("src")
        where = f"AIR line {q.get('line', 0)}" + (f" ({src})" if src else "")
        cov = f" ({n.coverage})" if n.coverage else ""
        out.append(f"  redundant barrier: {_who(n)} at {where} [{status}]{cov}")
    times = [n for n in notes if n.kind == "perf-time"]
    if times:
        total = sum(n.quantity["total_s"] for n in times) or 1.0
        out.append(f"  GPU time per launch signature, replayed alone ({TIME_RUNS} runs, median; "
                   f"a shared machine makes these approximate):")
        out.append(f"  {'total ms':>9} {'share':>6} {'launches':>8} {'median us':>10} {'range us':>15}  kernel (seq)")
        for n in times[:15]:
            q = n.quantity
            spread = f"{q['min_s'] * 1e6:.1f}-{q['max_s'] * 1e6:.1f}"
            out.append(f"  {q['total_s'] * 1e3:9.3f} {q['total_s'] / total:6.1%} {q['launches']:8d} "
                       f"{q['median_s'] * 1e6:10.1f} {spread:>15}  {n.kernel} ({n.seq})")
        if len(times) > 15:
            out.append(f"  ... {len(times) - 15} more in the perf file")
        out.append("  `airlean export REC --seq N --gputrace` writes one launch as an Xcode GPU trace")
    for why in skipped[:5]:
        out.append(f"  not measured: {why}")
    if len(skipped) > 5:
        out.append(f"  not measured: {len(skipped) - 5} more (the perf file lists them)")
    if len(out) == 1:
        out.append("  nothing to report")
    return out


# --------------------------------------------------------------------------- runtime occupancy & SIMD util

def _parse_pipeline_stats(raw) -> dict[str, int]:
    """Extract validated non-negative integer MTLComputePipelineState runtime facts."""
    if not isinstance(raw, dict):
        return {}
    out: dict[str, int] = {}
    for key, positive in (
        ("max_total_threads_per_threadgroup", True),
        ("thread_execution_width", True),
        ("static_threadgroup_memory_length", False),
    ):
        v = raw.get(key)
        if isinstance(v, bool) or not isinstance(v, int):
            continue
        if v > 0 or (not positive and v >= 0):
            out[key] = v
    return out


def occupancy(ds: list[Dispatch], *, fallback_stats: dict | None = None) -> list[PerfNote]:
    """Objective Metal runtime occupancy and SIMD lane utilization notes from exact
    MTLComputePipelineState properties (recorded in `d.extra["pipeline_stats"]` or supplied via
    `fallback_stats` from live Metal replay) and dispatch launch parameters. Never estimates from
    AIR and never emits findings or tiers."""
    from airlean.engine.pipeline import code_id, launch_signature
    fb = fallback_stats or {}
    occ_groups: dict[tuple, dict] = {}
    simd_groups_map: dict[tuple, dict] = {}

    for d in ds:
        raw_ps = (d.extra or {}).get("pipeline_stats")
        src = "recorded"
        ps = _parse_pipeline_stats(raw_ps)
        if not ps and fb:
            cand = fb.get(d.key())
            if cand is None:
                cand = fb.get(launch_signature(d))
            ps = _parse_pipeline_stats(cand)
            if ps:
                src = "gpu-replay"
        if not ps:
            continue

        tpt = tuple(int(x) for x in d.threads_per_threadgroup)
        tg_threads = (tpt[0] if len(tpt) > 0 else 1) * (tpt[1] if len(tpt) > 1 else 1) * (tpt[2] if len(tpt) > 2 else 1)
        dyn_tg = sum(int(v) for v in (d.threadgroup_memory or {}).values())
        max_threads = ps.get("max_total_threads_per_threadgroup")
        exec_width = ps.get("thread_execution_width")
        static_tg = ps.get("static_threadgroup_memory_length")
        cid = code_id(d)

        okey = (d.kernel, cid, tpt, max_threads, exec_width, static_tg, dyn_tg)
        og = occ_groups.get(okey)
        if og is None:
            occ_groups[okey] = {
                "d": d, "tpt": tpt, "tg_threads": tg_threads, "max_threads": max_threads,
                "exec_width": exec_width, "static_tg": static_tg, "dyn_tg": dyn_tg,
                "launches": 1, "src": src,
            }
        else:
            og["launches"] += 1

        if tg_threads > 0 and exec_width is not None and exec_width > 0 and (
            tg_threads % exec_width != 0 or tg_threads < exec_width
        ):
            skey = (d.kernel, cid, tpt, exec_width)
            sg = simd_groups_map.get(skey)
            if sg is None:
                simd_groups_map[skey] = {
                    "d": d, "tpt": tpt, "tg_threads": tg_threads, "exec_width": exec_width,
                    "launches": 1, "src": src,
                }
            else:
                sg["launches"] += 1

    notes: list[PerfNote] = []
    for g in occ_groups.values():
        d = g["d"]
        n = g["launches"]
        q: dict = {}
        if g["max_threads"] is not None:
            q["max_total_threads_per_threadgroup"] = g["max_threads"]
        if g["exec_width"] is not None:
            q["thread_execution_width"] = g["exec_width"]
        if g["static_tg"] is not None:
            q["static_threadgroup_memory_length"] = g["static_tg"]
        q["dynamic_threadgroup_memory_bytes"] = g["dyn_tg"]
        if g["static_tg"] is not None:
            q["total_threadgroup_memory_bytes"] = g["static_tg"] + g["dyn_tg"]
        q["tg_threads"] = g["tg_threads"]
        if g["max_threads"]:
            q["tg_max_ratio"] = round(g["tg_threads"] / g["max_threads"], 6)
        q["launches"] = n
        cov = f"{n} launch" if n == 1 else f"{n} launches"
        method = (
            "MTLComputePipelineState runtime properties (maxTotalThreadsPerThreadgroup, "
            "threadExecutionWidth, staticThreadgroupMemoryLength) and recorded dispatch parameters"
            if g["src"] == "recorded"
            else "MTLComputePipelineState runtime properties from live GPU replay and recorded dispatch parameters"
        )
        notes.append(PerfNote(
            "perf-occupancy", d.kernel, q, method=method,
            seq=d.seq, pid=d.pid, coverage=cov,
            extra={"threads_per_threadgroup": list(g["tpt"]), "source": g["src"]},
        ))

    for g in simd_groups_map.values():
        d = g["d"]
        n = g["launches"]
        tg = g["tg_threads"]
        w = g["exec_width"]
        simds = (tg + w - 1) // w
        total_lanes = simds * w
        wasted = total_lanes - tg
        util = tg / total_lanes
        q = {
            "tg_threads": tg,
            "thread_execution_width": w,
            "simd_groups": simds,
            "active_lanes": tg,
            "total_lanes": total_lanes,
            "wasted_lanes": wasted,
            "utilization": util,
            "launches": n,
        }
        cov = f"{n} launch" if n == 1 else f"{n} launches"
        notes.append(PerfNote(
            "perf-simd-util", d.kernel, q,
            method="recorded threads_per_threadgroup compared against MTLComputePipelineState.threadExecutionWidth",
            seq=d.seq, pid=d.pid, coverage=cov,
            extra={
                "threads_per_threadgroup": list(g["tpt"]),
                "dispatch_kind": d.dispatch_kind,
                "source": g["src"],
            },
        ))

    return notes


# --------------------------------------------------------------------------- redundant barriers (advisory)


def redundant_barrier_notes(kernel: str, sites: Sequence[dict]) -> list[dict]:
    """Build strictly non-tiered `perf-redundant-barrier` advisory notes for `kernel`.

    Each entry in `sites` describes a threadgroup barrier site analysed by
    `AIRLean.Prove.RedundantBarrier` (e.g. `{"line": 42, "proved": True, "threads": 32}`).
    Emitted dicts follow `PerfNote`'s exact note schema (`kind`, `kernel`, `quantity`, `method`,
    and optional `seq`/`pid`/`coverage`/`extra`), never carry a `"tier"` field, are never added
    to correctness findings, and never affect exit codes.
    """
    notes: list[dict] = []
    for site in sites:
        if not isinstance(site, dict):
            continue
        proved = bool(site.get("proved", False))
        line_raw = site.get("line")
        line = int(line_raw) if isinstance(line_raw, int) and not isinstance(line_raw, bool) else 0
        quantity: dict = {"line": line, "proved": proved}
        for key in ("pc", "threads", "interval", "obligations"):
            val = site.get(key)
            if isinstance(val, int) and not isinstance(val, bool):
                quantity[key] = val
        seq_raw = site.get("seq")
        seq = seq_raw if isinstance(seq_raw, int) and not isinstance(seq_raw, bool) else None
        pid_raw = site.get("pid", 0)
        pid = pid_raw if isinstance(pid_raw, int) and not isinstance(pid_raw, bool) else 0
        coverage = str(site.get("coverage") or "")
        extra: dict = {}
        if site.get("src"):
            extra["src"] = str(site["src"])
        if site.get("reason"):
            extra["reason"] = str(site["reason"])
        method = str(
            site.get("method")
            or (
                "formally proved race-free merged barrier intervals "
                "(AIRLean.Prove.RedundantBarrier)"
                if proved
                else "redundant-barrier interval analysis (unproved candidate; "
                "AIRLean.Prove.RedundantBarrier)"
            )
        )
        note = PerfNote(
            kind="perf-redundant-barrier",
            kernel=str(kernel),
            quantity=quantity,
            method=method,
            seq=seq,
            pid=pid,
            coverage=coverage,
            extra=extra,
        )
        notes.append(note.to_dict())
    return notes


# --------------------------------------------------------------------------- timing

def _job(d: Dispatch, blob_dir: Path | None = None, subdir: str | None = None) -> dict:
    """A runner request for `d`: its code, its recorded inputs, no validation, no outputs.
    When `blob_dir` is given, snapshots are passed as zero-copy binary files instead of base64."""
    from airlean.gpu.runner import _request, resolve_code
    kind, payload = resolve_code(d)
    target = (blob_dir / subdir) if (blob_dir is not None and subdir) else blob_dir
    req = _request(d, kind, payload, {}, TIME_TIMEOUT, False, False, blob_dir=target)
    if blob_dir is not None and subdir:
        req["_blob_subdir"] = subdir
    return req


def _timing(ds: list, full, log=print) -> tuple:
    """Internal timing helper returning `(perf-time notes, skipped, live_pipeline_stats_by_sig)`."""
    from airlean.analyze import _inputs_exact
    from airlean.engine.pipeline import launch_signature
    groups: dict = {}
    for d in ds:
        groups.setdefault(launch_signature(d), []).append(d)
    todo, skipped = [], []
    for sig, g in groups.items():
        if "(unsupported)" in (g[0].origin or ""):
            skipped.append(f"{g[0].kernel}: pipeline not modelled ({len(g)} launches)")
            continue
        # the first launch of the signature whose inputs are all known, else the first one
        rep = next((x for x in g[:4] if _inputs_exact(full(x))), g[0])
        todo.append((sig, rep, len(g)))
    notes = []
    live_stats: dict = {}
    for i in range(0, len(todo), TIME_BATCH):
        batch = todo[i:i + TIME_BATCH]
        log(f"perf: timing launch signatures {i + 1}-{i + len(batch)} of {len(todo)}")
        _WORKER_LOCAL.pipeline_stats = {}
        batch_res = _time_batch([full(d) for _sig, d, _n in batch])
        batch_stats = getattr(_WORKER_LOCAL, "pipeline_stats", None) or {}
        for (sig, d, n), r in zip(batch, batch_res):
            ps = batch_stats.get(d.key())
            if ps:
                live_stats[sig] = ps
            if isinstance(r, str):
                skipped.append(f"{d.kernel} (seq {d.seq}): {r}")
                continue
            r_valid = [t for t in r if t is not None]
            if not r_valid:
                skipped.append(f"{d.kernel} (seq {d.seq}): GPU timing unavailable (unmeasured)")
                continue
            med = statistics.median(r_valid)
            exact = _inputs_exact(full(d))
            notes.append(PerfNote(
                "perf-time", d.kernel, dict(median_s=med, min_s=min(r_valid), max_s=max(r_valid), runs=len(r_valid),
                                            launches=n, total_s=med * n),
                method=f"replayed alone, validation off, 1 warm-up and {len(r_valid)} timed runs "
                       f"(GPUEndTime - GPUStartTime of its command buffer)",
                seq=d.seq, pid=d.pid,
                coverage="recorded inputs" if exact else "inputs partly unknown (stale or zero bytes)"))
    notes.sort(key=lambda n: -n.quantity["total_s"])
    return notes, skipped, live_stats


def timing(ds: list, full, log=print) -> tuple:
    """Timing: (perf-time notes, largest total first; why some signatures were not timed). ds: the
    recording's launches without snapshots, full(d): d with them (airlean.record.reader.read_without_snapshots)."""
    notes, skipped, _live_stats = _timing(ds, full, log=log)
    return notes, skipped


def _time_batch(ds: list) -> list:
    """Per launch: its TIME_RUNS GPU times in seconds, or why there are none."""
    from airlean.gpu.runner import run_worker, worker_env
    jobs: list = []

    def _build_req(blob_dir: Path) -> dict:
        jobs.clear()
        for idx, d in enumerate(ds):
            try:
                jobs.append(_job(d, blob_dir=blob_dir, subdir=f"j{idx}"))
            except Exception as e:  # noqa: BLE001 - no code for one launch: say so, time the rest
                jobs.append(f"code: {e}")
        return {"mode": "time", "runs": TIME_RUNS, "jobs": [j for j in jobs if isinstance(j, dict)]}

    p, resp = run_worker("airlean.report.perf", _build_req, TIME_TIMEOUT * (TIME_RUNS + 1) * max(1, len(ds)) + 30,
                         worker_env())
    got = iter(resp["times"] if resp else ())
    got_stats = iter((resp.get("pipeline_stats") or ()) if resp else ())
    why = "the timing worker failed" + (f": {str(getattr(p, 'stderr', '') or '')[-300:]}"
                                        if resp is None else "")
    pstats_map: dict = {}
    out = []
    for d, j in zip(ds, jobs):
        if isinstance(j, str):
            out.append(j)
            continue
        out.append(next(got, why))
        ps = next(got_stats, None)
        if isinstance(ps, dict) and ps:
            pstats_map[d.key()] = ps
    _WORKER_LOCAL.pipeline_stats = pstats_map
    return out


# --------------------------------------------------------------------------- Xcode GPU trace

def gputrace(rec, seq: int, out=None, *, pid: int | None = None, log=print) -> Path:
    """Replay launch `seq` of recording `rec` (its exact inputs, validation off) inside
    MTLCaptureManager and write a `.gputrace` document for Xcode (default
    out/results/gputrace/<kernel>-<seq>.gputrace). Returns its path."""
    from airlean.errors import UsageError
    from airlean.gpu.runner import run_worker, worker_env
    from airlean.record.reader import read_without_snapshots
    from airlean.report.export import _safe_name, exact_inputs, launch
    ds, full = read_without_snapshots(rec)
    d = full(launch(ds, seq, pid))
    if "(unsupported)" in (d.origin or ""):
        raise ToolError(f"launch {seq} ({d.kernel}): pipeline not modelled, it cannot be replayed")
    d = exact_inputs(ds, full, d, rec)
    del ds
    if out is None:
        from airlean.paths import results
        out = results("gputrace", f"{_safe_name(d.kernel, 60)}-{d.seq}.gputrace")
    out = Path(out).absolute()
    if out.suffix != ".gputrace":
        raise UsageError(f"{out}: the name of a GPU trace ends in .gputrace")
    if out.exists():
        raise UsageError(f"{out} exists")
    out.parent.mkdir(parents=True, exist_ok=True)
    p, resp = run_worker(
        "airlean.report.perf",
        lambda bd: {"mode": "capture", "job": _job(d, blob_dir=bd, subdir="j0"), "path": str(out)},
        TIME_TIMEOUT + 60,
        worker_env(MTL_CAPTURE_ENABLED="1"),
    )
    if not resp or resp.get("error") or not out.exists():
        err = (resp or {}).get("error") or str(getattr(p, "stderr", "") or "")[-500:]
        raise ToolError(f"the GPU capture of launch {seq} failed: {err}")
    log(f"launch {d.seq}: {d.kernel}, grid {list(d.grid)} ({d.dispatch_kind}), threadgroup "
        f"{list(d.threads_per_threadgroup)}, status {resp['status']} -> {out}")
    log("open it in Xcode (Debug > Replay) for its counters, heat maps and per-line costs")
    return out


# --------------------------------------------------------------------------- Lean facts

FACT_MAX_LAUNCHES = 64          # launches run in the Lean finder for the facts, per recording
FACT_TIME_LIMIT = 20.0          # seconds per launch
SPACES = {1: "device", 3: "threadgroup"}


def facts(rec, ds: list, full, log=print) -> tuple:
    """Dead and no-op writes, SIMD accesses: (notes, what was not covered). Launches run in
    the Lean finder (every threadgroup, as for the race checker's access sets) within
    FACT_MAX_LAUNCHES: first those of command buffers where a buffer is written twice (dead
    writes), then one launch of each launch signature not run yet (segment counts, no-op
    writes)."""
    from airlean.engine.pipeline import code_id, launch_signature
    from airlean.hazard import events_path, load_traces
    from airlean.hazard.access import run_access
    from airlean.hazard.lean import ordered
    traces = load_traces(events_path(rec)) if events_path(rec).exists() else {}
    dmap = {d.key(): d for d in ds}
    if len(traces) == 1 and not any(k[0] for k in dmap):      # as hazard.check_recording
        pid, epoch = next(iter(traces))
        dmap = {(pid, epoch, s): d for (_p, _e, s), d in dmap.items()}
    notes, skipped, lines, kernels, seen, failed = [], [], {}, {}, set(), {}

    def run(d):
        """The access sets of launch d; its SIMD-access counts go to `lines`."""
        acc = run_access(full(d), FACT_TIME_LIMIT, simd=True)
        seen.add(launch_signature(d))
        if acc.simd is None:            # the run did not happen (its reason in acc.error)
            failed[(d.kernel, acc.error)] = failed.get((d.kernel, acc.error), 0) + 1
            return acc
        key = (d.kernel, code_id(d))
        kn = kernels.setdefault(key, dict(d=d, launches=0, tgs_run=0, tgs=0, dropped=0))
        kn["launches"] += 1
        kn["tgs_run"] += acc.tgs[0]
        kn["tgs"] += acc.tgs[1]
        kn["dropped"] += acc.simd_dropped
        for k, c in acc.simd.items():
            old = lines.setdefault(key + k, [0] * 8)
            old[:] = [max(x, y) if n == 5 else x + y for n, (x, y) in enumerate(zip(old, c))]
        notes.extend(_noop(full(d), acc))
        return acc

    budget, unchecked = FACT_MAX_LAUNCHES, 0
    for t in traces.values():
        mw: list = []           # Lean's may-write bindings of t, read once
        for cb, ops in _command_buffers(t):
            uids = _rewritten(t, ops, dmap, mw)
            if uids is None:
                unchecked += 1
                continue
            need = [op for op in ops if op.kind == "dispatch" and set(op.bufs) & uids]
            if not uids or len(need) > budget:
                unchecked += bool(uids)
                continue
            budget -= len(need)
            log(f"perf: command buffer {cb} of process {t.pid}: {len(need)} launches in the Lean finder")
            accs = {op.n: run(dmap[(t.pid, t.epoch, op.seq)]) for op in need}
            # the order of every two operations of the command buffer on such a buffer (Lean's)
            rows = []
            for uid in sorted(uids):
                mine = [op for op in ops if uid in op.bufs]
                rows += [[a.n, b.n, uid] for i, a in enumerate(mine) for b in mine[i + 1:]]
            order = {tuple(r): o for r, o in zip(rows, ordered(t, dmap, rows))}
            for uid in sorted(uids):
                notes.extend(_dead_writes(t, order, cb, ops, uid, accs, dmap))
    if unchecked:
        skipped.append(f"dead writes: {unchecked} command buffers not checked (a dispatch whose AIR is "
                       f"unknown or that can reach memory other than its bindings, or over the budget "
                       f"of {FACT_MAX_LAUNCHES} launches)")
    firsts: dict = {}
    for d in ds:
        if launch_signature(d) not in seen and "(unsupported)" not in (d.origin or ""):
            firsts.setdefault(launch_signature(d), d)
    if len(firsts) > budget:
        skipped.append(f"segment counts: {len(firsts) - budget} of {len(firsts)} launch signatures "
                       f"over the budget of {FACT_MAX_LAUNCHES} launches")
    todo = list(firsts.values())[:budget]
    if todo:
        log(f"perf: {len(todo)} launches in the Lean finder")
    for d in todo:
        run(d)
    skipped += [f"{k}: not run in the Lean finder ({why}){f', {n} launches' if n > 1 else ''}"
                for (k, why), n in failed.items()]
    notes.extend(_access_notes(lines, kernels))
    return notes, skipped


def _command_buffers(t) -> list:
    """(cb, its operations in encoding order) of the command buffers of trace t that ran."""
    from airlean.hazard.trace import STATUS_ERROR
    by: dict = {}
    for op in sorted(t.ops, key=lambda o: o.n):
        c = t.cbs.get(op.cb) or {}
        if c.get("commit") is not None and c.get("status") != STATUS_ERROR:
            by.setdefault(op.cb, []).append(op)
    return list(by.items())


def _rewritten(t, ops: list, dmap: dict, mw: list) -> set:
    """Buffers (uid) that two operations of one command buffer may write, outside heaps and used
    by one queue only (no other queue's work can read them in between). None when a dispatch
    of the command buffer can reach memory other than its bindings (unknown AIR, a kernel that
    forms pointers from data, heaps, textures) or is not in the recording. mw: [] or [Lean's
    may-write bindings of t] (filled on first use)."""
    from airlean.hazard import lean
    from airlean.hazard.bindings import _binding_modes
    for op in ops:
        if op.kind != "dispatch":
            continue
        d = dmap.get((t.pid, t.epoch, op.seq))
        m = _binding_modes(d) if d is not None else None
        if m is None or m[3] or any(w in (d.origin or "") for w in ("useHeap", "textures-bound")):
            return None
    queues: dict = {}
    for op in t.ops:
        for uid in op.bufs:
            queues.setdefault(uid, set()).add((t.cbs.get(op.cb) or {}).get("q"))
    writers: dict = {}
    if not mw:
        mw.append(lean.may_write(t, dmap))      # HazardBind.opMayWrite
    for op in ops:
        for uid in op.bufs:
            if (op.n, uid) in mw[0]:
                writers[uid] = writers.get(uid, 0) + 1
    return {u for u, n in writers.items()
            if n > 1 and len(queues[u]) == 1 and not (t.buffers.get(u) or {}).get("heap")}


def _ask(key: str, row):
    """hazardcheck's answer to one `key` row (lean/AIRLean/Access/PerfWrites.lean); ToolError when it
    cannot answer."""
    from airlean.hazard.lean import _one
    return _one(key, row)


def _dead_writes(t, order: dict, cb: int, ops: list, uid: int, accs: dict, dmap: dict) -> list:
    """Dead writes on buffer uid in one command buffer: bytes an operation wrote that a later one
    overwrote before any operation read them. Lean decides (hazardcheck `perf_dead`,
    lean/AIRLean/Access/PerfWrites.lean `deadWrites`) from the access sets of the operations that bind
    the buffer (blits: their ranges) and the order of every two of them (`order`: (n_a, n_b,
    uid) -> Lean's answer, hazard.lean.ordered)."""
    import tempfile

    from airlean.hazard.access import _blit_access, write_side
    size = int((t.buffers.get(uid) or {}).get("len") or 0)
    mine = [op for op in ops if uid in op.bufs]
    accs = {op.n: accs.get(op.n) if op.kind == "dispatch" else _blit_access(op, op.bufs[uid], uid)
            for op in mine}
    n = max([size] + [len(m.get(op.bufs[uid], ())) for op in mine if accs[op.n] is not None
                      for m in (accs[op.n].reads, accs[op.n].writes, accs[op.n].atomics)])
    with tempfile.TemporaryDirectory(prefix="airlean-perf-") as tmp:
        sides = [write_side(Path(tmp) / str(k), accs[op.n], op.bufs[uid]) for k, op in enumerate(mine)]
        rows = _ask("perf_dead", {"sides": sides, "n": n, "order": [
            [i, j, bool(order.get((a.n, b.n, uid)))] for i, a in enumerate(mine) for j, b in enumerate(mine) if i < j]})

    def name(op):
        d = dmap.get((t.pid, t.epoch, op.seq)) if op.kind == "dispatch" else None
        return (d.kernel if d else "?") if op.kind == "dispatch" else f"blit {op.kind}"

    out = []
    for i, j, nbytes, written in rows:
        a, b = mine[i], mine[j]
        out.append(PerfNote(
            "perf-dead-write", name(a), dict(bytes=nbytes, written_bytes=written),
            method="byte-exact access sets from the Lean finder (every threadgroup, untainted "
                   "accesses) and the order of the events trace",
            seq=a.seq, pid=t.pid, coverage=f"command buffer {cb}, in this recording",
            extra=dict(buffer=a.bufs[uid], overwritten_by=name(b), overwritten_by_seq=b.seq)))
    return out


def _noop(d: Dispatch, acc) -> list:
    """No-op writes: a launch whose every written byte already held the value it wrote. Lean decides
    (hazardcheck `perf_noop`, lean/AIRLean/Access/PerfWrites.lean `noopBytes`) from the access set of
    every buffer the launch wrote or accessed atomically and the bytes it saw before it ran."""
    import tempfile

    from airlean.hazard.access import _input_bytes, write_input, write_side
    bids = sorted(set(acc.writes) | set(acc.atomics))
    if not bids:
        return []
    with tempfile.TemporaryDirectory(prefix="airlean-perf-") as tmp:
        sides = []
        for k, bid in enumerate(bids):
            side = write_side(Path(tmp) / str(k), acc, bid)
            if bid in acc.writes:
                write_input(Path(tmp) / str(k), side, _input_bytes(d, bid))
            sides.append(side)
        n_bytes = _ask("perf_noop", sides)
    if not n_bytes:
        return []
    return [PerfNote("perf-noop-write", d.kernel, dict(bytes=n_bytes),
                     method="the Lean finder's final values against the recorded inputs, at "
                            "every byte the launch wrote (every threadgroup, untainted accesses)",
                     seq=d.seq, pid=d.pid, coverage="this launch, in this recording")]


def _access_notes(lines: dict, kernels: dict) -> list:
    """One perf-access note per kernel, IR line, address space and direction."""
    from airlean.engine.pipeline import ll_for_dispatch, source_place
    out = []
    places = {}
    for (kernel, code, space, line, write), c in sorted(lines.items(), key=lambda x: str(x[0])):
        if not c[0]:
            continue
        kn = kernels[(kernel, code)]
        if (kernel, code) not in places:
            ll = ll_for_dispatch(kn["d"], None)[0]
            places[(kernel, code)] = source_place(kn["d"], ll) if ll else None
        place = places[(kernel, code)]
        q = dict(simd_accesses=c[0], lanes=c[1], not_grouped=c[6])
        if space == 1:
            q.update(segments_64B=c[2], minimum_segments_64B=c[3], unshared_segments_64B=c[7])
        else:
            q.update(same_word_mod_32=c[4], most_words_same_mod_32=c[5])
        out.append(PerfNote(
            "perf-access", kernel, q,
            method="the Lean finder's addresses of each SIMD group's lanes at one IR line "
                   "(lanes grouped by threadgroup, SIMD group, barrier epoch and occurrence; "
                   "untainted addresses only)",
            coverage=f"{kn['launches']} launches, {kn['tgs_run']} of {kn['tgs']} threadgroups"
                     + (f" ({kn['dropped']} too large to group)" if kn["dropped"] else ""),
            extra=dict(line=line, space=SPACES[space], access="store" if write else "load",
                       **({"src": place(line)} if place and place(line) else {}))))
    return out


# --------------------------------------------------------------------------- worker process

def _job_blob_dir(job: dict, base_dir: Path | None) -> Path | None:
    if base_dir is None:
        return None
    sub = job.get("_blob_subdir")
    return (base_dir / sub) if sub else base_dir


def _capture(job: dict, path: str, blob_dir: Path | None = None) -> dict:
    """Run `job` (a runner request) inside a GPU capture written to `path`."""
    from Foundation import NSURL

    from airlean.gpu.runner import _execute_request, _metal
    st = _metal()
    Metal = st["Metal"]
    mgr = Metal.MTLCaptureManager.sharedCaptureManager()
    if not mgr.supportsDestination_(Metal.MTLCaptureDestinationGPUTraceDocument):
        return {"error": "this Metal does not write GPU trace documents (MTL_CAPTURE_ENABLED=1 unset?)"}
    desc = Metal.MTLCaptureDescriptor.new()
    desc.setCaptureObject_(st["dev"])
    desc.setDestination_(Metal.MTLCaptureDestinationGPUTraceDocument)
    desc.setOutputURL_(NSURL.fileURLWithPath_(path))
    ok, err = mgr.startCaptureWithDescriptor_error_(desc, None)
    if not ok:
        return {"error": f"capture did not start: {err}"}
    try:
        r = _execute_request(job, blob_dir=_job_blob_dir(job, blob_dir))
    finally:
        mgr.stopCapture()
    return {"status": r.status, "error": r.error if r.status != "ok" else ""}


def _worker(req_path: str, resp_path: str) -> int:
    from airlean.gpu.runner import _execute_request
    base_dir = Path(req_path).parent
    req = json.loads(Path(req_path).read_text())
    if req["mode"] == "capture":
        resp = _capture(req["job"], req["path"], blob_dir=base_dir)
    else:
        times = []
        pstats_list = []
        for job in req["jobs"]:
            jdir = _job_blob_dir(job, base_dir)
            ts, why, ps = [], "", None
            for k in range(req["runs"] + 1):
                r = _execute_request(job, blob_dir=jdir)
                if ps is None and r.pipeline_stats:
                    ps = r.pipeline_stats
                if r.status != "ok":
                    why = f"{r.status}: {r.error}"[:300]
                    break
                if k and r.gpu_time_s is not None:  # run 0 warms up caches and the pipeline
                    ts.append(r.gpu_time_s)
            if why:
                times.append(why)
            elif not ts:
                times.append("GPU timing unavailable (unmeasured)")
            else:
                times.append(ts)
            pstats_list.append(ps)
        resp = {"times": times, "pipeline_stats": pstats_list}
    Path(resp_path).write_text(json.dumps(resp))
    return 0


if __name__ == "__main__":
    sys.exit(_worker(sys.argv[1], sys.argv[2]))
