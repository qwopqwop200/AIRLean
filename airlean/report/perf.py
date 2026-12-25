"""The performance channel (docs/usage.md "Performance channel").

Facts about speed, strictly apart from correctness findings (never tiered, never affects exit
status). Rollup and `perf diff` delegate to compiled Lean 4 (`airlean-bin explainperfcmd` ops
`perf_summary` and `perf_diff`, `lean/AIRLean/Report/PerfDiff.lean`); dead/no-op write rules
delegate to `hazardcheck` (`lean/AIRLean/Access/PerfWrites.lean`).
"""
from __future__ import annotations

import json
import statistics
import sys
import tempfile
import threading
from collections.abc import Sequence
from dataclasses import asdict, dataclass, field
from pathlib import Path

from airlean.dispatch import Dispatch
from airlean.errors import ToolError
from airlean.lean import corecmd

TIME_RUNS, TIME_BATCH, TIME_TIMEOUT = 5, 8, 30.0
SCHEMA = ("airlean-perf", 1)
FACT_MAX_LAUNCHES, FACT_TIME_LIMIT = 64, 20.0
SPACES = {1: "device", 3: "threadgroup"}
_WORKER_LOCAL = threading.local()
_LEAN_PERF_KINDS = frozenset({"perf-time", "perf-dead-write", "perf-noop-write", "perf-access"})
_OCC_FIELDS = (
    ("max_total_threads_per_threadgroup", min), ("thread_execution_width", min),
    ("static_threadgroup_memory_length", max), ("dynamic_threadgroup_memory_bytes", max),
    ("total_threadgroup_memory_bytes", max),
)


@dataclass
class PerfNote:
    kind: str
    kernel: str
    quantity: dict
    method: str
    seq: int | None = None
    pid: int = 0
    coverage: str = ""
    extra: dict = field(default_factory=dict)

    def to_dict(self) -> dict:
        return {k: v for k, v in asdict(self).items() if v not in (None, "", {})}


def path_of(rec) -> Path:
    return Path(f"{rec}.perf.jsonl")


def write(rec, notes: list, skipped: list, environment: dict) -> Path:
    from airlean.cli.formatting import tidy
    p = path_of(rec)
    head = {"schema": SCHEMA[0], "schema_version": SCHEMA[1], "recording": tidy(str(rec)),
            "environment": environment, "not_measured": skipped}
    p.write_text("".join(json.dumps(x) + "\n" for x in [head] + [n.to_dict() for n in notes]))
    return p


def load(path: Path | str) -> tuple[dict, list[PerfNote]]:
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
        if isinstance(row, dict) and "kind" in row and "kernel" in row:
            notes.append(PerfNote(
                kind=str(row["kind"]), kernel=str(row["kernel"]), quantity=dict(row.get("quantity") or {}),
                method=str(row.get("method") or ""), seq=row.get("seq"), pid=int(row.get("pid", 0) or 0),
                coverage=str(row.get("coverage") or ""), extra=dict(row.get("extra") or {}),
            ))
    return head, notes


def summarize(notes: Sequence[PerfNote]) -> dict:
    """Aggregate per-kernel GPU time, dead/no-op writes, and SIMD access via compiled Lean 4."""
    return corecmd.ask("explainperfcmd", "perf_summary",
                       records=[n.to_dict() for n in notes if n.kind in _LEAN_PERF_KINDS])["summary"]


def _opt_int(q: dict, key: str) -> int | None:
    v = q.get(key)
    if v is None or isinstance(v, bool):
        return None
    try:
        return int(v)
    except (TypeError, ValueError):
        return None


def _diff_occ_simd(old_notes: list[PerfNote], new_notes: list[PerfNote]) -> tuple[list[dict], list[dict]]:
    def _agg(notes: list[PerfNote]) -> tuple[dict[str, dict], dict[str, dict]]:
        occ, simd = {}, {}
        for n in notes:
            q = n.quantity
            if n.kind == "perf-occupancy":
                cur = occ.setdefault(n.kernel, {**{k: None for k, _ in _OCC_FIELDS}, "aligned_only": True})
                st, dy = _opt_int(q, "static_threadgroup_memory_length"), _opt_int(q, "dynamic_threadgroup_memory_bytes")
                for k, fn in _OCC_FIELDS:
                    v = _opt_int(q, k)
                    if k == "total_threadgroup_memory_bytes" and v is None and st is not None and dy is not None:
                        v = st + dy
                    if v is not None:
                        cur[k] = v if cur[k] is None else fn(cur[k], v)
                tg, w = _opt_int(q, "tg_threads"), _opt_int(q, "thread_execution_width")
                if not (tg and w and tg > 0 and w > 0 and tg % w == 0):
                    cur["aligned_only"] = False
            elif n.kind == "perf-simd-util" and (u := q.get("utilization")) is not None and (w := _opt_int(q, "wasted_lanes")) is not None:
                cand = {"utilization": float(u), "wasted_lanes": w}
                if (prev := simd.get(n.kernel)) is None or (cand["utilization"], -w) < (prev["utilization"], -prev["wasted_lanes"]):
                    simd[n.kernel] = cand
        return occ, simd

    (oo, os_), (no, ns_) = _agg(old_notes), _agg(new_notes)
    occ_rows, simd_rows = [], []
    for k in sorted(set(oo) | set(no)):
        a, b = oo.get(k), no.get(k)
        row: dict = {"kernel": k, "status": "both" if (a and b) else ("added" if b else "removed")}
        for f, _ in _OCC_FIELDS:
            row[f"old_{f}"], row[f"new_{f}"] = (a[f] if a else None), (b[f] if b else None)
        for df in ("max_total_threads_per_threadgroup", "total_threadgroup_memory_bytes"):
            o, n = row[f"old_{df}"], row[f"new_{df}"]
            row[f"delta_{df}"] = (n - o) if (o is not None and n is not None) else None
        changes = [f for f in ("max_total_threads_per_threadgroup", "thread_execution_width",
                               "total_threadgroup_memory_bytes") if row[f"old_{f}"] != row[f"new_{f}"]]
        if "total_threadgroup_memory_bytes" not in changes and (
            row["old_static_threadgroup_memory_length"] != row["new_static_threadgroup_memory_length"]
            or row["old_dynamic_threadgroup_memory_bytes"] != row["new_dynamic_threadgroup_memory_bytes"]
        ):
            changes.append("threadgroup_memory_split")
        if not (a and b and not changes):
            row["changes"] = changes
            occ_rows.append(row)
    for k in sorted(set(os_) | set(ns_)):
        a = os_.get(k) or ({"utilization": 1.0, "wasted_lanes": 0} if k in oo and oo[k]["aligned_only"] else None)
        b = ns_.get(k) or ({"utilization": 1.0, "wasted_lanes": 0} if k in no and no[k]["aligned_only"] else None)
        ou, nu = (a["utilization"] if a else None), (b["utilization"] if b else None)
        ow, nw = (a["wasted_lanes"] if a else None), (b["wasted_lanes"] if b else None)
        if not (a and b and abs(ou - nu) <= 1e-12 and ow == nw):
            simd_rows.append({
                "kernel": k, "status": "both" if (a and b) else ("added" if b else "removed"),
                "old_utilization": ou, "new_utilization": nu,
                "delta_utilization": (nu - ou) if (ou is not None and nu is not None) else None,
                "old_wasted_lanes": ow, "new_wasted_lanes": nw,
                "delta_wasted_lanes": (nw - ow) if (ow is not None and nw is not None) else None,
            })
    return occ_rows, simd_rows


def diff(old_path: Path | str, new_path: Path | str) -> dict:
    """Factual comparison between two `.perf.jsonl` files (no tier, no pass/fail, exit 0)."""
    from airlean.cli.formatting import tidy
    old_head, old_notes = load(old_path)
    new_head, new_notes = load(new_path)
    ld = corecmd.ask(
        "explainperfcmd", "perf_diff",
        old=[n.to_dict() for n in old_notes if n.kind in _LEAN_PERF_KINDS],
        new=[n.to_dict() for n in new_notes if n.kind in _LEAN_PERF_KINDS],
    )["diff"]
    timing_rows = sorted(({
        "kernel": r["kernel"], "status": r["status"],
        "old_launches": int(r["old_launches"]), "new_launches": int(r["new_launches"]),
        "old_median_s": (om := float(r["old_median_s"])), "new_median_s": (nm := float(r["new_median_s"])),
        "delta_median_s": float(r["delta_median_s"]), "ratio_median": (nm / om) if om > 0 and nm > 0 else None,
        "old_total_s": (ot := float(r["old_total_s"])), "new_total_s": (nt := float(r["new_total_s"])),
        "delta_total_s": float(r["delta_total_s"]), "ratio_total": (nt / ot) if ot > 0 and nt > 0 else None,
    } for r in ld.get("timing", ())), key=lambda r: -abs(r["delta_total_s"]))
    access_rows = [
        ({**r, "metric": "segments_64B_per_simd_access",
          **{k: None if r[k] is None else r[k] / 1000.0 for k in ("old", "new", "delta")}}
         if r.get("metric") == "segments_64B_per_simd_access_milli" else r)
        for r in ld.get("access", ())
    ]
    occ_rows, simd_rows = _diff_occ_simd(old_notes, new_notes)
    oe, ne = old_head.get("environment") or {}, new_head.get("environment") or {}
    return {
        "schema": "airlean-perf-diff", "schema_version": 1, "tiered": False,
        "old": tidy(str(old_path)), "new": tidy(str(new_path)),
        "environment_diffs": {k: {"old": oe.get(k), "new": ne.get(k)}
                              for k in ("gpu", "macos", "macos_build") if oe.get(k) != ne.get(k)},
        "old_total_s": float(ld["old_total_s"]), "new_total_s": float(ld["new_total_s"]),
        "delta_total_s": float(ld["delta_total_s"]), "timing": timing_rows,
        "dead_writes": sorted(ld.get("dead_writes", ()), key=lambda r: -abs(r["delta_bytes"])),
        "noop_writes": sorted(ld.get("noop_writes", ()), key=lambda r: -abs(r["delta_bytes"])),
        "access": access_rows, "occupancy": occ_rows, "simd_util": simd_rows,
    }


def format_diff(res: dict, old_label: str | None = None, new_label: str | None = None) -> list[str]:
    """Human-readable factual perf diff lines (never tiered, always exit 0)."""
    out = ["performance diff (facts, not findings: no tier, no effect on the exit status)",
           f"  old: {old_label or res['old']}", f"  new: {new_label or res['new']}"]
    if res.get("environment_diffs"):
        out.append("  note: environments differ ("
                   + ", ".join(f"{k}: {v['old']} -> {v['new']}" for k, v in res["environment_diffs"].items()) + ")")
    if timing_rows := res.get("timing") or []:
        out += [
            f"  total GPU time: {res['old_total_s'] * 1e3:.3f} ms -> {res['new_total_s'] * 1e3:.3f} ms "
            f"({res['delta_total_s'] * 1e3:+.3f} ms)",
            f"  {'old ms':>9} {'new ms':>9} {'delta ms':>10} {'ratio':>7}  {'status':>7}  kernel",
        ]
        for r in timing_rows[:20]:
            ratio = f"{r['ratio_total']:.2f}x" if r["ratio_total"] is not None else "-"
            out.append(f"  {r['old_total_s'] * 1e3:9.3f} {r['new_total_s'] * 1e3:9.3f} "
                       f"{r['delta_total_s'] * 1e3:+10.3f} {ratio:>7}  {r['status']:>7}  {r['kernel']}")
    for tag, key in (("dead write", "dead_writes"), ("no-op write", "noop_writes")):
        out += [f"  {tag} {r['kernel']}: {r['old_bytes']} B -> {r['new_bytes']} B ({r['delta_bytes']:+d} B)"
                for r in (res.get(key) or [])[:10]]
    out += [f"  access {r['kernel']} line {r['line']} ({r['space']} {r['access']} {r['metric']}): {r['old']} -> {r['new']}"
            for r in (res.get("access") or [])[:10]]
    for r in (res.get("occupancy") or [])[:15]:
        bits = []
        if r["old_max_total_threads_per_threadgroup"] != r["new_max_total_threads_per_threadgroup"]:
            d = r["delta_max_total_threads_per_threadgroup"]
            bits.append(f"max_threads/tg {r['old_max_total_threads_per_threadgroup']} -> "
                        f"{r['new_max_total_threads_per_threadgroup']}" + (f" ({d:+d})" if d is not None else ""))
        if r["old_total_threadgroup_memory_bytes"] != r["new_total_threadgroup_memory_bytes"]:
            d = r["delta_total_threadgroup_memory_bytes"]
            bits.append(f"tg_mem {r['old_total_threadgroup_memory_bytes']} B -> "
                        f"{r['new_total_threadgroup_memory_bytes']} B" + (f" ({d:+d} B)" if d is not None else ""))
        elif (r["old_static_threadgroup_memory_length"] != r["new_static_threadgroup_memory_length"]
              or r["old_dynamic_threadgroup_memory_bytes"] != r["new_dynamic_threadgroup_memory_bytes"]):
            bits.append(f"tg_mem split static {r['old_static_threadgroup_memory_length']} -> "
                        f"{r['new_static_threadgroup_memory_length']} B, dynamic "
                        f"{r['old_dynamic_threadgroup_memory_bytes']} -> {r['new_dynamic_threadgroup_memory_bytes']} B")
        if r["old_thread_execution_width"] != r["new_thread_execution_width"]:
            bits.append(f"simd_width {r['old_thread_execution_width']} -> {r['new_thread_execution_width']}")
        out.append(f"  occupancy {r['kernel']} ({r['status']}): "
                   f"{'; '.join(bits or [', '.join(r.get('changes') or []) or r['status']])}")
    for r in (res.get("simd_util") or [])[:15]:
        ou, nu, du = r["old_utilization"], r["new_utilization"], r["delta_utilization"]
        o_s = f"{ou:.1%} ({r['old_wasted_lanes']} idle)" if ou is not None else "-"
        n_s = f"{nu:.1%} ({r['new_wasted_lanes']} idle)" if nu is not None else "-"
        out.append(f"  simd util {r['kernel']} ({r['status']}): {o_s} -> {n_s}" + (f" ({du:+.1%})" if du is not None else ""))
    if not any(res.get(k) for k in ("timing", "dead_writes", "noop_writes", "access", "occupancy", "simd_util")):
        out.append("  no measured differences")
    return out


def run(rec, *, gpu: bool = True, log=print) -> Path:
    from airlean.cli import host_environment
    from airlean.record.reader import read_without_snapshots
    ds, full = read_without_snapshots(rec)
    notes, skipped = facts(rec, ds, full, log=log)
    live_stats: dict = {}
    if gpu:
        n, s, live_stats = _timing(ds, full, log=log)
        notes, skipped = notes + n, skipped + s
    notes += occupancy(ds, fallback_stats=live_stats)
    p = write(rec, notes, skipped, host_environment())
    for line in section(notes, skipped):
        log(line)
    log(f"perf notes: {p}")
    return p


def _who(n: PerfNote) -> str:
    return f"{n.kernel} (seq {n.seq})" if n.seq is not None else n.kernel


def _where(n: PerfNote) -> str:
    return f"{n.kernel} AIR line {n.extra['line']}" + (f" ({src})" if (src := n.extra.get("src")) else "")


def section(notes: list, skipped: list) -> list:
    out = ["performance (facts, not findings: no tier, no effect on the exit status)"]
    out += [
        f"  dead write: {_who(n)} wrote {n.quantity['bytes']} bytes of buffer {n.extra['buffer']} that "
        f"{n.extra['overwritten_by']} (seq {n.extra['overwritten_by_seq']}) overwrote before anything read them "
        f"({n.coverage})"
        for n in sorted((n for n in notes if n.kind == "perf-dead-write"), key=lambda n: -n.quantity["bytes"])[:10]
    ]
    out += [
        f"  no-op write: {_who(n)} wrote {n.quantity['bytes']} bytes, each with the value it already held"
        for n in sorted((n for n in notes if n.kind == "perf-noop-write"), key=lambda n: -n.quantity["bytes"])[:10]
    ]
    acc = [n for n in notes if n.kind == "perf-access"]
    for n in sorted((n for n in acc if n.extra["space"] == "device"
                     and n.quantity["unshared_segments_64B"] > n.quantity["minimum_segments_64B"]),
                    key=lambda n: n.quantity["minimum_segments_64B"] - n.quantity["unshared_segments_64B"])[:10]:
        q, k = n.quantity, max(1, int(n.quantity.get("simd_accesses") or 0))
        out.append(f"  {_where(n)}, device {n.extra['access']}: {q['segments_64B'] / k:.1f} segments of 64 bytes per "
                   f"SIMD access ({q['unshared_segments_64B'] / k:.1f} that no other access of its SIMD group touches)"
                   f", minimum {q['minimum_segments_64B'] / k:.1f} ({q.get('simd_accesses', 0)} SIMD accesses; {n.coverage})")
    out += [
        f"  {_where(n)}, threadgroup {n.extra['access']}: in {n.quantity['same_word_mod_32']} of "
        f"{n.quantity['simd_accesses']} SIMD accesses the lanes use up to {n.quantity['most_words_same_mod_32']} "
        f"different words, all the same word mod 32 ({n.coverage})"
        for n in [n for n in acc if n.extra["space"] == "threadgroup" and n.quantity["same_word_mod_32"]][:10]
    ]
    for n in [n for n in notes if n.kind == "perf-occupancy"][:15]:
        q = n.quantity
        parts = [f"{lbl}={q[k]}" for k, lbl in (
            ("max_total_threads_per_threadgroup", "max_threads/tg"), ("thread_execution_width", "simd_width"),
        ) if k in q]
        if "total_threadgroup_memory_bytes" in q:
            parts.append(f"tg_mem={q['total_threadgroup_memory_bytes']} B (static "
                         f"{q.get('static_threadgroup_memory_length', 0)} B + dynamic "
                         f"{q.get('dynamic_threadgroup_memory_bytes', 0)} B)")
        elif "dynamic_threadgroup_memory_bytes" in q:
            parts.append(f"dynamic_tg_mem={q['dynamic_threadgroup_memory_bytes']} B")
        if "tg_threads" in q:
            parts.append(f"tg_threads={q['tg_threads']}")
        out.append(f"  occupancy: {_who(n)}: {', '.join(parts)} ({n.coverage})")
    for n in sorted((n for n in notes if n.kind == "perf-simd-util"),
                    key=lambda n: (float(n.quantity.get("utilization", 1.0)), -int(n.quantity.get("wasted_lanes", 0))))[:15]:
        q = n.quantity
        out.append(f"  simd util: {_who(n)}: {q['active_lanes']}/{q['total_lanes']} active lanes ({q['utilization']:.1%}, "
                   f"{q['wasted_lanes']} idle lanes across {q['simd_groups']} SIMD group(s) of width "
                   f"{q['thread_execution_width']}; {n.coverage})")
    for n in [n for n in notes if n.kind == "perf-redundant-barrier"][:15]:
        q, src = n.quantity, n.extra.get("src")
        where = f"AIR line {q.get('line', 0)}" + (f" ({src})" if src else "")
        out.append(f"  redundant barrier: {_who(n)} at {where} [{'proved' if q.get('proved') else 'candidate'}]"
                   + (f" ({n.coverage})" if n.coverage else ""))
    if times := [n for n in notes if n.kind == "perf-time"]:
        total = sum(n.quantity["total_s"] for n in times) or 1.0
        out += [
            f"  GPU time per launch signature, replayed alone ({TIME_RUNS} runs, median; "
            "a shared machine makes these approximate):",
            f"  {'total ms':>9} {'share':>6} {'launches':>8} {'median us':>10} {'range us':>15}  kernel (seq)",
        ]
        for n in times[:15]:
            q = n.quantity
            spread = f"{q['min_s'] * 1e6:.1f}-{q['max_s'] * 1e6:.1f}"
            out.append(f"  {q['total_s'] * 1e3:9.3f} {q['total_s'] / total:6.1%} {q['launches']:8d} "
                       f"{q['median_s'] * 1e6:10.1f} {spread:>15}  {n.kernel} ({n.seq})")
        if len(times) > 15:
            out.append(f"  ... {len(times) - 15} more in the perf file")
        out.append("  `airlean export REC --seq N --gputrace` writes one launch as an Xcode GPU trace")
    out += [f"  not measured: {why}" for why in skipped[:5]]
    if len(skipped) > 5:
        out.append(f"  not measured: {len(skipped) - 5} more (the perf file lists them)")
    return out if len(out) > 1 else out + ["  nothing to report"]


# --------------------------------------------------------------------------- runtime occupancy & SIMD util

def _parse_pipeline_stats(raw) -> dict[str, int]:
    if not isinstance(raw, dict):
        return {}
    return {
        k: v for k, pos in (("max_total_threads_per_threadgroup", True), ("thread_execution_width", True),
                            ("static_threadgroup_memory_length", False))
        if isinstance((v := raw.get(k)), int) and not isinstance(v, bool) and (v > 0 or (not pos and v >= 0))
    }


def occupancy(ds: list[Dispatch], *, fallback_stats: dict | None = None) -> list[PerfNote]:
    from airlean.engine.pipeline import code_id, launch_signature
    fb, occ_groups, simd_groups_map = fallback_stats or {}, {}, {}
    for d in ds:
        src, ps = "recorded", _parse_pipeline_stats((d.extra or {}).get("pipeline_stats"))
        if not ps and fb:
            ps, src = _parse_pipeline_stats(fb.get(d.key(), fb.get(launch_signature(d)))), "gpu-replay"
        if not ps:
            continue
        tpt = tuple(int(x) for x in d.threads_per_threadgroup)
        tg = (tpt[0] if len(tpt) > 0 else 1) * (tpt[1] if len(tpt) > 1 else 1) * (tpt[2] if len(tpt) > 2 else 1)
        dy = sum(int(v) for v in (d.threadgroup_memory or {}).values())
        mt, w, st = ps.get("max_total_threads_per_threadgroup"), ps.get("thread_execution_width"), ps.get("static_threadgroup_memory_length")
        cid = code_id(d)
        occ_groups.setdefault(
            (d.kernel, cid, tpt, mt, w, st, dy),
            {"d": d, "tpt": tpt, "tg": tg, "mt": mt, "w": w, "st": st, "dy": dy, "n": 0, "src": src},
        )["n"] += 1
        if tg > 0 and w and (tg % w != 0 or tg < w):
            simd_groups_map.setdefault((d.kernel, cid, tpt, w), {"d": d, "tpt": tpt, "tg": tg, "w": w, "n": 0, "src": src})["n"] += 1

    notes: list[PerfNote] = []
    for g in occ_groups.values():
        d, n = g["d"], g["n"]
        q = {k: v for k, v in (("max_total_threads_per_threadgroup", g["mt"]), ("thread_execution_width", g["w"]),
                               ("static_threadgroup_memory_length", g["st"])) if v is not None}
        q.update(dynamic_threadgroup_memory_bytes=g["dy"], tg_threads=g["tg"], launches=n,
                 **({"total_threadgroup_memory_bytes": g["st"] + g["dy"]} if g["st"] is not None else {}),
                 **({"tg_max_ratio": round(g["tg"] / g["mt"], 6)} if g["mt"] else {}))
        method = (
            "MTLComputePipelineState runtime properties (maxTotalThreadsPerThreadgroup, threadExecutionWidth, "
            "staticThreadgroupMemoryLength) and recorded dispatch parameters" if g["src"] == "recorded"
            else "MTLComputePipelineState runtime properties from live GPU replay and recorded dispatch parameters"
        )
        notes.append(PerfNote("perf-occupancy", d.kernel, q, method=method, seq=d.seq, pid=d.pid,
                              coverage=f"{n} launch" if n == 1 else f"{n} launches",
                              extra={"threads_per_threadgroup": list(g["tpt"]), "source": g["src"]}))
    for g in simd_groups_map.values():
        d, n, tg, w = g["d"], g["n"], g["tg"], g["w"]
        simds = (tg + w - 1) // w
        tl = simds * w
        notes.append(PerfNote(
            "perf-simd-util", d.kernel,
            {"tg_threads": tg, "thread_execution_width": w, "simd_groups": simds, "active_lanes": tg,
             "total_lanes": tl, "wasted_lanes": tl - tg, "utilization": tg / tl, "launches": n},
            method="recorded threads_per_threadgroup compared against MTLComputePipelineState.threadExecutionWidth",
            seq=d.seq, pid=d.pid, coverage=f"{n} launch" if n == 1 else f"{n} launches",
            extra={"threads_per_threadgroup": list(g["tpt"]), "dispatch_kind": d.dispatch_kind, "source": g["src"]},
        ))
    return notes


def redundant_barrier_notes(kernel: str, sites: Sequence[dict]) -> list[dict]:
    """Build strictly non-tiered `perf-redundant-barrier` advisory notes for `kernel`."""
    notes: list[dict] = []
    for s in sites:
        if not isinstance(s, dict):
            continue
        proved = bool(s.get("proved", False))
        q: dict = {"line": _opt_int(s, "line") or 0, "proved": proved,
                   **{k: v for k in ("pc", "threads", "interval", "obligations") if (v := _opt_int(s, k)) is not None}}
        method = str(s.get("method") or (
            "formally proved race-free merged barrier intervals (AIRLean.Prove.RedundantBarrier)" if proved
            else "redundant-barrier interval analysis (unproved candidate; AIRLean.Prove.RedundantBarrier)"
        ))
        notes.append(PerfNote(
            "perf-redundant-barrier", str(kernel), q, method=method, seq=_opt_int(s, "seq"),
            pid=_opt_int(s, "pid") or 0, coverage=str(s.get("coverage") or ""),
            extra={k: str(s[k]) for k in ("src", "reason") if s.get(k)},
        ).to_dict())
    return notes


# --------------------------------------------------------------------------- timing & GPU trace

def _job(d: Dispatch, blob_dir: Path | None = None, subdir: str | None = None) -> dict:
    from airlean.gpu.runner import _request, resolve_code
    kind, payload = resolve_code(d)
    target = (blob_dir / subdir) if (blob_dir is not None and subdir) else blob_dir
    req = _request(d, kind, payload, {}, TIME_TIMEOUT, False, False, blob_dir=target)
    if blob_dir is not None and subdir:
        req["_blob_subdir"] = subdir
    return req


def _timing(ds: list, full, log=print) -> tuple:
    from airlean.analyze import _inputs_exact
    from airlean.engine.pipeline import launch_signature
    groups: dict = {}
    for d in ds:
        groups.setdefault(launch_signature(d), []).append(d)
    todo, skipped = [], []
    for sig, g in groups.items():
        if "(unsupported)" in (g[0].origin or ""):
            skipped.append(f"{g[0].kernel}: pipeline not modelled ({len(g)} launches)")
        else:
            todo.append((sig, next((x for x in g[:4] if _inputs_exact(full(x))), g[0]), len(g)))
    notes, live_stats = [], {}
    for i in range(0, len(todo), TIME_BATCH):
        batch = todo[i:i + TIME_BATCH]
        log(f"perf: timing launch signatures {i + 1}-{i + len(batch)} of {len(todo)}")
        _WORKER_LOCAL.pipeline_stats = {}
        batch_res = _time_batch([full(d) for _sig, d, _n in batch])
        batch_stats = getattr(_WORKER_LOCAL, "pipeline_stats", None) or {}
        for (sig, d, n), r in zip(batch, batch_res):
            if ps := batch_stats.get(d.key()):
                live_stats[sig] = ps
            if isinstance(r, str):
                skipped.append(f"{d.kernel} (seq {d.seq}): {r}")
            elif not (r_valid := [t for t in r if t is not None]):
                skipped.append(f"{d.kernel} (seq {d.seq}): GPU timing unavailable (unmeasured)")
            else:
                med = statistics.median(r_valid)
                notes.append(PerfNote(
                    "perf-time", d.kernel,
                    dict(median_s=med, min_s=min(r_valid), max_s=max(r_valid), runs=len(r_valid), launches=n, total_s=med * n),
                    method=f"replayed alone, validation off, 1 warm-up and {len(r_valid)} timed runs "
                           "(GPUEndTime - GPUStartTime of its command buffer)",
                    seq=d.seq, pid=d.pid,
                    coverage="recorded inputs" if _inputs_exact(full(d)) else "inputs partly unknown (stale or zero bytes)",
                ))
    notes.sort(key=lambda n: -n.quantity["total_s"])
    return notes, skipped, live_stats


def timing(ds: list, full, log=print) -> tuple:
    notes, skipped, _ = _timing(ds, full, log=log)
    return notes, skipped


def _time_batch(ds: list) -> list:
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

    tmo = TIME_TIMEOUT * (TIME_RUNS + 1) * max(1, len(ds)) + 30
    p, resp = run_worker("airlean.report.perf", _build_req, tmo, worker_env())
    got, got_stats = iter(resp["times"] if resp else ()), iter((resp.get("pipeline_stats") or ()) if resp else ())
    why = "the timing worker failed" + (f": {str(getattr(p, 'stderr', '') or '')[-300:]}" if resp is None else "")
    pstats_map, out = {}, []
    for d, j in zip(ds, jobs):
        if isinstance(j, str):
            out.append(j)
            continue
        out.append(next(got, why))
        if isinstance((ps := next(got_stats, None)), dict) and ps:
            pstats_map[d.key()] = ps
    _WORKER_LOCAL.pipeline_stats = pstats_map
    return out


def gputrace(rec, seq: int, out=None, *, pid: int | None = None, log=print) -> Path:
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
        TIME_TIMEOUT + 60, worker_env(MTL_CAPTURE_ENABLED="1"),
    )
    if not resp or resp.get("error") or not out.exists():
        err = (resp or {}).get("error") or str(getattr(p, "stderr", "") or "")[-500:]
        raise ToolError(f"the GPU capture of launch {seq} failed: {err}")
    log(f"launch {d.seq}: {d.kernel}, grid {list(d.grid)} ({d.dispatch_kind}), threadgroup "
        f"{list(d.threads_per_threadgroup)}, status {resp['status']} -> {out}")
    log("open it in Xcode (Debug > Replay) for its counters, heat maps and per-line costs")
    return out


# --------------------------------------------------------------------------- Lean facts

def facts(rec, ds: list, full, log=print) -> tuple:
    from airlean.engine.pipeline import code_id, launch_signature
    from airlean.hazard import events_path, load_traces
    from airlean.hazard.access import run_access
    from airlean.hazard.lean import ordered
    traces = load_traces(events_path(rec)) if events_path(rec).exists() else {}
    dmap = {d.key(): d for d in ds}
    if len(traces) == 1 and not any(k[0] for k in dmap):
        pid, epoch = next(iter(traces))
        dmap = {(pid, epoch, s): d for (_p, _e, s), d in dmap.items()}
    notes, skipped, lines, kernels, seen, failed = [], [], {}, {}, set(), {}

    def run_one(d):
        acc = run_access(full(d), FACT_TIME_LIMIT, simd=True)
        seen.add(launch_signature(d))
        if acc.simd is None:
            failed[(d.kernel, acc.error)] = failed.get((d.kernel, acc.error), 0) + 1
            return acc
        key = (d.kernel, code_id(d))
        kn = kernels.setdefault(key, dict(d=d, launches=0, tgs_run=0, tgs=0, dropped=0))
        kn["launches"] += 1
        kn["tgs_run"], kn["tgs"], kn["dropped"] = kn["tgs_run"] + acc.tgs[0], kn["tgs"] + acc.tgs[1], kn["dropped"] + acc.simd_dropped
        for k, c in acc.simd.items():
            old = lines.setdefault(key + k, [0] * 8)
            old[:] = [max(x, y) if n == 5 else x + y for n, (x, y) in enumerate(zip(old, c))]
        notes.extend(_noop(full(d), acc))
        return acc

    budget, unchecked = FACT_MAX_LAUNCHES, 0
    for t in traces.values():
        mw: list = []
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
            accs = {op.n: run_one(dmap[(t.pid, t.epoch, op.seq)]) for op in need}
            rows = [[a.n, b.n, uid] for uid in sorted(uids)
                    for mine in ([op for op in ops if uid in op.bufs],)
                    for i, a in enumerate(mine) for b in mine[i + 1:]]
            order = {tuple(r): o for r, o in zip(rows, ordered(t, dmap, rows))}
            for uid in sorted(uids):
                notes.extend(_dead_writes(t, order, cb, ops, uid, accs, dmap))
    if unchecked:
        skipped.append(f"dead writes: {unchecked} command buffers not checked (a dispatch whose AIR is unknown or "
                       f"that can reach memory other than its bindings, or over the budget of {FACT_MAX_LAUNCHES} launches)")
    firsts = {}
    for d in ds:
        if launch_signature(d) not in seen and "(unsupported)" not in (d.origin or ""):
            firsts.setdefault(launch_signature(d), d)
    if len(firsts) > budget:
        skipped.append(f"segment counts: {len(firsts) - budget} of {len(firsts)} launch signatures over the budget "
                       f"of {FACT_MAX_LAUNCHES} launches")
    if todo := list(firsts.values())[:budget]:
        log(f"perf: {len(todo)} launches in the Lean finder")
        for d in todo:
            run_one(d)
    skipped += [f"{k}: not run in the Lean finder ({why}){f', {n} launches' if n > 1 else ''}" for (k, why), n in failed.items()]
    notes.extend(_access_notes(lines, kernels))
    return notes, skipped


def _command_buffers(t) -> list:
    from airlean.hazard.trace import STATUS_ERROR
    by: dict = {}
    for op in sorted(t.ops, key=lambda o: o.n):
        if (c := t.cbs.get(op.cb) or {}).get("commit") is not None and c.get("status") != STATUS_ERROR:
            by.setdefault(op.cb, []).append(op)
    return list(by.items())


def _rewritten(t, ops: list, dmap: dict, mw: list) -> set | None:
    from airlean.hazard import lean
    from airlean.hazard.bindings import _binding_modes
    for op in ops:
        if op.kind == "dispatch":
            d = dmap.get((t.pid, t.epoch, op.seq))
            m = _binding_modes(d) if d is not None else None
            if m is None or m[3] or any(w in (d.origin or "") for w in ("useHeap", "textures-bound")):
                return None
    queues: dict = {}
    for op in t.ops:
        for uid in op.bufs:
            queues.setdefault(uid, set()).add((t.cbs.get(op.cb) or {}).get("q"))
    if not mw:
        mw.append(lean.may_write(t, dmap))
    writers: dict = {}
    for op in ops:
        for uid in op.bufs:
            if (op.n, uid) in mw[0]:
                writers[uid] = writers.get(uid, 0) + 1
    return {u for u, n in writers.items() if n > 1 and len(queues[u]) == 1 and not (t.buffers.get(u) or {}).get("heap")}


def _ask(key: str, row):
    from airlean.hazard.lean import _one
    return _one(key, row)


def _dead_writes(t, order: dict, cb: int, ops: list, uid: int, accs: dict, dmap: dict) -> list:
    from airlean.hazard.access import _blit_access, write_side
    mine = [op for op in ops if uid in op.bufs]
    accs = {op.n: accs.get(op.n) if op.kind == "dispatch" else _blit_access(op, op.bufs[uid], uid) for op in mine}
    n = max([int((t.buffers.get(uid) or {}).get("len") or 0)] + [
        len(m.get(op.bufs[uid], ())) for op in mine if accs[op.n] is not None
        for m in (accs[op.n].reads, accs[op.n].writes, accs[op.n].atomics)])
    with tempfile.TemporaryDirectory(prefix="airlean-perf-") as tmp:
        sides = [write_side(Path(tmp) / str(k), accs[op.n], op.bufs[uid]) for k, op in enumerate(mine)]
        rows = _ask("perf_dead", {"sides": sides, "n": n, "order": [
            [i, j, bool(order.get((a.n, b.n, uid)))] for i, a in enumerate(mine) for j, b in enumerate(mine) if i < j]})

    def name(op):
        d = dmap.get((t.pid, t.epoch, op.seq)) if op.kind == "dispatch" else None
        return (d.kernel if d else "?") if op.kind == "dispatch" else f"blit {op.kind}"

    return [PerfNote(
        "perf-dead-write", name(mine[i]), dict(bytes=nbytes, written_bytes=written),
        method="byte-exact access sets from the Lean finder (every threadgroup, untainted accesses) and the order "
               "of the events trace",
        seq=mine[i].seq, pid=t.pid, coverage=f"command buffer {cb}, in this recording",
        extra=dict(buffer=mine[i].bufs[uid], overwritten_by=name(mine[j]), overwritten_by_seq=mine[j].seq),
    ) for i, j, nbytes, written in rows]


def _noop(d: Dispatch, acc) -> list:
    from airlean.hazard.access import _input_bytes, write_input, write_side
    if not (bids := sorted(set(acc.writes) | set(acc.atomics))):
        return []
    with tempfile.TemporaryDirectory(prefix="airlean-perf-") as tmp:
        sides = []
        for k, bid in enumerate(bids):
            side = write_side(Path(tmp) / str(k), acc, bid)
            if bid in acc.writes:
                write_input(Path(tmp) / str(k), side, _input_bytes(d, bid))
            sides.append(side)
        n_bytes = _ask("perf_noop", sides)
    return [] if not n_bytes else [PerfNote(
        "perf-noop-write", d.kernel, dict(bytes=n_bytes),
        method="the Lean finder's final values against the recorded inputs, at every byte the launch wrote "
               "(every threadgroup, untainted accesses)",
        seq=d.seq, pid=d.pid, coverage="this launch, in this recording",
    )]


def _access_notes(lines: dict, kernels: dict) -> list:
    from airlean.engine.pipeline import ll_for_dispatch, source_place
    out, places = [], {}
    for (kernel, code, space, line, write), c in sorted(lines.items(), key=lambda x: str(x[0])):
        if not c[0]:
            continue
        kn = kernels[(kernel, code)]
        if (kernel, code) not in places:
            ll = ll_for_dispatch(kn["d"], None)[0]
            places[(kernel, code)] = source_place(kn["d"], ll) if ll else None
        place = places[(kernel, code)]
        q = dict(simd_accesses=c[0], lanes=c[1], not_grouped=c[6],
                 **(dict(segments_64B=c[2], minimum_segments_64B=c[3], unshared_segments_64B=c[7]) if space == 1
                    else dict(same_word_mod_32=c[4], most_words_same_mod_32=c[5])))
        out.append(PerfNote(
            "perf-access", kernel, q,
            method="the Lean finder's addresses of each SIMD group's lanes at one IR line "
                   "(lanes grouped by threadgroup, SIMD group, barrier epoch and occurrence; untainted addresses only)",
            coverage=f"{kn['launches']} launches, {kn['tgs_run']} of {kn['tgs']} threadgroups"
                     + (f" ({kn['dropped']} too large to group)" if kn["dropped"] else ""),
            extra=dict(line=line, space=SPACES[space], access="store" if write else "load",
                       **({"src": place(line)} if place and place(line) else {})),
        ))
    return out


# --------------------------------------------------------------------------- worker process

def _job_blob_dir(job: dict, base_dir: Path | None) -> Path | None:
    return None if base_dir is None else ((base_dir / sub) if (sub := job.get("_blob_subdir")) else base_dir)


def _capture(job: dict, path: str, blob_dir: Path | None = None) -> dict:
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
    base_dir, req = Path(req_path).parent, json.loads(Path(req_path).read_text())
    if req["mode"] == "capture":
        resp = _capture(req["job"], req["path"], blob_dir=base_dir)
    else:
        times, pstats_list = [], []
        for job in req["jobs"]:
            jdir, ts, why, ps = _job_blob_dir(job, base_dir), [], "", None
            for k in range(req["runs"] + 1):
                r = _execute_request(job, blob_dir=jdir)
                ps = ps if ps is not None else (r.pipeline_stats or None)
                if r.status != "ok":
                    why = f"{r.status}: {r.error}"[:300]
                    break
                if k and r.gpu_time_s is not None:
                    ts.append(r.gpu_time_s)
            times.append(why or (ts if ts else "GPU timing unavailable (unmeasured)"))
            pstats_list.append(ps)
        resp = {"times": times, "pipeline_stats": pstats_list}
    Path(resp_path).write_text(json.dumps(resp))
    return 0


if __name__ == "__main__":
    sys.exit(_worker(sys.argv[1], sys.argv[2]))
