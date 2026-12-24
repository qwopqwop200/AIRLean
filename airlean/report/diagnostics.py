"""Non-tiered operational diagnostics.

Delegates recording diagnostics (`gpu-timeout`, `resource-growth`, `zero-work-dispatch`,
`threadgroup-underutilization`, `command-buffer-fragmentation`, `kernel-selection-nondeterminism`)
to compiled Lean 4 (`airlean-bin reportcmd`, op `diagnostics`). Never assigns a bug tier or
changes an exit code.
"""
from __future__ import annotations

import argparse
import json
import time
from collections import Counter
from collections.abc import Callable, Mapping, Sequence
from contextlib import contextmanager
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

from airlean.dispatch import Dispatch, load_jsonl
from airlean.hazard.trace import events_path, load_traces
from airlean.lean import corecmd

MTL_COMMAND_BUFFER_ERROR_TIMEOUT = 2
DEFAULT_STALL_THRESHOLD_S = 10.0
CANONICAL_ENGINES: tuple[str, ...] = ("stageB", "stageC", "prove", "overflow", "nan")


@dataclass(frozen=True)
class Diagnostic:
    """One non-tiered diagnostic observation."""
    channel: str
    summary: str
    details: dict = field(default_factory=dict)

    def to_dict(self) -> dict:
        return {"channel": self.channel, "tiered": False, "summary": self.summary, "details": self.details}


def _as_dispatches(rec: Path | str | Sequence[Dispatch]) -> list[Dispatch]:
    return load_jsonl(Path(rec)) if isinstance(rec, (Path, str)) else list(rec)


def _iter_jsonl_dicts(path: Path):
    with path.open("r", encoding="utf-8", errors="replace") as fh:
        for line in fh:
            if s := line.strip():
                try:
                    obj = json.loads(s)
                except json.JSONDecodeError:
                    continue
                if isinstance(obj, dict):
                    yield obj


def _dispatch_to_lean(d: Dispatch) -> dict[str, Any]:
    return {
        "seq": d.seq, "pid": int(d.pid or 0), "epoch": int(d.epoch or 0), "kernel": d.kernel,
        "grid": list(d.grid), "threads_per_threadgroup": list(d.threads_per_threadgroup),
        "threads_per_grid": list(d.threads_per_grid()), "command_buffer": int(d.command_buffer or 0),
    }


def _parse_lean_diags(res: dict[str, Any], *, channels: set[str] | None = None) -> list[Diagnostic]:
    out = []
    for d in res.get("diagnostics") or ():
        ch = str(d.get("channel", ""))
        if channels is None or ch in channels:
            out.append(Diagnostic(channel=ch, summary=str(d.get("summary", "")), details=dict(d.get("details") or {})))
    return out


def _collect_cbs_and_events(
    rec: Path, *, dispatches: list[Dispatch] | None = None,
    raw_cb_kernels: dict[tuple[int, int], list[str]] | None = None,
    want_cbs: bool = True, want_events: bool = True,
) -> tuple[list[dict[str, Any]], list[dict[str, Any]], dict[tuple[int, int], Any]]:
    evp = events_path(rec)
    if not evp.exists():
        return [], [], {}
    events: list[dict[str, Any]] = []
    cb_inline: dict[tuple[int, int], list[str]] = {} if raw_cb_kernels is None else raw_cb_kernels
    if want_events or raw_cb_kernels is None:
        for ev in _iter_jsonl_dicts(evp):
            pid, kind = int(ev.get("pid") or 0), ev.get("ev")
            if want_events and kind in ("buffer", "buffer_free", "release", "dispatch"):
                events.append({
                    "pid": pid, "ev": kind, "uid": ev.get("uid"),
                    "len": int(ev.get("len", ev.get("size", 0)) or 0),
                    "how": str(ev.get("how") or "free"),
                    "cb": ev.get("cb"), "kernel": str(ev.get("kernel") or ""),
                })
            if raw_cb_kernels is None and kind == "dispatch" and ev.get("cb") is not None and ev.get("kernel"):
                cb_inline.setdefault((pid, int(ev["cb"])), []).append(str(ev["kernel"]))
    if not want_cbs:
        return [], events, {}
    seq_k = {(int(d.pid or 0), int(d.seq)): d.kernel for d in (dispatches or ()) if d.seq is not None}
    cbs: list[dict[str, Any]] = []
    enc_info: dict[tuple[int, int], Any] = {}
    for tr in load_traces(evp).values():
        cb_k: dict[int, list[str]] = {}
        for op in tr.ops:
            if op.kind == "dispatch" and op.cb is not None and op.seq is not None:
                if kname := seq_k.get((tr.pid, op.seq)):
                    cb_k.setdefault(op.cb, []).append(kname)
        for cb_id, info in sorted(tr.cbs.items()):
            enc_info[(tr.pid, cb_id)] = info.get("encoder_info", [])
            cbs.append({
                "pid": tr.pid, "cb": cb_id, "code": info.get("code"),
                "error": str(info.get("error") or ""),
                "committed": info.get("commit") is not None, "completed": info.get("complete") is not None,
                "kernels": cb_k.get(cb_id) or cb_inline.get((tr.pid, cb_id), []),
            })
    return cbs, events, enc_info


def _growth_stats(events: list[dict[str, Any]]) -> dict[int, dict[str, Any]]:
    """Compute per-pid buffer-growth counters and float ratios from event stream."""
    by_pid: dict[int, list[Any]] = {}
    for ev in events:
        pid, kind = int(ev.get("pid") or 0), ev.get("ev")
        st = by_pid.setdefault(pid, [{}, 0, 0, 0, 0, 0, [], []])
        live = st[0]
        if kind == "buffer" and ev.get("uid") is not None:
            uid, ln = ev["uid"], int(ev.get("len") or 0)
            if uid not in live:
                st[2] += 1
            st[1] += ln - live.get(uid, 0)
            live[uid] = ln
            st[4], st[5] = max(st[4], len(live)), max(st[5], st[1])
        elif kind == "buffer_free" or (kind == "release" and ev.get("how", "free") == "free"):
            if ev.get("uid") in live:
                st[1] -= live.pop(ev["uid"])
                st[3] += 1
        elif kind == "dispatch":
            st[6].append(len(live))
            st[7].append(st[1])
    out: dict[int, dict[str, Any]] = {}
    for pid, (live, lb, cr, rel, pc, pb, sc, sb) in by_pid.items():
        if not (n := len(sc)):
            continue
        mid = n // 2
        fm, sm = sum(sc[:mid]) / max(mid, 1), sum(sc[mid:]) / max(n - mid, 1)
        fb, sb_m = sum(sb[:mid]) / max(mid, 1), sum(sb[mid:]) / max(n - mid, 1)
        out[pid] = {
            "pid": pid, "dispatches": n, "created_buffers": cr, "released_buffers": rel,
            "peak_live_buffers": pc, "final_live_buffers": len(live), "peak_live_bytes": pb, "final_live_bytes": lb,
            "first_half_mean_buffers": round(fm, 2), "second_half_mean_buffers": round(sm, 2),
            "count_growth_ratio": round(sm / max(fm, 1.0), 2), "bytes_growth_ratio": round(sb_m / max(fb, 1.0), 2),
        }
    return out


def _enrich_diags(diags: list[Diagnostic], events: list[dict[str, Any]],
                  enc_info: dict[tuple[int, int], Any]) -> list[Diagnostic]:
    stats = _growth_stats(events) if any(d.channel == "resource-growth" for d in diags) else {}
    for d in diags:
        if d.channel == "resource-growth" and (st := stats.get(d.details.get("pid"))):
            for k in ("first_half_mean_buffers", "second_half_mean_buffers",
                      "count_growth_ratio", "bytes_growth_ratio"):
                d.details[k] = st[k]
        elif d.channel == "gpu-timeout" and "cb" in d.details and "status" not in d.details:
            d.details.setdefault("encoder_info", enc_info.get((d.details.get("pid", 0), d.details["cb"]), []))
    return diags


def _load_meta_rows(rec_path: Path) -> list[dict[str, Any]]:
    meta = Path(f"{rec_path}.meta.jsonl")
    return list(_iter_jsonl_dicts(meta)) if meta.exists() else []


def kernel_selection_nondeterminism(
    rec_a: Path | str | Sequence[Dispatch], rec_b: Path | str | Sequence[Dispatch],
) -> list[Diagnostic]:
    """Compare kernel selection across two recordings of the same workload via Lean `reportcmd`."""
    res = corecmd.ask(
        "reportcmd", "diagnostics",
        recording={"dispatches": [_dispatch_to_lean(d) for d in _as_dispatches(rec_a)]},
        compare_to={"dispatches": [_dispatch_to_lean(d) for d in _as_dispatches(rec_b)]},
    )["result"]
    return _parse_lean_diags(res, channels={"kernel-selection-nondeterminism"})


def gpu_timeout_diagnostics(
    rec_path: Path | str, *, dispatches: list | None = None,
    raw_cb_kernels: dict[tuple[int, int], list[str]] | None = None,
) -> list[Diagnostic]:
    """Attribute program-induced GPU command-buffer timeouts from events and meta logs."""
    rec = Path(rec_path)
    ds = dispatches if dispatches is not None else (load_jsonl(rec) if rec.exists() and rec.stat().st_size > 0 else [])
    cbs, _, enc = _collect_cbs_and_events(rec, dispatches=ds, raw_cb_kernels=raw_cb_kernels, want_events=False)
    meta = _load_meta_rows(rec)
    if not cbs and not meta:
        return []
    res = corecmd.ask("reportcmd", "diagnostics", recording={"cbs": cbs, "meta_rows": meta})["result"]
    return _enrich_diags(_parse_lean_diags(res, channels={"gpu-timeout"}), [], enc)


def resource_growth_diagnostics(
    rec_path: Path | str, *, min_dispatches: int = 8, min_net_buffers: int = 8, min_growth_ratio: float = 1.5,
) -> list[Diagnostic]:
    """Detect unbounded Metal buffer growth across dispatches from `.events.jsonl`."""
    _, events, _ = _collect_cbs_and_events(Path(rec_path), want_cbs=False)
    if not events:
        return []
    if (min_dispatches, min_net_buffers, min_growth_ratio) == (8, 8, 1.5):
        res = corecmd.ask("reportcmd", "diagnostics", recording={"events": events})["result"]
        return _enrich_diags(_parse_lean_diags(res, channels={"resource-growth"}), events, {})
    return [
        Diagnostic(
            channel="resource-growth",
            summary=f"live Metal buffers grew from {st['first_half_mean_buffers']:.1f} to "
                    f"{st['second_half_mean_buffers']:.1f} across {st['dispatches']} dispatches "
                    f"({st['created_buffers']} created, {st['released_buffers']} released, "
                    f"{st['final_live_buffers']} live / {st['final_live_bytes']} bytes at end)",
            details=st,
        )
        for _, st in sorted(_growth_stats(events).items())
        if (st["dispatches"] >= min_dispatches and st["final_live_buffers"] >= min_net_buffers
            and st["final_live_buffers"] >= int(st["peak_live_buffers"] * 0.8)
            and (st["count_growth_ratio"] >= min_growth_ratio or st["bytes_growth_ratio"] >= min_growth_ratio))
    ]


def zero_work_dispatch_diagnostics(rec: Path | str | Sequence[Dispatch]) -> list[Diagnostic]:
    """Report dispatches launched with a zero grid or threadgroup dimension."""
    res = corecmd.ask("reportcmd", "diagnostics",
                      recording={"dispatches": [_dispatch_to_lean(d) for d in _as_dispatches(rec)]})["result"]
    return _parse_lean_diags(res, channels={"zero-work-dispatch"})


def threadgroup_underutilization_diagnostics(
    rec: Path | str | Sequence[Dispatch], *, simd_width: int = 32, min_dispatches: int = 4,
) -> list[Diagnostic]:
    """Report dispatches with SIMD-unaligned threadgroups and <= 50% active tail lanes."""
    ds = _as_dispatches(rec)
    if (simd_width, min_dispatches) == (32, 4):
        res = corecmd.ask("reportcmd", "diagnostics",
                          recording={"dispatches": [_dispatch_to_lean(d) for d in ds]})["result"]
        return _parse_lean_diags(res, channels={"threadgroup-underutilization"})
    under = []
    for d in ds:
        tx, ty, tz = d.threads_per_threadgroup
        tptg = tx * ty * tz
        gx, gy, gz = d.threads_per_grid()
        if tptg > simd_width and gx * gy * gz >= simd_width * 2 and 0 < (rem := tptg % simd_width) <= simd_width // 2:
            under.append({"seq": d.seq, "kernel": d.kernel, "threads_per_threadgroup": [tx, ty, tz],
                          "tptg_size": tptg, "simd_rem": rem,
                          "wasted_lane_fraction": round((simd_width - rem) / (tptg + simd_width - rem), 3)})
    if len(under) < min_dispatches:
        return []
    return [Diagnostic(
        channel="threadgroup-underutilization",
        summary=f"{len(under)} dispatch(es) use threadgroup sizes not aligned to SIMD width {simd_width} "
                f"(tail SIMD group <= {simd_width // 2} active lanes)",
        details={"count": len(under), "simd_width": simd_width, "samples": under[:20]},
    )]


def command_buffer_fragmentation_diagnostics(
    rec: Path | str | Sequence[Dispatch], *, min_command_buffers: int = 16, max_dispatches_per_cb: float = 1.2,
) -> list[Diagnostic]:
    """Report recordings with many tiny command buffers (<= 1.2 dispatches/CB on average)."""
    ds = _as_dispatches(rec)
    if (min_command_buffers, max_dispatches_per_cb) == (16, 1.2):
        res = corecmd.ask("reportcmd", "diagnostics",
                          recording={"dispatches": [_dispatch_to_lean(d) for d in ds]})["result"]
        return _parse_lean_diags(res, channels={"command-buffer-fragmentation"})
    cbs = Counter((d.pid, d.epoch, d.command_buffer) for d in ds if d.command_buffer)
    n_cb, total_d = len(cbs), sum(cbs.values())
    if n_cb < min_command_buffers or (avg := total_d / n_cb) > max_dispatches_per_cb:
        return []
    single = sum(1 for c in cbs.values() if c == 1)
    return [Diagnostic(
        channel="command-buffer-fragmentation",
        summary=f"{n_cb} command buffers hold {total_d} dispatches (avg {avg:.2f}/CB; {single} single-dispatch CBs)",
        details={"command_buffers": n_cb, "dispatches": total_d, "avg_dispatches_per_cb": round(avg, 3),
                 "single_dispatch_cbs": single},
    )]


def diagnose_recording(rec_path: Path | str, *, compare_to: Path | str | None = None) -> list[Diagnostic]:
    """Run all non-tiered diagnostics on `rec_path` (and optional `compare_to`) via Lean `reportcmd`."""
    rec = Path(rec_path)
    ds = load_jsonl(rec) if (rec.exists() and rec.stat().st_size > 0) else []
    cbs, events, enc = _collect_cbs_and_events(rec, dispatches=ds)
    payload: dict[str, Any] = {
        "recording": {
            "dispatches": [_dispatch_to_lean(d) for d in ds],
            "cbs": cbs, "events": events, "meta_rows": _load_meta_rows(rec),
        }
    }
    if compare_to is not None:
        payload["compare_to"] = {"dispatches": [_dispatch_to_lean(d) for d in _as_dispatches(compare_to)]}
    res = corecmd.ask("reportcmd", "diagnostics", **payload)["result"]
    allowed = {"gpu-timeout", "resource-growth", "zero-work-dispatch", "threadgroup-underutilization",
               "command-buffer-fragmentation", "kernel-selection-nondeterminism"}
    return _enrich_diags(_parse_lean_diags(res, channels=allowed), events, enc)


def format_diagnostics(diags: list[Diagnostic]) -> str:
    """Human-readable summary of non-tiered operational diagnostics."""
    if not diags:
        return "diagnostics: none (non-tiered)"
    return "\n".join([f"diagnostics: {len(diags)} note(s) (non-tiered, exit status unchanged)"]
                     + [f"  [{d.channel}] {d.summary}" for d in diags])


# --------------------------------------------------------------------------- stall watchdog & feature matrix

def stall_breadcrumb(stage: str, elapsed_s: float, scope_frames: list[str], extra: dict | None = None) -> dict:
    """Emit a VerCors-style non-tiered operational breadcrumb for a stalled analysis phase."""
    frames = [str(f) for f in scope_frames]
    trail = " > ".join(frames) if frames else str(stage)
    elapsed = round(max(0.0, float(elapsed_s)), 3)
    details = {"stage": str(stage), "elapsed_s": elapsed, "scope_frames": frames, "breadcrumb": trail,
               **(dict(extra) if isinstance(extra, Mapping) else {})}
    return {"kind": "no-progress-stall", "channel": "no-progress-stall", "tiered": False, "stage": str(stage),
            "elapsed_s": elapsed, "scope_frames": frames, "breadcrumb": trail,
            "summary": f"no progress in {stage} for {elapsed:.1f}s at {trail}", "details": details}


class NoProgressWatchdog:
    """VerCors-style 10s no-progress stall detector with hierarchical scope breadcrumbs."""

    def __init__(self, stage: str, *, stall_threshold_s: float = DEFAULT_STALL_THRESHOLD_S,
                 repeat_interval_s: float | None = None, clock: Callable[[], float] = time.monotonic,
                 on_stall: Callable[[dict], None] | None = None) -> None:
        if stall_threshold_s <= 0:
            raise ValueError("stall_threshold_s must be positive")
        self.stage = str(stage)
        self.stall_threshold_s = float(stall_threshold_s)
        self.repeat_interval_s = float(stall_threshold_s if repeat_interval_s is None else repeat_interval_s)
        self._clock, self._on_stall = clock, on_stall
        self._scope_frames: list[str] = []
        self._last_progress_t = float(clock())
        self._last_emit_t: float | None = None
        self.breadcrumbs: list[dict] = []

    @property
    def scope_frames(self) -> list[str]:
        return list(self._scope_frames)

    def push_scope(self, frame: str) -> None:
        self._scope_frames.append(str(frame))

    def pop_scope(self) -> str | None:
        return self._scope_frames.pop() if self._scope_frames else None

    @contextmanager
    def scope(self, frame: str):
        self.push_scope(frame)
        try:
            yield self
        finally:
            self.pop_scope()

    def heartbeat(self, *, stage: str | None = None) -> None:
        if stage is not None:
            self.stage = str(stage)
        self._last_progress_t = float(self._clock())
        self._last_emit_t = None

    def elapsed_s(self) -> float:
        return max(0.0, float(self._clock()) - self._last_progress_t)

    def check(self, *, stage: str | None = None, extra: dict | None = None) -> dict | None:
        now = float(self._clock())
        elapsed = max(0.0, now - self._last_progress_t)
        if elapsed < self.stall_threshold_s or (
            self._last_emit_t is not None and (now - self._last_emit_t) < self.repeat_interval_s
        ):
            return None
        crumb = stall_breadcrumb(self.stage if stage is None else str(stage), elapsed, self._scope_frames, extra=extra)
        self._last_emit_t = now
        self.breadcrumbs.append(crumb)
        if self._on_stall is not None:
            self._on_stall(crumb)
        return crumb

    def to_diagnostics(self) -> list[Diagnostic]:
        return [Diagnostic(channel="no-progress-stall", summary=b["summary"], details=b["details"])
                for b in self.breadcrumbs]


def _normalize_engine_support(raw: object) -> tuple[str, list[str]]:
    if raw is None:
        return "unknown", []
    if isinstance(raw, bool):
        return ("applicable" if raw else "disqualified"), []
    if isinstance(raw, str):
        low = raw.strip().lower()
        if low in ("ok", "yes", "true", "applicable", "supported"):
            return "applicable", []
        if low in ("partial", "limited"):
            return "partial", []
        if low in ("unknown", "n/a", "na"):
            return "unknown", []
        return "disqualified", [] if low in ("no", "false", "disqualified", "unsupported") else [raw]
    if isinstance(raw, Mapping):
        disq_raw = next((raw[k] for k in ("disqualifiers", "disqualifying_constructs", "unsupported",
                                          "reasons", "blockers") if raw.get(k)), [])
        disq = ([disq_raw] if disq_raw.strip() else []) if isinstance(disq_raw, str) else (
            [str(x) for x in disq_raw if str(x).strip()] if isinstance(disq_raw, (list, tuple, set)) else [str(disq_raw)]
        )
        if isinstance(raw.get("status"), str) and raw["status"].strip():
            return raw["status"].strip().lower(), disq
        flag = next((bool(raw[k]) for k in ("applicable", "supported", "ok", "enabled")
                     if k in raw and raw[k] is not None), None)
        status = ("partial" if disq else "applicable") if flag is True else (
            "disqualified" if flag is False or disq else "applicable"
        )
        return status, disq
    return "unknown", []


def format_feature_matrix(support: dict) -> str:
    """Format an UPPAAL-style pre-flight feature-compatibility matrix across AIRLean engines."""
    sup = dict(support or {})
    emap = sup["engines"] if isinstance(sup.get("engines"), Mapping) else sup
    meta = {"kernel", "engines", "ir_constructs", "constructs", "notes"}
    names = [*CANONICAL_ENGINES, *sorted(str(k) for k in emap if str(k) not in CANONICAL_ENGINES and str(k) not in meta)]
    rows, applicable, disqualified = [], [], []
    for eng in names:
        st, disq = _normalize_engine_support(emap.get(eng))
        if st in ("applicable", "supported", "partial"):
            applicable.append(eng)
        elif st in ("disqualified", "unsupported"):
            disqualified.append(eng)
        rows.append((eng, st, ", ".join(disq) if disq else ("-" if st == "unknown" else "none")))
    ew, sw = max(len("engine"), *(len(r[0]) for r in rows)), max(len("status"), *(len(r[1]) for r in rows))
    hdr = f" ({sup['kernel']})" if sup.get("kernel") else ""
    lines = [
        f"pre-flight feature compatibility matrix{hdr}:",
        f"  {'engine':<{ew}}  {'status':<{sw}}  disqualifying IR constructs",
        f"  {'-' * ew}  {'-' * sw}  {'-' * 27}",
        *(f"  {e:<{ew}}  {st:<{sw}}  {d}" for e, st, d in rows),
        f"summary: {len(applicable)}/{len(rows)} applicable ({', '.join(applicable) or 'none'}); "
        f"disqualified: {', '.join(disqualified) or 'none'}",
    ]
    return "\n".join(lines)


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Run non-tiered diagnostics on a recording.")
    ap.add_argument("recording", type=Path, help="Primary recording JSONL path")
    ap.add_argument("--compare", type=Path, help="Second recording JSONL to check kernel-selection nondeterminism")
    ap.add_argument("--json", action="store_true", help="Emit JSON output")
    args = ap.parse_args(argv)
    diags = diagnose_recording(args.recording, compare_to=args.compare)
    if args.json:
        print(json.dumps({"schema": "airlean-diagnostics", "schema_version": 1, "tiered": False,
                          "diagnostics": [d.to_dict() for d in diags]}, indent=2))
    else:
        print(format_diagnostics(diags))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
