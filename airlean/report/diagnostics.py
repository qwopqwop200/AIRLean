"""Non-tiered operational diagnostics.

This module reports diagnostic signals that sit outside AIRLean's tiered bug verdicts:
- `kernel-selection-nondeterminism`: two recordings of the same workload select
  different kernel variants, sequences, or dispatch counts.
- `gpu-timeout`: a recorded program triggered a Metal command-buffer timeout
  (`MTLCommandBufferErrorTimeout`, code 2) or left committed command buffers uncompleted.
- `resource-growth`: live Metal buffer count or bytes grow without bound across
  dispatches in a recording (missing releases / allocator retention).
- `zero-work-dispatch`, `threadgroup-underutilization`, `command-buffer-fragmentation`:
  factual operational observations about empty launches, SIMD-unaligned threadgroups, and
  highly fragmented command buffers.

Diagnostics are NEVER assigned a bug tier (`DEFINITE`, `CONFIRMED`, `SUSPECT`) and never
cause `airlean` to report a tiered finding or change an exit code.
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

from airlean.dispatch import Dispatch, load_jsonl
from airlean.hazard.trace import events_path, load_traces

MTL_COMMAND_BUFFER_ERROR_TIMEOUT = 2


@dataclass(frozen=True)
class Diagnostic:
    """One non-tiered diagnostic observation."""

    channel: str
    summary: str
    details: dict = field(default_factory=dict)

    def to_dict(self) -> dict:
        return {
            "channel": self.channel,
            "tiered": False,
            "summary": self.summary,
            "details": self.details,
        }


def _as_dispatches(rec: Path | str | Sequence[Dispatch]) -> list[Dispatch]:
    if isinstance(rec, (Path, str)):
        return load_jsonl(Path(rec))
    return list(rec)


# --------------------------------------------------------------------------- kernel-selection-nondeterminism

def kernel_selection_nondeterminism(
    rec_a: Path | str | Sequence[Dispatch],
    rec_b: Path | str | Sequence[Dispatch],
) -> list[Diagnostic]:
    """Compare kernel selection across two recordings of the same workload."""
    da = _as_dispatches(rec_a)
    db = _as_dispatches(rec_b)
    seq_a = [d.kernel for d in da]
    seq_b = [d.kernel for d in db]
    cnt_a = Counter(seq_a)
    cnt_b = Counter(seq_b)

    diags: list[Diagnostic] = []
    if seq_a != seq_b:
        first_diff = None
        for i in range(min(len(seq_a), len(seq_b))):
            if seq_a[i] != seq_b[i]:
                first_diff = {
                    "index": i,
                    "run_a": seq_a[i],
                    "run_b": seq_b[i],
                }
                break
        added = sorted(k for k in cnt_b if k not in cnt_a)
        removed = sorted(k for k in cnt_a if k not in cnt_b)
        count_diffs = {
            k: {"run_a": cnt_a.get(k, 0), "run_b": cnt_b.get(k, 0)}
            for k in sorted(set(cnt_a) | set(cnt_b))
            if cnt_a.get(k, 0) != cnt_b.get(k, 0)
        }
        diags.append(Diagnostic(
            channel="kernel-selection-nondeterminism",
            summary=(
                f"kernel selection differed between runs "
                f"({len(seq_a)} vs {len(seq_b)} dispatches, {len(count_diffs)} kernel count diff(s))"
            ),
            details={
                "dispatches_a": len(seq_a),
                "dispatches_b": len(seq_b),
                "first_sequence_diff": first_diff,
                "only_in_a": removed,
                "only_in_b": added,
                "count_diffs": count_diffs,
            },
        ))
        return diags

    # Same kernel sequence; check if launch geometry drifted for the same selected kernel.
    geom_diffs = []
    for i, (a, b) in enumerate(zip(da, db)):
        if a.grid != b.grid or a.threads_per_threadgroup != b.threads_per_threadgroup:
            geom_diffs.append({
                "index": i,
                "kernel": a.kernel,
                "grid_a": list(a.grid),
                "grid_b": list(b.grid),
                "tptg_a": list(a.threads_per_threadgroup),
                "tptg_b": list(b.threads_per_threadgroup),
            })
    if geom_diffs:
        diags.append(Diagnostic(
            channel="kernel-selection-nondeterminism",
            summary=f"launch geometry differed for {len(geom_diffs)} dispatch(es) with identical kernel order",
            details={"geometry_diffs": geom_diffs[:20], "total_geometry_diffs": len(geom_diffs)},
        ))
    return diags


# --------------------------------------------------------------------------- gpu-timeout

def _iter_jsonl_dicts(path: Path):
    with path.open("r", encoding="utf-8", errors="replace") as fh:
        for line in fh:
            s = line.strip()
            if not s:
                continue
            try:
                obj = json.loads(s)
            except json.JSONDecodeError:
                continue
            if isinstance(obj, dict):
                yield obj


def _load_meta_rows(rec_path: Path) -> list[dict]:
    meta = Path(str(rec_path) + ".meta.jsonl")
    if not meta.exists():
        return []
    return list(_iter_jsonl_dicts(meta))


def gpu_timeout_diagnostics(
    rec_path: Path | str,
    *,
    dispatches: list | None = None,
    raw_cb_kernels: dict[tuple[int, int], list[str]] | None = None,
) -> list[Diagnostic]:
    """Attribute program-induced GPU command-buffer timeouts from events and meta logs."""
    rec = Path(rec_path)
    evp = events_path(rec)
    diags: list[Diagnostic] = []

    seq_kernel: dict[tuple[int, int], str] = {}
    ds_list = dispatches
    if ds_list is None and rec.exists() and rec.stat().st_size > 0:
        ds_list = load_jsonl(rec)
    for d in (ds_list or ()):
        if d.seq is not None:
            seq_kernel[(int(d.pid or 0), int(d.seq))] = d.kernel

    # Also read optional inline "kernel" labels from raw dispatch event lines.
    if evp.exists():
        cb_inline = raw_cb_kernels
        if cb_inline is None:
            cb_inline = {}
            for ev in _iter_jsonl_dicts(evp):
                if ev.get("ev") == "dispatch" and ev.get("cb") is not None:
                    kname = ev.get("kernel")
                    if kname:
                        cb_inline.setdefault((int(ev.get("pid", 0) or 0), int(ev["cb"])), []).append(str(kname))

        traces = load_traces(evp)
        for tr in traces.values():
            cb_kernels: dict[int, list[str]] = {}
            for op in tr.ops:
                if op.kind == "dispatch" and op.cb is not None:
                    kname = seq_kernel.get((tr.pid, op.seq)) if op.seq is not None else None
                    if kname:
                        cb_kernels.setdefault(op.cb, []).append(kname)

            for cb_id, info in sorted(tr.cbs.items()):
                code = info.get("code")
                err = str(info.get("error") or "")
                low_err = err.lower()
                is_timeout = (
                    code == MTL_COMMAND_BUFFER_ERROR_TIMEOUT
                    or "timeout" in low_err
                    or "timed out" in low_err
                    or "hung" in low_err
                )
                kernels = cb_kernels.get(cb_id) or cb_inline.get((tr.pid, cb_id), [])
                if is_timeout:
                    diags.append(Diagnostic(
                        channel="gpu-timeout",
                        summary=(
                            f"command buffer {cb_id} timed out on GPU "
                            f"(code={code}, {len(kernels)} dispatch(es))"
                        ),
                        details={
                            "pid": tr.pid,
                            "cb": cb_id,
                            "code": code,
                            "error": err,
                            "kernels": kernels,
                            "encoder_info": info.get("encoder_info", []),
                        },
                    ))
                elif info.get("commit") is not None and info.get("complete") is None:
                    diags.append(Diagnostic(
                        channel="gpu-timeout",
                        summary=(
                            f"committed command buffer {cb_id} never completed before recording ended "
                            f"({len(kernels)} dispatch(es))"
                        ),
                        details={
                            "pid": tr.pid,
                            "cb": cb_id,
                            "status": "uncompleted",
                            "kernels": kernels,
                        },
                    ))

    # Also check recorder meta notes for process-level timeouts / unwaited exits.
    for row in _load_meta_rows(rec):
        phase = str(row.get("phase") or "")
        if row.get("timed_out") or phase in ("timeout", "gpu-timeout"):
            diags.append(Diagnostic(
                channel="gpu-timeout",
                summary=f"recorded program timed out ({phase or 'meta'})",
                details={"meta": row},
            ))
    return diags


# --------------------------------------------------------------------------- resource-growth

def _scan_events_stream(evp: Path) -> tuple[dict[tuple[int, int], list[str]], dict[int, dict]]:
    """Single streaming pass over `.events.jsonl` collecting inline dispatch kernels and
    incremental per-pid buffer-growth state (O(1) per event, no full-file buffering)."""
    raw_cb_kernels: dict[tuple[int, int], list[str]] = {}
    states: dict[int, dict] = {}
    for ev in _iter_jsonl_dicts(evp):
        pid = int(ev.get("pid", 0) or 0)
        kind = ev.get("ev")
        st = states.get(pid)
        if st is None:
            st = {
                "live": {},
                "live_bytes": 0,
                "created": 0,
                "released": 0,
                "peak_count": 0,
                "peak_bytes": 0,
                "samples_count": [],
                "samples_bytes": [],
            }
            states[pid] = st
        if kind == "buffer":
            uid = ev.get("uid")
            if uid is not None:
                length = int(ev.get("len", ev.get("size", 0)) or 0)
                live = st["live"]
                prev = live.get(uid)
                if prev is None:
                    st["created"] += 1
                    st["live_bytes"] += length
                else:
                    st["live_bytes"] += length - prev
                live[uid] = length
                if len(live) > st["peak_count"]:
                    st["peak_count"] = len(live)
                if st["live_bytes"] > st["peak_bytes"]:
                    st["peak_bytes"] = st["live_bytes"]
        elif kind == "buffer_free" or (kind == "release" and ev.get("how", "free") == "free"):
            uid = ev.get("uid")
            live = st["live"]
            if uid in live:
                st["live_bytes"] -= live.pop(uid)
                st["released"] += 1
        elif kind == "dispatch":
            st["samples_count"].append(len(st["live"]))
            st["samples_bytes"].append(st["live_bytes"])
            if ev.get("cb") is not None and ev.get("kernel"):
                raw_cb_kernels.setdefault((pid, int(ev["cb"])), []).append(str(ev["kernel"]))
    return raw_cb_kernels, states


def _resource_growth_from_states(
    states: dict[int, dict],
    *,
    min_dispatches: int,
    min_net_buffers: int,
    min_growth_ratio: float,
) -> list[Diagnostic]:
    diags: list[Diagnostic] = []
    for pid, st in sorted(states.items()):
        live = st["live"]
        created = st["created"]
        released = st["released"]
        peak_count = st["peak_count"]
        peak_bytes = st["peak_bytes"]
        samples_count = st["samples_count"]
        samples_bytes = st["samples_bytes"]

        n_disp = len(samples_count)
        final_count = len(live)
        final_bytes = st["live_bytes"]
        if n_disp < min_dispatches or final_count < min_net_buffers:
            continue

        mid = n_disp // 2
        first_mean = sum(samples_count[:mid]) / max(mid, 1)
        second_mean = sum(samples_count[mid:]) / max(n_disp - mid, 1)
        first_bytes = sum(samples_bytes[:mid]) / max(mid, 1)
        second_bytes = sum(samples_bytes[mid:]) / max(n_disp - mid, 1)

        count_ratio = second_mean / max(first_mean, 1.0)
        bytes_ratio = second_bytes / max(first_bytes, 1.0)
        near_peak = final_count >= int(peak_count * 0.8)

        if near_peak and (count_ratio >= min_growth_ratio or bytes_ratio >= min_growth_ratio):
            diags.append(Diagnostic(
                channel="resource-growth",
                summary=(
                    f"live Metal buffers grew from {first_mean:.1f} to {second_mean:.1f} "
                    f"across {n_disp} dispatches ({created} created, {released} released, "
                    f"{final_count} live / {final_bytes} bytes at end)"
                ),
                details={
                    "pid": pid,
                    "dispatches": n_disp,
                    "created_buffers": created,
                    "released_buffers": released,
                    "peak_live_buffers": peak_count,
                    "final_live_buffers": final_count,
                    "peak_live_bytes": peak_bytes,
                    "final_live_bytes": final_bytes,
                    "first_half_mean_buffers": round(first_mean, 2),
                    "second_half_mean_buffers": round(second_mean, 2),
                    "count_growth_ratio": round(count_ratio, 2),
                    "bytes_growth_ratio": round(bytes_ratio, 2),
                },
            ))
    return diags


def resource_growth_diagnostics(
    rec_path: Path | str,
    *,
    min_dispatches: int = 8,
    min_net_buffers: int = 8,
    min_growth_ratio: float = 1.5,
) -> list[Diagnostic]:
    """Detect unbounded Metal buffer growth across dispatches from `.events.jsonl`."""
    rec = Path(rec_path)
    evp = events_path(rec)
    if not evp.exists():
        return []
    _, states = _scan_events_stream(evp)
    return _resource_growth_from_states(
        states,
        min_dispatches=min_dispatches,
        min_net_buffers=min_net_buffers,
        min_growth_ratio=min_growth_ratio,
    )


# --------------------------------------------------------------------------- operational diagnostics

def zero_work_dispatch_diagnostics(rec: Path | str | Sequence[Dispatch]) -> list[Diagnostic]:
    """Report dispatches launched with a zero grid or threadgroup dimension (factual no-ops)."""
    ds = _as_dispatches(rec)
    zeros = [
        {"seq": d.seq, "kernel": d.kernel, "grid": list(d.grid),
         "threads_per_threadgroup": list(d.threads_per_threadgroup)}
        for d in ds
        if 0 in d.grid or 0 in d.threads_per_threadgroup
    ]
    if not zeros:
        return []
    return [Diagnostic(
        channel="zero-work-dispatch",
        summary=f"{len(zeros)} dispatch(es) launched with a zero grid or threadgroup dimension",
        details={"count": len(zeros), "samples": zeros[:20]},
    )]


def threadgroup_underutilization_diagnostics(
    rec: Path | str | Sequence[Dispatch],
    *,
    simd_width: int = 32,
    min_dispatches: int = 4,
) -> list[Diagnostic]:
    """Report dispatches whose threads_per_threadgroup is a non-multiple of SIMD width (32) and
    whose tail SIMD group has <= 50% active lanes (excluding trivial dispatches smaller than
    two SIMD groups total or at most one SIMD group per threadgroup)."""
    ds = _as_dispatches(rec)
    under = []
    for d in ds:
        tx, ty, tz = d.threads_per_threadgroup
        tptg = tx * ty * tz
        gx, gy, gz = d.threads_per_grid()
        total = gx * gy * gz
        if tptg <= 0 or total < simd_width * 2:
            continue
        rem = tptg % simd_width
        if rem != 0 and tptg > simd_width and rem <= simd_width // 2:
            wasted_ratio = (simd_width - rem) / (tptg + (simd_width - rem))
            under.append({
                "seq": d.seq, "kernel": d.kernel,
                "threads_per_threadgroup": [tx, ty, tz],
                "tptg_size": tptg, "simd_rem": rem,
                "wasted_lane_fraction": round(wasted_ratio, 3),
            })
    if len(under) < min_dispatches:
        return []
    return [Diagnostic(
        channel="threadgroup-underutilization",
        summary=(
            f"{len(under)} dispatch(es) use threadgroup sizes not aligned to SIMD width {simd_width} "
            f"(tail SIMD group <= {simd_width // 2} active lanes)"
        ),
        details={"count": len(under), "simd_width": simd_width, "samples": under[:20]},
    )]


def command_buffer_fragmentation_diagnostics(
    rec: Path | str | Sequence[Dispatch],
    *,
    min_command_buffers: int = 16,
    max_dispatches_per_cb: float = 1.2,
) -> list[Diagnostic]:
    """Report recordings with many tiny command buffers (<= 1.2 dispatches/CB on average)."""
    ds = _as_dispatches(rec)
    cb_counts: Counter = Counter()
    for d in ds:
        if d.command_buffer:
            cb_counts[(d.pid, d.epoch, d.command_buffer)] += 1
    n_cb = len(cb_counts)
    if n_cb < min_command_buffers:
        return []
    total_d = sum(cb_counts.values())
    avg = total_d / n_cb
    if avg > max_dispatches_per_cb:
        return []
    single_cb = sum(1 for c in cb_counts.values() if c == 1)
    return [Diagnostic(
        channel="command-buffer-fragmentation",
        summary=(
            f"{n_cb} command buffers hold {total_d} dispatches "
            f"(avg {avg:.2f}/CB; {single_cb} single-dispatch CBs)"
        ),
        details={
            "command_buffers": n_cb,
            "dispatches": total_d,
            "avg_dispatches_per_cb": round(avg, 3),
            "single_dispatch_cbs": single_cb,
        },
    )]


def diagnose_recording(
    rec_path: Path | str,
    *,
    compare_to: Path | str | None = None,
) -> list[Diagnostic]:
    """Run all non-tiered diagnostics on `rec_path` (and optional `compare_to` recording)."""
    diags: list[Diagnostic] = []
    rec = Path(rec_path)
    ds = load_jsonl(rec) if (rec.exists() and rec.stat().st_size > 0) else []
    evp = events_path(rec)
    raw_cb_kernels: dict[tuple[int, int], list[str]] | None = None
    growth_states: dict[int, dict] | None = None
    if evp.exists():
        raw_cb_kernels, growth_states = _scan_events_stream(evp)
    diags.extend(gpu_timeout_diagnostics(rec_path, dispatches=ds, raw_cb_kernels=raw_cb_kernels))
    if growth_states is not None:
        diags.extend(_resource_growth_from_states(
            growth_states, min_dispatches=8, min_net_buffers=8, min_growth_ratio=1.5
        ))
    if ds:
        diags.extend(zero_work_dispatch_diagnostics(ds))
        diags.extend(threadgroup_underutilization_diagnostics(ds))
        diags.extend(command_buffer_fragmentation_diagnostics(ds))
    if compare_to is not None:
        diags.extend(kernel_selection_nondeterminism(rec_path, compare_to))
    return diags


def format_diagnostics(diags: list[Diagnostic]) -> str:
    """Human-readable summary of non-tiered operational diagnostics."""
    if not diags:
        return "diagnostics: none (non-tiered)"
    lines = [f"diagnostics: {len(diags)} note(s) (non-tiered, exit status unchanged)"]
    for d in diags:
        lines.append(f"  [{d.channel}] {d.summary}")
    return "\n".join(lines)


# --------------------------------------------------------------------------- VerCors-style no-progress stall watchdog

DEFAULT_STALL_THRESHOLD_S = 10.0


def stall_breadcrumb(
    stage: str,
    elapsed_s: float,
    scope_frames: list[str],
    extra: dict | None = None,
) -> dict:
    """Emit a VerCors-style non-tiered operational breadcrumb for a stalled analysis phase.

    Always sets `kind="no-progress-stall"` and `tiered=False`; never emits a bug tier.
    """
    frames = [str(f) for f in scope_frames]
    trail = " > ".join(frames) if frames else str(stage)
    elapsed = round(max(0.0, float(elapsed_s)), 3)
    details = {
        "stage": str(stage),
        "elapsed_s": elapsed,
        "scope_frames": frames,
        "breadcrumb": trail,
        **(dict(extra) if isinstance(extra, Mapping) else {}),
    }
    return {
        "kind": "no-progress-stall",
        "channel": "no-progress-stall",
        "tiered": False,
        "stage": str(stage),
        "elapsed_s": elapsed,
        "scope_frames": frames,
        "breadcrumb": trail,
        "summary": f"no progress in {stage} for {elapsed:.1f}s at {trail}",
        "details": details,
    }


class NoProgressWatchdog:
    """VerCors-style 10s no-progress stall detector with hierarchical scope breadcrumbs.

    Tracks the last progress timestamp and current scope stack. Whenever `check()` observes
    elapsed time >= `stall_threshold_s` (default 10.0s), it emits a non-tiered
    `kind="no-progress-stall"` breadcrumb diagnostic (at most once per `repeat_interval_s`).
    """

    def __init__(
        self,
        stage: str,
        *,
        stall_threshold_s: float = DEFAULT_STALL_THRESHOLD_S,
        repeat_interval_s: float | None = None,
        clock: Callable[[], float] = time.monotonic,
        on_stall: Callable[[dict], None] | None = None,
    ) -> None:
        if stall_threshold_s <= 0:
            raise ValueError("stall_threshold_s must be positive")
        self.stage = str(stage)
        self.stall_threshold_s = float(stall_threshold_s)
        self.repeat_interval_s = (
            float(repeat_interval_s) if repeat_interval_s is not None else float(stall_threshold_s)
        )
        self._clock = clock
        self._on_stall = on_stall
        self._scope_frames: list[str] = []
        self._last_progress_t: float = float(self._clock())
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
        """Record forward progress and reset the stall timer."""
        if stage is not None:
            self.stage = str(stage)
        self._last_progress_t = float(self._clock())
        self._last_emit_t = None

    def elapsed_s(self) -> float:
        return max(0.0, float(self._clock()) - self._last_progress_t)

    def check(self, *, stage: str | None = None, extra: dict | None = None) -> dict | None:
        """Check whether no-progress time has reached `stall_threshold_s`; emit breadcrumb if so."""
        now = float(self._clock())
        elapsed = max(0.0, now - self._last_progress_t)
        if elapsed < self.stall_threshold_s:
            return None
        if self._last_emit_t is not None and (now - self._last_emit_t) < self.repeat_interval_s:
            return None
        cur_stage = str(stage) if stage is not None else self.stage
        crumb = stall_breadcrumb(cur_stage, elapsed, self._scope_frames, extra=extra)
        self._last_emit_t = now
        self.breadcrumbs.append(crumb)
        if self._on_stall is not None:
            self._on_stall(crumb)
        return crumb

    def to_diagnostics(self) -> list[Diagnostic]:
        return [
            Diagnostic(
                channel="no-progress-stall",
                summary=b["summary"],
                details=b["details"],
            )
            for b in self.breadcrumbs
        ]


# --------------------------------------------------------------------------- UPPAAL-style feature compatibility matrix

CANONICAL_ENGINES: tuple[str, ...] = ("stageB", "stageC", "prove", "overflow", "nan")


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
        return "disqualified", [raw] if low not in ("no", "false", "disqualified", "unsupported") else []
    if isinstance(raw, Mapping):
        disq_raw = (
            raw.get("disqualifiers")
            or raw.get("disqualifying_constructs")
            or raw.get("unsupported")
            or raw.get("reasons")
            or raw.get("blockers")
            or []
        )
        if isinstance(disq_raw, str):
            disq = [disq_raw] if disq_raw.strip() else []
        elif isinstance(disq_raw, (list, tuple, set)):
            disq = [str(x) for x in disq_raw if str(x).strip()]
        else:
            disq = [str(disq_raw)]

        status_raw = raw.get("status")
        if isinstance(status_raw, str) and status_raw.strip():
            status = status_raw.strip().lower()
        else:
            flag = None
            for key in ("applicable", "supported", "ok", "enabled"):
                if key in raw and raw[key] is not None:
                    flag = bool(raw[key])
                    break
            if flag is True:
                status = "partial" if disq else "applicable"
            elif flag is False:
                status = "disqualified"
            else:
                status = "disqualified" if disq else "applicable"
        return status, disq
    return "unknown", []


def format_feature_matrix(support: dict) -> str:
    """Format an UPPAAL-style pre-flight feature-compatibility matrix across AIRLean engines.

    Always displays the five core engines (`stageB`, `stageC`, `prove`, `overflow`, `nan`) plus
    any additional engine entries present in `support`, listing applicability status and
    disqualifying IR constructs. Non-tiered informational summary only.
    """
    sup = dict(support or {})
    engines_map = sup.get("engines") if isinstance(sup.get("engines"), Mapping) else sup
    meta_keys = {"kernel", "engines", "ir_constructs", "constructs", "notes"}
    extra_engines = sorted(
        str(k) for k in engines_map if str(k) not in CANONICAL_ENGINES and str(k) not in meta_keys
    )
    engine_names = [*CANONICAL_ENGINES, *extra_engines]

    rows: list[tuple[str, str, str]] = []
    applicable: list[str] = []
    disqualified: list[str] = []
    for eng in engine_names:
        status, disq = _normalize_engine_support(engines_map.get(eng))
        if status in ("applicable", "supported", "partial"):
            applicable.append(eng)
        elif status in ("disqualified", "unsupported"):
            disqualified.append(eng)
        disq_str = ", ".join(disq) if disq else ("-" if status == "unknown" else "none")
        rows.append((eng, status, disq_str))

    eng_w = max(len("engine"), *(len(r[0]) for r in rows))
    st_w = max(len("status"), *(len(r[1]) for r in rows))
    hdr_kernel = f" ({sup['kernel']})" if sup.get("kernel") else ""
    lines = [
        f"pre-flight feature compatibility matrix{hdr_kernel}:",
        f"  {'engine':<{eng_w}}  {'status':<{st_w}}  disqualifying IR constructs",
        f"  {'-' * eng_w}  {'-' * st_w}  {'-' * 27}",
    ]
    for eng, status, disq_str in rows:
        lines.append(f"  {eng:<{eng_w}}  {status:<{st_w}}  {disq_str}")

    app_text = ", ".join(applicable) if applicable else "none"
    disq_text = ", ".join(disqualified) if disqualified else "none"
    lines.append(
        f"summary: {len(applicable)}/{len(rows)} applicable ({app_text}); disqualified: {disq_text}"
    )
    return "\n".join(lines)


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Run non-tiered diagnostics on a recording.")
    ap.add_argument("recording", type=Path, help="Primary recording JSONL path")
    ap.add_argument("--compare", type=Path, help="Second recording JSONL to check kernel-selection nondeterminism")
    ap.add_argument("--json", action="store_true", help="Emit JSON output")
    args = ap.parse_args(argv)
    diags = diagnose_recording(args.recording, compare_to=args.compare)
    if args.json:
        print(json.dumps({
            "schema": "airlean-diagnostics",
            "schema_version": 1,
            "tiered": False,
            "diagnostics": [d.to_dict() for d in diags],
        }, indent=2))
    else:
        print(format_diagnostics(diags))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
