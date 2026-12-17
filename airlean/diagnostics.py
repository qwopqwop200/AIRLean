"""Non-tiered operational diagnostics (B14, B10, B11, I12).

This module reports diagnostic signals that sit outside AIRLean's tiered bug verdicts:
- B14 (`kernel-selection-nondeterminism`): two recordings of the same workload select
  different kernel variants, sequences, or dispatch counts.
- B10 (`gpu-timeout`): a recorded program triggered a Metal command-buffer timeout
  (`MTLCommandBufferErrorTimeout`, code 2) or left committed command buffers uncompleted.
- B11 (`resource-growth`): live Metal buffer count or bytes grow without bound across
  dispatches in a recording (missing releases / allocator retention).
- I12 (`zero-work-dispatch`, `threadgroup-underutilization`, `command-buffer-fragmentation`):
  factual operational observations about empty launches, SIMD-unaligned threadgroups, and
  highly fragmented command buffers.

Diagnostics are NEVER assigned a bug tier (`DEFINITE`, `CONFIRMED`, `SUSPECT`) and never
cause `airlean` to report a tiered finding or change an exit code.
"""
from __future__ import annotations

import argparse
import json
from collections import Counter
from dataclasses import dataclass, field
from pathlib import Path
from typing import Optional, Sequence

from .dispatch import Dispatch, load_jsonl
from .hazard.trace import events_path, load_traces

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


# --------------------------------------------------------------------------- B14

def kernel_selection_nondeterminism(
    rec_a: Path | str | Sequence[Dispatch],
    rec_b: Path | str | Sequence[Dispatch],
) -> list[Diagnostic]:
    """Compare kernel selection across two recordings of the same workload (B14)."""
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


# --------------------------------------------------------------------------- B10

def _load_meta_rows(rec_path: Path) -> list[dict]:
    meta = Path(str(rec_path) + ".meta.jsonl")
    if not meta.exists():
        return []
    rows: list[dict] = []
    for line in meta.read_text(errors="replace").splitlines():
        line = line.strip()
        if not line:
            continue
        try:
            obj = json.loads(line)
        except json.JSONDecodeError:
            continue
        if isinstance(obj, dict):
            rows.append(obj)
    return rows


def gpu_timeout_diagnostics(rec_path: Path | str) -> list[Diagnostic]:
    """Attribute program-induced GPU command-buffer timeouts from events and meta logs (B10)."""
    rec = Path(rec_path)
    evp = events_path(rec)
    diags: list[Diagnostic] = []

    seq_kernel: dict[tuple[int, int], str] = {}
    if rec.exists() and rec.stat().st_size > 0:
        for d in load_jsonl(rec):
            if d.seq is not None:
                seq_kernel[(int(d.pid or 0), int(d.seq))] = d.kernel

    # Also read optional inline "kernel" labels from raw dispatch event lines.
    raw_cb_kernels: dict[tuple[int, int], list[str]] = {}
    if evp.exists():
        for line in evp.read_text(errors="replace").splitlines():
            line = line.strip()
            if not line:
                continue
            try:
                ev = json.loads(line)
            except json.JSONDecodeError:
                continue
            if isinstance(ev, dict) and ev.get("ev") == "dispatch" and ev.get("cb") is not None:
                kname = ev.get("kernel")
                if kname:
                    raw_cb_kernels.setdefault((int(ev.get("pid", 0)), int(ev["cb"])), []).append(str(kname))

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
                kernels = cb_kernels.get(cb_id) or raw_cb_kernels.get((tr.pid, cb_id), [])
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


# --------------------------------------------------------------------------- B11

def resource_growth_diagnostics(
    rec_path: Path | str,
    *,
    min_dispatches: int = 8,
    min_net_buffers: int = 8,
    min_growth_ratio: float = 1.5,
) -> list[Diagnostic]:
    """Detect unbounded Metal buffer growth across dispatches from `.events.jsonl` (B11)."""
    rec = Path(rec_path)
    evp = events_path(rec)
    if not evp.exists():
        return []

    diags: list[Diagnostic] = []
    # Group raw events by pid (default 0) so multi-process recordings are tracked cleanly.
    by_pid: dict[int, list[dict]] = {}
    for line in evp.read_text(errors="replace").splitlines():
        line = line.strip()
        if not line:
            continue
        try:
            ev = json.loads(line)
        except json.JSONDecodeError:
            continue
        if isinstance(ev, dict):
            pid = int(ev.get("pid", 0))
            by_pid.setdefault(pid, []).append(ev)

    for pid, events in sorted(by_pid.items()):
        live: dict[int, int] = {}  # uid -> byte length
        created = 0
        released = 0
        peak_count = 0
        peak_bytes = 0
        samples_count: list[int] = []
        samples_bytes: list[int] = []

        for ev in events:
            kind = ev.get("ev")
            if kind == "buffer":
                uid = ev.get("uid")
                if uid is not None:
                    length = int(ev.get("len", ev.get("size", 0)) or 0)
                    if uid not in live:
                        created += 1
                    live[uid] = length
                    if len(live) > peak_count:
                        peak_count = len(live)
                    cur_bytes = sum(live.values())
                    if cur_bytes > peak_bytes:
                        peak_bytes = cur_bytes
            elif kind == "buffer_free" or (kind == "release" and ev.get("how", "free") == "free"):
                uid = ev.get("uid")
                if uid in live:
                    del live[uid]
                    released += 1
            elif kind == "dispatch":
                samples_count.append(len(live))
                samples_bytes.append(sum(live.values()))

        n_disp = len(samples_count)
        final_count = len(live)
        final_bytes = sum(live.values())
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


# --------------------------------------------------------------------------- I12 safe operational diagnostics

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
    """Report dispatches whose threads_per_threadgroup is a non-multiple of SIMD width (32) with
    >50% lane underutilization (excluding trivial 1D dispatches smaller than one SIMD group)."""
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
    compare_to: Optional[Path | str] = None,
) -> list[Diagnostic]:
    """Run all non-tiered diagnostics on `rec_path` (and optional `compare_to` recording)."""
    diags: list[Diagnostic] = []
    diags.extend(gpu_timeout_diagnostics(rec_path))
    diags.extend(resource_growth_diagnostics(rec_path))
    rec = Path(rec_path)
    if rec.exists() and rec.stat().st_size > 0:
        ds = load_jsonl(rec)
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


def main(argv: Optional[list[str]] = None) -> int:
    ap = argparse.ArgumentParser(description="Run non-tiered diagnostics (B14, B10, B11) on a recording.")
    ap.add_argument("recording", type=Path, help="Primary recording JSONL path")
    ap.add_argument("--compare", type=Path, help="Second recording JSONL to check kernel-selection nondeterminism")
    ap.add_argument("--json", action="store_true", help="Emit JSON output")
    args = ap.parse_args(argv)
    diags = diagnose_recording(args.recording, compare_to=args.compare)
    if args.json:
        print(json.dumps({"tiered": False, "diagnostics": [d.to_dict() for d in diags]}, indent=2))
    else:
        print(format_diagnostics(diags))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
