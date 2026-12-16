"""Deterministic sharding and report merging for `airlean analyze --shard I/N` and `airlean merge`."""

from __future__ import annotations

import hashlib
import json
from collections import Counter
from pathlib import Path
from typing import Iterable

from .dispatch import CONFIRMED, DEFINITE, SUSPECT, Dispatch
from .pipeline import launch_signature

_TIER_RANK = {CONFIRMED: 0, DEFINITE: 1, SUSPECT: 2}


def parse_shard(spec: str) -> tuple[int, int]:
    """Parse a 1-based shard specification `'I/N'` into `(index, total)`."""
    parts = spec.strip().split("/")
    if len(parts) != 2 or not parts[0].isdigit() or not parts[1].isdigit():
        raise ValueError(f"invalid --shard {spec!r}: expected I/N (1-based, e.g. 1/4)")
    idx, total = int(parts[0]), int(parts[1])
    if total < 1 or idx < 1 or idx > total:
        raise ValueError(f"invalid --shard {spec!r}: require 1 <= I <= N and N >= 1")
    return idx, total


def shard_of_dispatch(d: Dispatch, total: int) -> int:
    """Return a deterministic 1-based shard index `1..total` for dispatch `d`.

    Grouping by `launch_signature(d)` keeps identical launch signatures in the
    same shard so deduplication and `represented` coverage stay exact across shards.
    """
    if total <= 1:
        return 1
    sig = repr(launch_signature(d)).encode("utf-8")
    digest = hashlib.sha256(sig).digest()
    val = int.from_bytes(digest[:8], "little")
    return (val % total) + 1


def partition_dispatches(ds: Iterable[Dispatch], index: int, total: int) -> list[Dispatch]:
    """Return the subset of `ds` assigned to shard `index` of `total`."""
    if total <= 1:
        return list(ds)
    return [d for d in ds if shard_of_dispatch(d, total) == index]


def _finding_key(f: dict) -> tuple:
    det = f.get("details") or {}
    return (
        f.get("kind", ""),
        f.get("kernel", ""),
        f.get("line", 0),
        f.get("message", ""),
        det.get("rule", ""),
    )


def _merge_findings_dicts(all_findings: list[dict]) -> list[dict]:
    """Deduplicate JSON findings keeping the strongest tier for each key."""
    best: dict[tuple, dict] = {}
    for f in all_findings:
        k = _finding_key(f)
        cur = best.get(k)
        if cur is None or _TIER_RANK.get(f.get("tier", SUSPECT), 9) < _TIER_RANK.get(cur.get("tier", SUSPECT), 9):
            best[k] = dict(f)
    out = list(best.values())
    out.sort(key=lambda f: (
        _TIER_RANK.get(f.get("tier", SUSPECT), 9),
        f.get("kind", ""),
        f.get("kernel", ""),
        f.get("line", 0),
    ))
    return out


def merge_json_reports(reports: list[dict]) -> dict:
    """Merge JSON reports emitted by sharded `airlean analyze --shard I/N --json` runs."""
    if not reports:
        raise ValueError("no shard reports provided to merge")

    findings_in: list[dict] = []
    launches = 0
    full = 0
    generated = 0
    represented = 0
    from_cache = 0
    apple_replayed = 0
    sampled: list[dict] = []
    time_limited: list[dict] = []
    not_analysed: Counter[str] = Counter()
    apple_not_replayed: Counter[str] = Counter()
    replay_failed: Counter[str] = Counter()
    lean_cannot_check: Counter[str] = Counter()
    lean_no_checker: Counter[str] = Counter()
    recording_notes: list[str] = []
    recorder_notes: list[str] = []
    crashed = False
    shards_seen: list[dict] = []
    untrusted_msgs: list[str] = []
    interrupted = False

    for rep in reports:
        findings_in.extend(rep.get("findings") or [])
        cov = rep.get("coverage") or {}
        launches += int(cov.get("launches", 0))
        full += int(cov.get("full", 0))
        generated += int(cov.get("generated_inputs", 0))
        represented += int(cov.get("represented", 0))
        from_cache += int(cov.get("from_cache", 0))
        apple_replayed += int(cov.get("apple_replayed", 0))
        sampled.extend(cov.get("sampled") or [])
        time_limited.extend(cov.get("time_limited") or [])
        for k, v in (cov.get("not_analysed") or {}).items():
            not_analysed[k] += int(v)
        for k, v in (cov.get("apple_not_replayed") or {}).items():
            apple_not_replayed[k] += int(v)
        for k, v in (cov.get("replay_failed") or {}).items():
            replay_failed[k] += int(v)
        for k, v in (cov.get("lean_cannot_check") or {}).items():
            lean_cannot_check[k] += int(v)
        for k, v in (cov.get("lean_no_checker") or {}).items():
            lean_no_checker[k] += int(v)
        for note in cov.get("recording") or []:
            if note not in recording_notes:
                recording_notes.append(note)
        for note in cov.get("recorder") or []:
            if note not in recorder_notes:
                recorder_notes.append(note)
        crashed = crashed or bool(cov.get("crashed"))
        if "shard" in rep:
            shards_seen.append(rep["shard"])
        st = rep.get("status") or {}
        if isinstance(st, dict):
            interrupted = interrupted or bool(st.get("interrupted"))
            for u in st.get("untrusted") or []:
                if u not in untrusted_msgs:
                    untrusted_msgs.append(u)

    # Check shard completeness if shard headers are present
    shard_meta: dict = {"count": len(reports)}
    if shards_seen:
        totals = {int(s["total"]) for s in shards_seen if "total" in s}
        indices = sorted({int(s["index"]) for s in shards_seen if "index" in s})
        shard_meta = {"indices": indices, "totals": sorted(totals)}
        if len(totals) != 1:
            untrusted_msgs.append(f"merged shards have mismatched totals: {sorted(totals)}")
        else:
            tot = next(iter(totals))
            missing = [i for i in range(1, tot + 1) if i not in indices]
            if missing:
                untrusted_msgs.append(f"missing shard(s) {missing} of {tot}")
                not_analysed["missing shard"] += len(missing)
            # Each shard ran over the full recording with other shards' launches marked "filtered out".
            # When combining k shards of the same recording, normalize launches and filtered-out counts.
            if all("total_launches" in s for s in shards_seen):
                rec_launches = int(shards_seen[0]["total_launches"])
                k = len(shards_seen)
                launches = rec_launches
                if k > 1 and not_analysed.get("filtered out", 0) > 0:
                    adj = not_analysed["filtered out"] - (k - 1) * rec_launches
                    if adj <= 0:
                        not_analysed.pop("filtered out", None)
                    else:
                        not_analysed["filtered out"] = adj
                # An individual shard that received 0 launches had all launches filtered out;
                # clear that per-shard untrusted message when all shards are present.
                if not missing:
                    untrusted_msgs = [u for u in untrusted_msgs if "filtered out" not in u and "none of the" not in u]

    merged_findings = _merge_findings_dicts(findings_in)
    tier_counts = Counter(f.get("tier", SUSPECT) for f in merged_findings)

    cov_out: dict = {
        "launches": launches,
        "full": full,
        "sampled": sampled,
        "time_limited": time_limited,
        "generated_inputs": generated,
        "represented": represented,
        "from_cache": from_cache,
        "apple_replayed": apple_replayed,
        "not_analysed": dict(sorted(not_analysed.items())),
        "apple_not_replayed": dict(sorted(apple_not_replayed.items())),
        "replay_failed": dict(sorted(replay_failed.items())),
        "lean_cannot_check": dict(sorted(lean_cannot_check.items())),
        "recording": recording_notes,
        "recorder": recorder_notes,
    }
    if crashed:
        cov_out["crashed"] = True

    out: dict = {
        "format": reports[0].get("format", "airlean-report"),
        "findings": merged_findings,
        "summary": {
            "total": len(merged_findings),
            CONFIRMED: tier_counts.get(CONFIRMED, 0),
            DEFINITE: tier_counts.get(DEFINITE, 0),
            SUSPECT: tier_counts.get(SUSPECT, 0),
        },
        "coverage": cov_out,
        "shards": shard_meta,
    }
    if interrupted or untrusted_msgs:
        out["status"] = {"interrupted": interrupted, "untrusted": untrusted_msgs}
    return out


def merge_json_files(paths: Iterable[str | Path], out_path: str | Path | None = None) -> dict:
    """Load shard JSON files, merge them, and optionally write the merged report."""
    reports = [json.loads(Path(p).read_text()) for p in paths]
    merged = merge_json_reports(reports)
    if out_path is not None:
        Path(out_path).write_text(json.dumps(merged, indent=2) + "\n")
    return merged
