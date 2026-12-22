"""Deterministic sharding and report merging for `airlean analyze --shard I/N` and `airlean merge`."""

from __future__ import annotations

import hashlib
import json
import os
import platform
import re
from collections import Counter
from collections.abc import Iterable
from pathlib import Path
from types import SimpleNamespace

from airlean import errors
from airlean.dispatch import CONFIRMED, DEFINITE, SUSPECT, Dispatch
from airlean.engine.findings import lean_gap
from airlean.engine.pipeline import launch_signature
from airlean.lean import covcheck, verdict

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
        int(f.get("line") or 0),
        f.get("message", ""),
        det.get("rule", ""),
        det.get("code", ""),
    )


def _normalize_finding(f: dict, group: int) -> dict:
    """Ensure every merged finding satisfies `docs/schema/findings-v1.json` required fields."""
    out = dict(f)
    out.setdefault("kind", "unknown")
    out.setdefault("tier", SUSPECT)
    out.setdefault("kernel", "")
    out.setdefault("message", "")
    out["line"] = int(out.get("line") or 0)
    out.setdefault("src", "")
    out.setdefault("thread", None)
    out.setdefault("other_thread", None)
    out.setdefault("address", "")
    out.setdefault("dispatch_origin", "")
    out["details"] = dict(out.get("details") or {})
    out["group"] = group
    return out


def _guard_merged_findings(findings: list[dict], lean_no_checker: Counter[str]) -> list[dict]:
    """Verify every strong (CONFIRMED/DEFINITE) merged finding with Lean `verdictcheck` and
    `findings.lean_gap`."""
    strong_idx = [i for i, f in enumerate(findings) if f.get("tier") in (CONFIRMED, DEFINITE)]
    if not strong_idx:
        return findings
    reqs = [{"op": "guard", "finding": findings[i]} for i in strong_idx]
    answers = verdict.answers("the merge tier guard", reqs)
    out = [dict(f) for f in findings]
    for i, ans in zip(strong_idx, answers):
        why = ans.get("violation")
        f = out[i]
        if why is not None:
            det = dict(f.get("details") or {})
            det["guard_tier"] = f["tier"]
            det["guard_violation"] = why
            f["details"] = det
            f["message"] = f"{f.get('message', '')} [SUSPECT: Lean guard: {why}]".strip()
            f["tier"] = SUSPECT
            lean_no_checker[f"merge-guard: {why}"] += 1
            continue
        det = dict(f.get("details") or {})
        gap = lean_gap(SimpleNamespace(
            kind=f.get("kind", ""),
            tier=f.get("tier", SUSPECT),
            thread=f.get("thread"),
            details=det,
        ))
        if gap is not None:
            was = str(f["tier"])
            det["lean"] = f"no checker: {gap}"
            det["lean_tier"] = was
            f["details"] = det
            f["message"] = f"{f.get('message', '')} [SUSPECT: no Lean checker ({gap}); was {was.upper()}]".strip()
            f["tier"] = SUSPECT
            lean_no_checker[" ".join(str(gap).split())[:120]] += 1
    return out


def _is_suppressed(f: dict) -> bool:
    return bool(f.get("suppressed") or (f.get("details") or {}).get("suppressed"))


def _merge_findings_dicts(all_findings: list[dict], lean_no_checker: Counter[str]) -> list[dict]:
    """Guard all candidate findings in Lean first, then deduplicate keeping the strongest
    Lean-approved tier for each original key (so an invalid CONFIRMED cannot shadow a valid
    DEFINITE or leave a demoted duplicate alongside it)."""
    guarded = _guard_merged_findings(all_findings, lean_no_checker)
    best: dict[tuple, dict] = {}
    for orig, f in zip(all_findings, guarded):
        k = _finding_key(orig)
        cur = best.get(k)
        f_rank = (_TIER_RANK.get(f.get("tier", SUSPECT), 9), _is_suppressed(f))
        if cur is None or f_rank < (_TIER_RANK.get(cur.get("tier", SUSPECT), 9), _is_suppressed(cur)):
            best[k] = dict(f)
    out = list(best.values())
    out.sort(key=lambda f: (
        _TIER_RANK.get(f.get("tier", SUSPECT), 9),
        f.get("kind", ""),
        f.get("kernel", ""),
        int(f.get("line") or 0),
    ))
    return [_normalize_finding(f, idx) for idx, f in enumerate(out, 1)]


def _default_env() -> dict:
    return {
        "python": platform.python_version(),
        "macos": platform.mac_ver()[0] or None,
        "macos_build": None,
        "machine": platform.machine(),
        "gpu": None,
        "metal_compiler": None,
        "xcode": None,
        "airlean_commit": None,
        "libraries": [],
        "recorded": [],
    }


def _merge_channel_note(vals: list[str]) -> str:
    seen: list[str] = []
    for v in vals:
        if v and v not in seen:
            seen.append(v)
    if not seen:
        return ""
    for pref in ("checked", "ran; self-check passed"):
        if pref in seen:
            return pref
    return "; ".join(seen)


def _airlean_version(reports: list[dict]) -> str:
    for r in reports:
        if isinstance(r.get("airlean_version"), str) and r["airlean_version"]:
            return r["airlean_version"]
    try:
        from importlib.metadata import version as _pkg_ver
        return _pkg_ver("airlean")
    except Exception:  # noqa: BLE001
        from airlean import __version__
        return __version__


def merge_json_reports(reports: list[dict], *, fail_on: frozenset[str] = errors.FAIL_ON) -> dict:
    """Merge JSON reports emitted by sharded `airlean analyze --shard I/N --json` runs into
    a `findings-v1.json`-compliant document."""
    if not reports:
        raise ValueError("no shard reports provided to merge")

    findings_in: list[dict] = []
    launches = 0
    unsharded_launches = 0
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
    stats_out: Counter[str] = Counter()
    not_analysed_rows: list[tuple[str, str]] = []
    recording_notes: list[str] = []
    recorder_notes: list[str] = []
    inter_dispatch_vals: list[str] = []
    gpu_validation_vals: list[str] = []
    recorder_counts: dict = {}
    crashed = False
    shards_seen: list[dict] = []
    untrusted_msgs: list[str] = []
    tool_failure_msgs: list[str] = []
    interrupted = False
    kernels_seen: list[dict] = []
    skipped_seen: list[dict] = []

    for rep in reports:
        findings_in.extend(rep.get("findings") or [])
        cov = rep.get("coverage") or {}
        rep_launches = int(cov.get("launches", 0))
        launches += rep_launches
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
        for k, v in (rep.get("stats") or {}).items():
            if isinstance(v, int):
                stats_out[k] += v
        for row in rep.get("not_analysed") or []:
            if isinstance(row, dict) and "kernel" in row and "reason" in row:
                pair = (str(row["kernel"]), str(row["reason"]))
                if pair not in not_analysed_rows:
                    not_analysed_rows.append(pair)
        for note in cov.get("recording") or []:
            if note not in recording_notes:
                recording_notes.append(note)
        for note in cov.get("recorder") or []:
            if note not in recorder_notes:
                recorder_notes.append(note)
        if cov.get("inter_dispatch"):
            inter_dispatch_vals.append(str(cov["inter_dispatch"]))
        if cov.get("gpu_validation"):
            gpu_validation_vals.append(str(cov["gpu_validation"]))
        if isinstance(cov.get("recorder_counts"), dict) and cov["recorder_counts"] and not recorder_counts:
            recorder_counts = dict(cov["recorder_counts"])
        crashed = crashed or bool(cov.get("crashed"))
        if "shard" in rep:
            shards_seen.append(rep["shard"])
        else:
            unsharded_launches += rep_launches
        for kd in rep.get("kernels") or []:
            if kd not in kernels_seen:
                kernels_seen.append(kd)
        for sk in rep.get("skipped") or []:
            if sk not in skipped_seen:
                skipped_seen.append(sk)

        # Read both findings-v1 `exit_code`/`notes` and legacy `status` dict
        ec = rep.get("exit_code")
        notes = [str(n) for n in (rep.get("notes") or [])]
        st = rep.get("status") or {}
        st_tool = set(st.get("tool_failures") or ()) if isinstance(st, dict) else set()
        if ec == errors.TOOL:
            if notes:
                for n in notes:
                    if n not in tool_failure_msgs:
                        tool_failure_msgs.append(n)
            else:
                tool_failure_msgs.append("a shard report exited with tool failure (exit 4)")
        elif ec == errors.UNTRUSTED:
            has_untrusted_signal = bool(
                isinstance(st, dict) and (st.get("interrupted") or st.get("untrusted") or st.get("tool_failures"))
            )
            if notes:
                for n in notes:
                    if "interrupted" in n.lower():
                        interrupted = True
                    if n in st_tool or "tool failure" in n.lower():
                        if n not in tool_failure_msgs:
                            tool_failure_msgs.append(n)
                    elif n not in untrusted_msgs:
                        untrusted_msgs.append(n)
            elif not has_untrusted_signal:
                msg = "a shard report exited with untrusted status (exit 3)"
                if msg not in untrusted_msgs:
                    untrusted_msgs.append(msg)
        else:
            for n in notes:
                if n in st_tool or "tool failure" in n.lower():
                    if n not in tool_failure_msgs:
                        tool_failure_msgs.append(n)
                elif n not in untrusted_msgs:
                    untrusted_msgs.append(n)

        if isinstance(st, dict):
            interrupted = interrupted or bool(st.get("interrupted"))
            for u in st.get("untrusted") or []:
                if u not in untrusted_msgs:
                    untrusted_msgs.append(u)
            for tf in st.get("tool_failures") or []:
                if tf not in tool_failure_msgs:
                    tool_failure_msgs.append(tf)

    # Check shard completeness if shard headers are present
    shard_meta: dict = {"count": len(reports)}
    if shards_seen:
        totals = {int(s["total"]) for s in shards_seen if "total" in s}
        raw_indices = [int(s["index"]) for s in shards_seen if "index" in s]
        indices = sorted(set(raw_indices))
        dups = sorted({i for i in raw_indices if raw_indices.count(i) > 1})
        shard_meta = {"indices": indices, "totals": sorted(totals)}
        if dups:
            untrusted_msgs.append(f"duplicate shard index(es): {dups}")
        if len(totals) != 1:
            untrusted_msgs.append(f"merged shards have mismatched totals: {sorted(totals)}")
        else:
            tot = next(iter(totals))
            bad_indices = sorted(i for i in indices if i < 1 or i > tot)
            if tot < 1:
                untrusted_msgs.append(f"invalid shard total: {tot}")
            if bad_indices:
                untrusted_msgs.append(f"out-of-range shard index(es) {bad_indices} for total {tot}")
            missing = [i for i in range(1, tot + 1) if i not in indices] if tot >= 1 else []
            if missing:
                untrusted_msgs.append(f"missing shard(s) {missing} of {tot}")
                not_analysed["missing shard"] += len(missing)
            # Each shard ran over the full recording with other shards' launches marked filtered
            # (Lean `covcheck.FILTERED == "filtered"`, plus legacy `"filtered out"`).
            if all("total_launches" in s for s in shards_seen):
                total_launches_set = {int(s["total_launches"]) for s in shards_seen}
                if len(total_launches_set) != 1:
                    untrusted_msgs.append(
                        f"merged shards have mismatched total_launches: {sorted(total_launches_set)}"
                    )
                else:
                    rec_launches = int(shards_seen[0]["total_launches"])
                    k = len(shards_seen)
                    launches = rec_launches + unsharded_launches
                    if k > 1:
                        remaining = (k - 1) * rec_launches
                        for filt_key in (covcheck.FILTERED, "filtered out"):
                            if remaining <= 0:
                                break
                            cur = not_analysed.get(filt_key, 0)
                            if cur > 0:
                                take = min(cur, remaining)
                                remaining -= take
                                adj = cur - take
                                if adj <= 0:
                                    not_analysed.pop(filt_key, None)
                                else:
                                    not_analysed[filt_key] = adj
                analysed_count = full + len(sampled) + represented + from_cache + apple_replayed
                if (
                    not missing
                    and not bad_indices
                    and not dups
                    and tot >= 1
                    and len(shards_seen) == len(reports)
                    and len(total_launches_set) == 1
                    and (analysed_count > 0 or launches == 0)
                ):
                    _zero_analysed_re = re.compile(
                        r"^none of the \d+ (?:recorded )?launches (?:was|were) analysed\b"
                    )
                    untrusted_msgs = [
                        u for u in untrusted_msgs
                        if not _zero_analysed_re.search(u) and not u.startswith("all launches were filtered")
                    ]

    analysed_total = full + len(sampled) + represented + from_cache + apple_replayed
    if launches > 0 and analysed_total == 0:
        msg_none = f"none of the {launches} launches in the merged shards were analysed"
        if not any("none of the" in u for u in untrusted_msgs):
            untrusted_msgs.append(msg_none)

    merged_findings = _merge_findings_dicts(findings_in, lean_no_checker)
    tier_counts = Counter(f.get("tier", SUSPECT) for f in merged_findings)
    active_tiers = Counter(
        f.get("tier", SUSPECT) for f in merged_findings
        if not _is_suppressed(f)
    )

    all_notes: list[str] = []
    for m in tool_failure_msgs + untrusted_msgs:
        if m not in all_notes:
            all_notes.append(m)

    # Exit-code precedence (docs/usage.md#exit-codes): FINDINGS (1) > TOOL (4) > UNTRUSTED (3) > OK (0)
    if any(active_tiers.get(t, 0) for t in fail_on):
        exit_code = errors.FINDINGS
    elif tool_failure_msgs:
        exit_code = errors.TOOL
    elif interrupted or untrusted_msgs:
        exit_code = errors.UNTRUSTED
    else:
        exit_code = errors.OK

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
        "lean_no_checker": dict(sorted(lean_no_checker.items())),
        "inter_dispatch": _merge_channel_note(inter_dispatch_vals),
        "gpu_validation": _merge_channel_note(gpu_validation_vals),
        "recording": recording_notes,
        "recorder": recorder_notes,
        "recorder_counts": recorder_counts,
    }
    if crashed:
        cov_out["crashed"] = True

    env = next((r["environment"] for r in reports if isinstance(r.get("environment"), dict)), None) or _default_env()
    cwd = next((r["cwd"] for r in reports if isinstance(r.get("cwd"), str)), None) or os.getcwd()

    out: dict = {
        "schema": "airlean-findings",
        "schema_version": 1,
        "airlean_version": _airlean_version(reports),
        "environment": env,
        "cwd": cwd,
        "exit_code": exit_code,
        "notes": all_notes,
        "stats": dict(sorted(stats_out.items())),
        "coverage": cov_out,
        "findings": merged_findings,
        "not_analysed": [{"kernel": k, "reason": r} for k, r in not_analysed_rows],
        "summary": {
            "total": len(merged_findings),
            CONFIRMED: tier_counts.get(CONFIRMED, 0),
            DEFINITE: tier_counts.get(DEFINITE, 0),
            SUSPECT: tier_counts.get(SUSPECT, 0),
        },
        "shards": shard_meta,
    }
    if kernels_seen:
        out["kernels"] = kernels_seen
    if skipped_seen:
        out["skipped"] = skipped_seen
    if interrupted or untrusted_msgs or tool_failure_msgs:
        out["status"] = {
            "interrupted": interrupted,
            "untrusted": untrusted_msgs,
            **({"tool_failures": tool_failure_msgs} if tool_failure_msgs else {}),
        }
    return out


def merge_json_files(paths: Iterable[str | Path], out_path: str | Path | None = None, *,
                     fail_on: frozenset[str] = errors.FAIL_ON) -> dict:
    """Load shard JSON files, merge them, and optionally write the merged report."""
    reports = [json.loads(Path(p).read_text()) for p in paths]
    merged = merge_json_reports(reports, fail_on=fail_on)
    if out_path is not None:
        Path(out_path).write_text(json.dumps(merged, indent=2) + "\n")
    return merged


__all__ = [
    "merge_json_files",
    "merge_json_reports",
    "parse_shard",
    "partition_dispatches",
    "shard_of_dispatch",
]
