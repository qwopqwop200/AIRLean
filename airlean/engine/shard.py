"""Deterministic sharding and report merging (`airlean analyze --shard` / `airlean merge`)."""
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
from airlean.lean import corecmd, covcheck, verdict

_TIER_RANK = {CONFIRMED: 0, DEFINITE: 1, SUSPECT: 2}
_ZERO_ANALYSED_RE = re.compile(r"^none of the \d+ (?:recorded )?launches (?:was|were) analysed\b")


def parse_shard(spec: str) -> tuple[int, int]:
    parts = spec.strip().split("/")
    if len(parts) != 2 or not parts[0].isdigit() or not parts[1].isdigit():
        raise ValueError(f"invalid --shard {spec!r}: expected I/N (1-based, e.g. 1/4)")
    idx, total = int(parts[0]), int(parts[1])
    if total < 1 or idx < 1 or idx > total:
        raise ValueError(f"invalid --shard {spec!r}: require 1 <= I <= N and N >= 1")
    return idx, total


def shard_of_dispatch(d: Dispatch, total: int) -> int:
    if total <= 1:
        return 1
    return (int.from_bytes(hashlib.sha256(repr(launch_signature(d)).encode()).digest()[:8], "little") % total) + 1


def partition_dispatches(ds: Iterable[Dispatch], index: int, total: int) -> list[Dispatch]:
    return list(ds) if total <= 1 else [d for d in ds if shard_of_dispatch(d, total) == index]


def _finding_key(f: dict) -> tuple:
    det = f.get("details") or {}
    return (f.get("kind", ""), f.get("kernel", ""), int(f.get("line") or 0),
            f.get("message", ""), det.get("rule", ""), det.get("code", ""))


def _normalize_finding(f: dict, group: int) -> dict:
    return {"kind": "unknown", "tier": SUSPECT, "kernel": "", "message": "", "src": "",
            "thread": None, "other_thread": None, "address": "", "dispatch_origin": "", **f,
            "line": int(f.get("line") or 0), "details": dict(f.get("details") or {}), "group": group}


def _guard_merged_findings(findings: list[dict], lean_no_checker: Counter[str]) -> list[dict]:
    strong_idx = [i for i, f in enumerate(findings) if f.get("tier") in (CONFIRMED, DEFINITE)]
    if not strong_idx:
        return findings
    answers = verdict.answers("the merge tier guard", [{"op": "guard", "finding": findings[i]} for i in strong_idx])
    out = [dict(f) for f in findings]
    for i, ans in zip(strong_idx, answers):
        why, f = ans.get("violation"), out[i]
        det = dict(f.get("details") or {})
        if why is not None:
            det.update(guard_tier=f["tier"], guard_violation=why)
            f.update(details=det, message=f"{f.get('message', '')} [SUSPECT: Lean guard: {why}]".strip(), tier=SUSPECT)
            lean_no_checker[f"merge-guard: {why}"] += 1
        elif (gap := lean_gap(SimpleNamespace(kind=f.get("kind", ""), tier=f.get("tier", SUSPECT),
                                              thread=f.get("thread"), details=det))) is not None:
            was = str(f["tier"])
            det.update(lean=f"no checker: {gap}", lean_tier=was)
            f.update(details=det, tier=SUSPECT,
                     message=f"{f.get('message', '')} [SUSPECT: no Lean checker ({gap}); was {was.upper()}]".strip())
            lean_no_checker[" ".join(str(gap).split())[:120]] += 1
    return out


def _is_suppressed(f: dict) -> bool:
    return bool(f.get("suppressed") or (f.get("details") or {}).get("suppressed"))


def _merge_findings_dicts(all_findings: list[dict], lean_no_checker: Counter[str]) -> list[dict]:
    """Guard candidate findings in Lean, then deduplicate and sort via Lean `enginecmd shard_merge`."""
    if not all_findings:
        return []
    guarded = _guard_merged_findings(all_findings, lean_no_checker)
    tagged = [
        {"kind": o.get("kind") or "", "tier": g.get("tier") or SUSPECT, "kernel": o.get("kernel") or "",
         "line": int(o.get("line") or 0), "message": o.get("message") or "",
         "rule": (o.get("details") or {}).get("rule") or "", "code": (o.get("details") or {}).get("code") or "",
         "suppressed": _is_suppressed(g), "dispatch_origin": str(idx)}
        for idx, (o, g) in enumerate(zip(all_findings, guarded))
    ]
    merged = corecmd.ask("enginecmd", "shard_merge", reports=[{"findings": tagged}])["report"]["findings"]
    return [_normalize_finding(guarded[int(rf["dispatch_origin"])], int(rf["group"])) for rf in merged]


def _default_env() -> dict:
    return {"python": platform.python_version(), "macos": platform.mac_ver()[0] or None, "macos_build": None,
            "machine": platform.machine(), "gpu": None, "metal_compiler": None, "xcode": None,
            "airlean_commit": None, "libraries": [], "recorded": []}


def _merge_channel_note(vals: list[str]) -> str:
    seen = list(dict.fromkeys(v for v in vals if v))
    return next((p for p in ("checked", "ran; self-check passed") if p in seen), "; ".join(seen))


def _airlean_version(reports: list[dict]) -> str:
    if v := next((r["airlean_version"] for r in reports if isinstance(r.get("airlean_version"), str)
                  and r["airlean_version"]), None):
        return v
    try:
        from importlib.metadata import version as _pkg_ver
        return _pkg_ver("airlean")
    except Exception:  # noqa: BLE001
        from airlean import __version__
        return __version__


def _uniq(items: Iterable) -> list:
    out: list = []
    for x in items:
        if x not in out:
            out.append(x)
    return out


def merge_json_reports(reports: list[dict], *, fail_on: frozenset[str] = errors.FAIL_ON) -> dict:
    """Merge sharded `airlean analyze --shard I/N --json` reports via Lean `enginecmd shard_merge`."""
    if not reports:
        raise ValueError("no shard reports provided to merge")
    lean_cov = corecmd.ask("enginecmd", "shard_merge",
                           reports=[{"coverage": r.get("coverage") or {}} for r in reports],
                           fail_on=sorted(fail_on))["report"]
    cov_sum = lean_cov["coverage"]
    not_analysed = Counter({k: int(v) for k, v in (lean_cov.get("stop_reasons") or {}).items()})
    cov_maps = {k: Counter() for k in ("apple_not_replayed", "replay_failed", "lean_cannot_check", "lean_no_checker")}
    stats_out: Counter[str] = Counter()
    findings_in, sampled, time_limited, not_analysed_rows = [], [], [], []
    rec_notes, rcdr_notes, id_vals, gv_vals = [], [], [], []
    shards_seen, untrusted_msgs, tool_msgs, kernels_seen, skipped_seen = [], [], [], [], []
    recorder_counts, unsharded_launches, crashed, interrupted = {}, 0, False, False

    for rep in reports:
        findings_in.extend(rep.get("findings") or [])
        cov = rep.get("coverage") or {}
        sampled.extend(cov.get("sampled") or [])
        time_limited.extend(cov.get("time_limited") or [])
        for name, ctr in cov_maps.items():
            ctr.update({k: int(v) for k, v in (cov.get(name) or {}).items()})
        stats_out.update({k: v for k, v in (rep.get("stats") or {}).items() if isinstance(v, int)})
        not_analysed_rows.extend((str(r["kernel"]), str(r["reason"])) for r in (rep.get("not_analysed") or [])
                                 if isinstance(r, dict) and "kernel" in r and "reason" in r)
        rec_notes.extend(cov.get("recording") or [])
        rcdr_notes.extend(cov.get("recorder") or [])
        if cov.get("inter_dispatch"):
            id_vals.append(str(cov["inter_dispatch"]))
        if cov.get("gpu_validation"):
            gv_vals.append(str(cov["gpu_validation"]))
        if isinstance(cov.get("recorder_counts"), dict) and cov["recorder_counts"] and not recorder_counts:
            recorder_counts = dict(cov["recorder_counts"])
        crashed |= bool(cov.get("crashed"))
        shards_seen.append(rep["shard"]) if "shard" in rep else None
        if "shard" not in rep:
            unsharded_launches += int(cov.get("launches", 0))
        kernels_seen.extend(rep.get("kernels") or [])
        skipped_seen.extend(rep.get("skipped") or [])

        ec, notes = rep.get("exit_code"), [str(n) for n in (rep.get("notes") or [])]
        st = rep.get("status") if isinstance(rep.get("status"), dict) else {}
        st_tool = set(st.get("tool_failures") or ())
        if ec == errors.TOOL:
            tool_msgs.extend(notes or ["a shard report exited with tool failure (exit 4)"])
        else:
            if ec == errors.UNTRUSTED and not notes and not any(st.get(k) for k in ("interrupted", "untrusted",
                                                                                    "tool_failures")):
                untrusted_msgs.append("a shard report exited with untrusted status (exit 3)")
            for n in notes:
                interrupted |= (ec == errors.UNTRUSTED and "interrupted" in n.lower())
                (tool_msgs if (n in st_tool or "tool failure" in n.lower()) else untrusted_msgs).append(n)
        interrupted |= bool(st.get("interrupted"))
        untrusted_msgs.extend(st.get("untrusted") or [])
        tool_msgs.extend(st.get("tool_failures") or [])

    untrusted_msgs, tool_msgs = _uniq(untrusted_msgs), _uniq(tool_msgs)
    launches, full = int(cov_sum["launches"]), int(cov_sum["full"])
    generated, represented = int(cov_sum["generated_inputs"]), int(cov_sum["represented"])
    from_cache, apple_replayed = int(cov_sum["from_cache"]), int(cov_sum["apple_replayed"])
    analysed_total = full + len(sampled) + represented + from_cache + apple_replayed

    shard_meta: dict = {"count": len(reports)}
    if shards_seen:
        totals = {int(s["total"]) for s in shards_seen if "total" in s}
        raw_idx = [int(s["index"]) for s in shards_seen if "index" in s]
        indices, dups = sorted(set(raw_idx)), sorted({i for i in raw_idx if raw_idx.count(i) > 1})
        shard_meta = {"indices": indices, "totals": sorted(totals)}
        if dups:
            untrusted_msgs.append(f"duplicate shard index(es): {dups}")
        if len(totals) != 1:
            untrusted_msgs.append(f"merged shards have mismatched totals: {sorted(totals)}")
        else:
            tot = next(iter(totals))
            bad = sorted(i for i in indices if i < 1 or i > tot)
            missing = [i for i in range(1, tot + 1) if i not in indices] if tot >= 1 else []
            if tot < 1:
                untrusted_msgs.append(f"invalid shard total: {tot}")
            if bad:
                untrusted_msgs.append(f"out-of-range shard index(es) {bad} for total {tot}")
            if missing:
                untrusted_msgs.append(f"missing shard(s) {missing} of {tot}")
                not_analysed["missing shard"] += len(missing)
            if all("total_launches" in s for s in shards_seen):
                tl_set = {int(s["total_launches"]) for s in shards_seen}
                if len(tl_set) != 1:
                    untrusted_msgs.append(f"merged shards have mismatched total_launches: {sorted(tl_set)}")
                else:
                    rec_l = int(shards_seen[0]["total_launches"])
                    launches, rem = rec_l + unsharded_launches, (len(shards_seen) - 1) * rec_l
                    for fk in (covcheck.FILTERED, "filtered out"):
                        if (take := min(not_analysed.get(fk, 0), rem)) > 0:
                            rem -= take
                            if not_analysed[fk] - take <= 0:
                                not_analysed.pop(fk, None)
                            else:
                                not_analysed[fk] -= take
                if (not missing and not bad and not dups and tot >= 1 and len(shards_seen) == len(reports)
                        and len(tl_set) == 1 and (analysed_total > 0 or launches == 0)):
                    untrusted_msgs = [u for u in untrusted_msgs if not _ZERO_ANALYSED_RE.search(u)
                                      and not u.startswith("all launches were filtered")]

    if launches > 0 and analysed_total == 0 and not any("none of the" in u for u in untrusted_msgs):
        untrusted_msgs.append(f"none of the {launches} launches in the merged shards were analysed")

    merged_findings = _merge_findings_dicts(findings_in, cov_maps["lean_no_checker"])
    tier_counts = Counter(f.get("tier", SUSPECT) for f in merged_findings)
    active_tiers = Counter(f.get("tier", SUSPECT) for f in merged_findings if not _is_suppressed(f))
    exit_code = (errors.FINDINGS if any(active_tiers.get(t, 0) for t in fail_on) else
                 errors.TOOL if tool_msgs else errors.UNTRUSTED if (interrupted or untrusted_msgs) else errors.OK)

    out: dict = {
        "schema": "airlean-findings", "schema_version": 1, "airlean_version": _airlean_version(reports),
        "environment": next((r["environment"] for r in reports if isinstance(r.get("environment"), dict)), None)
        or _default_env(),
        "cwd": next((r["cwd"] for r in reports if isinstance(r.get("cwd"), str)), None) or os.getcwd(),
        "exit_code": exit_code, "notes": _uniq(tool_msgs + untrusted_msgs),
        "stats": dict(sorted(stats_out.items())),
        "coverage": {
            "launches": launches, "full": full, "sampled": sampled, "time_limited": time_limited,
            "generated_inputs": generated, "represented": represented, "from_cache": from_cache,
            "apple_replayed": apple_replayed, "not_analysed": dict(sorted(not_analysed.items())),
            **{k: dict(sorted(v.items())) for k, v in cov_maps.items()},
            "inter_dispatch": _merge_channel_note(id_vals), "gpu_validation": _merge_channel_note(gv_vals),
            "recording": _uniq(rec_notes), "recorder": _uniq(rcdr_notes),
            "recorder_counts": recorder_counts, **({"crashed": True} if crashed else {}),
        },
        "findings": merged_findings,
        "not_analysed": [{"kernel": k, "reason": r} for k, r in _uniq(not_analysed_rows)],
        "summary": {
            "total": len(merged_findings), CONFIRMED: tier_counts.get(CONFIRMED, 0),
            DEFINITE: tier_counts.get(DEFINITE, 0), SUSPECT: tier_counts.get(SUSPECT, 0),
        },
        "shards": shard_meta,
        **({"kernels": _uniq(kernels_seen)} if kernels_seen else {}),
        **({"skipped": _uniq(skipped_seen)} if skipped_seen else {}),
        **({"status": {"interrupted": interrupted, "untrusted": untrusted_msgs,
                       **({"tool_failures": tool_msgs} if tool_msgs else {})}}
           if (interrupted or untrusted_msgs or tool_msgs) else {}),
    }
    return out


def merge_json_files(paths: Iterable[str | Path], out_path: str | Path | None = None, *,
                     fail_on: frozenset[str] = errors.FAIL_ON) -> dict:
    merged = merge_json_reports([json.loads(Path(p).read_text()) for p in paths], fail_on=fail_on)
    if out_path is not None:
        Path(out_path).write_text(json.dumps(merged, indent=2) + "\n")
    return merged


__all__ = ["merge_json_files", "merge_json_reports", "parse_shard", "partition_dispatches", "shard_of_dispatch"]
