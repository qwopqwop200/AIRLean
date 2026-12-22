"""Second-run re-recording of generated-byte SUSPECT signatures.

When stage B reports a SUSPECT finding on a launch whose inputs were not exact (e.g. dropped
by snapshot budget, dedupe, or `--no-snapshot`), `rerecord_suspects` re-runs the program once
with snapshots forced for those kernels (`MTLREC_KEEP_KERNELS`, unlimited budget/dedupe). Only
launches in the second run whose `launch_signature` matches a target signature AND whose inputs
are exact are re-analysed through stage B and Lean verdict guards: real bugs promote to
DEFINITE, generated-byte artefacts disappear, and mismatched signatures are ignored."""
from __future__ import annotations

from pathlib import Path

from airlean import analyze
from airlean.dispatch import DEFINITE, SUSPECT
from airlean.engine.pipeline import apple_origin, cap_apple, code_id, label_owners, launch_signature, tag_code


def generated_suspect_dispatches(res: analyze.Analysis, ds: list) -> dict:
    """`launch_signature -> [Finding]` for non-Apple stage B/C SUSPECT findings whose witness
    launch lacked exact inputs."""
    by_key = {d.key(): d for d in ds}
    out: dict = {}
    for f in res.findings:
        det = f.details or {}
        if f.tier != SUSPECT or det.get("apple_code") or det.get("suppressed"):
            continue
        if det.get("source", "sem") not in ("sem", "symb"):
            continue
        d = by_key.get(f.witness)
        if d is None or analyze._inputs_exact(d):
            continue
        out.setdefault(launch_signature(d), []).append(f)
    return out


def rerecord_and_recheck(cmd, res: analyze.Analysis, ds: list, rec_path: str, a, opts) -> None:
    """Re-record `cmd` forcing snapshots for generated-byte SUSPECT kernels and re-analyse
    matched exact-input signatures in place on `res`."""
    from airlean import cli
    from airlean.engine.findings import guard_tiers, label_known
    from airlean.record.recorder import RecorderError, record

    targets = generated_suspect_dispatches(res, ds)
    if not targets:
        return
    kernels = sorted({fs[0].kernel for fs in targets.values()})
    p = Path(rec_path)
    rec2 = p.with_name(p.stem + "-rerecord.jsonl")
    print(f"re-recording {len(targets)} generated-input SUSPECT signature(s) "
          f"({', '.join(kernels[:3])}{', ...' if len(kernels) > 3 else ''}) with forced snapshots")
    try:
        try:
            ds2 = record(cmd, str(rec2), snapshot=True, check=False, tee=False, timeout=a.timeout,
                         partial=True, dedupe_n=0, max_bytes=0, keep_kernels=kernels,
                         resign_copy=bool(getattr(a, "resign_copy", False)),
                         env={"MTLREC_TORCH_MODE": "0"} if getattr(a, "no_torch_mode", False) else None)
        except RecorderError:
            res.stats["rerecord:recorder-error"] += 1
            return
        st2 = record.last_status
        if st2 is not None and not st2.ok():
            res.stats["rerecord:program-failed"] += 1
            return
        matched: dict = {}
        for d2 in ds2:
            sig = launch_signature(d2)
            if sig in targets and analyze._inputs_exact(d2) and sig not in matched:
                matched[sig] = d2
        if not matched:
            res.stats["rerecord:no-sig-match"] += 1
            return
        res.stats["rerecord:matched-sigs"] += len(matched)
        sub_opts = analyze.Options(gpu=False, sem=True, hazard=False, symb=opts.symb,
                                   triage=False, workers=1 if len(matched) <= 2 else opts.workers,
                                   only={d.key() for d in matched.values()},
                                   preview=opts.preview, canaries=False,
                                   sem_time_limit=opts.sem_time_limit,
                                   threadgroups=opts.threadgroups, cache=False)
        sub = analyze.run_pipeline(ds2, str(rec2) if rec2.is_file() else None, sub_opts)
        if sub.status.tool_failures:
            res.status.tool_failures += sub.status.tool_failures
            return

        # Group new findings by matched launch signature
        by_key2 = {d.key(): launch_signature(d) for d in matched.values()}
        new_by_sig: dict = {sig: [] for sig in matched}
        for f in sub.findings:
            sig = by_key2.get(f.witness)
            if sig in new_by_sig:
                new_by_sig[sig].append(f)

        matched_triples = {(d.kernel, d.pid, d.seq) for d in matched.values()}
        incomplete_keys = {
            (x[0], x[1], x[2])
            for x in (*sub.coverage.time_limited, *sub.coverage.sampled)
            if isinstance(x, (tuple, list)) and len(x) >= 3
        }
        unmatched_incomplete = bool(
            (sub.coverage.time_limited or sub.coverage.sampled)
            and not (incomplete_keys & matched_triples)
        )
        non_filtered_na = any(
            v for k, v in sub.coverage.not_analysed.items() if k != analyze.FILTERED
        )
        global_incomplete = bool(
            sub.status.interrupted
            or unmatched_incomplete
            or non_filtered_na
            or sub.not_analysed
            or any(sub.coverage.lean_cannot_check.values())
            or any(sub.coverage.lean_no_checker.values())
        )
        complete_sigs = {
            sig for sig, d2 in matched.items()
            if not (global_incomplete or (d2.kernel, d2.pid, d2.seq) in incomplete_keys)
        }
        incomplete_count = len(matched) - len(complete_sigs)
        if incomplete_count:
            res.stats["rerecord:incomplete"] += incomplete_count
        if not complete_sigs:
            return

        drop_ids = {id(f) for sig in complete_sigs for f in targets[sig]}
        kept = [f for f in res.findings if id(f) not in drop_ids]
        added = []
        for sig in complete_sigs:
            fs_new = new_by_sig[sig]
            d2 = matched[sig]
            for f in fs_new:
                f.details = dict(f.details or {}, rerecorded=True)
            tag_code(fs_new, d2)
            added += fs_new
            if any(f.tier == DEFINITE for f in fs_new):
                res.stats["rerecord:promoted"] += 1
            elif not fs_new:
                res.stats["rerecord:dismissed"] += 1

        apple = {d.key(): why for d in matched.values() if (why := apple_origin(d))}
        label_owners(added, {d.key(): d for d in matched.values()})
        label_known(added)
        analyze.anchor(added, lambda f: sub.air.get((f.kernel, (f.details or {}).get("code"))))
        cap_apple(added, apple)
        all_fs = kept + added
        res.findings = guard_tiers(all_fs, res.stats)
        res.air.update(sub.air)
        for d2 in matched.values():
            res.kernels = sorted(set(res.kernels) | {(d2.kernel, code_id(d2))}, key=str)
    finally:
        if not getattr(a, "keep", False):
            for fp in cli.recording_files(rec2):
                fp.unlink(missing_ok=True)
