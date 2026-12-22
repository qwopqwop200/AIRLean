"""Known-bug regression (`airlean dev regress`): does AIRLean find, unaided, bugs that were fixed
upstream after the installed library version?

For every workload in airlean.dev.workloads_{mlx,torch}:
  1. record it with the installed library (buggy version)  -> out/recordings/regress/<lib>/<name>.jsonl
     (--reuse: use an existing recording, also from the legacy out/regress/ location)
  2. analyse it with stage A (GPU) and/or stage B (AIR interpreter)
       bug workloads the sanitizer is expected to catch  -> must report CONFIRMED/DEFINITE
       controls (fixed long ago / healthy paths)          -> must report nothing
       bug workloads only the fuzzer can see (accuracy)   -> informational
  3. with --fixed-air (MLX): stage B again on the same dispatches, using the AIR of a fixed build
     (e.g. `head`, built by `airlean setup --mlx-air head`)  -> must report nothing
Results: out/results/regress/results.json.  Exit status 1 if any expectation failed, else 4 if
a workload could not be recorded. An unknown --only name or --fixed-air version is a usage error.

The committed, GPU-free subset of this is tests/targets/test_regression_known.py.
"""
from __future__ import annotations

import json
import sys
import time
from pathlib import Path

from airlean.errors import RunStatus, UsageError, check_names, exit_code
from airlean.paths import CACHE, find_recording, mlx_air_dir, recordings, results

# Workloads whose bug a sanitizer stage (GPU validation / interpreter / launch check) must find
# (BUGS.md section B). The others (expm1 accuracy, shifts) are numeric bugs: fuzzer territory.
SANITIZER_FINDS = {
    "mlx": {"layer_norm_short_rows", "layer_norm_short_rows_vjp", "fft_partial_threadgroup",
            "cumsum_sliced_axis", "conv1d_large_filter_input_grad", "conv2d_partial_out_channels",
            "sort_multiblock_rows", "softmax_many_rows"},
    "torch": {"int8pack_mm_large_m"},
}


def _bugs(findings):
    from airlean.dispatch import CONFIRMED, DEFINITE
    return [f for f in findings if f.tier in (CONFIRMED, DEFINITE)]


def _fmt(f):
    src = (f.details or {}).get("source", "sem")
    return f"[{f.tier}] {f.kind} @ {f.kernel}:{f.line} ({src}) {f.message[:110]}"


def _analyze_fixed_air(ds, rec, fixed_index, *, sem_time_limit: float, status: RunStatus, label: str) -> list:
    from collections import Counter

    from airlean.analyze import _cap_untested_builds, _run_builds, certificates, launches_file
    from airlean.dispatch import finding_order
    from airlean.engine.findings import gate_preview, guard_tiers
    from airlean.engine.pipeline import analyze_all, apple_origin, cap_apple, summarize, tag_code
    from airlean.engine.runopts import SemOptions
    from airlean.engine.verify import lean_replay, replayed
    from airlean.lean import seal

    stats: Counter = Counter()
    tool_failures: list[str] = []
    apple = {d.key(): why for d in ds if (why := apple_origin(d))}
    with seal.session() as seal_log:
        reps = analyze_all(ds, fixed_index, prefer_index=True, options=SemOptions(time_limit=sem_time_limit))
        for r in reps:
            tag_code(r.findings, r.dispatch)
            cap_apple(r.findings, apple)
        findings = summarize(reps)["findings"]
        if fs := [f for f in findings if replayed(f)]:
            with launches_file(rec, ds, {f.witness for f in fs}) as path:
                lean_replay(fs, certificates(fs, ds, ds, reps, path, keep=replayed), stats, tool_failures)
        cap_apple(findings, apple)
        _cap_untested_builds(findings, _run_builds(rec, False))
        gate_preview(findings, False)
        findings = guard_tiers(sorted(findings, key=finding_order), stats)
        seal.verify_seals(findings, seal_log)
    status.tool_failures += [f"{label} (fixed-air): {x}" for x in tool_failures]
    return findings


def run(lib: str = "all", *, only=None, controls: bool = True, reuse: bool = False,
        gpu: bool = True, sem: bool = True, fixed_air: str | None = None, repeats: int = 3,
        sem_time_limit: float = 180, workers: int = 8, python: str | None = None) -> int:
    from airlean.analyze import Options, run_pipeline
    from airlean.dispatch import load_jsonl
    from airlean.engine.pipeline import AirIndex
    from airlean.record.recorder import record

    rows, failed, status = [], 0, RunStatus()
    libs = ["mlx", "torch"] if lib == "all" else [lib]
    mods = {L: __import__(f"airlean.dev.workloads_{L}", fromlist=["script"]) for L in libs}
    sets = {L: [("bug", m.WORKLOADS)] + ([("control", m.CONTROLS)] if controls else [])
            for L, m in mods.items()}
    check_names("workload", only or (), {e[0] for s in sets.values() for _, es in s for e in es})
    fixed_index = None
    if fixed_air and "mlx" in libs:
        d = Path(fixed_air) if Path(fixed_air).is_dir() else mlx_air_dir(fixed_air)
        if not d.is_dir():
            built = sorted(p.parent.name[4:] for p in CACHE.glob("air/mlx-*/ll"))
            raise UsageError(f"--fixed-air {fixed_air}: {d} not found (build it with `airlean "
                             f"setup --mlx-air {fixed_air}`); built: {', '.join(built) or 'none'}")
        fixed_index = AirIndex([d])
    for L in libs:
        mod = mods[L]
        for kind, entries in sets[L]:
            for name, pr, code in entries:
                if only and name not in only:
                    continue
                t0 = time.time()
                row = dict(lib=L, name=name, pr=pr, kind=kind)
                rec = find_recording("regress", L, f"{name}.jsonl")
                try:
                    if reuse and rec.exists():
                        ds = load_jsonl(str(rec))
                    else:
                        rec = recordings("regress", L, f"{name}.jsonl")
                        ds = record(mod.script(code), str(rec), snapshot=True, python=python)
                except Exception as e:  # noqa: BLE001
                    row["error"] = f"record: {str(e)[-300:]}"
                    rows.append(row)
                    print(f"ERROR  {L}:{name}: {row['error']}", flush=True)
                    status.tool_failures.append(f"{L}:{name} could not be recorded")
                    continue
                row["recording"] = str(rec)
                row["dispatches"] = len(ds)
                res = run_pipeline(ds, rec, Options(gpu=gpu, sem=sem, repeats=repeats,
                                                    sem_time_limit=sem_time_limit, workers=workers))
                status.tool_failures += [f"{L}:{name}: {x}" for x in res.status.tool_failures]
                status.untrusted += [f"{L}:{name}: {x}" for x in res.status.untrusted]
                bugs = _bugs(res.findings)
                row["buggy"] = [_fmt(f) for f in bugs]
                row["stats"] = dict(res.stats)
                if kind == "control":
                    expect = "none"
                elif name in SANITIZER_FINDS.get(L, ()):
                    expect = "bug"
                else:
                    expect = "info"
                row["expect"] = expect
                ok = (bool(bugs) if expect == "bug" else not bugs if expect == "none" else True)
                if fixed_index is not None and L == "mlx" and kind == "bug":
                    fixed_findings = _analyze_fixed_air(ds, rec, fixed_index, sem_time_limit=sem_time_limit,
                                                        status=status, label=f"{L}:{name}")
                    fb = _bugs(fixed_findings)
                    row["fixed"] = [_fmt(f) for f in fb]
                    if expect == "bug" and fb:
                        ok = False
                row["ok"] = ok
                row["seconds"] = round(time.time() - t0, 1)
                failed += not ok
                verdict = "PASS" if ok else "FAIL"
                if expect == "info":
                    verdict = "INFO"
                print(f"{verdict:5s}  {L}:{name} (#{pr}, expect {expect}): {len(bugs)} bug finding(s)"
                      + (f", fixed build: {len(row['fixed'])}" if "fixed" in row else "")
                      + f"  [{row['seconds']}s]", flush=True)
                for line in row["buggy"][:5]:
                    print("       " + line, flush=True)
                rows.append(row)
    out = results("regress", "results.json")
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_text(json.dumps(rows, indent=1))
    print(f"wrote {out}; {failed} expectation(s) failed")
    for note in status.notes():
        print(f"airlean: {note}", file=sys.stderr)
    return 1 if failed else exit_code([], status)
