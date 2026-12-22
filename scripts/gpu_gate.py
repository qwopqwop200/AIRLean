#!/usr/bin/env python3
"""GPU gate: golden verdict snapshots of the bench cases and controls.

    scripts/gpu_gate.sh [CASE ...] [--update] [--include-optional] [--timeout S] [--max-load L] [--list]

Cases: every bench control (`C-*`, all paths) and every bench bug case whose path runs the
analysis stages (san, fixture, target, diffexec, sentinel_variant). The fuzz, large, large-stride
and ggml-audit bug cases are left to the bench (`python -m airlean.dev.bench`); they take hours.
Pass `--include-optional` to include optional-venv cases (`candle`, `tinygrad`).

Each case runs through the bench's own runner (`airlean.dev.bench.execute`) in a child process, with
one analysis process and stage B without the time-adaptive extra threadgroups
(`golden_cases.fixed_sampling`), so verdicts do not depend on machine speed. The snapshot
`<case>.json` lies in tests/golden/gpu/ or, for a case of a bug folder (airlean.engine.bugdb), in that
folder's `gate/` (where it already is; a new snapshot goes to tests/golden/gpu/). It has the format of tests/golden/ (tests/golden_cases.py): a first
entry `case` with the bench status and, for san and target-sanitize cases, the merged findings
of all stages; then one entry per stage-B launch (kernel, inputs_exact, not-analysed reason,
findings), stage-D launch, fixture launch, fuzz record, large-stride probe or harness case.
Outcomes of a launch that reached its time limit are stored but not compared, and neither are
the status and merged findings of its case. Not compared either: findings of stage A's
nondeterminism check (`nondeterministic`; three repeats see a race only with some probability),
and in the cases listed in RACY, whose recorded program is itself nondeterministic, everything
but the bench status and whether a CONFIRMED/DEFINITE finding was found (`definite_found`).

Without --update the snapshots are compared with the committed files and every difference is
printed. Exit 1 when a snapshot differs or is missing, 4 when a case could not run (that is a
failure, not a skip), else 0. --update rewrites the files of the cases that ran.
"""
from __future__ import annotations

import argparse
import fnmatch
import json
import os
import re
import shutil
import sys
import tempfile
import time
from pathlib import Path

REPO = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(REPO), str(REPO / "tests")]

import golden_cases as G  # noqa: E402

from airlean.dispatch import CONFIRMED, DEFINITE  # noqa: E402
from airlean.engine import bugdb, loadwait  # noqa: E402

GPU = G.GOLDEN / "gpu"
PATHS = ("san", "fixture", "target", "diffexec", "sentinel_variant")
NONDETERMINISM = "gpu-nondeterminism"   # Finding.details["source"] of stage A's repeat check
# Cases whose recorded program is itself nondeterministic, so the recorded inputs, which launches
# have exact inputs, and the per-launch verdicts differ between recordings. Only the bench status
# and whether a CONFIRMED/DEFINITE finding was found (stage A's repeats excluded) are compared.
RACY = {
    "B-mlx4750": "the conv1d input-gradient kernel reads past the weights (the bug), so its "
                 "outputs depend on whatever lies there",
    "B-mlx4807": "the multi-block sort races (the bug) on unseeded mx.random input",
}


OPTIONAL_GATE_VENVS = frozenset({"candle", "tinygrad"})


def gate_cases(include_optional: bool = False) -> list:
    from airlean.dev import bench
    return [
        c for c in bench.registry()
        if (c.control or c.path in PATHS)
        and (include_optional or c.venv not in OPTIONAL_GATE_VENVS)
    ]


def file_name(case_id: str) -> str:
    return re.sub(r"[^A-Za-z0-9_.-]", "_", case_id)


def snapshot_dirs() -> list[Path]:
    """tests/golden/gpu/, then the `gate/` folder of every bug folder (airlean.engine.bugdb)."""
    return [GPU] + bugdb.paths("gate")


def snapshot_dir(name: str) -> Path:
    """The folder holding snapshot `name`, else tests/golden/gpu/."""
    return next((d for d in snapshot_dirs() if (d / f"{name}.json").exists()), GPU)


# --------------------------------------------------------------------------- one case (child)

def run_one(case_id: str, timeout: float) -> dict:
    """Run one case with the bench's runner and return its snapshot. Spies on the analysis
    entry points keep the per-launch results the bench itself only summarises."""
    from airlean import analyze
    from airlean.dev import bench
    from airlean.fuzz import large_stride
    from airlean.gpu import diffexec
    G.fixed_sampling()
    (case,) = [c for c in bench.registry() if c.id == case_id]
    seen = {"analysis": [], "diff": [], "probes": []}
    real_analyze, real_diff, real_probe = (analyze.analyze_dispatches, diffexec.diff_dispatch,
                                           large_stride.check_probe)

    def spy_analyze(ds, progress=None, **kw):
        reps = []

        def keep(i, n, r):      # run_pipeline passes its own progress display
            reps.append(r)
            if progress:
                progress(i, n, r)
        a = real_analyze(ds, progress=keep, **kw)
        seen["analysis"].append((a, reps, kw.get("sem_time_limit") or 1e9))
        return a

    def spy_diff(d, opts=None, **kw):
        x = real_diff(d, opts, **kw)
        seen["diff"].append((x, (opts or diffexec.DiffOptions()).time_limit))
        return x

    def spy_probe(*a, **kw):
        seen["probes"].append(real_probe(*a, **kw))
        return seen["probes"][-1]
    analyze.analyze_dispatches, diffexec.diff_dispatch, large_stride.check_probe = spy_analyze, spy_diff, spy_probe
    r = bench.execute(case, timeout=timeout, workers=1)
    return snapshot(case, r, seen)


def snapshot(case, r, seen) -> dict:
    from airlean.dev import bench
    head = {"launch": "case", "status": r.status, "time_limited": False}
    out = []
    all_rest = []
    all_nd = []
    for a, reps, tl in seen["analysis"]:
        # stage A's repeats observe a race only with some probability: stored, not compared
        rest = [f for f in a.findings if (f.details or {}).get("source") != NONDETERMINISM]
        all_rest.extend(rest)
        all_nd.extend(f for f in a.findings if (f.details or {}).get("source") == NONDETERMINISM)
        for x in sorted(reps, key=lambda x: x.dispatch.key()):
            out.append({"launch": x.dispatch.kernel, "kernel": x.dispatch.kernel,
                        "inputs_exact": bool(getattr(x, "inputs_exact", False)),
                        "not_analysed": x.unsupported or x.error,
                        "time_limited": getattr(x, "elapsed", 0.0) >= tl, "findings": G._sorted(x.findings)})
    if seen["analysis"]:
        head["findings"] = G._sorted(all_rest)
        head["nondeterministic"] = G._sorted(all_nd)
        head["definite_found"] = any(f.tier in (CONFIRMED, DEFINITE) for f in all_rest)
    for x, tl in seen["diff"]:
        out.append({"launch": x.dispatch.kernel, "kernel": x.dispatch.kernel, "status": x.status,
                    "not_analysed": None if x.status == "compared" else x.reason,
                    "time_limited": x.elapsed >= tl, "findings": G._sorted(x.findings)})
    if case.path == "fixture" and r.status not in (bench.ERROR, bench.SKIP_UNAVAIL):
        name = f"regress_{case.params['fixture']}"
        fixed = case.params["which"] == "fixed"
        out += [G.compute_launch(name, n) for n in G.launch_names(name) if n.startswith("fixed") == fixed]
    if case.path == "fuzz":
        out += [{"launch": f"{x['op']} seed {x['seed']}", "tier": x["tier"], "kind": x.get("kind"),
                 "known": x.get("known")} for x in r.findings]
    if case.path == "sentinel_variant":
        out += [
            {
                "launch": (
                    f"{x.get('op') or x.get('kernel') or 'lead'} seed {x['seed']}"
                    if "seed" in x
                    else str(x.get("op") or x.get("kernel") or x.get("kind") or "lead")
                ),
                "tier": x.get("tier"),
                "kind": x.get("kind"),
                "known": x.get("known"),
            }
            for x in r.findings
        ]
    out += [{"launch": p["probe"], "tier": p["tier"], "known": p.get("known")} for p in seen["probes"]]
    if case.path == "target" and case.params["mode"] == "functional":
        func = bench._workdir(case.id) / "func.jsonl"
        rows = [json.loads(x) for x in func.read_text().splitlines() if x.strip()] if func.exists() else []
        out += [{"launch": str(x.get("case")), "status": x.get("status")} for x in rows]
    head["time_limited"] = any(e.get("time_limited") for e in out)
    count: dict = {}
    for e in out:   # launch names unique within the case, in order
        count[e["launch"]] = count.get(e["launch"], 0) + 1
        if count[e["launch"]] > 1:
            e["launch"] += f"#{count[e['launch']]}"
    return {"case": case.id, "launches": [head] + out}


# --------------------------------------------------------------------------- the gate (parent)

def compare(old: dict, new: dict) -> list[str]:
    """G.diff, except that a RACY case compares only its status and `definite_found`."""
    if new["case"] not in RACY:
        return G.diff(old, new)

    def head(s):
        h = s["launches"][0]
        return {"launches": [{"launch": "case", "status": h["status"], "definite_found": h.get("definite_found")}]}
    return G.diff(head(old), head(new))


def run_child(case_id: str, timeout: float) -> dict | str:
    """Snapshot of one case from a fresh process, or "error: ..."; the case's working files
    (recordings) are deleted afterwards."""
    from airlean.dev import bench
    work = Path(tempfile.mkdtemp(prefix="airlean-gate-"))
    os.environ["AIRLEAN_BENCH_DIR"] = str(work)   # bench._run passes os.environ to the child
    # Public snapshots inside the repository must never inherit unreleased private bug IDs.
    prev_priv = os.environ.get("AIRLEAN_PRIVATE_BUGS")
    is_public = snapshot_dir(file_name(case_id)).resolve().is_relative_to(REPO.resolve())
    if is_public:
        os.environ["AIRLEAN_PRIVATE_BUGS"] = ""
    try:
        rf = work / "snapshot.json"
        rc, tail = bench._run([sys.executable, str(Path(__file__).resolve()), "--run-one", case_id,
                               "--result-file", str(rf), "--timeout", str(timeout)], timeout + 600)
        return json.loads(rf.read_text()) if rf.exists() else f"error: case process rc={rc}: {tail[-600:]}"
    finally:
        if is_public:
            if prev_priv is None:
                os.environ.pop("AIRLEAN_PRIVATE_BUGS", None)
            else:
                os.environ["AIRLEAN_PRIVATE_BUGS"] = prev_priv
        shutil.rmtree(work, ignore_errors=True)


def flip_stats(case_id: str, results: list[tuple[str, dict | str]]) -> dict:
    """Compute repeat stability and flip rate for one gate case.
    `results` is a list of `(outcome, snap_or_err)` where outcome is 'unchanged', 'changed', 'new', or 'failed'."""
    n = len(results)
    flips = 0
    for (o1, s1), (o2, s2) in zip(results, results[1:]):
        if o1 != o2:
            flips += 1
        elif isinstance(s1, dict) and isinstance(s2, dict) and compare(s1, s2):
            flips += 1
    rate = flips / (n - 1) if n > 1 else 0.0
    return {
        "case": case_id,
        "runs": n,
        "unchanged": sum(o == "unchanged" for o, _ in results),
        "changed": sum(o in ("changed", "new") for o, _ in results),
        "failed": sum(o == "failed" for o, _ in results),
        "flips": flips,
        "flip_rate": rate,
    }


def format_flip_table(rows: list[dict]) -> str:
    """Format flip-rate rows as a Markdown table."""
    lines = [
        "| case | runs | unchanged | changed | failed | flips | flip rate |",
        "|---|---:|---:|---:|---:|---:|---:|",
    ]
    for r in rows:
        lines.append(
            f"| {r['case']} | {r['runs']} | {r['unchanged']} | {r['changed']} | "
            f"{r['failed']} | {r['flips']} | {100.0 * r['flip_rate']:.1f}% |"
        )
    return "\n".join(lines)


def main(argv=None) -> int:
    from airlean.dev import bench
    from airlean.errors import FINDINGS, OK, TOOL
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("cases", nargs="*", help="case ids or globs (default: all gate cases)")
    ap.add_argument("--update", action="store_true", help="rewrite the snapshots of the cases that ran")
    ap.add_argument("--repeats", type=int, default=1, help="repeat each case N times and print a flip-rate table")
    ap.add_argument("--flip-report", default="", help="write the flip-rate summary JSON to this path")
    ap.add_argument("--timeout", type=float, default=1800, help="per case (s)")
    ap.add_argument("--max-load", type=float, help=loadwait.HELP)
    ap.add_argument("--max-mem-gb", type=float, default=8.0)
    ap.add_argument("--list", action="store_true")
    ap.add_argument("--include-optional", action="store_true",
                    help="include optional-venv gate cases (candle, tinygrad)")
    ap.add_argument("--conformance", action="store_true",
                    help="also run the MSL/WGSL conformance suite (airlean.fuzz.conformance)")
    ap.add_argument("--run-one", default="", help=argparse.SUPPRESS)
    ap.add_argument("--result-file", default="", help=argparse.SUPPRESS)
    a = ap.parse_args(argv)
    if a.repeats < 1:
        ap.error("--repeats must be >= 1")
    loadwait.set_limit(a.max_load)
    if a.run_one:
        Path(a.result_file).write_text(json.dumps(run_one(a.run_one, a.timeout), indent=1))
        return OK
    cases = gate_cases(include_optional=a.include_optional)
    sel = [c for c in cases if not a.cases or any(fnmatch.fnmatchcase(c.id, p) for p in a.cases)]
    if a.cases and not sel:
        ap.error(f"no gate case matches {' '.join(a.cases)}; see --list")
    if a.list:
        print("\n".join(f"{c.id:40s} {c.path:12s} {bench.LIBVER.get(c.venv, c.venv)}" for c in sel))
        print(f"{len(sel)} case(s)")
        return OK
    print(f"environment: {json.dumps(bench.manifest())}", flush=True)
    from airlean.lean import exe as leanexe
    if leanexe.lake():          # the Lean deciders, current (airlean.lean.exe; as `setup --lean`)
        r = leanexe.build(tuple(leanexe.EXES), capture_output=True, text=True)
        if r.returncode != 0:
            print(f"gpu_gate: lake build failed (exit {r.returncode})", file=sys.stderr)
            if r.stderr:
                print(r.stderr[-2000:], file=sys.stderr)
            return 4
    failed, differ, flip_rows = [], [], []
    for c in sel:
        name = file_name(c.id)
        where = snapshot_dir(name)
        old = G.load(name, where) if (where / f"{name}.json").exists() else None
        runs: list[tuple[str, dict | str]] = []
        for rep in range(a.repeats):
            pre = bench.precheck(c, a.max_mem_gb)
            if pre is None:
                loadwait.wait()
            t0 = time.time()
            snap = run_child(c.id, a.timeout) if pre is None else f"error: cannot run: {pre.status}: {pre.detail}"
            if isinstance(snap, dict) and snap["launches"][0]["status"] in (
                    bench.ERROR, bench.SKIP_MEM, bench.SKIP_NONE, bench.SKIP_UNAVAIL):
                snap = f"error: bench status {snap['launches'][0]['status']}"
            took = f"({time.time() - t0:.0f} s)"
            tag = f" [{rep + 1}/{a.repeats}]" if a.repeats > 1 else ""
            if isinstance(snap, str):
                runs.append(("failed", snap))
                print(f"{c.id}{tag}: FAILED {took}: {snap}", flush=True)
                continue
            changes = ["no committed snapshot"] if old is None else compare(old, snap)
            if a.update and rep == a.repeats - 1:
                G.save(snap, where, name)
            what = "unchanged" if not changes else ("new" if old is None else "changed")
            runs.append((what, snap))
            print(f"{c.id}{tag}: {what} {took}" + "".join(f"\n  {x}" for x in changes if old is not None), flush=True)
        if any(o == "failed" for o, _ in runs):
            failed.append(c.id)
        elif not a.update and any(o in ("changed", "new") for o, _ in runs):
            differ.append(c.id)
        flip_rows.append(flip_stats(c.id, runs))
    if a.repeats > 1 or a.flip_report:
        print(f"\nFlip-rate report ({a.repeats} repeat(s)):")
        print(format_flip_table(flip_rows))
        if a.flip_report:
            Path(a.flip_report).write_text(json.dumps({"repeats": a.repeats, "cases": flip_rows}, indent=1) + "\n")
    print(f"{len(sel)} case(s): {len(failed)} could not run {failed or ''}; "
          f"{len(differ)} differ from the committed snapshots {differ or ''}")
    conf_failed = False
    if a.conformance:
        from airlean.tools.selftest import run_conformance
        conf_failed = run_conformance(run_gpu=True) != OK
    return FINDINGS if (differ or conf_failed) else TOOL if failed else OK


if __name__ == "__main__":
    sys.exit(main())
