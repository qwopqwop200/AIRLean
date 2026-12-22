"""Developer and bug-hunting subcommands (`airlean dev <command>`, source checkout only)."""
from __future__ import annotations

import json
import os
import subprocess
import sys
from pathlib import Path

from ..errors import RunStatus, UsageError


def _cli():
    from . import __name__ as _pkg
    return sys.modules[_pkg]


def cmd_suite_record(a) -> int:
    from airlean.dev import suite
    _paths, status = suite.record_suite(a.lib, a.tests, python=a.python, tests_dir=a.tests_dir,
                                        tag=a.tag, k=a.k, snapshot_max=a.snapshot_max,
                                        timeout=a.timeout)
    return _cli()._finish([], status)


def cmd_suite_analyze(a) -> int:
    from airlean.dev import suite
    bugs, status = suite.analyze_suite(a.files, gpu=not a.no_gpu, sem=not a.no_sem,
                                       repeats=a.repeats, sem_time_limit=a.sem_time_limit,
                                       workers=a.workers, symb=a.symbolic, triage=a.triage,
                                       hazard=not a.no_hazard)
    return _cli()._finish(bugs, status)


def cmd_regress(a) -> int:
    from airlean.dev import regress
    return regress.run(a.lib, only=a.only, controls=not a.no_controls, reuse=a.reuse,
                       gpu=not a.no_gpu, sem=not a.no_sem, fixed_air=a.fixed_air,
                       repeats=a.repeats, sem_time_limit=a.sem_time_limit, workers=a.workers,
                       python=a.python)


def cmd_fuzz(a) -> int:
    from ..fuzz import driver
    if getattr(a, "directed_shapes", None):
        cmd_tpl = list(a.directed_cmd) if a.directed_cmd else None
        path, findings, status = driver.run_directed_shapes(
            a.directed_shapes, cmd_template=cmd_tpl, out=a.out, tag=a.tag,
        )
        print("summary:", path)
        return _cli()._finish(findings, status)
    if not a.lib and a.oracle != "cross-framework":
        raise UsageError("--lib is required unless --directed-shapes or --oracle cross-framework is given")
    if a.oracle == "large-stride":
        path, status = driver.run_large_stride(a.lib, ops=a.ops, out=a.out, tag=a.tag,
                                               python=a.python, max_gb=a.max_gb or 4.5)
        findings = []
    elif a.oracle == "boundary":
        path, status = driver.run_boundary(a.lib, ops=a.ops, budget_minutes=a.budget_minutes, seed=a.seed,
                                           out=a.out, tag=a.tag, python=a.python, max_gb=a.max_gb,
                                           preview=a.preview)
        findings = []
    elif a.oracle == "fused-optim":
        path, findings, status = driver.run_fused_optim(a.lib, ops=a.ops, seed=a.seed, out=a.out, tag=a.tag)
    elif a.oracle == "random-ops":
        path, findings, status = driver.run_random_ops(a.lib, seed=a.seed, out=a.out, tag=a.tag)
    elif a.oracle == "layout-mismatch":
        path, findings, status = driver.run_layout_mismatch(a.lib, ops=a.ops, seed=a.seed, out=a.out, tag=a.tag)
    elif a.oracle == "cross-framework":
        path, findings, status = driver.run_cross_framework(ops=a.ops, seed=a.seed, out=a.out, tag=a.tag or "")
    else:
        path, status = driver.run(a.lib, ops=a.ops, budget_minutes=a.budget_minutes, seed=a.seed,
                                  out=a.out, tag=a.tag, python=a.python, oracle=a.oracle, preview=a.preview)
        findings = []
    print("summary:", path)
    return _cli()._finish(findings, status)


def cmd_fuzz_model(a) -> int:
    from ..fuzz import model_mutate

    cases = []
    if a.model_format in ("safetensors", "both"):
        cases.extend(model_mutate.mutate_safetensors_cases())
    if a.model_format in ("gguf", "both"):
        cases.extend(model_mutate.mutate_gguf_cases())
    out_dir = Path(a.out) if a.out else Path("out/results/fuzz-model")
    out_dir.mkdir(parents=True, exist_ok=True)
    cmd = list(a.cmd or [])
    if cmd and cmd[0] == "--":
        cmd = cmd[1:]
    findings = []
    if cmd:
        def _cmd(model_path, _case):
            parts = [w.replace("{model}", str(model_path)) for w in cmd]
            if not any("{model}" in w for w in cmd):
                parts.append(str(model_path))
            return parts

        outcomes = model_mutate.run_mutation_campaign(_cmd, cases, out_dir, timeout=a.timeout)
        rows = []
        for o in outcomes:
            findings.extend(o.findings)
            rows.append({
                "name": o.case.name, "format": o.case.fmt, "outcome": o.outcome,
                "dispatches": o.dispatches, "findings": len(o.findings), "model": str(o.model_path),
            })
    else:
        rows = []
        for idx, c in enumerate(cases):
            ext = ".gguf" if c.fmt == "gguf" else ".safetensors"
            p = out_dir / f"{idx:03d}_{c.name}{ext}"
            p.write_bytes(c.payload)
            rows.append({"name": c.name, "format": c.fmt, "bytes": len(c.payload), "model": str(p)})
    if a.json:
        print(json.dumps({"format": a.model_format, "cases": rows, "findings": len(findings)}, indent=2))
    else:
        print(f"fuzz-model: {len(rows)} case(s) written under {out_dir}; {len(findings)} finding(s)")
    return _cli()._finish(findings, RunStatus())


def cmd_fuzzsan(a) -> int:
    from ..fuzz import sanitize
    bugs, status = sanitize.run(a.lib, python=a.python, ops=a.ops, cases=a.cases, seed=a.seed,
                                gpu=not a.no_gpu, workers=a.workers, symb=a.symbolic,
                                triage=a.triage)
    return _cli()._finish(bugs, status)


def cmd_upstream_check(a) -> int:
    from airlean.dev import upstream
    return upstream.run(a.snippet, head_air=a.head_air, python=a.python)


def cmd_versions(a) -> int:
    from airlean.dev import versions
    return versions.main(a.repro, a.venvs, a.timeout)


def cmd_facts(a) -> int:
    from airlean.dev import facts
    return facts.main(a.ids, a.out)


def cmd_hunt(a) -> int:
    from ..hunt import builds, gpu_lock, report, schedule
    if a.hunt_cmd == "fetch":
        b, new = builds.fetch(a.lib, a.version, python=a.python)
        print(f"{b['id']}: {'fetched' if new else 'already fetched'} ({builds.venv(b)})")
        return 0
    if a.hunt_cmd == "list":
        for b in builds.builds():
            print(f"{b['id']:32s} {b.get('channel', ''):8s} {builds.disk_usage(builds.venv(b)) / 2 ** 20:6.0f} MiB  "
                  f"{'intact' if builds.intact(b) else 'CHANGED'}")
        print(f"budget {builds.budget() / 2 ** 30:.1f} GiB (${builds.BUDGET_ENV}), "
              f"used {builds.disk_usage(builds.ROOT) / 2 ** 30:.2f} GiB")
        return 0
    if a.hunt_cmd == "report":
        print(report.write())
        return 0
    with gpu_lock():                # one GPU job at a time, for the whole command
        if a.hunt_cmd == "run":
            return schedule.run(a.libs, nightly=a.nightly, hours=a.hours, timeout=a.timeout, seeds=a.seeds,
                                dry_run=a.dry_run)
        if a.hunt_cmd == "verify":
            from ..hunt.verify import verify
            return verify(a.lib, a.builds, a.ids, timeout=a.timeout)
        if a.hunt_cmd == "bisect":
            from ..hunt.verify import bisect
            return bisect(a.repro, a.lib, a.good, a.bad, repeat=a.repeat, timeout=a.timeout, repo=a.repo)
        from ..hunt.diff import diff
        return diff(a.old, a.new, lib=a.lib, ops=a.ops, seeds=a.seeds, findings=a.findings or (),
                    bench_pattern=a.bench, target=a.target, only=a.only, chunks=a.chunks)


def cmd_repro(a) -> int:
    import importlib.util

    from ..paths import REPO
    mod = {"known": "airlean.dev.repro_known", "candidates": "airlean.dev.repro_candidates"}[a.which]
    try:
        spec = importlib.util.find_spec(mod)
    except ModuleNotFoundError:
        spec = None
    if spec is None:
        raise UsageError(
            f"`airlean dev repro {a.which}` requires a source checkout "
            f"(dev packages are not bundled in the wheel: {mod})"
        )
    args = list(a.args)
    if args and args[0] == "--":
        args = args[1:]
    env = dict(os.environ, PYTHONPATH=str(REPO) + os.pathsep + os.environ.get("PYTHONPATH", ""))
    return subprocess.call([sys.executable, "-m", mod, *args], env=env)


