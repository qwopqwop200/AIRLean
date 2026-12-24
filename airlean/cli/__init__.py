"""airlean: find bugs in the GPU compute kernels of a program (docs/usage.md).

Commands:
  check    -- PYTHON SCRIPT.py ...                 record a program and analyse it
  analyze  REC.jsonl                               analyse a recording (also: analyse)
  record   OUT.jsonl -- PYTHON SCRIPT.py ...       record a program's compute launches
  kernel   FILE.metal --kernel NAME --grid ...     check one kernel with given buffers, no program
  export   REC.jsonl --seq N [--out DIR]           a standalone, redacted repro bundle of one launch
  setup                                            build the recorder, check the toolchain
  doctor   [--probes] [--json [FILE]]              check toolchain, GPU, Lean executables, and whether this build is tested
  demo                                             check a bundled buggy kernel and explain the output
  selftest [--full] [--share] [--conformance]      AIRLean's verdicts here against the committed ones
  clean    [--recordings] [--cache] [--results]    list disposable data in out/; --yes deletes it
           [--older-than DAYS] [--yes]
  rec      info|validate|rotate|pack|unpack ...    describe, check, rotate, pack, or unpack a recording
  verify   CERT.json ...                           re-check witness certificates (analyze --witness)
  report   FINDINGS.json --format FMT[:FILE]       convert a findings document to SARIF, JUnit,
                                                   GitHub annotations, Markdown, HTML, Xcode, or suppress TOML
  diff     A.json B.json [--json [FILE]]           compare two findings documents: added, resolved,
                                                   tier moves, and coverage changes
  merge    SHARD.json ... [-o OUT.json]            merge sharded `analyze --shard I/N` JSON reports
  stream   DIR [--poll-interval S]                 incrementally analyse closed rotated recording segments
  osv      export|check [...]                      export public known bugs in OSV format or check
                                                   installed library versions offline
  report-fp REC.jsonl --seq N|--fingerprint ID     redacted repro bundle, environment summary and issue template
  nan-origin REC.jsonl | -- PYTHON SCRIPT.py ...   the first launch that made NaN/Inf [--instr]
  explain  REC.jsonl --seq N [--finding K] [--patch] a finding's witness thread, instruction by instruction
  env      [--out REC.jsonl]                       shell lines that record what the shell runs next
  perf     REC.jsonl | diff OLD NEW [--no-gpu]     performance facts (GPU time, dead/no-op writes, SIMD accesses), not findings
  diagnose REC.jsonl [--compare REC2] [--json]     non-tiered operational diagnostics (GPU timeouts, growth)
  prove    FILE.metal SPEC [--cert DIR] [--gpu]    prove a kernel meets a spec, or refute it (docs/analyses.md#prove-mode-airlean-prove)
  verify-opt BASE.metal CAND.metal --kernel ...    verify an optimized candidate kernel against a baseline (AI opt loops)
  metallib-audit FILE.metallib [--kernel REGEX]    audit a compiled .metallib archive via Lean wavecheck
  hw-litmus [--from-histogram FILE] [--profile P]  run or decide Apple Silicon weak-memory litmus tests via Lean wavecheck
  verify-det FILE.ll [--mode strict|bounded]       verify bit-exact or bounded-drift determinism via Lean wavecheck
  webgpu-gate FILE.ll [--json [FILE]]              WebGPU/Vulkan robustness & termination gate via Lean wavecheck
  const-time FILE.ll [--secret-buf NAME]           check constant-time secret non-interference via Lean wavecheck
  air-reduce FILE.ll --target-line N [-o OUT.ll]   minimize an AIR kernel around a target line via Lean wavecheck
  check-batch-invariant B1.jsonl BK.jsonl          check batch-size dispatch invariance across B=1 and B=K recordings
  init     [--ci] [--force] [--dir DIR]            generate .airlean.toml (and optional GitHub Actions CI)
  completion bash|zsh|fish                         print shell completion script for bash, zsh, or fish

Python scripts (`airlean check my_script.py`) automatically use this non-SIP Python interpreter;
pass `-- .venv/bin/python my_script.py` to choose another. `-c CODE` runs a line of Python.

Developer commands (source checkout only — `airlean dev --help`):
  dev      suite|regress|fuzz|fuzz-model|fuzzsan|upstream-check|repro|versions|facts|hunt

`airlean COMMAND --help` shows a command's options.

Exit status (docs/usage.md#exit-codes):
  0  no CONFIRMED or DEFINITE finding (not a proof that there is no bug: read the coverage block)
  1  a CONFIRMED or DEFINITE finding (--fail-on TIERS chooses the tiers that give 1)
  2  usage error; nothing ran
  3  the run cannot be trusted as a whole, e.g. the program failed or recorded nothing
  4  AIRLean could not do its job, e.g. a tool is missing
A finding still gives 1 when 3 or 4 also apply (a GPU bug can be what crashed the program).

Results (findings, reports) and recordings go to out/ in the AIRLean checkout
(~/.cache/airlean for an installed package; $AIRLEAN_OUT); `airlean clean` lists what can be
deleted. See docs/usage.md#output-directory.
"""
from __future__ import annotations

import argparse
import contextlib
import json
import os
import re
import shlex
import shutil
import subprocess
import sys
import time
import traceback
from pathlib import Path

from airlean import paths
from airlean.engine import config
from airlean.engine.findings import DOCS, group_findings
from airlean.engine.pipeline import APPLE_AIR_ENV
from airlean.lean.covcheck import below_claim
from airlean.record.reader import gaps as recording_gaps
from airlean.report import output
from airlean.report.html import COVERAGE_HINTS as COVERAGE_HINTS
from airlean.tools import doctor

from ..dispatch import CONFIRMED, DEFINITE, SUSPECT, load_jsonl
from ..errors import (
    FAIL_ON,
    FINDINGS,
    OK,
    TOOL,
    UNTRUSTED,
    USAGE,
    Interrupted,
    RunStatus,
    ToolError,
    UsageError,
    exit_code,
    incomplete_stages,
)


class _Version(argparse.Action):
    """--version, with the version looked up only when it is asked for."""

    def __init__(self, option_strings, dest, **kw):
        super().__init__(option_strings, dest, nargs=0, default=argparse.SUPPRESS,
                         help="show the version and exit")

    def __call__(self, parser, *_):
        print(f"airlean {version()}")
        parser.exit()



from .dev import (  # noqa: E402, F401
    cmd_facts,
    cmd_fuzz,
    cmd_fuzz_model,
    cmd_fuzzsan,
    cmd_hunt,
    cmd_regress,
    cmd_repro,
    cmd_suite_analyze,
    cmd_suite_record,
    cmd_upstream_check,
    cmd_versions,
)
from .formatting import (  # noqa: E402, F401
    PROGRESS_EVERY,
    TAIL_LINES,
    Progress,
    _finding_launch,
    _launches,
    _local_name,
    _out,
    _places,
    _thread,
    _tidy_all,
    _why,
    airlean_command,
    airlean_commit,
    clip,
    coverage_lines,
    demangle,
    environment,
    environment_lines,
    findings_document,
    format_finding,
    format_group,
    gpu_model,
    host_environment,
    md,
    next_command,
    ran_in,
    recorded_environment,
    shown_path,
    size_text,
    summary_line,
    suppressed,
    tidy,
    version,
    write_json,
    write_report,
    xcode_version,
)
from .parser import (  # noqa: E402, F401
    _allow_empty,
    _common,
    _config_opts,
    _count,
    _days,
    _diffexec_opts,
    _filter_opts,
    _format,
    _fraction,
    _incremental,
    _options_after_out,
    _output_format,
    _preview,
    _quiet,
    _rec_parser,
    _record_opts,
    _report_opts,
    _seconds,
    _stage_opts,
    _tiers,
    _time_opts,
    _timeout,
    _torch_mode,
    _typos,
    _untrusted,
    build_parser,
    generate_completion,
    parse_duration,
)


def _record(cmd, out, a, snapshot=True):
    """Record `cmd`, its output streamed to the terminal unless -q: (dispatches, ProgramStatus)."""
    from ..record.recorder import record
    resign = bool(getattr(a, "resign_copy", False))
    check_program(cmd, "check" if a.sub == "check" else f"record {a.out}", resign_copy=resign)
    # with an output on stdout (--json -) the program's stdout goes to stderr (descriptor 2),
    # like AIRLean's own lines
    tee = ((subprocess.DEVNULL,) * 2 if a.quiet else (2, None) if getattr(a, "json_to", None)
           else True)
    ds = record(cmd, out, snapshot=snapshot, check=False, tee=tee, timeout=a.timeout,
                partial=True, dedupe_n=getattr(a, "dedupe_n", None),
                keep_kernels=getattr(a, "keep_kernels", None),
                env={"MTLREC_TORCH_MODE": "0"} if a.no_torch_mode else None,
                resign_copy=resign)
    return ds, record.last_status




def program_status(st, a) -> list:
    """Print how the recorded program ended (and the end of its stderr if it failed); return
    why that makes the run untrustworthy."""
    limit = f" (--timeout {a.timeout:g} s)" if st.timed_out else ""
    print(f"program {st.describe()}{limit}")
    if st.ok():
        return []
    tail = st.stderr_tail.splitlines()[-TAIL_LINES:]
    if tail:
        print("end of its stderr:\n" + "\n".join(f"  {x}" for x in tail))
    return [f"the program {st.describe()}{limit}"]


NOTHING_RECORDED = "nothing was recorded (--allow-empty accepts that)"


def _analysis_checks(res, opts) -> dict[str, str]:
    """Derive the 5-stage orthogonal `checks` matrix for an `Analysis` result and `Options`.

    If `res` already carries a `checks` dict, return a copy of it directly; otherwise classify
    `stage_a`, `stage_b`, `stage_c`, `stage_d`, and `inter_dispatch` from `opts`, `res.coverage`,
    `res.stats`, `res.findings`, and `res.status`.
    """
    existing = getattr(res, "checks", None)
    if isinstance(existing, dict) and existing:
        return dict(existing)

    cov = res.coverage
    stats = res.stats
    findings = res.findings
    launches = cov.launches

    def _has_strong(sources: set[str | None]) -> bool:
        return any(
            f.tier in (CONFIRMED, DEFINITE) and (f.details or {}).get("source") in sources
            for f in findings
        )

    checks: dict[str, str] = {}
    if not opts.gpu:
        checks["stage_a"] = "not_requested"
    elif _has_strong({"gpu-validation", "gpu-nondeterminism", "gpu-guard", "non-interference"}):
        checks["stage_a"] = "failed"
    elif (
        cov.replay_failed
        or stats.get("gpu:timeout")
        or stats.get("gpu:error")
        or stats.get("gpu:not-replayable")
        or stats.get("gpu:nondet-incomplete")
    ):
        checks["stage_a"] = "incomplete"
    elif (
        stats.get("gpu:ok")
        or stats.get("gpu:validation")
        or stats.get("gpu:duplicate")
        or stats.get("gpu:duplicate-exact")
        or launches == 0
    ):
        checks["stage_a"] = "passed"
    else:
        checks["stage_a"] = "not_run"

    if not opts.sem:
        checks["stage_b"] = "not_requested"
    elif _has_strong({None, "sem", "launch", "monitor"}):
        checks["stage_b"] = "failed"
    elif (
        cov.sampled
        or cov.time_limited
        or cov.generated
        or cov.not_analysed
        or stats.get("sem:error")
        or stats.get("sem:unsupported")
    ):
        checks["stage_b"] = "incomplete"
    elif cov.full > 0 or launches == 0:
        checks["stage_b"] = "passed"
    else:
        checks["stage_b"] = "not_run"

    if not opts.symb:
        checks["stage_c"] = "not_requested"
    elif _has_strong({"symbolic"}):
        checks["stage_c"] = "failed"
    elif any("symbolic" in str(u).lower() for u in (*res.status.tool_failures, *res.status.untrusted)):
        checks["stage_c"] = "incomplete"
    else:
        checks["stage_c"] = "passed"

    stage_d_active = bool(opts.diffexec or (opts.sem and opts.diffexec_sample > 0 and opts.gpu))
    if not stage_d_active:
        checks["stage_d"] = "not_requested"
    elif _has_strong({"diffexec"}):
        checks["stage_d"] = "failed"
    elif stats.get("diffexec:error") or stats.get("diffexec:skipped"):
        checks["stage_d"] = "incomplete"
    elif stats.get("diffexec:ok") or stats.get("diffexec:mismatch") or launches == 0:
        checks["stage_d"] = "passed"
    else:
        checks["stage_d"] = "not_run"

    if not opts.hazard:
        checks["inter_dispatch"] = "not_requested"
    elif any(
        f.tier in (CONFIRMED, DEFINITE) and str((f.details or {}).get("source") or "").startswith("hazard")
        for f in findings
    ):
        checks["inter_dispatch"] = "failed"
    elif not cov.inter_dispatch:
        checks["inter_dispatch"] = "passed" if launches == 0 else "not_run"
    elif any(w in cov.inter_dispatch.lower() for w in ("not run", "skipped", "incomplete")):
        checks["inter_dispatch"] = "incomplete"
    else:
        checks["inter_dispatch"] = "passed"

    return checks


def _finish(findings, status: RunStatus, fail_on=FAIL_ON, program_failed=False,
            *, checks: dict[str, str] | None = None, strict_complete: bool = False) -> int:
    """Print the status notes on stderr, last, and return the exit code. An untrustworthy run
    ends with a line that says so: the lines above it can look like a pass."""
    sys.stdout.flush()      # after everything printed so far, also when stdout is a pipe
    for note in status.notes():
        print(f"airlean: {note}", file=sys.stderr)
    code = exit_code(findings, status, fail_on, checks=checks, strict_complete=strict_complete)
    if code == UNTRUSTED:
        print("airlean: exit 3, this result cannot be trusted: " +
              ("your program failed (see above); fix it and run again" if program_failed else
               "see the reasons above"), file=sys.stderr)
    return code


def read_baselines(a, command=None) -> None:
    """The baselines of --changed-since and --new-since (docs/usage.md#pr-mode), read before
    anything runs (a bad one is a usage error): a.unchanged and a.baseline. command: the
    program `check` runs, which a baseline found by git commit must have run too."""
    a.unchanged, a.baseline = frozenset(), None
    if a.changed_since:
        where, doc = output.baseline(a.changed_since, _tidy_all(command))
        a.unchanged = output.unchanged_code(doc, where)
        print(f"--changed-since: baseline {shown_path(where)}")
    if a.new_since:
        a.baseline = output.baseline(a.new_since, _tidy_all(command))
        print(f"--new-since: baseline {shown_path(a.baseline[0])}")
    a._assumptions_baseline = None
    if getattr(a, "compare_assumptions", None):
        from airlean.report.assumptions_diff import load_assumption_baseline
        a._assumptions_baseline = load_assumption_baseline(a.compare_assumptions)
        print(f"--compare-assumptions: baseline {shown_path(a.compare_assumptions)}")


def pipeline_options(a):
    """analyze.Options of `check` and `analyze` from their parsed command line."""
    from ..analyze import Options
    budget = getattr(a, "budget", None)
    return Options(gpu=not a.no_gpu, sem=not a.no_sem, hazard=not a.no_hazard, symb=a.symbolic,
                   triage=a.triage, diffexec=a.diffexec, diffexec_max=a.diffexec_max,
                   diffexec_time_limit=a.diffexec_time_limit,
                   diffexec_sample=0 if (getattr(a, "no_diffexec", False) or a.quick) else 4,
                   repeats=a.repeats,
                   workers=a.workers, kernels=tuple(a.kernels or ()),
                   skip_kernels=tuple(a.skip_kernels or ()), after_mark=a.after_mark,
                   before_mark=a.before_mark, only=getattr(a, "_shard_only", None),
                   shard=getattr(a, "_shard_pair", None),
                   preview=a.preview, canaries=True,
                   precision=getattr(a, "precision", False),
                   sem_time_limit=a.sem_time_limit or (10 if a.quick else 60),
                   budget=budget,
                   max_per_kernel=(2 if a.quick else 0) if a.max_per_kernel is None else a.max_per_kernel,
                   threadgroups=a.threadgroups, witness=bool(getattr(a, "witness", None)),
                   allow_gpu=getattr(a, "allow_gpu", False), progress=Progress(budget=budget), log=print,
                   cache=not getattr(a, "no_cache", True),
                   resume=getattr(a, "resume", None),
                   unchanged=getattr(a, "unchanged", frozenset()),
                   live=getattr(a, "live", None),
                   target_profile=getattr(a, "target_profile", None))


def _analyze_and_print(ds, a, title, path=None, untrusted=(), save=None, rerecord_cmd=None):
    """Analyse, print the findings and the coverage block, write --report and --json, and the
    findings document to `save` too (check keeps one per run); return the Analysis. untrusted:
    why the program's run failed (program_status); then an empty recording is no news."""
    from airlean.engine.config import suppress

    from ..analyze import run_pipeline
    opts = pipeline_options(a)
    res = run_pipeline(ds, path, opts)
    budget_hit = any("stopped at --budget" in u for u in res.status.untrusted)
    if rerecord_cmd is not None and path and not untrusted and not res.status.interrupted and not budget_hit and opts.sem:
        from airlean.record.rerecord import rerecord_and_recheck
        rerecord_and_recheck(rerecord_cmd, res, ds, path, a, opts)
    if getattr(a, "debug", False):
        print(f"stats: {dict(sorted(res.stats.items()))}")
    sup_file, sup, sup_warnings = suppress(res.findings, a.suppress)
    for w in sup_warnings:
        print(f"airlean: warning: {tidy(w)}", file=sys.stderr)
    base = getattr(a, "baseline", None)
    old = output.mark_baseline(res.findings, base[1], shown_path(base[0])) if base else []
    # CONFIRMED, DEFINITE and the --fail-on tiers (what can give exit 1); SUSPECT too with --all
    # grouped after the suppressed ones are set apart: a group can mix both (one root cause,
    # findings with different fingerprints), and a hidden finding must not give exit 1
    shown = [g for g in group_findings(f for f in res.findings if not suppressed(f))
             if g[0].tier in (CONFIRMED, DEFINITE) or g[0].tier in a.fail_on or a.all]
    for g in shown:
        print("\n".join(format_group(g, rec=path)))
    if shown:
        print(f"what the tiers mean and what to do with a finding: {tidy(DOCS)}")
    if old:
        print(f"also in the baseline {shown_path(base[0])}, not shown and not counted in the exit status: "
              f"{len(old)} findings (the findings document lists them, marked suppressed)")
    if res.skipped:     # always said: a skip is never a clean result (docs/usage.md#pr-mode)
        ks = sorted(res.skipped.items(), key=lambda x: (-x[1], str(x[0])))
        print(f"not analysed, code unchanged since the baseline: {sum(res.skipped.values())} launches of "
              f"{len(ks)} kernels ({', '.join(f'{k} {n}' for (k, _), n in ks[:5])}{', ...' if len(ks) > 5 else ''}); "
              f"{'the findings document' if a.json or save else '--json FILE'} lists them all (`skipped`)")
    if sup:     # listed, never dropped (docs/usage.md#suppression-file)
        print(f"suppressed by {sup_file}, not counted in the exit status: {len(sup)} findings")
        for g in group_findings(sup):
            print(tidy(f"  [{g[0].tier.upper()}] {g[0].kind} in {g[0].kernel}"
                       f"{f' ({len(g)} findings)' if len(g) > 1 else ''}: {g[0].details['suppressed']}"))
    c = res.coverage
    res.status.untrusted[:0] = untrusted
    if not c.launches and not a.allow_empty and not untrusted:
        res.status.untrusted.append(NOTHING_RECORDED)
    if a.require_coverage is not None and below_claim(c.full, c.launches, a.require_coverage):
        res.status.untrusted.append(f"{c.full} of {c.launches} launches fully analysed, below "
                                    f"--require-coverage {a.require_coverage:g}")
    strict_complete = bool(getattr(a, "strict_complete", False))
    checks = _analysis_checks(res, opts)
    res._strict_checks = checks
    if strict_complete:
        bad_stages = incomplete_stages(checks)
        if bad_stages:
            res.status.untrusted.append(f"--strict-complete: incomplete stage(s): {', '.join(bad_stages)}")
    print("\n".join(coverage_lines(c)))
    if getattr(res, "portability", None):
        for pr in res.portability:
            status = "compatible" if pr["all_compatible"] else f"incompatible with {', '.join(pr['incompatible_profiles'])}"
            print(f"portability ({pr['target_profile']}): {pr['kernel']} -> {status}")
    if not res.bugs() and (c.launches or not res.status.untrusted):
        print(summary_line(res, a.all or SUSPECT in a.fail_on))
    if getattr(a, "witness", None):
        write_certificates(Path(a.witness), res.certificates)
    compare_assump = getattr(a, "compare_assumptions", None)
    env = environment(ds, path) if a.report or a.json or a.format or save or compare_assump else None
    if compare_assump:
        from airlean.report.assumptions_diff import (
            compare_assumption_footprints,
            extract_assumption_footprint,
            format_assumption_diff,
            load_assumption_baseline,
        )
        baseline_fp = getattr(a, "_assumptions_baseline", None)
        if baseline_fp is None:
            baseline_fp = load_assumption_baseline(compare_assump)
        probe_doc = findings_document(
            res, env,
            exit_code(res.findings, res.status, a.fail_on, checks=checks, strict_complete=strict_complete),
            getattr(a, "run_info", None),
        )
        cur_fp = extract_assumption_footprint(probe_doc)
        adiff = compare_assumption_footprints(cur_fp, baseline_fp)
        print(format_assumption_diff(adiff))
        if adiff["regressed"]:
            actual_path = Path(f"{compare_assump}.actual")
            actual_path.parent.mkdir(parents=True, exist_ok=True)
            actual_path.write_text(
                json.dumps({"assumptions": cur_fp}, indent=2, sort_keys=True) + "\n",
                encoding="utf-8",
            )
            print(f"airlean: assumption footprint regressed; wrote {actual_path}", file=sys.stderr)
            res.status.untrusted.append(
                f"--compare-assumptions: assumption footprint regressed vs {shown_path(compare_assump)}"
            )
    if a.report:
        write_report(Path(a.report), res, title, env)
        print(f"report: {a.report}")
    if a.json or a.format or save:
        doc = findings_document(
            res, env,
            exit_code(res.findings, res.status, a.fail_on, checks=checks, strict_complete=strict_complete),
            getattr(a, "run_info", None),
        )
        if getattr(a, "_shard_meta", None):
            doc["shard"] = dict(a._shard_meta)
        text = json.dumps(doc, indent=1) + "\n"
        if a.json == "-":
            a.json_to.write(text)
        for f in {a.json, save} - {None, "-"}:
            Path(f).parent.mkdir(parents=True, exist_ok=True)
            Path(f).write_text(text)
        write_formats(doc, a)
        if save:
            print(f"findings: {save}")
    return res


def write_certificates(folder: Path, certs: list) -> None:
    """One file per witness certificate (airlean.engine.verify) in `folder`."""
    from airlean.engine.verify import file_name
    folder.mkdir(parents=True, exist_ok=True)
    for n, (_f, cert) in enumerate(certs, 1):
        (folder / file_name(cert, n)).write_text(json.dumps(cert, indent=1) + "\n")
    print(f"witness certificates: {len(certs)} in {shown_path(folder)}"
          + (f" (check one with `{airlean_command()} verify FILE`)" if certs else ""))


def write_formats(doc: dict, a, *, diagnostics=None, perf=None) -> None:
    """The --format outputs of a findings document: each to its FILE, or to stdout (a.json_to);
    with `github` also the step summary when $GITHUB_STEP_SUMMARY is set."""
    for fmt, file in a.format or ():
        text = output.render(fmt, doc, diagnostics=diagnostics, perf=perf)
        if file:
            Path(file).parent.mkdir(parents=True, exist_ok=True)
            Path(file).write_text(text)
        else:
            a.json_to.write(text)
        if fmt == "github" and os.environ.get("GITHUB_STEP_SUMMARY"):
            with open(os.environ["GITHUB_STEP_SUMMARY"], "a") as s:
                s.write(output.summary(doc))


# --------------------------------------------------------------------------- interrupts

KEPT: list = []     # what an interrupted run keeps, said in its note (check and record set it)
_stopping = _hurry = False      # an interrupt is being handled; a second one: no grace period
_flushing = False               # the findings so far are being reported; a second one: exit


def descendants(pid: int) -> list:
    """The processes below `pid` (macOS libproc), parents first."""
    if sys.platform != "darwin":
        return []
    import ctypes
    try:
        lib = ctypes.CDLL("/usr/lib/libproc.dylib")
    except OSError:
        return []
    buf = (ctypes.c_int * 4096)()
    out, todo = [], [pid]
    while todo:
        n = lib.proc_listchildpids(todo.pop(), buf, ctypes.sizeof(buf))
        kids = [k for k in buf[:max(0, min(n, len(buf)))] if k > 0 and k not in out]
        out += kids
        todo += kids
    return out


def stop_children(grace: float) -> None:
    """SIGTERM to the recorded programs' process groups and to every process below this one
    (interpreter and GPU workers, compilers), SIGKILL to what is left after `grace` seconds."""
    import signal
    from multiprocessing import resource_tracker

    from ..record.recorder import RUNNING
    # multiprocessing's resource tracker (started with a worker pool) ignores SIGINT and SIGTERM
    # and ends by itself when this process does, after freeing what the pool left: left alone,
    # not waited for (it would cost the whole grace period)
    tracker = getattr(resource_tracker._resource_tracker, "_pid", None)
    pids = [p for p in descendants(os.getpid()) if p != tracker]
    for sig in (signal.SIGTERM, signal.SIGKILL):
        for kill, who in [*((os.killpg, g) for g in RUNNING), *((os.kill, p) for p in pids)]:
            with contextlib.suppress(OSError):
                kill(who, sig)
        end = time.monotonic() + grace
        while sig == signal.SIGTERM and not _hurry and time.monotonic() < end:
            with contextlib.suppress(ChildProcessError):
                while os.waitpid(-1, os.WNOHANG)[0]:    # reap our children: no zombies
                    pass
            if not set(pids) & set(descendants(os.getpid())):
                return
            time.sleep(0.05)


def _interrupted(signum, _frame) -> None:
    """SIGINT (Ctrl-C) or SIGTERM: stop the program and the analysis, keep the recording, exit 3
    at once (decision in docs/usage.md, "Program status"). In the interpreter stage the findings
    so far are reported first (raise Interrupted, analyze._sem_parallel). A second signal skips
    the grace, or that report."""
    global _stopping, _hurry, _flushing
    import signal

    from .. import analyze
    from ..record.recorder import GRACE_SECONDS
    if _flushing:
        print("\nairlean: run not trustworthy: interrupted twice; nothing reported", file=sys.stderr,
              flush=True)
        os._exit(UNTRUSTED)
    if _stopping:
        _hurry = True
        return
    _stopping = True
    name = signal.Signals(signum).name
    print(f"\nairlean: {name}: stopping the program and the analysis", file=sys.stderr, flush=True)
    stop_children(GRACE_SECONDS)
    sys.stdout.flush()
    if analyze.interpreting:
        _flushing = True
        print("airlean: reporting the findings so far (a second interrupt exits at once)",
              file=sys.stderr, flush=True)
        raise Interrupted(name)
    print(f"airlean: run not trustworthy: interrupted{''.join(KEPT)}", file=sys.stderr, flush=True)
    os._exit(UNTRUSTED)


@contextlib.contextmanager
def interrupts_stop_the_run():
    """Within: SIGINT and SIGTERM run _interrupted (in the main thread only; restored after)."""
    import signal
    import threading
    if threading.current_thread() is not threading.main_thread():
        yield
        return
    global _stopping, _hurry, _flushing
    KEPT.clear()
    _stopping = _hurry = _flushing = False
    old = {s: signal.signal(s, _interrupted) for s in (signal.SIGINT, signal.SIGTERM)}
    try:
        yield
    finally:
        for s, h in old.items():
            signal.signal(s, h)


# --------------------------------------------------------------------------- core commands

def coverage_warning(out, n_dispatches: int) -> str | None:
    """A warning when the recorder saw GPU work it could not record (indirect command buffers,
    Metal 4, ...), read from the recording's `.meta.jsonl` exit lines. Without it a program whose
    launches all go through e.g. ICBs ends with "recorded 0 dispatches" and "no findings", which
    reads as a clean result although nothing was analysed."""
    from airlean.record.reader import iter_meta
    unsupported, execs = set(), 0
    for m in iter_meta(out):
        if m.get("phase") != "exit":
            continue
        unsupported.update(m.get("unsupported") or [])
        execs += (m.get("counts") or {}).get("executeCommandsInBuffer:withRange:", 0)
    if execs and n_dispatches == 0:
        # commands of indirect command buffers are recorded when they are encoded through
        # MTLIndirectComputeCommand; executed ICBs and nothing recorded means they were not
        # (GPU-encoded commands, or a recording made by an older recorder)
        unsupported.add("indirect command buffers")
    if not unsupported:
        return None
    what = ", ".join(sorted(unsupported))
    if n_dispatches == 0:
        return (f"WARNING: nothing was recorded, but the program used GPU features the recorder does "
                f"not capture ({what}); its kernels were NOT analysed")
    return (f"WARNING: the program also used GPU features the recorder does not capture ({what}); "
            f"launches made that way were NOT analysed")


_SIP_EXTRA = ("/Library/Developer/CommandLineTools/",)


def _is_sip_python(exe: str) -> bool:
    """True when `exe` (or its resolved realpath) is a SIP-protected system Python."""
    if not exe:
        return False
    from ..record.recorder import _PROTECTED
    prefixes = (*_PROTECTED, *_SIP_EXTRA)
    real = os.path.realpath(exe)
    return exe.startswith(prefixes) or real.startswith(prefixes)


def wrap_python_command(cmd, verb: str):
    """If `cmd` is a command sequence starting with a `.py` script, prepend `sys.executable`
    when the script exists and `sys.executable` is a non-SIP, executable interpreter. Raises
    `UsageError` if the `.py` file is missing/unreadable or `sys.executable` cannot be used."""
    if isinstance(cmd, str) or not cmd:
        return cmd
    w = cmd[0]
    if not w.endswith(".py"):
        return cmd
    if not os.path.isfile(w):
        raise UsageError(f"Python script not found: {w}")
    if not os.access(w, os.R_OK):
        raise UsageError(f"Python script is not readable: {w}")
    exe = sys.executable or ""
    if _is_sip_python(exe):
        raise UsageError(
            f"{w} is a Python script and {shown_path(exe)} is a SIP-protected system Python "
            f"that cannot be recorded: pass a non-system Python interpreter explicitly, e.g. "
            f"{airlean_command()} {verb} -- .venv/bin/python {shlex.join(cmd)}"
        )
    real = os.path.realpath(exe) if exe else ""
    if not real or not os.path.isfile(real) or not os.access(real, os.X_OK):
        raise UsageError(
            f"{w} is a Python script and {shown_path(exe) if exe else 'sys.executable'} is not "
            f"an executable Python interpreter: pass a non-system Python interpreter explicitly, e.g. "
            f"{airlean_command()} {verb} -- .venv/bin/python {shlex.join(cmd)}"
        )
    return [exe, *cmd]


def check_program(cmd, verb: str, *, resign_copy: bool = False) -> None:
    """Raise UsageError when the program's first word cannot run under the recorder: a script
    named without its interpreter, a command that does not exist, or an executable whose
    loader ignores the recorder (SIP, hardened runtime). verb: `check` or `record OUT`, for
    the command line the message suggests."""
    if isinstance(cmd, str):
        return
    if cmd and cmd[0].endswith(".py"):
        wrapped = wrap_python_command(cmd, verb)
        if isinstance(cmd, list):
            cmd[:] = wrapped
        else:
            cmd = wrapped
    w = cmd[0]
    if os.path.isfile(w) and not os.access(w, os.X_OK):
        raise UsageError(f"{w} is not a command: name the interpreter that runs it, e.g. "
                         f"{airlean_command()} {verb} -- {shown_path(sys.executable)} "
                         f"{shlex.join(cmd)}")
    from ..record.recorder import RecorderError, check_interposable
    try:
        check_interposable(w, allow_resign=resign_copy)
    except RecorderError as e:
        raise UsageError(str(e)) from None


def existing_recording(path: str) -> str:
    """`path`, or UsageError when there is no file there."""
    if not Path(path).is_file():
        raise UsageError(f"no recording at {path}")
    return path


def cmd_record(a) -> int:
    if Path(a.out).suffix != ".jsonl":
        raise UsageError(f"{a.out}: recording path must end in .jsonl")
    cmd = a.code if a.code is not None else a.cmd
    if not cmd:
        raise UsageError("nothing to record: give -c CODE or -- COMMAND")
    if not isinstance(cmd, str):
        cmd = wrap_python_command(cmd, f"record {a.out}")
    KEPT[:] = [f"; the recording so far is kept: {a.out}"]
    ds, st = _record(cmd, a.out, a, snapshot=not a.no_snapshot)
    print(f"recorded {len(ds)} launches -> {a.out}")
    for line in ran_in(a.out):
        print(line)
    status = RunStatus(untrusted=program_status(st, a))
    w = coverage_warning(a.out, len(ds))
    if w:
        print(w, file=sys.stderr)
    failed = bool(status.untrusted)
    if not ds and not a.allow_empty and not failed:
        status.untrusted.append(NOTHING_RECORDED)
    status.untrusted += recording_gaps(a.out, ds)
    return _finish([], status, program_failed=failed)


def cmd_analyze(a) -> int:
    from airlean.engine.sandbox import untrusted_run
    from airlean.engine.shard import parse_shard, partition_dispatches
    config.suppression(a.suppress)      # a bad suppression file is a usage error before the analysis
    read_baselines(a)
    rec = existing_recording(a.input)
    shard_spec = getattr(a, "shard", None)
    shard_pair = None
    if shard_spec:
        try:
            shard_pair = parse_shard(shard_spec)
        except ValueError as e:
            raise UsageError(str(e)) from e
    with untrusted_run(rec) if a.untrusted else contextlib.nullcontext():
        all_ds = load_jsonl(rec)
        if shard_pair is not None:
            idx, total = shard_pair
            shard_ds = partition_dispatches(all_ds, idx, total)
            a._shard_only = {d.key() for d in shard_ds}
            a._shard_pair = (idx, total)
            a._shard_meta = {"index": idx, "total": total, "selected": len(shard_ds), "total_launches": len(all_ds)}
        res = _analyze_and_print(all_ds, a, rec, path=rec)
        if a.perf:
            perf_channel(rec, gpu=not a.no_gpu and (not a.untrusted or a.allow_gpu))
        if getattr(a, "diagnostics", False):
            diagnostics_channel(rec)
    return _finish(res.findings, res.status, a.fail_on,
                   checks=getattr(res, "_strict_checks", None),
                   strict_complete=bool(getattr(a, "strict_complete", False)))


def cmd_merge(a) -> int:
    from airlean.engine.shard import merge_json_files
    try:
        merged = merge_json_files(a.inputs, out_path=a.output, fail_on=getattr(a, "fail_on", FAIL_ON))
    except (OSError, ValueError, json.JSONDecodeError) as e:
        raise UsageError(f"merge: {e}") from e
    if a.output is None:
        write_json("-", merged, indent=2)
    else:
        print(f"merged {len(a.inputs)} shard report(s) into {a.output}")
    return int(merged["exit_code"])


def cmd_stream(a) -> int:
    from airlean.record.stream import analyze_stream

    from ..analyze import Options
    opts = Options(
        gpu=not getattr(a, "no_gpu", False),
        sem=not getattr(a, "no_sem", False),
        hazard=not getattr(a, "no_hazard", False),
        symb=bool(getattr(a, "symbolic", False)),
        triage=bool(getattr(a, "triage", False)),
        repeats=int(getattr(a, "repeats", 3)),
        workers=int(getattr(a, "workers", 8)),
        sem_time_limit=getattr(a, "sem_time_limit", None) or (10 if getattr(a, "quick", False) else 60),
        max_per_kernel=(2 if getattr(a, "quick", False) else 0)
        if getattr(a, "max_per_kernel", None) is None else a.max_per_kernel,
        threadgroups=getattr(a, "threadgroups", None),
        budget=getattr(a, "budget", None),
    )
    res = analyze_stream(
        a.directory,
        pattern=a.pattern,
        options=opts,
        max_pending=a.max_pending,
        settle_s=a.settle,
        poll_interval_s=a.poll_interval,
        duration_s=a.duration,
        once=a.once,
    )
    fail_on = getattr(a, "fail_on", FAIL_ON)
    doc = res.to_dict(fail_on=fail_on)
    if a.json:
        write_json(a.json, doc, stream=getattr(a, "json_to", None), indent=2)
    else:
        print(
            f"stream: {res.segments_analysed} segment(s) analysed, "
            f"{res.segments_dropped} dropped, {len(res.findings)} finding(s)"
        )
    return _finish(res.findings, res.status, fail_on)


def perf_channel(rec, gpu: bool) -> None:
    """`analyze --perf`: the performance channel after the analysis. It never changes the
    findings or the exit status, so a failure in it is only reported (docs/usage.md)."""
    from airlean.report import perf
    try:
        perf.run(rec, gpu=gpu)
    except Exception as e:  # noqa: BLE001 - see above
        print(f"airlean: the performance channel failed: {type(e).__name__}: {e}", file=sys.stderr)


def cmd_perf(a) -> int:
    from airlean.report import perf
    if a.input == "diff":
        if len(a.rest) != 2:
            raise UsageError("usage: airlean perf diff OLD.perf.jsonl NEW.perf.jsonl [--json]")
        res = perf.diff(a.rest[0], a.rest[1])
        if a.json:
            write_json(a.json, res, stream=getattr(a, "json_to", None), indent=2)
        else:
            for ln in perf.format_diff(res, a.rest[0], a.rest[1]):
                print(ln)
        return 0
    if a.rest:
        raise UsageError(f"unexpected arguments to `airlean perf`: {' '.join(a.rest)}")
    if a.json is not None:
        raise UsageError("--json is only supported with `airlean perf diff`")
    perf.run(existing_recording(a.input), gpu=not a.no_gpu)
    return 0


def diagnostics_channel(rec) -> None:
    """`analyze --diagnostics`: non-tiered operational diagnostics after the analysis.
    Never changes findings or exit status."""
    from airlean.report import diagnostics
    try:
        diags = diagnostics.diagnose_recording(rec)
        print(diagnostics.format_diagnostics(diags))
    except Exception as e:  # noqa: BLE001 - non-tiered channel must not alter exit status
        print(f"airlean: diagnostics channel failed: {type(e).__name__}: {e}", file=sys.stderr)


def cmd_diagnose(a) -> int:
    from airlean.report import diagnostics
    rec = existing_recording(a.input)
    cmp = existing_recording(a.compare) if a.compare else None
    diags = diagnostics.diagnose_recording(rec, compare_to=cmp)
    if a.json:
        write_json(a.json, {
            "schema": "airlean-diagnostics",
            "schema_version": 1,
            "tiered": False,
            "diagnostics": [d.to_dict() for d in diags],
        }, stream=getattr(a, "json_to", None), indent=2)
    else:
        print(diagnostics.format_diagnostics(diags))
    return 0


def program_name(cmd) -> str:
    """A short name for the checked program: the script (`x.py`), the module (`-m x`), the
    executable, or `code` for -c."""
    name = "code"
    if not isinstance(cmd, str):
        name = Path(cmd[0]).name
        for i, w in enumerate(cmd):
            if w.endswith(".py") or (w == "-m" and i + 1 < len(cmd) and name.startswith("python")):
                name = Path(w).stem if w.endswith(".py") else cmd[i + 1]
                break
    return re.sub(r"[^\w.-]", "_", name)[:40] or "program"


def new_check_recording(cmd) -> Path:
    """out/recordings/check/NAME/NAME.jsonl, NAME being the program, the time and this
    process's pid. The folder is created here, exclusively, so a name is never reused;
    it also holds the recording's libs/, so deleting it deletes all of the recording."""
    from ..paths import recordings
    base = f"{program_name(cmd)}-{time.strftime('%Y%m%d-%H%M%S')}-{os.getpid()}"
    for i in range(1000):
        name = base + (f"-{i}" if i else "")
        try:
            recordings("check", name).mkdir(mode=0o700, parents=True)
        except FileExistsError:
            continue
        return recordings("check", name, name + ".jsonl")
    raise ToolError(f"no free recording name {base}-N under {recordings('check')}")


def recording_files(out) -> list:
    """The files of recording `out` (the dispatch file and its side files) that exist."""
    from airlean.record.reader import files
    return [p for p in files(out) if p.exists()]


def recording_size(out, own_folder: bool) -> int:
    """Bytes of recording `out`; with own_folder, of its whole folder (libs/ included)."""
    files = Path(out).parent.rglob("*") if own_folder else recording_files(out)
    return sum(p.stat().st_size for p in files if p.is_file())


DEDUPE_N = 2    # check snapshots each launch signature at most this often (MTLREC_DEDUPE_N)
# Common data-dependent kernel patterns kept past MTLREC_DEDUPE_N so distinct index buffers are not
# collapsed during recording (overridden when the user sets MTLREC_KEEP_KERNELS explicitly).
DEFAULT_KEEP_KERNELS = (
    "*gather*", "*scatter*", "*index*", "*embed*", "*topk*",
    "*sort*", "*nonzero*", "*sparse*", "*take*", "*put*",
)


def cmd_check(a) -> int:
    cmd = a.code if a.code is not None else a.cmd
    if not cmd:
        raise UsageError("nothing to check: give -c CODE or -- COMMAND")
    if not isinstance(cmd, str):
        cmd = wrap_python_command(cmd, "check")
    if a.out and Path(a.out).suffix != ".jsonl":
        raise UsageError(f"--out {a.out}: a recording's name ends in .jsonl")
    if a.symbolic:
        from ..analyze import _require_symbcheck
        _require_symbcheck()       # before the program runs, not after
    config.suppression(a.suppress)     # a bad suppression file is a usage error before it runs too
    read_baselines(a, cmd)
    _dedupe_env = (os.environ.get("MTLREC_DEDUPE_N") or "").strip()
    try:
        _dedupe_val = int(_dedupe_env) if _dedupe_env else DEDUPE_N
    except ValueError:
        raise UsageError(f"MTLREC_DEDUPE_N={_dedupe_env!r}: expected an integer") from None
    from airlean.report.output import repo_state
    a.run_info = {"command": cmd, "repo": repo_state()}
    own = not a.out                 # the recording has a folder of its own
    out = Path(a.out) if a.out else new_check_recording(cmd)
    from ..paths import results
    save = results("check", (out.stem if own else f"{out.stem}-{time.strftime('%Y%m%d-%H%M%S')}-"
                                                   f"{os.getpid()}") + ".json")
    a.dedupe_n = _dedupe_val if _dedupe_val > 0 else None
    if a.dedupe_n and "MTLREC_KEEP_KERNELS" not in os.environ:
        a.keep_kernels = list(DEFAULT_KEEP_KERNELS)
    KEPT[:] = [f"; nothing was analysed; the recording is kept: {out} (`airlean analyze {out}` "
               f"analyses it)"]
    try:
        ds, st = _record(cmd, str(out), a)
    except BaseException:
        if own and not recording_files(out):     # nothing was recorded: no empty folder left
            shutil.rmtree(out.parent, ignore_errors=True)
        raise
    print(f"recorded {len(ds)} launches of {len({d.kernel for d in ds})} kernels "
          f"({size_text(recording_size(out, own))}) -> {out}")
    for line in ran_in(out):
        print(line)
    if w := doctor.untested_warning():      # verdicts are validated on doctor.TESTED builds only
        print(w, file=sys.stderr)
    untrusted = program_status(st, a)
    if st.timed_out:
        print(f"analysing the {len(ds)} dispatches recorded before the time limit")
    w = coverage_warning(out, len(ds))
    if w:
        print(w, file=sys.stderr)
    try:
        if getattr(a, "live_validation", False):       # a second run under shader validation (airlean/gpu/live.py)
            from airlean.gpu import live
            print("running the program again under Metal's shader and API validation (--live-validation)")
            a.live = live.run(
                cmd,
                out.with_name(out.stem + "-live.jsonl"),
                a.timeout,
                resign_copy=bool(getattr(a, "resign_copy", False)),
            )
        res = _analyze_and_print(ds, a, "check", path=str(out), untrusted=untrusted, save=save,
                                 rerecord_cmd=None if untrusted else cmd)
    except BaseException:
        print(f"airlean: the recording is kept: {out}", file=sys.stderr)
        raise
    has_findings = bool(res.findings)
    if getattr(a, "live", None) and not a.keep:
        for p in recording_files(a.live.rec):
            p.unlink(missing_ok=True)
    if a.keep or res.status.interrupted or has_findings:
        why = ("" if a.keep else
               f" (`airlean analyze {out}` analyses all of it)" if res.status.interrupted else
               " (findings reported; `airlean clean` removes old recordings)")
        print(f"recording kept: {out}{why}")
    else:       # no findings; the findings are saved, the raw recording goes
        if own:
            shutil.rmtree(out.parent, ignore_errors=True)
        for p in recording_files(out):
            p.unlink(missing_ok=True)
        print("recording deleted (--keep keeps it)")
    return _finish(res.findings, res.status, a.fail_on, program_failed=bool(untrusted),
                   checks=getattr(res, "_strict_checks", None),
                   strict_complete=bool(getattr(a, "strict_complete", False)))


DEMO_TEXT = """
What happened: `{check} -- {python} {prog}` ran the program with the recorder,
then replayed its kernel launches with the data they had, on the GPU and in AIRLean's Lean
evaluator of their AIR.
  [CONFIRMED]  Metal's shader validation layer, on the GPU, saw a read past the end of the input
               buffer: the last thread reads inp[i + 1] with i + 1 equal to the array's length.
  [DEFINITE]   The evaluator found the same read with the real inputs, and names a thread
               that makes it and the buffer ('inp'), whose size is 16384 bytes.
  coverage     What was analysed: here every threadgroup of every launch, with the real inputs.
Exit status 1: there is a finding ({exit_codes}). The recording is kept so the `next:` commands
work; the findings stay in the file named on the `findings:` line.

The fixed twin gives no findings:  {check} -- {python} {fixed}
Check your own kernel the same way: {custom}. Tiers: {tiers}."""


#: the top-level keys every findings document has (docs/schema/findings-v1.json, "required")
DOC_REQUIRED = ("schema", "schema_version", "airlean_version", "environment", "cwd", "exit_code", "notes",
                "stats", "coverage", "findings", "not_analysed")


def _load_report_diagnostics(path: str | None) -> list | None:
    if not path:
        return None
    p = Path(path)
    if not p.exists():
        raise UsageError(f"no diagnostics input {p}")
    if p.suffix == ".json":
        try:
            obj = json.loads(p.read_text(encoding="utf-8"))
        except ValueError as e:
            raise UsageError(f"{p}: invalid diagnostics JSON: {e}") from None
        if isinstance(obj, dict) and isinstance(obj.get("diagnostics"), list):
            return obj["diagnostics"]
        if isinstance(obj, list):
            return obj
        raise UsageError(f"{p}: expected a diagnostics JSON list or {{\"diagnostics\": [...]}}")
    from airlean.report import diagnostics
    return [d.to_dict() for d in diagnostics.diagnose_recording(p)]


def _load_report_perf(path: str | None) -> dict | None:
    if not path:
        return None
    from airlean.report import perf
    head, notes = perf.load(path)
    return {"header": head, "notes": [n.to_dict() for n in notes]}


def cmd_report(a) -> int:
    """Convert a findings document (--json, out/results/check/) to the --format outputs."""
    if not a.format:
        raise UsageError("give at least one --format")
    try:
        doc = json.loads(Path(a.input).read_text())
    except (OSError, ValueError) as e:
        raise UsageError(f"{a.input}: not a findings document: {e}") from None
    if not isinstance(doc, dict) or (doc.get("schema"), doc.get("schema_version")) != ("airlean-findings", 1):
        raise UsageError(f"{a.input}: not a findings document of schema version 1 (docs/schema/findings-v1.json)")
    missing = [k for k in DOC_REQUIRED if k not in doc]
    if missing:
        raise UsageError(f"{a.input}: not a complete findings document: no {', '.join(missing)}")
    diags = _load_report_diagnostics(getattr(a, "diagnostics", None))
    pf = _load_report_perf(getattr(a, "perf", None))
    write_formats(doc, a, diagnostics=diags, perf=pf)
    return 0


def cmd_diff(a) -> int:
    """Compare two saved findings documents (`airlean diff A.json B.json`)."""
    from airlean.report import diff as diffmod
    old_doc = diffmod.load_findings_doc(a.old)
    new_doc = diffmod.load_findings_doc(a.new)
    res = diffmod.diff_documents(
        old_doc,
        new_doc,
        include_suppressed=a.include_suppressed,
        old_path=a.old,
        max_age_days=getattr(a, "max_baseline_age", 30),
    )
    code = diffmod.diff_exit_code(res, fail_on=a.fail_on, fail_on_coverage_drop=a.fail_on_coverage_drop)
    res["exit_code"] = code
    if a.json:
        write_json(a.json, res, stream=getattr(a, "json_to", None), indent=1)
    md_out = getattr(a, "markdown", None)
    if md_out:
        md_text = diffmod.format_diff_markdown(res, old_label=a.old, new_label=a.new)
        p = Path(md_out)
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(md_text, encoding="utf-8")
    if a.json != "-":
        fmt = getattr(a, "diff_format", "text")
        if fmt == "markdown":
            sys.stdout.write(diffmod.format_diff_markdown(res, old_label=a.old, new_label=a.new))
        else:
            sys.stdout.write(diffmod.format_diff(res, old_label=a.old, new_label=a.new))
    return code


def cmd_kernel(a) -> int:
    from airlean.checks import kernel

    def _resolve_compile_flags(fp, sp):
        proj = kernel.discover_project_flags(
            fp,
            compile_commands=getattr(a, "compile_commands", None),
            xcconfigs=getattr(a, "xcconfigs", None) or (),
        )
        includes = list(proj["include_dirs"]) + list(sp.get("include") or ()) + list(a.includes or ())
        defines = dict(proj["defines"])
        for def_key in ("define", "defines"):
            spec_defs = sp.get(def_key) or ()
            if isinstance(spec_defs, dict):
                for k, v in spec_defs.items():
                    defines[str(k)] = None if v is None else str(v)
            else:
                for item in spec_defs:
                    k, v = kernel.parse_define(str(item))
                    defines[k] = v
        for item in a.defines or ():
            k, v = kernel.parse_define(item)
            defines[k] = v
        compile_flags = list(proj["compile_flags"]) + list(sp.get("compile_flags") or ()) + list(a.compile_flags or ())
        std = a.std if a.std is not None else (sp.get("std") or proj["std"])
        sp_math = sp.get("math_mode")
        if sp_math is None and "fast_math" in sp:
            sp_math = "fast" if sp["fast_math"] else "safe"
        math_mode = a.math_mode if a.math_mode is not None else (sp_math or proj["math_mode"])
        fp32_math = a.fp32_math if a.fp32_math is not None else (sp.get("fp32_math") or proj["fp32_math"])
        return includes, defines, compile_flags, std, math_mode, fp32_math

    if getattr(a, "msl_matrix", False):
        sp = kernel.load_spec(a.spec) if a.spec else {}
        fp = a.file or sp.get("file")
        if not fp:
            raise UsageError("give FILE.metal for --msl-matrix")
        includes, defines, compile_flags, _std, _math_mode, _fp32_math = _resolve_compile_flags(fp, sp)
        from ..air import matrix as msl_matrix
        stds = [s.strip() for s in a.matrix_stds.split(",") if s.strip()] if a.matrix_stds else None
        fm_modes = (False, True) if a.matrix_fast_math else (False,)
        res = msl_matrix.compile_matrix(
            fp,
            stds=stds,
            fast_math_modes=fm_modes,
            include_dirs=includes,
            defines=defines,
            extra_flags=compile_flags,
            verify_air_ir=a.matrix_verify,
            check_lean_parse=a.matrix_lean_parse,
        )
        doc = res.to_dict()
        if a.json:
            write_json(a.json, doc, stream=getattr(a, "json_to", None), indent=2)
        else:
            print(res.summary())
        any_failed = any(not c.ok or c.air_verified is False or c.air_parsed is False for c in res.cells)
        return 1 if any_failed else 0
    if getattr(a, "batch", None):
        p = Path(a.batch)
        if not p.is_file():
            raise UsageError(f"batch file not found: {a.batch}")
        specs = []
        for lineno, line in enumerate(p.read_text(encoding="utf-8").splitlines(), 1):
            s = line.strip()
            if not s:
                continue
            try:
                specs.append(json.loads(s))
            except ValueError as exc:
                raise UsageError(f"{a.batch}:{lineno}: invalid JSON ({exc})") from None
        sem_limit = a.sem_time_limit if a.sem_time_limit is not None else (10.0 if a.quick else 30.0)
        max_pk = (2 if a.quick else 0) if a.max_per_kernel is None else a.max_per_kernel
        res = kernel.check_batch(
            specs,
            no_gpu=a.no_gpu,
            sem=not a.no_sem,
            repeats=a.repeats,
            workers=a.workers,
            sem_time_limit=sem_limit,
            threadgroups=a.threadgroups or "all",
            max_per_kernel=max_pk,
            budget=getattr(a, "budget", None),
            preview=bool(getattr(a, "preview", False)),
            fail_on=a.fail_on,
        )
        codes = {r["exit_code"] for r in res}
        rc = OK
        for code in (USAGE, FINDINGS, TOOL, UNTRUSTED):
            if code in codes:
                rc = code
                break
        want_v1 = bool(getattr(a, "findings_v1", False))
        fdoc = kernel.batch_to_findings_doc(res, exit_code=rc, no_gpu=a.no_gpu) if (want_v1 or a.format) else None
        if fdoc is not None and a.format:
            write_formats(fdoc, a)
        doc = fdoc if want_v1 else {"schema": "airlean-kernel-batch", "schema_version": 1, "results": res}
        if a.json or not a.format:
            write_json(a.json or "-", doc, stream=getattr(a, "json_to", None) if a.json == "-" else sys.stdout, indent=1)
        return rc

    if getattr(a, "list_kernels", False):
        sp = kernel.load_spec(a.spec) if a.spec else {}
        fp = a.file or sp.get("file")
        if not fp:
            raise UsageError("give FILE.metal / FILE.metallib for --list-kernels")
        includes, defines, compile_flags, std, math_mode, fp32_math = _resolve_compile_flags(fp, sp)
        items = kernel.list_kernels(
            fp, include_dirs=includes, defines=defines, std=std,
            math_mode=math_mode, fp32_math=fp32_math, compile_flags=compile_flags,
        )
        if a.json:
            write_json(a.json, {"file": str(fp), "kernels": items}, stream=getattr(a, "json_to", None), indent=2)
        else:
            sys.stdout.write(kernel.format_kernel_list(items))
        return 0
    def _build_and_opts():
        sp = kernel.load_spec(a.spec) if a.spec else {}
        fp = a.file or sp.get("file")
        nm = a.name or sp.get("kernel")
        gs = a.grid if a.grid is not None else sp.get("grid")
        ts = a.threadgroup if a.threadgroup is not None else sp.get("threadgroup")
        if not fp:
            raise UsageError("give FILE.metal / FILE.metallib or set 'file' in --spec")
        includes, defines, compile_flags, std, math_mode, fp32_math = _resolve_compile_flags(fp, sp)
        if getattr(a, "auto", False):
            from airlean.checks import harness
            if not nm:
                listed = kernel.list_kernels(
                    fp, include_dirs=includes, defines=defines, std=std,
                    math_mode=math_mode, fp32_math=fp32_math, compile_flags=compile_flags,
                )
                if not listed:
                    raise UsageError(f"no compute kernels found in {fp}")
                nm = str(listed[0]["name"])
            auto_sp = harness.synthesize_auto_spec(
                fp, nm,
                grid=kernel.dims(str(gs)) if gs is not None else (64, 1, 1),
                threadgroup=kernel.dims(str(ts)) if ts is not None else (32, 1, 1),
                dispatch_kind=a.dispatch_kind or sp.get("dispatch_kind") or "threads",
                fast_math=(math_mode != "safe"),
                std=std,
                validate=False,
            )
            sp = {**auto_sp, **sp}
            gs = gs if gs is not None else auto_sp["grid"]
            ts = ts if ts is not None else auto_sp["threadgroup"]
        if not nm:
            raise UsageError("give --kernel NAME or set 'kernel' in --spec")
        if gs is None:
            raise UsageError("give --grid X[,Y,Z] or set 'grid' in --spec")
        if ts is None:
            raise UsageError("give --threadgroup X[,Y,Z] or set 'threadgroup' in --spec")

        def _to_dims(v):
            if isinstance(v, (list, tuple)) and 1 <= len(v) <= 3:
                t = tuple(int(x) for x in v) + (1,) * (3 - len(v))
                if min(t) < 1:
                    raise UsageError(f"bad size {v!r}: give positive integers")
                return t
            return kernel.dims(str(v))

        buf_specs = list(sp.get("buffers") or ()) + list(a.bufs or ())

        fcs = {}
        spec_fcs = sp.get("function_constants") or ()
        if isinstance(spec_fcs, dict):
            for k, v in spec_fcs.items():
                if isinstance(v, dict) and "type" in v and "raw" in v:
                    fcs[str(k)] = v
                else:
                    fk, fv = kernel.parse_fc(f"{k}={v}")
                    fcs[fk] = fv
        else:
            for item in spec_fcs:
                fk, fv = kernel.parse_fc(str(item))
                fcs[fk] = fv
        for item in a.fcs or ():
            fk, fv = kernel.parse_fc(item)
            fcs[fk] = fv

        tgmem = {}
        spec_tg = sp.get("threadgroup_memory") or ()
        if isinstance(spec_tg, dict):
            for k, v in spec_tg.items():
                tk, tv = kernel.parse_tgmem(f"{k}={v}")
                tgmem[tk] = tv
        else:
            for item in spec_tg:
                tk, tv = kernel.parse_tgmem(str(item))
                tgmem[tk] = tv
        for item in a.tgmems or ():
            tk, tv = kernel.parse_tgmem(item)
            tgmem[tk] = tv

        tex_by_idx = {}
        for item in sp.get("textures") or ():
            t = item if isinstance(item, dict) else kernel.parse_tex(str(item))
            tex_by_idx[int(t["index"])] = t
        for item in a.textures or ():
            t = kernel.parse_tex(item)
            tex_by_idx[int(t["index"])] = t

        dispatch_kind = a.dispatch_kind or sp.get("dispatch_kind") or "threads"
        effective_spec = ({**sp, "buffers": buf_specs, "function_constants": fcs} if a.spec else None)

        d = kernel.build_dispatch(
            fp, nm, _to_dims(gs), _to_dims(ts),
            [kernel.buffer_entry_bytes(s) for s in buf_specs],
            include_dirs=includes, defines=defines, std=std, math_mode=math_mode,
            fp32_math=fp32_math, compile_flags=compile_flags,
            function_constants=fcs, threadgroup_memory=tgmem,
            textures=[tex_by_idx[i] for i in sorted(tex_by_idx)],
            dispatch_kind=dispatch_kind,
            spec=effective_spec,
        )
        return d, fp, includes

    if a.watch:
        import contextlib
        import io

        from . import watch

        def _run_watch_once():
            d, fp, _ = _build_and_opts()
            with contextlib.redirect_stdout(io.StringIO()):
                res = _analyze_and_print([d], a, f"airlean kernel {fp}")
            rc = _finish(res.findings, res.status, a.fail_on,
                         checks=getattr(res, "_strict_checks", None),
                         strict_complete=bool(getattr(a, "strict_complete", False)))
            return res.findings, rc

        def _get_watch_paths():
            sp = kernel.load_spec(a.spec) if a.spec else {}
            fp = a.file or sp.get("file")
            extra = tuple(getattr(a, "watch_includes", None) or ())
            if not fp:
                base = [Path(a.spec).resolve()] if a.spec else []
                return base + [Path(p).expanduser().resolve() for p in extra]
            proj = kernel.discover_project_flags(
                fp,
                compile_commands=getattr(a, "compile_commands", None),
                xcconfigs=getattr(a, "xcconfigs", None) or (),
            )
            includes = list(proj["include_dirs"]) + list(sp.get("include") or ()) + list(a.includes or ())
            return watch.discover_watched_files(fp, includes, extra_paths=extra, spec_path=a.spec)

        if getattr(kernel.watch_loop, "__module__", "") != "airlean.checks.kernel":
            return kernel.watch_loop(_run_watch_once, _get_watch_paths, interval=a.watch_interval)
        return watch.watch_kernel(_run_watch_once, _get_watch_paths, interval=a.watch_interval)

    d, file_path, _ = _build_and_opts()
    res = _analyze_and_print([d], a, f"airlean kernel {file_path}")
    if getattr(a, "abi_schema", None):
        from airlean.checks import abi
        from airlean.dispatch import Finding
        ap = Path(a.abi_schema)
        if not ap.is_file():
            raise UsageError(f"--abi-schema file not found: {ap}")
        schemas: list[tuple[abi.HostStructLayout, abi.AirStructLayout]] = []
        if ap.suffix == ".json":
            raw = json.loads(ap.read_text(encoding="utf-8"))
            items = raw if isinstance(raw, list) else [raw]
            for item in items:
                h_src = item["host"] if isinstance(item, dict) and "host" in item else item
                host_l = abi.extract_from_schema(h_src)
                if isinstance(item, dict) and "air" in item:
                    af = item["air"]
                    air_l = abi.compute_msl_struct_layout(af["name"], af["fields"], packed=bool(af.get("packed", False)))
                else:
                    air_l = abi.compute_msl_struct_layout(
                        host_l.name,
                        [(f.get("name", f"f{i}"), str(f.get("msl_type") or f.get("type") or "uint32"))
                         for i, f in enumerate(h_src.get("fields") or ())],
                        packed=bool(h_src.get("packed", False)),
                    )
                schemas.append((host_l, air_l))
        else:
            for sname, host_l in abi.extract_from_clang(ap).items():
                air_l = abi.compute_msl_struct_layout(sname, [(f.name, "uint32") for f in host_l.fields])
                schemas.append((host_l, air_l))
        for host_l, air_l in schemas:
            for mm in abi.check_struct_abi(host_l, air_l):
                res.findings.append(Finding(
                    kind=f"abi-{mm.kind}", tier=DEFINITE if mm.tier == "definite" else SUSPECT, kernel=d.kernel,
                    message=f"ABI mismatch ({mm.kind}) in struct {mm.struct_name}.{mm.field_name}: host={mm.host_value} vs air={mm.air_value}",
                    details={"source": "abi_layout", **mm.details},
                ))
    if getattr(a, "tg_sweep", False):
        from airlean.checks import tg_sweep
        ll_p = next(iter(res.air.values()), None)
        if ll_p and Path(ll_p).is_file():
            sw = tg_sweep.run_tg_sweep(d, ll_p)
            seen_k = {(f.kind, f.line, f.tier) for f in res.findings}
            for f in sw.all_findings:
                if (f.kind, f.line, f.tier) not in seen_k:
                    seen_k.add((f.kind, f.line, f.tier))
                    res.findings.append(f)
    return _finish(res.findings, res.status, a.fail_on,
                   checks=getattr(res, "_strict_checks", None),
                   strict_complete=bool(getattr(a, "strict_complete", False)))


def cmd_export(a) -> int:
    rec = existing_recording(a.input)
    seq, pid = a.seq, a.pid
    if a.fingerprint:
        if seq is not None:
            raise UsageError("give either --seq or --fingerprint, not both")
        from airlean.report.explain import resolve_fingerprint
        seq, pid = resolve_fingerprint(rec, a.fingerprint, pid=pid, allow_gpu=True)
    elif seq is None:
        raise UsageError("give --seq N or --fingerprint ID")
    if a.gputrace:
        from airlean.report.perf import gputrace
        gputrace(rec, seq, a.out, pid=pid)
        return 0
    if a.seq_b is not None:
        from airlean.report.export import export_pair
        export_pair(rec, seq, a.seq_b, a.out, pid=pid, relation=a.relation, air_a=a.air)
        return 0
    from airlean.report.export import export
    export(rec, seq, a.out, pid=pid, air=a.air, minimise=not a.no_minimise)
    return 0


def _example_file(name: str) -> Path:
    """Return `examples/<name>` in a source checkout, else the bundled `airlean/examples/<name>`."""
    from ..paths import REPO
    repo_p = REPO / "examples" / name
    if repo_p.is_file():
        return repo_p
    pkg_p = Path(__file__).resolve().parents[1] / "examples" / name
    if pkg_p.is_file():
        return pkg_p
    raise ToolError(f"bundled example {name} not found")


def cmd_report_fp(a) -> int:
    from ..tools import report_fp
    report_fp.run(existing_recording(a.input), a.seq, fingerprint=a.fingerprint, pid=a.pid,
                  out=a.out, air=a.air, minimise=not a.no_minimise,
                  archive=getattr(a, "archive", None))
    return 0


def cmd_demo(a) -> int:
    """`check` on a bundled kernel with an out-of-bounds read, then what the output says.
    Uses MLX when installed, else PyTorch, else the bundled PyObjC Metal example."""
    import importlib.util

    from airlean.engine.findings import REPO_URL

    from ..paths import REPO
    lib = next((x for x in ("mlx", "torch") if importlib.util.find_spec(x)), "metal")
    prog = _example_file(f"{lib}_oob.py")
    fixed = _example_file(f"{lib}_oob_fixed.py")
    label = {"mlx": "MLX", "torch": "PyTorch", "metal": "Metal"}[lib]
    print(f"airlean demo: checking {shown_path(prog)}, a custom {label} kernel "
          f"whose last thread reads one element past the end of its input\n", flush=True)
    ck = build_parser().parse_args(["check", "-q", "--", sys.executable, str(prog)])
    ck.cmd = ck.cmd[1:]
    code = cmd_check(ck)
    if code == FINDINGS:
        # the commands as typed here: this interpreter and entry point, never a bare `python`
        from airlean.engine.findings import _docs_ref
        docs = REPO / "docs"
        doc_ref = (lambda f: shown_path(docs / f)) if docs.is_dir() else (
            lambda f: f"{REPO_URL}/blob/{_docs_ref()}/docs/{f}"
        )
        print(DEMO_TEXT.format(check=f"{airlean_command()} check", python=shown_path(sys.executable),
                               prog=shown_path(prog), fixed=shown_path(fixed),
                               exit_codes=doc_ref("usage.md#exit-codes"),
                               custom=doc_ref("custom-kernels.md"),
                               tiers=doc_ref("findings.md")))
    else:
        print(f"\nThe demo expects a CONFIRMED and a DEFINITE oob-read and did not get them (exit "
              f"{code}). Run `{airlean_command()} doctor --probes`, and report the output above if it "
              f"passes.")
    return code


# --------------------------------------------------------------------------- tool commands

def cmd_setup(a) -> int:
    from ..tools import setup
    return setup.run(mlx_air=a.mlx_air or (), lean=a.lean, python=a.python, rebuild=a.rebuild,
                     jobs=a.jobs, force=a.force)


def cmd_env(a) -> int:
    """`export` lines that make the programs a shell starts record into one recording, without
    the check / record wrapper (airlean.check needs it, docs/api.md)."""
    from ..record.recorder import PYHOOK, recorder_env
    if a.out and Path(a.out).suffix != ".jsonl":
        raise UsageError(f"--out {a.out}: a recording's name ends in .jsonl")
    if a.out:
        out = Path(a.out).resolve()
    else:
        from ..paths import recordings
        name = f"env-{time.strftime('%Y%m%d-%H%M%S')}-{os.getpid()}"
        recordings("env", name).mkdir(mode=0o700, parents=True)
        out = recordings("env", name, name + ".jsonl")
    out.parent.mkdir(mode=0o700, parents=True, exist_ok=True)
    for k, v in recorder_env(out, {}).items():
        print(f"export {k}={shlex.quote(str(PYHOOK)) + '${PYTHONPATH:+:$PYTHONPATH}' if k == 'PYTHONPATH' else shlex.quote(v)}")
    print(f"# programs started from this shell now record into {out}; "
          f"`{airlean_command()} analyze {out}` analyses it")
    return 0


def cmd_doctor(a) -> int:
    if getattr(a, "json", None):
        checks, code = doctor.collect(with_probes=a.probes)
        doc = doctor.to_document(checks, code)
        write_json(a.json, doc, stream=getattr(a, "json_to", None), indent=1)
        return code
    return doctor.run(with_probes=a.probes)


def cmd_selftest(a) -> int:
    from ..tools import selftest
    return selftest.run(full=a.full, share=a.share, conformance=a.conformance, no_gpu=a.no_gpu)


def cmd_clean(a) -> int:
    from ..tools import clean
    return clean.run(recordings=a.recordings, cache=a.cache, results=a.results,
                     older_than=a.older_than, yes=a.yes)


def cmd_verify(a) -> int:
    """Re-check witness certificates (airlean.engine.verify): exit 1 if one is refuted, else 3 if one
    could not be checked, else 0; 4 without airlean-check."""
    from airlean.engine.verify import REFUTED, SCHEMA, UNCHECKED, lean_check
    worst = 0
    for name in a.certs:
        try:
            cert = json.loads(Path(name).read_text())
        except (OSError, ValueError) as e:
            raise UsageError(f"cannot read the certificate {name}: {e}") from None
        if not isinstance(cert, dict) or cert.get("schema") != SCHEMA:
            raise UsageError(f"{name} is not a witness certificate ({SCHEMA}; `analyze --witness DIR` "
                             f"writes them)")
        limits = {k: getattr(a, k, None) for k in ("max_bytes", "max_steps", "max_moves", "max_trace", "max_releases")}
        limits = {k: v for k, v in limits.items() if v is not None}
        verdict, why = lean_check(name, a.recording, limits=limits or None)
        why += " (Lean)"
        f = cert.get("finding") or {}
        print(tidy(f"{name}: {verdict}: {f.get('kind')} in {(cert.get('dispatch') or {}).get('kernel')} "
                   f"(AIR line {f.get('line')}): {why}"))
        worst = max(worst, {REFUTED: 2, UNCHECKED: 1}.get(verdict, 0))
    return (OK, UNTRUSTED, FINDINGS)[worst]


# --------------------------------------------------------------------------- airlean rec

def cmd_rec(a) -> int:
    """`rec info` (exit 0), `rec validate` (exit 0 valid, 4 corrupt, 3 incomplete),
    `rec rotate PID` (signal a running recorded process to call `mtlrec_rotate`),
    `rec pack` / `rec unpack` (portable redacted recording archives)."""
    if a.rec_cmd == "pack":
        from airlean.record.pack import pack_recording
        out_arc = a.out or f"{a.input}.pack.tar.gz"
        m = pack_recording(
            a.input,
            out_arc,
            redact_weights=a.redact_weights,
            weight_min_bytes=a.weight_min_bytes,
        )
        print(
            f"packed {m['dispatches']} dispatches and {len(m['libraries'])} metallib(s) -> {m['archive']}"
            + (" (weights redacted)" if m["redacted_weights"] else "")
        )
        return 0
    if a.rec_cmd == "unpack":
        from airlean.record.pack import unpack_recording
        rec = unpack_recording(a.archive, a.out)
        print(f"unpacked -> {rec}")
        return 0
    if a.rec_cmd == "rotate":
        import signal
        if a.pid <= 0:
            raise UsageError(f"invalid PID: {a.pid}")
        if a.to and not a.recording:
            raise UsageError("--to requires --recording BASE.jsonl (the server's initial MTLREC_OUT)")
        ctl: Path | None = None
        if a.to:
            base = Path(a.recording)
            target = Path(a.to).resolve()
            target.parent.mkdir(parents=True, exist_ok=True)
            ctl = Path(f"{base}.rotate-target")
            tmp = Path(f"{base}.rotate-target.{os.getpid()}.tmp")
            try:
                tmp.write_text(f"{target}\n", encoding="utf-8")
                os.replace(tmp, ctl)
            except BaseException:
                tmp.unlink(missing_ok=True)
                raise
        try:
            os.kill(a.pid, signal.SIGUSR1)
        except ProcessLookupError:
            if ctl is not None:
                ctl.unlink(missing_ok=True)
            raise UsageError(f"no process with PID {a.pid}") from None
        except PermissionError as exc:
            if ctl is not None:
                ctl.unlink(missing_ok=True)
            raise UsageError(f"cannot signal PID {a.pid}: {exc}") from None
        dest = f" -> {a.to}" if a.to else ""
        print(f"sent SIGUSR1 to PID {a.pid} to rotate recording{dest}")
        return 0

    from airlean.record.validate import info, validate
    r = validate(existing_recording(a.input))
    if a.rec_cmd == "info":
        print("\n".join(info(a.input, r)))
        return 0
    for line in [*(f"problem: {x}" for x in r.problems),
                 *([f"... and {r.n_problems - len(r.problems)} more problem(s)"]
                   if r.n_problems > len(r.problems) else []),
                 *(f"gap: {x}" for x in r.gaps), *(f"note: {x}" for x in r.notes)]:
        print(line)
    status = (f"corrupt, {r.n_problems} problem(s)" if r.n_problems else
              f"incomplete, {len(r.gaps)} gap(s)" if r.gaps else "valid")
    print(f"{a.input}: {status} ({sum(r.images.values())} dispatch lines checked)")
    return r.exit_code()




def _nan_origin(a) -> int:
    if a.code is None:
        words = ([a.input] if a.input else []) + list(a.cmd or [])
        if words and not words[0].endswith(".jsonl") and words[0].endswith(".py"):
            wrapped = wrap_python_command(words, "nan-origin")
            a.input, a.cmd = wrapped[0], wrapped[1:]
    from airlean.checks.nan import cmd_nan_origin
    return cmd_nan_origin(a)


def _explain(a) -> int:
    from airlean.report.explain import cmd_explain
    return cmd_explain(a)


def _prove(a) -> int:
    from airlean.checks.prove import cmd_prove
    return cmd_prove(a)


def _verify_opt(a) -> int:
    from airlean.checks.opt import cmd_verify_opt
    return cmd_verify_opt(a)


def cmd_metallib_audit(a) -> int:
    from airlean.checks.metallib_audit import audit_metallib
    doc = audit_metallib(a.metallib, kernel_regex=a.kernel, kinds=a.kinds, run_lints=not a.no_lints)
    if a.json:
        write_json(a.json, doc, stream=getattr(a, "json_to", None), indent=2)
    else:
        st = doc["stats"]
        print(f"metallib-audit {a.metallib}: {st['selected_functions']}/{st['total_functions']} function(s), "
              f"{st['integrity_issues']} integrity issue(s), {st['findings']} finding(s)")
        for f in doc["findings"]:
            print(f"  [{f['tier'].upper()}] {f['kind']} in {f['kernel']}: {f['message']}")
    return int(doc["exit_code"])


def cmd_hw_litmus(a) -> int:
    from airlean.hw import litmus
    profile = litmus.detect_host_profile(profile_id=a.profile)
    if a.from_histogram:
        hp = Path(a.from_histogram)
        if not hp.is_file():
            raise UsageError(f"histogram file not found: {hp}")
        raw = json.loads(hp.read_text(encoding="utf-8"))
        items = raw if isinstance(raw, list) else [raw]
        verdicts = litmus.evaluate_histograms([litmus.LitmusHistogram.from_dict(x) for x in items], profile)
    else:
        specs = litmus.default_litmus_suite(
            kinds=litmus._parse_csv(a.kinds, litmus.LITMUS_KINDS, "--kinds"),
            scopes=litmus._parse_csv(a.scopes, litmus.MEM_SCOPES, "--scopes"),
            orders=litmus._parse_csv(a.orders, litmus.MEM_ORDERS, "--orders"),
            fences=litmus._parse_csv(a.fences, litmus.FENCE_KINDS, "--fences"),
            cache_thrash=not a.no_cache_thrash,
        )
        verdicts = litmus.run_suite(specs, profile=profile, trials_per_run=a.iterations, runs=a.runs)
    if a.json:
        write_json(a.json, [v.to_dict() for v in verdicts], stream=getattr(a, "json_to", None), indent=2)
    else:
        for v in verdicts:
            tag = f"[{v.tier.upper()}]" if v.flagged else "[OK]"
            print(f"{tag} {v.spec.name}: {v.classification} "
                  f"(weak={v.weak_count}/{v.total_iterations}, runs={v.reproducible_runs})")
    return FINDINGS if any(v.flagged and v.tier == "confirmed" for v in verdicts) else OK


def _maybe_compile_ll(path: Path) -> Path:
    if not path.is_file():
        raise UsageError(f"file not found: {path}")
    if path.suffix == ".metal":
        from airlean.air.compile import compile_metal
        return compile_metal(path)
    return path


def cmd_verify_det(a) -> int:
    from dataclasses import asdict

    from airlean.checks import verify_det
    p = _maybe_compile_ll(Path(a.input))
    spec = (
        verify_det.spec_from_ll(p, mode=a.mode)
        if p.suffix == ".ll"
        else verify_det._spec_from_json(json.loads(p.read_text(encoding="utf-8")))
    )
    rep = verify_det.verify_determinism(spec)
    if a.json:
        write_json(a.json, asdict(rep), stream=getattr(a, "json_to", None), indent=2)
    else:
        print(f"{rep.kernel}: {rep.status} ({rep.mode})")
    return OK if rep.status == "certified" else (FINDINGS if rep.status == "refuted" else UNTRUSTED)


def cmd_webgpu_gate(a) -> int:
    from dataclasses import asdict

    from airlean.checks import webgpu_gate
    p = _maybe_compile_ll(Path(a.input))
    req = (
        webgpu_gate.request_from_ll(p)
        if p.suffix == ".ll"
        else webgpu_gate.request_from_json(json.loads(p.read_text(encoding="utf-8")))
    )
    verdict = webgpu_gate.admit_shader(req)
    if a.json:
        write_json(a.json, asdict(verdict), stream=getattr(a, "json_to", None), indent=2)
    else:
        print(f"{verdict.kernel}: {'ADMITTED' if verdict.admitted else 'REJECTED'} "
              f"(budget {verdict.step_budget}/{verdict.max_step_budget})")
    return OK if verdict.admitted else FINDINGS


def cmd_const_time(a) -> int:
    from dataclasses import asdict

    from airlean.checks import const_time
    p = _maybe_compile_ll(Path(a.input))
    if p.suffix == ".ll":
        label = p.stem
        findings = const_time.scan_ll_static_leads(p, a.secret_buf)
    else:
        data = json.loads(p.read_text(encoding="utf-8"))
        label = str(data.get("kernel", "kernel"))
        sbufs = (tuple(int(x) for x in a.secret_buf) if a.secret_buf
                 else tuple(int(x) for x in data.get("secret_bufs", ())))
        lead = const_time.SecretTaintLead(**data["static_lead"]) if data.get("static_lead") is not None else None
        pair = (const_time.TwoRunPair(data["kernel"], sbufs,
                                      const_time._trace_from_json(data["run1"]),
                                      const_time._trace_from_json(data["run2"]))
                if data.get("run1") is not None and data.get("run2") is not None else None)
        findings = const_time.verify_const_time(pair=pair, static_lead=lead)
    if a.json:
        write_json(a.json, [asdict(f) for f in findings], stream=getattr(a, "json_to", None), indent=2)
    else:
        if not findings:
            print(f"{label}: clean")
        for f in findings:
            print(f"{f.kernel}: {f.tier.upper()} {f.kind}")
    return FINDINGS if any(f.tier == DEFINITE for f in findings) else (UNTRUSTED if findings else OK)


def cmd_air_reduce(a) -> int:
    from airlean.checks import air_reduce
    p = Path(a.input)
    if not p.is_file():
        raise UsageError(f"AIR file not found: {p}")
    ir_text = p.read_text(encoding="utf-8")
    blk, idx = air_reduce.locate_target_line(ir_text, a.target_line)
    steps = [
        {"kind": "backward_slice", "target_block": blk, "target_idx": idx},
        {"kind": "simplify_branches"},
        {"kind": "elim_dead", "keep_vars": []},
    ]
    ans = air_reduce.reduce_air_lean(ir_text, function=a.function, steps=steps)
    reduced_text = str(ans.get("text") or ir_text)
    if a.out:
        out_p = Path(a.out)
        out_p.parent.mkdir(parents=True, exist_ok=True)
        out_p.write_text(reduced_text, encoding="utf-8")
    summary = {
        "input": str(p), "out": a.out, "target_line": a.target_line,
        "target_block": blk, "target_idx": idx,
        "original_instrs": int(ans.get("before_instrs", ans.get("original_instrs", 0))),
        "reduced_instrs": int(ans.get("after_instrs", ans.get("reduced_instrs", 0))),
        "well_formed": bool(ans.get("well_formed", True)),
        "reduced_ir": reduced_text,
    }
    if a.json:
        write_json(a.json, summary, stream=getattr(a, "json_to", None), indent=2)
    elif not a.out:
        sys.stdout.write(reduced_text)
    else:
        print(f"air-reduce: {summary['original_instrs']} -> {summary['reduced_instrs']} instr(s) -> {a.out}")
    return OK


def cmd_check_batch_invariant(a) -> int:
    from dataclasses import asdict

    from airlean.gpu import batch_invariant
    p1, pk = existing_recording(a.b1), existing_recording(a.bk)
    fp1 = batch_invariant.fingerprint_recording(p1, 1)
    fpk = batch_invariant.fingerprint_recording(pk, a.batch_size)
    diff = batch_invariant.compare_batch_fingerprints(fp1, fpk, a.batch_size)
    doc = {**asdict(diff), "switch_detected": diff.switch_detected}
    if a.json:
        write_json(a.json, doc, stream=getattr(a, "json_to", None), indent=2)
    else:
        tag = "[SWITCH]" if diff.switch_detected else "[OK]"
        print(f"{tag} batch_size={a.batch_size}: b1={diff.dispatch_count_b1} vs bk={diff.dispatch_count_bk} "
              f"(pso_switched={diff.pso_switched}, tg_changed={diff.tg_size_changed}, "
              f"grid_non_linear={diff.grid_non_linear_scale})")
    return FINDINGS if diff.switch_detected else OK


def cmd_osv_export(a) -> int:
    from airlean.report import osv
    recs = osv.to_osv_records()
    if a.out:
        out = Path(a.out)
        osv.export_feed(out, directory=a.dir, records=recs)
        what = f"{len(recs)} OSV advisory files -> {out}" if a.dir else f"{len(recs)} OSV advisories -> {out}"
        print(what)
    else:
        bundle = {"schema_version": osv.OSV_SCHEMA_VERSION, "vulnerabilities": recs}
        write_json("-", bundle, indent=2)
    return OK


def cmd_osv_check(a) -> int:
    from airlean.report import osv
    versions: dict[str, str] | None = None
    if a.version:
        versions = {}
        for item in a.version:
            if "=" not in item:
                raise UsageError(f"--version expects LIB=VER, got {item!r}")
            lib, ver = item.split("=", 1)
            lib, ver = lib.strip(), ver.strip()
            if not lib or not ver:
                raise UsageError(f"--version expects LIB=VER, got {item!r}")
            versions[lib] = ver
    res = osv.check_versions(versions=versions)
    if a.json:
        write_json(a.json, res, stream=getattr(a, "json_to", None), indent=2)
    else:
        print(osv.format_check_text(res))
    if a.fail_on_match and res["matches"]:
        return FINDINGS
    return OK




def cmd_completion(a) -> int:
    sys.stdout.write(generate_completion(a.shell))
    return 0


def cmd_init(a) -> int:
    from .init_cmd import cmd_init as _cmd_init
    return _cmd_init(a)


#: printed once per run with --apple-air
APPLE_AIR_NOTICE = ("airlean: --apple-air disassembles Apple's metallibs on this machine; the macOS licence "
                    "(/Library/Documentation/License.lpdf, \"No Reverse Engineering\") restricts that except as "
                    "the law allows. The result stays in the local cache: do not share it")


def _json_error_stream(a, argv: list[str]):
    """Return `sys.stdout` when `--json` or `--json -` is requested, `sys.stderr` when
    `--json FILE` is requested, or `None` when `--json` was not passed."""
    if a is not None:
        j = getattr(a, "json", None)
        if j in ("-", True):
            return sys.stdout
        if isinstance(j, str) and j:
            return sys.stderr
        return None
    pre = argv[:argv.index("--")] if "--" in argv else argv
    for i, tok in enumerate(pre):
        if tok == "--json":
            nxt = pre[i + 1] if i + 1 < len(pre) else None
            if nxt is None or nxt == "-" or nxt.startswith("-"):
                return sys.stdout
            return sys.stderr
        if tok.startswith("--json="):
            val = tok.split("=", 1)[1]
            return sys.stdout if val in ("", "-") else sys.stderr
    return None


def main(argv=None) -> int:
    p = build_parser()
    argv = list(sys.argv[1:] if argv is None else argv)
    a = None
    # the one place that maps errors to exit codes (airlean.errors, docs/usage.md#exit-codes); one
    # line per error, the traceback only with --debug. argparse exits 2 itself.
    try:
        cfg = config.apply(p, argv)     # airlean.toml or [tool.airlean]: defaults of check/analyze
        a = _typos(p, argv)
        if cfg:
            cfg.settle(a)
        if a.sub == "record":
            _options_after_out(a)
        if getattr(a, "cmd", None) and a.cmd[0] == "--":
            a.cmd = a.cmd[1:]
        if getattr(a, "apple_air", False):
            os.environ[APPLE_AIR_ENV] = "1"     # spawned workers and every stage read it
            print(APPLE_AIR_NOTICE, file=sys.stderr)
        try:
            freed = paths.trim_cache()      # at most once a day: the cache size cap
        except ValueError as e:             # a bad $AIRLEAN_CACHE_MAX_GB
            raise UsageError(str(e)) from None
        if freed:
            print(f"airlean: {paths.CACHE} was over {paths.cache_cap() / 2 ** 30:g} GiB: deleted "
                  f"{size_text(freed)} of least recently used files", file=sys.stderr)
        to_stdout = (["--json -"] if getattr(a, "json", None) == "-" else []) + [
            f"--format {f}" for f, file in getattr(a, "format", None) or () if not file]
        if len(to_stdout) > 1:
            raise UsageError(f"only one output can go to stdout: {', '.join(to_stdout)} (give a FILE)")
        with interrupts_stop_the_run():
            try:
                if not to_stdout:
                    return a.fn(a)
                a.json_to = sys.stdout      # that output alone; every other line to stderr
                with contextlib.redirect_stdout(sys.stderr):
                    return a.fn(a)
            except ModuleNotFoundError as e:
                mod = e.name or ""
                is_dev_pkg = any(
                    mod == pkg or mod.startswith(pkg + ".")
                    for pkg in ("airlean.dev", "airlean.fuzz", "airlean.hunt")
                )
                if getattr(a, "sub", None) == "dev" and is_dev_pkg:
                    raise UsageError(
                        f"`airlean dev {getattr(a, 'dev_cmd', '')}` requires a source checkout "
                        f"(dev packages are not bundled in the wheel: {e})"
                    ) from None
                raise
    except UsageError as e:
        err, msg, code = e, f"error: {e}", USAGE
    except ToolError as e:
        err, msg, code = e, f"tool failure: {e}", TOOL
    except Exception as e:
        # an unexpected crash is AIRLean failing, not a finding (Python's own exit code is 1)
        err, msg, code = e, f"tool failure: {type(e).__name__}: {e}", TOOL
        msg += "" if getattr(a, "debug", False) else " (--debug prints the traceback)"
    if getattr(a, "debug", False):
        traceback.print_exception(err)
    json_stream = _json_error_stream(a, argv)
    if json_stream is not None:
        envelope = {
            "schema": "airlean-error-v1",
            "status": "error",
            "error": {
                "type": type(err).__name__,
                "message": str(err),
                "exit_code": code,
            },
        }
        print(json.dumps(envelope), file=json_stream)
    else:
        print(f"airlean: {msg}", file=sys.stderr)
    return code

if __name__ == "__main__":
    sys.exit(main())
