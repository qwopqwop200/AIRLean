"""airlean: find bugs in the GPU compute kernels of a program (docs/usage.md).

Commands:
  check    -- PYTHON SCRIPT.py ...                 record a program and analyse it
  analyze  REC.jsonl                               analyse a recording (also: analyse)
  record   OUT.jsonl -- PYTHON SCRIPT.py ...       record a program's compute launches
  kernel   FILE.metal --kernel NAME --grid ...     check one kernel with given buffers, no program
  export   REC.jsonl --seq N [--out DIR]           a standalone, redacted repro bundle of one launch
  setup                                            build the recorder, check the toolchain
  doctor   [--probes]                              can AIRLean run here, and be trusted here?
  demo                                             check a bundled buggy kernel and explain the output
  selftest [--full] [--share]                      AIRLean's verdicts here against the committed ones
  clean    [--recordings] [--cache] [--results]    list disposable data in out/; --yes deletes it
           [--older-than DAYS] [--yes]
  rec      info|validate|rotate|pack|unpack ...    describe, check, rotate, or pack a recording
  verify   CERT.json ...                           re-check witness certificates (analyze --witness)
  report   FINDINGS.json --format FMT[:FILE]       convert a findings document to SARIF, JUnit,
                                                   GitHub annotations, Markdown, HTML or suppress TOML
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
  perf     REC.jsonl [--no-gpu]                    performance facts (GPU time per launch), not findings
  diagnose REC.jsonl [--json]                      non-tier operational diagnostics (leaks, allocator pressure)
  prove    FILE.metal SPEC [--cert DIR] [--gpu]    prove a kernel meets a spec, or refute it (docs/prove.md)
  completion bash|zsh|fish                         print shell completion script for bash, zsh, or fish

Always name the interpreter: `airlean check -- .venv/bin/python my_script.py`, not
`airlean check my_script.py`. `-c CODE` instead of `-- ...` runs a line of Python.

Developer commands (AIRLean's own testing and bug hunting):
  suite           record / analyse a library's own test files
  regress         known-bug regression
  fuzz            API fuzzer (GPU against a reference)
  fuzz-model      model-level mutation fuzzer (random-weight models)
  fuzzsan         fuzzer edge cases under the analysis stages
  upstream-check  does MLX HEAD still behave the same?
  repro           user-level repros of found bugs (known|candidates)
  versions        a triage repro under several venvs: reproduced, not, cannot run
  facts           a facts sheet (no prose) for a group of BUGS.md rows
  hunt            new library releases: fetch builds, verify fixes, bisect, diff, report

`airlean COMMAND --help` shows a command's options.

Exit status (docs/exit-codes.md):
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
import functools
import json
import os
import platform
import re
import shlex
import shutil
import subprocess
import sys
import time
import traceback
from pathlib import Path

from . import config, doctor, output, paths
from .covcheck import TENSOR_OPS, below_claim
from .dispatch import CONFIRMED, DEFINITE, SUSPECT, load_jsonl
from .findings import DOCS, advice, group_findings, kernel_family, known_line, root_cause
from .output import finding_fingerprint
from .errors import (FAIL_ON, FINDINGS, OK, TOOL, UNTRUSTED, USAGE, Interrupted, RunStatus, ToolError, UsageError,
                     exit_code)
from .pipeline import APPLE_AIR_ENV, APPLE_CODE, library_version
from .recording import gaps as recording_gaps
from .recording import python_site


def version() -> str:
    """airlean.__version__, looked up on first use: the lookup is a third of the start-up time."""
    from . import __version__
    return __version__


class _Version(argparse.Action):
    """--version, with the version looked up only when it is asked for."""

    def __init__(self, option_strings, dest, **kw):
        super().__init__(option_strings, dest, nargs=0, default=argparse.SUPPRESS,
                         help="show the version and exit")

    def __call__(self, parser, *_):
        print(f"airlean {version()}")
        parser.exit()


def tidy(text: str) -> str:
    """`text` with its paths fit for a report that is shared: relative under the current
    folder, starting with `~` under the home folder."""
    cwd, home = os.getcwd(), os.path.expanduser("~")
    if cwd != "/":
        text = re.sub(rf"(?<![\w./~-]){re.escape(cwd)}/", "", text)
    if home != "/":
        text = re.sub(rf"(?<![\w./~-]){re.escape(home)}(?![\w.-])", "~", text)
    return text


def _tidy_all(x):
    """tidy() every string in a JSON value."""
    if isinstance(x, str):
        return tidy(x)
    if isinstance(x, list):
        return [_tidy_all(v) for v in x]
    if isinstance(x, dict):
        return {k: _tidy_all(v) for k, v in x.items()}
    return x


CLIP_LINES, CLIP_CHARS = 6, 600     # of a not-analysed reason (compiler stderr can be long)


def clip(text: str) -> str:
    """The start of `text`: at most CLIP_LINES lines and CLIP_CHARS characters."""
    text = text.rstrip()
    out = "\n".join(text.splitlines()[:CLIP_LINES])[:CLIP_CHARS]
    return out if out == text else out + f" [... {len(text) - len(out)} more characters]"


_MARKDOWN = re.compile(r"([\\`*_\[\]<>|~])")


def md(text: str) -> str:
    """`text` as one line of Markdown that shows as written (kernel names have underscores)."""
    return _MARKDOWN.sub(r"\\\1", " ".join(text.split()))


_LOCAL_STATIC = re.compile(r"@?_ZZ\w+")


def _local_name(m) -> str:
    """'NAME' of a mangled function-local static `_ZZ<function>E<length><NAME>` (threadgroup
    arrays: 190 characters in MLX's FFT); the text as it is when it does not parse."""
    s = m.group()
    for e in re.finditer(r"E(\d+)", s):
        rest = s[e.end():]
        if len(rest) == int(e.group(1)) and rest.isidentifier():
            return f"'{rest}'"
    return s


def demangle(text: str) -> str:
    """`text` with threadgroup variable names demangled."""
    return _LOCAL_STATIC.sub(_local_name, text)


def _thread(t, beside=None) -> str:
    """'thread (x, y, z) of threadgroup (x, y, z)' of a witness thread (threadgroup, thread);
    without the threadgroup when it is that of thread `beside`."""
    try:
        tg, tid = (tuple(x) for x in t)
        near = beside is not None and tuple(beside[0]) == tg
    except (TypeError, ValueError, IndexError):
        return f"thread {t}"
    return f"thread {tid}" + ("" if near else f" of threadgroup {tg}")


def _finding_launch(f) -> tuple[int | None, int | None]:
    """(seq, pid) of finding `f`'s witness launch, or (None, None)."""
    if f.witness:
        return f.witness[2], f.witness[0]
    det = f.details or {}
    if det.get("seq") is not None:
        return det["seq"], det.get("pid")
    return None, None


def format_finding(f) -> str:
    loc = ", ".join(x for x in (f.src, f"AIR line {f.line}" if f.line else "") if x)
    loc = f" ({loc})" if loc else ""
    who = f" {_thread(f.thread)}" if f.thread else ""
    if f.thread and f.other_thread:
        who += f" and {_thread(f.other_thread, f.thread)}"
    owner = (f.details or {}).get("owner")
    owner = f" [{owner}]" if owner else ""
    seq, _ = _finding_launch(f)
    tag = ", ".join(x for x in (f"seq {seq}" if seq is not None else "",
                                f"id {finding_fingerprint(f)}") if x)
    return tidy(demangle(f"[{f.tier.upper()}] {f.kind} in {f.kernel}{owner}{loc}{who}: {f.message} [{tag}]"))


def next_command(f, rec) -> str | None:
    """A copy-pasteable command for the next step on finding `f` given recording `rec`, or None."""
    if not rec:
        return None
    seq, _ = _finding_launch(f)
    if seq is None:
        return None
    sub = "explain" if f.thread else "export"
    return f"{airlean_command()} {sub} {shlex.quote(shown_path(rec))} --fingerprint {finding_fingerprint(f)}"


LISTED = 8      # places of a group's findings named in its entry


def _places(g) -> str:
    """Where the findings of group g are: the launch pairs (seq) of inter-dispatch findings,
    the AIR lines when one launch showed them all, the kernel instantiations for a SUSPECT
    family spanning several kernels, else each one's place; at most LISTED."""
    dets = [x.details or {} for x in g]
    if all(d.get("seq_a") is not None for d in dets):
        head, items = "seq ", [f"{a}->{b}" for a, b in sorted((d["seq_a"], d["seq_b"]) for d in dets)]
    elif root_cause(g[0])[2] == "family" and len({x.kernel for x in g}) > 1:
        head = ""
        items = [x.kernel + (f" (AIR line {x.line})" if x.line else "")
                 + (f" (seq {x.witness[2]})" if x.witness else "") for x in g]
    elif all(x.line and not x.src for x in g) and len({x.witness for x in g}) == 1:
        head, items = "AIR lines ", [str(n) for n in sorted({x.line for x in g})]
    else:
        head, items = "", [(x.src or (f"AIR line {x.line}" if x.line else x.kernel))
                           + (f" (seq {x.witness[2]})" if x.witness else "") for x in g]
    more = f", and {len(items) - LISTED} more" if len(items) > LISTED else ""
    return head + ", ".join(items[:LISTED]) + more


def _why(f) -> str:
    det = f.details or {}
    rule = det.get("rule")
    fam = f"in family {kernel_family(f.kernel)}" + (f" ({rule})" if rule else "")
    return {"buffer": f"on buffer {det.get('buffer')}",
            "partner": f"against the access at AIR line {det.get('other_line')}",
            "threads": "with the same witness threads",
            "family": fam}.get(root_cause(f)[2], "at the same place")


def format_group(g, rec=None) -> list:
    """The report entry of a group of findings with one root cause (findings.group_findings):
    the first finding, where the others are, one line of what to do, and (with a recording)
    the next command to run."""
    f = g[0]
    out = [format_finding(f)]
    if len(g) > 1:
        out.append(tidy(f"  {len(g)} findings {_why(f)}: {_places(g)}"))
    if known_line(f):
        out.append(tidy(f"  {known_line(f)}"))
    if site := python_site((f.details or {}).get("python")):
        out.append(tidy(f"  python: {site}"))
    if advice(f):
        out.append(tidy(f"  what to do: {advice(f)}"))
    if nxt := next_command(f, rec):
        out.append(f"  next: {nxt}")
    return out


def _launches(xs) -> str:
    """'n (kernel k of n, ...)' for launches analysed on part of their threadgroups."""
    ex = ", ".join(f"{k[:40]} {run} of {total}" for k, _pid, _seq, run, total in xs[:3])
    return f"{len(xs)} ({ex}{', ...' if len(xs) > 3 else ''})"


#: One-line remediation per `not analysed` category (lean/AIRLean/Coverage/Rules.lean;
#: docs/usage.md#troubleshooting). Plain text (no backticks: shown in terminal and code blocks).
COVERAGE_HINTS = {
    APPLE_CODE: "check --live-validation checks it in a second run, --apple-air evaluates it (findings stay SUSPECT)",
    TENSOR_OPS: "outside the evaluator's preview models; GPU validation does not check tensor ops; airlean fuzz covers them",
    "buffer too large": "exceeds the evaluator's buffer size cap; GPU validation still checks the replay",
    "unsupported construct": "see not_analysed in --json for the construct per kernel",
    "no AIR": "install Xcode and run xcodebuild -downloadComponent MetalToolchain, or run airlean doctor",
    "interpreter error": "see not_analysed in --json for the error per kernel (--debug prints the traceback)",
    "interpreter off (--no-sem)": "drop --no-sem to run the Lean evaluator",
    "interrupted": "run airlean analyze on the kept recording to finish",
    "budget": "increase or remove --budget to analyse the remaining launches",
    "filtered": "drop --kernel, --skip-kernel, --max-per-kernel or marks to analyse all launches",
    "code unchanged since the baseline": "drop --changed-since to analyse unchanged kernels too",
}


def coverage_lines(c) -> list:
    """The coverage block in text form: one line per category that is not empty;
    without launches only what the recording and recorder notes say."""
    if not c.launches:
        return ["coverage: no launches recorded", *(f"  recording: {x}" for x in c.recording),
                *(f"  recorder: {x}" for x in c.recorder)]
    out = [f"coverage: {c.launches} launches recorded",
           f"  every threadgroup analysed with exact inputs: {c.full}"]
    if c.sampled:
        out.append(f"  part of the threadgroups: {_launches(c.sampled)}; --symbolic checks all threads")
    if c.time_limited:
        out.append(f"  cut by the time or step limit: {_launches(c.time_limited)}; "
                   f"--sem-time-limit S raises the limit, --symbolic checks all threads")
    if c.generated:
        out.append(f"  every threadgroup, generated inputs: {c.generated}; "
                   f"raise AIRLEAN_RECORD_MAX_BYTES or drop --no-snapshot for exact inputs")
    if c.represented:
        out.append(f"  same kernel, shape and arguments as an analysed launch, its data not checked: "
                   f"{c.represented}; MTLREC_DEDUPE_N=0 snapshots every launch")
    if c.from_cache:
        out.append(f"  results served by the result cache (--no-cache analyses again): {c.from_cache}")
    if c.apple_replayed:
        out.append(f"  Apple code, GPU replay only (validation, sentinel guards): {c.apple_replayed}")
    if c.not_analysed:
        why = ", ".join(f"{k} {n}" for k, n in sorted(c.apple_not_replayed.items()))
        for k, n in sorted(c.not_analysed.items()):
            extra = f" (not replayed: {why})" if k == APPLE_CODE and why else ""
            hint = COVERAGE_HINTS.get(k)
            out.append(f"  not analysed: {k} {n}{extra}" + (f"; {hint}" if hint else ""))
    if c.replay_failed:
        out.append("  GPU replay failed: " + ", ".join(f"{k} {n}" for k, n in sorted(c.replay_failed.items())))
    if c.inter_dispatch:
        out.append(f"  inter-dispatch: {c.inter_dispatch}")
    if c.gpu_validation:
        out.append(f"  GPU validation: {c.gpu_validation}")
    out += [f"  recording: {x}" for x in c.recording]
    out += [f"  recorder: {x}" for x in c.recorder]
    return out


def summary_line(res, suspect_shown: bool = False) -> str:
    """The summary of a run without CONFIRMED/DEFINITE findings. Never "clean": N counts only
    launches whose every threadgroup was analysed. suspect_shown: the SUSPECT
    findings were printed (--all, or SUSPECT in --fail-on)."""
    c, sus = res.coverage, res.by_tier(SUSPECT)
    if sus:
        n_groups = len(group_findings(sus))
        groups = f" in {n_groups} groups" if n_groups < len(sus) else ""
        return (f"no CONFIRMED/DEFINITE findings in {c.full} of {c.launches} launches "
                f"({len(sus)} SUSPECT{groups}{'' if suspect_shown else ', shown with --all'})")
    return f"no findings in {c.full} of {c.launches} launches"


def suppressed(f) -> str | None:
    """Why finding f does not count for the exit status (suppression file, --new-since), or None."""
    return (f.details or {}).get("suppressed")


def write_report(path: Path, a, title: str, env: dict | None = None) -> None:
    """The Markdown report: paths tidied, text escaped, long reasons clipped. env:
    environment(), shown under the title."""
    head = environment_lines(env) if env else [f"AIRLean {version()}"]
    lines = [f"# AIRLean report: {md(tidy(title))}", "", *(f"{md(tidy(x))}  " for x in head), "",
             f"What the tiers mean and what to do with a finding: {md(tidy(DOCS))}", ""]
    if notes := a.status.notes():       # e.g. an interrupted run: its findings are partial
        lines += [*(f"**{md(tidy(n))}**  " for n in notes), ""]
    lines += ["## coverage", "", "```", *(tidy(x) for x in coverage_lines(a.coverage)), "```", ""]
    for tier in (CONFIRMED, DEFINITE, SUSPECT):
        fs = a.by_tier(tier)
        gs = [*group_findings(f for f in fs if not suppressed(f)), *group_findings(filter(suppressed, fs))]
        lines += [f"## {tier} ({len(fs)}{f' in {len(gs)} groups' if len(gs) < len(fs) else ''})", ""]
        for g in gs:
            f, (head, *rest) = g[0], format_group(g)
            lines.append(f"- {md(head)}")
            if f.address:
                lines.append(f"  - address: {md(tidy(demangle(f.address)))}")
            if origin := " ".join(w for w in (f.dispatch_origin or "").split()
                                  if not w.startswith("rec:pid=")):   # the recorder's notes
                lines.append(f"  - origin: {md(tidy(origin))}")
            lines += [f"  - {md(x)}" for x in rest]
            if suppressed(f):
                lines.append(f"  - suppressed, not counted in the exit status: {md(tidy(suppressed(f)))}")
        lines.append("")
    if a.not_analysed:
        lines += [f"## not analysed ({len(a.not_analysed)})", ""]
        for k, why in sorted(set(a.not_analysed)):
            lines.append(f"- {md(k)}: {md(tidy(clip(why)))}")
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text("\n".join(lines) + "\n")


def gpu_model() -> str | None:
    """The GPU model ("Apple M4 Pro") from the I/O registry, None when it cannot be read."""
    m = re.search(r'"model" = "([^"]+)"', _out(["ioreg", "-rc", "AGXAccelerator", "-d1"]))
    return m.group(1) if m else None


def _out(argv) -> str:
    """Stripped stdout of a short command; "" when it cannot run."""
    try:
        return subprocess.run(argv, capture_output=True, text=True, timeout=30).stdout.strip()
    except (OSError, subprocess.SubprocessError):
        return ""


def airlean_commit() -> str | None:
    """The checkout's commit ("+dirty" with uncommitted changes to tracked files); None for an
    installed package."""
    from .paths import REPO
    if not (REPO / ".git").exists():
        return None
    commit = _out(["git", "-C", str(REPO), "rev-parse", "--short=12", "HEAD"])
    if commit and _out(["git", "-C", str(REPO), "status", "--porcelain", "--untracked-files=no"]):
        commit += "+dirty"
    return commit or None


def xcode_version() -> str | None:
    """The selected Xcode's version, from its version.plist; None for the command line tools."""
    import plistlib
    dev = _out(["xcode-select", "-p"])
    if not dev:
        return None
    try:
        with open(Path(dev).parent / "version.plist", "rb") as fh:
            return plistlib.load(fh).get("CFBundleShortVersionString")
    except (OSError, ValueError, AttributeError):
        return None


@functools.cache
def host_environment() -> dict:
    """Where AIRLean runs, probed once per process (a few short commands, never per launch)."""
    from .air.compile import toolchain_version
    try:
        metal = toolchain_version()
    except Exception:  # noqa: BLE001 - no toolchain: the report says so with null
        metal = None
    return {"python": platform.python_version(), "macos": platform.mac_ver()[0] or None,
            "macos_build": _out(["sysctl", "-n", "kern.osversion"]) or None,
            "machine": platform.machine(), "gpu": gpu_model(), "metal_compiler": metal,
            "xcode": xcode_version(), "airlean_commit": airlean_commit()}


ENV_KEYS = ("executable", "python", "macos", "macos_build", "gpu", "gpu_family", "metal")


def recorded_environment(rec) -> list:
    """The distinct environments of the recording's process images, from their meta start
    lines (`env`, docs/recording-format.md): executable, Python, macOS, GPU and family, Metal."""
    from .recording import iter_meta
    out = []
    for m in iter_meta(rec, []) if rec else ():
        e = m.get("env") if m.get("phase") == "start" else None
        if isinstance(e, dict):
            e = {k: e.get(k) for k in ENV_KEYS}
            if e not in out:
                out.append(e)
    return out


def ran_in(rec) -> list:
    """'program ran in EXECUTABLE (Python X)' for each distinct recorded environment."""
    return [f"program ran in {e['executable']}" + (f" (Python {e['python']})" if e["python"] else "")
            for e in recorded_environment(rec)]


def environment(ds, rec=None) -> dict:
    """Where the analysis ran (host_environment), the Python packages whose metallibs the
    recorded launches ran, and where the recorded program ran (recorded_environment)."""
    libs = {library_version(p) for p in {d.library_path for d in ds if d.library_path}}
    return {**host_environment(), "libraries": sorted(libs - {None}),
            "recorded": recorded_environment(rec)}


def environment_lines(env: dict) -> list:
    """The environment in text form, for the report."""
    out = [f"AIRLean {version()}" + (f" ({env['airlean_commit']})" if env.get("airlean_commit") else ""),
           f"analysed with Python {env['python']} on macOS {env['macos']} ({env['macos_build']}), "
           f"{env['gpu']}; Metal compiler: {env['metal_compiler']}; Xcode {env['xcode']}"]
    out += [f"libraries: {', '.join(env['libraries'])}"] if env["libraries"] else []
    out += [f"recorded: {e['executable']} (Python {e['python']}) on macOS {e['macos']} ({e['macos_build']}), "
            f"{e['gpu']} ({e['gpu_family']}), Metal {e['metal']}" for e in env["recorded"]]
    return out


def findings_document(res, env: dict, code: int, run: dict | None = None) -> dict:
    """The `--json` document, schema version 1 (docs/schema/findings-v1.json), its paths
    tidied and not-analysed reasons clipped like the report's. env: environment(). Findings of
    one root cause share a `group` number (findings.group_findings). run: `command` and `repo`
    of a `check` run (what a git ref of --new-since / --changed-since finds it by)."""
    group = {id(f): i for i, g in enumerate(group_findings(res.findings), 1) for f in g}
    return _tidy_all({"schema": "airlean-findings", "schema_version": 1, "airlean_version": version(),
            **(run or {}),
            "kernels": [{"kernel": k, "code": c} for k, c in res.kernels],
            "skipped": [{"kernel": k, "code": c, "launches": n} for (k, c), n in sorted(res.skipped.items(), key=str)],
            "environment": env, "cwd": os.getcwd(), "exit_code": code, "docs": DOCS,
            "notes": res.status.notes(),
            "stats": dict(sorted(res.stats.items())), "coverage": res.coverage.to_dict(),
            "findings": [dict(f.to_dict(), group=group[id(f)],
                              fingerprint=finding_fingerprint(f),
                              **({"cwe": output.KIND_CWE[f.kind][0],
                                  "security_severity": output.KIND_CWE[f.kind][1]}
                                 if f.kind in output.KIND_CWE else {})) for f in res.findings],
            "not_analysed": [{"kernel": k, "reason": clip(why)} for k, why in sorted(set(res.not_analysed))]})


def _record(cmd, out, a, snapshot=True):
    """Record `cmd`, its output streamed to the terminal unless -q: (dispatches, ProgramStatus)."""
    from .record.recorder import record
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


PROGRESS_EVERY = 10.0       # seconds between progress lines when stderr is not a terminal


class Progress:
    """Progress of analysis stages on stderr (stage A, interpreter, inter-dispatch, symbolic):
    one line rewritten in place on a terminal, else a line every PROGRESS_EVERY seconds. Reports
    step counts and elapsed time (and the whole-run budget deadline when set), never an ETA."""

    def __init__(self, budget: float | None = None):
        self.tty = sys.stderr.isatty() and not os.environ.get("NO_COLOR")
        self.t0 = time.monotonic()
        self.budget = budget
        self.last: dict[str, float] = {}

    def _suffix(self, took: float) -> str:
        if self.budget is None:
            return f"{took:.0f} s so far"
        rem = max(0.0, self.budget - took)
        return f"{took:.0f} s / {self.budget:g} s budget ({rem:.0f} s left)"

    def stage(self, name: str, done: int, total: int, unit: str = "steps") -> None:
        if total <= 0:
            return
        now = time.monotonic()
        prev = self.last.get(name)
        if prev is not None and done < total and now - prev < (0.5 if self.tty else PROGRESS_EVERY):
            return
        self.last[name] = now
        took = now - self.t0
        line = (f"{name}: {total} {unit} in {took:.0f} s" if done >= total else
                f"{name}: {done} of {total} {unit}, {self._suffix(took)}")
        end = "\n" if done >= total or not self.tty else ""
        print(f"\r{line}\x1b[K" if self.tty else line, end=end, file=sys.stderr, flush=True)

    def __call__(self, i, n, _report=None) -> None:
        self.stage("interpreter", i + 1, n, "distinct launches")


TAIL_LINES = 10     # lines of a failed program's stderr repeated after its status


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


def _finish(findings, status: RunStatus, fail_on=FAIL_ON, program_failed=False) -> int:
    """Print the status notes on stderr, last, and return the exit code. An untrustworthy run
    ends with a line that says so: the lines above it can look like a pass."""
    sys.stdout.flush()      # after everything printed so far, also when stdout is a pipe
    for note in status.notes():
        print(f"airlean: {note}", file=sys.stderr)
    code = exit_code(findings, status, fail_on)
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


def pipeline_options(a):
    """analyze.Options of `check` and `analyze` from their parsed command line."""
    from .analyze import Options
    budget = getattr(a, "budget", None)
    return Options(gpu=not a.no_gpu, sem=not a.no_sem, hazard=not a.no_hazard, symb=a.symbolic,
                   triage=a.triage, diffexec=a.diffexec, diffexec_max=a.diffexec_max,
                   diffexec_time_limit=a.diffexec_time_limit,
                   diffexec_sample=0 if (getattr(a, "no_diffexec", False) or a.quick) else 4,
                   repeats=a.repeats,
                   workers=a.workers, kernels=tuple(a.kernels or ()),
                   skip_kernels=tuple(a.skip_kernels or ()), after_mark=a.after_mark,
                   before_mark=a.before_mark, only=getattr(a, "_shard_only", None),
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
                   live=getattr(a, "live", None))


def _analyze_and_print(ds, a, title, path=None, untrusted=(), save=None, rerecord_cmd=None):
    """Analyse, print the findings and the coverage block, write --report and --json, and the
    findings document to `save` too (check keeps one per run); return the Analysis. untrusted:
    why the program's run failed (program_status); then an empty recording is no news."""
    from .analyze import run_pipeline
    from .config import suppress
    opts = pipeline_options(a)
    res = run_pipeline(ds, path, opts)
    budget_hit = any("stopped at --budget" in u for u in res.status.untrusted)
    if rerecord_cmd is not None and path and not untrusted and not res.status.interrupted and not budget_hit and opts.sem:
        from .rerecord import rerecord_and_recheck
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
    print("\n".join(coverage_lines(c)))
    if not res.bugs() and (c.launches or not res.status.untrusted):
        print(summary_line(res, a.all or SUSPECT in a.fail_on))
    if getattr(a, "witness", None):
        write_certificates(Path(a.witness), res.certificates)
    env = environment(ds, path) if a.report or a.json or a.format or save else None
    if a.report:
        write_report(Path(a.report), res, title, env)
        print(f"report: {a.report}")
    if a.json or a.format or save:
        doc = findings_document(res, env, exit_code(res.findings, res.status, a.fail_on),
                                getattr(a, "run_info", None))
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
    """One file per witness certificate (airlean.verify) in `folder`."""
    from .verify import file_name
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
    from multiprocessing import resource_tracker

    from .record.recorder import RUNNING
    import signal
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
    from . import analyze
    from .record.recorder import GRACE_SECONDS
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
    from .recording import iter_meta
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


def shown_path(p) -> str:
    """Path `p` as one types it here: relative when it lies under the current folder."""
    full, cwd = os.path.abspath(p), os.getcwd()
    if not full.startswith(cwd.rstrip("/") + "/"):
        return str(p)
    rel = os.path.relpath(full)
    return rel if "/" in rel else "./" + rel


def airlean_command() -> str:
    """How this AIRLean was started, as one types it again here: `airlean` when that name on
    PATH is this one, else its path (`.venv/bin/airlean`), or `PYTHON -m airlean.cli`."""
    arg0 = sys.argv[0] if sys.argv and sys.argv[0] else ""
    if not arg0 or arg0.endswith(".py") or arg0 == "-c" or "airlean" not in Path(arg0).name:
        return f"{shown_path(sys.executable)} -m airlean.cli"
    on_path = shutil.which(Path(arg0).name)
    if on_path and os.path.realpath(on_path) == os.path.realpath(arg0):
        return Path(arg0).name
    return shown_path(arg0)


def check_program(cmd, verb: str, *, resign_copy: bool = False) -> None:
    """Raise UsageError when the program's first word cannot run under the recorder: a script
    named without its interpreter, a command that does not exist, or an executable whose
    loader ignores the recorder (SIP, hardened runtime). verb: `check` or `record OUT`, for
    the command line the message suggests."""
    if isinstance(cmd, str):
        return
    w = cmd[0]
    if w.endswith(".py") or (os.path.isfile(w) and not os.access(w, os.X_OK)):
        raise UsageError(f"{w} is not a command: name the interpreter that runs it, e.g. "
                         f"{airlean_command()} {verb} -- {shown_path(sys.executable)} "
                         f"{shlex.join(cmd)}")
    from .record.recorder import RecorderError, check_interposable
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
    cmd = a.code if a.code is not None else a.cmd
    if not cmd:
        raise UsageError("nothing to record: give -c CODE or -- COMMAND")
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
    from .sandbox import untrusted_run
    from .shard import parse_shard, partition_dispatches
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
            a._shard_meta = {"index": idx, "total": total, "selected": len(shard_ds), "total_launches": len(all_ds)}
        res = _analyze_and_print(all_ds, a, rec, path=rec)
        if a.perf:
            perf_channel(rec, gpu=not a.no_gpu and (not a.untrusted or a.allow_gpu))
        if getattr(a, "diagnostics", False):
            diagnostics_channel(rec)
    return _finish(res.findings, res.status, a.fail_on)


def cmd_merge(a) -> int:
    from .shard import merge_json_files
    try:
        merged = merge_json_files(a.inputs, out_path=a.output, fail_on=getattr(a, "fail_on", FAIL_ON))
    except (OSError, ValueError, json.JSONDecodeError) as e:
        raise UsageError(f"merge: {e}") from e
    if a.output is None:
        print(json.dumps(merged, indent=2))
    else:
        print(f"merged {len(a.inputs)} shard report(s) into {a.output}")
    return int(merged["exit_code"])


def cmd_stream(a) -> int:
    from .analyze import Options
    from .stream import analyze_stream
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
    if a.json == "-":
        getattr(a, "json_to", sys.stdout).write(json.dumps(doc, indent=2) + "\n")
    elif a.json:
        Path(a.json).parent.mkdir(parents=True, exist_ok=True)
        Path(a.json).write_text(json.dumps(doc, indent=2) + "\n")
    else:
        print(
            f"stream: {res.segments_analysed} segment(s) analysed, "
            f"{res.segments_dropped} dropped, {len(res.findings)} finding(s)"
        )
    return _finish(res.findings, res.status, fail_on)


def perf_channel(rec, gpu: bool) -> None:
    """`analyze --perf`: the performance channel after the analysis. It never changes the
    findings or the exit status, so a failure in it is only reported (docs/usage.md)."""
    from . import perf
    try:
        perf.run(rec, gpu=gpu)
    except Exception as e:  # noqa: BLE001 - see above
        print(f"airlean: the performance channel failed: {type(e).__name__}: {e}", file=sys.stderr)


def cmd_perf(a) -> int:
    from . import perf
    if a.input == "diff":
        if len(a.rest) != 2:
            raise UsageError("usage: airlean perf diff OLD.perf.jsonl NEW.perf.jsonl [--json]")
        res = perf.diff(a.rest[0], a.rest[1])
        if a.json == "-":
            getattr(a, "json_to", sys.stdout).write(json.dumps(res, indent=2) + "\n")
        elif a.json:
            Path(a.json).parent.mkdir(parents=True, exist_ok=True)
            Path(a.json).write_text(json.dumps(res, indent=2) + "\n")
        else:
            for ln in perf.format_diff(res, a.rest[0], a.rest[1]):
                print(ln)
        return 0
    if a.rest:
        raise UsageError(f"unexpected arguments to `airlean perf`: {' '.join(a.rest)}")
    perf.run(existing_recording(a.input), gpu=not a.no_gpu)
    return 0


def diagnostics_channel(rec) -> None:
    """`analyze --diagnostics`: non-tiered operational diagnostics after the analysis.
    Never changes findings or exit status."""
    from . import diagnostics
    try:
        diags = diagnostics.diagnose_recording(rec)
        print(diagnostics.format_diagnostics(diags))
    except Exception as e:  # noqa: BLE001 - non-tiered channel must not alter exit status
        print(f"airlean: diagnostics channel failed: {type(e).__name__}: {e}", file=sys.stderr)


def cmd_diagnose(a) -> int:
    from . import diagnostics
    rec = existing_recording(a.input)
    cmp = existing_recording(a.compare) if a.compare else None
    diags = diagnostics.diagnose_recording(rec, compare_to=cmp)
    if a.json:
        payload = json.dumps({
            "schema": "airlean-diagnostics",
            "schema_version": 1,
            "tiered": False,
            "diagnostics": [d.to_dict() for d in diags],
        }, indent=2) + "\n"
        if a.json == "-":
            getattr(a, "json_to", sys.stdout).write(payload)
        else:
            Path(a.json).parent.mkdir(parents=True, exist_ok=True)
            Path(a.json).write_text(payload)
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
    from .paths import recordings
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
    from .recording import files
    return [p for p in files(out) if p.exists()]


def size_text(n: float) -> str:
    """'512 B', '1.5 KB', ... '12.3 GB' (powers of 1000)."""
    for unit in ("B", "KB", "MB"):
        if n < 1000:
            return f"{n:.0f} {unit}" if unit == "B" else f"{n:.1f} {unit}"
        n /= 1000
    return f"{n:.1f} GB"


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
    if a.out and Path(a.out).suffix != ".jsonl":
        raise UsageError(f"--out {a.out}: a recording's name ends in .jsonl")
    if a.symbolic:
        from .analyze import _require_symbcheck
        _require_symbcheck()       # before the program runs, not after
    config.suppression(a.suppress)     # a bad suppression file is a usage error before it runs too
    read_baselines(a, cmd)
    from .output import repo_state
    a.run_info = {"command": cmd, "repo": repo_state()}
    own = not a.out                 # the recording has a folder of its own
    out = Path(a.out) if a.out else new_check_recording(cmd)
    from .paths import results
    save = results("check", (out.stem if own else f"{out.stem}-{time.strftime('%Y%m%d-%H%M%S')}-"
                                                   f"{os.getpid()}") + ".json")
    a.dedupe_n = int(os.environ.get("MTLREC_DEDUPE_N") or DEDUPE_N) or None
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
    if getattr(a, "live_validation", False):       # a second run under shader validation (airlean/live.py)
        from . import live
        print("running the program again under Metal's shader and API validation (--live-validation)")
        a.live = live.run(cmd, out.with_name(out.stem + "-live.jsonl"), a.timeout)
    try:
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
    return _finish(res.findings, res.status, a.fail_on, program_failed=bool(untrusted))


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
    from . import diagnostics
    return [d.to_dict() for d in diagnostics.diagnose_recording(p)]


def _load_report_perf(path: str | None) -> dict | None:
    if not path:
        return None
    from . import perf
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
    from . import diff as diffmod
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
        payload = json.dumps(res, indent=1) + "\n"
        if a.json == "-":
            out = getattr(a, "json_to", sys.stdout)
            out.write(payload)
        else:
            p = Path(a.json)
            p.parent.mkdir(parents=True, exist_ok=True)
            p.write_text(payload, encoding="utf-8")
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
    from . import kernel
    if getattr(a, "msl_matrix", False):
        if not a.file:
            raise UsageError("give FILE.metal for --msl-matrix")
        from .air import matrix as msl_matrix
        stds = [s.strip() for s in a.matrix_stds.split(",") if s.strip()] if a.matrix_stds else None
        fm_modes = (False, True) if a.matrix_fast_math else (False,)
        res = msl_matrix.compile_matrix(
            a.file,
            stds=stds,
            fast_math_modes=fm_modes,
            verify_air_ir=a.matrix_verify,
            check_lean_parse=a.matrix_lean_parse,
        )
        doc = res.to_dict()
        if a.json:
            payload = json.dumps(doc, indent=2) + "\n"
            if a.json == "-":
                getattr(a, "json_to", sys.stdout).write(payload)
            else:
                p = Path(a.json)
                p.parent.mkdir(parents=True, exist_ok=True)
                p.write_text(payload, encoding="utf-8")
        else:
            print(res.summary())
        return 0 if not res.failed else 1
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
        res = kernel.check_batch(
            specs,
            no_gpu=a.no_gpu,
            workers=a.workers,
            sem_time_limit=a.sem_time_limit,
        )
        doc = {"schema": "airlean-kernel-batch", "schema_version": 1, "results": res}
        payload = json.dumps(doc, indent=1) + "\n"
        if a.json == "-":
            getattr(a, "json_to", sys.stdout).write(payload)
        elif a.json:
            Path(a.json).parent.mkdir(parents=True, exist_ok=True)
            Path(a.json).write_text(payload, encoding="utf-8")
        else:
            sys.stdout.write(payload)
        codes = {r["exit_code"] for r in res}
        for code in (FINDINGS, TOOL, USAGE, UNTRUSTED):
            if code in codes:
                return code
        return OK
    if getattr(a, "list_kernels", False):
        sp = kernel.load_spec(a.spec) if a.spec else {}
        fp = a.file or sp.get("file")
        if not fp:
            raise UsageError("give FILE.metal / FILE.metallib for --list-kernels")
        proj = kernel.discover_project_flags(
            fp,
            compile_commands=getattr(a, "compile_commands", None),
            xcconfigs=getattr(a, "xcconfigs", None) or (),
        )
        includes = list(proj["include_dirs"]) + list(sp.get("include") or ()) + list(a.includes or ())
        defines = dict(proj["defines"])
        spec_defs = sp.get("define") or ()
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
        math_mode = a.math_mode if a.math_mode is not None else (sp.get("math_mode") or proj["math_mode"])
        fp32_math = a.fp32_math if a.fp32_math is not None else (sp.get("fp32_math") or proj["fp32_math"])
        items = kernel.list_kernels(
            fp, include_dirs=includes, defines=defines, std=std,
            math_mode=math_mode, fp32_math=fp32_math, compile_flags=compile_flags,
        )
        if a.json:
            payload = json.dumps({"file": str(fp), "kernels": items}, indent=2) + "\n"
            if a.json == "-":
                getattr(a, "json_to", sys.stdout).write(payload)
            else:
                p = Path(a.json)
                p.parent.mkdir(parents=True, exist_ok=True)
                p.write_text(payload, encoding="utf-8")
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

        proj = kernel.discover_project_flags(
            fp,
            compile_commands=getattr(a, "compile_commands", None),
            xcconfigs=getattr(a, "xcconfigs", None) or (),
        )
        buf_specs = list(sp.get("buffers") or ()) + list(a.bufs or ())
        includes = list(proj["include_dirs"]) + list(sp.get("include") or ()) + list(a.includes or ())

        defines = dict(proj["defines"])
        spec_defs = sp.get("define") or ()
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

        compile_flags = list(proj["compile_flags"]) + list(sp.get("compile_flags") or ()) + list(a.compile_flags or ())
        std = a.std if a.std is not None else (sp.get("std") or proj["std"])
        math_mode = a.math_mode if a.math_mode is not None else (sp.get("math_mode") or proj["math_mode"])
        fp32_math = a.fp32_math if a.fp32_math is not None else (sp.get("fp32_math") or proj["fp32_math"])
        dispatch_kind = a.dispatch_kind or sp.get("dispatch_kind") or "threads"

        d = kernel.build_dispatch(
            fp, nm, _to_dims(gs), _to_dims(ts),
            [kernel.buffer_bytes(s) for s in buf_specs],
            include_dirs=includes, defines=defines, std=std, math_mode=math_mode,
            fp32_math=fp32_math, compile_flags=compile_flags,
            function_constants=fcs, threadgroup_memory=tgmem,
            textures=[tex_by_idx[i] for i in sorted(tex_by_idx)],
            dispatch_kind=dispatch_kind,
        )
        return d, fp, includes

    if a.watch:
        import contextlib
        import io

        def _run_watch_once():
            d, fp, _ = _build_and_opts()
            with contextlib.redirect_stdout(io.StringIO()):
                res = _analyze_and_print([d], a, f"airlean kernel {fp}")
            rc = _finish(res.findings, res.status, a.fail_on)
            return res.findings, rc

        def _get_watch_paths():
            sp = kernel.load_spec(a.spec) if a.spec else {}
            fp = a.file or sp.get("file")
            includes = list(sp.get("include") or ()) + list(a.includes or ())
            if not fp:
                return [Path(a.spec).resolve()] if a.spec else []
            return kernel.watch_paths(fp, includes, a.spec)

        return kernel.watch_loop(_run_watch_once, _get_watch_paths, interval=a.watch_interval)

    d, file_path, _ = _build_and_opts()
    res = _analyze_and_print([d], a, f"airlean kernel {file_path}")
    return _finish(res.findings, res.status, a.fail_on)


def cmd_export(a) -> int:
    rec = existing_recording(a.input)
    seq, pid = a.seq, a.pid
    if a.fingerprint:
        if seq is not None:
            raise UsageError("give either --seq or --fingerprint, not both")
        from .explain import resolve_fingerprint
        seq, pid = resolve_fingerprint(rec, a.fingerprint, pid=pid, allow_gpu=True)
    elif seq is None:
        raise UsageError("give --seq N or --fingerprint ID")
    if a.gputrace:
        from .perf import gputrace
        gputrace(rec, seq, a.out, pid=pid)
        return 0
    if a.seq_b is not None:
        from .export import export_pair
        export_pair(rec, seq, a.seq_b, a.out, pid=pid, relation=a.relation, air_a=a.air)
        return 0
    from .export import export
    export(rec, seq, a.out, pid=pid, air=a.air, minimise=not a.no_minimise)
    return 0


def _example_file(name: str) -> Path:
    """Return `examples/<name>` in a source checkout, else the bundled `airlean/examples/<name>`."""
    from .paths import REPO
    repo_p = REPO / "examples" / name
    if repo_p.is_file():
        return repo_p
    pkg_p = Path(__file__).resolve().parent / "examples" / name
    if pkg_p.is_file():
        return pkg_p
    raise ToolError(f"bundled example {name} not found")


def cmd_report_fp(a) -> int:
    from .tools import report_fp
    report_fp.run(existing_recording(a.input), a.seq, fingerprint=a.fingerprint, pid=a.pid,
                  out=a.out, air=a.air, minimise=not a.no_minimise,
                  archive=getattr(a, "archive", None))
    return 0


def cmd_demo(a) -> int:
    """`check` on a bundled kernel with an out-of-bounds read, then what the output says.
    Uses MLX when installed, else PyTorch, else the bundled PyObjC Metal example."""
    import importlib.util
    from .findings import REPO_URL
    from .paths import REPO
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
        from .findings import _docs_ref
        docs = REPO / "docs"
        doc_ref = (lambda f: shown_path(docs / f)) if docs.is_dir() else (
            lambda f: f"{REPO_URL}/blob/{_docs_ref()}/docs/{f}"
        )
        print(DEMO_TEXT.format(check=f"{airlean_command()} check", python=shown_path(sys.executable),
                               prog=shown_path(prog), fixed=shown_path(fixed),
                               exit_codes=doc_ref("exit-codes.md"),
                               custom=doc_ref("custom-kernels.md"),
                               tiers=doc_ref("findings.md")))
    else:
        print(f"\nThe demo expects a CONFIRMED and a DEFINITE oob-read and did not get them (exit "
              f"{code}). Run `{airlean_command()} doctor --probes`, and report the output above if it "
              f"passes.")
    return code


# --------------------------------------------------------------------------- tool commands

def cmd_setup(a) -> int:
    from .tools import setup
    return setup.run(mlx_air=a.mlx_air or (), lean=a.lean, python=a.python, rebuild=a.rebuild,
                     jobs=a.jobs, force=a.force)


def cmd_env(a) -> int:
    """`export` lines that make the programs a shell starts record into one recording, without
    the check / record wrapper (airlean.check needs it, docs/api.md)."""
    from .record.recorder import PYHOOK, recorder_env
    if a.out and Path(a.out).suffix != ".jsonl":
        raise UsageError(f"--out {a.out}: a recording's name ends in .jsonl")
    if a.out:
        out = Path(a.out).resolve()
    else:
        from .paths import recordings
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
        payload = json.dumps(doc, indent=1) + "\n"
        if a.json == "-":
            getattr(a, "json_to", sys.stdout).write(payload)
        else:
            p = Path(a.json)
            p.parent.mkdir(parents=True, exist_ok=True)
            p.write_text(payload, encoding="utf-8")
        return code
    return doctor.run(with_probes=a.probes)


def cmd_selftest(a) -> int:
    from .tools import selftest
    return selftest.run(full=a.full, share=a.share, conformance=a.conformance, no_gpu=a.no_gpu)


def cmd_clean(a) -> int:
    from .tools import clean
    return clean.run(recordings=a.recordings, cache=a.cache, results=a.results,
                     older_than=a.older_than, yes=a.yes)


def cmd_verify(a) -> int:
    """Re-check witness certificates (airlean.verify): exit 1 if one is refuted, else 3 if one
    could not be checked, else 0; 4 without airlean-check."""
    from .verify import REFUTED, SCHEMA, UNCHECKED, lean_check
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
        from .pack import pack_recording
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
        from .pack import unpack_recording
        rec = unpack_recording(a.archive, a.out)
        print(f"unpacked -> {rec}")
        return 0
    if a.rec_cmd == "rotate":
        import signal
        if a.pid <= 0:
            raise UsageError(f"invalid PID: {a.pid}")
        if a.to and not a.recording:
            raise UsageError("--to requires --recording BASE.jsonl (the server's initial MTLREC_OUT)")
        if a.to:
            base = Path(a.recording)
            target = Path(a.to).resolve()
            target.parent.mkdir(parents=True, exist_ok=True)
            ctl = Path(f"{base}.rotate-target")
            tmp = Path(f"{base}.rotate-target.{os.getpid()}.tmp")
            tmp.write_text(f"{target}\n", encoding="utf-8")
            os.replace(tmp, ctl)
        try:
            os.kill(a.pid, signal.SIGUSR1)
        except ProcessLookupError:
            raise UsageError(f"no process with PID {a.pid}") from None
        except PermissionError as exc:
            raise UsageError(f"cannot signal PID {a.pid}: {exc}") from None
        dest = f" -> {a.to}" if a.to else ""
        print(f"sent SIGUSR1 to PID {a.pid} to rotate recording{dest}")
        return 0

    from .validate import info, validate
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


def _rec_parser(sub) -> None:
    rc = sub.add_parser("rec", description="describe, check, or rotate a recording (docs/recording-format.md)")
    rsub = rc.add_subparsers(dest="rec_cmd", required=True, metavar="ACTION")
    for name, desc in (("info", "what a recording holds: format, size, processes, dispatches, kernels, "
                                "snapshot validity, libraries, notes"),
                       ("validate", "check every line of every file of a recording; exit 0 valid, "
                                    "4 corrupt, 3 incomplete (lines or processes missing)")):
        q = rsub.add_parser(name, description=desc)
        q.add_argument("input", metavar="REC.jsonl")
        q.add_argument("--debug", action="store_true", default=argparse.SUPPRESS,
                       help="print the traceback of an AIRLean error")
        q.set_defaults(fn=cmd_rec, usage_parser=q)
    rot = rsub.add_parser("rotate", description="trigger mtlrec_rotate in a running recorded server via SIGUSR1 "
                                                "(captures one request interval without stopping the server)")
    rot.add_argument("pid", type=int, metavar="PID", help="PID of the recorded server process")
    rot.add_argument("--recording", metavar="BASE.jsonl",
                     help="the server's initial MTLREC_OUT path (required with --to)")
    rot.add_argument("--to", metavar="NEXT.jsonl",
                     help="path for the next recording segment (default: auto-numbered BASE.segN.jsonl)")
    rot.add_argument("--debug", action="store_true", default=argparse.SUPPRESS,
                     help="print the traceback of an AIRLean error")
    rot.set_defaults(fn=cmd_rec, usage_parser=rot)

    pk = rsub.add_parser("pack", description="pack a recording and its metallibs into a portable, "
                                             "path-redacted .tar.gz archive for `analyze --untrusted`")
    pk.add_argument("input", metavar="REC.jsonl")
    pk.add_argument("--out", metavar="PACK.tar.gz",
                    help="output archive path (default: REC.jsonl.pack.tar.gz)")
    pk.add_argument("--redact-weights", action="store_true",
                    help="strip buffer snapshots of at least --weight-min-bytes and mark them inexact")
    pk.add_argument("--weight-min-bytes", type=_count, default=65536, metavar="BYTES",
                    help="minimum buffer size redacted by --redact-weights (default: 65536)")
    pk.add_argument("--debug", action="store_true", default=argparse.SUPPRESS,
                    help="print the traceback of an AIRLean error")
    pk.set_defaults(fn=cmd_rec, usage_parser=pk)

    upk = rsub.add_parser("unpack", description="safely extract a packed recording archive")
    upk.add_argument("archive", metavar="PACK.tar.gz")
    upk.add_argument("--out", required=True, metavar="DIR", help="destination folder")
    upk.add_argument("--debug", action="store_true", default=argparse.SUPPRESS,
                     help="print the traceback of an AIRLean error")
    upk.set_defaults(fn=cmd_rec, usage_parser=upk)


def cmd_suite_record(a) -> int:
    from .tools import suite
    _paths, status = suite.record_suite(a.lib, a.tests, python=a.python, tests_dir=a.tests_dir,
                                        tag=a.tag, k=a.k, snapshot_max=a.snapshot_max,
                                        timeout=a.timeout)
    return _finish([], status)


def cmd_suite_analyze(a) -> int:
    from .tools import suite
    bugs, status = suite.analyze_suite(a.files, gpu=not a.no_gpu, sem=not a.no_sem,
                                       repeats=a.repeats, sem_time_limit=a.sem_time_limit,
                                       workers=a.workers, symb=a.symbolic, triage=a.triage,
                                       hazard=not a.no_hazard)
    return _finish(bugs, status)


def cmd_regress(a) -> int:
    from .tools import regress
    return regress.run(a.lib, only=a.only, controls=not a.no_controls, reuse=a.reuse,
                       gpu=not a.no_gpu, sem=not a.no_sem, fixed_air=a.fixed_air,
                       repeats=a.repeats, sem_time_limit=a.sem_time_limit, workers=a.workers,
                       python=a.python)


def cmd_fuzz(a) -> int:
    from .fuzz import driver
    if getattr(a, "directed_shapes", None):
        cmd_tpl = list(a.directed_cmd) if a.directed_cmd else None
        path, findings, status = driver.run_directed_shapes(
            a.directed_shapes, cmd_template=cmd_tpl, out=a.out, tag=a.tag,
        )
        print("summary:", path)
        return _finish(findings, status)
    if not a.lib:
        raise UsageError("--lib is required unless --directed-shapes is given")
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
        path, findings, status = driver.run_cross_framework(ops=a.ops, seed=a.seed, out=a.out, tag=a.tag)
    else:
        path, status = driver.run(a.lib, ops=a.ops, budget_minutes=a.budget_minutes, seed=a.seed,
                                  out=a.out, tag=a.tag, python=a.python, oracle=a.oracle, preview=a.preview)
        findings = []
    print("summary:", path)
    return _finish(findings, status)


def cmd_fuzz_model(a) -> int:
    from .errors import RunStatus
    from .fuzz import model_mutate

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
    return _finish(findings, RunStatus())


def cmd_fuzzsan(a) -> int:
    from .fuzz import sanitize
    bugs, status = sanitize.run(a.lib, python=a.python, ops=a.ops, cases=a.cases, seed=a.seed,
                                gpu=not a.no_gpu, workers=a.workers, symb=a.symbolic,
                                triage=a.triage)
    return _finish(bugs, status)


def cmd_upstream_check(a) -> int:
    from .tools import upstream
    return upstream.run(a.snippet, head_air=a.head_air, python=a.python)


def cmd_versions(a) -> int:
    from .tools import versions
    return versions.main(a.repro, a.venvs, a.timeout)


def cmd_facts(a) -> int:
    from .tools import facts
    return facts.main(a.ids, a.out)


def cmd_hunt(a) -> int:
    from .hunt import builds, gpu_lock, report, schedule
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
            from .hunt.verify import verify
            return verify(a.lib, a.builds, a.ids, timeout=a.timeout)
        if a.hunt_cmd == "bisect":
            from .hunt.verify import bisect
            return bisect(a.repro, a.lib, a.good, a.bad, repeat=a.repeat, timeout=a.timeout, repo=a.repo)
        from .hunt.diff import diff
        return diff(a.old, a.new, lib=a.lib, ops=a.ops, seeds=a.seeds, findings=a.findings or (),
                    bench_pattern=a.bench, target=a.target, only=a.only, chunks=a.chunks)


def cmd_repro(a) -> int:
    from .paths import REPO
    mod = {"known": "airlean.repro.known", "candidates": "airlean.repro.candidates"}[a.which]
    args = list(a.args)
    if args and args[0] == "--":
        args = args[1:]
    env = dict(os.environ, PYTHONPATH=str(REPO) + os.pathsep + os.environ.get("PYTHONPATH", ""))
    return subprocess.call([sys.executable, "-m", mod, *args], env=env)


# --------------------------------------------------------------------------- parser

def _common(p):
    p.add_argument("--no-gpu", action="store_true", help="skip stage A (GPU validation replay)")
    p.add_argument("--no-sem", action="store_true", help="skip stage B (the Lean evaluator)")
    p.add_argument("--repeats", type=_count, default=3, metavar="N",
                   help="identical GPU replays used to detect nondeterminism (default 3; 0 = off)")
    p.add_argument("--workers", type=_count, default=8, metavar="N",
                   help="parallel stage B processes (default 8)")


def _incremental(p):
    p.add_argument("--no-cache", action="store_true",
                   help="analyse every launch again instead of using the result cache "
                        "(docs/usage.md#result-cache)")
    p.add_argument("--changed-since", metavar="REF",
                   help="analyse only launches of kernels whose code is not in the baseline REF: a "
                        "findings document or a git commit `check` ran at (docs/usage.md#pr-mode)")
    p.add_argument("--new-since", metavar="REF",
                   help="report findings that are in the baseline REF (same fingerprint and tier) as "
                        "suppressed: they do not count for the exit status")


def _stage_opts(p):
    p.add_argument("--symbolic", action="store_true",
                   help="also run the symbolic all-threads stage (airlean.symb) on launches "
                        "stage B did not run whole; needs `leaneval` and CaDiCaL (airlean setup "
                        "--lean)")
    p.add_argument("--no-hazard", action="store_true",
                   help="skip the inter-dispatch checks (airlean.hazard: dispatch-race, launch "
                        "limits, failed command buffers)")
    p.add_argument("--triage", action="store_true",
                   help="auto-triage SUSPECT findings (promote with exact inputs / GPU "
                        "validation, drop benign races)")
    p.add_argument("--apple-air", action="store_true",
                   help="also disassemble and analyse Apple code (metallibs under /System/); "
                        "its findings stay SUSPECT")


def _time_opts(p):
    p.add_argument("--sem-time-limit", type=_seconds, metavar="S",
                   help="stage B time limit per launch signature (default 60; 10 with --quick)")
    p.add_argument("--budget", type=parse_duration, metavar="DURATION",
                   help="whole-run wall-clock budget (e.g. 30s, 10m, 1h); prioritises changed code "
                        "and cached truncated launches, marks unreached launches 'not analysed: budget'")
    p.add_argument("--max-per-kernel", type=_count, metavar="N",
                   help="run stage B on at most N launch signatures per kernel: the first, the last and "
                        "evenly spaced ones between (default: all; 2 with --quick)")
    p.add_argument("--threadgroups", choices=("all", "auto"),
                   help="all: every threadgroup, boundary tiles first, until the time limit; auto: "
                        "corners, shape boundaries and a sample (default: all for your own kernels, "
                        "auto for the others)")
    p.add_argument("--quick", action="store_true",
                   help="a faster, partial run: --sem-time-limit 10 --max-per-kernel 2 unless given")


def _filter_opts(p):
    p.add_argument("--kernel", action="append", dest="kernels", metavar="GLOB",
                   help="validate and report only launches of kernels matching GLOB (repeatable); "
                        "chaining and the inter-dispatch checks still see every launch")
    p.add_argument("--skip-kernel", action="append", dest="skip_kernels", metavar="GLOB",
                   help="leave out launches of kernels matching GLOB (repeatable)")
    p.add_argument("--after-mark", metavar="LABEL",
                   help="only launches after mtlrec_mark(LABEL), in the process that set it")
    p.add_argument("--before-mark", metavar="LABEL",
                   help="only launches before mtlrec_mark(LABEL), in the process that set it")


def _preview(p):
    p.add_argument("--preview", action="store_true",
                   help="let new checkers that are still in preview report above SUSPECT "
                        "(docs/findings.md, Preview gate)")


def _diffexec_opts(p):
    p.add_argument("--diffexec", action="store_true",
                   help="also run stage D on up to --diffexec-max launches: compare the GPU result "
                        "with the AIR interpreter's on launches with exact inputs (finds "
                        "compiler/driver miscompiles)")
    p.add_argument("--no-diffexec", action="store_true",
                   help="disable the default budget-limited stage D sample on risk-ordered launches "
                        "(bfloat conversions, SIMD-group ops, emulated 64-bit ops)")
    p.add_argument("--diffexec-max", type=_count, default=50, metavar="N",
                   help="launches compared by stage D with --diffexec (one per kernel and code; default 50)")
    p.add_argument("--diffexec-time-limit", type=_seconds, default=60.0, metavar="S",
                   help="interpreter time limit per launch in stage D")


def _count(s: str) -> int:
    x = int(s)
    if x < 0:
        raise argparse.ArgumentTypeError(f"{s} is not a count (0 or more)")
    return x


def _days(s: str) -> float:
    x = float(s)
    if not x >= 0:
        raise argparse.ArgumentTypeError(f"{s} is not a number of days (0 or more)")
    return x


def _fraction(s: str) -> float:
    x = float(s)
    if not 0 <= x <= 1:
        raise argparse.ArgumentTypeError(f"{s} is not between 0 and 1")
    return x


def _seconds(s: str) -> float:
    x = float(s)
    if not x > 0:
        raise argparse.ArgumentTypeError(f"{s} is not a positive number of seconds")
    return x


_DUR_PART = re.compile(r"(\d+(?:\.\d+)?)\s*(h|m|s)?")
_DUR_UNIT = {None: 1.0, "s": 1.0, "m": 60.0, "h": 3600.0}


def parse_duration(s: str) -> float:
    """Parse a positive duration like '30', '45s', '10m', '1h', '1m30s' into seconds."""
    text = s.strip().lower()
    if not text:
        raise argparse.ArgumentTypeError("duration must not be empty")
    pos, total = 0, 0.0
    for m in _DUR_PART.finditer(text):
        if m.start() != pos:
            raise argparse.ArgumentTypeError(f"invalid duration {s!r} (expected e.g. 30s, 10m, 1h)")
        total += float(m.group(1)) * _DUR_UNIT[m.group(2)]
        pos = m.end()
    if pos != len(text) or not total > 0:
        raise argparse.ArgumentTypeError(f"invalid duration {s!r} (expected a positive duration like 30s, 10m, 1h)")
    return total


def _untrusted(p):
    p.add_argument("--untrusted", action="store_true",
                   help="the recording comes from someone else: validate it first, run the Metal "
                        "toolchain in a sandbox, read libraries only from its libs/ folder, cap "
                        "sizes, and do not run its code on the GPU (SECURITY.md)")
    p.add_argument("--allow-gpu", action="store_true",
                   help="with --untrusted, still run stage A: the recorded kernels then run on "
                        "this Mac's GPU, where a crafted one can hang or fault it")


def _allow_empty(p):
    p.add_argument("--allow-empty", action="store_true",
                   help="a recording without launches is not an error (exit 0, not 3)")


def _timeout(p):
    p.add_argument("--timeout", type=_seconds, metavar="SECONDS",
                   help="stop the program after SECONDS (SIGTERM, then SIGKILL, to its process "
                        "group) and keep what it recorded until then; exit 3 (default: no limit)")


def _tiers(s: str) -> frozenset:
    tiers = frozenset(t.strip().lower() for t in s.split(","))
    bad = sorted(tiers - {CONFIRMED, DEFINITE, SUSPECT})
    if bad:
        raise argparse.ArgumentTypeError(f"unknown tier {', '.join(bad)} (tiers: confirmed, definite, suspect)")
    return tiers


def _report_opts(p):
    _allow_empty(p)
    p.add_argument("--fail-on", type=_tiers, default=FAIL_ON, metavar="TIERS",
                   help="exit 1 when a finding has one of these comma-separated tiers "
                        "(default: confirmed,definite)")
    p.add_argument("--report", metavar="FILE.md", help="write a Markdown report")
    p.add_argument("--json", nargs="?", const="-", default=None, metavar="FILE",
                   help="write the findings document (JSON, docs/schema/findings-v1.json) to FILE, "
                        "or stdout when omitted or '-' (other lines go to stderr)")
    p.add_argument("--all", action="store_true", help="also print SUSPECT findings")
    p.add_argument("--witness", metavar="DIR",
                   help="write a witness certificate for each DEFINITE finding into DIR "
                        "(`airlean verify` re-checks one)")
    _format(p)
    p.add_argument("--suppress", metavar="FILE",
                   help="suppression file: matching findings are listed as suppressed and do not count "
                        "for the exit status (default: .airlean-suppress.toml in the current folder, if any)")
    p.add_argument("--require-coverage", type=_fraction, metavar="FRACTION",
                   help="exit 3 when fewer than this fraction of the recorded launches had every "
                        "threadgroup analysed with exact inputs")


def _output_format(s: str) -> tuple:
    from .output import FORMATS
    fmt, _, file = s.partition(":")
    if fmt not in FORMATS:
        raise argparse.ArgumentTypeError(f"unknown format {fmt} (formats: {', '.join(FORMATS)})")
    return fmt, file or None


def _format(p):
    p.add_argument("--format", action="append", type=_output_format, metavar="FMT[:FILE]",
                   help="also write the findings as sarif, junit, github, suppress, markdown, or html "
                        "to FILE, or to stdout without one, with every other line on stderr (repeatable)")


def _quiet(p):
    p.add_argument("-q", "--quiet", action="store_true",
                   help="do not show the program's output (the end of its stderr is still kept "
                        "for the status report)")


def _torch_mode(p):
    p.add_argument("--no-torch-mode", action="store_true",
                   help="do not run PyTorch ops under the recorder's dispatch mode, which changes a few "
                        "PyTorch results: no tensor extents (oob-tensor) and no Python lines for them")


def _record_opts(p):
    p.add_argument("-c", "--code", default=None, help="Python code to run")
    _quiet(p)
    p.add_argument("--no-snapshot", action="store_true",
                   help="do not record the buffers' contents: a smaller recording, whose launches "
                        "have no exact inputs to analyse with")
    _torch_mode(p)
    p.add_argument("--resign-copy", action="store_true",
                   help="copy a hardened-runtime binary or .app bundle to a temporary folder, "
                        "ad-hoc re-sign the copy without hardened runtime, and record that copy "
                        "(original untouched; never applies to SIP system binaries)")
    _timeout(p)
    _allow_empty(p)
    p.add_argument("cmd", nargs=argparse.REMAINDER, metavar="-- COMMAND ...",
                   help="the program to run, after --: `-- .venv/bin/python script.py ARGS`")


def _options_after_out(a) -> None:
    """`record OUT -c CODE`: argparse gives everything after OUT to the command; the options
    that come before the command's first word are record's own."""
    if a.cmd and a.cmd[0].startswith("-") and a.cmd[0] != "--":
        q = argparse.ArgumentParser(prog="airlean record")
        _record_opts(q)
        q.add_argument("--debug", action="store_true", default=argparse.SUPPRESS)
        q.parse_args(a.cmd, namespace=a)    # sets only the options given; cmd is the rest


def _nan_origin(a) -> int:
    from .nan import cmd_nan_origin
    return cmd_nan_origin(a)


def _explain(a) -> int:
    from .explain import cmd_explain
    return cmd_explain(a)


def _prove(a) -> int:
    from .prove import cmd_prove
    return cmd_prove(a)


def cmd_osv_export(a) -> int:
    from . import osv
    recs = osv.to_osv_records()
    if a.out:
        out = Path(a.out)
        osv.export_feed(out, directory=a.dir, records=recs)
        what = f"{len(recs)} OSV advisory files -> {out}" if a.dir else f"{len(recs)} OSV advisories -> {out}"
        print(what)
    else:
        bundle = {"schema_version": osv.OSV_SCHEMA_VERSION, "vulnerabilities": recs}
        print(json.dumps(bundle, indent=2))
    return OK


def cmd_osv_check(a) -> int:
    from . import osv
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
        text = json.dumps(res, indent=2) + "\n"
        if a.json == "-":
            getattr(a, "json_to", sys.stdout).write(text)
        else:
            p = Path(a.json)
            p.parent.mkdir(parents=True, exist_ok=True)
            p.write_text(text, encoding="utf-8")
    else:
        print(osv.format_check_text(res))
    if a.fail_on_match and res["matches"]:
        return FINDINGS
    return OK


def _config_opts(p: argparse.ArgumentParser) -> None:
    p.add_argument("--config", metavar="FILE", default=None,
                   help="use FILE as the configuration file instead of auto-discovering .airlean.toml")
    p.add_argument("--no-config", action="store_true",
                   help="ignore .airlean.toml / airlean.toml / pyproject.toml configuration")


def generate_completion(shell: str, parser: argparse.ArgumentParser | None = None) -> str:
    """Generate shell completion script (`bash`, `zsh`, or `fish`) from `build_parser()`."""
    p = parser or build_parser()
    sub_action = next(x for x in p._actions if isinstance(x, argparse._SubParsersAction))
    sub_names = sorted(k for k in sub_action.choices if k != "analyse")
    sub_opts: dict[str, list[str]] = {}
    for name in sub_names:
        sp = sub_action.choices[name]
        opts = sorted({
            opt for act in sp._actions for opt in act.option_strings
            if opt.startswith("--") and opt != "--help"
        })
        sub_opts[name] = opts
    top_opts = sorted({
        opt for act in p._actions for opt in act.option_strings
        if opt.startswith("--")
    })

    if shell == "bash":
        cases = []
        for name in sub_names:
            opts_str = " ".join(sub_opts[name])
            cases.append(f'    {name})\n      COMPREPLY=( $(compgen -W "{opts_str}" -- "$cur") )\n      return 0\n      ;;')
        return "\n".join([
            "# bash completion for airlean (generated by `airlean completion bash`)",
            "_airlean_complete() {",
            '  local cur="${COMP_WORDS[COMP_CWORD]}"',
            '  local cmd=""',
            "  local i",
            '  for ((i=1; i<COMP_CWORD; i++)); do',
            '    if [[ "${COMP_WORDS[i]}" != -* ]]; then',
            '      cmd="${COMP_WORDS[i]}"',
            "      break",
            "    fi",
            "  done",
            '  if [[ -z "$cmd" ]]; then',
            f'    COMPREPLY=( $(compgen -W "{" ".join(sub_names + top_opts)}" -- "$cur") )',
            "    return 0",
            "  fi",
            '  case "$cmd" in',
            *cases,
            "  esac",
            "}",
            "complete -o default -F _airlean_complete airlean",
            "",
        ])

    if shell == "zsh":
        sub_list = " ".join(f"'{n}'" for n in sub_names)
        cases = []
        for name in sub_names:
            opts_args = " ".join(f"'{o}'" for o in sub_opts[name])
            cases.append(f"    {name})\n      _arguments {opts_args} '*:file:_files'\n      ;;")
        return "\n".join([
            "#compdef airlean",
            "# zsh completion for airlean (generated by `airlean completion zsh`)",
            "_airlean() {",
            "  local -a commands",
            f"  commands=({sub_list})",
            "  if (( CURRENT == 2 )); then",
            "    _describe 'command' commands",
            "    return",
            "  fi",
            '  case "$words[2]" in',
            *cases,
            "  esac",
            "}",
            "compdef _airlean airlean",
            "",
        ])

    if shell == "fish":
        lines = [
            "# fish completion for airlean (generated by `airlean completion fish`)",
            f'set -l __airlean_cmds {" ".join(sub_names)}',
        ]
        for name in sub_names:
            lines.append(f'complete -c airlean -n "not __fish_seen_subcommand_from $__airlean_cmds" -a "{name}"')
        for name in sub_names:
            for opt in sub_opts[name]:
                long_name = opt.lstrip("-")
                lines.append(f'complete -c airlean -n "__fish_seen_subcommand_from {name}" -l "{long_name}"')
        return "\n".join(lines) + "\n"

    raise UsageError(f"unsupported shell {shell!r}: expected bash, zsh, or fish")


def cmd_completion(a) -> int:
    sys.stdout.write(generate_completion(a.shell))
    return 0


def build_parser() -> argparse.ArgumentParser:
    p = argparse.ArgumentParser(prog="airlean", description=__doc__,
                                formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("--version", action=_Version)
    _config_opts(p)
    # no help per command: the description above lists them in two groups
    sub = p.add_subparsers(dest="sub", required=True, metavar="COMMAND",
                           help="one of the commands above")

    r = sub.add_parser("record", description="record the compute launches of a program into a "
                                             "recording (docs/recording-format.md)")
    r.add_argument("out", metavar="OUT.jsonl")
    _record_opts(r)
    r.set_defaults(fn=cmd_record)

    an = sub.add_parser("analyze", aliases=["analyse"], description="analyse a recording")
    an.add_argument("input")
    _config_opts(an)
    _common(an)
    _incremental(an)
    _stage_opts(an)
    _time_opts(an)
    _diffexec_opts(an)
    an.add_argument("--precision", action="store_true",
                    help="[preview] also run the shadow-precision mode on launches with exact inputs: "
                         "SUSPECT precision-loss findings (docs/findings.md)")
    an.add_argument("--resume", nargs="?", const=True, default=None, metavar="JOURNAL.jsonl",
                    help="write completed launch results incrementally to a per-run journal and "
                         "resume from it after an interruption (default path under out/cache/journals/)")
    an.add_argument("--shard", metavar="I/N", default=None,
                    help="analyse deterministic shard I of N (1-based, e.g. 1/4); merge with `airlean merge`")
    _filter_opts(an)
    _preview(an)
    _report_opts(an)
    _untrusted(an)
    an.add_argument("--perf", action="store_true",
                    help="then run the performance channel (as `airlean perf`): facts, not "
                         "findings, never in the exit status")
    an.add_argument("--diagnostics", action="store_true",
                    help="then run non-tiered operational diagnostics (as `airlean diagnose`): "
                         "never affects findings or exit status")
    an.set_defaults(fn=cmd_analyze)

    dg = sub.add_parser("diagnose", description="non-tiered operational diagnostics on a recording "
                                                "(GPU timeouts, resource growth, kernel selection); exit 0")
    dg.add_argument("input", metavar="REC.jsonl")
    dg.add_argument("--compare", metavar="REC2.jsonl", default=None,
                    help="second recording to compare kernel selection against")
    dg.add_argument("--json", nargs="?", const="-", default=None, metavar="FILE",
                    help="emit JSON output to FILE (or stdout when omitted or '-')")
    dg.set_defaults(fn=cmd_diagnose)

    pf = sub.add_parser("perf", description="performance facts of a recording, or `perf diff OLD NEW`, "
                                            "apart from findings (docs/usage.md#performance-channel); exit 0")
    pf.add_argument("input", metavar="REC.jsonl | diff")
    pf.add_argument("rest", nargs="*", metavar="ARG")
    pf.add_argument("--no-gpu", action="store_true", help="no timing replay on the GPU")
    pf.add_argument("--json", nargs="?", const="-", default=None, metavar="FILE",
                    help="emit JSON output for `perf diff` to FILE (or stdout when omitted or '-')")
    pf.set_defaults(fn=cmd_perf)

    mg = sub.add_parser("merge", description="merge JSON reports from `airlean analyze --shard I/N --json`")
    mg.add_argument("inputs", nargs="+", metavar="SHARD.json")
    mg.add_argument("-o", "--out", "--output", dest="output", metavar="MERGED.json", default=None,
                    help="write merged JSON report to file (default: stdout)")
    mg.add_argument("--fail-on", type=_tiers, default=FAIL_ON, metavar="TIERS",
                    help="exit 1 when a non-suppressed finding has one of these comma-separated tiers "
                         "(default: confirmed,definite)")
    mg.set_defaults(fn=cmd_merge)

    st = sub.add_parser("stream", description="incrementally analyse rotated recording segments in a directory")
    st.add_argument("directory", metavar="DIR")
    _config_opts(st)
    st.add_argument("--pattern", default="*.jsonl", help="segment filename glob (default: *.jsonl)")
    st.add_argument("--max-pending", type=int, default=8,
                    help="max queued closed segments before dropping oldest as not analysed (default: 8)")
    st.add_argument("--settle", type=float, default=0.25,
                    help="seconds a segment without an exit meta line must be idle before analysis")
    st.add_argument("--poll-interval", type=float, default=0.1,
                    help="seconds between directory polls when streaming continuously (default: 0.1)")
    st.add_argument("--duration", type=float, default=None, help="stop polling after N seconds")
    st.add_argument("--once", action="store_true", help="analyse currently present segments and exit")
    st.add_argument("--json", nargs="?", const="-", default=None, metavar="FILE",
                    help="write JSON summary to FILE (or stdout when omitted or '-')")
    st.add_argument("--fail-on", type=_tiers, default=FAIL_ON, metavar="TIERS",
                    help="exit 1 when a finding has one of these comma-separated tiers "
                         "(default: confirmed,definite)")
    _common(st)
    _stage_opts(st)
    _time_opts(st)
    st.set_defaults(fn=cmd_stream)

    vf = sub.add_parser("verify", description="re-check witness certificates written by --witness: "
                                              "verified (exit 0), refuted (1), cannot check (3)")
    vf.add_argument("certs", nargs="+", metavar="CERT.json")
    vf.add_argument("--recording", metavar="REC.jsonl",
                    help="the recording (default: the path the certificate names)")
    vf.add_argument("--no-gpu", action="store_true",
                    help="no effect, kept for compatibility: Lean replays without the GPU")
    vf.add_argument("--max-bytes", type=int, default=None, metavar="N",
                    help="override airlean-check's memory limit in bytes (default 256 MiB)")
    vf.add_argument("--max-steps", type=int, default=None, metavar="N",
                    help="override airlean-check's per-thread step budget (default 2000000)")
    vf.add_argument("--max-moves", type=int, default=None, metavar="N",
                    help="override airlean-check's threadgroup move budget")
    vf.add_argument("--max-trace", type=int, default=None, metavar="N",
                    help="override airlean-check's race trace event cap")
    vf.add_argument("--max-releases", type=int, default=None, metavar="N",
                    help="override airlean-check's spin-wait release threadgroup cap")
    vf.set_defaults(fn=cmd_verify)

    ck = sub.add_parser("check", description="record a program and analyse it")
    _config_opts(ck)
    ck.add_argument("-c", "--code", default=None, help="Python code to run")
    ck.add_argument("--out", metavar="REC.jsonl",
                    help="where to write the recording (default: a new folder "
                         "out/recordings/check/<program>-<time>-<pid>/)")
    ck.add_argument("--keep", action="store_true",
                    help="keep the recording after the analysis (default: delete it; the "
                         "findings are always saved under out/results/check/)")
    _quiet(ck)
    _torch_mode(ck)
    ck.add_argument("--resign-copy", action="store_true",
                    help="copy a hardened-runtime binary or .app bundle to a temporary folder, "
                         "ad-hoc re-sign the copy without hardened runtime, and record that copy")
    _timeout(ck)
    _common(ck)
    _incremental(ck)
    _stage_opts(ck)
    _time_opts(ck)
    _diffexec_opts(ck)
    _filter_opts(ck)
    _preview(ck)
    _report_opts(ck)
    ck.add_argument("--live-validation", action="store_true",
                    help="[preview] run the program a second time under Metal's shader and API validation, "
                         "which also checks launches stage A cannot replay (MPS, MPSGraph, Core ML); "
                         "slower, and its findings stay gated under --preview (docs/findings.md)")
    ck.add_argument("cmd", nargs=argparse.REMAINDER, metavar="-- COMMAND ...",
                    help="the program to run, after --: `-- .venv/bin/python script.py ARGS`")
    ck.set_defaults(fn=cmd_check)

    kn = sub.add_parser("kernel", description="check one kernel of a Metal source file or .metallib: "
                                              "one launch built from the grid, buffers, and options given, "
                                              "through stages A and B (docs/custom-kernels.md)")
    _config_opts(kn)
    kn.add_argument("file", nargs="?", metavar="FILE.metal|FILE.metallib",
                    help="Metal source file or compiled .metallib (optional when set in --spec)")
    kn.add_argument("--spec", metavar="LAUNCH.json",
                    help="JSON launch-spec file (CLI flags override spec values)")
    kn.add_argument("--batch", metavar="SPECS.jsonl",
                    help="check a JSONL stream of launch specs (inline 'source' or 'file') in one run")
    kn.add_argument("--msl-matrix", action="store_true",
                    help="compile FILE.metal across local MSL standards/fast-math targets (airlean.air.matrix)")
    kn.add_argument("--matrix-stds", default="", metavar="STD,...",
                    help="comma-separated MSL standards for --msl-matrix (default: all locally supported)")
    kn.add_argument("--matrix-fast-math", action="store_true",
                    help="compile both strict and fast-math cells in --msl-matrix")
    kn.add_argument("--matrix-verify", action="store_true",
                    help="run AIR IR verification on each compiled --msl-matrix cell")
    kn.add_argument("--matrix-lean-parse", action="store_true",
                    help="check Lean AIR parsing on each compiled --msl-matrix cell")
    kn.add_argument("--kernel", dest="name", metavar="NAME", help="the kernel function")
    kn.add_argument("--grid", metavar="X[,Y,Z]",
                    help="threads in the grid (or threadgroups with --dispatch-kind threadgroups)")
    kn.add_argument("--threadgroup", metavar="X[,Y,Z]", help="threads per threadgroup")
    kn.add_argument("--dispatch-kind", choices=("threads", "threadgroups"), default=None,
                    help="whether --grid counts threads (default) or threadgroups")
    kn.add_argument("--buf", action="append", dest="bufs", metavar="NAME=SHAPE:DTYPE[:FILL]",
                    help="a buffer argument, by name or [[buffer(i)]] number: SHAPE like 64x64, "
                         "DTYPE like float32, FILL a number (default 0), arange or rand; or "
                         "NAME=FILE.npy (repeat for every buffer argument)")
    kn.add_argument("-I", "--include", action="append", dest="includes", metavar="DIR",
                    help="header search directory for #include (repeatable)")
    kn.add_argument("-D", "--define", action="append", dest="defines", metavar="NAME[=VALUE]",
                    help="preprocessor macro definition (repeatable)")
    kn.add_argument("--std", metavar="VER", help="Metal language version, e.g. metal3.2 or 4.0")
    kn.add_argument("--math-mode", choices=("safe", "relaxed", "fast"), default=None,
                    help="Metal math mode (default: fast)")
    kn.add_argument("--fp32-math", choices=("fast", "precise"), default=None,
                    help="Metal fp32 math function precision")
    kn.add_argument("--compile-flag", action="append", dest="compile_flags", metavar="FLAG",
                    help="extra flag passed to the Metal compiler (repeatable)")
    kn.add_argument("--compile-commands", metavar="FILE|DIR", default=None,
                    help="path to compile_commands.json (or build dir); auto-discovered upward by default")
    kn.add_argument("--xcconfig", action="append", dest="xcconfigs", metavar="FILE.xcconfig",
                    help="Xcode .xcconfig file to extract Metal -I/-D/std/math flags from (repeatable)")
    kn.add_argument("--list-kernels", action="store_true",
                    help="list compute kernels and argument slots in FILE.metal or FILE.metallib and exit")
    kn.add_argument("--fc", action="append", dest="fcs", metavar="INDEX=TYPE:VALUE",
                    help="function constant binding, e.g. 0=bool:true or 1=uint32:16 (repeatable)")
    kn.add_argument("--tgmem", action="append", dest="tgmems", metavar="INDEX=BYTES",
                    help="threadgroup memory binding length in bytes, e.g. 0=1024 (repeatable)")
    kn.add_argument("--tex", action="append", dest="textures", metavar="INDEX=WxH[xD][:FMT[:TYPE]]",
                    help="texture argument descriptor, e.g. 0=64x64:rgba32float:2d (repeatable)")
    kn.add_argument("--watch", action="store_true",
                    help="re-run whenever the shader, its local #include headers, or --spec change, "
                         "printing only findings that changed")
    kn.add_argument("--watch-interval", type=float, default=0.3, metavar="SEC",
                    help="poll interval in seconds for --watch (default: 0.3)")
    _common(kn)
    _time_opts(kn)
    _preview(kn)
    _report_opts(kn)
    kn.set_defaults(fn=cmd_kernel, no_hazard=True, symbolic=False, triage=False, diffexec=False,
                    no_diffexec=True, diffexec_max=0, diffexec_time_limit=0.0, kernels=None,
                    skip_kernels=None, after_mark=None, before_mark=None)

    ex = sub.add_parser("export", description="write a standalone, redacted repro bundle of one recorded "
                                              "launch: its code, launch and only the input bytes its "
                                              "findings need, with a run.py that replays it with PyObjC "
                                              "alone (docs/usage.md#repro-bundles)")
    ex.add_argument("input", metavar="REC.jsonl")
    ex.add_argument("--seq", type=int, metavar="N", help="the launch's sequence number")
    ex.add_argument("--seq-b", type=int, metavar="M",
                    help="second launch sequence number for a 2-launch inter-dispatch repro bundle")
    ex.add_argument("--relation", choices=("concurrent-encoder", "same-encoder", "cross-cb"),
                    default="concurrent-encoder",
                    help="encoder relation for --seq-b pair bundles (default: concurrent-encoder)")
    ex.add_argument("--fingerprint", metavar="ID",
                    help="select the launch by a finding's fingerprint (or unique hex prefix)")
    ex.add_argument("--pid", type=int, metavar="PID",
                    help="the launch's process, when several recorded processes have launch N")
    ex.add_argument("--out", metavar="DIR", help="bundle folder (default: out/results/bundles/<kernel>-<seq>)")
    ex.add_argument("--air", metavar="FILE.ll",
                    help="the kernel's AIR, instead of the code the recording names")
    ex.add_argument("--no-minimise", action="store_true", help="keep the recorded grid")
    ex.add_argument("--gputrace", action="store_true",
                    help="instead of a bundle, replay the launch inside a Metal GPU capture and write "
                         "a .gputrace for Xcode (--out FILE.gputrace; default "
                         "out/results/gputrace/<kernel>-<seq>.gputrace)")
    ex.set_defaults(fn=cmd_export)

    st = sub.add_parser("setup", description="build the recorder, check the toolchain, fetch/compile MLX AIR")
    st.add_argument("--mlx-air", action="append", metavar="VERSION",
                    help="fetch MLX kernel sources at VERSION (e.g. 0.32.4) or 'head' and compile "
                         "them to out/cache/air/mlx-<VERSION>/ll (repeatable)")
    st.add_argument("--lean", action="store_true", help="also build the Lean executables that decide every verdict, and the proofs (lean/)")
    st.add_argument("--python", action="append", metavar="PY",
                    help="also check that this interpreter can be recorded (repeatable)")
    st.add_argument("--rebuild", action="store_true", help="rebuild the recorder dylib")
    st.add_argument("--force", action="store_true", help="recompile MLX AIR even if present")
    st.add_argument("--jobs", type=int, default=8, help="parallel compiler processes")
    st.set_defaults(fn=cmd_setup)

    dr = sub.add_parser("doctor", description="check the Metal toolchain, the GPU, whether this build "
                                              "was tested, and the recorder build; exit 0, or 4 when "
                                              "a check failed")
    dr.add_argument("--probes", action="store_true",
                    help="also run the per-run canaries: GPU validation and the ordering checker "
                         "must find planted bugs (a few seconds)")
    dr.add_argument("--json", nargs="?", const="-", metavar="FILE",
                    help="write the check results as JSON (docs/schema/doctor-v1.json); default stdout (-)")
    dr.set_defaults(fn=cmd_doctor)

    en = sub.add_parser("env", description="print shell `export` lines that make the programs this shell "
                                           "starts next record into one recording, without the check / "
                                           "record wrapper: eval \"$(airlean env)\" (docs/api.md)")
    en.add_argument("--out", metavar="REC.jsonl", help="the recording (default: a new one under out/recordings/env)")
    en.set_defaults(fn=cmd_env)

    dm = sub.add_parser("demo", description="run `check` on a bundled kernel with an out-of-bounds read "
                                             "(examples/) and explain the output; exit status as check")
    dm.set_defaults(fn=cmd_demo)

    stt = sub.add_parser("selftest", description="run the GPU gate (scripts/gpu_gate.py): known bugs "
                                                 "must be found and controls must give no finding, "
                                                 "with the verdicts committed in tests/golden/gpu/; "
                                                 "exit 0, 1 when a verdict differs, 4 when a case "
                                                 "could not run")
    stt.add_argument("--full", action="store_true",
                     help="all gate cases; most need the interpreters under out/venvs/ "
                          "(default: the MLX 0.32.4 cases)")
    stt.add_argument("--share", action="store_true",
                     help="end with a summary to paste into a platform report: chip, macOS, "
                          "versions, outcome per case; no paths or user names")
    stt.add_argument("--conformance", action="store_true",
                     help="run the MSL/WGSL conformance suite (airlean.fuzz.conformance)")
    stt.add_argument("--no-gpu", action="store_true",
                     help="with --conformance, run Lean evaluator checks without GPU replay")
    stt.set_defaults(fn=cmd_selftest)

    cl = sub.add_parser("clean", description="list disposable data under out/ (recordings and caches "
                                             "by default); --yes deletes it")
    cl.add_argument("--recordings", action="store_true", help="raw recordings (out/recordings)")
    cl.add_argument("--cache", action="store_true", help="derived caches (out/cache)")
    cl.add_argument("--results", action="store_true", help="findings and reports (out/results)")
    cl.add_argument("--older-than", type=_days, metavar="DAYS",
                    help="only entries not modified for DAYS days")
    cl.add_argument("--yes", action="store_true", help="really delete")
    cl.set_defaults(fn=cmd_clean)

    _rec_parser(sub)

    rp = sub.add_parser("report", description="convert a findings document (--json FILE, or the one "
                                              "`check` saves under out/results/check/) to other formats")
    rp.add_argument("input", metavar="FINDINGS.json")
    rp.add_argument("--diagnostics", metavar="DIAG.json | REC.jsonl", default=None,
                    help="attach non-tiered operational diagnostics to markdown/html reports")
    rp.add_argument("--perf", metavar="REC.perf.jsonl", default=None,
                    help="attach non-tiered performance facts to markdown/html reports")
    _format(rp)
    rp.set_defaults(fn=cmd_report)

    df = sub.add_parser("diff", description="compare two saved findings documents: added findings, "
                                            "resolved findings, tier moves, and coverage changes "
                                            "(docs/usage.md#airlean-diff)")
    df.add_argument("old", metavar="A.json", help="baseline findings document (schema v1)")
    df.add_argument("new", metavar="B.json", help="newer findings document (schema v1)")
    df.add_argument("--fail-on", type=_tiers, default=FAIL_ON, metavar="TIERS",
                    help="exit 1 when an added finding or upward tier move lands in these tiers "
                         "(default: confirmed,definite)")
    df.add_argument("--fail-on-coverage-drop", action="store_true",
                    help="exit 3 when full coverage ratio drops, a new recording gap appears, or "
                         "B crashed while A did not")
    df.add_argument("--include-suppressed", action="store_true",
                    help="include suppressed findings in the comparison")
    df.add_argument("--format", dest="diff_format", choices=("text", "markdown"), default="text",
                    help="stdout format: plain text (default) or PR-comment Markdown")
    df.add_argument("--markdown", metavar="FILE",
                    help="also write a PR-comment Markdown summary to FILE")
    df.add_argument("--max-baseline-age", type=int, default=30, metavar="DAYS",
                    help="warn when A.json is older than DAYS days (default 30; 0 disables)")
    df.add_argument("--json", metavar="FILE",
                    help="write the diff as JSON (- for stdout, with any other output on stderr)")
    df.set_defaults(fn=cmd_diff)

    ov = sub.add_parser("osv", description="public known-bug feed in OSV 1.6.0 schema and offline version check")
    ovsub = ov.add_subparsers(dest="osv_cmd", required=True, metavar="ACTION")
    ove = ovsub.add_parser("export", description="export public known bugs in OSV 1.6.0 JSON format")
    ove.add_argument("-o", "--out", metavar="PATH",
                     help="output file (JSON bundle) or directory (with --dir); default stdout")
    ove.add_argument("--dir", action="store_true",
                     help="write one <ID>.json advisory file per bug into --out directory")
    ove.set_defaults(fn=cmd_osv_export)
    ovc = ovsub.add_parser("check", description="check installed (or specified) library versions against "
                                                "public known bugs without running GPU workloads")
    ovc.add_argument("--version", action="append", metavar="LIB=VER",
                     help="library version to check (repeatable, e.g. --version mlx=0.32.4); "
                          "default: inspect installed packages")
    ovc.add_argument("--json", nargs="?", const="-", metavar="FILE",
                     help="write check results as JSON (- for stdout)")
    ovc.add_argument("--fail-on-match", action="store_true",
                     help="exit 1 when any checked version matches a known bug")
    ovc.set_defaults(fn=cmd_osv_check)

    rfp = sub.add_parser("report-fp", description="write an attachable false-positive report folder: "
                                                  "redacted `export` bundle, path-free environment "
                                                  "summary, and pre-filled issue template (ISSUE.md)")
    rfp.add_argument("input", metavar="REC.jsonl")
    rfp.add_argument("--seq", type=int, metavar="N", help="the launch's sequence number")
    rfp.add_argument("--fingerprint", metavar="ID",
                     help="select the launch by a finding's fingerprint (or unique hex prefix)")
    rfp.add_argument("--pid", type=int, metavar="PID",
                     help="the launch's process, when several recorded processes have launch N")
    rfp.add_argument("--out", metavar="DIR",
                     help="output folder (default: out/results/fp-reports/<kernel>-<seq>)")
    rfp.add_argument("--air", metavar="FILE.ll",
                     help="the kernel's AIR, instead of the code the recording names")
    rfp.add_argument("--no-minimise", action="store_true", help="keep the recorded grid")
    rfp.add_argument("--archive", nargs="?", const=True, default=None, metavar="FILE",
                     help="pack the bundle, ISSUE.md, environment.txt, and suppress.toml into one "
                          "attachable .tar.gz (default: <out>.tar.gz) or .zip archive")
    rfp.set_defaults(fn=cmd_report_fp)

    no = sub.add_parser("nan-origin", description="the first launch that made NaN or Inf from exact, "
                        "finite inputs, in a recording or a program it records (a lead, not a finding; "
                        "docs/usage.md#airlean-nan-origin)")
    no.add_argument("-c", "--code", default=None, help="Python code to run")
    no.add_argument("--instr", action="store_true",
                    help="also run the origin launch in the interpreter and name the instructions "
                         "that made NaN or Inf from finite operands")
    no.add_argument("--keep", action="store_true", help="keep the recording of a program")
    _quiet(no)
    _timeout(no)
    no.add_argument("input", nargs="?", help="a recording (REC.jsonl), or the program after --")
    no.add_argument("cmd", nargs=argparse.REMAINDER)
    no.set_defaults(fn=_nan_origin)

    pv = sub.add_parser("prove", description="prove that a kernel meets a specification for all "
                        "inputs and schedules, or refute it with a counterexample (docs/prove.md); "
                        "exit 0 proved, 1 refuted, 3 unknown")
    pv.add_argument("source", metavar="FILE.metal", help="the kernel's Metal source (or AIR .ll)")
    pv.add_argument("spec", metavar="SPEC", help="the specification file")
    pv.add_argument("-D", "--define", action="append", dest="defines", default=[], metavar="NAME[=VAL]",
                    help="preprocessor macro for compiling .metal (repeatable)")
    pv.add_argument("--fc", action="append", dest="fcs", default=[], metavar="INDEX=TYPE:VAL",
                    help="Metal function constant value, e.g. 0=bool:true or 1=uint32:16 (repeatable)")
    pv.add_argument("--jobs", type=int, default=4, metavar="N",
                    help="parallel CaDiCaL workers for sliced goals (default 4)")
    pv.add_argument("--slice", action="store_true",
                    help="force per-goal sliced solving (and sliced certificate layout with --cert)")
    pv.add_argument("--no-slice", action="store_true",
                    help="disable per-goal slicing and solve as one monolithic SAT formula")
    pv.add_argument("--cert", metavar="DIR",
                    help="save the checked certificate (DIR/formula.cnf, proof.lrat, manifest.json)")
    pv.add_argument("--check-cert", metavar="DIR", help="check a saved certificate instead of solving")
    pv.add_argument("--gpu", action="store_true", help="replay a counterexample on the GPU")
    pv.add_argument("--timeout", type=int, default=60, metavar="S", help="SAT time limit (default 60)")
    pv.add_argument("--samples", type=int, default=16, metavar="N",
                    help="random inputs run before solving (default 16)")
    pv.add_argument("--seed", type=int, default=1, help="seed of the random inputs")
    pv.add_argument("--json", nargs="?", const="-", default=None, metavar="FILE",
                    help="also write the result as JSON to FILE (or stdout when omitted or '-')")
    pv.set_defaults(fn=_prove)

    ex = sub.add_parser("explain", description="the instructions a finding's witness thread ran "
                        "before the finding (docs/usage.md#airlean-explain)")
    ex.add_argument("input", help="a recording (REC.jsonl)")
    ex.add_argument("--seq", type=int, help="the launch (its seq in the recording)")
    ex.add_argument("--fingerprint", metavar="ID",
                    help="select the finding (and launch, without --seq) by its fingerprint or unique hex prefix")
    ex.add_argument("--pid", type=int, help="its process, when the recording holds several")
    ex.add_argument("--finding", type=int, default=1, metavar="K",
                    help="the K-th interpreter finding of the launch that names a thread (default 1)")
    ex.add_argument("--last", type=int, default=30, metavar="N", help="instructions shown (default 30)")
    ex.add_argument("--patch", action="store_true",
                    help="also try an advisory AIR patch (a barrier for a race, a bounds guard for "
                         "an out-of-bounds access) and show it if the finding is gone when the "
                         "patched kernel is checked again; advice only")
    ex.add_argument("--json", nargs="?", const="-", metavar="FILE",
                    help="write the explanation as JSON (docs/schema/explain-v1.json); default stdout (-)")
    ex.set_defaults(fn=_explain)

    su = sub.add_parser("suite", description="record / analyse a library's own test suite")
    ssub = su.add_subparsers(dest="suite_cmd", required=True, metavar="ACTION")
    sr = ssub.add_parser("record", description="record test files (one process each)")
    sr.add_argument("lib", choices=["mlx", "torch"])
    sr.add_argument("tests", nargs="+", help="test file names, e.g. test_fft test_fast")
    sr.add_argument("--python", help="interpreter of the library under test (default: this one)")
    sr.add_argument("--tests-dir", help="test folder (default: corpus/mlx/python/tests or "
                                        "corpus/torch-tests)")
    sr.add_argument("--tag", default="", help="output sub-folder suffix, e.g. 0.32.5")
    sr.add_argument("-k", default=None, help="pytest -k expression")
    sr.add_argument("--snapshot-max", type=int, default=8 << 20,
                    help="max bytes snapshotted per buffer (default 8 MiB)")
    sr.add_argument("--timeout", type=float, default=3600)
    sr.set_defaults(fn=cmd_suite_record)
    sa = ssub.add_parser("analyze", help="analyse suite recordings")
    sa.add_argument("files", nargs="+")
    _common(sa)
    _stage_opts(sa)
    sa.add_argument("--sem-time-limit", type=float, default=60)
    sa.set_defaults(fn=cmd_suite_analyze)

    rg = sub.add_parser("regress", description="known-bug regression: record and analyse workloads with "
                                        "bugs fixed upstream")
    rg.add_argument("--lib", default="all", choices=["mlx", "torch", "all"])
    rg.add_argument("--only", action="append", metavar="NAME", help="workload name (repeatable)")
    rg.add_argument("--no-controls", action="store_true", help="skip the negative controls")
    rg.add_argument("--reuse", action="store_true", help="reuse existing recordings")
    rg.add_argument("--fixed-air", metavar="DIR|VERSION",
                    help="also analyse with a fixed MLX build's AIR (e.g. 'head')")
    rg.add_argument("--python", help="interpreter to record with (default: this one)")
    _common(rg)
    rg.add_argument("--sem-time-limit", type=float, default=180)
    rg.set_defaults(fn=cmd_regress)

    fz = sub.add_parser("fuzz", description="API-level differential fuzzer (GPU vs float64 reference)")
    fz.add_argument("--lib", required=False, default=None, choices=["mlx", "torch", "candle"])
    fz.add_argument("--ops", default="", help="comma-separated op names or families")
    fz.add_argument("--budget-minutes", type=float, default=10)
    fz.add_argument("--seed", type=int, default=0)
    fz.add_argument("--out", default=None, help="output folder (default out/results/fuzz)")
    fz.add_argument("--tag", default=None, help="file suffix (default: _<lib>)")
    fz.add_argument("--python", default=None, help="interpreter of the library under test")
    fz.add_argument("--directed-shapes", metavar="REC.jsonl", default=None,
                    help="synthesize boundary shapes from a recording's AIR constants (airlean.fuzz.shapes)")
    fz.add_argument("--directed-cmd", nargs="+", metavar="ARG", default=None,
                    help="command template (with optional {shape} placeholder) to record each directed shape")
    fz.add_argument("--oracle", default="diff",
                    choices=["diff", "metamorphic", "large-stride", "boundary", "special",
                             "determinism", "views", "exhaustive", "call-order",
                             "fused-optim", "random-ops", "layout-mismatch", "cross-framework"],
                    help="diff: GPU vs float64 reference and CPU backend (default); metamorphic: GPU vs GPU "
                         "relations (layout / batch / dtype widening / identities), default tag _<lib>_meta; "
                         "large-stride: MLX / PyTorch MPS 32-bit index-overflow probes (views of 2-4 GiB buffers; --ops "
                         "selects families / probes; runs every probe once, ignores the budget), tag "
                         "_<lib>_largestride; boundary: the boundary engine (sizes pinned to powers of two "
                         "+-1 under the diff oracle, then the row-replication oracle up to 2^31 / 2^32 "
                         "elements), tag _<lib>_boundary; special: diff with one NaN / inf / -0 / subnormal at "
                         "a structural position (reductions, scans, sorts, softmax, pooling, norms); "
                         "determinism: 3 GPU runs per case compared bit for bit (SUSPECT only)")
    fz.add_argument("--max-gb", type=float, default=None,
                    help="large-stride: skip probes needing more device memory than this (default 4.5); "
                         "boundary: memory budget per case (default: half of the free memory)")
    _preview(fz)
    fz.set_defaults(fn=cmd_fuzz)

    fm = sub.add_parser("fuzz-model", description="generate and test mutated SafeTensors / GGUF model "
                                                  "headers against a loader (airlean.fuzz.model_mutate)")
    fm.add_argument("--format", dest="model_format", choices=("safetensors", "gguf", "both"), default="both")
    fm.add_argument("--out", default=None, help="output directory for mutated models and recordings")
    fm.add_argument("--timeout", type=float, default=60.0, help="per-case loader timeout (s)")
    fm.add_argument("--json", action="store_true", help="emit JSON summary")
    fm.add_argument("cmd", nargs=argparse.REMAINDER, metavar="-- LOADER_CMD ...",
                    help="optional loader command (uses {model} placeholder or appends model path)")
    fm.set_defaults(fn=cmd_fuzz_model)

    fs = sub.add_parser("fuzzsan", description="fuzzer edge cases recorded and analysed by both stages")
    fs.add_argument("--lib", required=True, choices=["mlx", "torch"])
    fs.add_argument("--python", default=None)
    fs.add_argument("--ops", default="")
    fs.add_argument("--cases", type=int, default=12)
    fs.add_argument("--seed", type=int, default=0)
    fs.add_argument("--no-gpu", action="store_true")
    fs.add_argument("--workers", type=int, default=8)
    _stage_opts(fs)
    fs.set_defaults(fn=cmd_fuzzsan)

    uc = sub.add_parser("upstream-check", description="replay a snippet's MLX dispatches with the installed "
                                               "and HEAD kernels and compare outputs")
    uc.add_argument("snippet")
    uc.add_argument("--head-air", default=None, help="HEAD AIR folder (default out/cache/air/mlx-head/ll)")
    uc.add_argument("--python", default=None)
    uc.set_defaults(fn=cmd_upstream_check)

    rp = sub.add_parser("repro", description="user-level reproductions of found bugs (fresh processes)")
    rp.add_argument("which", choices=["known", "candidates"],
                    help="known: BUGS.md section B; candidates: section A (--mlx PY --torch PY)")
    rp.add_argument("args", nargs=argparse.REMAINDER)
    rp.set_defaults(fn=cmd_repro)

    vr = sub.add_parser("versions", description="run a triage repro under several venvs, one at a time, "
                                                "and print whether each reproduced the bug, did not or "
                                                "could not run; exit 4 when a run timed out or exited "
                                                "outside the repro contract, else 0")
    vr.add_argument("repro", help="a triage/*/repro.py, its folder, or a BUGS.md id such as N80")
    vr.add_argument("--venvs", nargs="+", metavar="DIR",
                    help="venv folders (default: .venv and out/venvs/*)")
    vr.add_argument("--timeout", type=_seconds, default=1800.0, metavar="SECONDS",
                    help="stop a run after SECONDS (default 1800)")
    vr.set_defaults(fn=cmd_versions)

    fa = sub.add_parser("facts", description="write a facts sheet for one report group of BUGS.md rows: "
                                             "the machine, each row's fields, its repro and the runs saved "
                                             "by `airlean versions` (Markdown, facts only)")
    fa.add_argument("ids", nargs="+", metavar="ID", help="BUGS.md ids of the group, such as N80 N81")
    fa.add_argument("--out", metavar="FILE", help="write the sheet to FILE (default: stdout)")
    fa.set_defaults(fn=cmd_facts)

    hu = sub.add_parser("hunt", description="AIRLean on new library releases (docs/usage.md, hunting): "
                                            "immutable builds, fix verification, bisection, version differential")
    hsub = hu.add_subparsers(dest="hunt_cmd", required=True)
    h = hsub.add_parser("fetch", description="install one immutable venv (or native ggml build) per "
                                             "(library, version, commit) under out/venvs/hunt/, within $AIRLEAN_HUNT_GB")
    h.add_argument("lib", choices=["mlx", "torch", "tinygrad", "ggml"])
    h.add_argument("version", help="a release (e.g. 0.32.5, b13115), 'latest', 'nightly' (PyTorch), "
                                   "a git commit (MLX/tinygrad/ggml), or a local ggml build directory")
    h.add_argument("--python", default=None, help="base interpreter of the venv (default: this one)")
    hsub.add_parser("list", description="the fetched builds, their size and whether they are intact")
    h = hsub.add_parser("verify", description="run the repro of every BUGS.md section A row of LIB on each build")
    h.add_argument("lib", choices=["mlx", "torch", "tinygrad", "ggml"])
    h.add_argument("--builds", nargs="+", metavar="ID", help="build ids (default: every build of LIB)")
    h.add_argument("--ids", nargs="+", metavar="ID", help="BUGS.md ids (default: every section A row of LIB)")
    h.add_argument("--timeout", type=_seconds, default=1800.0, metavar="SECONDS")
    h = hsub.add_parser("bisect", description="find the adjacent nightlies (PyTorch) or git commits "
                                              "(MLX/tinygrad/ggml with --repo) between which a repro changes")
    h.add_argument("repro", help="a triage/*/repro.py, its folder, or a BUGS.md id")
    h.add_argument("good", help="older nightly version or git ref")
    h.add_argument("bad", help="newer nightly version or git ref")
    h.add_argument("--lib", default="torch", choices=["torch", "mlx", "tinygrad", "ggml"])
    h.add_argument("--repo", default=None, metavar="DIR", help="local git checkout for git-commit bisection")
    h.add_argument("--repeat", type=int, default=1, help="runs per build (any reproduced counts)")
    h.add_argument("--timeout", type=_seconds, default=1800.0, metavar="SECONDS")
    h = hsub.add_parser("diff", description="replay the fuzz corpus (or a target harness via --target) on two builds; "
                                            "report load failures, verdict changes and value regressions")
    h.add_argument("old", help="a hunt build id, a bench venv name (mlx0325), a venv folder, or a ggml build dir")
    h.add_argument("new")
    h.add_argument("--lib", choices=["mlx", "torch", "tinygrad", "ggml"], default=None)
    h.add_argument("--target", default="", choices=["", "inductor", "mlx_jit", "tinygrad", "ggml"],
                   help="diff via a target harness instead of the fuzz corpus")
    h.add_argument("--only", default="", help="case filter (or comma-separated ggml tbo runs) for --target")
    h.add_argument("--chunks", type=int, default=1, help="chunk count for --target")
    h.add_argument("--ops", nargs="+", default=None, help="fuzz ops or families (default: all)")
    h.add_argument("--seeds", type=int, default=2, help="seeds 0..N-1 per op (default 2)")
    h.add_argument("--findings", nargs="+", metavar="JSONL", help="also replay the cases of these findings files")
    h.add_argument("--bench", default="", metavar="PATTERN", help="also run the bench cases matching PATTERN")
    h = hsub.add_parser("run", description="one time-boxed pass: fetch the newest builds, verify, diff, report")
    h.add_argument("--libs", nargs="+", default=["mlx"], choices=["mlx", "torch", "tinygrad", "ggml"])
    h.add_argument("--nightly", action="store_true", help="also the newest PyTorch nightly")
    h.add_argument("--dry-run", action="store_true", help="print planned hunt actions without fetching or running GPU jobs")
    h.add_argument("--hours", type=float, default=8.0, help="start no step after this many hours")
    h.add_argument("--timeout", type=_seconds, default=1800.0, metavar="SECONDS", help="per repro run")
    h.add_argument("--seeds", type=int, default=2)
    hsub.add_parser("report", description="write the private HTML report out/results/hunt/index.html")
    for q in hsub.choices.values():
        q.add_argument("--debug", action="store_true", default=argparse.SUPPRESS,
                       help="print the traceback of an AIRLean error")
        q.set_defaults(usage_parser=q)
    comp = sub.add_parser("completion", description="print shell completion script for bash, zsh, or fish")
    comp.add_argument("shell", choices=("bash", "zsh", "fish"), help="target shell")
    comp.set_defaults(fn=cmd_completion)

    hu.set_defaults(fn=cmd_hunt)
    for q in {id(q): q for q in [p, *sub.choices.values(), *ssub.choices.values(), *ovsub.choices.values()]}.values():
        # accepted before or after the command; SUPPRESS keeps a subcommand from resetting it
        q.add_argument("--debug", action="store_true", default=argparse.SUPPRESS,
                       help="print the traceback of an AIRLean error")
        q.set_defaults(usage_parser=q)      # the innermost wins: its usage for an unknown option
    p.commands = list(sub.choices)
    return p


def _typos(p, argv: list) -> argparse.Namespace:
    """Parse `argv`; a mistyped command or option is a usage error (exit 2) that names the
    closest valid one, and an unknown option shows the usage of its command, not airlean's."""
    import difflib
    word = next((w for w in argv if not w.startswith("-")), None)
    if word is not None and word not in p.commands:
        near = difflib.get_close_matches(word, p.commands, n=1)
        p.error(f"unknown command '{word}'" + (f"; did you mean '{near[0]}'?" if near else "")
                + " (`airlean --help` lists the commands)")
    a, extra = p.parse_known_args(argv)
    if extra:
        q = a.usage_parser
        near = difflib.get_close_matches(extra[0].split("=")[0],
                                         [o for x in q._actions for o in x.option_strings], n=1)
        q.error(f"unrecognized arguments: {' '.join(extra)}"
                + (f"; did you mean {near[0]}?" if near else ""))
    return a


def _deprecated_keep(argv: list) -> list:
    """`check --keep REC.jsonl` (the output path, before `--out`) is `check --out REC.jsonl
    --keep`, with a warning. Only options before the program's command are looked at."""
    cmd = None
    skip_next = False
    for w in argv:
        if skip_next:
            skip_next = False
            continue
        if w in ("--config",):
            skip_next = True
            continue
        if w.startswith("-"):
            continue
        cmd = w
        break
    if cmd != "check":
        return argv
    out = list(argv)
    for i, w in enumerate(out):
        if w in ("--", "-c", "--code"):
            break
        path = w[len("--keep="):] if w.startswith("--keep=") else out[i + 1] if (
            w == "--keep" and i + 1 < len(out)) else None
        if path is not None and path.endswith(".jsonl"):
            print(f"airlean: `--keep {path}` is deprecated: use `--out {path} --keep`", file=sys.stderr)
            out[i:i + (1 if "=" in w else 2)] = ["--out", path, "--keep"]
            break
    return out


#: printed once per run with --apple-air
APPLE_AIR_NOTICE = ("airlean: --apple-air disassembles Apple's metallibs on this machine; the macOS licence "
                    "(/Library/Documentation/License.lpdf, \"No Reverse Engineering\") restricts that except as "
                    "the law allows. The result stays in the local cache: do not share it")


def main(argv=None) -> int:
    p = build_parser()
    argv = _deprecated_keep(list(sys.argv[1:] if argv is None else argv))
    a = None
    # the one place that maps errors to exit codes (airlean.errors, docs/exit-codes.md); one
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
            os.environ[APPLE_AIR_ENV] = "1"     # spawned workers and every stage read it (D4)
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
            if not to_stdout:
                return a.fn(a)
            a.json_to = sys.stdout      # that output alone; every other line to stderr
            with contextlib.redirect_stdout(sys.stderr):
                return a.fn(a)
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
    print(f"airlean: {msg}", file=sys.stderr)
    return code

if __name__ == "__main__":
    sys.exit(main())
