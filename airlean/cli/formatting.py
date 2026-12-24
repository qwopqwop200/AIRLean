"""Terminal, Markdown, JSON, and environment formatting helpers for `airlean.cli`."""
from __future__ import annotations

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
from pathlib import Path

from airlean.engine.findings import DOCS, advice, group_findings, kernel_family, known_line, root_cause
from airlean.engine.pipeline import APPLE_CODE, library_version
from airlean.record.reader import python_site
from airlean.report import output
from airlean.report.html import COVERAGE_HINTS
from airlean.report.output import finding_fingerprint

from ..dispatch import CONFIRMED, DEFINITE, SUSPECT


def size_text(n: float) -> str:
    """'512 B', '1.5 KB', ... '12.3 GB' (powers of 1000)."""
    for unit in ("B", "KB", "MB"):
        if n < 1000:
            return f"{n:.0f} {unit}" if unit == "B" else f"{n:.1f} {unit}"
        n /= 1000
    return f"{n:.1f} GB"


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


def version() -> str:
    """airlean.__version__, looked up on first use: the lookup is a third of the start-up time."""
    from .. import __version__
    return __version__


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


def _is_bidi_or_tag(cp: int) -> bool:
    return (
        cp == 0x061C
        or 0x200E <= cp <= 0x200F
        or 0x202A <= cp <= 0x202E
        or 0x2066 <= cp <= 0x2069
        or 0xE0000 <= cp <= 0xE007F
    )


def sanitize_inline(text: str) -> str:
    """Escape ANSI/C0/DEL/C1 control characters, Unicode bidi overrides, and tag characters.

    Plain printable ASCII (0x20..0x7e) and ordinary printable Unicode pass through unchanged.
    """
    out: list[str] = []
    changed = False
    for ch in text:
        cp = ord(ch)
        if cp < 0x20:
            changed = True
            if ch == "\r":
                out.append("\\r")
            elif ch == "\n":
                out.append("\\n")
            elif ch == "\t":
                out.append("\\t")
            else:
                out.append(f"\\x{cp:02x}")
        elif cp == 0x7F or 0x80 <= cp <= 0x9F:
            changed = True
            out.append(f"\\x{cp:02x}")
        elif _is_bidi_or_tag(cp):
            changed = True
            if cp <= 0xFFFF:
                out.append(f"\\u{cp:04x}")
            else:
                out.append(f"\\U{cp:08x}")
        else:
            out.append(ch)
    return "".join(out) if changed else text


def sanitize_block(text: str, gutter: str = "  | ") -> str:
    """Render untrusted multi-line text inside a gutter with every line sanitized."""
    if not text:
        return ""
    norm = text.replace("\r\n", "\n")
    return "\n".join(f"{gutter}{sanitize_inline(line)}" for line in norm.split("\n"))


def _clip_raw(text: str) -> str:
    """Raw (unsanitized) clip for machine-readable JSON fields."""
    text = text.rstrip()
    out = "\n".join(text.splitlines()[:CLIP_LINES])[:CLIP_CHARS]
    return out if out == text else out + f" [... {len(text) - len(out)} more characters]"


def clip(text: str) -> str:
    """The start of `text`: at most CLIP_LINES lines and CLIP_CHARS characters, sanitized for display."""
    text = text.rstrip().replace("\r\n", "\n")
    raw_out = "\n".join(text.split("\n")[:CLIP_LINES])[:CLIP_CHARS]
    sanitized = "\n".join(sanitize_inline(line) for line in raw_out.split("\n"))
    return sanitized if raw_out == text else sanitized + f" [... {len(text) - len(raw_out)} more characters]"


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
    return sanitize_inline(
        tidy(demangle(f"[{f.tier.upper()}] {f.kind} in {f.kernel}{owner}{loc}{who}: {f.message} [{tag}]"))
    )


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
        out.append(sanitize_inline(tidy(f"  {len(g)} findings {_why(f)}: {_places(g)}")))
    if known_line(f):
        out.append(sanitize_inline(tidy(f"  {known_line(f)}")))
    if site := python_site((f.details or {}).get("python")):
        out.append(sanitize_inline(tidy(f"  python: {site}")))
    if advice(f):
        out.append(sanitize_inline(tidy(f"  what to do: {advice(f)}")))
    if nxt := next_command(f, rec):
        out.append(sanitize_inline(f"  next: {nxt}"))
    return out


def _launches(xs) -> str:
    """'n (kernel k of n, ...)' for launches analysed on part of their threadgroups."""
    ex = ", ".join(f"{k[:40]} {run} of {total}" for k, _pid, _seq, run, total in xs[:3])
    return f"{len(xs)} ({ex}{', ...' if len(xs) > 3 else ''})"


def write_json(target: str, doc, *, stream=None, indent: int = 1) -> None:
    """Write `doc` as formatted JSON to `stream` (default stdout) when `target == '-'`, else `Path(target)`."""
    payload = json.dumps(doc, indent=indent) + "\n"
    if target == "-":
        (stream or sys.stdout).write(payload)
    else:
        p = Path(target)
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(payload, encoding="utf-8")


def coverage_lines(c) -> list:
    """The coverage block in text form: one line per category that is not empty;
    without launches only what the recording and recorder notes say."""
    if not c.launches:
        return ["coverage: no launches recorded", *(f"  recording: {x}" for x in c.recording),
                *(f"  recorder: {x}" for x in c.recorder)]
    out = [f"coverage: {c.launches} launches recorded",
           f"  every threadgroup analysed with exact inputs: {c.full}"]
    if c.sampled:
        out.append(f"  part of the threadgroups: {_launches(c.sampled)}; "
                   f"--symbolic attempts all-threads checking (may be incomplete on budgets/unsupported constructs)")
    if c.time_limited:
        out.append(f"  cut by the time or step limit: {_launches(c.time_limited)}; "
                   f"--sem-time-limit S raises the limit, "
                   f"--symbolic attempts all-threads checking (may be incomplete on budgets/unsupported constructs)")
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
    from ..paths import REPO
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
    from ..air.compile import toolchain_version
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
    from airlean.record.reader import iter_meta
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
            "not_analysed": [{"kernel": k, "reason": _clip_raw(why)} for k, why in sorted(set(res.not_analysed))],
            **({"portability": list(res.portability)} if getattr(res, "portability", None) else {})})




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
        every = getattr(sys.modules.get("airlean.cli"), "PROGRESS_EVERY", PROGRESS_EVERY)
        if prev is not None and done < total and now - prev < (0.5 if self.tty else every):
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


