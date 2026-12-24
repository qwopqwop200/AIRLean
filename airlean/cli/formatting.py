"""Terminal, Markdown, JSON, and environment formatting helpers backed by Lean `utilcmd`."""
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
from airlean.lean import corecmd
from airlean.record.reader import python_site
from airlean.report import output
from airlean.report.html import COVERAGE_HINTS
from airlean.report.output import finding_fingerprint

from ..dispatch import CONFIRMED, DEFINITE, SUSPECT

CLIP_LINES, CLIP_CHARS, LISTED, PROGRESS_EVERY, TAIL_LINES = 6, 600, 8, 10.0, 10
ENV_KEYS = ("executable", "python", "macos", "macos_build", "gpu", "gpu_family", "metal")
_SYM_HINT = "--symbolic attempts all-threads checking (may be incomplete on budgets/unsupported constructs)"

def size_text(n: float) -> str:
    for u in ("B", "KB", "MB"):
        if n < 1000:
            return f"{n:.0f} B" if u == "B" else f"{n:.1f} {u}"
        n /= 1000
    return f"{n:.1f} GB"

def shown_path(p) -> str:
    full, cwd = os.path.abspath(p), os.getcwd()
    if not full.startswith(cwd.rstrip("/") + "/"):
        return str(p)
    return rel if "/" in (rel := os.path.relpath(full)) else "./" + rel

def airlean_command() -> str:
    arg0 = sys.argv[0] if sys.argv and sys.argv[0] else ""
    if not arg0 or arg0.endswith(".py") or arg0 == "-c" or "airlean" not in Path(arg0).name:
        return f"{shown_path(sys.executable)} -m airlean.cli"
    on_path = shutil.which(Path(arg0).name)
    return Path(arg0).name if on_path and os.path.realpath(on_path) == os.path.realpath(arg0) else shown_path(arg0)

def version() -> str:
    from .. import __version__
    return __version__

def tidy(text: str) -> str:
    cwd, home = os.getcwd(), os.path.expanduser("~")
    if cwd != "/":
        text = re.sub(rf"(?<![\w./~-]){re.escape(cwd)}/", "", text)
    return re.sub(rf"(?<![\w./~-]){re.escape(home)}(?![\w.-])", "~", text) if home != "/" else text

def _tidy_all(x):
    if isinstance(x, str):
        return tidy(x)
    return [_tidy_all(v) for v in x] if isinstance(x, list) else (
        {k: _tidy_all(v) for k, v in x.items()} if isinstance(x, dict) else x)

def sanitize_inline(text: str) -> str:
    return text if (out := str(corecmd.ask("utilcmd", "sanitize_text", text=text)["sanitized"])) == text else out

def sanitize_block(text: str, gutter: str = "  | ") -> str:
    if not text:
        return ""
    return str(corecmd.ask("utilcmd", "sanitize_text", text=text, block=True, gutter=gutter)["sanitized"])

def _clip_raw(text: str) -> str:
    out = "\n".join((text := text.rstrip()).splitlines()[:CLIP_LINES])[:CLIP_CHARS]
    return out if out == text else f"{out} [... {len(text) - len(out)} more characters]"

def clip(text: str) -> str:
    raw = "\n".join((text := text.rstrip().replace("\r\n", "\n")).split("\n")[:CLIP_LINES])[:CLIP_CHARS]
    san = "\n".join(sanitize_inline(ln) for ln in raw.split("\n"))
    return san if raw == text else f"{san} [... {len(text) - len(raw)} more characters]"

md = lambda text: str(corecmd.ask("utilcmd", "sanitize_text", text=" ".join(text.split()), markdown=True)["markdown"])
_local_name = lambda m: demangle(m.group())
demangle = lambda text: str(corecmd.ask("utilcmd", "demangle", text=text, mode="text")["demangled"])
suppressed = lambda f: (f.details or {}).get("suppressed")

def _thread(t, beside=None) -> str:
    try:
        tg, tid = (tuple(x) for x in t)
        near = beside is not None and tuple(beside[0]) == tg
    except (TypeError, ValueError, IndexError):
        return f"thread {t}"
    return f"thread {tid}" + ("" if near else f" of threadgroup {tg}")

def _finding_launch(f) -> tuple[int | None, int | None]:
    if f.witness:
        return f.witness[2], f.witness[0]
    det = f.details or {}
    return (det["seq"], det.get("pid")) if det.get("seq") is not None else (None, None)

def format_finding(f) -> str:
    loc = ", ".join(x for x in (f.src, f"AIR line {f.line}" if f.line else "") if x)
    who = (f" {_thread(f.thread)}" if f.thread else "") + (
        f" and {_thread(f.other_thread, f.thread)}" if f.thread and f.other_thread else ""
    )
    owner = f" [{o}]" if (o := (f.details or {}).get("owner")) else ""
    seq, _ = _finding_launch(f)
    tag = ", ".join(x for x in (f"seq {seq}" if seq is not None else "", f"id {finding_fingerprint(f)}") if x)
    loc_s = f" ({loc})" if loc else ""
    msg = f"[{f.tier.upper()}] {f.kind} in {f.kernel}{owner}{loc_s}{who}: {f.message} [{tag}]"
    return sanitize_inline(tidy(demangle(msg)))

def next_command(f, rec) -> str | None:
    if not rec or _finding_launch(f)[0] is None:
        return None
    sub = "explain" if f.thread else "export"
    return f"{airlean_command()} {sub} {shlex.quote(shown_path(rec))} --fingerprint {finding_fingerprint(f)}"

def _places(g) -> str:
    dets = [x.details or {} for x in g]
    wseq = lambda x: f" (seq {x.witness[2]})" if x.witness else ""
    if all(d.get("seq_a") is not None for d in dets):
        head, items = "seq ", [f"{a}->{b}" for a, b in sorted((d["seq_a"], d["seq_b"]) for d in dets)]
    elif root_cause(g[0])[2] == "family" and len({x.kernel for x in g}) > 1:
        head, items = "", [f"{x.kernel}{f' (AIR line {x.line})' if x.line else ''}{wseq(x)}" for x in g]
    elif all(x.line and not x.src for x in g) and len({x.witness for x in g}) == 1:
        head, items = "AIR lines ", [str(n) for n in sorted({x.line for x in g})]
    else:
        head, items = "", [(x.src or (f"AIR line {x.line}" if x.line else x.kernel)) + wseq(x) for x in g]
    return head + ", ".join(items[:LISTED]) + (f", and {len(items) - LISTED} more" if len(items) > LISTED else "")

def _why(f) -> str:
    det = f.details or {}
    fam = f"in family {kernel_family(f.kernel)}" + (f" ({det['rule']})" if det.get("rule") else "")
    return {"buffer": f"on buffer {det.get('buffer')}",
            "partner": f"against the access at AIR line {det.get('other_line')}",
            "threads": "with the same witness threads", "family": fam}.get(root_cause(f)[2], "at the same place")

def format_group(g, rec=None) -> list:
    f = g[0]
    extras = (
        f"  {len(g)} findings {_why(f)}: {_places(g)}" if len(g) > 1 else "",
        f"  {k}" if (k := known_line(f)) else "",
        f"  python: {s}" if (s := python_site((f.details or {}).get("python"))) else "",
        f"  what to do: {a}" if (a := advice(f)) else "",
    )
    out = [format_finding(f), *(sanitize_inline(tidy(x)) for x in extras if x)]
    return out + ([sanitize_inline(f"  next: {nxt}")] if (nxt := next_command(f, rec)) else [])

def _launches(xs) -> str:
    ex = ", ".join(f"{k[:40]} {run} of {total}" for k, _pid, _seq, run, total in xs[:3])
    return f"{len(xs)} ({ex}{', ...' if len(xs) > 3 else ''})"

def write_json(target: str, doc, *, stream=None, indent: int = 1) -> None:
    payload = json.dumps(doc, indent=indent) + "\n"
    if target == "-":
        (stream or sys.stdout).write(payload)
    else:
        p = Path(target)
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(payload, encoding="utf-8")

def coverage_lines(c) -> list:
    if not c.launches:
        return ["coverage: no launches recorded", *(f"  recording: {x}" for x in c.recording),
                *(f"  recorder: {x}" for x in c.recorder)]
    out = [f"coverage: {c.launches} launches recorded", f"  every threadgroup analysed with exact inputs: {c.full}"]
    out += [txt for val, txt in (
        (c.sampled, f"  part of the threadgroups: {_launches(c.sampled)}; {_SYM_HINT}" if c.sampled else ""),
        (c.time_limited, (f"  cut by the time or step limit: {_launches(c.time_limited)}; "
                          f"--sem-time-limit S raises the limit, {_SYM_HINT}") if c.time_limited else ""),
        (c.generated, f"  every threadgroup, generated inputs: {c.generated}; "
                      "raise AIRLEAN_RECORD_MAX_BYTES or drop --no-snapshot for exact inputs"),
        (c.represented, f"  same kernel, shape and arguments as an analysed launch, its data not checked: "
                        f"{c.represented}; MTLREC_DEDUPE_N=0 snapshots every launch"),
        (c.from_cache, f"  results served by the result cache (--no-cache analyses again): {c.from_cache}"),
        (c.apple_replayed, f"  Apple code, GPU replay only (validation, sentinel guards): {c.apple_replayed}"),
    ) if val]
    if c.not_analysed:
        why = ", ".join(f"{k} {n}" for k, n in sorted(c.apple_not_replayed.items()))
        out += [
            f"  not analysed: {k} {n}" + (f" (not replayed: {why})" if k == APPLE_CODE and why else "")
            + (f"; {h}" if (h := COVERAGE_HINTS.get(k)) else "")
            for k, n in sorted(c.not_analysed.items())
        ]
    if c.replay_failed:
        out.append("  GPU replay failed: " + ", ".join(f"{k} {n}" for k, n in sorted(c.replay_failed.items())))
    out += ([f"  inter-dispatch: {c.inter_dispatch}"] if c.inter_dispatch else [])
    out += ([f"  GPU validation: {c.gpu_validation}"] if c.gpu_validation else [])
    return out + [f"  recording: {x}" for x in c.recording] + [f"  recorder: {x}" for x in c.recorder]

def summary_line(res, suspect_shown: bool = False) -> str:
    c, sus = res.coverage, res.by_tier(SUSPECT)
    return str(corecmd.ask(
        "utilcmd", "format_summary", full_launches=c.full, total_launches=c.launches,
        suspect_count=len(sus), suspect_groups=len(group_findings(sus)) if sus else 0, suspect_shown=suspect_shown,
    )["summary"])

def write_report(path: Path, a, title: str, env: dict | None = None) -> None:
    head = environment_lines(env) if env else [f"AIRLean {version()}"]
    lines = [f"# AIRLean report: {md(tidy(title))}", "", *(f"{md(tidy(x))}  " for x in head), "",
             f"What the tiers mean and what to do with a finding: {md(tidy(DOCS))}", ""]
    if notes := a.status.notes():
        lines += [*(f"**{md(tidy(n))}**  " for n in notes), ""]
    lines += ["## coverage", "", "```", *(tidy(x) for x in coverage_lines(a.coverage)), "```", ""]
    for tier in (CONFIRMED, DEFINITE, SUSPECT):
        fs = a.by_tier(tier)
        gs = [*group_findings(f for f in fs if not suppressed(f)), *group_findings(filter(suppressed, fs))]
        lines += [f"## {tier} ({len(fs)}{f' in {len(gs)} groups' if len(gs) < len(fs) else ''})", ""]
        for g in gs:
            f, (head_ln, *rest) = g[0], format_group(g)
            origin = " ".join(w for w in (f.dispatch_origin or "").split() if not w.startswith("rec:pid="))
            sup = suppressed(f)
            lines += [
                f"- {md(head_ln)}",
                *([f"  - address: {md(tidy(demangle(f.address)))}"] if f.address else ()),
                *([f"  - origin: {md(tidy(origin))}"] if origin else ()),
                *(f"  - {md(x)}" for x in rest),
                *([f"  - suppressed, not counted in the exit status: {md(tidy(sup))}"] if sup else ()),
            ]
        lines.append("")
    if a.not_analysed:
        lines += [f"## not analysed ({len(a.not_analysed)})", "",
                  *(f"- {md(k)}: {md(tidy(clip(why)))}" for k, why in sorted(set(a.not_analysed)))]
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text("\n".join(lines) + "\n")

def _out(argv) -> str:
    try:
        return subprocess.run(argv, capture_output=True, text=True, timeout=30).stdout.strip()
    except (OSError, subprocess.SubprocessError):
        return ""

def gpu_model() -> str | None:
    m = re.search(r'"model" = "([^"]+)"', _out(["ioreg", "-rc", "AGXAccelerator", "-d1"]))
    return m.group(1) if m else None

def airlean_commit() -> str | None:
    from ..paths import REPO
    if not (REPO / ".git").exists():
        return None
    commit = _out(["git", "-C", str(REPO), "rev-parse", "--short=12", "HEAD"])
    st = _out(["git", "-C", str(REPO), "status", "--porcelain", "--untracked-files=no"]) if commit else ""
    return (commit + ("+dirty" if st else "")) or None

def xcode_version() -> str | None:
    import plistlib
    try:
        dev = _out(["xcode-select", "-p"])
        p = Path(dev).parent / "version.plist"
        return plistlib.loads(p.read_bytes()).get("CFBundleShortVersionString") if dev else None
    except (OSError, ValueError, AttributeError):
        return None

@functools.cache
def host_environment() -> dict:
    from ..air.compile import toolchain_version
    try:
        metal = toolchain_version()
    except Exception:  # noqa: BLE001
        metal = None
    return {"python": platform.python_version(), "macos": platform.mac_ver()[0] or None,
            "macos_build": _out(["sysctl", "-n", "kern.osversion"]) or None, "machine": platform.machine(),
            "gpu": gpu_model(), "metal_compiler": metal, "xcode": xcode_version(), "airlean_commit": airlean_commit()}

def recorded_environment(rec) -> list:
    from airlean.record.reader import iter_meta
    out = []
    for m in iter_meta(rec, []) if rec else ():
        e = m.get("env") if m.get("phase") == "start" else None
        if isinstance(e, dict) and (rec_e := {k: e.get(k) for k in ENV_KEYS}) not in out:
            out.append(rec_e)
    return out

def ran_in(rec) -> list:
    return [f"program ran in {e['executable']}" + (f" (Python {e['python']})" if e["python"] else "")
            for e in recorded_environment(rec)]

def environment(ds, rec=None) -> dict:
    libs = {library_version(p) for p in {d.library_path for d in ds if d.library_path}}
    return {**host_environment(), "libraries": sorted(libs - {None}), "recorded": recorded_environment(rec)}

def environment_lines(env: dict) -> list:
    out = [f"AIRLean {version()}" + (f" ({env['airlean_commit']})" if env.get("airlean_commit") else ""),
           f"analysed with Python {env['python']} on macOS {env['macos']} ({env['macos_build']}), "
           f"{env['gpu']}; Metal compiler: {env['metal_compiler']}; Xcode {env['xcode']}"]
    out += ([f"libraries: {', '.join(env['libraries'])}"] if env["libraries"] else [])
    return out + [f"recorded: {e['executable']} (Python {e['python']}) on macOS {e['macos']} ({e['macos_build']}), "
                  f"{e['gpu']} ({e['gpu_family']}), Metal {e['metal']}" for e in env["recorded"]]

def findings_document(res, env: dict, code: int, run: dict | None = None) -> dict:
    group = {id(f): i for i, g in enumerate(group_findings(res.findings), 1) for f in g}
    return _tidy_all({
        "schema": "airlean-findings", "schema_version": 1, "airlean_version": version(), **(run or {}),
        "kernels": [{"kernel": k, "code": c} for k, c in res.kernels],
        "skipped": [{"kernel": k, "code": c, "launches": n} for (k, c), n in sorted(res.skipped.items(), key=str)],
        "environment": env, "cwd": os.getcwd(), "exit_code": code, "docs": DOCS, "notes": res.status.notes(),
        "stats": dict(sorted(res.stats.items())), "coverage": res.coverage.to_dict(),
        "findings": [dict(f.to_dict(), group=group[id(f)], fingerprint=finding_fingerprint(f),
                          **({"cwe": output.KIND_CWE[f.kind][0], "security_severity": output.KIND_CWE[f.kind][1]}
                             if f.kind in output.KIND_CWE else {})) for f in res.findings],
        "not_analysed": [{"kernel": k, "reason": _clip_raw(why)} for k, why in sorted(set(res.not_analysed))],
        **({"portability": list(res.portability)} if getattr(res, "portability", None) else {}),
    })

class Progress:
    def __init__(self, budget: float | None = None):
        self.tty = sys.stderr.isatty() and not os.environ.get("NO_COLOR")
        self.t0, self.budget, self.last = time.monotonic(), budget, {}

    def _suffix(self, took: float) -> str:
        return (f"{took:.0f} s so far" if self.budget is None
                else f"{took:.0f} s / {self.budget:g} s budget ({max(0.0, self.budget - took):.0f} s left)")

    def stage(self, name: str, done: int, total: int, unit: str = "steps") -> None:
        if total <= 0:
            return
        now, prev = time.monotonic(), self.last.get(name)
        every = getattr(sys.modules.get("airlean.cli"), "PROGRESS_EVERY", PROGRESS_EVERY)
        if prev is not None and done < total and now - prev < (0.5 if self.tty else every):
            return
        self.last[name], took = now, now - self.t0
        line = (f"{name}: {total} {unit} in {took:.0f} s" if done >= total
                else f"{name}: {done} of {total} {unit}, {self._suffix(took)}")
        print(f"\r{line}\x1b[K" if self.tty else line, end="\n" if done >= total or not self.tty else "",
              file=sys.stderr, flush=True)

    def __call__(self, i, n, _report=None) -> None:
        self.stage("interpreter", i + 1, n, "distinct launches")
