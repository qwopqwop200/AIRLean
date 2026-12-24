"""Outputs made from the findings document (docs/schema/findings-v1.json): SARIF 2.1.0,
JUnit XML, GitHub workflow annotations, suppression TOML, Markdown, HTML, and Xcode
Issue Navigator diagnostics. Delegates core rendering to compiled Lean 4 (`airlean-bin reportcmd`)."""
from __future__ import annotations

import hashlib
import json
import os
import posixpath
import re
import subprocess
from pathlib import Path
from typing import Any

from airlean.dispatch import CONFIRMED, DEFINITE, SUSPECT
from airlean.engine.findings import ADVICE
from airlean.lean import corecmd

FORMATS = ("sarif", "junit", "github", "suppress", "markdown", "html", "xcode")
BUGS = (CONFIRMED, DEFINITE)
ANNOTATIONS = 10
BASELINE_SUPPRESSED_PREFIX = "also in the baseline "

_FILE_LINE = re.compile(r"(?P<path>[^~/\s][^:\s]*):(?P<line>\d+)")
_ABS_FILE_LINE = re.compile(r"(?P<path>/[^:\s]+):(?P<line>\d+)")
_XCODE_LOC = re.compile(r"^(?P<path>[^:\r\n]+):(?P<line>\d+)(?::(?P<col>\d+))?$")
_SURROGATE = re.compile(r"[\ud800-\udfff]")
_ATTACHED = re.compile(r",\s*![\w.]+\s+!\d+")
_LOCAL = re.compile(r'%(?:"[^"]*"|[\w.$-]+)')
_NUMBERED = re.compile(r"[!#]\d+")

#: Static per-kind CWE and SARIF `security-severity` (0.0-10.0). Never changes finding tiers.
KIND_CWE: dict[str, tuple[str, str]] = {
    "oob-write": ("CWE-787", "8.8"), "oob-read": ("CWE-125", "7.5"),
    "oob-tensor": ("CWE-125", "6.5"), "oob-annotated": ("CWE-125", "6.5"),
    "use-after-free": ("CWE-416", "8.8"), "stack-overflow": ("CWE-121", "7.8"),
    "race": ("CWE-362", "7.0"), "dispatch-race": ("CWE-362", "7.0"),
    "host-race": ("CWE-362", "7.0"), "api-concurrent-use": ("CWE-362", "6.5"),
    "uninit-read": ("CWE-908", "5.5"), "unwritten-read": ("CWE-908", "5.5"),
    "undef-use": ("CWE-908", "5.5"), "int-overflow": ("CWE-190", "6.5"),
    "div-by-zero": ("CWE-369", "5.3"), "misaligned": ("CWE-704", "4.0"),
    "infinite-loop": ("CWE-835", "5.3"), "nonterminating": ("CWE-835", "5.3"),
    "occupancy-hang": ("CWE-833", "5.3"), "barrier-divergence": ("CWE-833", "5.3"),
}


def fingerprint(kind: str, kernel: str, src: str, line: int, anchor: str = "") -> str:
    """Finding identity for SARIF, suppressions, and baselines."""
    m = _FILE_LINE.fullmatch(src or "") or re.fullmatch(r"(?P<path>/\S*|~\S*):(?P<line>\d+)", src or "")
    place = (f"{os.path.basename(m['path'])}:{m['line']}" if m else src or
             (f"AIR {anchor}" if anchor else f"AIR line {line}"))
    return hashlib.sha256(f"{kind}\0{kernel}\0{place}".encode()).hexdigest()[:16]


def finding_fingerprint(f) -> str:
    return fingerprint(f.kind, f.kernel, f.src, f.line, (f.details or {}).get("air_anchor", ""))


def _fp(f: dict) -> str:
    return f.get("fingerprint") or fingerprint(
        f["kind"], f["kernel"], f.get("src", ""), f.get("line", 0), (f.get("details") or {}).get("air_anchor", "")
    )


def _normal(insn: str) -> str:
    return " ".join(_NUMBERED.sub("!", _LOCAL.sub("%", _ATTACHED.sub("", insn.split(";", 1)[0]))).split())


def air_anchor(text: str, line: int) -> str:
    """Compiler-renumbering-resistant AIR instruction anchor at 1-based `line` of `text`."""
    lines = text.splitlines()
    if not 0 < line <= len(lines) or not lines[line - 1].startswith((" ", "\t")):
        return ""
    start = next((i for i in range(line - 1, -1, -1) if lines[i].startswith("define ")), None)
    m = re.search(r'@("[^"]+"|[\w.$-]+)\(', lines[start]) if start is not None else None
    if m is None:
        return ""
    want = _normal(lines[line - 1])
    same = sum(_normal(x) == want for x in lines[start + 1:line - 1] if x.startswith((" ", "\t")))
    return f"@{m[1]}: {want} #{same}"


def _suppressed(f: dict):
    return (f.get("details") or {}).get("suppressed")


def groups(doc: dict) -> list:
    """Findings grouped by `(group, bool(suppressed))` in document order."""
    out: dict = {}
    for i, f in enumerate(doc["findings"]):
        out.setdefault((f.get("group", -i), bool(_suppressed(f))), []).append(f)
    return list(out.values())


def _title(f: dict) -> str:
    owner = (f.get("details") or {}).get("owner")
    return f"[{f['tier'].upper()}] {f['kind']} in {f['kernel']}" + (f" [{owner}]" if owner else "")


def _where(f: dict) -> str:
    return f["src"] or (f"AIR line {f['line']}" if f.get("line") else "")


def _clean_utf8(obj: Any) -> Any:
    """Replace lone surrogates with U+FFFD so JSON-RPC payloads serialize as valid UTF-8."""
    if isinstance(obj, str):
        return _SURROGATE.sub("\ufffd", obj)
    if isinstance(obj, list):
        return [_clean_utf8(x) for x in obj]
    if isinstance(obj, dict):
        return {_clean_utf8(k): _clean_utf8(v) for k, v in obj.items()}
    return obj


# --------------------------------------------------------------------------- SARIF

def _sarif_uri(path: str, cwd: str | None = None) -> str | None:
    if not path or path.startswith("~"):
        return None
    p = path.replace("\\", "/")
    if os.path.isabs(p):
        base = os.path.realpath(os.path.expanduser(cwd) if cwd else os.getcwd())
        try:
            rel = os.path.relpath(os.path.realpath(p), base).replace("\\", "/")
        except ValueError:
            return None
        if rel == ".." or rel.startswith("../") or os.path.isabs(rel):
            return None
        p = rel
    norm = posixpath.normpath(p).removeprefix("./")
    while norm.startswith("./"):
        norm = norm[2:]
    return None if (not norm or norm in (".", "..") or norm.startswith(("../", "/"))) else norm


def _sarif_phys(src: str, cwd: str | None = None) -> dict | None:
    m = (_FILE_LINE.fullmatch(src) or _ABS_FILE_LINE.fullmatch(src)) if src else None
    if not m or int(m["line"]) < 1 or not (uri := _sarif_uri(m["path"], cwd=cwd)):
        return None
    return {"artifactLocation": {"uri": uri}, "region": {"startLine": int(m["line"])}}


def _sarif_loc(kernel: str, src: str = "", message: str = "", cwd: str | None = None) -> dict:
    loc: dict = {}
    if (phys := _sarif_phys(src, cwd=cwd)) is not None:
        loc["physicalLocation"] = phys
    if kernel:
        loc["logicalLocations"] = [{"name": kernel, "kind": "function"}]
    if message:
        loc["message"] = {"text": message}
    return loc


def _sarif_related_and_flows(f: dict, cwd: str | None = None) -> tuple[list[dict], list[dict]]:
    det, kind, kern = f.get("details") or {}, f.get("kind", ""), f.get("kernel", "")
    src, line, addr = f.get("src") or "", f.get("line") or 0, f.get("address") or ""
    related: list[dict] = []
    flows: list[dict] = []

    def add_rel(k: str, text: str, rsrc: str = "") -> None:
        entry = _sarif_loc(k, src=rsrc, message=text, cwd=cwd)
        entry["id"] = len(related) + 1
        related.append(entry)

    def add_flow(title: str, locs: list[tuple[str, str, str]]) -> None:
        flows.append({
            "message": {"text": title},
            "threadFlows": [{"locations": [
                {"location": _sarif_loc(k, src=s, message=t, cwd=cwd), "nestingLevel": 0} for k, t, s in locs
            ]}],
        })

    if kind in ("race", "texture-race") and (det.get("other_line") or det.get("other_src")):
        osrc = det.get("other_src") or ""
        ow, hw = osrc or f"AIR line {det.get('other_line')}", _where(f) or (f"AIR line {line}" if line else kern)
        off = f" at {addr}" if addr else (f" (word offset {det['word_offset']})" if det.get("word_offset") is not None else "")
        add_rel(kern, f"conflicting access at {ow}{off}", osrc)
        add_flow(f"Conflicting accesses in {kern}{off}",
                 [(kern, f"First access at {hw}{off}", src), (kern, f"Conflicting access at {ow}{off}", osrc)])
    elif kind == "dispatch-race" and ("kernel_a" in det or "seq_a" in det):
        ka, kb = str(det.get("kernel_a") or det.get("op_a") or kern), str(det.get("kernel_b") or det.get("op_b") or kern)
        buf, rel_k = det.get("buffer") or addr or "buffer", det.get("relation") or "unordered"
        conf = det.get("conflict") or "/".join(det.get("directions") or ()) or "conflict"
        t1 = f"First operation {det.get('op_a', 'dispatch')} {ka} (seq {det.get('seq_a')}) accesses {buf}"
        t2 = f"Unordered operation {det.get('op_b', 'dispatch')} {kb} (seq {det.get('seq_b')}) conflicts ({conf}, {rel_k}) on {buf}"
        sa, sb = det.get("src_a") or "", det.get("src_b") or ""
        add_rel(ka, t1, sa)
        add_rel(kb, t2, sb)
        add_flow(f"Inter-dispatch {conf} hazard on {buf} ({rel_k})", [(ka, t1, sa), (kb, t2, sb)])
    elif kind == "host-race" and ("cpu" in det or "gpu" in det):
        buf = (det.get("buffer") or addr or "buffer") + (f"+{det['offset']}" if det.get("offset") is not None else "")
        t_gpu = f"GPU {det.get('gpu', 'access')} in {kern} (cb {det.get('cb')}, seq {det.get('seq')}) on {buf}"
        t_cpu = f"Concurrent host {det.get('cpu', 'access')} on thread {det.get('tid')} while cb status={det.get('status')} on {buf}"
        add_rel("<host>", t_cpu)
        add_flow(f"Host/GPU race on {buf}", [(kern, t_gpu, src), ("<host>", t_cpu, "")])
    elif kind == "use-after-free" and "buffer" in det and "cb" in det:
        buf, cb = det["buffer"], det["cb"]
        t_rel = f"Buffer {buf} {det.get('how') or 'released'} while command buffer {cb} had status {det.get('status')}"
        add_rel(kern, t_rel)
        add_flow(f"Use-after-free of buffer {buf} in command buffer {cb}",
                 [("<api>", t_rel, ""), (kern, f"Command buffer {cb} accesses {buf} in {kern}", src)])
    elif kind == "api-concurrent-use" and det.get("other_sel"):
        tids = det.get("tids") or ["?", "?"]
        t1 = f"Thread {tids[0]} inside {det.get('sel')} on encoder {det.get('enc')}"
        t2 = f"Thread {tids[1]} concurrently inside {det.get('other_sel')} on encoder {det.get('enc')}"
        add_rel(kern, t2)
        add_flow(f"Concurrent encoder use on encoder {det.get('enc')}", [(kern, t1, ""), (kern, t2, "")])
    elif kind == "float-cas-compare" and det.get("cas_line"):
        csrc = det.get("cas_src") or ""
        cw = csrc or f"AIR line {det['cas_line']}"
        add_rel(kern, f"Float CAS at {cw}", csrc)
        add_flow(f"Float CAS result compared for equality in {kern}",
                 [(kern, f"Float CAS at {cw}", csrc),
                  (kern, f"Equality check at {_where(f) or f'AIR line {line}'}", src)])

    lineage = det.get("lineage") or det.get("births")
    if isinstance(lineage, list) and lineage:
        locs = []
        for idx, item in enumerate(lineage):
            if isinstance(item, dict):
                sk, ssrc = str(item.get("kernel") or kern), str(item.get("src") or "")
                msg = str(item.get("message") or item.get("op") or item.get("role") or f"step {idx + 1}")
                if item.get("line") and not ssrc:
                    msg = f"{msg} (AIR line {item['line']})"
                add_rel(sk, msg, ssrc)
                locs.append((sk, msg, ssrc))
            elif isinstance(item, str):
                add_rel(kern, item)
                locs.append((kern, item, ""))
        if locs:
            add_flow(f"NaN/numeric lineage for {kind} in {kern}", locs)
    elif not flows and (det.get("origin_kernel") or det.get("origin_seq") is not None):
        ok, osrc = str(det.get("origin_kernel") or kern), str(det.get("origin_src") or "")
        to = f"NaN/Inf origin in {ok}" + (f" (seq {det['origin_seq']})" if det.get("origin_seq") is not None else "")
        th = f"Observed in {kern}" + (f" at {_where(f)}" if _where(f) else "")
        add_rel(ok, to, osrc)
        add_flow(f"NaN/Inf propagation from {ok} to {kern}", [(ok, to, osrc), (kern, th, src)])
    return related, flows


def _sarif_coverage_summary(cov: dict) -> str:
    parts = [f"Coverage: every threadgroup analysed with exact inputs in {cov.get('full', 0)} of {cov.get('launches', 0)} launches"]
    if cov.get("gpu_validation"):
        parts.append(f"GPU validation: {cov['gpu_validation']}")
    for key, lbl in (("not_analysed", "not analysed"), ("replay_failed", "replay failed"),
                     ("lean_cannot_check", "lean cannot check"), ("gaps", "gaps")):
        v = cov.get(key)
        if isinstance(v, dict):
            items = [(k, n) for k, n in sorted(v.items()) if key != "lean_cannot_check" or n]
            if items:
                parts.append(f"{lbl} ({', '.join(f'{k}: {n}' for k, n in items)})")
        elif isinstance(v, int) and not isinstance(v, bool) and v > 0:
            parts.append(f"{lbl}: {v}")
    if isinstance(cov.get("recording"), list) and cov["recording"]:
        parts.append(f"recording gaps: {len(cov['recording'])}")
    for key, lbl in (("generated_inputs", "generated inputs"), ("represented", "represented by dedup")):
        if isinstance(v := cov.get(key), int) and not isinstance(v, bool) and v > 0:
            parts.append(f"{lbl}: {v}")
    if cov.get("crashed"):
        parts.append("recorded process crashed")
    return "; ".join(parts)


def sarif(doc: dict) -> dict:
    """SARIF 2.1.0 output delegated to Lean `reportcmd render_sarif`, enriched with codeFlows."""
    cwd = os.path.realpath(os.path.expanduser(str(doc["cwd"])) if doc.get("cwd") else os.getcwd())
    prep_findings = []
    for f in doc.get("findings") or ():
        fc = dict(f)
        src = fc.get("src") or ""
        if m := _ABS_FILE_LINE.fullmatch(src):
            fc["src"] = f"{os.path.realpath(m['path'])}:{m['line']}"
        prep_findings.append(fc)
    lean_doc = _clean_utf8({**doc, "cwd": cwd, "findings": prep_findings})
    log = corecmd.ask("reportcmd", "render_sarif", doc=lean_doc)["sarif"]
    run = log["runs"][0]
    for rule in run["tool"]["driver"]["rules"]:
        if adv := ADVICE.get(rule["id"]):
            rule["help"]["text"] = adv
    for f, r in zip(doc.get("findings") or (), run["results"]):
        rel, flows = _sarif_related_and_flows(f, cwd=cwd)
        if rel:
            r["relatedLocations"] = rel
        if flows:
            r["codeFlows"] = flows
    if isinstance(cov := doc.get("coverage"), dict):
        for n in run["invocations"][0]["toolExecutionNotifications"]:
            if n.get("descriptor", {}).get("id") == "airlean/coverage":
                n["message"]["text"] = _sarif_coverage_summary(cov)
    return log


# --------------------------------------------------------------------------- JUnit, GitHub, Suppress, Xcode

def junit(doc: dict) -> str:
    """JUnit XML delegated to Lean `reportcmd render_junit`."""
    return corecmd.ask("reportcmd", "render_junit", doc=_clean_utf8(doc))["output"]


def github(doc: dict) -> str:
    """GitHub Actions workflow commands delegated to Lean `reportcmd render_github`."""
    return corecmd.ask("reportcmd", "render_github", doc=_clean_utf8(doc))["output"]


def summary(doc: dict) -> str:
    """Markdown for $GITHUB_STEP_SUMMARY: the counts, every group of findings, the coverage."""
    gs = groups(doc)
    cnt = {t: sum(1 for g in gs if g[0]["tier"] == t and not _suppressed(g[0])) for t in (*BUGS, SUSPECT)}
    sup = sum(1 for g in gs if _suppressed(g[0]))
    c = doc["coverage"]
    out = [
        f"### AIRLean {doc['airlean_version']}: exit {doc['exit_code']}", "",
        f"{cnt[CONFIRMED]} CONFIRMED, {cnt[DEFINITE]} DEFINITE, {cnt[SUSPECT]} SUSPECT groups of "
        f"findings; {sup} suppressed. Coverage: every threadgroup analysed with exact inputs in "
        f"{c['full']} of {c['launches']} launches"
        + (f"; GPU validation: {c['gpu_validation']}." if c["gpu_validation"] else "."), "",
        *[f"- {n}" for n in doc["notes"]],
    ]
    if gs:
        out += ["", "| Tier | Finding | Where | Count |", "|---|---|---|---|"]
        for g in gs:
            f = g[0]
            tier = f["tier"].upper() + (f" (suppressed: {_suppressed(f)})" if _suppressed(f) else "")
            cells = (tier, f"{f['kind']} in `{f['kernel']}`", _where(f), str(len(g)))
            out.append("| " + " | ".join(x.replace("|", "\\|").replace("\r", " ").replace("\n", " ") for x in cells) + " |")
    return "\n".join(out) + "\n"


def suppress_rules(doc: dict) -> str:
    """Draft `[[suppress]]` TOML stanzas delegated to Lean `reportcmd render_suppress_toml`."""
    return corecmd.ask("reportcmd", "render_suppress_toml", doc=_clean_utf8(doc))["output"]


def _xcode_thread(t) -> str:
    try:
        tg, tid = (tuple(x) for x in t)
        return f"tg({','.join(str(x) for x in tg)}) tid({','.join(str(x) for x in tid)})"
    except (TypeError, ValueError, IndexError):
        return ""


def xcode(doc: dict, *, cwd: str | Path | None = None) -> str:
    """Xcode Issue Navigator diagnostics delegated to Lean `reportcmd render_xcode`."""
    raw_base = str(cwd) if cwd is not None else (str(doc["cwd"]) if doc.get("cwd") else os.getcwd())
    if "\r" in raw_base or "\n" in raw_base:
        raw_base = os.getcwd()
    base = " ".join(os.path.abspath(os.path.expanduser(raw_base)).split())
    prep = []
    for f in doc.get("findings") or ():
        fc = dict(f)
        det = f.get("details") or {}
        src = str(f.get("src") or "").strip()
        if (m := _XCODE_LOC.fullmatch(src)) and m["path"].startswith("~"):
            fc["src"] = f"{os.path.expanduser(m['path'])}:{m['line']}" + (f":{m['col']}" if m["col"] else "")
        elif not m:
            raw_file = str(f.get("file") or det.get("file") or "").strip()
            py_at = str((det.get("python") or {}).get("at") or "").strip() if isinstance(det.get("python"), dict) else ""
            if raw_file and not raw_file.startswith("<") and "\r" not in raw_file and "\n" not in raw_file:
                ln = f.get("line") if f.get("file") else det.get("line")
                col = f.get("col") or det.get("col") or det.get("column")
                fc["src"] = f"{os.path.expanduser(raw_file)}:{int(ln or 1)}:{int(col or 1)}"
            elif (pm := _XCODE_LOC.fullmatch(py_at)) and pm["path"].strip() and not pm["path"].strip().startswith("<"):
                fc["src"] = f"{os.path.expanduser(pm['path'].strip())}:{pm['line']}" + (f":{pm['col']}" if pm["col"] else "")
        th = _xcode_thread(f["thread"]) if f.get("thread") else ""
        if th and f.get("other_thread") and (oth := _xcode_thread(f["other_thread"])):
            th = f"{th} vs {oth}"
        addr = " ".join(str(f.get("address") or "").split())
        msg = " ".join(str(f.get("message") or "").split())
        ctx = [p for p in (th, addr if addr and addr not in msg else "") if p]
        if ctx:
            fc["address"] = ", ".join(ctx)
        prep.append(fc)
    return corecmd.ask("reportcmd", "render_xcode", doc=_clean_utf8({**doc, "findings": prep}), cwd=base)["output"]


def render(fmt: str, doc: dict, *, diagnostics=None, perf=None, cwd: str | Path | None = None) -> str:
    if fmt == "sarif":
        return json.dumps(sarif(doc), indent=1) + "\n"
    if fmt == "suppress":
        return suppress_rules(doc)
    if fmt == "markdown":
        from airlean.report.html import markdown_report
        return markdown_report(doc, diagnostics=diagnostics, perf=perf)
    if fmt == "html":
        from airlean.report.html import html_report
        return html_report(doc, diagnostics=diagnostics, perf=perf)
    if fmt == "xcode":
        return xcode(doc, cwd=cwd)
    return junit(doc) if fmt == "junit" else github(doc)


# --------------------------------------------------------------------------- baselines

def repo_state(folder: str = ".") -> dict | None:
    """{"commit", "dirty"} of the git repository `folder` is in; None outside one."""
    def git(*args) -> str:
        try:
            return subprocess.run(["git", "-C", folder, *args], capture_output=True, text=True, timeout=30).stdout.strip()
        except (OSError, subprocess.SubprocessError):
            return ""
    if not (commit := git("rev-parse", "--verify", "--quiet", "HEAD")):
        return None
    return {"commit": commit, "dirty": bool(git("status", "--porcelain", "--untracked-files=no"))}


def baseline(ref: str, command=None) -> tuple:
    """(path, document) of a baseline findings document or git ref."""
    from airlean.errors import UsageError
    from airlean.paths import results

    def read(p: Path):
        try:
            doc = json.loads(p.read_text())
        except (OSError, ValueError):
            return None
        return doc if isinstance(doc, dict) and (doc.get("schema"), doc.get("schema_version")) == ("airlean-findings", 1) else None

    if Path(ref).is_file():
        if (doc := read(Path(ref))) is None:
            raise UsageError(f"{ref}: not a findings document of schema version 1")
        return ref, doc
    try:
        commit = subprocess.run(["git", "rev-parse", "--verify", "--quiet", f"{ref}^{{commit}}"],
                                capture_output=True, text=True, timeout=30).stdout.strip()
    except (OSError, subprocess.SubprocessError):
        commit = ""
    if not commit:
        raise UsageError(f"{ref}: neither a findings document nor a git commit of the current folder")
    cwd = os.getcwd()
    saved = sorted(results("check").glob("*.json"), key=lambda p: p.stat().st_mtime, reverse=True) if results("check").is_dir() else []
    for p in saved:
        if (doc := read(p)) and doc.get("repo") == {"commit": commit, "dirty": False} \
                and os.path.expanduser(doc.get("cwd", "")) == cwd \
                and (command is None or doc.get("command") == command):
            return str(p), doc
    raise UsageError(f"{ref}: no findings document of `check` at commit {commit[:12]} in this folder "
                     "(run `check` there first, without uncommitted changes, or give the document's path)")


def unchanged_code(doc: dict, where: str) -> frozenset:
    """The (kernel, code hash) of the launches the baseline document selected (--changed-since)."""
    from airlean.errors import UsageError
    if "kernels" not in doc:
        raise UsageError(f"{where}: the document has no list of kernels (written by an older AIRLean)")
    return frozenset((k["kernel"], k["code"]) for k in doc["kernels"] if k.get("code"))


def mark_baseline(findings: list, doc: dict, where: str) -> list:
    """Mark findings already in the baseline document at the same or stronger tier as suppressed."""
    from airlean.dispatch import tier_rank
    best: dict = {}
    for f in doc.get("findings", []):
        best[_fp(f)] = min(best.get(_fp(f), 9), tier_rank(f["tier"]))
    marked = []
    for f in findings:
        if tier_rank(f.tier) >= best.get(finding_fingerprint(f), 9) and not (f.details or {}).get("suppressed"):
            f.details = {**(f.details or {}), "suppressed": f"{BASELINE_SUPPRESSED_PREFIX}{where}"}
            marked.append(f)
    return marked
