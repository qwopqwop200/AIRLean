"""Machine-readable outputs made from the findings document (docs/schema/findings-v1.json):
SARIF 2.1.0, JUnit XML and GitHub workflow annotations (docs/usage.md#output-formats). Pure
functions of the document: `airlean check --format` and `airlean report` share them."""
from __future__ import annotations

import hashlib
import os
import re

from .dispatch import CONFIRMED, DEFINITE, SUSPECT
from .findings import ADVICE, REPO_URL

FORMATS = ("sarif", "junit", "github", "suppress", "markdown", "html")
BUGS = (CONFIRMED, DEFINITE)
ANNOTATIONS = 10        # GitHub shows at most 10 error annotations per step
_FILE_LINE = re.compile(r"(?P<path>[^~/\s][^:\s]*):(?P<line>\d+)")     # a relative "path:line"

#: Static per-kind CWE and SARIF `security-severity` (0.0-10.0). Never changes finding tiers.
KIND_CWE: dict[str, tuple[str, str]] = {
    "oob-write": ("CWE-787", "8.8"),
    "oob-read": ("CWE-125", "7.5"),
    "oob-tensor": ("CWE-125", "6.5"),
    "oob-annotated": ("CWE-125", "6.5"),
    "use-after-free": ("CWE-416", "8.8"),
    "stack-overflow": ("CWE-121", "7.8"),
    "race": ("CWE-362", "7.0"),
    "dispatch-race": ("CWE-362", "7.0"),
    "host-race": ("CWE-362", "7.0"),
    "api-concurrent-use": ("CWE-362", "6.5"),
    "uninit-read": ("CWE-908", "5.5"),
    "unwritten-read": ("CWE-908", "5.5"),
    "undef-use": ("CWE-908", "5.5"),
    "int-overflow": ("CWE-190", "6.5"),
    "div-by-zero": ("CWE-369", "5.3"),
    "misaligned": ("CWE-704", "4.0"),
    "infinite-loop": ("CWE-835", "5.3"),
    "nonterminating": ("CWE-835", "5.3"),
    "occupancy-hang": ("CWE-833", "5.3"),
    "barrier-divergence": ("CWE-833", "5.3"),
}


def fingerprint(kind: str, kernel: str, src: str, line: int, anchor: str = "") -> str:
    """A finding's identity for SARIF, the suppression file and baselines (docs/usage.md#fingerprints):
    kind, kernel and place. The place is the source file's name and line (`src`), else the
    AIR instruction without what changes between compiler versions (`anchor`, air_anchor),
    else the AIR line (the same toolchain only)."""
    m = _FILE_LINE.fullmatch(src or "") or re.fullmatch(r"(?P<path>/\S*|~\S*):(?P<line>\d+)", src or "")
    place = (f"{os.path.basename(m['path'])}:{m['line']}" if m else src or
             (f"AIR {anchor}" if anchor else f"AIR line {line}"))
    return hashlib.sha256(f"{kind}\0{kernel}\0{place}".encode()).hexdigest()[:16]


def finding_fingerprint(f) -> str:
    """fingerprint() of a Finding."""
    return fingerprint(f.kind, f.kernel, f.src, f.line, (f.details or {}).get("air_anchor", ""))


def _fp(f: dict) -> str:
    return f.get("fingerprint") or fingerprint(f["kind"], f["kernel"], f.get("src", ""), f.get("line", 0),
                                               (f.get("details") or {}).get("air_anchor", ""))


_ATTACHED = re.compile(r",\s*![\w.]+\s+!\d+")     # ", !dbg !12", ", !tbaa !7"
_LOCAL = re.compile(r'%(?:"[^"]*"|[\w.$-]+)')      # value, label and type names
_NUMBERED = re.compile(r"[!#]\d+")                 # metadata and attribute group numbers


def _normal(insn: str) -> str:
    s = _ATTACHED.sub("", insn.split(";", 1)[0])
    return " ".join(_NUMBERED.sub("!", _LOCAL.sub("%", s)).split())


def air_anchor(text: str, line: int) -> str:
    """The AIR instruction at 1-based `line` of `text` (a .ll file) in a form that does not
    depend on what a compiler version renumbers or renames: its function's name, the
    instruction without value names, metadata and attribute numbers, and how many identical
    instructions come before it in the function. "" when the line holds no instruction."""
    lines = text.splitlines()
    if not 0 < line <= len(lines) or not lines[line - 1].startswith((" ", "\t")):
        return ""
    start = next((i for i in range(line - 1, -1, -1) if lines[i].startswith("define ")), None)
    m = re.search(r"@(\"[^\"]+\"|[\w.$-]+)\(", lines[start]) if start is not None else None
    if m is None:
        return ""
    want = _normal(lines[line - 1])
    same = sum(_normal(x) == want for x in lines[start + 1:line - 1] if x.startswith((" ", "\t")))
    return f"@{m[1]}: {want} #{same}"


def _suppressed(f: dict):
    return (f.get("details") or {}).get("suppressed")


def groups(doc: dict) -> list:
    """The findings of the document in groups of one root cause (their `group` number), a
    group's suppressed findings apart from its others; in document order."""
    out: dict = {}
    for i, f in enumerate(doc["findings"]):
        out.setdefault((f.get("group", -i), bool(_suppressed(f))), []).append(f)
    return list(out.values())


def _title(f: dict) -> str:
    owner = (f.get("details") or {}).get("owner")
    return f"[{f['tier'].upper()}] {f['kind']} in {f['kernel']}" + (f" [{owner}]" if owner else "")


def _where(f: dict) -> str:
    return f["src"] or (f"AIR line {f['line']}" if f.get("line") else "")


# --------------------------------------------------------------------------- SARIF

def sarif(doc: dict) -> dict:
    """SARIF 2.1.0: one result per finding. CONFIRMED and DEFINITE are errors, SUSPECT notes;
    a suppressed finding carries its reason as an external suppression. A finding whose source
    is a file under the current folder has a physical location, any other a logical one (the
    kernel)."""
    kinds = sorted({f["kind"] for f in doc["findings"]})
    results = []
    for f in doc["findings"]:
        m = _FILE_LINE.fullmatch(f.get("src") or "")
        loc = ({"physicalLocation": {"artifactLocation": {"uri": m["path"]},
                                     "region": {"startLine": int(m["line"])}}} if m else {})
        loc["logicalLocations"] = [{"name": f["kernel"], "kind": "function"}]
        det = f.get("details") or {}
        props = {"tier": f["tier"], "kernel": f["kernel"], "group": f.get("group"),
                 "owner": det.get("owner"), "air_line": f.get("line")}
        if info := KIND_CWE.get(f["kind"]):
            props["cwe"], props["security-severity"] = info
        if "primitive" in det:
            props["primitive"] = det["primitive"]
        if "input_controllable" in det:
            props["input-controllable"] = bool(det["input_controllable"])
            if det["input_controllable"]:
                props["tags"] = ["input-controllable"]
        r = {"ruleId": f["kind"], "ruleIndex": kinds.index(f["kind"]),
             "level": "error" if f["tier"] in BUGS else "note",
             "message": {"text": f"{_title(f)}{' at ' + _where(f) if _where(f) else ''}: {f['message']}"},
             "locations": [loc],
             "partialFingerprints": {"airlean/v2": _fp(f)},
             "properties": props}
        if _suppressed(f):
            r["suppressions"] = [{"kind": "external", "justification": _suppressed(f)}]
        results.append(r)
    rules = []
    for k in kinds:
        help_text = ADVICE.get(k) or f"See {REPO_URL}/blob/main/docs/findings.md for {k}."
        rule = {"id": k, "name": k, "helpUri": f"{REPO_URL}/blob/main/docs/findings.md",
                "shortDescription": {"text": f"{k} (docs/findings.md)"},
                "help": {"text": help_text}}
        if info := KIND_CWE.get(k):
            cwe, sev = info
            rule["properties"] = {"cwe": cwe, "security-severity": sev,
                                  "tags": ["security", f"external/cwe/{cwe.lower()}"]}
        rules.append(rule)
    code = doc["exit_code"]
    return {"$schema": "https://json.schemastore.org/sarif-2.1.0.json", "version": "2.1.0",
            "runs": [{"tool": {"driver": {
                "name": "AIRLean", "version": doc["airlean_version"], "informationUri": REPO_URL,
                "rules": rules}},
                "invocations": [{"executionSuccessful": code in (0, 1), "exitCode": code,
                                 "toolExecutionNotifications": [{"level": "error", "message": {"text": n}}
                                                                for n in doc["notes"]]}],
                "results": results}]}


# --------------------------------------------------------------------------- JUnit

_NOT_XML = re.compile("[^\t\n\r\x20-\ud7ff\ue000-\ufffd\U00010000-\U0010ffff]")


def _attr(s: str) -> str:
    """`s` as a quoted XML attribute value; a character XML 1.0 cannot hold (a control
    character in a kernel name or message) becomes U+FFFD."""
    s = _NOT_XML.sub("\ufffd", s)
    for c, e in (("&", "&amp;"), ("<", "&lt;"), (">", "&gt;"), ('"', "&quot;"),
                 ("\n", "&#10;"), ("\r", "&#13;"), ("\t", "&#9;")):
        s = s.replace(c, e)
    return f'"{s}"'


def junit(doc: dict) -> str:
    """JUnit XML: a test case `run` (an error when the run is not trustworthy, exit 3 or 4),
    then one per group of findings: CONFIRMED/DEFINITE fail, SUSPECT and suppressed ones are
    skipped with the reason."""
    cases = [("run", "airlean.run", "error" if doc["notes"] else None, "; ".join(doc["notes"]))]
    for g in groups(doc):
        f = g[0]
        name = f"{f['kind']} in {f['kernel']}" + (f" at {_where(f)}" if _where(f) else "")
        text = f"{_title(f)}: {f['message']}" + (f" ({len(g)} findings)" if len(g) > 1 else "")
        if _suppressed(f):
            state, text = "skipped", f"suppressed: {_suppressed(f)}; {text}"
        else:
            state = "failure" if f["tier"] in BUGS else "skipped"
        cases.append((name, f"airlean.{f['tier']}", state, text))
    n = {s: sum(c[2] == s for c in cases) for s in ("failure", "error", "skipped")}
    head = (f'tests="{len(cases)}" failures="{n["failure"]}" errors="{n["error"]}" '
            f'skipped="{n["skipped"]}"')
    body = "".join(f"<testcase name={_attr(name)} classname={_attr(cls)}>\n"
                   + (f"  <{state} message={_attr(text)}/>\n" if state else "") + "</testcase>\n"
                   for name, cls, state, text in cases)
    return ('<?xml version="1.0" encoding="UTF-8"?>\n'
            f'<testsuites name="airlean" {head}>\n<testsuite name="airlean" {head}>\n{body}'
            "</testsuite>\n</testsuites>\n")


# --------------------------------------------------------------------------- GitHub

def _esc(s: str, prop: bool = False) -> str:
    s = s.replace("%", "%25").replace("\r", "%0D").replace("\n", "%0A")
    return s.replace(":", "%3A").replace(",", "%2C") if prop else s


def github(doc: dict) -> str:
    """Workflow commands: one error annotation per group of CONFIRMED/DEFINITE findings (not
    suppressed), at most ANNOTATIONS, then a warning for the rest and one per note of an
    untrustworthy run. SUSPECT findings are not annotated (the step summary counts them)."""
    bugs = [g for g in groups(doc) if g[0]["tier"] in BUGS and not _suppressed(g[0])]
    out = []
    for g in bugs[:ANNOTATIONS]:
        f = g[0]
        m = _FILE_LINE.fullmatch(f.get("src") or "")
        at = f"file={_esc(m['path'], True)},line={m['line']}," if m else ""
        more = f" ({len(g)} findings)" if len(g) > 1 else ""
        out.append(f"::error {at}title={_esc(_title(f), True)}::{_esc(_where(f) + ': ' if _where(f) else '')}"
                   f"{_esc(f['message'] + more)}")
    if len(bugs) > ANNOTATIONS:
        out.append(f"::warning title=AIRLean::{len(bugs) - ANNOTATIONS} more groups of findings: see the "
                   "step summary or the SARIF/JSON output")
    out += [f"::warning title=AIRLean::{_esc(n)}" for n in doc["notes"]]     # "tool failure: ...", ...
    return "".join(x + "\n" for x in out)


def summary(doc: dict) -> str:
    """Markdown for $GITHUB_STEP_SUMMARY: the counts, every group of findings, the coverage."""
    gs = groups(doc)
    count = {t: sum(1 for g in gs if g[0]["tier"] == t and not _suppressed(g[0])) for t in (*BUGS, SUSPECT)}
    sup = [g for g in gs if _suppressed(g[0])]
    c = doc["coverage"]
    out = [f"### AIRLean {doc['airlean_version']}: exit {doc['exit_code']}", "",
           f"{count[CONFIRMED]} CONFIRMED, {count[DEFINITE]} DEFINITE, {count[SUSPECT]} SUSPECT groups of "
           f"findings; {len(sup)} suppressed. Coverage: every threadgroup analysed with exact inputs in "
           f"{c['full']} of {c['launches']} launches"
           + (f"; GPU validation: {c['gpu_validation']}." if c["gpu_validation"] else "."), ""]
    out += [f"- {n}" for n in doc["notes"]]
    if gs:
        out += ["", "| Tier | Finding | Where | Count |", "|---|---|---|---|"]
        for g in gs:
            f = g[0]
            tier = f["tier"].upper() + (f" (suppressed: {_suppressed(f)})" if _suppressed(f) else "")
            out.append("| " + " | ".join(x.replace("|", "\\|") for x in
                                         (tier, f"{f['kind']} in `{f['kernel']}`", _where(f), str(len(g)))) + " |")
    return "\n".join(out) + "\n"


def suppress_rules(doc: dict) -> str:
    """Draft `[[suppress]]` TOML stanzas for every unsuppressed finding in `doc` (deduped by fingerprint)."""
    from .config import format_rule
    seen: set[str] = set()
    stanzas = []
    for f in doc.get("findings", []):
        if _suppressed(f):
            continue
        fp = _fp(f)
        if fp in seen:
            continue
        seen.add(fp)
        stanzas.append(format_rule(f))
    return "\n".join(stanzas)


def render(fmt: str, doc: dict, *, diagnostics=None, perf=None) -> str:
    import json
    if fmt == "sarif":
        return json.dumps(sarif(doc), indent=1) + "\n"
    if fmt == "suppress":
        return suppress_rules(doc)
    if fmt == "markdown":
        from .htmlreport import markdown_report
        return markdown_report(doc, diagnostics=diagnostics, perf=perf)
    if fmt == "html":
        from .htmlreport import html_report
        return html_report(doc, diagnostics=diagnostics, perf=perf)
    return junit(doc) if fmt == "junit" else github(doc)


# --------------------------------------------------------------------------- baselines

def repo_state(folder: str = ".") -> dict | None:
    """{"commit", "dirty"} of the git repository `folder` is in (dirty: uncommitted changes to
    tracked files); None outside one."""
    import subprocess

    def git(*args) -> str:
        try:
            return subprocess.run(["git", "-C", folder, *args], capture_output=True, text=True,
                                  timeout=30).stdout.strip()
        except (OSError, subprocess.SubprocessError):
            return ""
    commit = git("rev-parse", "--verify", "--quiet", "HEAD")
    if not commit:
        return None
    return {"commit": commit, "dirty": bool(git("status", "--porcelain", "--untracked-files=no"))}


def baseline(ref: str, command=None) -> tuple:
    """(path, document) of a baseline (docs/usage.md#pr-mode): the findings document at path
    `ref`; else the newest document `check` saved (out/results/check/) in the current folder,
    for `command` when given, with no uncommitted changes, at the commit the git ref `ref` names.
    UsageError when there is none."""
    import json
    import subprocess
    from pathlib import Path
    from .errors import UsageError
    from .paths import results

    def read(p: Path):
        try:
            doc = json.loads(p.read_text())
        except (OSError, ValueError):
            return None
        ok = isinstance(doc, dict) and (doc.get("schema"), doc.get("schema_version")) == ("airlean-findings", 1)
        return doc if ok else None

    if Path(ref).is_file():
        doc = read(Path(ref))
        if doc is None:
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
    saved = sorted(results("check").glob("*.json"), key=lambda p: p.stat().st_mtime, reverse=True) \
        if results("check").is_dir() else []
    for p in saved:
        doc = read(p)
        if doc and doc.get("repo") == {"commit": commit, "dirty": False} \
                and os.path.expanduser(doc.get("cwd", "")) == cwd \
                and (command is None or doc.get("command") == command):
            return str(p), doc
    raise UsageError(f"{ref}: no findings document of `check` at commit {commit[:12]} in this folder "
                     f"(run `check` there first, without uncommitted changes, or give the document's path)")


def unchanged_code(doc: dict, where: str) -> frozenset:
    """The (kernel, code hash) of the launches the baseline document selected (--changed-since)."""
    from .errors import UsageError
    if "kernels" not in doc:
        raise UsageError(f"{where}: the document has no list of kernels (written by an older AIRLean)")
    return frozenset((k["kernel"], k["code"]) for k in doc["kernels"] if k.get("code"))


def mark_baseline(findings: list, doc: dict, where: str) -> list:
    """Mark the findings the baseline document holds (same fingerprint, the same or a stronger
    tier there) as suppressed: they are listed and do not count for the exit status
    (--new-since). Returns the findings marked."""
    from .dispatch import tier_rank
    best: dict = {}
    for f in doc.get("findings", []):
        fp = _fp(f)
        best[fp] = min(best.get(fp, 9), tier_rank(f["tier"]))
    marked = []
    for f in findings:
        if tier_rank(f.tier) >= best.get(finding_fingerprint(f), 9) and not (f.details or {}).get("suppressed"):
            f.details = {**(f.details or {}), "suppressed": f"also in the baseline {where}"}
            marked.append(f)
    return marked
