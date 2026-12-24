"""Outputs made from the findings document (docs/schema/findings-v1.json): SARIF 2.1.0,
JUnit XML, GitHub workflow annotations, suppression TOML, Markdown, HTML, and Xcode
Issue Navigator diagnostics (docs/usage.md#output-formats). Pure functions of the
document: `airlean check --format` and `airlean report` share them."""
from __future__ import annotations

import hashlib
import os
import posixpath
import re
from pathlib import Path

from airlean.dispatch import CONFIRMED, DEFINITE, SUSPECT
from airlean.engine.findings import ADVICE, REPO_URL

FORMATS = ("sarif", "junit", "github", "suppress", "markdown", "html", "xcode")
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

_ABS_FILE_LINE = re.compile(r"(?P<path>/[^:\s]+):(?P<line>\d+)")


def _sarif_uri(path: str, cwd: str | None = None) -> str | None:
    """Normalize a source file path to a clean repo-relative POSIX URI for SARIF 2.1.0.

    Absolute paths under `cwd` (defaulting to the current working directory) are relativized;
    absolute paths outside `cwd` or `~`-prefixed paths return None so host-local paths never leak.
    """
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
    norm = posixpath.normpath(p)
    while norm.startswith("./"):
        norm = norm[2:]
    if not norm or norm in (".", "..") or norm.startswith("../") or norm.startswith("/"):
        return None
    return norm


def _sarif_phys(src: str, cwd: str | None = None) -> dict | None:
    """Return a SARIF `physicalLocation` for `src` (`path:line`) if normalizable, else None."""
    if not src:
        return None
    m = _FILE_LINE.fullmatch(src) or _ABS_FILE_LINE.fullmatch(src)
    if not m:
        return None
    uri = _sarif_uri(m["path"], cwd=cwd)
    if not uri:
        return None
    line = int(m["line"])
    if line < 1:
        return None
    return {"artifactLocation": {"uri": uri}, "region": {"startLine": line}}


def _sarif_loc(kernel: str, src: str = "", message: str = "", cwd: str | None = None) -> dict:
    loc: dict = {}
    phys = _sarif_phys(src, cwd=cwd)
    if phys is not None:
        loc["physicalLocation"] = phys
    if kernel:
        loc["logicalLocations"] = [{"name": kernel, "kind": "function"}]
    if message:
        loc["message"] = {"text": message}
    return loc


def _sarif_flow_step(kernel: str, text: str, src: str = "", nesting: int = 0, cwd: str | None = None) -> dict:
    return {"location": _sarif_loc(kernel, src=src, message=text, cwd=cwd), "nestingLevel": nesting}


def _sarif_related_and_flows(f: dict, cwd: str | None = None) -> tuple[list[dict], list[dict]]:
    """Build SARIF 2.1.0 `relatedLocations` and `codeFlows` for multi-site / multi-step findings."""
    det = f.get("details") or {}
    kind = f.get("kind", "")
    kern = f.get("kernel", "")
    src = f.get("src") or ""
    line = f.get("line") or 0
    addr = f.get("address") or ""
    related: list[dict] = []
    flows: list[dict] = []

    def add_rel(kernel: str, text: str, rsrc: str = "") -> int:
        rid = len(related) + 1
        entry = _sarif_loc(kernel, src=rsrc, message=text, cwd=cwd)
        entry["id"] = rid
        related.append(entry)
        return rid

    def step(kernel: str, text: str, ssrc: str = "", nesting: int = 0) -> dict:
        return _sarif_flow_step(kernel, text, src=ssrc, nesting=nesting, cwd=cwd)

    # 1. Intra-kernel race pairs (`race`, `texture-race`)
    if kind in ("race", "texture-race") and (det.get("other_line") or det.get("other_src")):
        other_line = det.get("other_line")
        other_src = det.get("other_src") or ""
        other_where = other_src or f"AIR line {other_line}"
        here_where = _where(f) or (f"AIR line {line}" if line else kern)
        off_note = f" at {addr}" if addr else (
            f" (word offset {det['word_offset']})" if det.get("word_offset") is not None else ""
        )
        add_rel(kern, f"conflicting access at {other_where}{off_note}", rsrc=other_src)
        flows.append({
            "message": {"text": f"Conflicting accesses in {kern}{off_note}"},
            "threadFlows": [{"locations": [
                step(kern, f"First access at {here_where}{off_note}", ssrc=src),
                step(kern, f"Conflicting access at {other_where}{off_note}", ssrc=other_src),
            ]}],
        })

    # 2. Inter-dispatch hazards (`dispatch-race`)
    elif kind == "dispatch-race" and ("kernel_a" in det or "seq_a" in det):
        ka = str(det.get("kernel_a") or det.get("op_a") or kern)
        kb = str(det.get("kernel_b") or det.get("op_b") or kern)
        sa, sb = det.get("seq_a"), det.get("seq_b")
        buf = det.get("buffer") or addr or "buffer"
        rel_kind = det.get("relation") or "unordered"
        dirs = "/".join(det.get("directions") or ())
        conflict = det.get("conflict") or dirs or "conflict"
        t1 = f"First operation {det.get('op_a', 'dispatch')} {ka} (seq {sa}) accesses {buf}"
        t2 = f"Unordered operation {det.get('op_b', 'dispatch')} {kb} (seq {sb}) conflicts ({conflict}, {rel_kind}) on {buf}"
        add_rel(ka, t1, rsrc=det.get("src_a") or "")
        add_rel(kb, t2, rsrc=det.get("src_b") or "")
        flows.append({
            "message": {"text": f"Inter-dispatch {conflict} hazard on {buf} ({rel_kind})"},
            "threadFlows": [{"locations": [
                step(ka, t1, ssrc=det.get("src_a") or ""),
                step(kb, t2, ssrc=det.get("src_b") or ""),
            ]}],
        })

    # 3. Host/GPU race (`host-race`)
    elif kind == "host-race" and ("cpu" in det or "gpu" in det):
        buf = det.get("buffer") or addr or "buffer"
        off = det.get("offset")
        off_s = f"+{off}" if off is not None else ""
        t_gpu = f"GPU {det.get('gpu', 'access')} in {kern} (cb {det.get('cb')}, seq {det.get('seq')}) on {buf}{off_s}"
        t_cpu = (f"Concurrent host {det.get('cpu', 'access')} on thread {det.get('tid')} "
                 f"while cb status={det.get('status')} on {buf}{off_s}")
        add_rel("<host>", t_cpu)
        flows.append({
            "message": {"text": f"Host/GPU race on {buf}{off_s}"},
            "threadFlows": [{"locations": [
                step(kern, t_gpu, ssrc=src),
                step("<host>", t_cpu),
            ]}],
        })

    # 4. Use-after-free (`use-after-free`)
    elif kind == "use-after-free" and "buffer" in det and "cb" in det:
        buf = det["buffer"]
        cb = det["cb"]
        how = det.get("how") or "released"
        t_rel = f"Buffer {buf} {how} while command buffer {cb} had status {det.get('status')}"
        t_use = f"Command buffer {cb} accesses {buf} in {kern}"
        add_rel(kern, t_rel)
        flows.append({
            "message": {"text": f"Use-after-free of buffer {buf} in command buffer {cb}"},
            "threadFlows": [{"locations": [
                step("<api>", t_rel),
                step(kern, t_use, ssrc=src),
            ]}],
        })

    # 5. Concurrent encoder use (`api-concurrent-use`)
    elif kind == "api-concurrent-use" and det.get("other_sel"):
        tids = det.get("tids") or ["?", "?"]
        t1 = f"Thread {tids[0]} inside {det.get('sel')} on encoder {det.get('enc')}"
        t2 = f"Thread {tids[1]} concurrently inside {det.get('other_sel')} on encoder {det.get('enc')}"
        add_rel(kern, t2)
        flows.append({
            "message": {"text": f"Concurrent encoder use on encoder {det.get('enc')}"},
            "threadFlows": [{"locations": [
                step(kern, t1),
                step(kern, t2),
            ]}],
        })

    # 6. Float-CAS compare (`float-cas-compare`)
    elif kind == "float-cas-compare" and det.get("cas_line"):
        cas_src = det.get("cas_src") or ""
        cas_where = cas_src or f"AIR line {det['cas_line']}"
        add_rel(kern, f"Float CAS at {cas_where}", rsrc=cas_src)
        flows.append({
            "message": {"text": f"Float CAS result compared for equality in {kern}"},
            "threadFlows": [{"locations": [
                step(kern, f"Float CAS at {cas_where}", ssrc=cas_src),
                step(kern, f"Equality check at {_where(f) or f'AIR line {line}'}", ssrc=src),
            ]}],
        })

    # 7. NaN / precision lineage (explicit `lineage` / `births` list, or `origin_kernel` / `origin_seq`)
    lineage = det.get("lineage") or det.get("births")
    if isinstance(lineage, list) and lineage:
        steps = []
        for idx, item in enumerate(lineage):
            if isinstance(item, dict):
                sk = str(item.get("kernel") or kern)
                ssrc = str(item.get("src") or "")
                sline = item.get("line")
                msg = str(item.get("message") or item.get("op") or item.get("role") or f"step {idx + 1}")
                if sline and not ssrc:
                    msg = f"{msg} (AIR line {sline})"
                add_rel(sk, msg, rsrc=ssrc)
                steps.append(step(sk, msg, ssrc=ssrc, nesting=0))
            elif isinstance(item, str):
                add_rel(kern, item)
                steps.append(step(kern, item))
        if steps:
            flows.append({
                "message": {"text": f"NaN/numeric lineage for {kind} in {kern}"},
                "threadFlows": [{"locations": steps}],
            })
    elif not flows and (det.get("origin_kernel") or det.get("origin_seq") is not None):
        ok = str(det.get("origin_kernel") or kern)
        osrc = str(det.get("origin_src") or "")
        t_orig = f"NaN/Inf origin in {ok}" + (f" (seq {det['origin_seq']})" if det.get("origin_seq") is not None else "")
        t_here = f"Observed in {kern}" + (f" at {_where(f)}" if _where(f) else "")
        add_rel(ok, t_orig, rsrc=osrc)
        flows.append({
            "message": {"text": f"NaN/Inf propagation from {ok} to {kern}"},
            "threadFlows": [{"locations": [
                step(ok, t_orig, ssrc=osrc),
                step(kern, t_here, ssrc=src),
            ]}],
        })

    return related, flows


def _sarif_coverage_summary(cov: dict) -> str:
    launches = cov.get("launches", 0)
    full = cov.get("full", 0)
    parts = [f"Coverage: every threadgroup analysed with exact inputs in {full} of {launches} launches"]
    if cov.get("gpu_validation"):
        parts.append(f"GPU validation: {cov['gpu_validation']}")
    not_analysed = cov.get("not_analysed") or {}
    if isinstance(not_analysed, dict) and not_analysed:
        na_s = ", ".join(f"{k}: {v}" for k, v in sorted(not_analysed.items()))
        parts.append(f"not analysed ({na_s})")
    rec_gaps = cov.get("recording") or []
    if isinstance(rec_gaps, list) and rec_gaps:
        parts.append(f"recording gaps: {len(rec_gaps)}")
    for key, label in (
        ("generated_inputs", "generated inputs"),
        ("represented", "represented by dedup"),
    ):
        val = cov.get(key)
        if isinstance(val, int) and not isinstance(val, bool) and val > 0:
            parts.append(f"{label}: {val}")
    rf = cov.get("replay_failed")
    if isinstance(rf, dict) and rf:
        rf_s = ", ".join(f"{k}: {v}" for k, v in sorted(rf.items()))
        parts.append(f"replay failed ({rf_s})")
    elif isinstance(rf, int) and not isinstance(rf, bool) and rf > 0:
        parts.append(f"replay failed: {rf}")
    if cov.get("crashed"):
        parts.append("recorded process crashed")
    lcc = cov.get("lean_cannot_check")
    if isinstance(lcc, dict):
        lcc_items = [(k, v) for k, v in sorted(lcc.items()) if v]
        if lcc_items:
            lcc_s = ", ".join(f"{k}: {v}" for k, v in lcc_items)
            parts.append(f"lean cannot check ({lcc_s})")
    elif isinstance(lcc, int) and not isinstance(lcc, bool) and lcc > 0:
        parts.append(f"lean cannot check: {lcc}")
    gaps = cov.get("gaps") or {}
    if isinstance(gaps, dict) and gaps:
        gap_s = ", ".join(f"{k}: {v}" for k, v in sorted(gaps.items()))
        parts.append(f"gaps ({gap_s})")
    return "; ".join(parts)


def sarif(doc: dict) -> dict:
    """SARIF 2.1.0: one result per finding. CONFIRMED and DEFINITE are errors, SUSPECT notes;
    a suppressed finding carries its reason as an accepted external suppression. Paths under the
    working directory are normalized to relative POSIX URIs; multi-site and multi-step findings
    emit `relatedLocations` and `codeFlows`; coverage is attached to the run."""
    kinds = sorted({f["kind"] for f in doc["findings"]})
    sarif_cwd = os.path.expanduser(str(doc["cwd"])) if doc.get("cwd") else os.getcwd()
    results = []
    for f in doc["findings"]:
        phys = _sarif_phys(f.get("src") or "", cwd=sarif_cwd)
        loc = {"physicalLocation": phys} if phys is not None else {}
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
        if det.get("preview"):
            props["preview"] = True
        if det.get("untested_hardware"):
            props["untested_hardware"] = True
        if isinstance(det.get("trust"), dict) and det["trust"]:
            trust = det["trust"]
            trust_prop: dict = {}
            if "decider" in trust:
                trust_prop["decider"] = trust["decider"]
            if "theorems" in trust:
                trust_prop["theorems"] = list(trust["theorems"])
            if "assumptions" in trust:
                trust_prop["assumptions"] = list(trust["assumptions"])
            if "assumption_states" in trust:
                trust_prop["assumption_states"] = list(trust["assumption_states"])
            if trust_prop:
                props["trust"] = trust_prop
        r = {"ruleId": f["kind"], "ruleIndex": kinds.index(f["kind"]),
             "level": "error" if f["tier"] in BUGS else "note",
             "message": {"text": f"{_title(f)}{' at ' + _where(f) if _where(f) else ''}: {f['message']}"},
             "locations": [loc],
             "partialFingerprints": {"airlean/v2": _fp(f)},
             "properties": props}
        related, flows = _sarif_related_and_flows(f, cwd=sarif_cwd)
        if related:
            r["relatedLocations"] = related
        if flows:
            r["codeFlows"] = flows
        if _suppressed(f):
            r["suppressions"] = [{"kind": "external", "status": "accepted", "justification": _suppressed(f)}]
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
    notifications = [{"level": "error", "message": {"text": n}} for n in doc["notes"]]
    cov = doc.get("coverage")
    run_props: dict = {}
    if isinstance(cov, dict):
        run_props["coverage"] = cov
        notifications.append({
            "descriptor": {"id": "airlean/coverage"},
            "level": "note",
            "message": {"text": _sarif_coverage_summary(cov)},
        })
    run_obj: dict = {
        "tool": {"driver": {
            "name": "AIRLean", "version": doc["airlean_version"], "informationUri": REPO_URL,
            "rules": rules}},
        "invocations": [{"executionSuccessful": code in (0, 1), "exitCode": code,
                         "toolExecutionNotifications": notifications}],
        "results": results,
    }
    if run_props:
        run_obj["properties"] = run_props
    return {"$schema": "https://json.schemastore.org/sarif-2.1.0.json", "version": "2.1.0",
            "runs": [run_obj]}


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
            out.append("| " + " | ".join(
                x.replace("|", "\\|").replace("\r", " ").replace("\n", " ")
                for x in (tier, f"{f['kind']} in `{f['kernel']}`", _where(f), str(len(g)))
            ) + " |")
    return "\n".join(out) + "\n"


def suppress_rules(doc: dict) -> str:
    """Draft `[[suppress]]` TOML stanzas for every unsuppressed finding in `doc` (deduped by fingerprint)."""
    from airlean.engine.config import format_rule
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


# --------------------------------------------------------------------------- Xcode

_XCODE_LOC = re.compile(r"^(?P<path>[^:\r\n]+):(?P<line>\d+)(?::(?P<col>\d+))?$")


def _xcode_one_line(text: str) -> str:
    """Flatten newlines and excess whitespace so every Xcode diagnostic is a single line."""
    return " ".join(str(text).split())


def _xcode_resolve(path: str, base: str) -> str:
    """Resolve `path` (possibly relative or `~`-prefixed) to an absolute path."""
    expanded = os.path.expanduser(path)
    if os.path.isabs(expanded):
        return os.path.normpath(expanded)
    return os.path.abspath(os.path.join(base, expanded))


def _xcode_thread(t) -> str:
    try:
        tg, tid = (tuple(x) for x in t)
        return f"tg({','.join(str(x) for x in tg)}) tid({','.join(str(x) for x in tid)})"
    except (TypeError, ValueError, IndexError):
        return ""


def _xcode_location(f: dict, base: str) -> tuple[str, int, int, str]:
    """Return `(abs_path_or_fallback, line, col, extra_where)` for a finding dict.

    Line and column default to 1 (and values < 1 clamp to 1). Findings without a source
    file fall back to `<kernel>:1:1` (or `<airlean>:1:1`) so no finding is silently dropped.
    """
    det = f.get("details") or {}
    src = str(f.get("src") or "").strip()
    m = _XCODE_LOC.fullmatch(src) if src else None
    if m and m["path"].strip() and not m["path"].strip().startswith("<"):
        path = _xcode_resolve(m["path"].strip(), base)
        line = max(1, int(m["line"]))
        col = max(1, int(m["col"])) if m["col"] is not None else 1
        return path, line, col, ""

    raw_file = str(f.get("file") or det.get("file") or "").strip()
    if raw_file and not raw_file.startswith("<") and "\r" not in raw_file and "\n" not in raw_file:
        path = _xcode_resolve(raw_file, base)
        raw_line = f.get("line") if f.get("file") else det.get("line")
        raw_col = f.get("col") or det.get("col") or det.get("column")
        try:
            line = max(1, int(raw_line or 1))
        except (TypeError, ValueError):
            line = 1
        try:
            col = max(1, int(raw_col or 1))
        except (TypeError, ValueError):
            col = 1
        extra = f"AIR line {f['line']}" if not raw_line and f.get("line") else ""
        return path, line, col, extra

    py_at = str((det.get("python") or {}).get("at") or "").strip() if isinstance(det.get("python"), dict) else ""
    pm = _XCODE_LOC.fullmatch(py_at) if py_at else None
    if pm and pm["path"].strip() and not pm["path"].strip().startswith("<"):
        path = _xcode_resolve(pm["path"].strip(), base)
        line = max(1, int(pm["line"]))
        col = max(1, int(pm["col"])) if pm["col"] is not None else 1
        extra = src or (f"AIR line {f['line']}" if f.get("line") else "")
        return path, line, col, extra

    kern = _xcode_one_line(str(f.get("kernel") or "")).replace(":", "_").strip()
    fallback = f"<{kern}>" if kern else "<airlean>"
    extra = src or (f"AIR line {f['line']}" if f.get("line") else "")
    return fallback, 1, 1, extra


def xcode(doc: dict, *, cwd: str | Path | None = None) -> str:
    """Xcode Issue Navigator diagnostics: one single-line diagnostic per unsuppressed finding.

    Line format:
      `/abs/path/to/file.metal:line:col: error|warning: [AIRLean <TIER> <kind>] [in <kernel>] [(<context>)]: <message>`
      `<airlean>:1:1: warning: [AIRLean NOTE] <note>`

    CONFIRMED and DEFINITE findings emit `error`; SUSPECT (and any other tier) emits `warning`.
    Relative paths resolve against `cwd` (else `doc["cwd"]`, else the current working directory).
    Findings without a source file fall back to `<kernel>:1:1:` (or `<airlean>:1:1:` when no
    kernel name is present) so no finding is silently dropped; non-empty entries in `doc["notes"]`
    are emitted as `<airlean>:1:1: warning: [AIRLean NOTE]` lines.
    """
    if cwd is not None:
        raw_base = str(cwd)
    elif doc.get("cwd"):
        raw_base = str(doc["cwd"])
    else:
        raw_base = os.getcwd()
    if "\r" in raw_base or "\n" in raw_base:
        raw_base = os.getcwd()
    base = os.path.abspath(os.path.expanduser(raw_base))
    if "\r" in base or "\n" in base:
        base = _xcode_one_line(base)

    out: list[str] = []
    for f in doc.get("findings") or ():
        if _suppressed(f):
            continue
        tier_raw = str(f.get("tier") or SUSPECT)
        sev = "error" if tier_raw.lower() in BUGS else "warning"
        tier_tag = tier_raw.upper()
        kind = _xcode_one_line(str(f.get("kind") or "finding"))
        kernel = _xcode_one_line(str(f.get("kernel") or ""))
        msg = _xcode_one_line(str(f.get("message") or ""))
        loc, line, col, extra_where = _xcode_location(f, base)

        ctx_parts: list[str] = []
        if extra_where:
            ctx_parts.append(_xcode_one_line(extra_where))
        if f.get("thread"):
            th = _xcode_thread(f["thread"])
            if th:
                if f.get("other_thread"):
                    oth = _xcode_thread(f["other_thread"])
                    if oth:
                        th = f"{th} vs {oth}"
                ctx_parts.append(th)
        addr = _xcode_one_line(str(f.get("address") or ""))
        if addr and addr not in msg:
            ctx_parts.append(addr)

        head_parts: list[str] = []
        if kernel:
            head_parts.append(f"in {kernel}")
        if ctx_parts:
            head_parts.append(f"({', '.join(ctx_parts)})")
        prefix = " ".join(head_parts)
        body = f"{prefix}: {msg}" if prefix and msg else (prefix or msg)
        out.append(f"{loc}:{line}:{col}: {sev}: [AIRLean {tier_tag} {kind}] {body}".rstrip())

    for note in doc.get("notes") or ():
        clean_note = _xcode_one_line(str(note))
        if clean_note:
            out.append(f"<airlean>:1:1: warning: [AIRLean NOTE] {clean_note}")

    return "".join(x + "\n" for x in out)


def render(fmt: str, doc: dict, *, diagnostics=None, perf=None, cwd: str | Path | None = None) -> str:
    import json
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

    from airlean.errors import UsageError
    from airlean.paths import results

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
    from airlean.errors import UsageError
    if "kernels" not in doc:
        raise UsageError(f"{where}: the document has no list of kernels (written by an older AIRLean)")
    return frozenset((k["kernel"], k["code"]) for k in doc["kernels"] if k.get("code"))


BASELINE_SUPPRESSED_PREFIX = "also in the baseline "


def mark_baseline(findings: list, doc: dict, where: str) -> list:
    """Mark the findings the baseline document holds (same fingerprint, the same or a stronger
    tier there) as suppressed: they are listed and do not count for the exit status
    (--new-since). Returns the findings marked."""
    from airlean.dispatch import tier_rank
    best: dict = {}
    for f in doc.get("findings", []):
        fp = _fp(f)
        best[fp] = min(best.get(fp, 9), tier_rank(f["tier"]))
    marked = []
    for f in findings:
        if tier_rank(f.tier) >= best.get(finding_fingerprint(f), 9) and not (f.details or {}).get("suppressed"):
            f.details = {**(f.details or {}), "suppressed": f"{BASELINE_SUPPRESSED_PREFIX}{where}"}
            marked.append(f)
    return marked
