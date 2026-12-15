"""Markdown summary of a fuzz run."""
from __future__ import annotations

import json
import os
import time


def _load(path):
    out = []
    if os.path.exists(path):
        for line in open(path):
            line = line.strip()
            if line:
                try:
                    out.append(json.loads(line))
                except Exception:
                    pass
    return out


def write_summary(outdir, tag, lib):
    fs = _load(os.path.join(outdir, f"findings{tag}.jsonl"))
    ag = _load(os.path.join(outdir, f"agree{tag}.jsonl"))
    prog = {}
    pp = os.path.join(outdir, f"progress{tag}.json")
    if os.path.exists(pp):
        try:
            prog = json.load(open(pp))
        except Exception:
            pass
    hits = prog.get("hits", {})
    stats = prog.get("stats", {})
    L = [f"# AIRLean fuzz summary ({lib}{tag})", "", f"Generated {time.strftime('%Y-%m-%d %H:%M:%S')}.", ""]
    tot = sum(v.get("cases", 0) for v in stats.values())
    L.append(f"Cases evaluated (last worker): {tot}; ops exercised: {len(stats)}.")
    L.append("")
    known = [f for f in fs if f.get("known")]
    fs = [f for f in fs if not f.get("known")]
    for tier in ("confirmed", "suspect"):
        sel = [f for f in fs if f.get("tier") == tier]
        L.append(f"## {tier.upper()} ({len(sel)} new)")
        L.append("")
        if sel:
            L.append("| id | root cause | op | dtype | category | hits | message | repro | upstream |")
            L.append("|---|---|---|---|---|---|---|---|---|")
            for f in sorted(sel, key=lambda f: (f.get("lib", ""), str(f.get("root_cause", "")), f["id"])):
                msg = " ".join((f.get("message", "") or "").split()).replace("|", "\\|")[:220]
                rp = os.path.relpath(f["repro"], outdir) if isinstance(f.get("repro"), str) and f["repro"].endswith(".py") else f.get("repro", "")
                L.append(f"| {f['id']} | {f.get('root_cause', '')} | {f.get('op')} | {f.get('dtype')} | {f.get('category')} | "
                         f"{hits.get(f['id'], f.get('hits', 1))} | {msg} | {rp} | {f.get('upstream', '')} |")
            L.append("")
            if tier == "suspect":
                L.append("Reasons:")
                for f in sel:
                    L.append(f"- {f['id']}: {f.get('reason', '')[:300]}")
                L.append("")
    L.append(f"## KNOWN ({len(known)}): matched a known-bug signature (airlean/fuzz/triage.py KNOWN_BUGS)")
    L.append("")
    if known:
        L.append("| known | id | tier | op | dtype | hits | upstream |")
        L.append("|---|---|---|---|---|---|---|")
        for f in sorted(known, key=lambda f: (f["known"], f["id"])):
            L.append(f"| known: {f['known']} | {f['id']} | {f.get('tier')} | {f.get('op')} | {f.get('dtype')} | "
                     f"{hits.get(f['id'], f.get('hits', 1))} | {f.get('upstream', '')} |")
        L.append("")
    L.append(f"## GPU == CPU but != reference ({len(ag)}) — reference-semantics notes, not findings")
    L.append("")
    for a in ag:
        m = a.get("mismatch", {})
        L.append(f"- {a['op']} {a['dtype']}: {m.get('kind')} got={m.get('got')} exp={m.get('exp')} ({a.get('case', '')[:150]})")
    L.append("")
    L.append("## Per-op statistics")
    L.append("")
    L.append("| op | cases | gpu_error | candidates | confirmed | suspect | agree |")
    L.append("|---|---|---|---|---|---|---|")
    for op in sorted(stats):
        s = stats[op]
        L.append(f"| {op} | {s.get('cases', 0)} | {s.get('gpu_error', 0)} | {s.get('candidates', 0)} | {s.get('confirmed', 0)} | {s.get('suspect', 0)} | {s.get('agree', 0)} |")
    path = os.path.join(outdir, f"summary{tag}.md")
    with open(path, "w") as f:
        f.write("\n".join(L) + "\n")
    return path
