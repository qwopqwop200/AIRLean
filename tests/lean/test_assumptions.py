"""The registry of hardware assumptions (airlean/hazard/assumptions.py): every entry
names a source that exists, and no module redefines a registered constant."""
from __future__ import annotations

import io
import json
import re
import tokenize
from pathlib import Path

from airlean.hazard.assumptions import REGISTRY

ROOT = Path(__file__).resolve().parents[2]


def test_every_entry_names_an_existing_source():
    results = json.loads((ROOT / "eval/research/results.json").read_text())
    doc = (ROOT / "docs/apple-gpu.md").read_text()
    bad = []
    for name, f in REGISTRY.items():
        if not f.results:
            bad.append(f"{name}: missing eval/research/results.json measurement (empty results)")
        if not (f.results or f.docs):
            bad.append(f"{name}: no source")
        for path in f.results:
            o = results
            for k in path.split("/"):
                o = o.get(k) if isinstance(o, dict) else None
            if o is None:
                bad.append(f"{name}: eval/research/results.json has no {path}")
        if f.docs and not re.search(rf"^#{{2,3}} {re.escape(f.docs)}[. ]", doc, re.M):
            bad.append(f"{name}: docs/apple-gpu.md has no section {f.docs}")
    assert bad == []


def _code(path):
    """The source of a module without comments and docstrings."""
    out = []
    prev = None
    for t in tokenize.generate_tokens(io.StringIO(path.read_text()).readline):
        if t.type == tokenize.COMMENT or (t.type == tokenize.STRING and prev in (
                tokenize.INDENT, tokenize.NEWLINE, tokenize.DEDENT, None)):
            prev = t.type
            continue
        if t.type not in (tokenize.NL,):
            prev = t.type
        out.append(t.string)
    return " ".join(out)


def test_no_module_redefines_a_registered_constant():
    pats = {n: re.compile(f.literal) for n, f in REGISTRY.items() if f.literal}
    hits = []
    for path in sorted((ROOT / "airlean").rglob("*.py")):
        if path.name == "assumptions.py":
            continue
        code = _code(path)
        hits += [f"{path.relative_to(ROOT)}: {n}" for n, p in pats.items() if p.search(code)]
    assert hits == []
