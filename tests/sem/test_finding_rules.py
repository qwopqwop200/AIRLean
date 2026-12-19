"""Every DEFINITE names its rule, `details["rule"]`.

The rule ids and their basis are Lean's table (lean/AIRLean/Verdict/RuleIds.lean, `rule_ids`),
which docs/findings.md "Rule ids" repeats. Statically: every id the Lean finder, stage D and the
Python producers name is in it (the ids Lean computes: lean/AIRLean/Sem/RuleIdsCited.lean), and
every `add_finding` call of the reference interpreter in `tests/sem_ref` that can report above
SUSPECT passes `rule=`. At run time: the golden snapshots (tests/golden_cases.py, `_sorted`)
refuse a DEFINITE interpreter or symbolic finding without a known rule, and the cases below pin
one rule each.
"""
from __future__ import annotations

import ast
import re
from pathlib import Path

import pytest
from rule_ids import rule_ids
from sem_ref.machine import Machine
from test_sem_ir import STORE, run

from airlean.dispatch import DEFINITE

SEM = Path(__file__).resolve().parents[1] / "sem_ref"
ROOT = Path(__file__).resolve().parents[2]
AIRLEAN = ROOT / "airlean"
pytestmark = pytest.mark.lean       # the table is verdictcheck's


def _calls():
    for path in sorted(SEM.glob("*.py")):
        for node in ast.walk(ast.parse(path.read_text())):
            if isinstance(node, ast.Call) and getattr(node.func, "attr", None) == "add_finding":
                yield path.name, node


def _suspect_only(call):
    t = call.args[1] if len(call.args) > 1 else None
    return (isinstance(t, ast.Name) and t.id == "SUSPECT") or \
        (isinstance(t, ast.Constant) and t.value == "suspect")


def test_every_definite_site_names_a_rule():
    missing, unknown = [], []
    for name, call in _calls():
        kw = {k.arg: k.value for k in call.keywords}
        if "rule" not in kw:
            if not _suspect_only(call):
                missing.append(f"{name}:{call.lineno}")
        elif isinstance(kw["rule"], ast.Constant) and kw["rule"].value not in rule_ids():
            unknown.append(f"{name}:{call.lineno} {kw['rule'].value}")
    assert missing == [] and unknown == []
    assert set(Machine.BAD_RULE.values()) <= set(rule_ids())


def _rule(r):
    (f,) = [f for f in r.findings if f.tier == DEFINITE]
    return f.details["rule"]


@pytest.mark.parametrize("body,rule", [
    ("  %c = icmp eq i32 %gid, 3\n  %d = select i1 %c, i32 -1, i32 1\n"
     "  %v = sdiv i32 -2147483648, %d\n" + STORE, "sdiv-overflow"),
    ("  %c = icmp eq i32 %gid, 3\n  %d = select i1 %c, i32 0, i32 1\n"
     "  %v = udiv i32 7, %d\n" + STORE, "div-by-zero"),
    ("  %i = add i32 %gid, 4\n  %p = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %i\n"
     "  store i32 1, i32 addrspace(1)* %p, align 4\n  ret void", "out-of-bounds"),
    ("  %t = add i32 %gid, 30\n  %q = shl i32 1, %t\n  %i = and i32 %q, 3\n"
     "  %p = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %i\n"
     "  store i32 1, i32 addrspace(1)* %p, align 4\n  ret void", "poison-use"),
    ("  %c = icmp eq i32 %gid, 3\n  br i1 %c, label %u, label %r\nu:\n  unreachable\nr:\n"
     "  ret void", "unreachable"),
])
def test_rule_of_each_kind(body, rule):
    assert _rule(run(body)) == rule


def test_rule_literals_are_in_the_table():
    """Every rule id written as a literal where a verdict is made: the Lean finder and evaluator
    (`rule := "..."`) and the Python producers (`rule="..."`)."""
    lean = [*(ROOT / "lean" / "AIRLean").rglob("*.lean"), ROOT / "lean" / "Cmd" / "LeanEval.lean"]
    used = {r for p in lean for r in re.findall(r'rule := "([\w-]+)"', p.read_text())}
    py = {r for p in AIRLEAN.rglob("*.py") for r in re.findall(r'rule="([\w-]+)"', p.read_text())}
    assert {"out-of-bounds", "infinite-loop", "tensor-op-scope"} <= used
    assert {"grid-axis-wrap", "launch-threads", "launch-tg-memory", "dispatch-race", "gpu-error",
            "host-race", "unwritten-read", "misaligned-merged-load"} <= py
    assert (used | py) - set(rule_ids()) == set()


def test_rules_of_stage_d_are_in_the_table():
    from airlean.lean import verdict
    sig = [2, 0x4200, 0x4040, True]          # half 3.0, the GPU wrote bfloat 3.0
    base = {"op": "mismatch", "kind": "half", "caps": [], "full": True, "mis": True}
    used = {verdict.decide("stage D", dict(base, path=p, elements=e))["rule"] for p, e in (
        ("exact", [[2, 1, 2, True]]), ("approx", [sig, sig]), ("approx", [[2, 1, 2, True]]))}
    assert used == {"gpu-interp-mismatch", "format-signature", "misaligned-merged-load"}
    assert used - set(rule_ids()) == set()


def test_findings_doc_lists_the_table():
    """docs/findings.md "Rule ids" is Lean's table, row for row."""
    text = (ROOT / "docs" / "findings.md").read_text()
    part = text[text.index("### Rule ids"):]
    rows = re.findall(r"^\| `([\w-]+)` \| (.*) \|$", part[:part.index("\n#", 1)], re.M)
    assert rows == list(rule_ids().items())
