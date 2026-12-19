"""The calls through recorded visible function tables made direct (verdictcheck `devirtualize` and
`devirt_check`, lean/AIRLean/IR/Devirt.lean) equal the former Python rewrite (tests/tables_ref.py)
line for line: on random kernels with table calls (casts used once or twice, void and valued
calls, phis naming the split block, pointers used otherwise, metadata marking the tables) and
random recorded tables (entries unset, out of the table, malformed), and on the compiled kernels
of tests/symb/test_visible_calls.py. GPU-free; the compiled ones need the toolchain."""
from __future__ import annotations

import random

import pytest
import tables_ref as ref
from air_ref.ast import Unsupported

from airlean.lean import verdict

pytestmark = pytest.mark.lean
GET = ref.GET
TYPES = [("i32", ["i32"]), ("void", ["i32 addrspace(1)*", "i32"]), ("float", ["float", "<2 x i32>"]),
         ("i32", [])]
NAMES = ["f", "g", "h.1", "w$2"]
LABELS = ["for.body", "if.then", "bb7", "x-1", "12"]


def _python(text, kernel, tables):
    try:
        t, called = ref.devirtualize(text, kernel, tables)
    except Unsupported as e:
        return ("unsupported", str(e))
    return (t, called)


def _lean(answers):
    out = []
    for a in answers:
        if a.get("unsupported"):
            out.append(("unsupported", a["unsupported"]))
        else:
            out.append((a["text"], {n: (r, ps) for n, r, ps in a["called"]}))
    return out


def _site(rng, base: int, n: int, tparam: str, idx: str, label: str) -> list:
    """The lines of one table read at value number n: the get call, its casts and their calls."""
    lines = [f"  %{n} = {rng.choice(['tail ', ''])}call i8* @{GET}(%t addrspace(1)* {tparam}, i32 {idx})"]
    v = n + 1
    for _ in range(rng.choice((1, 1, 1, 2))):
        ret, ps = TYPES[base] if rng.random() < 0.9 else rng.choice(TYPES)
        cast = v
        lines.append(f"  %{cast} = bitcast i8* %{n} to {ret} ({', '.join(ps)})*")
        v += 1
        for _ in range(rng.choice((1, 1, 2))):
            args = ", ".join(f"{p} {'%1' if p == 'i32' else 'undef'}" for p in ps)
            tail = rng.choice(["tail ", "notail ", ""])
            if ret == "void" or rng.random() < 0.2:
                lines.append(f"  {tail}call {ret} %{cast}({args})")
            else:
                lines.append(f"  %{v} = {tail}call {ret} %{cast}({args}), !dbg !9")
                v += 1
    r = rng.random()
    if r < 0.1:
        lines.append(f"  store i8* %{n}, i8** null")          # the pointer escapes: left as it is
    elif r < 0.15:
        lines.append(f"  call void %{n + 1}(i32 %{n + 1})")    # the cast used twice in a line
    return lines


def rand_case(rng) -> tuple:
    """(text, kernel, tables) of a random kernel with table calls."""
    nt = rng.choice((1, 1, 2))
    params = [f"%t addrspace(1)* %{'tab' + str(i) if rng.random() < 0.3 else str(i)}" for i in range(nt)]
    params += ["i32 %1" if "%1" not in " ".join(params) else "i32 %idx"]
    names = [p.split()[-1] for p in params]
    unnamed = sum(1 for p in names if p[1:].isdigit())
    entry = str(unnamed)
    body, v, label = [], unnamed + 1, entry
    base = rng.randrange(len(TYPES))
    for k in range(rng.randint(1, 3)):
        if rng.random() < 0.5:
            label = rng.choice(LABELS) + (str(k) if rng.random() < 0.5 else "")
            body += [f"  br label %{label}", f"{label}:                                  ; preds = %{entry}"]
        site = _site(rng, base, v, rng.choice(names[:nt]), rng.choice(["%1", "%idx", "0", "%t.i"]), label)
        body += site
        v += len(site) + 2
        if rng.random() < 0.6:
            body += [f"  br label %j{k}", f"j{k}:",
                     f"  %p{k} = phi i32 [ 0, %{label} ], [ 1, %{rng.choice([entry, label, 'zz'])} ]"]
    loc = {n: rng.choice((3, 4, 5)) for n in names[:nt]}
    md = [f'!{10 + i} = !{{i32 {i}, !"air.visible_function_table", !"air.location_index", i32 {loc[n]}, i32 1}}'
          for i, n in enumerate(names[:nt])]
    meta = ["!air.kernel = !{!0}", f"!0 = !{{void ({', '.join(p.rsplit(' ', 1)[0] for p in params)})* @k, !1, !2}}",
            "!1 = !{}", f"!2 = !{{{', '.join(f'!{10 + i}' for i in range(nt))}}}", *md, "!9 = !{}"]
    others = rng.sample(["define i32 @f(i32 %x) {\n  ret i32 %x\n}", "declare float @h.1(float, <2 x i32>)",
                         "define void @w$2(i32 addrspace(1)* %p, i32 %i) {\n  ret void\n}"], rng.randint(0, 2))
    text = "\n".join(["; ModuleID = 'k'", *others, f"define void @k({', '.join(params)}) {{", *body,
                      "  ret void", "}", "", *meta, ""])
    tables = []
    for i in {*(x for x in loc.values() if rng.random() < 0.9), *rng.sample((3, 4, 5), rng.randint(0, 1))}:
        entries = [rng.choice(NAMES + [None]) for _ in range(rng.randint(0, 3) if rng.random() < 0.2 else 2)]
        t = {"index": i, "size": len(entries), "entries": entries}
        r = rng.random()
        if r < 0.03:
            t["size"] += 1
        elif r < 0.06 and entries:
            entries[0] = rng.choice(["bad name", 3])
        tables.append(t)
    return text, "k", tables


def test_lean_devirtualize_is_the_pythons(cases=1500):
    rng = random.Random(5)
    reqs, want = [], []
    for _ in range(cases):
        text, kernel, tables = rand_case(rng)
        reqs.append({"op": "devirtualize", "text": text, "kernel": kernel, "tables": tables})
        want.append(_python(text, kernel, tables))
    got = _lean(verdict.answers("devirtualize", reqs))
    changed = 0
    for r, w, g in zip(reqs, want, got):
        if w[0] == "unsupported" and g[0] == "unsupported" and "two types" in w[1]:
            assert "two types" in g[1]       # the Python named a function in set order
            continue
        assert g == w, r
        changed += w[0] != "unsupported" and w[0] != r["text"]
    assert changed > cases // 4


def test_lean_devirt_check_is_the_pythons(cases=600):
    rng = random.Random(6)
    reqs, want = [], []
    defs = ["define i32 @f(i32 %x) {", "define i32 @f(i32 noundef %x) {", "define float @f(float %x, <2 x i32> %v) {",
            "define internal void @g(i32 addrspace(1)* nocapture %p, i32 %i) {", "define void @g(i32* %p, i32 %i) {",
            "define i32 @g(i32 %x, i32 %y) {", "define void @h.1() {"]
    for _ in range(cases):
        text = "\n".join(rng.sample(defs, rng.randint(0, 4)) + ["  ret void", "}"])
        called = {n: rng.choice(TYPES) for n in rng.sample(["f", "g", "h.1"], rng.randint(0, 3))}
        try:
            ref.check_called(text, called)
            want.append(None)
        except Unsupported as e:
            want.append(str(e))
        reqs.append({"op": "devirt_check", "text": text, "called": [[n, r, ps] for n, (r, ps) in called.items()]})
    got = [a["unsupported"] for a in verdict.answers("devirt_check", reqs)]
    assert got == want
    assert 0 < want.count(None) < cases


@pytest.mark.toolchain
def test_lean_devirtualize_is_the_pythons_on_compiled_kernels():
    from test_visible_calls import PTR

    from airlean.air.compile import compile_metal
    text = compile_metal(text=PTR).read_text()
    rng = random.Random(7)
    reqs, want = [], []
    for _ in range(200):
        kernel = rng.choice(["vis_table", "vis_table_read", "vis_pointer"])
        entries = [rng.choice(["twice", "inc", "at", "far", None]) for _ in range(rng.randint(0, 4))]
        tables = [{"index": rng.choice((3, 3, 2)), "size": len(entries), "entries": entries}]
        reqs.append({"op": "devirtualize", "text": text, "kernel": kernel, "tables": tables})
        want.append(_python(text, kernel, tables))
    got = _lean(verdict.answers("devirtualize", reqs))
    assert got == want
    assert sum(w[0] not in ("unsupported", text) for w in want) > 50
