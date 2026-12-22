"""The former Python rewrite of calls through visible function tables, now
Lean's (lean/AIRLean/IR/Devirt.lean, verdictcheck `devirtualize`): the reference of
tests/symb/test_devirt.py, kept as it was (with `check_called`, formerly `pipeline._check_called`).

The kernel's AIR reads an entry with `air.get_function_pointer_visible_function_table(table,
index)` and calls the pointer it returns. The recorder writes the table bound at each buffer
index with its size and the function set at each entry (`function_tables` on the dispatch line,
docs/recording-format.md). `devirtualize` turns each such call of the kernel into a `switch` on
the index with one direct call per set entry, so both parsers and every evaluator run it as
ordinary code: an inexact index taints the branch as any other branch on it. An index out of
the table or an entry never set goes to a call of `STOP`, which no library defines: the run
stops there ("cannot check"), as at any unknown external call.

Only the pattern the compiler emits is taken: the entry read in the kernel itself from a table
parameter, its pointer used only by bitcasts that are used only as callees. Any other use (a
pointer stored, compared, passed on, a table read in another function) is left as it is: an
indirect call, at which every evaluator stops ("cannot check").
"""
from __future__ import annotations

import re

from air_ref.ast import Unsupported

GET = "air.get_function_pointer_visible_function_table"
STOP = "airlean.function_table_entry_not_set"
_DEFINE = re.compile(r"^define [^@\n]*@([\w.$]+)\(", re.M)
_LABEL = re.compile(r"^([\w.$-]+):")


def _split_top(s: str) -> list:
    """`s` split at the commas outside brackets."""
    out, depth, cur = [], 0, []
    for ch in s:
        if ch in "([{<":
            depth += 1
        elif ch in ")]}>":
            depth -= 1
        if ch == "," and depth == 0:
            out.append("".join(cur).strip())
            cur = []
        else:
            cur.append(ch)
    if "".join(cur).strip():
        out.append("".join(cur).strip())
    return out


def _fn_type(ptr_ty: str) -> tuple:
    """(return type, [parameter types]) of a function pointer type `RET (P, ...)*`."""
    t = ptr_ty.strip()
    if not t.endswith(")*"):
        raise Unsupported(f"function table call through {ptr_ty}")
    t = t[:-1]
    depth = 0
    for i in range(len(t) - 1, -1, -1):
        depth += t[i] == ")"
        depth -= t[i] == "("
        if depth == 0:
            return t[:i].strip(), _split_top(t[i + 1:-1])
    raise Unsupported(f"function table call through {ptr_ty}")


def _params(define_line: str) -> list:
    """The parameter texts of a `define` line."""
    body = define_line[define_line.index("(", define_line.index("@")) + 1:]
    depth, end = 1, 0
    for i, ch in enumerate(body):
        depth += ch == "("
        depth -= ch == ")"
        if depth == 0:
            end = i
            break
    return _split_top(body[:end])


def _kernel_tables(text: str, kernel: str, params: list) -> dict:
    """Parameter name -> (buffer index, metadata node) of the kernel's visible function table
    parameters, from its `!air.kernel` metadata."""
    md = dict(re.findall(r"^(![0-9]+) = (?:distinct )?!\{(.*)\}$", text, re.M))
    m = re.search(r"^!air\.kernel = !\{(.*)\}$", text, re.M)
    for node in (m.group(1).split(", ") if m else ()):
        parts = _split_top(md.get(node.strip(), ""))
        if len(parts) < 3 or not re.search(rf"@{re.escape(kernel)}$", parts[0]):
            continue
        out = {}
        for arg in _split_top(md.get(parts[2].strip(), "")):
            a = re.match(r'i32 (\d+), !"air\.visible_function_table", !"air\.location_index", i32 (\d+),',
                         md.get(arg.strip(), ""))
            if a and int(a.group(1)) < len(params):
                out[params[int(a.group(1))].split()[-1]] = (int(a.group(2)), arg.strip())
        return out
    return {}


def _strip_comment(line: str) -> str:
    in_str = False
    for i, ch in enumerate(line):
        if ch == '"':
            in_str = not in_str
        elif ch == ';' and not in_str:
            return line[:i]
    return line


def _uses(body: list, name: str) -> list:
    pat = re.compile(re.escape(name) + r"(?![\w.$])")
    return [i for i, line in enumerate(body) if pat.search(_strip_comment(line))]


def devirtualize(text: str, kernel: str, tables: list) -> tuple:
    """(text, callees): the module `text` with the kernel's calls through the visible function
    tables `tables` (the dispatch's `function_tables`: {index, size, entries}) made direct, and
    {function name: (return type, [parameter types])} of the functions it now calls. Unsupported
    when a recorded entry is not a function name."""
    by_index = {}
    for t in tables:
        entries = t.get("entries")
        if not isinstance(entries, list) or len(entries) != t.get("size") or \
                not all(e is None or (isinstance(e, str) and re.fullmatch(r"[\w.$]+", e)) for e in entries):
            raise Unsupported(f"visible function table at buffer({t.get('index')}): its entries")
        by_index[t.get("index")] = entries
    lines = text.split("\n")
    start = next((i for i, line in enumerate(lines)
                  if line.startswith("define ") and re.search(rf"@{re.escape(kernel)}\(", line)), None)
    if start is None or GET not in text:
        return text, {}
    end = next(i for i in range(start, len(lines)) if lines[i] == "}")
    params = _params(lines[start])
    tparams = _kernel_tables(text, kernel, params)
    body = lines[start + 1:end]
    # an unnamed entry block is numbered after the unnamed parameters
    entry = str(sum(bool(re.fullmatch(r"%\d+", p.split()[-1])) for p in params))
    callees, n = {}, 0
    get = re.compile(rf"^\s*(%[\w.$]+) = (?:tail )?call i8\* @{re.escape(GET)}\(.*?(%[\w.$]+), i32 ([\w%.$-]+)\)")
    while True:
        site = None
        for i, line in enumerate(body):
            g = get.match(line)
            if not g or g.group(2) not in tparams or tparams[g.group(2)][0] not in by_index:
                continue
            site = _site(body, i, g)
            if site is not None:
                break
        if site is None:
            break
        gi, casts, calls, index = site
        entries = by_index[tparams[get.match(body[gi]).group(2)][0]]
        # the pointer stays defined, as null: numbered values must stay numbered in order
        body[gi] = re.sub(r"=.*$", "= bitcast i8* null to i8*", body[gi])
        for ci, cast_name in sorted(calls, reverse=True):
            ret, ps = _fn_type(re.search(r" to (.*)$", _strip_comment(body[casts[cast_name]]).rstrip()).group(1))
            body, _ = _direct(body, ci, cast_name, index, entries, ret, n, entry)
            n += 1
            for e in set(filter(None, entries)):
                if callees.setdefault(e, (ret, ps)) != (ret, ps):
                    raise Unsupported(f"{e} is called with two types through function tables")
    if not n:
        return text, {}
    for name, (_index, node) in tparams.items():
        # a table the kernel no longer reads: unused, as the evaluators' setup needs
        if not _uses(body, name):
            lines = [re.sub(r'(, !"air\.visible_function_table")', r'\1, !"air.arg_unused"', ln)
                     if ln.startswith(node + " = ") else ln for ln in lines]
    defined = set(_DEFINE.findall(text))
    decls = ["", f"declare void @{STOP}()"]
    for name, (ret, ps) in sorted(callees.items()):
        if name not in defined and not re.search(rf"^declare [^@\n]*@{re.escape(name)}\(", text, re.M):
            decls.append(f"declare {ret} @{name}({', '.join(ps)})")
    # after the kernel: the metadata at the end is read by position
    return "\n".join(lines[:start + 1] + body + lines[end:end + 1] + decls + lines[end + 1:]), callees


def _site(body: list, gi: int, g) -> tuple | None:
    """(the get call's index, {cast name: its index}, [(call index, cast name)], the index
    operand) when the pointer the get call returns is used only by bitcasts used only as
    callees; else None."""
    x = g.group(1)
    casts, calls = {}, []
    for j in _uses(body, x):
        if j == gi:
            continue
        c = re.match(rf"^\s*(%[\w.$]+) = bitcast i8\* {re.escape(x)} to (.*\)\*)$",
                     _strip_comment(body[j]).rstrip())
        if not c:
            return None
        casts[c.group(1)] = j
    for y, j0 in casts.items():
        for j in _uses(body, y):
            if j == j0:
                continue
            code = _strip_comment(body[j])
            if not re.match(rf"^\s*(%[\w.$]+ = )?(?:tail |notail )?call .*?{re.escape(y)}\(", code) or \
                    len(re.findall(re.escape(y) + r"(?![\w.$])", code)) != 1:
                return None
            calls.append((j, y))
    return (gi, casts, calls, g.group(3)) if calls else None


def _direct(body: list, ci: int, callee: str, index: str, entries: list, ret: str, n: int,
            entry: str) -> tuple:
    """`body` with the call at `ci` through `callee` split into a switch on `index` over the set
    `entries`, each a direct call; and how many lines it added. `entry`: the entry block's
    implicit label."""
    line = _strip_comment(body[ci])
    m = re.match(rf"^(\s*)(%[\w.$]+) = (.*){re.escape(callee)}\((.*)$", line) or \
        re.match(rf"^(\s*)()(.*){re.escape(callee)}\((.*)$", line)
    ind, res, head, tail = m.groups()
    p = f"vft{n}"
    cases = [(k, e) for k, e in enumerate(entries) if e is not None]
    if res and not cases:
        raise Unsupported("a visible function table call with no entry set")
    head_label = entry
    for j in range(ci, -1, -1):
        lm = _LABEL.match(body[j])
        if lm:
            head_label = lm.group(1)
            break
    new = [f"  switch i32 {index}, label %{p}.unset [ "
           + " ".join(f"i32 {k}, label %{p}.c{k}" for k, _ in cases) + " ]"]
    for k, e in cases:
        new += [f"{p}.c{k}:", f"{ind}{f'%{p}.r{k} = ' if res else ''}{head}@{e}({tail}",
                f"  br label %{p}.join"]
    new += [f"{p}.unset:", f"  call void @{STOP}()", "  unreachable", f"{p}.join:"]
    if res and cases:
        new.append(f"  {res} = phi {ret} " + ", ".join(f"[ %{p}.r{k}, %{p}.c{k} ]" for k, _ in cases))
    rest = body[ci + 1:]
    if head_label is not None:
        # the block's successors now come from the join block
        old = re.compile(rf"(\[ [^\]]*, )%{re.escape(head_label)}( \])")
        rest_all = [old.sub(rf"\1%{p}.join\2", ln) if " phi " in ln else ln for ln in body[:ci] + rest]
        before, rest = rest_all[:ci], rest_all[ci:]
    else:
        before = body[:ci]
    return before + new + rest, len(new) - 1


def check_called(text: str, called: dict) -> None:
    """Unsupported unless each function a function table call now calls (name -> (return type,
    parameter types)) is defined in `text` with that type."""
    for n, (ret, ps) in called.items():
        m = re.search(rf"^define ([^@\n]*)@{re.escape(n)}\(.*$", text, re.M)
        if not m:
            raise Unsupported(f"function table entry {n} is not defined in the linked AIR")
        got = _params(m.group(0))
        if not m.group(1).rstrip().endswith(" " + ret) and m.group(1).strip() != ret or len(got) != len(ps) \
                or any(not re.match(rf"{re.escape(t)}(?: (?!addrspace|\*)|$)", g) for t, g in zip(ps, got)):
            raise Unsupported(f"function table entry {n} has another type than the call's")
