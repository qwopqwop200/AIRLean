"""AIR text trimmed to what one kernel uses, and runs of a byte value: the tests' reference for
what Lean parses of a kernel (lean/AIRLean/IR/Kernel.lean, `Kernel.parseKernel`; differential test
tests/lean/test_lean_kernel.py), and the text of the committed leandiff cases (tests/leandiff.py) and
of the symbolic stage's reference (tests/symb_ref/lean.py). Python gave the Lean callers this
trimmed text before Lean parsed the kernel itself."""
from __future__ import annotations

import re

_DEFINE = re.compile(r'define (.*?)@("(?:[^"\\]|\\.)*"|[-\w$.]+)\((.*)\{\s*$')
_LINKAGE = re.compile(r"\b(private|internal|available_externally|linkonce_odr|linkonce|weak_odr|"
                      r"weak|common|appending|extern_weak|external)\s+")
_DECLARE = re.compile(r'declare .*?@("(?:[^"\\]|\\.)*"|[-\w$.]+)\(')
_ATTRS = re.compile(r"attributes #(\d+) = ")
_MD_DEF = re.compile(r"^!(\d+) = ")
_MD_REF = re.compile(r"!(\d+)\b")
_ABS_PATH = re.compile(r"/(?:Users|home|private|var|tmp|opt)/[^\"'\s]*")


def trim_air(text: str, kernel: str, keep: set) -> str:
    """`text` with what `kernel` does not use blanked out, line numbers kept: comment lines,
    the other kernels in !air.kernel, the metadata nodes nothing left refers to, the bodies of
    functions not in `keep` (a declaration stays where something left names the function),
    and absolute paths in source_filename and metadata (to their file names). The case replay
    checks that the interpreter sees the same kernel in the result."""
    lines = ["" if ln.startswith(";") else ln for ln in text.split("\n")]
    pat = re.compile(r"^!(\d+) = !\{[^@]*@" + re.escape(_quote(kernel)) + r"[,}]")
    knode = next((m.group(1) for ln in lines if (m := pat.match(ln))), None)
    if knode is not None:
        lines = [f"!air.kernel = !{{!{knode}}}" if ln.startswith("!air.kernel = ") else ln
                 for ln in lines]
    i = 0
    while i < len(lines):
        m = _DEFINE.match(lines[i])
        if m and m.group(2).strip('"') not in keep:
            head = _LINKAGE.sub("", m.group(1), count=1)
            sig = re.sub(r"\s+!\w+ !\d+", "", m.group(3)).rstrip()
            sig = re.sub(r'\s+(section "[^"]*"|comdat(\([^)]*\))?|personality .*)', "", sig)
            lines[i] = f"declare {head}@{m.group(2)}({sig}"
            j = i + 1
            while lines[j] != "}":
                lines[j] = ""
                j += 1
            lines[j] = ""
            i = j
        i += 1
    defs = {m.group(1): k for k, ln in enumerate(lines) if (m := _MD_DEF.match(ln))}
    seen, mdlines = set(), set(defs.values())
    work = [r for k, ln in enumerate(lines) if k not in mdlines for r in _MD_REF.findall(ln)]
    while work:
        r = work.pop()
        if r in seen or r not in defs:
            continue
        seen.add(r)
        work += _MD_REF.findall(lines[defs[r]].split(" = ", 1)[1])
    for r, k in defs.items():
        if r not in seen:
            lines[k] = ""
    declared = {k: m.group(1) for k, ln in enumerate(lines) if (m := _DECLARE.match(ln))}
    rest = "\n".join(ln for k, ln in enumerate(lines) if k not in declared)
    for k, name in declared.items():
        if not re.search("@" + re.escape(name) + r"(?![-\w$.])", rest):
            lines[k] = ""
    groups = {m.group(1): k for k, ln in enumerate(lines) if (m := _ATTRS.match(ln))}
    used = set(re.findall(r"#(\d+)\b", "\n".join(ln for k, ln in enumerate(lines)
                                                  if k not in groups.values())))
    for g, k in groups.items():
        if g not in used:
            lines[k] = ""
    return "\n".join(_ABS_PATH.sub(lambda m: m.group(0).rsplit("/", 1)[-1], ln)
                     if ln.startswith(("source_filename", "!")) else ln for ln in lines)


def _quote(name: str) -> str:
    return name if re.fullmatch(r"[-\w$.]+", name) else f'"{name}"'


def ranges(state: bytes, s: int) -> list:
    """The runs `[lo, hi)` of byte value `s` in `state` (`symb.lean`)."""
    import numpy as np
    k = (state if hasattr(state, "count") else bytes(state)).count(s)   # the usual cases without a pass over a large buffer
    if k == 0:
        return []
    if k == len(state):
        return [[0, k]]
    m = np.frombuffer(state, np.uint8) == s
    edges = np.flatnonzero(np.diff(m.astype(np.int8), prepend=0, append=0))
    return edges.reshape(-1, 2).tolist()
