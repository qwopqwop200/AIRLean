"""Shipped scalar CPU LLVM-IR (`clang -emit-llvm` / `swiftc` / `rustc`) normalizer.

Lowers modern opaque-pointer CPU LLVM IR (LLVM 15–20) into AIRLean's LLVM 14 typed-pointer
AIR text format accepted by `AIRLean.IR.Parse.parseModule`, enabling formal GPU-vs-CPU IR
equivalence checking without requiring an external compiler plugin:

* Infers concrete pointee types for opaque `ptr` SSA values and parameters from
  `getelementptr`, `load`, `store`, and `alloca` uses.
* Promotes device buffer pointer parameters to `addrspace(1)` (matching Metal `device T*`)
  while preserving stack `alloca` pointers in `addrspace(0)`.
* Strips CPU-only target headers, attribute groups (`#N`), parameter/return/call attributes
  (`noundef`, `nocapture`, `nonnull`, `dereferenceable(...)`, `align N`, `memory(...)`, etc.),
  LLVM 17+ instruction flags (`disjoint`, `nneg`, `samesign`), and trailing metadata (`!dbg`,
  `!tbaa`, `!alias.scope`, `!noalias`, `!range`).
* Optionally synthesizes `!air.kernel` metadata so normalized CPU reference functions can be
  inspected alongside Metal AIR kernels by AIRLean's Lean IR parser and equivalence checkers.
"""
from __future__ import annotations

import re
import shutil
import subprocess
import tempfile
from dataclasses import dataclass
from pathlib import Path
from typing import Literal

SourceLang = Literal["c", "cpp", "swift", "rust"]

_SKIP_TOP_LEVEL_PREFIXES = (
    "source_filename",
    "target datalayout",
    "target triple",
    "attributes #",
    "!",
    ";",
)

_DEFINE_RE = re.compile(
    r"^define\s+(?:(?:dso_local|internal|private|weak|weak_odr|linkonce|linkonce_odr|"
    r"external|hidden|protected|local_unnamed_addr|unnamed_addr|ccc|fastcc|swiftcc|"
    r"noundef|zeroext|signext|inreg|noalias|nonnull)\s+)*"
    r"(?P<ret>[A-Za-z0-9_<>{}*\[\]\s]+?)\s+@(?P<name>[^\s(]+)\((?P<params>.*)\)(?P<tail>.*)$"
)

_GEP_RE = re.compile(
    r"^(?:\s*(?P<dst>%[^\s=]+)\s*=\s*)?getelementptr\s+(?:(?:inbounds|nuw|nsw)\s+)*"
    r"(?P<ty>[^,]+),\s*(?P<pty>ptr|[A-Za-z0-9_<>{}*\[\]\s]+?\*)\s+(?P<base>%[^\s,]+|@[^\s,]+|null|undef|poison)"
    r"(?P<idxs>.*)$"
)

_LOAD_RE = re.compile(
    r"^\s*(?P<dst>%[^\s=]+)\s*=\s*load\s+(?:volatile\s+)?(?P<ty>[^,]+),\s*"
    r"(?P<pty>ptr|[A-Za-z0-9_<>{}*\[\]\s]+?\*)\s+(?P<ptr>%[^\s,]+|@[^\s,]+|null|undef|poison)(?P<rest>.*)$"
)

_STORE_RE = re.compile(
    r"^\s*store\s+(?:volatile\s+)?(?P<ty>[^,]+?)\s+(?P<val>[^,]+),\s*"
    r"(?P<pty>ptr|[A-Za-z0-9_<>{}*\[\]\s]+?\*)\s+(?P<ptr>%[^\s,]+|@[^\s,]+|null|undef|poison)(?P<rest>.*)$"
)

_ALLOCA_RE = re.compile(
    r"^\s*(?P<dst>%[^\s=]+)\s*=\s*alloca\s+(?P<ty>[^,]+?)(?:,\s*.*)?$"
)

_PARAM_ATTR_WORDS = (
    r"noundef|nocapture|nonnull|readonly|writeonly|readnone|noalias|nofree|nosync|"
    r"willreturn|signext|zeroext|inreg|returned|immarg|byval|sret|nest|swiftself|"
    r"swifterror|writable|dead_on_unwind|dead_on_return"
)
_PARAM_ATTR_RE = re.compile(
    rf"\b(?:{_PARAM_ATTR_WORDS})\b"
    r"|\b(?:dereferenceable|dereferenceable_or_null|align|alignstack|captures|initializes|range)\s*\([^)]*\)"
    r"|\balign\s+\d+"
    r"|\bmemory\s*\([^)]*\)"
)

_TRAILING_META_RE = re.compile(r",\s*![A-Za-z0-9_.-]+\s+![A-Za-z0-9_.-]+")
_ATTR_GROUP_REF_RE = re.compile(r"\s+#\d+\b")
_INST_FLAG_RE = re.compile(r"\b(?:disjoint|nneg|samesign)\s+")


@dataclass(frozen=True)
class NormalizedFunction:
    """Metadata for one normalized CPU function."""

    name: str
    ret_type: str
    params: list[tuple[str, str]]
    ir_text: str


@dataclass(frozen=True)
class NormalizedModule:
    """Result of normalizing CPU LLVM IR into AIRLean-compatible LLVM 14 typed-pointer IR."""

    ir_text: str
    functions: list[NormalizedFunction]


def _clean_param_tokens(param_str: str) -> tuple[str, str]:
    """Extract `(type_str, %name)` from one LLVM function parameter declaration."""
    s = _PARAM_ATTR_RE.sub("", param_str).strip()
    s = re.sub(r"\s+", " ", s)
    m = re.match(r"^(?P<ty>.+?)\s+(?P<name>%[^\s]+)$", s)
    if m:
        return m.group("ty").strip(), m.group("name").strip()
    return s, ""


def _split_top_level_commas(text: str) -> list[str]:
    parts: list[str] = []
    cur: list[str] = []
    depth = 0
    for ch in text:
        if ch in "([{<":
            depth += 1
            cur.append(ch)
        elif ch in ")]}>":
            depth = max(0, depth - 1)
            cur.append(ch)
        elif ch == "," and depth == 0:
            part = "".join(cur).strip()
            if part:
                parts.append(part)
            cur = []
        else:
            cur.append(ch)
    tail = "".join(cur).strip()
    if tail:
        parts.append(tail)
    return parts


def _strip_trailing_metadata(line: str) -> str:
    # Strip comments and trailing metadata attachments (`!dbg !12`, `!tbaa !5`, etc.)
    no_comment = line.split(";", 1)[0].rstrip()
    return _TRAILING_META_RE.sub("", no_comment).rstrip()


def _typed_ptr(elem_ty: str, addrspace: int) -> str:
    elem = elem_ty.strip()
    if addrspace == 0:
        return f"{elem}*"
    return f"{elem} addrspace({addrspace})*"


def _infer_ptr_types(
    params: list[tuple[str, str]],
    body_lines: list[str],
    *,
    promote_device_addrspace: bool,
) -> dict[str, tuple[str, int]]:
    """Infer `(pointee_type, addrspace)` for every opaque `ptr` parameter and SSA value."""
    inferred: dict[str, tuple[str, int]] = {}
    default_as = 1 if promote_device_addrspace else 0

    for pty, pname in params:
        if pty == "ptr" and pname:
            inferred[pname] = ("i8", default_as)

    # Multi-pass inference: alloca -> gep -> load/store
    for _ in range(4):
        for raw in body_lines:
            line = _strip_trailing_metadata(raw)
            m_alloca = _ALLOCA_RE.match(line)
            if m_alloca:
                inferred[m_alloca.group("dst")] = (m_alloca.group("ty").strip(), 0)
                continue
            m_gep = _GEP_RE.match(line)
            if m_gep:
                ty = m_gep.group("ty").strip()
                base = m_gep.group("base").strip()
                dst = m_gep.group("dst")
                base_as = inferred[base][1] if base in inferred else default_as
                if base in inferred and inferred[base][0] == "i8":
                    inferred[base] = (ty, base_as)
                elif base not in inferred and base.startswith("%"):
                    inferred[base] = (ty, base_as)
                if dst:
                    inferred[dst] = (ty, base_as)
                continue
            m_load = _LOAD_RE.match(line)
            if m_load:
                ty = m_load.group("ty").strip()
                ptr = m_load.group("ptr").strip()
                if ptr in inferred and inferred[ptr][0] == "i8":
                    inferred[ptr] = (ty, inferred[ptr][1])
                elif ptr not in inferred and ptr.startswith("%"):
                    inferred[ptr] = (ty, default_as)
                continue
            m_store = _STORE_RE.match(line)
            if m_store:
                ty = m_store.group("ty").strip()
                ptr = m_store.group("ptr").strip()
                if ptr in inferred and inferred[ptr][0] == "i8":
                    inferred[ptr] = (ty, inferred[ptr][1])
                elif ptr not in inferred and ptr.startswith("%"):
                    inferred[ptr] = (ty, default_as)
                continue
    return inferred


def _rewrite_body_line(raw: str, ptr_types: dict[str, tuple[str, int]]) -> str:
    """Rewrite one LLVM instruction line into AIRLean's LLVM 14 typed-pointer subset."""
    line = _strip_trailing_metadata(raw)
    if not line.strip():
        return ""
    stripped = line.strip()
    if stripped.endswith(":"):
        # Basic block label
        return stripped

    # Strip LLVM 17+ extra flags (`disjoint`, `nneg`, `samesign`)
    line = _INST_FLAG_RE.sub("", line)
    line = _ATTR_GROUP_REF_RE.sub("", line)

    m_gep = _GEP_RE.match(line)
    if m_gep:
        dst = m_gep.group("dst")
        ty = m_gep.group("ty").strip()
        base = m_gep.group("base").strip()
        idxs = m_gep.group("idxs").rstrip()
        elem_ty, aspace = ptr_types.get(base, (ty, 1))
        inb = "inbounds " if "inbounds" in line.split("getelementptr", 1)[1].split(",", 1)[0] else ""
        lhs = f"{dst} = " if dst else ""
        return f"  {lhs}getelementptr {inb}{ty}, {_typed_ptr(elem_ty, aspace)} {base}{idxs}"

    m_load = _LOAD_RE.match(line)
    if m_load:
        dst = m_load.group("dst")
        ty = m_load.group("ty").strip()
        ptr = m_load.group("ptr").strip()
        rest = m_load.group("rest").rstrip()
        elem_ty, aspace = ptr_types.get(ptr, (ty, 1))
        return f"  {dst} = load {ty}, {_typed_ptr(elem_ty, aspace)} {ptr}{rest}"

    m_store = _STORE_RE.match(line)
    if m_store:
        ty = m_store.group("ty").strip()
        val = m_store.group("val").strip()
        ptr = m_store.group("ptr").strip()
        rest = m_store.group("rest").rstrip()
        elem_ty, aspace = ptr_types.get(ptr, (ty, 1))
        return f"  store {ty} {val}, {_typed_ptr(elem_ty, aspace)} {ptr}{rest}"

    # Strip call-site parameter attributes if any remain
    if "call " in line:
        line = _PARAM_ATTR_RE.sub("", line)
        line = re.sub(r"\s{2,}", " ", line)
        return "  " + line.strip()

    return "  " + line.strip()


def _emit_kernel_metadata(fns: list[NormalizedFunction]) -> list[str]:
    """Emit minimal `!air.kernel` metadata nodes so AIRLean recognizes normalized CPU functions."""
    if not fns:
        return []
    lines: list[str] = ["", "!air.kernel = !{" + ", ".join(f"!{i}" for i in range(len(fns))) + "}"]
    next_id = len(fns)
    fn_nodes: list[str] = []
    arg_nodes: list[str] = []
    for idx, fn in enumerate(fns):
        arg_refs: list[str] = []
        buf_loc = 0
        for p_idx, (pty, pname) in enumerate(fn.params):
            aid = next_id
            next_id += 1
            clean_name = pname.lstrip("%") or f"arg{p_idx}"
            if pty.endswith("*"):
                arg_nodes.append(
                    f'!{aid} = !{{i32 {p_idx}, !"air.buffer", !"air.location_index", i32 {buf_loc}, '
                    f'i32 1, !"air.read_write", !"air.address_space", i32 1, '
                    f'!"air.arg_name", !"{clean_name}"}}'
                )
                buf_loc += 1
            else:
                arg_nodes.append(
                    f'!{aid} = !{{i32 {p_idx}, !"air.arg_name", !"{clean_name}"}}'
                )
            arg_refs.append(f"!{aid}")
        args_id = next_id
        next_id += 1
        arg_nodes.append(f"!{args_id} = !{{" + ", ".join(arg_refs) + "}")
        fn_nodes.append(
            f"!{idx} = !{{void ({', '.join(p[0] for p in fn.params)})* @{fn.name}, !{args_id}, !{args_id}}}"
            if fn.ret_type == "void"
            else f"!{idx} = !{{{fn.ret_type} ({', '.join(p[0] for p in fn.params)})* @{fn.name}, !{args_id}, !{args_id}}}"
        )
    return lines + fn_nodes + arg_nodes


def normalize_cpu_ir(
    ir_text: str,
    *,
    promote_device_addrspace: bool = True,
    emit_kernel_metadata: bool = True,
) -> NormalizedModule:
    """Normalize scalar CPU LLVM IR (clang/swiftc/rustc) into AIRLean-parseable LLVM 14 AIR text."""
    raw_lines = ir_text.splitlines()
    out_blocks: list[str] = []
    norm_fns: list[NormalizedFunction] = []

    i = 0
    n = len(raw_lines)
    while i < n:
        line = raw_lines[i]
        s = line.strip()
        if not s or any(s.startswith(pref) for pref in _SKIP_TOP_LEVEL_PREFIXES):
            i += 1
            continue
        if s.startswith("declare "):
            i += 1
            continue
        m = _DEFINE_RE.match(s)
        if not m:
            i += 1
            continue

        ret_ty = _PARAM_ATTR_RE.sub("", m.group("ret")).strip()
        fn_name = m.group("name").strip().strip('"')
        raw_params = _split_top_level_commas(m.group("params"))
        parsed_params = [_clean_param_tokens(p) for p in raw_params]

        body_lines: list[str] = []
        i += 1
        while i < n and raw_lines[i].strip() != "}":
            body_lines.append(raw_lines[i])
            i += 1
        i += 1  # consume '}'

        ptr_types = _infer_ptr_types(
            parsed_params, body_lines, promote_device_addrspace=promote_device_addrspace
        )
        typed_params: list[tuple[str, str]] = []
        for pty, pname in parsed_params:
            if pty == "ptr":
                elem_ty, aspace = ptr_types.get(pname, ("i8", 1 if promote_device_addrspace else 0))
                typed_params.append((_typed_ptr(elem_ty, aspace), pname))
            else:
                typed_params.append((pty, pname))

        param_sig = ", ".join(f"{ty} {nm}".strip() for ty, nm in typed_params)
        fn_lines = [f"define {ret_ty} @{fn_name}({param_sig}) {{"]
        # Ensure entry block has an explicit label for AIRLean parser clarity
        first_non_empty = next((ln.strip() for ln in body_lines if ln.strip()), "")
        if first_non_empty and not first_non_empty.endswith(":"):
            fn_lines.append("entry:")
        for bl in body_lines:
            rewritten = _rewrite_body_line(bl, ptr_types)
            if rewritten:
                fn_lines.append(rewritten)
        fn_lines.append("}")
        fn_text = "\n".join(fn_lines)
        out_blocks.append(fn_text)
        norm_fns.append(
            NormalizedFunction(name=fn_name, ret_type=ret_ty, params=typed_params, ir_text=fn_text)
        )

    full_lines = ["\n\n".join(out_blocks)] if out_blocks else []
    if emit_kernel_metadata and norm_fns:
        full_lines.extend(_emit_kernel_metadata(norm_fns))
    return NormalizedModule(ir_text="\n".join(full_lines) + "\n", functions=norm_fns)


def compile_to_air_ir(
    source_path: str | Path,
    *,
    lang: SourceLang = "c",
    opt_level: str = "-O1",
    promote_device_addrspace: bool = True,
    emit_kernel_metadata: bool = True,
    timeout_s: float = 30.0,
) -> NormalizedModule:
    """Compile a C/C++/Swift/Rust source file to LLVM IR and normalize it for AIRLean."""
    src = Path(source_path).resolve()
    with tempfile.TemporaryDirectory(prefix="airlean_cpuir_") as td:
        ll_path = Path(td) / "out.ll"
        if lang == "c":
            compiler = shutil.which("clang")
            cmd = [compiler or "clang", "-S", "-emit-llvm", opt_level, str(src), "-o", str(ll_path)]
        elif lang == "cpp":
            compiler = shutil.which("clang++")
            cmd = [compiler or "clang++", "-S", "-emit-llvm", opt_level, str(src), "-o", str(ll_path)]
        elif lang == "swift":
            compiler = shutil.which("swiftc")
            cmd = [compiler or "swiftc", "-emit-ir", "-O", str(src), "-o", str(ll_path)]
        elif lang == "rust":
            compiler = shutil.which("rustc")
            cmd = [
                compiler or "rustc",
                "--crate-type=lib",
                "--emit=llvm-ir",
                "-C",
                "opt-level=1",
                str(src),
                "-o",
                str(ll_path),
            ]
        else:
            raise ValueError(f"Unsupported language: {lang}")

        if compiler is None:
            raise FileNotFoundError(f"Compiler for `{lang}` not found on PATH")
        proc = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout_s)
        if proc.returncode != 0:
            raise RuntimeError(f"Compiler failed ({lang}):\n{proc.stderr}")
        return normalize_cpu_ir(
            ll_path.read_text(encoding="utf-8"),
            promote_device_addrspace=promote_device_addrspace,
            emit_kernel_metadata=emit_kernel_metadata,
        )
