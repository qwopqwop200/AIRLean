"""Shipped scalar CPU LLVM-IR (clang/swiftc/rustc) normalizer into AIRLean LLVM 14 typed-pointer IR."""
from __future__ import annotations

import re
import shutil
import subprocess
import tempfile
from dataclasses import dataclass
from pathlib import Path
from typing import Literal

SourceLang = Literal["c", "cpp", "swift", "rust"]

_SKIP_PREFIXES = ("source_filename", "target datalayout", "target triple", "attributes #", "!", ";", "declare ")
_DEFINE_RE = re.compile(
    r"^define\s+(?:(?:dso_local|internal|private|weak|weak_odr|linkonce|linkonce_odr|"
    r"external|hidden|protected|local_unnamed_addr|unnamed_addr|ccc|fastcc|swiftcc|"
    r"noundef|zeroext|signext|inreg|noalias|nonnull)\s+)*"
    r"(?P<ret>[A-Za-z0-9_<>{}*\[\]\s]+?)\s+@(?P<name>[^\s(]+)\((?P<params>.*)\)(?P<tail>.*)$"
)
_PTR_ARG = r"(?P<pty>ptr|[A-Za-z0-9_<>{}*\[\]\s]+?\*)\s+(?P<ptr>%[^\s,]+|@[^\s,]+|null|undef|poison)"
_GEP_RE = re.compile(
    r"^(?:\s*(?P<dst>%[^\s=]+)\s*=\s*)?getelementptr\s+(?:(?:inbounds|nuw|nsw)\s+)*(?P<ty>[^,]+),\s*"
    r"(?P<pty>ptr|[A-Za-z0-9_<>{}*\[\]\s]+?\*)\s+(?P<base>%[^\s,]+|@[^\s,]+|null|undef|poison)(?P<idxs>.*)$"
)
_LOAD_RE = re.compile(rf"^\s*(?P<dst>%[^\s=]+)\s*=\s*load\s+(?:volatile\s+)?(?P<ty>[^,]+),\s*{_PTR_ARG}(?P<rest>.*)$")
_STORE_RE = re.compile(rf"^\s*store\s+(?:volatile\s+)?(?P<ty>[^,]+?)\s+(?P<val>[^,]+),\s*{_PTR_ARG}(?P<rest>.*)$")
_ALLOCA_RE = re.compile(r"^\s*(?P<dst>%[^\s=]+)\s*=\s*alloca\s+(?P<ty>[^,]+?)(?:,\s*.*)?$")
_PARAM_ATTR_RE = re.compile(
    r"\b(?:noundef|nocapture|nonnull|readonly|writeonly|readnone|noalias|nofree|nosync|willreturn|"
    r"signext|zeroext|inreg|returned|immarg|byval|sret|nest|swiftself|swifterror|writable|"
    r"dead_on_unwind|dead_on_return)\b"
    r"|\b(?:dereferenceable|dereferenceable_or_null|align|alignstack|captures|initializes|range|memory)\s*\([^)]*\)"
    r"|\balign\s+\d+"
)
_TRAILING_META_RE = re.compile(r",\s*![A-Za-z0-9_.-]+\s+![A-Za-z0-9_.-]+")
_ATTR_GROUP_REF_RE = re.compile(r"\s+#\d+\b")
_INST_FLAG_RE = re.compile(r"\b(?:disjoint|nneg|samesign)\s+")


@dataclass(frozen=True)
class NormalizedFunction:
    name: str
    ret_type: str
    params: list[tuple[str, str]]
    ir_text: str


@dataclass(frozen=True)
class NormalizedModule:
    ir_text: str
    functions: list[NormalizedFunction]


def _clean_param(param_str: str) -> tuple[str, str]:
    s = re.sub(r"\s+", " ", _PARAM_ATTR_RE.sub("", param_str).strip())
    m = re.match(r"^(?P<ty>.+?)\s+(?P<name>%[^\s]+)$", s)
    return (m.group("ty").strip(), m.group("name").strip()) if m else (s, "")


def _split_commas(text: str) -> list[str]:
    parts, cur, depth = [], [], 0
    for ch in text:
        if ch in "([{<":
            depth += 1
        elif ch in ")]}>":
            depth = max(0, depth - 1)
        if ch == "," and depth == 0:
            if (p := "".join(cur).strip()):
                parts.append(p)
            cur = []
        else:
            cur.append(ch)
    if (tail := "".join(cur).strip()):
        parts.append(tail)
    return parts


def _strip_meta(line: str) -> str:
    return _TRAILING_META_RE.sub("", line.split(";", 1)[0].rstrip()).rstrip()


def _typed_ptr(elem_ty: str, addrspace: int) -> str:
    e = elem_ty.strip()
    return f"{e}*" if addrspace == 0 else f"{e} addrspace({addrspace})*"


def _infer_ptr_types(
    params: list[tuple[str, str]], body_lines: list[str], *, promote_device_addrspace: bool
) -> dict[str, tuple[str, int]]:
    default_as = 1 if promote_device_addrspace else 0
    inferred: dict[str, tuple[str, int]] = {nm: ("i8", default_as) for ty, nm in params if ty == "ptr" and nm}
    for _ in range(4):
        for raw in body_lines:
            line = _strip_meta(raw)
            if (m := _ALLOCA_RE.match(line)):
                inferred[m.group("dst")] = (m.group("ty").strip(), 0)
            elif (m := _GEP_RE.match(line)):
                ty, base, dst = m.group("ty").strip(), m.group("base").strip(), m.group("dst")
                bas = inferred[base][1] if base in inferred else default_as
                if (base in inferred and inferred[base][0] == "i8") or (base not in inferred and base.startswith("%")):
                    inferred[base] = (ty, bas)
                if dst:
                    inferred[dst] = (ty, bas)
            elif (m := _LOAD_RE.match(line)) or (m := _STORE_RE.match(line)):
                ty, ptr = m.group("ty").strip(), m.group("ptr").strip()
                if ptr in inferred and inferred[ptr][0] == "i8":
                    inferred[ptr] = (ty, inferred[ptr][1])
                elif ptr not in inferred and ptr.startswith("%"):
                    inferred[ptr] = (ty, default_as)
    return inferred


def _rewrite_line(raw: str, ptr_types: dict[str, tuple[str, int]]) -> str:
    line = _strip_meta(raw)
    if not line.strip():
        return ""
    if line.strip().endswith(":"):
        return line.strip()
    line = _ATTR_GROUP_REF_RE.sub("", _INST_FLAG_RE.sub("", line))
    if (m := _GEP_RE.match(line)):
        ty, base = m.group("ty").strip(), m.group("base").strip()
        et, asp = ptr_types.get(base, (ty, 1))
        inb = "inbounds " if "inbounds" in line.split("getelementptr", 1)[1].split(",", 1)[0] else ""
        lhs = f"{m.group('dst')} = " if m.group("dst") else ""
        return f"  {lhs}getelementptr {inb}{ty}, {_typed_ptr(et, asp)} {base}{m.group('idxs').rstrip()}"
    if (m := _LOAD_RE.match(line)):
        ty, ptr = m.group("ty").strip(), m.group("ptr").strip()
        et, asp = ptr_types.get(ptr, (ty, 1))
        return f"  {m.group('dst')} = load {ty}, {_typed_ptr(et, asp)} {ptr}{m.group('rest').rstrip()}"
    if (m := _STORE_RE.match(line)):
        ty, ptr = m.group("ty").strip(), m.group("ptr").strip()
        et, asp = ptr_types.get(ptr, (ty, 1))
        return f"  store {ty} {m.group('val').strip()}, {_typed_ptr(et, asp)} {ptr}{m.group('rest').rstrip()}"
    if "call " in line:
        line = re.sub(r"\s{2,}", " ", _PARAM_ATTR_RE.sub("", line))
    return "  " + line.strip()


def _emit_kernel_metadata(fns: list[NormalizedFunction]) -> list[str]:
    if not fns:
        return []
    lines = ["", "!air.kernel = !{" + ", ".join(f"!{i}" for i in range(len(fns))) + "}"]
    next_id, fn_nodes, arg_nodes = len(fns), [], []
    for idx, fn in enumerate(fns):
        arg_refs, buf_loc = [], 0
        for p_idx, (pty, pname) in enumerate(fn.params):
            aid = next_id
            next_id += 1
            cname = pname.lstrip("%") or f"arg{p_idx}"
            if pty.endswith("*"):
                arg_nodes.append(
                    f'!{aid} = !{{i32 {p_idx}, !"air.buffer", !"air.location_index", i32 {buf_loc}, '
                    f'i32 1, !"air.read_write", !"air.address_space", i32 1, !"air.arg_name", !"{cname}"}}'
                )
                buf_loc += 1
            else:
                arg_nodes.append(f'!{aid} = !{{i32 {p_idx}, !"air.arg_name", !"{cname}"}}')
            arg_refs.append(f"!{aid}")
        args_id = next_id
        next_id += 1
        arg_nodes.append(f"!{args_id} = !{{" + ", ".join(arg_refs) + "}")
        sig = ", ".join(p[0] for p in fn.params)
        fn_nodes.append(f"!{idx} = !{{{fn.ret_type} ({sig})* @{fn.name}, !{args_id}, !{args_id}}}")
    return lines + fn_nodes + arg_nodes


def normalize_cpu_ir(
    ir_text: str, *, promote_device_addrspace: bool = True, emit_kernel_metadata: bool = True
) -> NormalizedModule:
    raw_lines = ir_text.splitlines()
    out_blocks: list[str] = []
    norm_fns: list[NormalizedFunction] = []
    i, n = 0, len(raw_lines)
    while i < n:
        s = raw_lines[i].strip()
        if not s or s.startswith(_SKIP_PREFIXES) or not (m := _DEFINE_RE.match(s)):
            i += 1
            continue
        ret_ty = _PARAM_ATTR_RE.sub("", m.group("ret")).strip()
        fn_name = m.group("name").strip().strip('"')
        parsed_params = [_clean_param(p) for p in _split_commas(m.group("params"))]
        body: list[str] = []
        i += 1
        while i < n and raw_lines[i].strip() != "}":
            body.append(raw_lines[i])
            i += 1
        i += 1
        ptys = _infer_ptr_types(parsed_params, body, promote_device_addrspace=promote_device_addrspace)
        def_as = 1 if promote_device_addrspace else 0
        tparams = [
            (_typed_ptr(*ptys.get(nm, ("i8", def_as))), nm) if ty == "ptr" else (ty, nm)
            for ty, nm in parsed_params
        ]
        fn_lines = [f"define {ret_ty} @{fn_name}(" + ", ".join(f"{ty} {nm}".strip() for ty, nm in tparams) + ") {"]
        first = next((ln.strip() for ln in body if ln.strip()), "")
        if first and not first.endswith(":"):
            fn_lines.append("entry:")
        fn_lines.extend(r for bl in body if (r := _rewrite_line(bl, ptys)))
        fn_lines.append("}")
        fn_text = "\n".join(fn_lines)
        out_blocks.append(fn_text)
        norm_fns.append(NormalizedFunction(name=fn_name, ret_type=ret_ty, params=tparams, ir_text=fn_text))
    full = ["\n\n".join(out_blocks)] if out_blocks else []
    if emit_kernel_metadata and norm_fns:
        full.extend(_emit_kernel_metadata(norm_fns))
    return NormalizedModule(ir_text="\n".join(full) + "\n", functions=norm_fns)


def compile_to_air_ir(
    source_path: str | Path,
    *,
    lang: SourceLang = "c",
    opt_level: str = "-O1",
    promote_device_addrspace: bool = True,
    emit_kernel_metadata: bool = True,
    timeout_s: float = 30.0,
) -> NormalizedModule:
    src = Path(source_path).resolve()
    with tempfile.TemporaryDirectory(prefix="airlean_cpuir_") as td:
        ll_path = Path(td) / "out.ll"
        cmds: dict[str, tuple[str, list[str]]] = {
            "c": ("clang", ["-S", "-emit-llvm", opt_level, str(src), "-o", str(ll_path)]),
            "cpp": ("clang++", ["-S", "-emit-llvm", opt_level, str(src), "-o", str(ll_path)]),
            "swift": ("swiftc", ["-emit-ir", "-O", str(src), "-o", str(ll_path)]),
            "rust": ("rustc", ["--crate-type=lib", "--emit=llvm-ir", "-C", "opt-level=1", str(src), "-o", str(ll_path)]),
        }
        if lang not in cmds:
            raise ValueError(f"Unsupported language: {lang}")
        bin_name, argv = cmds[lang]
        compiler = shutil.which(bin_name)
        if compiler is None:
            raise FileNotFoundError(f"Compiler for `{lang}` not found on PATH")
        proc = subprocess.run([compiler, *argv], capture_output=True, text=True, timeout=timeout_s)
        if proc.returncode != 0:
            raise RuntimeError(f"Compiler failed ({lang}):\n{proc.stderr}")
        return normalize_cpu_ir(
            ll_path.read_text(encoding="utf-8"),
            promote_device_addrspace=promote_device_addrspace,
            emit_kernel_metadata=emit_kernel_metadata,
        )
