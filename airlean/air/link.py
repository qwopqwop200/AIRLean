"""Visible/linked function specialization, dynamic library stitching, and devirtualization."""
from __future__ import annotations

import base64
import binascii
import hashlib
import json
import os
import re
import struct
import tempfile
from pathlib import Path
from typing import Any

from ..dispatch import Dispatch
from .compile import _repo_out


def _compile_flags_for_options(opts: dict[str, Any] | None) -> tuple[str | None, bool, list[str]]:
    from airlean.engine.pipeline import compile_flags_for_options
    return compile_flags_for_options(opts or {})


def _under_system(path: Any) -> str | None:
    from airlean.engine.pipeline import _under_system as fn
    return fn(path)


def apple_air() -> bool:
    from airlean.engine.pipeline import apple_air as fn
    return fn()


# a function the kernel calls but does not define: `declare ... @NAME(...) ... section
# "air.externally_defined"`; a linked function's declaration is named "<function>.<marker>"
_EXTERNAL = re.compile(r'^declare [^@\n]*@(")?((?(1)[^"]+|[^(\s]+))(?(1)")\(.*section "air\.externally_defined"', re.M)


_DEFINED = re.compile(r"^define [^@\n]*@([\w.$]+)\(", re.M)


def _same_library(d: Dispatch, e: dict) -> bool:
    """Linked function entry `e` comes from the library of dispatch d's kernel."""
    if e.get("source") is not None:
        return e["source"] == d.source and (e.get("compile_options") or {}) == (d.compile_options or {})
    return bool(e.get("library_path")) and e.get("library_path") == d.library_path


def needs_link(d: Dispatch) -> bool:
    """True when dispatch `d` carries linked functions, visible function tables, or dynamic libraries."""
    ex = d.extra or {}
    return bool(ex.get("linked_functions") or ex.get("function_tables") or dynamic_libraries(d))


def linked_ll_for_dispatch(d: Dispatch, index: Any | None = None,
                           prefer_index: bool = False) -> tuple[Path | None, str]:
    """The AIR file for `d` with visible/linked functions, function tables, and dynamic libraries
    linked in when present. Raises Unsupported if linking fails."""
    from airlean.engine.pipeline import ll_for_dispatch
    ll, how = ll_for_dispatch(d, index, prefer_index)
    if ll is None:
        return None, how
    if needs_link(d):
        ll2 = link_visible(d, Path(ll))
        ex = d.extra or {}
        if str(ll2) != str(ll) or ex.get("linked_functions") or ex.get("function_tables"):
            return ll2, "linked"
        return ll2, how
    return ll, how


def _atomic_write(out: Path, data: str | bytes) -> None:
    fd, tmp_s = tempfile.mkstemp(prefix=f".{out.stem}.", suffix=f"{out.suffix}.tmp", dir=out.parent)
    tmp = Path(tmp_s)
    try:
        if isinstance(data, bytes):
            with os.fdopen(fd, "wb") as f:
                f.write(data)
        else:
            with os.fdopen(fd, "w", encoding="utf-8") as f:
                f.write(data)
        os.replace(tmp, out)
    except BaseException:
        tmp.unlink(missing_ok=True)
        raise


def _fresh_symbol(prefix: str, used: set[str]) -> str:
    cand = prefix
    idx = 1
    while cand in used:
        cand = f"{prefix}_{idx}"
        idx += 1
    used.add(cand)
    return cand


def link_visible(d: Dispatch, ll: Path) -> Path:
    """The kernel's AIR `ll` joined with the linked functions it calls:
    each external declaration `@X.<marker>` is bound to the definition of X from the AIR of X's
    recorded library (d.extra["linked_functions"]), joined by metal-link, or to the module's own
    definition of X when X is linked from the kernel's own library. A declaration of a function
    the pipeline does not link (one another kernel of the library calls) stays: the interpreter
    stops if the kernel calls it. Functions of Apple's libraries are disassembled only with
    --apple-air. Raises Unsupported when a linked function comes from a DAG library or cannot be
    joined.

    Calls through the recorded visible function tables (d.extra["function_tables"]) become
    direct calls of the linked functions their entries name (`devirtualize`), and calls of
    functions the module only declares are bound to their definitions in the recorded dynamic
    libraries (`dynamic_libraries`), as linked functions are."""
    from ..errors import Unsupported
    from .compile import CompileError, _run, ll_from_metallib
    text = ll.read_text()
    own = set(_DEFINED.findall(text))
    refs = {}                           # declared symbol -> linked function name
    for quoted, sym in _EXTERNAL.findall(text):
        if quoted:
            raise Unsupported("a linked function with a quoted name")
        if "." in sym:                  # other externals (tensor operations) are left to the interpreter
            refs[sym] = sym.partition(".")[0]
    entries = {e.get("name"): e for e in (d.extra or {}).get("linked_functions") or ()}
    refs = {sym: n for sym, n in refs.items() if n in entries}

    # When a linked function collides with a definition in the kernel's own module (either because
    # it comes from another library or is specialised/renamed), emit it under a fresh symbol so
    # metal-link joins it without a duplicate-definition error.
    rename: dict[str, str] = {}
    rev_rename: dict[str, str] = {}
    used_names = set(own) | {str(k) for k in entries if k}
    for n, e in entries.items():
        if not n or n not in own:
            continue
        if e.get("library_origin") == "dag" or "dag_functions" in e:
            continue
        is_stitched = e.get("stitched") is not None or e.get("library_origin") == "stitched"
        orig_name = str(e.get("function") or n)
        fc = e.get("function_constants") or {}
        if is_stitched or orig_name != n or fc or not _same_library(d, e):
            cand = _fresh_symbol(f"__airlean_linked_{n}", used_names)
            rename[n] = cand
            rev_rename[cand] = n

    called = {}
    if (d.extra or {}).get("function_tables"):
        tables = d.extra["function_tables"]
        if rename:
            def _rename_entries(ent):
                if isinstance(ent, list):
                    return [rename.get(v, v) if isinstance(v, str) else v for v in ent]
                if isinstance(ent, dict):
                    return {k: (rename.get(v, v) if isinstance(v, str) else v) for k, v in ent.items()}
                return ent
            tables = [
                {**t, "entries": _rename_entries(t.get("entries"))}
                if isinstance(t, dict) and "entries" in t else t
                for t in tables
            ]
        text, called = devirtualize(text, d.kernel, tables)
        for fn in called:
            orig_key = rev_rename.get(fn, fn)
            if orig_key not in entries and fn not in own:
                raise Unsupported(f"function table entry {fn} is not a linked function of the pipeline")
    called_orig = {rev_rename.get(fn, fn) for fn in called}
    names = sorted(set(refs.values()) | called_orig)
    out_dir = _repo_out() / "cache" / "linked"
    parts = []
    for n in names:
        if n not in entries:
            continue                    # function table entry already defined in kernel's own module
        e = entries[n]
        if e.get("library_origin") == "dag" or "dag_functions" in e:
            raise Unsupported(f"{n} comes from a dag library")
        if e.get("stitched") is not None or e.get("library_origin") == "stitched":
            target = rename.get(n, n)
            parts.extend(_stitched_ll(e, n, text, ll_from_metallib, out_dir,
                                      target_name=target, dispatch=d,
                                      own_defs=own, used_names=used_names))
            continue
        orig_name = str(e.get("function") or n)
        fc = e.get("function_constants") or {}
        target = rename.get(n, n)
        if n in own and target == n:
            continue                    # same library, unspecialised: already defined in text
        try:
            p = _library_ll(e, orig_name, ll_from_metallib)
        except (CompileError, KeyError) as ex:
            raise Unsupported(f"the AIR of {n}: {ex}") from None
        ll_txt = Path(p).read_text()
        if orig_name != target or fc or "!air.function_constants" in ll_txt:
            p = _specialize_linked_ll(Path(p), target, orig_name, fc, out_dir)
        parts.append(p)
    seen_decl: set[str] = set(own) | (set(_DECLARED.findall(text)) - set(refs))
    for sym, n in refs.items():
        target = rename.get(n, n)
        if target in seen_decl:         # the reference's declaration would redefine or duplicate target
            text = re.sub(rf"^declare [^@\n]*@{re.escape(sym)}\((?:.*\n|.*$)", "", text, flags=re.M)
        else:
            seen_decl.add(target)
        text = re.sub(rf"@{re.escape(sym)}(?![\w.$])", f"@{target}", text)
    parts += _dylib_parts(d, text, parts)
    if not names and not parts:
        return ll
    out_dir.mkdir(parents=True, exist_ok=True)
    key = hashlib.sha1("\0".join([text, *(str(p) for p in parts)]).encode()).hexdigest()[:20]
    out = out_dir / f"{key}.ll"
    if out.exists():
        return out
    src, tmp = (out_dir / f"{key}.{os.getpid()}.{x}.ll" for x in ("in", "out"))
    src.write_text(text)
    try:
        if parts:
            _run("metal-link", ["-S", str(src), "--only-needed", *map(str, parts), "-o", str(tmp)],
                 reads=[Path(p).parent for p in parts] + [out_dir], writes=[out_dir])
        else:
            os.replace(src, tmp)
        _check_called(tmp.read_text(), called)
        os.replace(tmp, out)        # whole, for parallel workers
    except CompileError as ex:
        raise Unsupported(f"metal-link: {(ex.stderr or str(ex)).strip()[:200]}") from None
    finally:
        src.unlink(missing_ok=True)
        tmp.unlink(missing_ok=True)
    return out


def _library_ll(e: dict, n: str, ll_from_metallib) -> Path:
    """The AIR of function `n` of the recorded library `e` (a linked function's or a dynamic
    library's provenance): its source compiled with its options, or the function taken from
    its metallib file. Unsupported when neither is there; CompileError, KeyError."""
    from ..errors import Unsupported
    from .compile import compile_runtime_metal, std_supported
    path = e.get("library_path")
    if e.get("source"):
        opts = e.get("compile_options") or {}
        std, fast, extra = _compile_flags_for_options(opts)
        if std and not std_supported(std):
            std = None
        return compile_runtime_metal(text=e["source"], std=std, fast_math=fast,
                                     defines=opts.get("preprocessorMacros") or None, extra_flags=extra,
                                     out_dir=_repo_out() / "cache" / "jit")
    if isinstance(path, str) and path.endswith(".metallib") and Path(path).exists():
        if _under_system(path) and not apple_air():
            raise Unsupported(f"{n} is Apple code: linked only with --apple-air")
        if e.get("library_origin") == "newDynamicLibraryWithURL":
            path = _dylib_metallib(path)
        return ll_from_metallib(path, n, out_dir=_repo_out() / "cache" / "metallib_ll")
    raise Unsupported(f"the library of {n} was not recorded or is gone")


_STITCH_ATTRS = ("MTLFunctionStitchingAttributeAlwaysInline",)
_FC_LIST_RE = re.compile(r"^!air\.function_constants\s*=\s*!\{([^}]*)\}\s*$", re.M)
_FC_NODE_RE = re.compile(
    r"^!(\d+)\s*=\s*!\{\s*(.+?)\s+addrspace\(\d+\)\*\s+@([\w.$]+)\s*,\s*!\"([^\"]*)\"\s*,\s*!\"([^\"]*)\"\s*,\s*i32\s+(\d+)\s*\}\s*$",
    re.M,
)
_LL_PREFIX_KW = {
    "define", "internal", "private", "linkonce", "linkonce_odr", "weak", "weak_odr",
    "external", "available_externally", "hidden", "protected", "default", "dso_local",
    "dso_preemptable", "ccc", "fastcc", "coldcc", "spir_func", "spir_kernel",
    "noundef", "zeroext", "signext", "inreg", "noalias", "nonnull",
}
_LL_PARAM_KW = {
    "nocapture", "noundef", "readonly", "writeonly", "readnone", "nonnull", "noalias",
    "signext", "zeroext", "inreg", "returned", "immarg", "nofree", "nosync", "swiftself",
    "swifterror", "nest", "inalloca", "preallocated", "sret", "byval", "byref",
}


def _split_top_level(s: str) -> list[str]:
    out, cur, depth, in_q = [], [], 0, False
    for ch in s:
        if ch == '"':
            in_q = not in_q
            cur.append(ch)
        elif not in_q and ch in "([<{":
            depth += 1
            cur.append(ch)
        elif not in_q and ch in ")]>}":
            depth = max(0, depth - 1)
            cur.append(ch)
        elif not in_q and ch == "," and depth == 0:
            part = "".join(cur).strip()
            if part:
                out.append(part)
            cur = []
        else:
            cur.append(ch)
    tail = "".join(cur).strip()
    if tail:
        out.append(tail)
    return out


def _strip_param_type(param: str) -> str:
    # Remove trailing SSA local name (%0, %foo), quoted attributes ("air-buffer-no-alias"),
    # and LLVM parameter attributes (align N, dereferenceable(N), nocapture, noundef, ...).
    s = re.sub(r'\s+%(?:"(?:\\.|[^"\\])*"|[\w.$]+)$', "", param.strip())
    s = re.sub(r'\s+"[^"]*"', "", s)
    s = re.sub(r"\b(?:align|dereferenceable|dereferenceable_or_null|byval|byref|sret)\s*(?:\([^)]*\)|\d+)", "", s)
    tokens, out = s.split(), []
    for tok in tokens:
        if tok in _LL_PARAM_KW:
            continue
        out.append(tok)
    return " ".join(out).strip()


def _parse_define_sig(ll_text: str, fn_name: str) -> tuple[str, list[str]]:
    """Return `(ret_ty, [param_ty, ...])` for `define ... @<fn_name>(...)` in `ll_text`."""
    from ..errors import Unsupported
    m = re.search(rf"^define\s+([^@\n]+)@{re.escape(fn_name)}\(", ll_text, re.M)
    if not m:
        raise Unsupported(f"function {fn_name} is not defined in its AIR module")
    prefix = re.sub(r"\b(?:align|dereferenceable|dereferenceable_or_null)\s*(?:\([^)]*\)|\d+)", "", m.group(1))
    ret_tokens = [t for t in prefix.split() if t not in _LL_PREFIX_KW]
    ret_ty = " ".join(ret_tokens).strip()
    if not ret_ty:
        raise Unsupported(f"could not parse return type of {fn_name}")
    # Find the matching ')' of the parameter list (parameters may contain `addrspace(1)`).
    start = m.end()
    depth, end, in_q = 1, -1, False
    for idx in range(start, len(ll_text)):
        ch = ll_text[idx]
        if ch == "\n":
            break
        if ch == '"':
            in_q = not in_q
        elif not in_q and ch == "(":
            depth += 1
        elif not in_q and ch == ")":
            depth -= 1
            if depth == 0:
                end = idx
                break
    if end < 0:
        raise Unsupported(f"could not parse parameter list of {fn_name}")
    raw_params = ll_text[start:end].strip()
    param_tys = [] if not raw_params else [_strip_param_type(p) for p in _split_top_level(raw_params)]
    if any(not t or t == "..." for t in param_tys):
        raise Unsupported(f"could not parse parameter types of {fn_name}")
    return ret_ty, param_tys


def _fc_scalar_const(llvm_ty: str, val, raw: bytes | None) -> str:
    from ..errors import Unsupported
    ty = llvm_ty.strip()
    if ty == "i1":
        if raw is not None and len(raw) >= 1:
            b = raw[0] != 0
        elif isinstance(val, (bool, int)):
            b = bool(val)
        else:
            raise Unsupported(f"unsupported function constant value for {ty}")
        return "true" if b else "false"
    if ty in ("i8", "i16", "i32", "i64"):
        bits = int(ty[1:])
        if raw is not None and len(raw) >= bits // 8:
            fmt = {8: "<B", 16: "<H", 32: "<I", 64: "<Q"}[bits]
            n = struct.unpack(fmt, raw[: bits // 8])[0]
        elif isinstance(val, bool):
            n = 1 if val else 0
        elif isinstance(val, int):
            n = val & ((1 << bits) - 1)
        else:
            raise Unsupported(f"unsupported function constant value for {ty}")
        return str(n)
    if ty == "float":
        if raw is not None and len(raw) >= 4:
            f = struct.unpack("<f", raw[:4])[0]
        elif isinstance(val, (int, float)):
            try:
                f = float(struct.unpack("<f", struct.pack("<f", float(val)))[0])
            except (OverflowError, struct.error):
                raise Unsupported(f"function constant value out of range for {ty}: {val!r}") from None
        else:
            raise Unsupported(f"unsupported function constant value for {ty}")
        dbits = struct.unpack("<Q", struct.pack("<d", f))[0]
        return f"0x{dbits:016X}"
    if ty == "half":
        if raw is not None and len(raw) >= 2:
            hbits = struct.unpack("<H", raw[:2])[0]
        elif isinstance(val, (int, float)):
            try:
                hbits = struct.unpack("<H", struct.pack("<e", float(val)))[0]
            except (OverflowError, struct.error):
                raise Unsupported(f"function constant value out of range for {ty}: {val!r}") from None
        else:
            raise Unsupported(f"unsupported function constant value for {ty}")
        return f"0xH{hbits:04X}"
    if ty == "bfloat":
        if raw is not None and len(raw) >= 2:
            bbits = struct.unpack("<H", raw[:2])[0]
        elif isinstance(val, (int, float)):
            try:
                fbits = struct.unpack("<I", struct.pack("<f", float(val)))[0]
            except (OverflowError, struct.error):
                raise Unsupported(f"function constant value out of range for {ty}: {val!r}") from None
            if (fbits & 0x7FFFFFFF) > 0x7F800000:
                bbits = 0x7FC0
            else:
                bbits = ((fbits + 0x7FFF + ((fbits >> 16) & 1)) >> 16) & 0xFFFF
        else:
            raise Unsupported(f"unsupported function constant value for {ty}")
        return f"0xR{bbits:04X}"
    raise Unsupported(f"unsupported function constant LLVM type {ty}")


def _fc_llvm_const(llvm_ty: str, spec: dict) -> str:
    from ..errors import Unsupported
    if not isinstance(spec, dict):
        raise Unsupported("malformed function constant entry")
    if isinstance(spec.get("raw"), str):
        try:
            raw = base64.b64decode(spec["raw"], validate=True)
        except (binascii.Error, ValueError):
            raise Unsupported("malformed base64 in function constant entry") from None
    else:
        raw = None
    val = spec.get("value")
    if raw is None and val is None:
        raise Unsupported("function constant entry has neither value nor raw bytes")
    m = re.fullmatch(r"<\s*(\d+)\s+x\s+(.+?)\s*>", llvm_ty.strip())
    if m:
        count, ety = int(m.group(1)), m.group(2).strip()
        ebytes = {"i1": 1, "i8": 1, "i16": 2, "half": 2, "bfloat": 2, "i32": 4, "float": 4, "i64": 8}.get(ety)
        elems = []
        for idx in range(count):
            eraw = raw[idx * ebytes : (idx + 1) * ebytes] if (raw is not None and ebytes) else None
            eval_ = val[idx] if isinstance(val, list) and idx < len(val) else None
            elems.append(f"{ety} {_fc_scalar_const(ety, eval_, eraw)}")
        return "<" + ", ".join(elems) + ">"
    return _fc_scalar_const(llvm_ty, val, raw)


_FC_DEF_CALL_HEAD_RE = re.compile(
    r"(?:(?:notail|musttail|tail)[ \t]+)?call[ \t]+"
    r"(?:(?:noundef|zeroext|signext|inreg|noalias|nonnull)[ \t]+)*i1[ \t]+"
    r"@air\.is_function_constant_defined(?:\.[\w.$]+)?\("
)


def _sub_fc_defined_calls(text: str, gname: str, repl: str) -> tuple[str, bool]:
    """Replace calls to `@air.is_function_constant_defined*(@gname)` using balanced-paren
    scanning so nested casts and trailing metadata on the same line are handled accurately."""
    ref_re = re.compile(rf"@{re.escape(gname)}(?![\w.$])")
    out: list[str] = []
    pos = 0
    found = False
    for m in _FC_DEF_CALL_HEAD_RE.finditer(text):
        if m.start() < pos:
            continue
        depth, end, in_q, esc = 1, -1, False, False
        for i in range(m.end(), len(text)):
            ch = text[i]
            if ch == "\n":
                break
            if in_q:
                if esc:
                    esc = False
                elif ch == "\\":
                    esc = True
                elif ch == '"':
                    in_q = False
            elif ch == '"':
                in_q = True
            elif ch == "(":
                depth += 1
            elif ch == ")":
                depth -= 1
                if depth == 0:
                    end = i + 1
                    break
        if end < 0 or not ref_re.search(text[m.end():end - 1]):
            continue
        attr_m = re.match(r"[ \t]*#\d+", text[end:])
        if attr_m:
            end += attr_m.end()
        out.append(text[pos:m.start()])
        out.append(repl)
        pos = end
        found = True
    if not found:
        return text, False
    out.append(text[pos:])
    return "".join(out), True


def _has_fc_code_ref(text: str, gname: str) -> bool:
    """True if `@gname` is referenced anywhere outside its global definition, metadata, or declarations."""
    ref_re = re.compile(rf"@{re.escape(gname)}(?![\w.$])")
    def_re = re.compile(rf"^@{re.escape(gname)}\s*=")
    for line in text.splitlines():
        s = line.lstrip()
        if not s or s.startswith(("!", ";")) or s.startswith("declare ") or def_re.match(s):
            continue
        if ref_re.search(s):
            return True
    return False


def _specialize_linked_ll(ll_path: Path, linked_name: str, orig_name: str, fc: dict,
                          out_dir: Path) -> Path:
    """Materialise function constants and/or a specialized symbol name on a linked AIR module."""
    from ..errors import Unsupported
    text = ll_path.read_text()
    if orig_name != linked_name:
        if not re.search(rf"^define\s+[^@\n]+@{re.escape(orig_name)}\(", text, re.M):
            raise Unsupported(f"{linked_name} specialises {orig_name} under another name (not defined)")

    fc_map = fc or {}
    nodes = {}
    for nm in _FC_NODE_RE.finditer(text):
        nodes[nm.group(1)] = (nm.group(2).strip(), nm.group(3), nm.group(4), nm.group(5), int(nm.group(6)))
    fc_list = _FC_LIST_RE.search(text)
    if fc_list:
        ids = re.findall(r"!(\d+)", fc_list.group(1))
        for nid in ids:
            if nid not in nodes:
                raise Unsupported(f"the library of {linked_name} has unparsed function constant metadata !{nid}")
            llvm_ty, gname, _msl_ty, fc_name, idx = nodes[nid]
            spec = fc_map.get(str(idx))
            if spec is None:
                spec = fc_map.get(fc_name)
            g_re = re.compile(
                rf"^@{re.escape(gname)}\s*=\s*[^\n]*\bconstant\s+{re.escape(llvm_ty)}\s+undef[^\n]*$",
                re.M,
            )
            if spec is not None:
                lit = _fc_llvm_const(llvm_ty, spec)
                if not g_re.search(text):
                    raise Unsupported(f"{linked_name}: could not specialize function constant {fc_name}")
                text = g_re.sub(
                    lambda m: re.sub(
                        r",\s*section\s+\"air\.fc_initializer\"",
                        "",
                        f"@{gname} = private unnamed_addr addrspace(2) constant {llvm_ty} {lit}"
                        + (re.search(r",\s*align\s+\d+", m.group(0)).group(0)
                           if re.search(r",\s*align\s+\d+", m.group(0)) else ""),
                    ),
                    text,
                )
                text, _ = _sub_fc_defined_calls(text, gname, "or i1 true, false")
            else:
                text, has_guard = _sub_fc_defined_calls(text, gname, "and i1 false, false")
                if not has_guard and _has_fc_code_ref(text, gname):
                    raise Unsupported(f"{linked_name} requires function constant {fc_name} ({idx})")
                text = g_re.sub(
                    lambda m: f"@{gname} = private unnamed_addr addrspace(2) constant {llvm_ty} undef"
                    + (re.search(r",\s*align\s+\d+", m.group(0)).group(0)
                       if re.search(r",\s*align\s+\d+", m.group(0)) else ""),
                    text,
                )
        text = _FC_LIST_RE.sub("", text)
    elif fc_map:
        # Caller passed function constants, but module had none: validate entries so invalid specs still fail.
        for spec in fc_map.values():
            if not isinstance(spec, dict) or (spec.get("value") is None and spec.get("raw") is None):
                raise Unsupported(f"{linked_name} has invalid function constants")

    if orig_name != linked_name:
        if re.search(rf"^define\s+[^@\n]+@{re.escape(linked_name)}\(", text, re.M):
            raise Unsupported(f"{linked_name} already exists in the library of {orig_name}")
        text = re.sub(rf"@{re.escape(orig_name)}(?![\w.$])", f"@{linked_name}", text)

    out_dir.mkdir(parents=True, exist_ok=True)
    key = hashlib.sha1(f"{linked_name}\0{orig_name}\0{text}".encode()).hexdigest()[:20]
    out = out_dir / f"spec_{key}.ll"
    if not out.exists():
        _atomic_write(out, text)
    return out


_TYPE_DEF_RE = re.compile(r'^(%(?:"[^"]+"|[\w.$]+))\s*=\s*type\b.*$', re.M)
_NAMED_TYPE_RE = re.compile(r'%(?:"[^"]+"|[\w.$]+)')


def _collect_type_defs(used_types: list[str], source_texts: list[str]) -> list[str]:
    """Collect module-level `%name = type ...` definitions transitively referenced by `used_types`."""
    defs: dict[str, str] = {}
    order: list[str] = []
    for txt in source_texts:
        for m in _TYPE_DEF_RE.finditer(txt):
            tname = m.group(1)
            if tname not in defs:
                defs[tname] = m.group(0)
                order.append(tname)
    needed: set[str] = set()
    queue: list[str] = []
    for ty in used_types:
        for tname in _NAMED_TYPE_RE.findall(ty):
            if tname in defs and tname not in needed:
                needed.add(tname)
                queue.append(tname)
    while queue:
        cur = queue.pop(0)
        rhs = defs[cur].split("=", 1)[1]
        for tname in _NAMED_TYPE_RE.findall(rhs):
            if tname in defs and tname not in needed:
                needed.add(tname)
                queue.append(tname)
    return [defs[tname] for tname in order if tname in needed]


def _stitched_ll(e: dict, n: str, kernel_text: str, ll_from_metallib, out_dir: Path,
                 depth: int = 0, *, target_name: str | None = None,
                 dispatch: Dispatch | None = None,
                 own_defs: set[str] | None = None,
                 used_names: set[str] | None = None) -> list[Path]:
    """Synthesise an AIR wrapper for stitched function `n` plus its component `.ll` files."""
    from ..errors import Unsupported
    from .compile import CompileError
    if depth >= 8:
        raise Unsupported(f"{n}: stitched library nesting depth exceeded")
    s = e.get("stitched")
    if not isinstance(s, dict):
        raise Unsupported(f"{n} comes from a stitched library with no graph description")
    graphs = s.get("graphs") or []
    graph = next((g for g in graphs if isinstance(g, dict) and g.get("name") == n), None)
    if graph is None:
        raise Unsupported(f"{n} comes from a stitched library with no graph for {n}")
    for attr in graph.get("attributes") or ():
        if not any(str(attr).startswith(a) for a in _STITCH_ATTRS):
            raise Unsupported(f"{n}: stitched library attribute {attr} is unsupported")

    nodes = graph.get("nodes") or []
    if not nodes:
        raise Unsupported(f"{n} comes from a stitched library with an empty graph")
    fn_entries = {fe.get("name"): fe for fe in (s.get("functions") or ()) if isinstance(fe, dict)}

    emit_name = target_name or n
    own = set(_DEFINED.findall(kernel_text)) if own_defs is None else own_defs
    used = (set(own) | {emit_name}) if used_names is None else used_names
    used.add(emit_name)

    # Resolve every unique component function referenced by the graph.
    comp_parts: list[Path] = []
    comp_texts: list[str] = []
    comp_sigs: dict[str, tuple[str, list[str]]] = {}
    comp_syms: dict[str, str] = {}
    for nd in nodes:
        cn = nd.get("name")
        if not cn or cn in comp_sigs:
            continue
        fe = fn_entries.get(cn)
        if fe is None:
            raise Unsupported(f"{n}: stitched library function {cn!r} was not recorded")
        if fe.get("library_origin") == "dag" or "dag_functions" in fe:
            raise Unsupported(f"{n}: stitched component {cn} comes from a dag library")
        if fe.get("stitched") is not None or fe.get("library_origin") == "stitched":
            collides = cn in own or cn == emit_name or cn in used
            sym = _fresh_symbol(f"__airlean_stitched_{cn}", used) if collides else cn
            used.add(sym)
            sub = _stitched_ll(fe, cn, kernel_text, ll_from_metallib, out_dir, depth + 1,
                               target_name=sym, dispatch=dispatch, own_defs=own, used_names=used)
            sub_txt = sub[0].read_text()
            comp_parts.extend(sub)
            comp_texts.append(sub_txt)
            comp_sigs[cn] = _parse_define_sig(sub_txt, sym)
            comp_syms[cn] = sym
        else:
            orig = str(fe.get("function") or cn)
            fc = fe.get("function_constants") or {}
            same_own = (
                cn in own
                and cn != emit_name
                and dispatch is not None
                and orig == cn
                and not fc
                and _same_library(dispatch, fe)
                and not re.search(rf"^define\s+(?:internal|private)\b[^@\n]*@{re.escape(cn)}\(", kernel_text, re.M)
            )
            if same_own:
                comp_sigs[cn] = _parse_define_sig(kernel_text, cn)
                comp_syms[cn] = cn
                continue
            collides = cn in own or cn == emit_name or cn in used
            sym = _fresh_symbol(f"__airlean_stitched_{cn}", used) if collides else cn
            used.add(sym)
            try:
                p = _library_ll(fe, orig, ll_from_metallib)
            except (CompileError, KeyError) as ex:
                raise Unsupported(f"{n}: stitched component {cn}: {ex}") from None
            ll_txt = Path(p).read_text()
            if orig != sym or fc or "!air.function_constants" in ll_txt:
                p = _specialize_linked_ll(Path(p), sym, orig, fc, out_dir)
                ll_txt = p.read_text()
            comp_parts.append(p)
            comp_texts.append(ll_txt)
            comp_sigs[cn] = _parse_define_sig(ll_txt, sym)
            comp_syms[cn] = sym

    # Topological sort respecting both data args and control dependencies.
    n_count = len(nodes)
    indeg = [0] * n_count
    edges: list[list[int]] = [[] for _ in range(n_count)]
    for i, nd in enumerate(nodes):
        deps = set()
        for a in nd.get("args") or ():
            if "node" in a:
                src = int(a["node"])
                if not (0 <= src < n_count):
                    raise Unsupported(f"{n}: stitched node {i} references out-of-range node {src}")
                deps.add(src)
        for dep in nd.get("deps") or ():
            src = int(dep)
            if not (0 <= src < n_count):
                raise Unsupported(f"{n}: stitched node {i} has out-of-range dep {src}")
            deps.add(src)
        for src in deps:
            edges[src].append(i)
            indeg[i] += 1
    order, queue = [], [i for i in range(n_count) if indeg[i] == 0]
    while queue:
        u = queue.pop(0)
        order.append(u)
        for v in edges[u]:
            indeg[v] -= 1
            if indeg[v] == 0:
                queue.append(v)
    if len(order) != n_count:
        raise Unsupported(f"{n}: stitched graph has a cycle")

    # Infer stitched function input types from component parameter types.
    input_tys: dict[int, str] = {}
    for i, nd in enumerate(nodes):
        cn = nd["name"]
        _rty, ptys = comp_sigs[cn]
        args = nd.get("args") or []
        if len(args) != len(ptys):
            raise Unsupported(f"{n}: stitched node {cn} expects {len(ptys)} args, got {len(args)}")
        for pos, a in enumerate(args):
            if "input" in a:
                idx = int(a["input"])
                if idx < 0:
                    raise Unsupported(f"{n}: negative stitched input index {idx}")
                if idx in input_tys and input_tys[idx] != ptys[pos]:
                    raise Unsupported(f"{n}: conflicting stitched input {idx} types")
                input_tys[idx] = ptys[pos]
            elif "node" not in a:
                raise Unsupported(f"{n}: unknown stitched argument spec {a!r}")

    n_inputs = (max(input_tys) + 1) if input_tys else 0
    if any(k not in input_tys for k in range(n_inputs)):
        raise Unsupported(f"{n}: stitched graph has unused input gap")
    out_idx = graph.get("output")
    if out_idx is not None:
        out_idx = int(out_idx)
        if not (0 <= out_idx < n_count):
            raise Unsupported(f"{n}: stitched output node {out_idx} out of range")
        ret_ty = comp_sigs[nodes[out_idx]["name"]][0]
    else:
        ret_ty = "void"

    header = [ln for ln in kernel_text.splitlines() if ln.startswith(("target datalayout =", "target triple ="))]
    used_types = [ret_ty, *(input_tys[k] for k in range(n_inputs))]
    for rty, ptys in comp_sigs.values():
        used_types.append(rty)
        used_types.extend(ptys)
    type_defs = _collect_type_defs(used_types, [kernel_text, *comp_texts])
    lines = [*header, *type_defs]
    for cn, (rty, ptys) in sorted(comp_sigs.items()):
        lines.append(f"declare {rty} @{comp_syms[cn]}({', '.join(ptys)})")
    sig_params = ", ".join(f"{input_tys[k]} %in{k}" for k in range(n_inputs))
    lines.append(f"define {ret_ty} @{emit_name}({sig_params}) {{")
    lines.append("entry:")
    for i in order:
        nd = nodes[i]
        cn = nd["name"]
        rty, ptys = comp_sigs[cn]
        sym = comp_syms[cn]
        call_args = []
        for pos, a in enumerate(nd.get("args") or ()):
            if "input" in a:
                call_args.append(f"{ptys[pos]} %in{int(a['input'])}")
            else:
                src = int(a["node"])
                src_rty = comp_sigs[nodes[src]["name"]][0]
                if src_rty != ptys[pos]:
                    raise Unsupported(f"{n}: stitched edge type mismatch {src_rty} -> {ptys[pos]}")
                call_args.append(f"{ptys[pos]} %n{src}")
        if rty == "void":
            lines.append(f"  call void @{sym}({', '.join(call_args)})")
        else:
            lines.append(f"  %n{i} = call {rty} @{sym}({', '.join(call_args)})")
    if out_idx is None or ret_ty == "void":
        lines.append("  ret void")
    else:
        lines.append(f"  ret {ret_ty} %n{out_idx}")
    lines.append("}")
    wrapper = "\n".join(lines) + "\n"

    out_dir.mkdir(parents=True, exist_ok=True)
    key = hashlib.sha1(wrapper.encode()).hexdigest()[:20]
    wpath = out_dir / f"stitched_{key}.ll"
    if not wpath.exists():
        _atomic_write(wpath, wrapper)
    return [wpath, *comp_parts]


def _dylib_metallib(path: str) -> Path:
    """The metallib inside a serialized MTLDynamicLibrary file (a fat binary, magic 0xcbfebabe,
    whose slices are the metallib and the GPU's machine code), written once to out/cache/dylib. Unsupported
    when there is none, or with --untrusted (only the recording's libs/ folder may be read)."""
    from airlean.engine import sandbox

    from ..errors import Unsupported
    if sandbox.untrusted():
        raise Unsupported("a dynamic library file is read only without --untrusted")
    data = Path(path).read_bytes()
    if data[:4] == b"MTLB":
        return Path(path)
    if len(data) < 8 or data[:4] not in (b"\xca\xfe\xba\xbe", b"\xcb\xfe\xba\xbe"):     # big-endian fat headers
        raise Unsupported(f"{path} is not a dynamic library file")
    nfat = struct.unpack(">I", data[4:8])[0]
    if 8 + 20 * nfat > len(data):
        raise Unsupported(f"{path} has a truncated fat header")
    for k in range(nfat):
        _ct, _cs, off, size, _al = struct.unpack(">5I", data[8 + 20 * k:28 + 20 * k])
        if size < 4 or off > len(data) or size > len(data) - off:
            raise Unsupported(f"{path} has a malformed fat slice header")
        if data[off:off + 4] == b"MTLB":
            out = _repo_out() / "cache" / "dylib" / f"{hashlib.sha256(data).hexdigest()[:24]}.metallib"
            if not out.exists():
                out.parent.mkdir(parents=True, exist_ok=True)
                _atomic_write(out, data[off:off + size])
            return out
    raise Unsupported(f"{path} holds no metallib")


# a function the module declares and no library of the kernel's defines: `declare ... @NAME(`
_DECLARED = re.compile(r"^declare [^@\n]*@([\w.$]+)\(", re.M)


def dynamic_libraries(d: Dispatch) -> list:
    """The recorded dynamic libraries the kernel's code may call (MTLCompileOptions.libraries of
    the kernel's library, and theirs, then the pipeline's preloadedLibraries), each once."""
    out, todo = [], [*((d.compile_options or {}).get("libraries") or ()),
                     *((d.extra or {}).get("preloaded_libraries") or ())]
    seen = set()
    while todo:
        lib = todo.pop(0)
        if not isinstance(lib, dict):
            continue
        key = json.dumps(lib, sort_keys=True)
        if key in seen:
            continue
        seen.add(key)
        out.append(lib)
        todo += (lib.get("compile_options") or {}).get("libraries") or ()
    return out


def _dylib_confirmed_missing(lib: dict, n: str) -> bool:
    """True when `lib` is an Apple system metallib (skipped because --apple-air is off) whose
    function table is readable and confirms `n` is not defined there."""
    from ..errors import Unsupported
    from .compile import CompileError, list_metallib_functions
    path = lib.get("library_path")
    if not (isinstance(path, str) and path.endswith(".metallib") and _under_system(path) and not apple_air()):
        return False
    if not Path(path).exists():
        return False
    try:
        mpath = _dylib_metallib(path) if lib.get("library_origin") == "newDynamicLibraryWithURL" else Path(path)
        return n not in list_metallib_functions(mpath)
    except (CompileError, Unsupported, OSError):
        return False


def _dylib_parts(d: Dispatch, text: str, linked: list) -> list:
    """The AIR files of the dynamic libraries that define the functions the module `text` (and
    the `linked` AIR files) declare but do not define, transitively. A function two of them
    define, or a library the recording does not describe, is Unsupported; a function none of
    them defines stays declared (the interpreter stops at its call)."""
    from ..errors import Unsupported
    from .compile import CompileError, ll_from_metallib

    libs = dynamic_libraries(d)
    if not libs:
        return []
    all_texts = [text, *(Path(p).read_text() for p in linked)]
    defined = {n for t in all_texts for n in _DEFINED.findall(t)}
    declared = {n for t in all_texts for n in _DECLARED.findall(t)}
    want = {n for n in declared - defined if not n.startswith(("air.", "llvm.", "airlean."))}
    if not want:
        return []
    if any(lib.get("unknown") for lib in libs):
        raise Unsupported("a dynamic library the recorder could not describe")
    lls = {}                            # (library number, function) -> (AIR file, its text)
    for k, lib in enumerate(libs):
        if lib.get("source"):           # the whole library
            try:
                p = _library_ll(lib, lib.get("install_name") or "a dynamic library", ll_from_metallib)
            except CompileError as ex:
                raise Unsupported(f"the AIR of dynamic library {lib.get('install_name')}: {ex}") from None
            lls[k, None] = (p, p.read_text())
    parts, done = [], set()
    while want - done:
        n = min(want - done)
        done.add(n)
        if n in defined:
            continue
        unresolved_err: str | None = None
        for k, lib in enumerate(libs):
            if (k, None) not in lls:    # a dynamic library loaded from its file: function by function
                try:
                    p = _library_ll(lib, n, ll_from_metallib)
                    lls[k, n] = (p, p.read_text())
                except KeyError:
                    pass
                except (CompileError, Unsupported) as ex:
                    if _dylib_confirmed_missing(lib, n):
                        continue
                    if unresolved_err is None:
                        unresolved_err = str(ex)
        hits = [key for key, (_p, t) in lls.items() if key[1] in (None, n)
                and re.search(rf"^define [^@\n]*@{re.escape(n)}\(", t, re.M)]
        if len(hits) > 1:
            raise Unsupported(f"{n} is defined in more than one dynamic library")
        if unresolved_err is not None:
            raise Unsupported(f"could not inspect dynamic library for {n}: {unresolved_err}")
        if hits and lls[hits[0]][0] not in parts:
            part_p, part_t = lls[hits[0]]
            parts.append(part_p)
            defined |= set(_DEFINED.findall(part_t))
            declared |= set(_DECLARED.findall(part_t))
            want = {m for m in declared - defined if not m.startswith(("air.", "llvm.", "airlean."))}
    return parts


def devirtualize(text: str, kernel: str, tables: list) -> tuple:
    """(text, callees): the module `text` with the kernel's calls through the visible function
    tables `tables` (the dispatch's `function_tables`: {index, size, entries}) made a switch of
    direct calls, and {function name: (return type, [parameter types])} of the functions it now
    calls. Lean rewrites (verdictcheck `devirtualize`, lean/AIRLean/IR/Devirt.lean); Unsupported
    with its reason when it cannot (a recorded entry that is not a function name, a function
    called with two types, a call with no entry set)."""
    from airlean.lean import verdict

    from ..errors import Unsupported
    a = verdict.decide("the calls through visible function tables",
                       {"op": "devirtualize", "text": text, "kernel": kernel, "tables": tables})
    if a.get("unsupported"):
        raise Unsupported(a["unsupported"])
    return a["text"], {n: (ret, ps) for n, ret, ps in a["called"]}


def _check_called(text: str, called: dict) -> None:
    """Unsupported unless each function a function table call now calls (name -> (return type,
    parameter types)) is defined in `text` with that type (verdictcheck `devirt_check`)."""
    from airlean.lean import verdict

    from ..errors import Unsupported
    a = verdict.decide("the calls through visible function tables", {
        "op": "devirt_check", "text": text, "called": [[n, ret, ps] for n, (ret, ps) in called.items()]})
    if a.get("unsupported"):
        raise Unsupported(a["unsupported"])


