"""Canonical text of a parsed Module: the same lines `lake exe airlean-test airparse` prints for the Lean
parser's module (lean/AIRLean/IR/Dump.lean). tests/lean/test_lean_parse.py compares the two, which
makes the Lean parser a differential mirror of air_ref.parse. AIRLean does
not use it.

Types print as in LLVM, every value with its type, flags sorted, float constants as their bits
in hex. Not printed (the Lean AST does not keep them): call `tail`, call-site return and
argument attributes, atomic alignment and scope, `alloca` address space beyond the result type,
the AIR and language versions.
"""
from __future__ import annotations

from air_ref.ast import (
    BINOPS,
    CASTS,
    ArrType,
    ConstAgg,
    ConstExpr,
    ConstFloat,
    ConstInt,
    ConstNull,
    FloatType,
    FuncType,
    GlobalRef,
    IntType,
    LabelType,
    Local,
    MetadataType,
    MetadataValue,
    NamedTypeRef,
    Poison,
    PtrType,
    StructType,
    Undef,
    VecType,
    VoidType,
    ZeroInit,
)
from air_ref.parse import MDRef

_PLAIN = frozenset("ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-$._")


def q(s: str) -> str:
    """A name or string: as it is when made of [-A-Za-z$._0-9] only, else quoted with control
    characters, '"', '\\' and codes 0x7F-0xFF as \\XX."""
    if s and all(c in _PLAIN for c in s):
        return s
    out = ['"']
    for c in s:
        o = ord(c)
        out.append(f"\\{o:02X}" if o < 0x20 or c in '"\\' or 0x7F <= o <= 0xFF else c)
    out.append('"')
    return "".join(out)


def ty(t) -> str:
    if t is None or isinstance(t, VoidType):
        return "void"
    if isinstance(t, IntType):
        return f"i{t.bits}"
    if isinstance(t, FloatType):
        return t.kind
    if isinstance(t, LabelType):
        return "label"
    if isinstance(t, MetadataType):
        return "metadata"
    if isinstance(t, PtrType):
        return ty(t.pointee) + (f" addrspace({t.addrspace})" if t.addrspace else "") + "*"
    if isinstance(t, VecType):
        return f"<{t.n} x {ty(t.elem)}>"
    if isinstance(t, ArrType):
        return f"[{t.n} x {ty(t.elem)}]"
    if isinstance(t, StructType):
        if t.name is not None and not t.fields and t.opaque:
            return "opaque"
        body = "{ " + ", ".join(map(ty, t.fields)) + " }" if t.fields else "{}"
        return "<" + body + ">" if t.packed else body
    if isinstance(t, NamedTypeRef):
        return "%" + q(t.name)
    if isinstance(t, FuncType):
        return ty(t.ret) + " (" + ", ".join([ty(p) for p in t.params] + (["..."] if t.vararg else [])) + ")"
    raise TypeError(f"unknown type {t!r}")


def value(v) -> str:
    if isinstance(v, Local):
        return f"{ty(v.ty)} %{q(v.name)}"
    if isinstance(v, GlobalRef):
        return f"{ty(v.ty)} @{q(v.name)}"
    if isinstance(v, ConstInt):
        return f"{ty(v.ty)} {v.value}"
    if isinstance(v, ConstFloat):
        return f"{ty(v.ty)} 0x{v.bits:X}"
    for cls, word in ((ConstNull, "null"), (Undef, "undef"), (Poison, "poison"), (ZeroInit, "zeroinitializer")):
        if isinstance(v, cls):
            return f"{ty(v.ty)} {word}"
    if isinstance(v, ConstAgg):
        return f"{ty(v.ty)} [" + ", ".join(map(value, v.elems)) + "]"
    if isinstance(v, ConstExpr):
        return f"{ty(v.ty)} ({_cexpr(v)})"
    if isinstance(v, MetadataValue):
        return "metadata " + q(v.text)
    raise TypeError(f"unknown value {v!r}")


def _flags(fl) -> str:
    return "".join(" " + f for f in sorted(set(fl)))


def _vals(vs) -> str:
    return ", ".join(map(value, vs))


def _cexpr(c: ConstExpr) -> str:
    if c.op in CASTS:
        return f"{c.op} {value(c.args[0])}"
    if c.op == "getelementptr":
        src = dict(c.extra)["src_ty"]
        return "getelementptr" + (" inbounds" if "inbounds" in c.flags else "") + f" {ty(src)}, " + _vals(c.args)
    if c.op in ("icmp", "fcmp"):
        return f"{c.op} {dict(c.extra)['pred']} {_vals(c.args)}"
    if c.op == "select":
        return "select " + _vals(c.args)
    return c.op + _flags(c.flags) + " " + _vals(c.args)


def _lab(label: str) -> str:
    return "%" + q(label)


def _opt(x) -> str:
    return "none" if x is None else str(x)


def _rest(i) -> str:
    op, a, x = i.op, i.args, i.extra
    if op in BINOPS or op in ("extractelement", "insertelement", "select"):
        return _vals(a)
    if op in CASTS or op in ("fneg", "freeze"):
        return value(a[0])
    if op in ("icmp", "fcmp"):
        return f"{i.pred} {_vals(a)}"
    if op == "phi":
        return ", ".join(f"[{value(v)}, {_lab(lb)}]" for v, lb in x["incoming"])
    if op == "getelementptr":
        return f"{ty(x['src_ty'])}, {_vals(a)}"
    if op in ("load", "store"):
        return f"{_vals(a)} align {_opt(x.get('align'))}"
    if op == "alloca":
        return ty(x["alloc_ty"]) + (f", {value(a[0])}" if a else "") + f" align {_opt(x.get('align'))}"
    if op == "call":
        return (f"@{q(x['callee'])} {ty(x['fn_ty'])} ({_vals(a)}) attrs ["
                + " ".join(q(s) for s in x.get("attrs", ())) + "]")
    if op == "br":
        return _lab(x["target"])
    if op == "condbr":
        return f"{value(a[0])}, {_lab(x['true'])}, {_lab(x['false'])}"
    if op == "switch":
        return f"{value(a[0])}, {_lab(x['default'])} [" + ", ".join(f"{v} {_lab(lb)}" for v, lb in x["cases"]) + "]"
    if op == "ret":
        return value(a[0]) if a else ""
    if op == "unreachable":
        return ""
    if op == "shufflevector":
        return _vals(a) + " mask [" + ", ".join("u" if m < 0 else str(m) for m in x["mask"]) + "]"
    if op in ("extractvalue", "insertvalue"):
        return f"{_vals(a)} idx {list(x['indices'])}"
    if op == "atomicrmw":
        return f"{x['op']} {_vals(a)} {x['ordering']}"
    if op == "cmpxchg":
        return f"{_vals(a)} {x['ordering'][0]} {x['ordering'][1]}"
    if op == "fence":
        return x["ordering"]
    raise TypeError(f"unknown instruction {op}")


def instr(i) -> str:
    rest = _rest(i)
    s = f"{i.line}: " + (f"%{q(i.res)} = " if i.res is not None else "") + f"{i.op} {ty(i.ty)}" + _flags(i.flags)
    s += (" " + rest if rest else "")
    return s + "".join(f" !{q(k)} {q(v)}" for k, v in i.extra.get("md", {}).items())


def _strs(xs) -> str:
    return "[" + " ".join(q(s) for s in xs) + "]"


def _optq(x) -> str:
    return "none" if x is None else q(x)


def md_item(x) -> str:
    """A parsed metadata item as text (AIRLean.IR.Parse.MD.render)."""
    if x is None:
        return "null"
    if isinstance(x, MDRef):
        return f"!{int(x)}"
    if isinstance(x, int):
        return str(x)
    if isinstance(x, str):
        return x
    if isinstance(x, list):
        return "!{" + ", ".join(map(md_item, x)) + "}"
    return value(x)


def function(f) -> list:
    out = [("declare @" if f.is_decl else "define @") + q(f.name) + f" {ty(f.ret)} line {f.line} section "
           + _optq(f.section) + " attrs " + _strs(f.attrs)]
    out += [f"  param {ty(p.ty)} %{q(p.name)} {_strs(p.attrs)}" for p in f.params]
    for b in f.blocks:
        out.append("  block " + _lab(b.label))
        out += ["    " + instr(i) for i in b.instrs]
    return out


def global_var(g) -> str:
    return (f"global @{q(g.name)} {ty(g.ty)} as {g.addrspace} {'constant' if g.is_const else 'global'}"
            f" linkage {q(g.linkage)} extinit {str(g.externally_initialized).lower()} section {_optq(g.section)}"
            f" align {_opt(g.align)} line {g.line} init " + ("none" if g.init is None else value(g.init)))


def kernel(k) -> list:
    out = [f"kernel @{q(k.name)} mwg {_opt(k.max_work_group_size)}"]
    for a in k.args:
        out.append(f"  arg {a.index} {a.kind} name {q(md_item(a.name))} type {q(md_item(a.type_name))}"
                   f" size {_opt(a.type_size)} align {_opt(a.align_size)} as {_opt(a.address_space)}"
                   f" loc {_opt(a.location_index)} access {_optq(a.access)} bufsize {_opt(a.buffer_size)}"
                   f" builtin {_optq(a.builtin)} unused {str(a.unused).lower()} raw "
                   + _strs(md_item(x) for x in a.raw))
    return out


def dump(m):
    """The canonical text of module `m`, line by line."""
    yield "triple " + q(m.triple)
    yield "datalayout " + q(m.datalayout)
    for name in sorted(m.types):
        yield f"type %{q(name)} = {ty(m.types[name])}"
    for g in m.globals.values():
        yield global_var(g)
    for f in m.functions.values():
        yield from function(f)
    for k in m.kernels.values():
        yield from kernel(k)
    yield "compile_options " + _strs(m.compile_options)
    yield "static_inits " + _strs(m.static_inits)
    for e in m.function_constants:
        yield (f"fc global {_optq(e['global'])} type {_optq(None if e['type'] is None else md_item(e['type']))}"
               f" name {_optq(None if e['name'] is None else md_item(e['name']))} index {_opt(e['index'])}")
    for k, v in m.attr_groups.items():
        yield f"attributes {q(k)} {q(v)}"
    for k, v in m.metadata.items():
        yield f"md {q(k)} {q(v)}"
