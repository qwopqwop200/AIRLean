"""A parsed AIR Module as JSON, read by lean/AIRLean/IR/FromJson.lean. No verdict reads it: the
Lean executables parse the .ll themselves, and `airparse --json` (tests/lean/test_lean_parse.py)
checks that their parse equals this encoding of Python's.

The encoding is compact tagged arrays read back into `AIRLean.IR.Syntax`: only what that syntax
has, no layout and no analysis results. Types: ``["i", bits]``, ``["f", kind]``, ``["void"]``, ``["label"]``,
``["md"]``, ``["p", pointee, as]``, ``["vec", n, t]``, ``["arr", n, t]``,
``["s", [fields], packed]``, ``["n", name]``, ``["fn", ret, [params], vararg]``.
Values: ``["l", name, t]``, ``["g", name, t]``, ``["i", t, v]``, ``["f", t, bits]``,
``["null", t]``, ``["undef", t]``, ``["poison", t]``, ``["zero", t]``, ``["agg", t, [v]]``,
``["gep", t, src, inbounds, base, [idx]]``, ``["cast", t, op, v]``, ``["bin", t, op, [flags], a, b]``,
``["icmp", t, pred, a, b]``, ``["fcmp", t, pred, a, b]``, ``["select", t, c, a, b]``, ``["mdv", text]``.
Instructions: ``{"r", "t", "o", "a", "fl", "p", "x", "ln"}`` (result, type, opcode, operands,
flags, predicate, op-specific extras, line), as in `air_ref.ast.Instr`.
"""
from __future__ import annotations

import json

from .ast import (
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
    Unsupported,
    VecType,
    VoidType,
    ZeroInit,
)


def ty(t):
    if t is None:
        return None
    if isinstance(t, IntType):
        return ["i", t.bits]
    if isinstance(t, FloatType):
        return ["f", t.kind]
    if isinstance(t, VoidType):
        return ["void"]
    if isinstance(t, LabelType):
        return ["label"]
    if isinstance(t, MetadataType):
        return ["md"]
    if isinstance(t, PtrType):
        return ["p", ty(t.pointee), t.addrspace]
    if isinstance(t, VecType):
        return ["vec", t.n, ty(t.elem)]
    if isinstance(t, ArrType):
        return ["arr", t.n, ty(t.elem)]
    if isinstance(t, StructType):
        if t.name is not None:
            return ["n", t.name]
        return ["s", [ty(f) for f in t.fields], t.packed]
    if isinstance(t, NamedTypeRef):
        return ["n", t.name]
    if isinstance(t, FuncType):
        return ["fn", ty(t.ret), [ty(p) for p in t.params], t.vararg]
    raise Unsupported(f"type {t!r}")


def val(v):
    if isinstance(v, Local):
        return ["l", v.name, ty(v.ty)]
    if isinstance(v, GlobalRef):
        return ["g", v.name, ty(v.ty)]
    if isinstance(v, ConstInt):
        return ["i", ty(v.ty), v.value]
    if isinstance(v, ConstFloat):
        return ["f", ty(v.ty), v.bits]
    if isinstance(v, ConstNull):
        return ["null", ty(v.ty)]
    if isinstance(v, Undef):
        return ["undef", ty(v.ty)]
    if isinstance(v, Poison):
        return ["poison", ty(v.ty)]
    if isinstance(v, ZeroInit):
        return ["zero", ty(v.ty)]
    if isinstance(v, ConstAgg):
        return ["agg", ty(v.ty), [val(e) for e in v.elems]]
    if isinstance(v, ConstExpr):
        if v.op == "getelementptr":
            return ["gep", ty(v.ty), ty(dict(v.extra).get("src_ty")), "inbounds" in v.flags,
                    val(v.args[0]), [val(a) for a in v.args[1:]]]
        if v.op in CASTS:
            return ["cast", ty(v.ty), v.op, val(v.args[0])]
        if v.op in ("icmp", "fcmp"):
            return [v.op, ty(v.ty), dict(v.extra)["pred"], val(v.args[0]), val(v.args[1])]
        if v.op == "select":
            return ["select", ty(v.ty)] + [val(a) for a in v.args]
        return ["bin", ty(v.ty), v.op, sorted(v.flags), val(v.args[0]), val(v.args[1])]
    if isinstance(v, MetadataValue):
        return ["mdv", v.text]
    raise Unsupported(f"value {v!r}")


def _extra(ins):
    x = ins.extra
    o = ins.op
    if o == "phi":
        return {"incoming": [[val(v), lbl] for v, lbl in x["incoming"]]}
    if o == "getelementptr":
        return {"src_ty": ty(x["src_ty"])}
    if o in ("load", "store"):
        return {"align": x.get("align")}
    if o == "alloca":
        return {"alloc_ty": ty(x["alloc_ty"]), "align": x.get("align")}
    if o == "call":
        return {"callee": x["callee"], "fn_ty": ty(x["fn_ty"]), "attrs": list(x.get("attrs") or ())}
    if o == "br":
        return {"target": x["target"]}
    if o == "condbr":
        return {"true": x["true"], "false": x["false"]}
    if o == "switch":
        return {"default": x["default"], "cases": [[c, lbl] for c, lbl in x["cases"]]}
    if o == "shufflevector":
        return {"mask": list(x["mask"])}
    if o in ("extractvalue", "insertvalue"):
        return {"indices": list(x["indices"])}
    if o == "atomicrmw":
        return {"op": x["op"], "ordering": x.get("ordering")}
    if o == "cmpxchg":
        return {"ordering": list(x.get("ordering") or ("seq_cst", "seq_cst")),
                "weak": "weak" in ins.flags}
    if o == "fence":
        return {"ordering": x.get("ordering")}
    return {}


def instr(ins):
    d = {"r": ins.res, "t": ty(ins.ty), "o": ins.op, "a": [val(a) for a in ins.args],
         "ln": ins.line, "x": _extra(ins)}
    if ins.flags:
        d["fl"] = sorted(ins.flags)
    if ins.pred is not None:
        d["p"] = ins.pred
    return d


def _karg(a):
    return {"index": a.index, "kind": a.kind, "name": a.name, "type_name": a.type_name,
            "type_size": a.type_size, "location": a.location_index,
            "buffer_size": a.buffer_size, "builtin": a.builtin, "address_space": a.address_space}


def module(m) -> dict:
    """The Module as a JSON-ready dict (`AIRLean.IR.Syntax.Module`)."""
    return {
        "datalayout": m.datalayout,
        "types": [[n, ty(StructType(t.fields, t.packed))] for n, t in m.types.items()
                  if not getattr(t, "opaque", False)],
        "globals": [{"name": g.name, "ty": ty(g.ty), "as": g.addrspace, "const": g.is_const,
                     "init": None if g.init is None else val(g.init), "line": g.line}
                    for g in m.globals.values()],
        "functions": [{"name": f.name, "ret": ty(f.ret), "line": f.line,
                       "params": [[ty(p.ty), p.name] for p in f.params],
                       "blocks": [[b.label, [instr(i) for i in b.instrs]] for b in f.blocks]}
                      for f in m.functions.values()],
        "kernels": [{"name": k.name, "args": [_karg(a) for a in k.args]}
                    for k in m.kernels.values()],
    }


def dumps(m) -> str:
    return json.dumps(module(m), separators=(",", ":"))
