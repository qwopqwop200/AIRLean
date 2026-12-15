"""What the Python callers read of the Python parser's module before they asked Lean (verdictcheck
`kernel`, `kernels`, `guard_site`, lean/AIRLean/Verdict/AirInfo.lean): the reference of
tests/test_air_info.py. `kernel_facts` is the answer `kernel` gives, from `load_kernel`'s module;
`guard_site` is what `patch._guard` read of it."""
from __future__ import annotations

from air_ref.ast import FloatType, IntType, Local, PtrType
from stage_d_ref import _INT_SIZES, _SCALARS, device_store_kind, elem_type


def _elem(type_name: str):
    base = elem_type(type_name)
    return base if base in _SCALARS else "int" if base in _INT_SIZES else None


def arg(a) -> dict:
    return {"index": a.index, "kind": a.kind, "name": a.name, "type_name": a.type_name,
            "address_space": a.address_space, "location_index": a.location_index, "access": a.access,
            "unused": a.unused, "elem": _elem(a.type_name)}


def kernel_facts(module, kernel: str) -> dict:
    fcs = [e for e in module.function_constants or [] if isinstance(e, dict)]
    return {"parsed": True, "args": [arg(a) for a in module.kernels[kernel].args],
            "function_constants": [{k: e.get(k) for k in ("global", "type", "name", "index")} for e in fcs],
            "ext_globals": sorted(g.name for g in module.globals.values() if g.externally_initialized),
            "store_kind": device_store_kind(module)}


def _zero(ty) -> str:
    if isinstance(ty, IntType):
        return "0"
    if isinstance(ty, FloatType):
        return "0.0"
    return "null" if isinstance(ty, PtrType) else "zeroinitializer"


def guard_site(module, kernel: str, line: int):
    hit = next(((fn, b, ins) for fn in module.functions.values() for b in fn.blocks for ins in b.instrs
                if ins.line == line), None)
    if hit is None or hit[0].name != kernel or hit[2].op not in ("load", "store"):
        return None
    fn, blk, acc = hit
    ptr = acc.args[0] if acc.op == "load" else acc.args[1]
    if not isinstance(ptr, Local):
        return None
    gep = next((i for b in fn.blocks for i in b.instrs if i.res == ptr.name), None)
    if gep is None or gep.op != "getelementptr" or len(gep.args) != 2 or not isinstance(gep.args[1], Local):
        return None
    base, idx = gep.args
    params = [p.name for p in fn.params]
    if not isinstance(base, Local) or base.name not in params:
        return None
    args = module.kernels[kernel].args
    k = params.index(base.name)
    if k >= len(args):
        return None
    phis = [i.line for b in fn.blocks for i in b.instrs
            if i.op == "phi" and any(lab == blk.label for _, lab in i.extra.get("incoming", ()))]
    load = acc.op == "load"
    return {"op": acc.op, "res": acc.res, "ty": str(acc.ty) if load else None, "zero": _zero(acc.ty) if load else None,
            "label": blk.label,
            "gep_line": gep.line, "idx": idx.name, "idx_ty": str(idx.ty), "arg": arg(args[k]), "phis": phis}
