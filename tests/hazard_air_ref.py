"""The Python AIR facts the inter-dispatch checker used before Lean computed them (hazardcheck
`air`, lean/AIRLean/HazardAir.lean): the reference `tests/test_hazard_air.py` pins Lean's answer
to. `facts(mod, kernel, fcs)` gives what hazard.bindings reads from Lean's answer."""
from __future__ import annotations

import re
from types import SimpleNamespace


def _fc_disabled(mod, fcs: dict, ka) -> bool:
    """`Machine._fc_arg_disabled(...) is True` for kernel argument `ka`."""
    raw = list(ka.raw or ())
    if "air.function_constant" not in raw:
        return False
    try:
        ref = raw[raw.index("air.function_constant") + 1]
        text = (mod.metadata or {}).get(str(ref), "")
        names = re.findall(r'!"([^"]+)"', text)
        name = names[-1] if names else None
        idx = next((e.get("index") for e in (mod.function_constants or [])
                    if e.get("name") == name), None)
        fc = (fcs or {}).get(str(idx))
        if fc is None:
            return False
        v = fc.get("value")
        return (v is False) or (v == 0)
    except Exception:  # noqa: BLE001
        return False


def binding_modes(mod, kernel: str, fcs: dict):
    """`bindings._binding_modes` of a parsed module (None when unknown)."""
    from sem_ref.layout import Layout
    from sem_ref.machine import holder_type
    try:
        k = (mod.kernels or {}).get(kernel)
        kfn = mod.functions.get(kernel)
        if k is None or kfn is None:
            return None
        L = Layout(mod)
        ro, declared, unused, declared_ro, types = set(), set(), set(), set(), {}
        for ka in k.args:
            if ka.kind != "buffer":
                continue
            declared.add(ka.location_index)
            types[ka.location_index] = holder_type(L, ka.type_name, L.resolve(kfn.params[ka.index].ty))
            if ka.unused or _fc_disabled(mod, fcs, ka):
                unused.add(ka.location_index)
            pa = kfn.params[ka.index]
            if ka.access == "read" or ka.address_space == 2:
                declared_ro.add(ka.location_index)
            if (ka.location_index in unused or "readonly" in (pa.attrs or ())
                    or ka.access == "read" or ka.address_space == 2):
                ro.add(ka.location_index)
        return (ro, declared, unused, forms_pointers(mod, kernel), declared_ro, types)
    except Exception:  # noqa: BLE001
        return None


def forms_pointers(mod, kernel: str) -> bool:
    """`bindings._forms_pointers`."""
    from air_ref.ast import ArrType, ConstExpr, NamedTypeRef, PtrType, StructType, VecType

    def has_ptr(t, depth=0) -> bool:
        if depth > 8:
            return True
        if isinstance(t, NamedTypeRef):
            t = mod.types.get(t.name)
            if t is None:
                return True
        if isinstance(t, PtrType):
            return True
        if isinstance(t, (VecType, ArrType)):
            return has_ptr(t.elem, depth + 1)
        if isinstance(t, StructType):
            return any(has_ptr(f, depth + 1) for f in t.fields)
        return False

    def const_inttoptr(v, depth=0) -> bool:
        if isinstance(v, ConstExpr):
            return v.op == "inttoptr" or (depth < 16 and any(const_inttoptr(a, depth + 1)
                                                             for a in v.args))
        return False
    seen, todo = set(), [kernel]
    while todo:
        name = todo.pop()
        if name in seen:
            continue
        seen.add(name)
        fn = mod.functions.get(name)
        if fn is None:
            return True
        if fn.is_decl:
            if not (name.startswith("air.") or name.startswith("llvm.")) or has_ptr(fn.ret):
                return True
            continue
        for blk in fn.blocks:
            for ins in blk.instrs:
                if ins.op == "inttoptr":
                    return True
                if ins.op in ("load", "atomicrmw", "cmpxchg") and ins.ty is not None and has_ptr(ins.ty):
                    return True
                if ins.op == "call":
                    callee = ins.extra.get("callee")
                    if not callee:
                        return True
                    todo.append(callee)
                vals = list(ins.args) + [v for v, _lbl in (ins.extra.get("incoming") or ())]
                if any(const_inttoptr(a) for a in vals):
                    return True
    return False


def host_sync(mod) -> bool:
    """`host._host_sync` of a parsed module."""
    from sem_ref.machine import _uses_atomics
    return _uses_atomics(mod) or any("volatile" in (ins.flags or ()) for fn in mod.functions.values()
                                     for blk in fn.blocks for ins in blk.instrs)


def tg_declared(mod, kernel: str):
    """The declared, used threadgroup argument indices (`launch._declared_tg_memory`)."""
    k = (mod.kernels or {}).get(kernel)
    if k is None:
        return None
    return {ka.location_index for ka in k.args if ka.kind == "threadgroup" and not ka.unused}


def facts(mod, kernel: str, fcs: dict) -> SimpleNamespace:
    return SimpleNamespace(modes=binding_modes(mod, kernel, fcs), forms=forms_pointers(mod, kernel),
                           sync=host_sync(mod), tg=tg_declared(mod, kernel))
