"""The inter-dispatch checker's AIR facts come from Lean (hazardcheck `air`, lean/AIRLean/
HazardAir.lean; `hazard.bindings.air_facts`): on the committed leandiff cases and regression
kernels they equal the Python definitions they replaced (tests/hazard_air_ref.py): the bindings'
read-only, declared, unused and declared read-only indices and element types, whether the
kernel forms pointers from data, whether it may synchronise with the CPU, and its declared
threadgroup arguments."""
from __future__ import annotations

import gzip
import json
from pathlib import Path

import leandiff
import pytest

from airlean.hazard.bindings import air_facts
from air_ref import air_file
from hazard_air_ref import facts

pytestmark = pytest.mark.lean
DATA = Path(__file__).parent
CASES = leandiff.case_dirs([DATA / "data" / "leandiff"])
REGRESS = DATA / "fixtures" / "regress"


def _same(mod, kernel: str, fcs: dict) -> None:
    want, got = facts(mod, kernel, fcs), air_facts(air_file(mod), kernel, fcs)
    assert got is not None
    assert (got["forms_pointers"], got["host_sync"]) == (want.forms, want.sync)
    m = got["modes"]
    if want.modes is None:
        assert isinstance(m, str), m
        return
    ro, declared, unused, forms, declared_ro, types = want.modes
    assert forms == want.forms
    assert (set(m["ro"]), set(m["declared"]), set(m["unused"]), set(m["declared_ro"])) == (
        ro, declared, unused, declared_ro)
    assert {int(k): v for k, v in m["types"].items()} == types
    assert set(m["tg_declared"]) == want.tg


@pytest.mark.parametrize("path", CASES, ids=lambda p: p.name)
def test_leandiff_cases(path):
    from air_ref.parse import load_kernel, parse_module
    case = leandiff.load_case(path)
    if case.get("parser") == "parse_module":
        mod = parse_module((path / case["air"]).read_text(), case["air"])
    else:
        mod = load_kernel(str(path / case["air"]), case["kernel"], use_cache=False)
    d = leandiff._dispatch(case, path)
    _same(mod, case["kernel"], d.function_constants or {})
    # every function constant off, then on: arguments they guard become unused or not
    fcs = {str(e["index"]): {"value": v} for e in (mod.function_constants or [])
           if e.get("index") is not None for v in (False,)}
    _same(mod, case["kernel"], fcs)
    _same(mod, case["kernel"], {k: {"value": True} for k in fcs})


@pytest.mark.parametrize("entry", json.loads((REGRESS / "manifest.json").read_text()),
                         ids=lambda e: e["id"])
def test_regression_kernels(entry, tmp_path):
    from air_ref.parse import load_kernel
    from airlean.dispatch import Dispatch
    lines = gzip.decompress((REGRESS / entry["dispatch"]).read_bytes()).decode().splitlines()
    fcs = Dispatch.from_json(lines[0]).function_constants or {}
    for key in ("buggy_ll", "fixed_ll"):
        if not entry.get(key):
            continue
        ll = tmp_path / f"{key}.ll"
        ll.write_bytes(gzip.decompress((REGRESS / entry[key]).read_bytes()))
        _same(load_kernel(str(ll), entry["kernel"], use_cache=False), entry["kernel"], fcs)


def test_text_lean_cannot_parse_is_unknown():
    from types import SimpleNamespace
    mod = SimpleNamespace(text="this is not AIR\n", source_path="", functions={}, static_inits=())
    assert air_facts(air_file(mod), "k") is None


TG = ("define void @k(i32 addrspace(1)* %out, i32 addrspace(1)* %in, i32 %gid, "
      "float addrspace(3)* %t) {\n")
TG_MD = """
!air.kernel = !{!0}
!0 = !{void (i32 addrspace(1)*, i32 addrspace(1)*, i32, float addrspace(3)*)* @k, !1, !2}
!1 = !{}
!2 = !{!3, !4, !5, !6}
!3 = !{i32 0, !"air.buffer", !"air.location_index", i32 0, i32 1, !"air.read_write", !"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4, !"air.arg_type_name", !"int", !"air.arg_name", !"out"}
!4 = !{i32 1, !"air.buffer", !"air.location_index", i32 1, i32 1, !"air.read", !"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4, !"air.arg_type_name", !"int", !"air.arg_name", !"in"}
!5 = !{i32 2, !"air.thread_position_in_grid", !"air.arg_type_name", !"uint", !"air.arg_name", !"gid"}
!6 = !{i32 3, !"air.threadgroup", !"air.location_index", i32 2, i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4, !"air.arg_type_name", !"float", !"air.arg_name", !"t"}
"""
PP = "  %pp = bitcast i32 addrspace(1)* %in to i32 addrspace(1)* addrspace(1)*\n"


@pytest.mark.parametrize("body, extra, forms, sync", [
    ("  ret void", "", False, False),
    ("  %a = zext i32 %gid to i64\n  %p = inttoptr i64 %a to i32 addrspace(1)*\n"
     "  store i32 1, i32 addrspace(1)* %p, align 4\n  ret void", "", True, False),
    (PP + "  %q = load i32 addrspace(1)*, i32 addrspace(1)* addrspace(1)* %pp, align 8\n  ret void",
     "", True, False),
    ("  store i32 1, i32 addrspace(1)* inttoptr (i64 64 to i32 addrspace(1)*), align 4\n  ret void",
     "", True, False),
    ("  call void @ext()\n  ret void", "declare void @ext()\n", True, False),
    ("  %r = call i8* @air.mystery()\n  ret void", "declare i8* @air.mystery()\n", True, False),
    ("  call void @helper()\n  ret void",
     "define void @helper() {\n  %p = inttoptr i64 8 to i32*\n  ret void\n}\n", True, False),
    ("  call void @helper()\n  ret void",
     "define void @helper() {\n  ret void\n}\n", False, False),
    ("  %v = load volatile i32, i32 addrspace(1)* %in, align 4\n  ret void", "", False, True),
    ("  %v = atomicrmw add i32 addrspace(1)* %out, i32 1 seq_cst\n  ret void", "", False, True),
])
def test_handwritten_kernels(body, extra, forms, sync):
    from test_sem_ir import mod
    m = mod(body, extra)
    assert (facts(m, "k", {}).forms, facts(m, "k", {}).sync) == (forms, sync)
    _same(m, "k", {})


def test_threadgroup_arguments():
    from test_sem_ir import DECLS, DL
    from air_ref.parse import parse_module
    m = parse_module(DL + TG + "  ret void\n}\n" + DECLS + TG_MD, "t.ll")
    assert facts(m, "k", {}).tg == {2}
    _same(m, "k", {})
