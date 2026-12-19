"""Lean layout, GEP and memory encoding against the interpreter's.

`lake exe airlean-test memcheck` (lean/Cmd/MemCheck.lean) answers, in one batch, layout, GEP and encode/decode
queries computed by lean/AIRLean/Sem/Layout.lean and Sem/Mem.lean. Each answer must equal
tests/sem_ref/layout.py (`Layout.info`, `Layout.field_offsets`, `Codec.encode`, `Codec.decode`)
and `Machine.gep_terms`, on every type of the regression fixtures' AIR (and of tests/kernels
when the Metal toolchain is there) and on seeded random types, values and bytes. A failure of
one side is a failure of the other (both `err`).
"""
from __future__ import annotations

import gzip
import json
import random
import subprocess
from pathlib import Path
from types import SimpleNamespace

import pytest
from air_ref.ast import (
    ArrType,
    ConstInt,
    FloatType,
    FuncType,
    IntType,
    LabelType,
    MetadataType,
    NamedTypeRef,
    PtrType,
    StructType,
    VecType,
    VoidType,
)
from air_ref.parse import parse_module
from conftest import lean_bin
from sem_ref.layout import FLOAT_FROM_BITS, FLOAT_TO_BITS, Codec, Layout
from sem_ref.machine import Machine
from sem_ref.state import PTR_CENTER, PTR_SHIFT, RAW_UIDS

pytestmark = pytest.mark.lean

TESTS = Path(__file__).resolve().parents[1]
AIR_DL = ("e-p:64:64:64-i1:8:8-i8:8:8-i16:16:16-i32:32:32-i64:64:64-f32:32:32-f64:64:64-"
          "v16:16:16-v24:32:32-v32:32:32-v48:64:64-v64:64:64-v96:128:128-v128:128:128-"
          "v192:256:256-v256:256:256-v512:512:512-v1024:1024:1024-n8:16:32")
# other datalayouts: AIR's defaults, and overrides that move integer and vector alignments
DLS = (AIR_DL, "", "e-i64:32:32-i16:8:8-v64:32:32-v96:32:32")


@pytest.fixture(scope="module")
def memcheck():
    exe = lean_bin("memcheck") / "memcheck"

    def run(lines):
        out = subprocess.run([exe], input="".join(x + "\n" for x in lines), capture_output=True,
                             text=True, timeout=600, check=True).stdout.splitlines()
        assert len(out) == len(lines)
        return out
    return run


# --------------------------------------------------------------------------- tokens

def tt(t) -> str:
    """The memcheck token form of a type."""
    if isinstance(t, IntType):
        return f"i {t.bits}"
    if isinstance(t, FloatType):
        return t.kind
    if isinstance(t, PtrType):
        return f"p {t.addrspace} {tt(t.pointee)}"
    if isinstance(t, VecType):
        return f"v {t.n} {tt(t.elem)}"
    if isinstance(t, ArrType):
        return f"a {t.n} {tt(t.elem)}"
    if isinstance(t, StructType):
        if t.opaque:
            return f"n {t.name}"
        return " ".join([f"s {int(t.packed)} {len(t.fields)}"] + [tt(f) for f in t.fields])
    if isinstance(t, NamedTypeRef):
        return f"n {t.name}"
    if isinstance(t, FuncType):
        return " ".join([f"fn {tt(t.ret)} {len(t.params)}"] + [tt(p) for p in t.params]
                        + [str(int(t.vararg))])
    return {VoidType: "void", LabelType: "label", MetadataType: "metadata"}[type(t)]


def ptr_addr(uid: int, off: int) -> int:
    """The interpreter's address of offset `off` in allocation `uid` (Alloc.base); uid 0: raw."""
    return off if uid == 0 else (uid << PTR_SHIFT) + PTR_CENTER + off


def ptr_of_addr(x: int) -> tuple:
    uid = x >> PTR_SHIFT
    return (0, x) if uid < RAW_UIDS else (uid, x - ptr_addr(uid, 0))


def val_tokens(L, t, v) -> str:
    """The memcheck token form of an interpreter value `v` of type `t`."""
    t = L.resolve(t)
    if isinstance(t, IntType):
        return f"i {t.bits} {v}"
    if isinstance(t, FloatType):
        return f"f {t.kind} {FLOAT_TO_BITS[t.kind](v)}"
    if isinstance(t, PtrType):
        return "p {} {} {}".format(t.addrspace, *ptr_of_addr(v))
    if isinstance(t, StructType):
        return " ".join([f"a {len(t.fields)}"] + [val_tokens(L, f, e) for f, e in zip(t.fields, v)])
    tag = "v" if isinstance(t, VecType) else "a"
    return " ".join([f"{tag} {t.n}"] + [val_tokens(L, t.elem, e) for e in v])


# --------------------------------------------------------------------------- types

def module_types(m) -> set:
    """Every type the module's AIR mentions, with their component types."""
    seen = set()

    def add(t):
        if t is None or t in seen:
            return
        seen.add(t)
        for s in ((t.pointee,) if isinstance(t, PtrType) else (t.elem,)
                  if isinstance(t, (VecType, ArrType)) else t.fields
                  if isinstance(t, StructType) else (t.ret, *t.params)
                  if isinstance(t, FuncType) else ()):
            add(s)
    for t in m.types.values():
        add(t)
    for g in m.globals.values():
        add(g.ty)
    for f in m.functions.values():
        add(f.ret)
        for p in f.params:
            add(p.ty)
        for b in f.blocks:
            for ins in b.instrs:
                add(ins.ty)
                for a in ins.args:
                    add(getattr(a, "ty", None))
                for k in ("src_ty", "alloc_ty"):
                    add(ins.extra.get(k))
    return seen


def module_geps(m) -> list:
    """(source type, constant indices) of every GEP of the module with constant indices."""
    out = []
    for f in m.functions.values():
        for b in f.blocks:
            for ins in b.instrs:
                if ins.op == "getelementptr" and all(isinstance(a, ConstInt) for a in ins.args[1:]):
                    out.append((ins.extra["src_ty"], list(ins.args[1:])))
    return out


def rand_type(rng, depth=0):
    r = rng.random()
    if depth >= 3 or r < 0.45:
        k = rng.random()
        if k < 0.45:
            return IntType(rng.choice([1, 8, 8, 16, 32, 32, 64, 24, 9, 17, 33, 48, 128]))
        if k < 0.8:
            return FloatType(rng.choice(["half", "bfloat", "float", "double"]))
        return PtrType(rng.choice([IntType(8), FloatType("float")]), rng.choice([0, 1, 2, 3]))
    if r < 0.65:
        e = rand_type(rng, 3)
        if isinstance(e, IntType) and e.bits > 64:
            e = IntType(1)
        return VecType(rng.choice([1, 2, 3, 4, 8, 16]), e)
    if r < 0.8:
        return ArrType(rng.choice([0, 1, 2, 3, 5]), rand_type(rng, depth + 1))
    return StructType(tuple(rand_type(rng, depth + 1) for _ in range(rng.randint(0, 4))),
                      packed=rng.random() < 0.3)


def rand_value(L, t, rng):
    """A random interpreter value of type `t` (ints and float bit patterns biased to edges)."""
    t = L.resolve(t)
    if isinstance(t, IntType):
        return rng.choice([0, 1, (1 << t.bits) - 1, rng.getrandbits(t.bits)])
    if isinstance(t, FloatType):
        bits = rng.choice([rng.getrandbits(t.bits), (1 << t.bits) - 1,
                           {"half": 0x7E00, "bfloat": 0x7FC0, "float": 0x7FC00000,
                            "double": 0x7FF8 << 48}[t.kind], 1])
        return FLOAT_FROM_BITS[t.kind](bits)
    if isinstance(t, PtrType):
        if rng.random() < 0.3:
            return ptr_addr(0, rng.choice([0, rng.getrandbits(32), rng.getrandbits(48)]))
        return ptr_addr(rng.choice([RAW_UIDS, RAW_UIDS + 7, (1 << 24) - 1]),
                        rng.randrange(-(1 << 39), 1 << 39))
    if isinstance(t, StructType):
        return tuple(rand_value(L, f, rng) for f in t.fields)
    return tuple(rand_value(L, t.elem, rng) for _ in range(t.n))


def rand_gep(L, t, rng) -> list:
    idx = [ConstInt(IntType(rng.choice([32, 64])), rng.randint(-3, 3))]
    cur = t
    while rng.random() < 0.8:
        cur = L.resolve(cur)
        if isinstance(cur, StructType) and cur.fields:
            k = rng.randrange(len(cur.fields))
            idx.append(ConstInt(IntType(32), k))
            cur = cur.fields[k]
        elif isinstance(cur, (ArrType, VecType)):
            idx.append(ConstInt(IntType(rng.choice([16, 32, 64])), rng.randint(-2, cur.n + 1)))
            cur = cur.elem
        else:
            break
    return idx


# --------------------------------------------------------------------------- the comparison

def _py(f):
    try:
        return f()
    except Exception as e:  # noqa: BLE001 - any failure: Lean must fail too
        return f"err {type(e).__name__}: {e}"


def _layout(L, t) -> str:
    s, a, al = L.info(t)
    rt = L.resolve(t)
    x = "-"
    if isinstance(rt, StructType):
        x = "s " + (",".join(map(str, L.field_offsets(rt))) or "-")
    elif isinstance(rt, (ArrType, VecType)):
        offs = L.field_offsets(rt)
        stride = L.field_offsets(type(rt)(2, rt.elem))[1]
        assert offs == tuple(i * stride for i in range(rt.n))
        x = f"e {stride}"
    return f"ok {s} {a} {al} {x}"


def _encode(L, t, v) -> str:
    c = Codec(L, t)
    buf = bytearray(c.size)
    c.encode(v, buf, 0)
    st = bytearray([2]) * c.size           # Lean: padding bytes are undef
    for lo, _k, n in c.leaves:
        st[lo:lo + n] = bytes([1]) * n
    return f"ok {buf.hex()} {st.hex()}"


def _wide(L, t) -> bool:
    """An integer wider than 128 bits inside `t`: Python codes it, the Lean values (`Val.int` /
    `Val.wide`) stop at 128 bits, so Lean answers `err` (a documented model choice: cannot check)."""
    t = L.resolve(t)
    if isinstance(t, IntType):
        return t.bits > 128
    if isinstance(t, StructType):
        return any(_wide(L, f) for f in t.fields)
    return isinstance(t, (VecType, ArrType)) and t.n > 0 and _wide(L, t.elem)


def _decode(L, t, data) -> str:
    return "ok " + val_tokens(L, t, Codec(L, t).decode(data, 0))


def compare(run, modules, rng) -> list:
    """Queries for every type of each (datalayout, named types, types, GEPs) group; the list of
    disagreements (query, Python, Lean)."""
    lines, want = [], []
    for dl, named, types, geps in modules:
        L = Layout(SimpleNamespace(datalayout=dl, types=named))
        lines.append(f"dl {dl}")
        want.append("ok")
        for name, st in named.items():
            if not st.opaque:
                lines.append(f"type {name} {tt(st)}")
                want.append("ok")
        for t in sorted(types, key=str):
            lines.append(f"layout {tt(t)}")
            want.append(_py(lambda: _layout(L, t)))
            if not want[-1].startswith("ok"):
                continue
            for _ in range(2):
                idx = rand_gep(L, t, rng)
                geps.append((t, idx))
            codec = _py(lambda: Codec(L, t))
            if isinstance(codec, str):
                continue
            wide = _wide(L, t)
            for _ in range(3):
                v = rand_value(L, t, rng)
                lines.append(f"enc {tt(t)} {val_tokens(L, t, v)}")
                want.append("err" if wide else _py(lambda: _encode(L, t, v)))
                data = bytes(rng.getrandbits(8) for _ in range(codec.size))
                lines.append(f"dec {tt(t)} {data.hex()}")
                want.append("err" if wide else _py(lambda: _decode(L, t, data)))
        fake = SimpleNamespace(layout=L)
        for t, idx in geps:
            lines.append(f"gep {tt(t)} {len(idx)} "
                         + " ".join(f"{i.ty.bits} {i.value & ((1 << i.ty.bits) - 1)}" for i in idx))
            want.append(_py(lambda: f"ok {Machine.gep_terms(fake, t, idx, None)[0]}"))
    got = run(lines)
    return [(q, w, g) for q, w, g in zip(lines, want, got)
            if w != g and not (w.startswith("err") and g.startswith("err"))]


def _fixture_modules():
    manifest = json.loads((TESTS / "fixtures" / "regress" / "manifest.json").read_text())
    for c in manifest:
        for k in ("buggy_ll", "fixed_ll"):
            if k in c:
                text = gzip.decompress((TESTS / "fixtures" / "regress" / c[k]).read_bytes()).decode()
                yield parse_module(text, c[k])


def _groups(mods):
    return [(m.datalayout, m.types, module_types(m), module_geps(m)) for m in mods]


def test_layout_and_codec_match_python_on_fixtures(memcheck):
    """Every type and constant GEP of the regression fixtures' AIR."""
    bad = compare(memcheck, _groups(_fixture_modules()), random.Random(1))
    assert bad == [], bad[:5]


def test_layout_and_codec_match_python_on_random_types(memcheck):
    """Seeded random types (odd integer widths, half/bfloat/bool vectors, packed structs, i1,
    pointers in every address space) under three datalayouts."""
    rng = random.Random(2)
    groups = [(dl, {}, {rand_type(rng) for _ in range(300)}, []) for dl in DLS]
    bad = compare(memcheck, groups, rng)
    assert bad == [], bad[:5]


@pytest.mark.toolchain
def test_layout_and_codec_match_python_on_test_kernels(memcheck):
    from conftest import compile_test_kernel
    mods = [parse_module(Path(compile_test_kernel(p)).read_text(), p.name)
            for p in sorted((TESTS / "kernels").glob("*.metal"))]
    bad = compare(memcheck, _groups(mods), random.Random(3))
    assert bad == [], bad[:5]
