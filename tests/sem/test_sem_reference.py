"""Interpreter semantics against independent references, GPU-free.

* Integer binops, icmp, fptosi / fptoui and the llvm.* integer intrinsics against a
  transcription of the LLVM 14 LangRef: poison (nsw / nuw / exact, shift >= width, cast out of
  range) and immediate UB (division by zero, signed INT_MIN / -1) at widths 1 to 64, through
  both the scalar functions and the register closures the interpreter runs.
* Type layout (tests/sem_ref/layout.py) against LLVM's own DataLayout (llvmlite) for every named struct of
  the committed AIR fixtures and a list of scalar, vector, array and struct types.
* The AIR parser against LLVM's parser (llvmlite) on every kernel of the committed fixtures:
  blocks, opcode sequence, operand counts and scalar constants (scripts/parse_crosscheck.py).
"""
from __future__ import annotations

import gzip
import importlib.util
import itertools
import random
import re
from pathlib import Path
from types import SimpleNamespace

import numpy as np
import pytest
from air_ref.parse import load_kernel, parse_module
from sem_ref import run_dispatch as _ref_run_dispatch
from sem_ref.compile import make_icmp_fn, make_int_binop_closure, make_int_scalar_fn
from sem_ref.layout import Layout
from sem_ref.state import Bad
from test_sem_ir import kinds, mod, out

from airlean.dispatch import BufferBinding, Dispatch


def run(body, n=4, inp=None, extra="", **kw):
    inp = np.arange(n, dtype=np.int32) if inp is None else inp
    bufs = [BufferBinding(0, 4 * n, data=bytes(4 * n), data_valid=True),
            BufferBinding(1, inp.nbytes, data=inp.tobytes(), data_valid=True)]
    d = Dispatch(kernel="k", dispatch_kind="threads", grid=(n, 1, 1),
                 threads_per_threadgroup=(n, 1, 1), buffers=bufs)
    r = _ref_run_dispatch(mod(body, extra), d, **kw)
    assert r.unsupported is None, r.unsupported
    return r

ROOT = Path(__file__).resolve().parents[2]
FIXTURES = sorted((ROOT / "tests/fixtures/regress").glob("*.ll.gz"))
WIDTHS = (1, 8, 16, 32, 64)


# --------------------------------------------------------------------------- LangRef integers

def _s(x, w):
    return x - (1 << w) if x >> (w - 1) else x


def langref(op, flags, w, x, y):
    """LLVM 14 LangRef: ("ub",), ("poison",) or ("val", r) for `op flags iW x, y`."""
    m = (1 << w) - 1
    sx, sy = _s(x, w), _s(y, w)
    smin, smax = -(1 << (w - 1)), (1 << (w - 1)) - 1
    if op in ("add", "sub", "mul"):
        f = {"add": lambda a, b: a + b, "sub": lambda a, b: a - b, "mul": lambda a, b: a * b}[op]
        if "nuw" in flags and not 0 <= f(x, y) <= m:
            return ("poison",)
        if "nsw" in flags and not smin <= f(sx, sy) <= smax:
            return ("poison",)
        return ("val", f(x, y) & m)
    if op in ("and", "or", "xor"):
        return ("val", {"and": x & y, "or": x | y, "xor": x ^ y}[op])
    if op in ("shl", "lshr", "ashr"):
        if y >= w:
            return ("poison",)
        if op == "shl":
            r = (x << y) & m
            if "nuw" in flags and r >> y != x:
                return ("poison",)
            if "nsw" in flags and _s(r, w) >> y != sx:
                return ("poison",)
            return ("val", r)
        r = (x >> y) if op == "lshr" else (sx >> y) & m
        if "exact" in flags and x & ((1 << y) - 1):
            return ("poison",)
        return ("val", r)
    if y == 0:
        return ("ub",)
    if op in ("udiv", "urem"):
        if op == "udiv" and "exact" in flags and x % y:
            return ("poison",)
        return ("val", x // y if op == "udiv" else x % y)
    if sx == smin and sy == -1:
        return ("ub",)
    q = abs(sx) // abs(sy) * (1 if (sx < 0) == (sy < 0) else -1)     # rounds toward zero
    if op == "sdiv":
        if "exact" in flags and q * sy != sx:
            return ("poison",)
        return ("val", q & m)
    return ("val", (sx - q * sy) & m)                                 # srem: sign of x


FLAGS = {"add": ((), ("nsw",), ("nuw",), ("nsw", "nuw")), "sub": ((), ("nsw",), ("nuw",), ("nsw", "nuw")),
         "mul": ((), ("nsw",), ("nuw",), ("nsw", "nuw")), "shl": ((), ("nsw",), ("nuw",), ("nsw", "nuw")),
         "lshr": ((), ("exact",)), "ashr": ((), ("exact",)), "udiv": ((), ("exact",)),
         "sdiv": ((), ("exact",)), "urem": ((),), "srem": ((),), "and": ((),), "or": ((),), "xor": ((),)}


def _operands(w, rng):
    m = (1 << w) - 1
    edge = {0, 1, 2, 3, w - 1, w, w + 1, m, m - 1, 1 << (w - 1), (1 << (w - 1)) - 1,
            (1 << (w - 1)) + 1, m // 3}
    edge = sorted(v & m for v in edge)
    pairs = list(itertools.product(edge, edge))
    pairs += [(rng.getrandbits(w), rng.getrandbits(w)) for _ in range(300)]
    pairs += [(rng.getrandbits(w), rng.randrange(w + 2) & m) for _ in range(100)]   # shift counts
    return pairs


class _M:
    """The machine as an integer closure sees it: division UB and Bad values are recorded."""

    def __init__(self):
        self.ub = []

    def tid_of(self, fr):
        return 0

    def report_div(self, fr, line, msg, tainted):
        self.ub.append(msg)

    def report_bad(self, fr, b, line, use):
        raise AssertionError("untainted operands are never Bad")


def _closure_result(op, flags, w, x, y):
    M = _M()
    fr = SimpleNamespace(R=[x, y, None], S=[0, 0, 0], th=SimpleNamespace(pt=False))
    make_int_binop_closure(M, op, frozenset(flags), w, 0, 1, 2, 7)(fr)
    if M.ub:
        return ("ub",)
    return ("poison",) if fr.S[2].__class__ is Bad else ("val", fr.R[2])


def _scalar_result(op, flags, w, x, y):
    r, msg = make_int_scalar_fn(op, frozenset(flags), w)(x, y)
    if msg is None:
        return ("val", r)
    return ("ub",) if msg.startswith("div") else ("poison",)


@pytest.mark.parametrize("w", WIDTHS)
def test_int_binops_follow_langref(w):
    rng = random.Random(w)
    pairs = _operands(w, rng)
    bad = []
    for op, fls in FLAGS.items():
        for flags in fls:
            for x, y in pairs:
                want = langref(op, flags, w, x, y)
                for how, got in (("scalar", _scalar_result(op, flags, w, x, y)),
                                 ("closure", _closure_result(op, flags, w, x, y))):
                    if got != want:
                        bad.append((how, op, flags, w, x, y, got, want))
    assert bad[:5] == []


@pytest.mark.parametrize("w", WIDTHS)
def test_icmp_follows_langref(w):
    rng = random.Random(w)
    preds = {"eq": lambda a, b, sa, sb: a == b, "ne": lambda a, b, sa, sb: a != b,
             "ugt": lambda a, b, sa, sb: a > b, "uge": lambda a, b, sa, sb: a >= b,
             "ult": lambda a, b, sa, sb: a < b, "ule": lambda a, b, sa, sb: a <= b,
             "sgt": lambda a, b, sa, sb: sa > sb, "sge": lambda a, b, sa, sb: sa >= sb,
             "slt": lambda a, b, sa, sb: sa < sb, "sle": lambda a, b, sa, sb: sa <= sb}
    for pred, ref in preds.items():
        f = make_icmp_fn(pred, w)
        for x, y in _operands(w, rng):
            assert f(x, y) == int(ref(x, y, _s(x, w), _s(y, w))), (pred, w, x, y)


# fptosi / fptoui: rounds toward zero; poison when the truncated value does not fit (LangRef)
F32 = np.array([0.0, -0.0, 0.5, -0.5, -0.99, 1.5, -1.5, 127.9, 128.0, -128.0, -128.9, -129.0,
                255.9, 256.0, 2147483520.0, 2147483648.0, -2147483648.0, -2147483904.0,
                4294967040.0, 4294967296.0, np.inf, -np.inf, np.nan, 1e-45], np.float32)


@pytest.mark.parametrize("op,w", [("fptosi", 32), ("fptoui", 32), ("fptosi", 8), ("fptoui", 8)])
def test_float_to_int_poison_follows_langref(op, w):
    n = len(F32)
    lo, hi = (-(1 << (w - 1)), (1 << (w - 1)) - 1) if op == "fptosi" else (0, (1 << w) - 1)
    ok = [np.isfinite(x) and lo <= int(x) <= hi for x in F32.astype(np.float64)]
    ext = "sext" if op == "fptosi" else "zext"
    conv = (f"  %c = {op} float %x to i{w}\n  %v = {ext} i{w} %c to i32\n" if w != 32
            else f"  %v = {op} float %x to i32\n")
    r = run("  %ip = getelementptr inbounds i32, i32 addrspace(1)* %in, i32 %gid\n"
            "  %xi = load i32, i32 addrspace(1)* %ip, align 4\n"
            "  %x = bitcast i32 %xi to float\n" + conv +
            "  %p = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %gid\n"
            "  store i32 %v, i32 addrspace(1)* %p, align 4\n  ret void",
            n=n, inp=F32.view(np.int32))
    poisoned = sum(f.details["count"] for f in r.findings if f.kind == "int-overflow")
    assert poisoned == n - sum(ok)
    got = out(r)
    for x, good, v in zip(F32.astype(np.float64), ok, got):
        if good:
            assert (int(v) - int(x)) % (1 << 32) == 0, (op, w, x, v)


# llvm.* integer intrinsics at i32: (call text, reference (x, y) -> value or None for poison)
M32 = (1 << 32) - 1


def _sat(v, lo, hi):
    return min(max(v, lo), hi) & M32


LLVM_INT = {
    "smax": ("@llvm.smax.i32(i32 %x, i32 %y)", lambda x, y: max(_s(x, 32), _s(y, 32)) & M32),
    "smin": ("@llvm.smin.i32(i32 %x, i32 %y)", lambda x, y: min(_s(x, 32), _s(y, 32)) & M32),
    "umax": ("@llvm.umax.i32(i32 %x, i32 %y)", max),
    "umin": ("@llvm.umin.i32(i32 %x, i32 %y)", min),
    "abs": ("@llvm.abs.i32(i32 %x, i1 false)", lambda x, y: abs(_s(x, 32)) & M32),
    "abs_poison": ("@llvm.abs.i32(i32 %x, i1 true)",
                   lambda x, y: None if x == 1 << 31 else abs(_s(x, 32))),
    "ctpop": ("@llvm.ctpop.i32(i32 %x)", lambda x, y: bin(x).count("1")),
    "ctlz": ("@llvm.ctlz.i32(i32 %x, i1 false)", lambda x, y: 32 - x.bit_length()),
    "ctlz_poison": ("@llvm.ctlz.i32(i32 %x, i1 true)",
                    lambda x, y: None if x == 0 else 32 - x.bit_length()),
    "cttz": ("@llvm.cttz.i32(i32 %x, i1 false)",
             lambda x, y: (x & -x).bit_length() - 1 if x else 32),
    "bitreverse": ("@llvm.bitreverse.i32(i32 %x)", lambda x, y: int(f"{x:032b}"[::-1], 2)),
    "bswap": ("@llvm.bswap.i32(i32 %x)",
              lambda x, y: int.from_bytes(x.to_bytes(4, "little"), "big")),
    "fshl": ("@llvm.fshl.i32(i32 %x, i32 %y, i32 %y)",
             lambda x, y: (((x << 32 | y) << (y % 32)) >> 32) & M32),
    "fshr": ("@llvm.fshr.i32(i32 %x, i32 %y, i32 %y)", lambda x, y: ((x << 32 | y) >> (y % 32)) & M32),
    "uadd_sat": ("@llvm.uadd.sat.i32(i32 %x, i32 %y)", lambda x, y: min(x + y, M32)),
    "usub_sat": ("@llvm.usub.sat.i32(i32 %x, i32 %y)", lambda x, y: max(x - y, 0)),
    "sadd_sat": ("@llvm.sadd.sat.i32(i32 %x, i32 %y)",
                 lambda x, y: _sat(_s(x, 32) + _s(y, 32), -(1 << 31), (1 << 31) - 1)),
    "ssub_sat": ("@llvm.ssub.sat.i32(i32 %x, i32 %y)",
                 lambda x, y: _sat(_s(x, 32) - _s(y, 32), -(1 << 31), (1 << 31) - 1)),
}
EDGE32 = [0, 1, 2, 31, 32, 33, 0x7FFFFFFF, 0x80000000, 0x80000001, 0xFFFFFFFF, 0xFFFFFFFE,
          0x12345678, 0x00F0F000]


@pytest.mark.parametrize("name", list(LLVM_INT))
def test_llvm_int_intrinsics_follow_langref(name):
    call, ref = LLVM_INT[name]
    xs, ys = zip(*itertools.product(EDGE32, EDGE32))
    n = len(xs)
    fn = call.split("(")[0]
    decl = f"declare i32 {fn}({', '.join(['i32'] * call.count('i32 %') + ['i1'] * call.count('i1 '))})\n"
    r = run("  %xp = getelementptr inbounds i32, i32 addrspace(1)* %in, i32 %gid\n"
            "  %x = load i32, i32 addrspace(1)* %xp, align 4\n"
            f"  %j = add i32 %gid, {n}\n"
            "  %yp = getelementptr inbounds i32, i32 addrspace(1)* %in, i32 %j\n"
            "  %y = load i32, i32 addrspace(1)* %yp, align 4\n"
            f"  %v = call i32 {call}\n"
            "  %p = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %gid\n"
            "  store i32 %v, i32 addrspace(1)* %p, align 4\n  ret void",
            n=n, inp=np.array(xs + ys, np.uint32).view(np.int32), extra=decl)
    want = [ref(x, y) for x, y in zip(xs, ys)]
    poisoned = sum(f.details["count"] for f in r.findings)
    assert kinds(r) == [] and poisoned == want.count(None)
    got = out(r).view(np.uint32)
    assert [(x, y, int(g), v) for x, y, g, v in zip(xs, ys, got, want)
            if v is not None and int(g) != v] == []


# --------------------------------------------------------------------------- DataLayout

FROZEN_LLVM14 = ROOT / "tests" / "fixtures" / "llvm14_answers.json.gz"


def _live_llvm14():
    """Return initialized llvmlite.binding when LLVM 14 is installed, else None."""
    try:
        import llvmlite.binding as llvm
    except ImportError:
        return None
    if llvm.llvm_version_info[0] != 14:
        return None
    try:
        llvm.initialize()
    except RuntimeError:
        pass
    llvm.initialize_native_target()
    llvm.initialize_native_asmparser()
    return llvm


@pytest.fixture(scope="module")
def llvm14_ref():
    """Frozen LLVM 14 answers plus optional live llvmlite (LLVM 14) binding."""
    import json
    frozen = json.loads(gzip.decompress(FROZEN_LLVM14.read_bytes()).decode())
    return frozen, _live_llvm14()


EXTRA_TYPES = ["i1", "i8", "i16", "i24", "i32", "i48", "i64", "i128", "half", "bfloat", "float",
               "double", "<2 x i1>", "<3 x i1>", "<8 x i1>", "<9 x i1>", "<2 x i8>", "<3 x i8>",
               "<4 x i8>", "<2 x half>", "<3 x half>", "<4 x half>", "<2 x float>", "<3 x float>",
               "<4 x float>", "<5 x float>", "<8 x float>", "<16 x float>", "<3 x i64>",
               "<2 x double>", "<3 x double>", "[3 x <3 x float>]", "[0 x i32]",
               "{ i8, <3 x i32>, i16 }", "<{ i8, i32, i16 }>", "{ i1, i64 }",
               "{ half, [3 x i8], <2 x half> }", "{ i8 addrspace(1)*, i32 }", "{ i8, i128 }"]


def _ll_text(path):
    return gzip.decompress(path.read_bytes()).decode()


@pytest.mark.parametrize("path", FIXTURES, ids=lambda p: p.name[:-6])
def test_layout_matches_llvm_datalayout(path, llvm14_ref):
    """Size, alignment and field offsets of every named struct of the fixture and of
    EXTRA_TYPES under its datalayout, checked against frozen LLVM 14 answers (and live
    llvmlite when LLVM 14 is installed)."""
    frozen, llvm = llvm14_ref
    text = _ll_text(path)
    probes = re.findall(r"^(%[-\w.$]+) = type ", text, re.M) + EXTRA_TYPES
    text += "".join(f"@__lay{i} = external global {t}\n" for i, t in enumerate(probes))
    m = parse_module(text, str(path))
    L = Layout(m)
    entries = frozen["datalayout"][path.name]
    assert [e[0] for e in entries] == probes
    lm = llvm.parse_assembly(text) if llvm is not None else None
    td = llvm.create_target_data(lm.data_layout) if lm is not None else None
    bad = []
    for i, (t, f_size, f_align, f_offsets) in enumerate(entries):
        ours = m.globals[f"__lay{i}"].ty
        got = (L.alloc_size(ours), L.align(ours))
        want = (f_size, f_align)
        if got != want:
            bad.append((t, got, want))
        if f_offsets is not None:
            fo = L.field_offsets(ours)
            if fo != tuple(f_offsets):
                bad.append((t, fo, tuple(f_offsets)))
        if lm is not None:
            g = lm.get_global_variable(f"__lay{i}")
            live = (td.get_pointee_abi_size(g.type), td.get_pointee_abi_alignment(g.type))
            if live != want:
                bad.append((t, "frozen!=live", want, live))
            lt = g.type.element_type
            if lt.is_struct:
                lo = tuple(td.get_element_offset(lt, j) for j in range(len(f_offsets)))
                if lo != tuple(f_offsets):
                    bad.append((t, "frozen_fo!=live_fo", tuple(f_offsets), lo))
    assert bad == []


def test_layout_without_datalayout_uses_air_alignments():
    m = parse_module("@a = external global i128\n@b = external global <5 x float>\n", "t.ll")
    L = Layout(m)
    assert [(L.alloc_size(g.ty), L.align(g.ty)) for g in m.globals.values()] == [(16, 8), (32, 32)]


# --------------------------------------------------------------------------- parser

def _crosscheck():
    spec = importlib.util.spec_from_file_location("parse_crosscheck", ROOT / "scripts/parse_crosscheck.py")
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


@pytest.mark.parametrize("path", FIXTURES, ids=lambda p: p.name[:-6])
def test_parser_matches_llvm_on_fixtures(path, llvm14_ref, tmp_path):
    from air_ref.parse import list_kernels
    frozen, llvm = llvm14_ref
    ll = tmp_path / path.name[:-3]
    text = _ll_text(path)
    ll.write_text(text)
    pc = _crosscheck()
    lm = llvm.parse_assembly(text) if llvm is not None else pc.FrozenModule(frozen["parser_fixtures"][path.name])
    kernels = list_kernels(str(ll))
    assert kernels
    for k in kernels:
        bad, nfn, _ = pc.compare_kernel(load_kernel(str(ll), k), lm)
        assert nfn >= 1 and bad == [], (k, bad[:3])
