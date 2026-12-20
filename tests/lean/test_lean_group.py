"""The Lean threadgroup scheduler (lean/AIRLean/Sem/Group.lean).

`lake exe airlean-test grouptest` runs stub-thread scenarios (default order as Machine.run_tg, explicit
schedules, atomics, collectives with inactive lanes, barrier divergence, faults, the grid) and
evaluator threads (`Sem/GroupEval.lean`) on hand-built IR (shared accesses, `memcpy`/`memset`,
collective priority by reverse post-order, constant fill operands); its access tables go through
`accesscheck`; its collectives are compared with `intrinsics._collective_impl` on random integer
cases.
"""
from __future__ import annotations

import random
import subprocess
from pathlib import Path
from types import SimpleNamespace

import pytest
from conftest import lean_bin

pytestmark = pytest.mark.lean


@pytest.fixture(scope="module")
def built() -> Path:
    return lean_bin("grouptest", "accesscheck")


def test_scenarios(built):
    r = subprocess.run([built / "grouptest", "check"], capture_output=True, text=True, timeout=60)
    bad = [ln for ln in r.stdout.splitlines() if not ln.startswith("ok ")]
    assert r.returncode == 0 and not bad and r.stdout.count("ok ") >= 19, r.stdout + r.stderr


def test_evaluator_threads(built):
    r = subprocess.run([built / "grouptest", "eval"], capture_output=True, text=True, timeout=60)
    bad = [ln for ln in r.stdout.splitlines() if not ln.startswith("ok ")]
    assert r.returncode == 0 and not bad and r.stdout.count("ok ") >= 10, r.stdout + r.stderr


@pytest.mark.parametrize("name,flagged", [
    ("exchange", set()),                       # barrier-separated: race free
    ("racy", {"u"}),                           # neighbour read without a barrier
    ("counter", set()),                        # atomics only (AtomicOK)
    ("grid", {"d"}),                           # two threadgroups write one word
    ("eval-exchange", set()),                  # evaluator threads, barrier-separated
    ("eval-atomic", set()),                    # evaluator atomics and compare-exchange
    ("eval-copy", set()),                      # memset, barrier, memcpy (shared and private)
])
def test_tables_through_accesscheck(built, tmp_path, name, flagged):
    t = tmp_path / f"{name}.tbl"
    t.write_text(subprocess.run([built / "grouptest", "table", name], capture_output=True,
                                text=True, check=True, timeout=120).stdout)
    r = subprocess.run([built / "accesscheck", t], capture_output=True, text=True, timeout=60)
    assert r.returncode == 0, r.stderr
    kinds = {ln.split()[0] for ln in r.stdout.splitlines()} - {"addresses"}
    assert kinds == flagged, r.stdout[:500]


# --------------------------------------------------------------------------- collectives

_RED = ["sum", "product", "min", "max", "and", "or", "xor"]
_SHUF = ["shuffle", "broadcast", "shuffle_down", "shuffle_up", "shuffle_xor",
         "shuffle_rotate_down", "shuffle_rotate_up", "broadcast_first",
         "shuffle_and_fill_up", "shuffle_and_fill_down"]


def _case(rng):
    """(lean input line, python intrinsic name, active lanes, operands per lane, const fill)."""
    kind = rng.choice(_RED + ["prefix_sum", "prefix_product", "any", "all", "ballot",
                              "active_threads_mask", "is_first"] + _SHUF * 2)
    quad = rng.random() < 0.25
    w = 64 if kind in ("ballot", "active_threads_mask") else rng.choice([8, 16, 32, 64])
    signed = int(kind in ("min", "max") and rng.random() < 0.5)
    incl = int(rng.random() < 0.5)
    cf = int(kind.startswith("shuffle_and_fill") and rng.random() < 0.5)
    mask = rng.choice([(1 << 32) - 1, rng.getrandbits(32), 0x0000FFFF, 0x1 | rng.getrandbits(32)])
    if kind.startswith("shuffle_and_fill"):
        nargs = rng.choice([3, 4])
    elif kind in _SHUF and kind != "broadcast_first":
        nargs = 2
    else:
        nargs = 1
    width = 4 if quad else 32
    ops = {}
    for lane in range(32):
        if mask >> lane & 1:
            v = [rng.choice([rng.getrandbits(w), rng.randrange(4), (1 << w) - 1, 1 << (w - 1)])]
            if nargs >= 2:
                v.append(rng.getrandbits(w) if kind.startswith("shuffle_and_fill")
                         else rng.choice([rng.randrange(width + 3), rng.randrange(1 << min(w, 7))]))
            if nargs >= 3:
                v.append(rng.randrange(width + 2))
            if nargs >= 4:
                v.append(rng.choice([0, 1, 2, 4, 8, rng.randrange(1, width + 1)]))
            if cf:
                v[1] = 7                     # a constant fill operand is the same in every lane
            ops[lane] = v
    grp = "quad" if quad else "simd"
    if kind.startswith("prefix_"):
        name = f"air.{grp}_prefix_{'inclusive' if incl else 'exclusive'}_{kind[7:]}.i{w}"
    else:
        name = f"air.{grp}_{kind}{'.s' if signed else ''}.i{w}"
    line = " ".join(map(str, [kind, int(quad), w, signed, incl, cf, mask, nargs]
                        + [x for lane in sorted(ops) for x in ops[lane]]))
    return line, name, ops, nargs, cf, w


class _Lane:
    """A waiting lane as intrinsics' collective implementations read it (hashable)."""
    def __init__(self, lane, args, nargs):
        self.lane, self.pt, self.wit = lane, False, (0, lane)
        self.wait = (None,) * 6 + (list(args), [0] * nargs)


def _python(name, ops, nargs, cf, w):
    from air_ref.ast import IntType, Local
    from sem_ref.intrinsics import _collective_impl
    from sem_ref.state import Bad
    ty = IntType(w)
    args = [Local(f"a{i}", ty) for i in range(nargs)]
    if cf:
        args[1] = SimpleNamespace(value=7, ty=ty)
    C = SimpleNamespace(L=SimpleNamespace(resolve=lambda t: t), M=SimpleNamespace(ftz=False))
    ins = SimpleNamespace(ty=IntType(1) if "_any" in name or "_all" in name else ty,
                          args=args, line=1)
    impl = _collective_impl(C, ins, name, name.split("."))
    lanes = [_Lane(lane, v, nargs) for lane, v in sorted(ops.items())]
    outs = impl(None, None, lanes)
    res = ["-"] * 32
    for t, (v, s) in zip(lanes, outs):
        res[t.lane] = f"{int(v)}{'!' if isinstance(s, Bad) and s.kind == 'inactive' else ''}"
    return " ".join(res)


def test_collectives_match_python(built):
    rng = random.Random(2026_12_14)
    cases = [_case(rng) for _ in range(3000)]
    r = subprocess.run([built / "grouptest", "coll"], input="".join(c[0] + "\n" for c in cases),
                       capture_output=True, text=True, timeout=120)
    assert r.returncode == 0, r.stderr
    got = r.stdout.splitlines()
    assert len(got) == len(cases)
    bad = [(c[0], g, want) for c, g in zip(cases, got)
           if g != (want := _python(*c[1:]))]
    assert not bad, f"{len(bad)} disagreements, first: {bad[:3]}"


# --------------------------------------------------------------------------- float collectives

_FMT = {"float": 0, "half": 1, "bfloat": 2}
_FWIDTH = {"float": 32, "half": 16, "bfloat": 16}


def _fbits(rng, kind):
    """Operand bits: edge values (zeros, denormals, ones, infinities, NaNs) or random ones."""
    w = _FWIDTH[kind]
    sign = 1 << (w - 1)
    frac = {"float": 23, "half": 10, "bfloat": 7}[kind]
    one = {"float": 0x3F800000, "half": 0x3C00, "bfloat": 0x3F80}[kind]
    inf = (sign - 1) ^ ((1 << frac) - 1)
    edges = [0, 1, (1 << frac) - 1, 1 << frac, one, one + 1, inf, inf | 1 << (frac - 1), inf - 1]
    v = rng.choice(edges) if rng.random() < 0.3 else (
        one + rng.randrange(-(8 << frac), 8 << frac) if rng.random() < 0.5 else rng.getrandbits(w))
    return (v | (sign if rng.random() < 0.5 else 0)) & ((1 << w) - 1)


def _fcase(rng):
    from sem_ref.layout import FLOAT_FROM_BITS as FB
    kind = rng.choice(list(_FMT))
    op = rng.choice(["sum", "product", "min", "max", "prefix_sum", "prefix_product"])
    quad, ftz, incl = (int(rng.random() < p) for p in (0.25, 0.7, 0.5))
    mask = rng.choice([(1 << 32) - 1, rng.getrandbits(32), 0x0000FFFF, 0x1 | rng.getrandbits(32)])
    ops = {lane: _fbits(rng, kind) for lane in range(32) if mask >> lane & 1}
    if kind == "float" and op.endswith("product") and len(ops) > 1 and rng.random() < 0.3:
        # ones and two lanes whose product is near +-2^-126: flushed on its exact value
        from sem_ref.layout import FLOAT_TO_BITS as TB
        a = rng.uniform(1, 2) * 2.0 ** rng.randrange(-60, 0) * rng.choice((-1, 1))
        b = 2.0 ** -126 * (1 + rng.uniform(-1, 1) * 2.0 ** -22) / a
        ops = dict.fromkeys(ops, 0x3F800000)
        for lane, x in zip(rng.sample(sorted(ops), 2), (a, b)):
            ops[lane] = TB["float"](x)
    poison =rng.choice(sorted(ops)) if ops and rng.random() < 0.1 else None
    line = " ".join(map(str, [op, quad, _FMT[kind], ftz, incl, mask]
                        + ["p" if lane == poison else ops[lane] for lane in sorted(ops)]))
    grp = "quad" if quad else "simd"
    if op.startswith("prefix_"):
        name = f"air.{grp}_prefix_{'inclusive' if incl else 'exclusive'}_{op[7:]}.f32"
    else:
        name = f"air.{grp}_{op}.f32"
    vals = {lane: FB[kind](b) for lane, b in ops.items()}
    return line, (name, kind, ftz, vals, poison)


def _fpython(name, kind, ftz, vals, poison):
    from air_ref.ast import FloatType, Local
    from sem_ref.intrinsics import _collective_impl
    from sem_ref.layout import FLOAT_TO_BITS as TB
    from sem_ref.state import Bad
    ty = FloatType(kind)
    C = SimpleNamespace(L=SimpleNamespace(resolve=lambda t: t), M=SimpleNamespace(ftz=bool(ftz)))
    ins = SimpleNamespace(ty=ty, args=[Local("a0", ty)], line=1)
    impl = _collective_impl(C, ins, name, name.split("."))
    lanes = [_Lane(lane, [v], 1) for lane, v in sorted(vals.items())]
    for t in lanes:
        if t.lane == poison:
            t.wait = t.wait[:7] + ([Bad("undef", 1, False, "poison")],)
    res = ["-"] * 32
    for t, (v, s) in zip(lanes, impl(None, None, lanes)):
        res[t.lane] = "P" if isinstance(s, Bad) else f"{TB[kind](v):x}"
    return " ".join(res)


def _mcase(rng):
    from sem_ref.layout import FLOAT_FROM_BITS as FB
    from sem_ref.layout import FLOAT_TO_BITS as TB
    kind = rng.choice(list(_FMT))
    ftz = int(rng.random() < 0.7)
    mode = rng.random()
    small = mode < 0.4                 # small integers: exact sums, edge values elsewhere
    # fp32 steps around 2^-126: products below its half ulp summed into +-2^-126 (tensorops._tiny)
    tiny = mode > 0.8 and kind != "half"

    def val(j):
        if tiny:
            return TB[kind](rng.choice([-1.0, 1.0]) * (2.0 ** -126 if j >= 4 else
                                                       (1 + rng.random()) * 2.0 ** -76))
        return TB[kind](float(rng.randrange(-8, 9))) if small else _fbits(rng, kind)
    lanes = [[val(j) for j in range(6)] for _ in range(32)]
    line = " ".join(map(str, ["mma", _FMT[kind], ftz] + [x for ln in lanes for x in ln]))
    return line, (kind, ftz, [[FB[kind](x) for x in ln] for ln in lanes])


def _mpython(kind, ftz, lanes):
    from sem_ref import fp, tensorops
    from sem_ref.intrinsics import _FRAG_AT
    from sem_ref.layout import FLOAT_TO_BITS as TB
    A, B, Cm = [0.0] * 64, [0.0] * 64, [0.0] * 64
    for lane, (a0, a1, b0, b1, c0, c1) in enumerate(lanes):
        i = _FRAG_AT[lane]
        A[i], A[i + 1], B[i], B[i + 1], Cm[i], Cm[i + 1] = a0, a1, b0, b1, c0, c1
    half = kind == "half"
    D = tensorops.mma8(A, B, Cm, half, bool(ftz) and not half)
    if kind == "bfloat":
        D = [fp.rbf16(v) for v in D]
    return " ".join(f"{TB[kind](D[_FRAG_AT[ln]]):x} {TB[kind](D[_FRAG_AT[ln] + 1]):x}"
                    for ln in range(32))


def test_float_collectives_match_python(built):
    """Float reductions, scans and simdgroup_matrix multiply-accumulate (Sem/Combine.lean)
    bit for bit against intrinsics._collective_impl and tensorops.mma8."""
    rng = random.Random(2026_12_14)
    cases = [_fcase(rng) for _ in range(3000)]
    want = [_fpython(*c[1]) for c in cases]
    mcases = [_mcase(rng) for _ in range(300)]
    want += [_mpython(*c[1]) for c in mcases]
    lines = [c[0] for c in cases + mcases]
    r = subprocess.run([built / "grouptest", "fcoll"], input="".join(ln + "\n" for ln in lines),
                       capture_output=True, text=True, timeout=120)
    assert r.returncode == 0, r.stderr
    got = r.stdout.splitlines()
    assert len(got) == len(lines)
    bad = [(q, g, w) for q, g, w in zip(lines, got, want) if g != w]
    assert not bad, f"{len(bad)} disagreements, first: {bad[:3]}"
