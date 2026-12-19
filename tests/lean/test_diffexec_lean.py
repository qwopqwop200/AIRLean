"""Stage D's reference run in Lean (`diffexec.lean_run`, lean/AIRLean/Sem/DiffExec.lean) against
the interpreter's run with the hooks stage D used before (tests/diffexec_ref.py), each with its
strict and 'noapprox' runs (approximate only: not exact in the first, exact in the second).

Per output binding the two runs must agree on:
  * the bytes written (the race detector's device records, without the cut threadgroup's words);
  * exactness: Lean's exact bytes are exact in the interpreter (a byte Lean compares bit-exactly
    the interpreter would have compared bit-exactly), and the interpreter's approximate-only
    bytes are not exact in Lean; Lean's approximate-only bytes are exact or approximate only in
    the interpreter (never generated, stale or poison-like there). Lean may be more approximate
    (its values do not show where a NaN came from, ApproxRules), which only moves bytes from
    the exact path to the tolerance path;
  * the values of every byte both take as exact, or as approximate only (strict runs compute
    the same values);
  * the probes and findings the caps read (`StageD.caps`), and the merged-load model's counts.
A Monte-Carlo run of either side changes only bytes that are not exact.
"""
from __future__ import annotations

import json
from pathlib import Path

import diffexec_ref
import leandiff
import numpy as np
import pytest
import test_diffexec as T
from air_ref import air_file
from air_ref.parse import load_kernel

from airlean.gpu import diffexec

LEANDIFF = leandiff.corpus_dir()


def _u8(b) -> np.ndarray:
    return np.frombuffer(bytes(b), np.uint8)


def compare(m, d, *, misaligned_round: int = 0, tg_sample="auto", mc: bool = False, ftz=None) -> dict:
    """Lean's and the interpreter's runs of `d` agree (the module docstring). Returns counts."""
    kw = dict(misaligned_round=misaligned_round, ftz=ftz)
    L = diffexec.lean_run(air_file(m), d, "strict", tg_sample=tg_sample, **kw)
    if L.unsupported:
        return {"lean_unsupported": L.unsupported}
    tgs = list(L.tgs_run)
    LN = diffexec.lean_run(air_file(m), d, "noapprox", tg_sample=tgs, **kw)
    assert LN.unsupported is None and sorted(set(LN.tgs_run)) == sorted(set(tgs))
    P = diffexec_ref.ref_run(m, d, "strict", tg_sample=tgs, **kw)
    N = diffexec_ref.ref_run(m, d, "noapprox", tg_sample=tgs, **kw)
    assert P.unsupported is None, P.unsupported
    assert sorted(set(P.tgs_run)) == sorted(set(tgs))
    assert set(P.views) == set(L.views)
    out = {"exact": 0, "approx": 0, "more_approx": 0}
    for idx, pv in P.views.items():
        lv = L.views[idx]
        pw, lw = _u8(pv.written).astype(bool), _u8(lv.written).astype(bool)
        assert np.array_equal(pw, lw), (idx, np.nonzero(pw != lw)[0][:8])
        ps, ls, ns = _u8(pv.state), _u8(lv.state), _u8(N.views[idx].state)
        nw = _u8(N.views[idx].written).astype(bool)
        p_ex = pw & (ps == 1)
        p_ap = pw & (ps == 2) & (ns == 1) & nw
        lns, lnw = _u8(LN.views[idx].state), _u8(LN.views[idx].written).astype(bool)
        assert np.array_equal(lnw, lw) and not (lw & (ls == 1) & (lns != 1)).any()
        l_ex, l_ap = lw & (ls == 1), lw & (ls >= 2) & (lns == 1)
        assert not (l_ex & ~p_ex).any(), (idx, "exact in Lean only", np.nonzero(l_ex & ~p_ex)[0][:8])
        assert not (p_ap & ~(lw & (ls >= 2))).any(), (idx, "approximate only in the interpreter, exact in Lean")
        assert not (l_ap & ~(p_ex | p_ap)).any(), (idx, "approximate only in Lean, otherwise in the interpreter",
                                                   np.nonzero(l_ap & ~(p_ex | p_ap))[0][:8])
        same = (l_ex | l_ap) & (p_ex | p_ap)
        pd, ld = _u8(pv.data), _u8(lv.data)
        assert np.array_equal(pd[same], ld[same]), (idx, np.nonzero(same & (pd != ld))[0][:8])
        out["exact"] += int(l_ex.sum())
        out["approx"] += int(l_ap.sum())
        out["more_approx"] += int((p_ex & ~l_ex).sum())
    ctl = [b for b in P.branches if b[3]]
    assert (L.branch is not None) == bool(ctl), (L.branch, ctl)
    assert (L.tainted_dst is not None) == bool(P.tainted_dst), (L.tainted_dst, P.tainted_dst)
    assert L.nonterminating == P.nonterminating
    assert sorted({(f.kind, f.tier) for f in L.findings}) == sorted({(f.kind, f.tier) for f in P.findings})
    assert (L.rounded, L.round_failed) == (P.rounded, P.round_failed)
    if mc:
        for j in range(2):
            C = diffexec.lean_run(air_file(m), d, "mc", tg_sample=tgs, mc_seed=1000 + j, **kw)
            assert C.unsupported is None
            for idx, lv in L.views.items():
                moved = _u8(C.views[idx].data) != _u8(lv.data)
                assert not (moved & (_u8(lv.state) == 1)).any(), (idx, "an exact byte moved")
                out["mc_moved"] = out.get("mc_moved", 0) + int(moved.sum())
    return out


# --------------------------------------------------------------------------- stage D's kernels

KERNELS = [("dx_int_mix", T.int_mix), ("dx_convert", T.convert), ("dx_arith", T.arith),
           ("dx_reduce", T.reduce_), ("dx_math", T.math_), ("dx_narrow_sqrt", T.narrow_sqrt),
           ("dx_half_minmax", T.half_minmax), ("bf_mixed", T.bf_mixed)]


@pytest.mark.toolchain
@pytest.mark.parametrize("fast", [False, True], ids=["precise", "fast"])
@pytest.mark.parametrize("kernel, make", KERNELS, ids=[k for k, _ in KERNELS])
def test_kernels(kernel, make, fast):
    r = compare(load_kernel(T.ll(fast), kernel), make(), mc=True)
    assert "lean_unsupported" not in r, r
    assert r["exact"] + r["approx"] > 0
    if kernel in ("dx_arith", "dx_reduce", "dx_math", "dx_narrow_sqrt"):    # fp32 results:
        assert r["mc_moved"] > 0                    # a relative 2^-10 moves them


@pytest.mark.toolchain
@pytest.mark.parametrize("R", [0, 4, 8])
@pytest.mark.parametrize("kernel", ["dx_mis_unrolled", "dx_mis_dot", "dx_mis_single"])
def test_misaligned_models(kernel, R):
    r = compare(load_kernel(T.ll(), kernel), T.mis(kernel, 2), misaligned_round=R, tg_sample="all")
    assert "lean_unsupported" not in r, r


@pytest.mark.toolchain
def test_bytes_of_an_unrecorded_prefix():
    from airlean.dispatch import BufferBinding, BytesBinding
    src = BufferBinding(index=0, offset=8, length=2, alloc_length=10, buffer_id="src",
                        data=np.float16([0.5]).tobytes(), data_valid=True)
    d = T.disp("dx_neg_stride", 5, 4, [src, T.buf(1, np.zeros(8, np.float16))],
               [BytesBinding(2, np.int64(-1).tobytes())])
    assert "lean_unsupported" not in compare(load_kernel(T.ll(), "dx_neg_stride"), d)


# --------------------------------------------------------------------------- the IR of the classification tests

def _ir(body, inp, extra=""):
    from test_sem_ir import mod
    n = len(inp)
    d = T.disp("k", n, n, [T.buf(0, np.zeros(n, np.int32)), T.buf(1, inp.view(np.int32))])
    return mod(body, extra), d


IR = [
    (T.LOAD + "  %t = trunc i32 %x to i16\n  %h = bitcast i16 %t to half\n  %n = fneg half %h\n"
     "  %u = bitcast half %n to i16\n  %v = zext i16 %u to i32\n" + T.STORE,
     np.array([0x7E01, 0x3C00, 0xFE01, 0], np.uint32), ""),
    (T.FMAX2 + "  %m2 = call float @air.fmax.f32(float %b, float %a)\n  %o = and i32 %gid, 1\n"
     "  %c = icmp eq i32 %o, 0\n  %m = select i1 %c, float %m1, float %m2\n"
     "  %v = bitcast float %m to i32\n" + T.STORE,
     np.array([0, 0x80000000, 0x3F800000, 0x3F800000], np.uint32),
     "declare float @air.fmax.f32(float, float)\n"),
    (T.LOAD + "  %a = bitcast i32 %x to float\n"
     "  %m = call float @air.fmedian3.f32(float %a, float %a, float 1.0)\n"
     "  %v = bitcast float %m to i32\n" + T.STORE,
     np.array([0x7FC00000, 0x40000000], np.uint32),
     "declare float @air.fmedian3.f32(float, float, float)\n"),
    (T.NAN_ADD + "  %v = bitcast float %r to i32\n" + T.STORE, T.NAN_IN, ""),
    (T.NAN_ADD + "  %b = bitcast float %r to i32\n  %v = lshr i32 %b, 31\n" + T.STORE, T.NAN_IN, ""),
    # fast-math flags on arithmetic and a select
    (T.LOAD + "  %f = bitcast i32 %x to float\n  %r = fmul nnan nsz float %f, 0.0\n"
     "  %c = fcmp fast olt float %r, 1.0\n  %s = select nnan i1 %c, float %r, float %f\n"
     "  %v = bitcast float %s to i32\n" + T.STORE, T.NAN_IN, ""),
]


@pytest.mark.parametrize("body, inp, extra", IR, ids=[str(i) for i in range(len(IR))])
def test_ir(body, inp, extra):
    m, d = _ir(body, inp, extra)
    assert "lean_unsupported" not in compare(m, d, mc=True)


# --------------------------------------------------------------------------- airsmith programs

@pytest.mark.toolchain
@pytest.mark.slow
@pytest.mark.parametrize("seed, ext, more", [(s, False, False) for s in range(8)]
                         + [(s, True, False) for s in range(8, 12)] + [(s, True, True) for s in range(12, 16)])
def test_airsmith(seed, ext, more, tmp_path):
    import airsmith

    from airlean.air.compile import compile_metal
    p = airsmith.generate(seed, ext=ext, more=more)
    ll = compile_metal(text=p.src, out_dir=tmp_path)
    r = compare(load_kernel(str(ll), "k"), airsmith.dispatch(p), tg_sample="all", mc=True)
    assert "lean_unsupported" not in r, r


# --------------------------------------------------------------------------- committed cases

def _case_launch(path: Path):
    """The module and launch of a committed leandiff case, its allocations' bytes as the bindings'
    snapshots (valid unless the case marks bytes generated or stale: then generated by both
    setups, which tests/lean/test_lean_finder_case.py pins equal)."""
    import leandiff
    from air_ref.parse import parse_module
    case = leandiff.load_case(path)
    if case.get("parser") == "parse_module":
        m = parse_module((path / case["air"]).read_text(), case["air"])
    else:
        m = load_kernel(str(path / case["air"]), case["kernel"], use_cache=False)
    d = leandiff._dispatch(case, path)
    for b in d.buffers:
        a = case["allocs"][next(x["alloc"] for x in case["bindings"] if x.get("index") == b.index)]
        data = (path / a["file"]).read_bytes()
        lo = b.offset if b.alloc_length else 0
        b.data, b.data_valid = data[lo:lo + b.length], not (a["generated"] or a["stale"])
        if lo:
            b.data_before = data[:lo]
    return case, m, d


def _cases():
    return sorted(p.parent.name for p in LEANDIFF.glob("*/case.json"))


@pytest.mark.slow
@pytest.mark.parametrize("name", _cases())
def test_committed_case(name):
    """The case's launch on the case's threadgroups."""
    case, m, d = _case_launch(LEANDIFF / name)
    r = compare(m, d, tg_sample=[tuple(c) for c in case["threadgroups"]], mc=True,
                ftz=case["options"]["ftz"])
    print(name, json.dumps(r))
