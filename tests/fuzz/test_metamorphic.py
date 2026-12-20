"""Metamorphic oracles (airlean/fuzz/metamorphic.py): relation construction, comparator rules,
the relation table and repro generation. CPU only."""
from __future__ import annotations

from pathlib import Path

import numpy as np
import pytest

from airlean.fuzz import metamorphic as M
from airlean.fuzz.backends import np_view
from airlean.fuzz.core import Case
from airlean.fuzz.tolerance import Mismatch


def _rng(s=0):
    return np.random.default_rng(s)


@pytest.mark.parametrize("kind", ["transpose", "colmajor", "channels_last", "offset", "stride", "padded_rows", "flip2"])
@pytest.mark.parametrize("shape", [(1,), (7,), (3, 5), (1, 4), (2, 3, 4), (2, 1, 3, 5), (2, 3, 1, 2, 2)])
def test_relayout_keeps_logical_values(kind, shape):
    rng = _rng(len(shape))
    a = rng.standard_normal(shape).astype(np.float32)
    for lib in ("mlx", "torch"):
        r = M.relayout(rng, a, "float32", lib, kind, nan_fill=True)
        if r is None:
            continue
        base, ops = r
        v = np_view(base, ops)
        assert v.shape == a.shape and np.array_equal(v, a), (lib, kind, ops)
        if kind in ("offset", "stride", "padded_rows"):
            assert base.size > a.size and np.isnan(base).sum() == base.size - a.size  # filler outside the view


def test_layout_kinds_per_lib():
    assert "flip2" in M.layout_kinds("mlx", 2) and "flip2" not in M.layout_kinds("torch", 2)
    assert "channels_last" in M.layout_kinds("torch", 4) and "channels_last" not in M.layout_kinds("mlx", 4)
    assert "transpose" not in M.layout_kinds("torch", 1)


def test_broadcastify():
    a = _rng().standard_normal((3, 4, 5))
    vals, base, ops = M.broadcastify(_rng(1), a)
    assert np.array_equal(np_view(base, ops), vals)
    assert base.size < vals.size
    assert M.broadcastify(_rng(), np.ones((1, 1))) is None


def _mc(outs_a, outs_b, relation="layout", cls="exact", dtype="float32"):
    c = Case("x", "mlx", dtype, {"x": np.zeros(1, np.float32)})
    rel = M.MetaRel(relation, cls)
    spec = type("S", (), {"name": "x", "lib": "mlx"})()
    mc = M.MetaCase(relation, "k", spec, cls, rel, [M.Variant("a", spec, c), M.Variant("b", spec, c)])
    return mc, [outs_a, outs_b]


def test_compare_treats_nan_signed_zero_and_subnormals_as_equal():
    a = np.array([np.nan, 0.0, 1e-40, 1.0, np.inf], np.float32)
    b = np.array([-np.nan, -0.0, 0.0, 1.0, np.inf], np.float32)
    mc, outs = _mc([a], [b])
    assert M.compare_outputs(mc, outs) is None
    mc, outs = _mc([a], [b], dtype="float16")
    a16, b16 = a.astype(np.float16), b.astype(np.float16)
    b16[2] = np.float16(6e-8)                     # float16 subnormals are not flushed: exact compare
    a16[2] = np.float16(0.0)
    assert M.compare_outputs(mc, [[a16], [b16]]) is not None


def test_compare_reports_first_difference_and_ints():
    a = np.array([[1, 2], [3, 4]], np.int32)
    b = np.array([[1, 2], [3, 5]], np.int32)
    mc, outs = _mc([a], [b])
    m = M.compare_outputs(mc, outs)
    assert m.kind == "exact" and m.n_bad == 1 and m.where == [1, 1]


def test_compare_widen_fits_mask():
    narrow = np.array([100, -128, 5], np.int8)              # -128: the wide result 128 wrapped
    wide = np.array([100, 128, 5], np.int32)
    mc, outs = _mc([narrow], [wide], relation="widen")
    assert M.compare_outputs(mc, outs) is None
    wide[2] = 6
    assert M.compare_outputs(mc, [[narrow], [wide]]).n_bad == 1


def test_compare_batch_selection_and_shape():
    big = np.arange(12.0).reshape(4, 3)
    mc, _ = _mc([big], [big[1:3]], relation="batch")
    mc.note = '{"sel": [0, 1, 3]}'
    assert M.compare_outputs(mc, [[big], [big[1:3]]]) is None
    mc.compares = []
    assert M.compare_outputs(mc, [[big], [big[1:2]]]).kind == "shape"


def test_relation_table_covers_known_nondeterministic_ops_conservatively():
    from airlean.fuzz.ops import registry
    reg = M.annotate(registry())
    names = {"layout", "batch", "widen", "identity"}
    for (lib, op), s in reg.items():
        for r in s.metamorphic:
            assert r.name in names and r.cls in ("exact", "int", "intify", "round") and r.why, (lib, op, r)
    # duplicate-index scatters have no exact relation; atomics are exact for integers only
    for lib, op in (("torch", "scatter"), ("mlx", "put_along_axis"), ("torch", "index_put"), ("mlx", "as_strided"),
                    ("torch", "batch_norm")):
        assert not reg[(lib, op)].metamorphic, (lib, op)
    for lib, op in (("torch", "scatter_add"), ("torch", "index_add"), ("mlx", "at_add"), ("torch", "index_put_acc")):
        lay = [r for r in reg[(lib, op)].metamorphic if r.name == "layout"]
        assert lay and lay[0].cls == "intify", (lib, op)
    # float reductions are never exact by the relation alone (mean is intify for power-of-2 sizes)
    assert all(r.cls == "intify" for r in reg[("torch", "mean")].metamorphic)
    for op in ("var", "std", "logsumexp", "norm"):
        assert all(r.cls == "round" for r in reg[("torch", op)].metamorphic)
    # shifts are never widened (semantics depend on the bit width)
    assert not any(r.name == "widen" for r in reg[("mlx", "left_shift")].metamorphic)


def test_resolve_cls():
    from airlean.fuzz.ops import registry
    reg = M.annotate(registry())
    sa = reg[("torch", "scatter_add")]
    rel = sa.metamorphic[0]
    ci = Case("scatter_add", "torch", "int32", {"x": np.zeros(3, np.int32), "i": np.zeros(3, np.int64),
                                                "v": np.zeros(3, np.int32)}, {"i": "int64"})
    cf = Case("scatter_add", "torch", "float32", {"x": np.zeros(3, np.float32), "i": np.zeros(3, np.int64),
                                                  "v": np.zeros(3, np.float32)}, {"i": "int64"})
    assert M.resolve_cls(sa, rel, ci) == "exact" and M.resolve_cls(sa, rel, cf) == "intify"


@pytest.mark.parametrize("lib", ["mlx", "torch"])
def test_every_relation_builds(lib):
    pytest.importorskip("mlx.core" if lib == "mlx" else lib)
    specs = M.select(lib)
    assert any(s.family == "identity" for s in specs)
    built = set()
    for s in specs:
        for k in range(4):
            mc = M.make_meta_case(s, 77 + k, lib)
            if mc is None:
                continue
            built.add(mc.relation)
            assert mc.cls in ("exact", "round")
            for v in mc.variants:
                v.case.describe()
            if mc.relation == "layout":
                base, var = mc.variants
                for n in base.case.inputs:
                    assert M._same_values(base.case.logical(n), var.case.logical(n)), (s.name, n)
    assert built >= {"layout", "batch", "widen", "identity"}


def test_meta_case_is_deterministic():
    spec = next(s for s in M.select("torch", ["matmul"]) if s.name == "matmul")
    a = M.make_meta_case(spec, 123, "torch")
    b = M.make_meta_case(spec, 123, "torch")
    assert a.describe() == b.describe()
    for va, vb in zip(a.variants, b.variants):
        for n in va.case.inputs:
            assert np.array_equal(va.case.inputs[n], vb.case.inputs[n], equal_nan=va.case.inputs[n].dtype.kind == "f")


def test_intify_makes_matmul_exact():
    spec = next(s for s in M.select("torch", ["matmul"]) if s.name == "matmul")
    c = Case("matmul", "torch", "float32", {"a": np.random.default_rng(0).standard_normal((64, 300)).astype(np.float32),
                                            "b": np.random.default_rng(1).standard_normal((300, 5)).astype(np.float32)})
    ci, ok = M.intify(spec, c, _rng())
    assert ok
    a, b = ci.inputs["a"].astype(np.float64), ci.inputs["b"].astype(np.float64)
    assert np.all(a == np.round(a)) and (np.abs(a) @ np.abs(b)).max() < 2 ** 24
    # bfloat16 with a long reduction cannot be made exact
    cb = Case("matmul", "torch", "bfloat16", {"a": np.ones((4, 4000), np.float32), "b": np.ones((4000, 3), np.float32)})
    assert not M.intify(spec, cb, _rng())[1]


def test_exact_class_relations_hold_on_the_cpu_backend():
    """On the library's CPU backend the exact relations must hold (construction sanity check)."""
    pytest.importorskip("torch")
    bad = []
    for s in M.select("torch", ["int", "uint", "sort", "gather", "unary_exact", "identity", "inplace", "sum", "matmul"]):
        for k in range(2):
            mc = M.make_meta_case(s, 900 + k, "torch")
            if mc is None or mc.cls != "exact" or sum(v.case.nelem() for v in mc.variants) > 400_000:
                continue
            outs, errs = M.run_variants(mc, "cpu")
            if any(errs):
                continue
            m = M.compare_outputs(mc, outs)
            if m is not None and not any(M._nonfinite(v.case) for v in mc.variants):
                bad.append((s.name, mc.relation, mc.kind, m.note))
    assert not bad, bad


def test_write_meta_repro_is_valid_python(tmp_path):
    pytest.importorskip("torch")
    spec = next(s for s in M.select("torch", ["index_copy_"]) if s.name == "index_copy_")
    mc = M.make_meta_case(spec, 5000, "torch")
    outs, _ = M.run_variants(mc, "cpu")
    M.compare_outputs(mc, outs)       # fills mc.compares
    from airlean.fuzz.repro import write_meta_repro
    p = write_meta_repro(str(tmp_path / "r.py"), mc, {"id": "t", "tier": "confirmed", "message": "m"})
    src = Path(p).read_text()
    compile(src, p, "exec")
    assert "def run_v0" in src and "def run_v1" in src and "COMPARES" in src


def test_cli_accepts_oracle():
    from airlean import cli
    a = cli.build_parser().parse_args(["dev", "fuzz", "--lib", "torch", "--oracle", "metamorphic"])
    assert a.oracle == "metamorphic"
    assert cli.build_parser().parse_args(["dev", "fuzz", "--lib", "mlx"]).oracle == "diff"


def test_mlx_negative_batch_stride_signature():
    from airlean.fuzz.triage import known_bug
    m = Mismatch("value")
    a, b = np.zeros((2, 4, 1, 17), np.float32), np.zeros((2, 4, 17, 65), np.float32)
    flipped = Case("matmul", "mlx", "float32", {"a": a, "b": b}, {}, {"b": [("flip", 1)]})
    assert known_bug("mlx", "matmul", flipped, m, "0.32.5").id == "mlx#5060"
    assert known_bug("mlx", "matmul", flipped, m, "0.33.0.dev20261210+14e9a56") is None   # fixed on main
    plain3 = Case("matmul", "mlx", "float32", {"a": a[0], "b": b[0]}, {}, {"b": [("flip", 0)]})
    assert known_bug("mlx", "matmul", plain3, m, "0.32.5") is None     # one batch dim: correct
    rows = Case("matmul", "mlx", "float32", {"a": a, "b": b}, {}, {"b": [("flip", 2)]})
    assert known_bug("mlx", "matmul", rows, m, "0.32.5") is None       # not a batch dim


def test_meta_repro_flushes_like_compare_outputs(tmp_path):
    """The repro's comparator flushes float32 / bfloat16 subnormals by the output dtype, as
    compare_outputs does: a float32 output of a float16 case is flushed, a float16 output not."""
    pytest.importorskip("torch")
    from airlean.fuzz.core import OpSpec
    from airlean.fuzz.repro import write_meta_repro
    spec = OpSpec("ident", "torch", "fake", gen=None, call=None, ref=None, check=None, code="x")
    for case_dt, A, B, nbad in (("float16", np.float32([1e-40]), np.float32([0.0]), 0),
                                ("float32", np.float16([6e-8]), np.float16([0.0]), 1)):
        c = Case("ident", "torch", case_dt, {"x": np.ones(1, np.float32)})
        mc = M.MetaCase("layout", "k", spec, "exact", M.MetaRel("layout", "exact"),
                        [M.Variant("a", spec, c), M.Variant("b", spec, c)],
                        compares=[M.Compare((0, 0, []), (1, 0, []))])
        assert (M.compare_outputs(mc, [[A], [B]]) is not None) == bool(nbad)
        ns = {"__name__": "repro"}
        exec(Path(write_meta_repro(str(tmp_path / f"{case_dt}.py"), mc, {"id": "t", "tier": "c", "message": "m"})).read_text(), ns)
        assert ns["violations"]([[A], [B]])[0] == nbad
