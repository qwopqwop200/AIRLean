"""Tests for aliasing and donated-buffer metamorphic relations (#44 / C2)."""
from __future__ import annotations

import ast
from pathlib import Path

import numpy as np

from airlean.fuzz import aliasing
from airlean.fuzz import metamorphic as M
from airlean.fuzz.core import Case, OpSpec
from airlean.fuzz.opbase import exact_check
from airlean.fuzz.repro import write_meta_repro


def test_alias_exactness_class_policy():
    # Move / selection / bitwise ops are exact on every dtype
    for op in ("copy", "flip_copy", "abs", "neg", "negative", "floor", "ceil", "maximum", "minimum"):
        assert aliasing.alias_cls(op, "float32") == "exact"
        assert aliasing.alias_cls(op, "float16") == "exact"
        assert aliasing.alias_cls(op, "int32") == "exact"
    # Integer arithmetic is exact; float arithmetic is class 'round'
    for op in ("add", "sub", "subtract", "mul", "multiply"):
        assert aliasing.alias_cls(op, "int32") == "exact"
        assert aliasing.alias_cls(op, "int8") == "exact"
        assert aliasing.alias_cls(op, "uint8") == "exact"
        assert aliasing.alias_cls(op, "float32") == "round"
        assert aliasing.alias_cls(op, "float16") == "round"
        assert aliasing.alias_cls(op, "bfloat16") == "round"
    for op in ("exp", "sin", "cos", "tanh", "sigmoid"):
        assert aliasing.alias_cls(op, "float32") == "round"


def _overlap_shift_spec(name: str, buggy_gpu: bool) -> OpSpec:
    """Buggy/fixed aliasing pair: overlapping shift `dst = buf[1:] <- src = buf[:-1]`.

    When `buggy_gpu=True`, GPU writes sequentially left-to-right into the aliased buffer
    (propagating `x[0]` across the whole slice), while CPU and the out-of-place reference copy
    cleanly. When `buggy_gpu=False`, GPU performs a non-corrupting copy.
    """
    arr0 = np.array([10, 20, 30, 40, 50], dtype=np.int32)

    def _call(_L, a, _p, dev, out=None):
        x = np.asarray(a["x"])
        ref = x[:-1].copy()
        buf = x.copy()
        if dev == "gpu" and buggy_gpu:
            # Naive in-place left-to-right aliasing bug: overwrites buf[i+1] before reading it
            for i in range(len(buf) - 1):
                buf[i + 1] = buf[i]
            aliased = buf[1:]
        else:
            aliased = x[:-1].copy()
        return (aliased, ref)

    spec = OpSpec(
        name=name,
        lib="mlx",
        family="alias",
        gen=lambda _ctx: Case(name, "mlx", "int32", {"x": arr0.copy()}, {}, {}, {"op": "copy", "mode": "shift"}),
        call=_call,
        ref=lambda x, _p, _c: [x["x"][:-1], x["x"][:-1]],
        check=exact_check(),
        code="(x[:-1], x[:-1])",
        dtypes=("int32",),
    )
    spec.metamorphic = (M.MetaRel("alias", "exact", "overlapping copy must match out-of-place"),)
    return spec


def test_aliasing_buggy_fixed_pair_through_lean_metamorphic_gate(tmp_path: Path, monkeypatch):
    def _run_dev(spec: OpSpec, case: Case, dev: str, *_a, **_kw):
        outs = spec.call(None, {"x": case.logical("x")}, case.params, dev)
        return [np.asarray(o) for o in outs], None

    monkeypatch.setattr(M, "run_device", _run_dev)
    monkeypatch.setattr(M, "run_repro_fresh", lambda _p: "REPRODUCED")

    # Buggy aliasing kernel -> CONFIRMED by Lean verdictcheck metamorphic
    buggy = _overlap_shift_spec("alias_shift_buggy", buggy_gpu=True)
    mc_bad = M.make_meta_case(buggy, seed=7, lib="mlx", relation="alias")
    assert mc_bad is not None and mc_bad.cls == "exact"
    mt = M.MetaTriage(str(tmp_path / "buggy"), log=lambda _s: None)
    rec = M.evaluate_meta(mc_bad, mt)
    assert rec is not None
    assert rec["tier"] == "confirmed"
    assert rec["relation"] == "alias"
    assert "verdictcheck metamorphic" in rec["details"]["lean"]

    # Fixed kernel -> holds (no finding)
    fixed = _overlap_shift_spec("alias_shift_fixed", buggy_gpu=False)
    mc_ok = M.make_meta_case(fixed, seed=7, lib="mlx", relation="alias")
    assert mc_ok is not None and mc_ok.cls == "exact"
    mt_ok = M.MetaTriage(str(tmp_path / "fixed"), log=lambda _s: None)
    assert M.evaluate_meta(mc_ok, mt_ok) is None


def test_aliasing_float_round_class_never_confirms_from_relation_alone(tmp_path: Path, monkeypatch):
    """Float arithmetic aliasing has class 'round': a discrepancy where both variants pass the
    float64 reference must stay SUSPECT (round_note), never CONFIRMED."""
    arr0 = np.array([1.0, 2.0, 3.0, 4.0], dtype=np.float32)
    spec = OpSpec(
        name="alias_float_round_demo",
        lib="mlx",
        family="alias",
        gen=lambda _ctx: Case("alias_float_round_demo", "mlx", "float32", {"x": arr0.copy()}, {}, {},
                              {"op": "add", "mode": "self"}),
        call=lambda _L, a, _p, _dev, out=None: (a["x"] * 2.0 + np.float32(1e-4), a["x"] * 2.0),
        ref=lambda x, _p, _c: [x["x"] * 2.0, x["x"] * 2.0],
        check=aliasing._alias_check,
        code="(x + x, x + x)",
        dtypes=("float32",),
    )
    spec.metamorphic = (M.MetaRel("alias", "exact", "float add resolves to class round"),)

    def _run_dev(sp: OpSpec, case: Case, dev: str, *_a, **_kw):
        outs = sp.call(None, {"x": case.logical("x")}, case.params, dev)
        return [np.asarray(o) for o in outs], None

    monkeypatch.setattr(M, "run_device", _run_dev)
    from airlean.fuzz import core
    monkeypatch.setattr(core, "run_device", _run_dev)

    mc = M.make_meta_case(spec, seed=3, lib="mlx", relation="alias")
    assert mc is not None and mc.cls == "round"
    mt = M.MetaTriage(str(tmp_path / "round"), log=lambda _s: None)
    rec = M.evaluate_meta(mc, mt)
    assert rec is not None
    assert rec["tier"] == "suspect"
    assert rec["relation_class"] == "round"


def test_alias_specs_cpu_roundtrip_torch_and_mlx(tmp_path: Path):
    import importlib.util
    for lib, mod, expected_names in [
        ("torch", "torch", {"alias_inplace_unary", "alias_inplace_binary", "alias_out_param",
                            "alias_overlap_views", "alias_unaligned_offset_alias"}),
        ("mlx", "mlx", {"alias_compile_donate", "alias_overlap_slice", "alias_unaligned_offset_alias"}),
    ]:
        specs = M.select(lib, ["alias"])
        assert {s.name for s in specs} == expected_names
        have_lib = importlib.util.find_spec(mod) is not None
        seen_exact = seen_round = False
        for spec in specs:
            for seed in range(12):
                mc = M.make_meta_case(spec, seed=seed, lib=lib, relation="alias")
                assert mc is not None
                seen_exact |= (mc.cls == "exact")
                seen_round |= (mc.cls == "round")
                if have_lib:
                    outs, errs = M.run_variants(mc, "cpu")
                    assert all(e is None for e in errs), f"{lib}.{spec.name} seed={seed}: {errs}"
                    m = M.compare_outputs(mc, outs)
                    if mc.cls == "exact":
                        assert m is None, f"{lib}.{spec.name} seed={seed} exact violation on CPU: {m}"
                if seed == 0:
                    repro = write_meta_repro(
                        str(tmp_path / f"{lib}_{spec.name}.py"),
                        mc,
                        {"id": f"test-{lib}-{spec.name}", "tier": "suspect", "message": "test"},
                    )
                    ast.parse(Path(repro).read_text())
        assert seen_exact and seen_round, f"{lib}: expected both exact and round alias cases"


def test_a9_fuzzer_recall_bug_regressions():
    """Regressions for A9: complex64 repro serialization, ops_promote dtype Mismatch(exp=),
    and build_alias preserving non-contiguous case.views."""
    from airlean.fuzz import ops_promote, repro
    from airlean.fuzz.metamorphic import MetaRel

    # 1. repro._arr_code handles complex64 without losing imaginary part or raising TypeError.
    arr_c = np.array([1.5 - 2.25j, complex(np.nan, np.inf)], dtype=np.complex64)
    code = repro._arr_code("z", arr_c, {})
    ns: dict = {"np": np}
    exec(code, ns)
    assert ns["z"].dtype == np.complex64
    assert ns["z"][0] == np.complex64(1.5 - 2.25j)
    assert np.isnan(ns["z"][1].real) and np.isposinf(ns["z"][1].imag)

    # 2. ops_promote._promote_check returns Mismatch(exp=...) on dtype mismatch (not TypeError).
    c_prom = Case("promote_add", "torch", "float32", {"a": np.ones(4, np.float32), "b": np.ones(4, np.float32)})
    ms = ops_promote._promote_check([np.ones(4, np.float16)], [(None, [np.ones(4, np.float64)])], c_prom)
    assert len(ms) == 1 and ms[0].kind == "dtype" and ms[0].got == "float16" and ms[0].exp == "float32"

    # 3. aliasing.build_alias preserves non-contiguous case.views.
    spec = aliasing.alias_specs("torch")[0]
    c_view = Case(spec.name, "torch", "float32", {"x": np.arange(12, dtype=np.float32).reshape(3, 4)},
                  views={"x": [("transpose", (1, 0))]}, params={"op": "copy", "mode": "default"})
    mc = aliasing.build_alias(spec, c_view, MetaRel("alias", "exact", "t"), np.random.default_rng(0))
    assert mc.variants[0].case.views == {"x": [("transpose", (1, 0))]}
