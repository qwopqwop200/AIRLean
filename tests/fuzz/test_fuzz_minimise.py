"""Tests for the general shape + parameter delta-debug minimiser (#45 / C10)."""
from __future__ import annotations

from pathlib import Path

import numpy as np

from airlean.fuzz import core, leanfuzz, tolerance, triage
from airlean.fuzz import metamorphic as M
from airlean.fuzz.core import Case, OpSpec
from airlean.fuzz.opbase import exact_check


def test_minimise_shrinks_matmul_below_fuzzcheck_cap(monkeypatch):
    """A matmul case exceeding leanfuzz.MAX_VALUES (2^18) per output element cannot be checked
    by fuzzcheck before minimisation; general coupled-axis delta-debug shrinks K below 2^18 so
    real Lean fuzzcheck decides and confirms it."""
    K_BIG = leanfuzz.MAX_VALUES + 64  # > 2^18 values per row/col -> exceeds MAX_VALUES

    def _ref(x, _p, _c):
        return [x["a"].astype(np.float64) @ x["b"].astype(np.float64)]

    def _check(got, variants, case):
        r0 = variants[0][1][0]
        return tolerance.cmp_float(got[0], r0, np.maximum(np.abs(r0), 1.0) * 1e-4, case.dtype)

    spec = OpSpec(
        name="matmul",
        lib="mlx",
        family="matmul",
        gen=lambda _ctx: case0,
        call=lambda _L, _a, _p, _dev, out=None: None,
        ref=_ref,
        check=_check,
        dtypes=("float32",),
    )

    a0 = np.ones((2, K_BIG), dtype=np.float32)
    b0 = np.ones((K_BIG, 2), dtype=np.float32)
    case0 = Case("matmul", "mlx", "float32", {"a": a0, "b": b0}, {}, {}, {})

    def _run_dev(_sp: OpSpec, c: Case, dev: str, *_a, **_kw):
        aa, bb = c.logical("a"), c.logical("b")
        out = (aa @ bb).astype(np.float32)
        if dev == "gpu" and aa.shape[-1] >= 4:
            # Synthetic GPU bug whenever K >= 4: corrupt output[0, 0] massively
            out = out.copy()
            out[0, 0] = np.float32(-999999.0)
        return [out], None

    monkeypatch.setattr(core, "run_device", _run_dev)

    res0 = core.evaluate(spec, case0)
    m0 = triage.candidate(res0.mismatches)
    assert m0 is not None
    # Before minimisation: > 2^18 inputs per output element -> fuzzcheck declines (requests empty)
    assert leanfuzz.requests(spec, case0, res0.outputs, res0.refs, m0) == []

    mcase, mm, evals = triage.minimise(spec, case0, m0)
    assert evals > 0
    assert mcase.logical("a").shape[-1] < leanfuzz.MAX_VALUES
    assert mcase.nelem() < 64

    # After minimisation: real Lean fuzzcheck decides and confirms the shrunk case!
    mres = core.evaluate(spec, mcase)
    cres = core.evaluate(spec, mcase, dev="cpu", sentinel=False)
    ok, text, ans = leanfuzz.decide(spec, mcase, mres.outputs, mres.refs, mm, cpu=cres.outputs)
    assert ok is True, f"expected fuzzcheck to confirm minimised case, got: {text}"
    assert ans and ans[0]["verdict"] == "confirmed"
    assert ans[0]["cpu"] == "within"


def test_minimise_simplifies_extraneous_params(monkeypatch):
    """Parameter delta-debug simplifies unused booleans, ints, tuples, and floats."""
    def _ref(x, _p, _c):
        return [x["x"].astype(np.float64)]

    def _check(got, variants, case):
        return tolerance.cmp_float(got[0], variants[0][1][0], 1e-5, case.dtype)

    case0 = Case(
        "param_demo", "mlx", "float32",
        {"x": np.ones((8, 8), dtype=np.float32)},
        {}, {},
        {"keepdims": True, "padding": (4, 4), "groups": 8, "scale": 3.5},
    )
    spec = OpSpec(
        name="param_demo", lib="mlx", family="conv",
        gen=lambda _ctx: case0,
        call=lambda _L, _a, _p, _dev, out=None: None,
        ref=_ref, check=_check, dtypes=("float32",),
    )

    def _run_dev(_sp: OpSpec, c: Case, dev: str, *_a, **_kw):
        arr = c.logical("x").copy()
        if dev == "gpu":
            arr.reshape(-1)[0] = np.float32(100.0)
        return [arr], None

    monkeypatch.setattr(core, "run_device", _run_dev)

    res0 = core.evaluate(spec, case0)
    m0 = triage.candidate(res0.mismatches)
    assert m0 is not None
    mcase, _mm, evals = triage.minimise(spec, case0, m0, max_evals=48)
    assert evals > 0
    assert mcase.nelem() == 1
    assert mcase.params["keepdims"] is False
    assert mcase.params["padding"] == (0, 0)
    assert mcase.params["groups"] == 1
    assert mcase.params["scale"] in (0.0, 1.0)


def test_minimise_meta_shrinks_layout_and_runs_in_meta_triage(tmp_path: Path, monkeypatch):
    """General metamorphic minimiser shrinks a layout MetaCase while preserving the transpose
    view on variant 1, and MetaTriage records `minimise_evals > 0`."""
    arr0 = np.arange(16 * 32, dtype=np.int32).reshape(16, 32)
    base = Case("demo_copy", "mlx", "int32", {"x": arr0.copy()}, {}, {}, {"flag": True})
    transposed = Case(
        "demo_copy", "mlx", "int32",
        {"x": np.ascontiguousarray(arr0.T)},
        {}, {"x": [("transpose", (1, 0))]}, {"flag": True},
    )
    spec = OpSpec(
        name="demo_copy", lib="mlx", family="shape",
        gen=lambda _ctx: base,
        call=lambda _L, a, _p, _dev, out=None: a["x"],
        ref=lambda x, _p, _c: [x["x"]],
        check=exact_check(),
        code="x",
        dtypes=("int32",),
    )
    rel = M.MetaRel("layout", "exact", "copy must match across layouts")
    mc = M.MetaCase("layout", "transpose", spec, "exact", rel,
                    [M.Variant("contig", spec, base), M.Variant("view", spec, transposed)])

    def _run_dev(_sp: OpSpec, c: Case, dev: str, *_a, **_kw):
        out = np.asarray(c.logical("x"), order="C").copy()
        if dev == "gpu" and c.views.get("x") and out.shape[0] >= 2:
            # Bug triggers on any transposed view with dim0 >= 2
            out[0, 0] = np.int32(-999)
        return [out], None

    monkeypatch.setattr(M, "run_device", _run_dev)
    monkeypatch.setattr(M, "run_repro_fresh", lambda _p: "REPRODUCED")

    mt = M.MetaTriage(str(tmp_path), log=lambda _s: None)
    rec = M.evaluate_meta(mc, mt)
    assert rec is not None
    assert rec["tier"] == "confirmed"
    assert rec["minimise_evals"] > 0
    assert "[2, 1]" in rec["minimised_case"] or "[2, 2]" in rec["minimised_case"]
    assert "'flag': False" in rec["minimised_case"]
    assert "transpose" in rec["minimised_case"]
    assert "verdictcheck metamorphic" in rec["details"]["lean"]
