"""I5: View-preserving & coupled-parameter minimisation (minimise.py), unaligned offset slice
view generation (gen.py / backends.py), and unskipping all 37 ops in boundary.py."""
from __future__ import annotations

import numpy as np
import pytest

from airlean.fuzz import backends, boundary, minimise, ops
from airlean.fuzz import gen as G
from airlean.fuzz.core import Case


def test_minimise_preserves_views_across_all_view_kinds():
    rng = np.random.default_rng(0)
    # 1. Transpose view
    a = rng.standard_normal((8, 16)).astype(np.float32)
    c_tr = Case(op="neg", lib="mlx", dtype="float32", inputs={"x": a},
                views={"x": [("transpose", [1, 0])]})
    cands = minimise.dd_shape_candidates(c_tr)
    preserved = [c for c in cands if c.views.get("x") and c.logical("x").shape[0] < 16]
    assert preserved, "expected view-preserving transpose candidate"
    assert preserved[0].views["x"] == [("transpose", [1, 0])]
    assert preserved[0].logical("x").shape == (8, 8)

    # 2. Strided slice view
    b = rng.standard_normal((4, 20)).astype(np.float32)
    c_sl = Case(op="neg", lib="mlx", dtype="float32", inputs={"x": b},
                views={"x": [("slice", [[None, None, None], [1, 17, 2]])]})
    assert c_sl.logical("x").shape == (4, 8)
    cands_sl = minimise.dd_shape_candidates(c_sl)
    pres_sl = [c for c in cands_sl if c.views.get("x") and c.logical("x").shape[1] == 4]
    assert pres_sl and pres_sl[0].views["x"][0][0] == "slice"

    # 3. Broadcast view
    c_br = Case(op="neg", lib="mlx", dtype="float32",
                inputs={"x": rng.standard_normal((1, 8)).astype(np.float32)},
                views={"x": [("broadcast", [16, 8])]})
    cands_br = minimise.dd_shape_candidates(c_br)
    pres_br = [c for c in cands_br if c.views.get("x") and c.logical("x").shape == (8, 8)]
    assert pres_br and pres_br[0].views["x"] == [("broadcast", [8, 8])]

    # 4. Unaligned offset view
    c_off = Case(op="neg", lib="mlx", dtype="float32",
                 inputs={"x": rng.standard_normal((70,)).astype(np.float32)},
                 views={"x": [("offset", 3, [4, 16])]})
    cands_off = minimise.dd_shape_candidates(c_off)
    pres_off = [c for c in cands_off if c.views.get("x") and c.logical("x").shape == (4, 8)]
    assert pres_off and pres_off[0].views["x"] == [("offset", 3, [4, 8])]

    # 5. Flip + transpose composition
    c_comp = Case(op="neg", lib="mlx", dtype="float32", inputs={"x": a},
                  views={"x": [("transpose", [1, 0]), ("flip", 0)]})
    cands_comp = minimise.dd_shape_candidates(c_comp)
    pres_comp = [c for c in cands_comp if len(c.views.get("x") or []) == 2 and c.logical("x").shape[0] == 8]
    assert pres_comp


def test_minimise_adjusts_coupled_parameters_on_shape_shrink():
    arr = np.arange(16, dtype=np.float32)
    c_topk = Case(op="topk", lib="mlx", dtype="float32", inputs={"x": arr}, params={"k": 12, "axis": 0})
    cands = minimise.dd_shape_candidates(c_topk)
    shrunk = [c for c in cands if c.logical("x").shape == (8,)]
    assert shrunk and all(c.params["k"] <= 8 for c in shrunk)

    c_gn = Case(op="group_norm", lib="torch", dtype="float32",
                inputs={"x": np.zeros((2, 16, 4), dtype=np.float32)}, params={"groups": 8})
    cands_gn = minimise.dd_shape_candidates(c_gn)
    shrunk_gn = [c for c in cands_gn if c.logical("x").shape[1] == 4]
    assert shrunk_gn and all(4 % c.params["groups"] == 0 and c.params["groups"] <= 4 for c in shrunk_gn)


def test_unaligned_offset_view_generator_and_backends():
    ctx = G.Ctx(np.random.default_rng(42), "mlx", extended=True)
    base_shape, vops = G.unaligned_offset_view(ctx, (3, 5))
    assert len(vops) == 1 and vops[0][0] == "offset"
    elem_off = vops[0][1]
    assert elem_off % 2 == 1 and base_shape[0] >= elem_off + 15

    # Extended layout_for actually draws offset views
    seen_offset = False
    for s in range(60):
        _, lops = G.layout_for(G.Ctx(np.random.default_rng(s), "mlx", extended=True), (4, 6))
        if any(op[0] == "offset" for op in lops):
            seen_offset = True
            break
    assert seen_offset

    # np_view matches MLX and PyTorch views bit-for-bit on unaligned offsets
    base = np.arange(base_shape[0], dtype=np.float32)
    want = backends.np_view(base, vops)
    assert want.shape == (3, 5) and float(want[0, 0]) == float(elem_off)

    if pytest.importorskip("mlx", reason="mlx not installed"):
        bm = backends.get("mlx")
        got_m = bm.to_numpy(bm.view(bm.array(base, "float32", "cpu"), vops, "cpu"))
        assert np.array_equal(got_m, want)

    pytest.importorskip("torch")
    bt = backends.get("torch")
    t_view = bt.view(bt.array(base, "float32", "cpu"), vops, "cpu")
    assert t_view.storage_offset() == elem_off
    assert np.array_equal(bt.to_numpy(t_view), want)


def test_boundary_engine_unskips_all_37_previously_skipped_ops():
    import importlib.util
    have_mlx = importlib.util.find_spec("mlx") is not None
    have_torch = importlib.util.find_spec("torch") is not None
    reg = ops.registry()
    # Quantized MLX generators call `mlx.core.quantize` directly during gen().
    mlx_runtime_gen = {"gather_qmm", "quantized_matmul", "fp_quantize", "qqmm"}
    skipped = [
        (lib, name) for (lib, name), spec in sorted(reg.items())
        if lib in ("mlx", "torch")
        and (have_mlx or not (lib == "mlx" and (name in mlx_runtime_gen or "quant" in name)))
        and (have_torch or lib != "torch")
        and boundary.knobs(spec).sizes == 0
    ]
    assert skipped == [], f"ops still skipped by boundary.knobs: {skipped}"

    # Verify representative ops from the 37 previously skipped ones generate clean boundary cases
    reps = [
        ("mlx", "hadamard_transform"),
        ("mlx", "conv_general3d"),
        ("torch", "mse_loss"),
        ("torch", "cdist"),
        ("torch", "grad_conv2d"),
        ("torch", "mha"),
    ]
    if have_mlx:
        reps.append(("mlx", "fp_quantize"))
    for lib, name in reps:
        spec = reg[(lib, name)]
        c = boundary.size_case(spec, 0)
        assert c.op == name and c.inputs
