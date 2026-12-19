"""Tests for 74 torch special/promote exhaustive ops, unaligned-offset
aliasing probes, new large-stride PyTorch probes, and boundary-rows graduation."""
import numpy as np
import pytest
from test_fuzz_boundary import OK, WRONG, _fake_child, _sweep

from airlean.engine import findings
from airlean.fuzz import aliasing, exhaustive, ops
from airlean.fuzz import boundary as B
from airlean.fuzz import gen as G
from airlean.fuzz import large_stride_torch as LST
from airlean.lean import observed, verdict


def _torch_ops():
    return [spec for (lib, _), spec in ops.registry().items() if lib == "torch"]


def test_exhaustive_covers_all_74_torch_special_and_promote_ops():
    torch_ops = _torch_ops()
    target_ops = [o for o in torch_ops if o.family in ("special", "promote")]
    assert len(target_ops) == 74
    special_ops = [o for o in target_ops if o.family == "special"]
    promote_ops = [o for o in target_ops if o.family == "promote"]
    assert len(special_ops) == 68
    assert len(promote_ops) == 6

    import importlib.util
    have_torch = importlib.util.find_spec("torch") is not None
    for spec in target_ops:
        pairs = exhaustive.cases_for([spec])
        assert pairs, f"exhaustive.cases_for returned empty for {spec.name} ({spec.family})"
        s0, c0 = pairs[0]
        assert s0 is spec
        assert c0.inputs and all(isinstance(v, np.ndarray) for v in c0.inputs.values())
        if have_torch and spec.ref is not None:
            small_inputs = {k: (v[:4, :4] if v.ndim == 2 else v[:8]) for k, v in c0.inputs.items()}
            with np.errstate(all="ignore"):
                ref_out = spec.ref(small_inputs, c0.params, c0)
            assert isinstance(ref_out, list) and len(ref_out) >= 1 and isinstance(ref_out[0], np.ndarray)


def test_exhaustive_special_and_promote_case_shapes_and_dtypes():
    by_name = {o.name: o for o in _torch_ops()}
    # Unary fp16 special op covers full 65536 fp16 bitspace
    u_spec = next(o for o in _torch_ops() if o.family == "special" and o.name == "erfcx")
    u_pairs = exhaustive.cases_for([u_spec], dtypes=("float16",))
    assert len(u_pairs) == 1
    assert u_pairs[0][1].inputs["x"].dtype == np.float16
    assert u_pairs[0][1].inputs["x"].size == 65536

    # Binary special grid
    ig_pairs = exhaustive.cases_for([by_name["xlogy"]], dtypes=("float16",))
    assert len(ig_pairs) == 1
    assert ig_pairs[0][1].inputs["x"].dtype == np.float16
    assert ig_pairs[0][1].inputs["y"].dtype == np.float16

    # Mixed ldexp (fp16 x int)
    ld_pairs = exhaustive.cases_for([by_name["ldexp"]], dtypes=("float16",))
    assert len(ld_pairs) == 1
    assert ld_pairs[0][1].inputs["x"].dtype == np.float16
    assert ld_pairs[0][1].inputs["y"].dtype == np.int32

    # true_divide_int (int32 x int32)
    td_pairs = exhaustive.cases_for([by_name["true_divide_int"]])
    assert len(td_pairs) == 1
    assert td_pairs[0][1].inputs["x"].dtype == np.int32
    assert td_pairs[0][1].inputs["y"].dtype == np.int32

    # promote_add covers float16/float32 and bfloat16/float32 mixed cases
    pa_pairs = exhaustive.cases_for([by_name["promote_add"]])
    assert len(pa_pairs) >= 2
    assert any(c.inputs["x"].dtype == np.float16 and c.inputs["y"].dtype == np.float32 for _, c in pa_pairs)

    # promote_where includes boolean cond
    pw_pairs = exhaustive.cases_for([by_name["promote_where"]])
    assert len(pw_pairs) >= 2
    assert all(c.inputs["cond"].dtype == np.bool_ for _, c in pw_pairs)


def test_aliasing_includes_unaligned_offset_alias_for_torch_and_mlx():
    for lib in ("torch", "mlx"):
        specs = {s.name: s for s in aliasing.alias_specs(lib)}
        assert "alias_unaligned_offset_alias" in specs
        spec = specs["alias_unaligned_offset_alias"]
        ctx = G.Ctx(np.random.default_rng(42), lib)
        for _ in range(5):
            case = spec.gen(ctx)
            assert "x" in case.inputs
            assert case.inputs["x"].ndim == 1
            assert case.inputs["x"].size >= 5
            ref_out = spec.ref(case.inputs, case.params, case)
            assert isinstance(ref_out, list) and len(ref_out) >= 1
            assert all(isinstance(r, np.ndarray) for r in ref_out)
            assert ref_out[0].size > 0


def test_large_stride_torch_new_probes_straddle_limits():
    expected_new = [
        "sdpa_prefill_k_bf16",
        "sdpa_prefill_q_bf16",
        "softmax_rows",
        "layer_norm_rows",
        "rms_norm_rows",
        "transpose_copy_rows",
    ]
    for name in expected_new:
        assert name in LST.PROBE_BY_NAME, f"missing probe {name}"
        p = LST.PROBE_BY_NAME[name]
        g_trig = LST.geometry(p, "trigger")
        g_ctrl = LST.geometry(p, "control")
        g_same = LST.geometry(p, "same")
        assert g_trig.max_row_offset > p.limit, (name, g_trig.max_row_offset, p.limit)
        assert g_ctrl.max_row_offset <= p.limit, (name, g_ctrl.max_row_offset, p.limit)
        assert g_same.max_row_offset > p.limit, (name, g_same.max_row_offset, p.limit)
        assert g_trig.L > 0 and g_trig.nbytes > 0


@pytest.mark.lean
def test_boundary_rows_graduated_from_preview(monkeypatch):
    # Not in Lean preview table anymore
    tables = verdict.ask([{"op": "tables"}])[0]
    assert "boundary-rows" not in tables["preview"]

    # gate_preview does not demote boundary-rows when preview=False
    f = findings.Finding(kind="boundary-rows", tier="CONFIRMED", kernel="k", message="m")
    findings.gate_preview([f], preview=False)
    assert f.tier == "CONFIRMED"

    # Lean observed verdictcheck confirms boundary-rows without preview=True
    q = {"fail": dict(WRONG), "again": dict(WRONG), "control": dict(OK), "cpu": dict(OK)}
    ok, msg = observed.decide("boundary-rows", q)
    assert ok is True, msg
    assert msg == "verified: verdictcheck boundary-rows"

    # check_rows confirms with preview=False
    res = {
        ("gpu", None): _sweep(dict(OK, R=100), dict(WRONG, R=200)),
        ("gpu", 200): _sweep(dict(WRONG, R=200)),
        ("gpu", 100): _sweep(dict(OK, R=100)),
        ("cpu", 200): _sweep(dict(OK, R=200)),
    }
    monkeypatch.setattr(B, "child", _fake_child(res)[0])
    r = B.check_rows("py", "mlx", "add", 1, max_gb=1, preview=False)
    assert r["tier"] == "confirmed"
    assert r["details"].get("lean") == "verified: verdictcheck boundary-rows"
    assert "preview" not in r["details"]
