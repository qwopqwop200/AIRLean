"""Large-stride family (airlean/fuzz/large_stride.py): stride / control / landing construction.
CPU only (no MLX): geometry, the simulated logical view and the KnownBug labels."""
from __future__ import annotations

import numpy as np
import pytest

from airlean.fuzz import large_stride as LS

I32, U32 = LS.I32, LS.U32


@pytest.mark.parametrize("mult,width,limit,align", [
    (31, 64, I32, 1), (3, 8, I32, 1), (15, 64, I32, 1), (63, 8, U32, 1), (1, 8, I32, 1),
    (31, 64, I32, 64), (4095, 8, I32, 1), (2048, 2048, I32, 1), (48, 64, I32, 8)])
def test_stride_pair_crosses_by_a_few_and_control_stays_below(mult, width, limit, align):
    t, c = LS.stride_pair(mult, width, limit, align)
    assert mult * t > limit and mult * (t - align) <= limit       # smallest crossing multiple
    assert mult * t - limit <= mult * align                        # "by a few elements"
    assert mult * c + width - 1 <= limit                           # control below the limit
    assert mult * (c + align) + width - 1 > limit                  # and as close as possible
    assert t % align == 0 and c % align == 0 and c < t


def test_stride_pair_values():
    assert LS.stride_pair(31, 64) == (69273667, 69273664)
    assert LS.stride_pair(7, 1024) == (306783379, 306783232)
    assert LS.stride_pair(63, 8, U32) == (68174085, 68174083)
    assert LS.stride_pair(63, 8)[0] == LS.stride_pair(63, 1)[0] == 34087043
    assert LS.stride_pair(4095, 8)[0] == 524417
    g = LS.geometry(LS.PROBE_BY_NAME["qmm_t_affine_m2"], "trigger")
    assert g.extra["N"] == 1048640 and g.extra["target_byte"] == 2147612672
    assert g.landing == [63]
    gc = LS.geometry(LS.PROBE_BY_NAME["qmm_t_affine_m2"], "control")
    assert gc.extra["target_byte"] == 2 ** 31 - 2048 and not gc.landing
    with pytest.raises(ValueError):
        LS.stride_pair(0)


STRIDED = [p for p in LS.PROBES if p.op not in ("qmm", "gather_qmm")]


@pytest.mark.parametrize("p", LS.PROBES, ids=lambda p: p.name)
def test_trigger_wraps_only_the_last_row_and_control_does_not(p):
    gt, gc = LS.geometry(p, "trigger"), LS.geometry(p, "control")
    assert gt.max_row_offset > p.limit and gt.wrapping >= 1
    assert gc.max_row_offset + p.width - 1 <= p.limit and gc.wrapping == 0
    assert gt.nbytes <= 4.5 * 2 ** 30, f"{p.name} needs {gt.nbytes / 2 ** 30:.2f} GB"
    if p.op not in ("qmm", "gather_qmm"):
        # only the largest row index crosses: (mult - 1) * L stays below the limit
        rel, row = LS._rel_offsets(gt.view.shape, gt.view.strides)
        assert len(set(row[row > p.limit].tolist())) == 1
        assert (p.mult - 1) * gt.L <= p.limit


@pytest.mark.parametrize("p", STRIDED, ids=lambda p: p.name)
def test_simulated_view_is_the_intended_operand(p):
    for mode in ("trigger", "control", "same"):
        g = LS.geometry(p, mode)
        assert np.array_equal(LS.simulate(g), np.asarray(g.view.values, np.float64)), (p.name, mode)
        rel, _ = LS._rel_offsets(g.view.shape, g.view.strides)
        assert g.offset >= 0 and g.offset + rel.max() < g.nelem
        for off, v in g.entries:
            assert 0 <= off and off + len(v) <= g.nelem


@pytest.mark.parametrize("p", [p for p in STRIDED if p.landing], ids=lambda p: p.name)
def test_landing_lands_in_the_buffer_outside_the_view(p):
    g = LS.geometry(p, "trigger")
    rel, row = LS._rel_offsets(g.view.shape, g.view.strides)
    view = set((g.offset + rel).tolist())
    wraps = row > p.limit
    assert len(g.landing) == int(wraps.sum()) > 0
    # wrapped address = exact address - 2^32, inside the buffer and not on a view element
    exact = sorted((g.offset + rel[wraps]).tolist())
    assert g.landing == [e - LS.TWO32 for e in exact]
    assert all(0 <= x < g.nelem for x in g.landing) and not (set(g.landing) & view)
    # flip: nothing written there (0) while some right values are non-zero; same: the right values
    vals = np.asarray(g.view.values, np.float64).reshape(-1)[wraps]
    assert (vals != 0).any()
    written = {off + i for off, v in g.entries for i in range(len(v))}
    assert not (set(g.landing) & written)
    gs = LS.geometry(p, "same")
    same = {off + i: x for off, v in gs.entries for i, x in enumerate(v)}
    order = np.argsort(rel[wraps])
    assert [same[x] for x in gs.landing] == vals[order].tolist()
    # the control run does not use the landing layout
    assert not LS.geometry(p, "control").landing


def test_uint_probes_always_land_in_the_buffer():
    for p in LS.PROBES:
        if p.limit == U32:
            assert p.landing, p.name      # a uint wrap reads inside the buffer: flip/same needed


def test_labels_name_the_bug_of_the_wrapping_code():
    lab = {p.name: LS.label(p) for p in LS.PROBES}
    # kernels that index in 64 bits or other code: no label (a CONFIRMED finding there is new)
    for n in ("matmul_gemv_t", "qmm_t_affine_m1", "qmm_t_affine_m16", "gather_qmm_m2", "gather_qmm_sorted",
              "sdpa_full_mask_q", "qmm_n_affine_m1", "qmm_n_affine_m2", "qmm_n_affine_step_m4"):
        assert lab[n] == "", n


def test_select_patterns():
    assert {p.op for p in LS.select("sdpa")} == {"sdpa"}
    assert [p.name for p in LS.select("compile_2d")] == ["compile_2d"]
    assert len(LS.select("large-stride")) == len(LS.PROBES) == len(LS.select(""))
    assert {p.name for p in LS.select("qmm_t_*_m2")} == {"qmm_t_affine_m2", "qmm_t_mxfp4_m2"}


def test_check_probe_tiering(monkeypatch):
    p = LS.PROBE_BY_NAME["compile_2d"]
    runs = {}

    def fake(python, name, mode, **kw):
        return dict(runs[mode], mode=mode, L=1, version="0.32.5", limit=p.limit,
                    max_row_offset=LS.geometry(p, mode).max_row_offset)
    monkeypatch.setattr(LS, "run_isolated", fake)
    bad = {"gpu_ok": False, "cpu_ok": True, "copy_ok": True, "wrong_positions": [[0, 63, 0]]}
    runs.update(trigger=bad, control={"gpu_ok": True}, same={"gpu_ok": True})
    f = LS.check_probe(p, "py")
    assert f["tier"] == "CONFIRMED" and f["known"] == LS.label(p) and len(f["runs"]) == 4
    runs["same"] = {"gpu_ok": False}                   # landing proof fails
    assert LS.check_probe(p, "py")["tier"] == "SUSPECT"
    runs.update(same={"gpu_ok": True}, control={"gpu_ok": False})      # control wrong too
    assert LS.check_probe(p, "py")["tier"] == "SUSPECT"
    runs.update(control={"gpu_ok": True}, trigger=dict(bad, cpu_ok=False, copy_ok=False))
    assert LS.check_probe(p, "py")["tier"] == "SUSPECT"
    runs.update(trigger={"gpu_ok": True})
    assert LS.check_probe(p, "py")["tier"] == "pass"
    runs.update(trigger={"error": "boom"})
    assert LS.check_probe(p, "py")["tier"] == "error"
    assert LS.check_probe(p, "py", max_gb=1)["tier"] == "skipped"


def test_quantized_landing_is_in_the_front_rows():
    for name in ("qmm_t_affine_m2", "qmm_n_affine_m4"):
        p = LS.PROBE_BY_NAME[name]
        g = LS.geometry(p, "trigger")
        e = g.extra
        assert e["front_rows"] > 0 and len(g.landing) == 1
        if p.kind == "qmm_n":
            # row `mult` read (mult * N - 2^32) * bits / 8 bytes from the view start
            assert e["landing_byte"] == e["front_rows"] * e["row_bytes"] + (p.mult * g.L - LS.TWO32) // 2
            assert 0 <= e["landing_byte"] and e["landing_byte"] + e["row_bytes"] <= e["front_rows"] * e["row_bytes"]
            assert 0 <= e["landing_scale"] < e["front_rows"] * (g.L // 64)
        else:
            assert 0 <= g.landing[0] < e["front_rows"]
            assert (e["front_rows"] + e["target_row"] - g.landing[0]) * e["row_bytes"] == LS.TWO32
