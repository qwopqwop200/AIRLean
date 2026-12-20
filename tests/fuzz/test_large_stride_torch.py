"""Large-stride family, PyTorch MPS probes (airlean/fuzz/large_stride_torch.py): stride / control /
landing construction, the rows probes of the quantized matmuls, labels and tiering.
CPU only (no torch needed)."""
from __future__ import annotations

from pathlib import Path

import numpy as np
import pytest

from airlean.fuzz import large_stride as LS
from airlean.fuzz import large_stride_torch as LT

I32, U32 = LS.I32, LS.U32
STRIDED = [p for p in LT.PROBES if p.op != "qmm"]
ROWS = [p for p in LT.PROBES if p.op == "qmm"]


@pytest.mark.parametrize("p", LT.PROBES, ids=lambda p: p.name)
def test_trigger_crosses_the_limit_and_control_stays_below(p):
    gt, gc = LT.geometry(p, "trigger"), LT.geometry(p, "control")
    assert gt.max_row_offset > p.limit and gt.wrapping >= 1
    assert gc.max_row_offset + p.width - 1 <= p.limit and gc.wrapping == 0
    assert gc.L < gt.L
    assert gt.nbytes <= 4.5 * 2 ** 30, f"{p.name} needs {gt.nbytes / 2 ** 30:.2f} GB"


@pytest.mark.parametrize("p", STRIDED, ids=lambda p: p.name)
def test_only_the_last_row_crosses(p):
    gt = LT.geometry(p, "trigger")
    rel, row = LS._rel_offsets(gt.view.shape, gt.view.strides)
    assert len(set(row[row > p.limit].tolist())) == 1
    assert (p.mult - 1) * gt.L <= p.limit
    # the trigger stride is at most a few hundred above the smallest crossing stride
    assert 0 <= gt.L - p.pair()[0] < 256


@pytest.mark.parametrize("p", STRIDED, ids=lambda p: p.name)
def test_simulated_view_is_the_intended_operand(p):
    for mode in ("trigger", "control", "same"):
        g = LT.geometry(p, mode)
        assert np.array_equal(LS.simulate(g), np.asarray(g.view.values, np.float64)), (p.name, mode)
        rel, _ = LS._rel_offsets(g.view.shape, g.view.strides)
        assert g.offset >= 0 and g.offset + rel.max() < g.nelem
        for off, v in g.entries:
            assert 0 <= off and off + len(v) <= g.nelem


@pytest.mark.parametrize("p", [p for p in STRIDED if p.landing], ids=lambda p: p.name)
def test_uint_landing_is_in_the_buffer_and_off_the_view(p):
    assert p.limit == U32                       # a uint wrap reads inside the buffer
    g = LT.geometry(p, "trigger")
    rel, row = LS._rel_offsets(g.view.shape, g.view.strides)
    wraps = row > p.limit
    exact = sorted((g.offset + rel[wraps]).tolist())
    assert g.landing == [e - LS.TWO32 for e in exact]
    assert all(0 <= x < g.nelem for x in g.landing)
    assert not set(g.landing) & set((g.offset + rel).tolist())
    vals = np.asarray(g.view.values, np.float64).reshape(-1)[wraps]
    assert (vals != 0).any()                    # flip: the landing area holds 0 where 1 is right
    written = {off + i for off, v in g.entries for i in range(len(v))}
    assert not set(g.landing) & written
    gs = LT.geometry(p, "same")
    same = {off + i: x for off, v in gs.entries for i, x in enumerate(v)}
    assert [same[x] for x in gs.landing] == vals[np.argsort(rel[wraps])].tolist()
    assert not LT.geometry(p, "control").landing


def test_landing_bump_moves_the_wrapped_row_past_the_first_row():
    # 32 * (2^32 / 32) wraps to exactly 0 (key 0 of the view itself): the stride is bumped by one
    g = LT.geometry(LT.PROBE_BY_NAME["sdpa_vec_mask_kv_step"], "trigger")
    assert g.L == LS.stride_pair(32, 1, U32)[0] + 1 == 134217729 and g.landing == [32]
    # kL 1024: the wrapped query row must land past the 1024 elements of row 0
    g = LT.geometry(LT.PROBE_BY_NAME["sdpa_vec2pass_mask_q"], "trigger")
    assert 7 * g.L - LS.TWO32 >= 1024 and 7 * (g.L - 1) - LS.TWO32 < 1024
    # no bump needed when the wrapped offset is already off the view
    g = LT.geometry(LT.PROBE_BY_NAME["sdpa_vec_mask_kv"], "trigger")
    assert g.L == LS.stride_pair(31, 1, U32)[0] and g.landing == [31 * g.L - LS.TWO32]


@pytest.mark.parametrize("p", ROWS, ids=lambda p: p.name)
def test_rows_probes_wrap_exactly_the_rows_past_2_32_over_k(p):
    k = LT.K_ROWS
    gt, gc, gs = (LT.geometry(p, m) for m in ("trigger", "control", "same"))
    nt, nc = p.P("N")
    assert gt.L == nt and gc.L == nc == LS.TWO32 // k
    assert gt.extra["wrapped_rows"] == [LS.TWO32 // k, nt - 1]
    assert gt.landing == list(range(nt - LS.TWO32 // k)) and not gc.landing
    # every row of the control stays below the limit: the row index the kernel multiplies
    assert (nc - 1) // p.P("step") * p.P("step") * k <= U32
    # flip: wrapped rows hold other values than the rows they read; same: equal values
    wt, ws = LT.row_values(gt), LT.row_values(gs)
    for r in gt.landing:
        assert wt[r] != wt[r + LS.TWO32 // k] and ws[r] == ws[r + LS.TWO32 // k]
    assert (wt[len(gt.landing):] == ws[len(gt.landing):]).all()
    # exact references: K * w stays an exact float32 integer
    assert k * 7 < 2 ** 24


def test_controls_are_marked_and_labels():
    clean = {p.name for p in LT.PROBES if LT.expect_clean(p)}
    assert {"sdpa_prefill_mask_q", "intmm_uchar_a", "mm_int8_a", "gather_rows", "sum_rows"} <= clean
    for p in LT.PROBES:
        if LT.expect_clean(p):
            assert LT.label(p) == "", p.name          # a CONFIRMED control is a false positive
    assert {p.op for p in LT.select("sdpa")} == {"sdpa"}
    assert [p.name for p in LT.select("int4mm_rows")] == ["int4mm_rows"]
    assert len(LT.select("large-stride")) == len(LT.PROBES)


def test_unlabelled_torch_probes():
    # in-tile prefill probes (separate pointer additions, no wrap) and decode probes stay unlabelled
    for name in ("sdpa_prefill_k", "sdpa_prefill_v", "sdpa_prefill_q", "sdpa_vec_mask_kv", "intmm_mpp_a"):
        assert LT.label(LT.PROBE_BY_NAME[name]) == "", name


def test_driver_accepts_torch_for_the_large_stride_oracle(monkeypatch, tmp_path):
    from airlean.fuzz import driver
    seen = {}

    def fake_family(python, pattern="", **kw):
        seen["pattern"] = pattern
        return [{"probe": "int4mm_rows", "op": "qmm", "tier": "CONFIRMED", "known": "", "version": "2.15.0",
                 "reason": "r", "wrong": 8, "stride_trigger": 65544, "stride_control": 65536}]

    monkeypatch.setattr(LT, "run_family", fake_family)
    path, status = driver.run_large_stride("torch", ops="int4mm_rows", out=str(tmp_path), python="py")
    assert not status.tool_failures
    assert seen["pattern"] == "int4mm_rows"
    assert "torch 2.15.0" in Path(path).read_text()
    assert (tmp_path / "findings_torch_largestride.jsonl").read_text().count("int4mm_rows") == 1
    with pytest.raises(SystemExit):
        driver.run_large_stride("jax", out=str(tmp_path))


def test_check_probe_tiering_for_torch(monkeypatch):
    p = LT.PROBE_BY_NAME["int4mm_rows"]
    runs, seen = {}, []

    def fake(python, name, mode, **kw):
        seen.append(kw.get("module"))
        q = LT.PROBE_BY_NAME[name]
        return dict(runs[mode], mode=mode, L=1, version="2.15.0", limit=q.limit,
                    max_row_offset=LT.geometry(q, mode).max_row_offset)
    monkeypatch.setattr(LS, "run_isolated", fake)
    bad = {"gpu_ok": False, "cpu_ok": None, "copy_ok": True, "wrong_positions": [[0, 65536]]}
    runs.update(trigger=bad, control={"gpu_ok": True}, same={"gpu_ok": True})
    f = LT.check_probe(p, "py")
    assert f["tier"] == "CONFIRMED" and f["lib"] == "torch" and len(f["runs"]) == 4
    assert set(seen) == {LT.MODULE}
    assert f["stride_trigger"] == 65544 and f["stride_control"] == 65536
    runs["same"] = {"gpu_ok": False}
    assert LT.check_probe(p, "py")["tier"] == "SUSPECT"
    # a control probe that confirms is flagged as a false-positive candidate
    c = LT.PROBE_BY_NAME["gather_rows"]
    runs.update(trigger=dict(bad), control={"gpu_ok": True})
    f = LT.check_probe(c, "py")
    assert f["tier"] == "CONFIRMED" and f["fp_candidate"] is True
    runs.update(trigger={"gpu_ok": True})
    f = LT.check_probe(c, "py")
    assert f["tier"] == "pass" and f["fp_candidate"] is False
