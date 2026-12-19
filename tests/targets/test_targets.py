"""Target drivers (airlean/targets: driver, ggml, inductor, mlx_jit) without a GPU: the
helpers that map recorded dispatches to cases and pick launches to analyse, and the case lists."""
from __future__ import annotations

import pytest

from airlean.dispatch import BytesBinding, Dispatch
from airlean.targets import driver, ggml, inductor, mlx_jit


def _d(kernel, source=None, seq=0, pid=1, epoch=0, grid=(1, 1, 1), fc=None, arg=b""):
    return Dispatch(kernel=kernel, source=source, seq=seq, pid=pid, epoch=epoch, grid=grid,
                    function_constants=fc or {}, bytes_args=[BytesBinding(0, arg)] if arg else [])


def test_uniquify_renames_only_same_name_different_source():
    a = _d("generated_kernel_0", "kernel void generated_kernel_0(device float* generated_kernel_00) {}")
    b = _d("generated_kernel_0", "kernel void generated_kernel_0() { /* other graph */ }")
    c = _d("generated_kernel_0", a.source)
    same = _d("k1", "kernel void k1() {}")
    same2 = _d("k1", "kernel void k1() {}")
    pre = _d("generated_kernel_0")                # precompiled: no source, never renamed
    assert driver.uniquify_kernel_names([a, b, c, same, same2, pre]) == 3
    assert a.kernel == c.kernel != b.kernel and a.kernel.startswith("generated_kernel_0__")
    assert f"kernel void {a.kernel}(device float* generated_kernel_00)" in a.source   # whole identifier only
    assert same.kernel == same2.kernel == "k1" and pre.kernel == "generated_kernel_0"


def test_case_of_seq_uses_the_last_mark_of_the_same_process_image():
    f = driver.case_of_seq({"case_a": (1, 0, 0), "case_b": (1, 0, 5), "child": (2, 0, 3)})
    assert [f((1, 0, s)) for s in (0, 4, 5, 9)] == ["case_a", "case_a", "case_b", "case_b"]
    assert f((2, 0, 2)) == "?" and f((2, 0, 3)) == "child" and f((1, 1, 7)) == "?"


def test_select_per_kernel_spreads_over_distinct_launches():
    ds = [_d("k", seq=i, grid=(i, 1, 1)) for i in range(10)] + [_d("k", seq=10, grid=(0, 1, 1))]
    ds += [_d("k", seq=20 + i, fc={"0": {"value": 1}}, arg=bytes([i])) for i in range(2)]
    assert ggml.select_per_kernel(ds, 0) is ds
    sel = ggml.select_per_kernel(ds, 3)
    # 10 distinct signatures of k (the duplicate grid is dropped): evenly spaced picks; both of the
    # function-constant variant; recording order
    assert [d.seq for d in sel] == [0, 4, 9, 20, 21]


def test_tbo_failures():
    out = ("  MUL_MAT(type_a=f16,...): \x1b[1;31mFAIL\x1b[0m\n  ADD(...): OK\n"
           "  SUM(...): NMSE = 0.5 > 1e-07\n  1234/1234 tests passed\n")
    assert ggml.tbo_failures(out) == ["MUL_MAT(type_a=f16,...): FAIL", "SUM(...): NMSE = 0.5 > 1e-07"]


@pytest.mark.parametrize("mod", [inductor, mlx_jit])
def test_case_lists_are_unique_and_chunkable(mod, capsys):
    ids = [cid for cid, _ in mod.cases()]
    assert len(ids) == len(set(ids)) > 1000
    assert mod.main(["--list", "--chunk", "1", "--nchunks", "3"]) == 0
    assert capsys.readouterr().out.split() == ids[1::3]
    with pytest.raises(SystemExit) as e:          # a typo in --only must not give an empty run
        mod.main(["--list", "--only", "no-such-case"])
    assert e.value.code == 2


def test_inductor_op_names_match_the_registries():
    torch = pytest.importorskip("torch")
    for reg, names in ((inductor._red_ops, inductor._red_ops_names), (inductor._pw_ops, inductor._pw_ops_names),
                       (inductor._int_ops, inductor._int_ops_names), (inductor._idx_ops, inductor._idx_ops_names)):
        assert list(reg(torch)) == names()


def test_inductor_judge_keeps_eager_also_bad_of_any_output():
    torch = pytest.importorskip("torch")
    good, bad = torch.zeros(4), torch.ones(4)
    spec = {"kind": "pw", "op": "x", "dtype": "float32", "n": 4}
    r = inductor._judge(torch, spec, (bad, bad), (bad, good), (good, good), [good])
    assert r["status"] == "mismatch" and r["eager_also_bad"] is True


@pytest.mark.parametrize("rows, finding, want", [
    ([{"program_ok": True}, {"program_ok": True}], None, 0),
    ([{"program_ok": True}, {"program_ok": False}], None, 3),                  # a case program crashed
    ([{"program_ok": True}, {"error": "RecorderError: executable not found"}], None, 4),
    ([{"program_ok": False}, {"error": "x"}], "confirmed", 1),
])
def test_driver_exit_status(monkeypatch, tmp_path, rows, finding, want):
    """Decision D1: 1 with a CONFIRMED/DEFINITE finding, 4 when a chunk could not be recorded or
    analysed, 3 when a recorded program failed, else 0."""
    import json
    monkeypatch.setattr(driver, "OUT", tmp_path)
    monkeypatch.setattr(driver, "record_chunk", lambda module, python, root, i, *a: {"chunk": i, **rows[i]})

    def analyze(root, i, *a):
        if finding and i == 0:
            (root / "findings").mkdir(exist_ok=True)
            (root / "findings" / "chunk0.jsonl").write_text(json.dumps({"tier": finding}) + "\n")
        return {"chunk": i}
    monkeypatch.setattr(driver, "analyze_chunk", analyze)
    assert driver.main(["inductor", "--chunks", "2", "--parallel", "1"]) == want


def test_driver_select_must_name_chunks(monkeypatch, tmp_path):
    monkeypatch.setattr(driver, "OUT", tmp_path)
    for bad in ("x", "8"):
        with pytest.raises(SystemExit) as e:
            driver.main(["inductor", "--chunks", "8", "--select", bad, "--no-record", "--no-analyze"])
        assert e.value.code == 2


def test_driver_reports_an_analysis_that_raised_as_a_tool_failure(monkeypatch, tmp_path):
    monkeypatch.setattr(driver, "OUT", tmp_path)
    monkeypatch.setattr(driver, "record_chunk", lambda module, python, root, i, *a: {"chunk": i, "program_ok": True})

    def boom(*a):
        raise RuntimeError("worker pool died")
    monkeypatch.setattr(driver, "analyze_chunk", boom)
    assert driver.main(["inductor", "--chunks", "1"]) == 4


def test_ggml_target_missing_binary_is_a_tool_failure(monkeypatch, tmp_path, capsys):
    monkeypatch.setattr(ggml, "OUT", tmp_path)
    assert ggml.main(["--bin", str(tmp_path / "nowhere"), "--runs", "tbo_sort", "--no-analyze"]) == 4
    assert "executable not found" in capsys.readouterr().out
