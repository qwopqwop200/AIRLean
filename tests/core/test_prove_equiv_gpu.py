"""Unit tests for `--gpu` counterexample replay of `airlean prove --equiv` (`equiv-mismatch`)."""

from __future__ import annotations

from pathlib import Path

from airlean.checks import prove
from airlean.gpu.runner import GpuResult


def _setup_pair(tmp_path: Path) -> tuple[Path, Path, Path]:
    src1 = tmp_path / "k1.metal"
    src2 = tmp_path / "k2.metal"
    spec = tmp_path / "k.spec"
    src1.write_text("kernel void add_k(device uint* a [[buffer(0)]], device uint* out [[buffer(1)]]) {}\n")
    src2.write_text("kernel void add_k_v2(device uint* a [[buffer(0)]], device uint* out [[buffer(1)]]) {}\n")
    spec.write_text(
        "kernel add_k\n"
        "grid 4\n"
        "threadgroup 4\n"
        "buffer 0 a u32[4]\n"
        "buffer 1 out u32[4]\n"
    )
    return src1, src2, spec


def _equiv_result(*, out1_hex: str = "01000000020000000300000004000000",
                  out2_hex: str = "01000000020000000300000005000000",
                  diff_buffers: list[str] | None = None,
                  kernel2: str | None = None) -> dict:
    in_a = "01000000020000000300000004000000"
    in_out = "00000000000000000000000000000000"
    res: dict = {
        "status": "refuted",
        "kernel": "add_k",
        "equiv": True,
        "counterexample": {
            "kind": "equiv-mismatch",
            "origin": "solver",
            "diff_buffers": ["out"] if diff_buffers is None else diff_buffers,
            "inputs": {
                "a": {"slot": 0, "type": "u32", "hex": in_a},
                "out": {"slot": 1, "type": "u32", "hex": in_out},
            },
            "outputs1": {
                "a": {"slot": 0, "type": "u32", "hex": in_a},
                "out": {"slot": 1, "type": "u32", "hex": out1_hex},
            },
            "outputs2": {
                "a": {"slot": 0, "type": "u32", "hex": in_a},
                "out": {"slot": 1, "type": "u32", "hex": out2_hex},
            },
        },
    }
    if kernel2 is not None:
        res["kernel2"] = kernel2
    return res


def test_equiv_gpu_replay_confirmed(monkeypatch, tmp_path):
    monkeypatch.delenv("AIRLEAN_NO_GPU", raising=False)
    src1, src2, spec = _setup_pair(tmp_path)
    res = _equiv_result()
    cex = res["counterexample"]
    in_a = bytes.fromhex(cex["inputs"]["a"]["hex"])
    out1 = bytes.fromhex(cex["outputs1"]["out"]["hex"])
    out2 = bytes.fromhex(cex["outputs2"]["out"]["hex"])

    seen = []

    def fake_run_on_gpu(d):
        seen.append(d)
        if len(seen) == 1:
            return GpuResult(status="ok", buffers_out={0: in_a, 1: out1})
        return GpuResult(status="ok", buffers_out={0: in_a, 1: out2})

    monkeypatch.setattr("airlean.gpu.runner.run_on_gpu", fake_run_on_gpu)
    got = prove.gpu_replay(src1, spec, res, equiv=src2)
    assert got == "confirmed"
    assert len(seen) == 2
    assert seen[0].kernel == "add_k"
    assert seen[1].kernel == "add_k"
    assert seen[0].source == src1.read_text()
    assert seen[1].source == src2.read_text()
    assert [b.index for b in seen[0].buffers] == [0, 1]
    assert [b.data for b in seen[0].buffers] == [in_a, bytes.fromhex(cex["inputs"]["out"]["hex"])]
    assert [b.data for b in seen[1].buffers] == [in_a, bytes.fromhex(cex["inputs"]["out"]["hex"])]


def test_equiv_gpu_replay_kernel2_semantics_mismatch(monkeypatch, tmp_path):
    monkeypatch.delenv("AIRLEAN_NO_GPU", raising=False)
    src1, src2, spec = _setup_pair(tmp_path)
    res = _equiv_result()
    cex = res["counterexample"]
    in_a = bytes.fromhex(cex["inputs"]["a"]["hex"])
    out1 = bytes.fromhex(cex["outputs1"]["out"]["hex"])
    wrong_out2 = bytes.fromhex("ff000000020000000300000005000000")

    calls = 0

    def fake_run_on_gpu(d):
        nonlocal calls
        calls += 1
        if calls == 1:
            return GpuResult(status="ok", buffers_out={0: in_a, 1: out1})
        return GpuResult(status="ok", buffers_out={0: in_a, 1: wrong_out2})

    monkeypatch.setattr("airlean.gpu.runner.run_on_gpu", fake_run_on_gpu)
    got = prove.gpu_replay(src1, spec, res, equiv=src2)
    assert got.startswith("differs: ")
    assert "kernel2 buffer(1)" in got
    assert "kernel1" not in got


def test_equiv_gpu_replay_fails_closed_when_gpu_outputs_do_not_diverge(monkeypatch, tmp_path):
    monkeypatch.delenv("AIRLEAN_NO_GPU", raising=False)
    src1, src2, spec = _setup_pair(tmp_path)
    same_hex = "01000000020000000300000004000000"
    res = _equiv_result(out1_hex=same_hex, out2_hex=same_hex, diff_buffers=["out"])
    in_a = bytes.fromhex(res["counterexample"]["inputs"]["a"]["hex"])
    same = bytes.fromhex(same_hex)

    monkeypatch.setattr(
        "airlean.gpu.runner.run_on_gpu",
        lambda d: GpuResult(status="ok", buffers_out={0: in_a, 1: same}),
    )
    got = prove.gpu_replay(src1, spec, res, equiv=src2)
    assert got != "confirmed"
    assert got.startswith("differs: ")
    assert "out" in got


def test_equiv_gpu_replay_missing_equiv_or_non_metal(monkeypatch, tmp_path):
    monkeypatch.delenv("AIRLEAN_NO_GPU", raising=False)
    src1, src2, spec = _setup_pair(tmp_path)
    ll1 = tmp_path / "k1.ll"
    ll2 = tmp_path / "k2.ll"
    ll1.write_text("; dummy ir\n")
    ll2.write_text("; dummy ir\n")
    res = _equiv_result()

    # Missing equiv
    got_missing = prove.gpu_replay(src1, spec, res)
    assert got_missing.startswith("not applicable: ")

    # Non-.metal first source
    got_ll1 = prove.gpu_replay(ll1, spec, res, equiv=src2)
    assert got_ll1.startswith("not applicable: ")

    # Non-.metal second source
    got_ll2 = prove.gpu_replay(src1, spec, res, equiv=ll2)
    assert got_ll2.startswith("not applicable: ")


def test_equiv_gpu_replay_respects_no_gpu_env(monkeypatch, tmp_path):
    monkeypatch.setenv("AIRLEAN_NO_GPU", "1")
    src1, src2, spec = _setup_pair(tmp_path)
    res = _equiv_result()
    assert prove.gpu_replay(src1, spec, res, equiv=src2) == "not run: AIRLEAN_NO_GPU is set"


def test_equiv_gpu_replay_kernel2_override(monkeypatch, tmp_path):
    monkeypatch.delenv("AIRLEAN_NO_GPU", raising=False)
    src1, src2, spec = _setup_pair(tmp_path)
    res = _equiv_result()
    cex = res["counterexample"]
    in_a = bytes.fromhex(cex["inputs"]["a"]["hex"])
    out1 = bytes.fromhex(cex["outputs1"]["out"]["hex"])
    out2 = bytes.fromhex(cex["outputs2"]["out"]["hex"])

    kernels = []

    def fake_run_on_gpu(d):
        kernels.append(d.kernel)
        return GpuResult(status="ok", buffers_out={0: in_a, 1: out1 if len(kernels) == 1 else out2})

    monkeypatch.setattr("airlean.gpu.runner.run_on_gpu", fake_run_on_gpu)
    got = prove.gpu_replay(src1, spec, res, equiv=src2, kernel2="add_k_v2")
    assert got == "confirmed"
    assert kernels == ["add_k", "add_k_v2"]


def test_equiv_gpu_replay_reports_gpu_failure_status(monkeypatch, tmp_path):
    monkeypatch.delenv("AIRLEAN_NO_GPU", raising=False)
    src1, src2, spec = _setup_pair(tmp_path)
    res = _equiv_result()

    monkeypatch.setattr("airlean.gpu.runner.run_on_gpu", lambda d: GpuResult(status="timeout"))
    assert prove.gpu_replay(src1, spec, res, equiv=src2) == "not run: kernel1=timeout"

    calls = 0

    def fail_second(d):
        nonlocal calls
        calls += 1
        return GpuResult(status="ok") if calls == 1 else GpuResult(status="error")

    monkeypatch.setattr("airlean.gpu.runner.run_on_gpu", fail_second)
    assert prove.gpu_replay(src1, spec, res, equiv=src2) == "not run: kernel2=error"


def test_cli_main_forwards_equiv_and_kernel2_to_gpu_replay(monkeypatch, tmp_path, capsys):
    from airlean import cli

    src1, src2, spec = _setup_pair(tmp_path)
    res = _equiv_result(kernel2="add_k_v2")

    monkeypatch.setattr(prove, "prove", lambda *a, **kw: dict(res))
    captured: dict = {}

    def fake_gpu_replay(source, spec_arg, result, **kw):
        captured["source"] = source
        captured["spec"] = spec_arg
        captured["result"] = result
        captured.update(kw)
        return "confirmed"

    monkeypatch.setattr(prove, "gpu_replay", fake_gpu_replay)
    rc = cli.main(["prove", str(src1), str(spec), "--equiv", str(src2), "--kernel2", "add_k_v2", "--gpu"])
    assert rc == 1
    assert captured["equiv"] == str(src2)
    assert captured["kernel2"] == "add_k_v2"
    assert "gpu: confirmed" in capsys.readouterr().out


def test_spec_builder_prove_equiv_gpu_forwards_args(monkeypatch, tmp_path):
    src1, src2, _ = _setup_pair(tmp_path)
    res = _equiv_result(kernel2="add_k_v2")

    monkeypatch.setattr(prove, "prove_equiv", lambda *a, **kw: dict(res))
    captured: dict = {}

    def fake_gpu_replay(source, spec_arg, result, **kw):
        captured["source"] = source
        captured["spec_exists"] = Path(spec_arg).is_file()
        captured.update(kw)
        return "confirmed"

    monkeypatch.setattr(prove, "gpu_replay", fake_gpu_replay)
    out = (
        prove.SpecBuilder("add_k")
        .grid(4)
        .threadgroup(4)
        .buf("a", 0, "u32", 4)
        .buf("out", 1, "u32", 4)
        .prove_equiv(src1, src2, kernel2="add_k_v2", gpu=True)
    )
    assert out["gpu"] == "confirmed"
    assert captured["spec_exists"] is True
    assert captured["equiv"] == src2
    assert captured["kernel2"] == "add_k_v2"
