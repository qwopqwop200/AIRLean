"""`airlean kernel` and the framework helpers of airlean.checks.kernel
(docs/custom-kernels.md): a planted out-of-bounds read gives a DEFINITE (and on the GPU a
CONFIRMED) finding and exit 1; its fixed twin gives none and exit 0."""
import importlib.util
import struct

import numpy as np
import pytest

from airlean import cli
from airlean.checks.kernel import buffer_bytes, dims
from airlean.errors import FINDINGS, OK, USAGE, UsageError
from airlean.paths import REPO

K = "tests/kernels/kernel_cmd.metal"
BUGGY = ["kernel", K, "--kernel", "diff", "--grid", "4096", "--threadgroup", "256",
         "--buf", "inp=4096:float32:arange", "--buf", "out=4096:float32"]
FIXED = ["kernel", K, "--kernel", "diff_fixed", "--grid", "4096", "--threadgroup", "256",
         "--buf", "inp=4096:float32:arange", "--buf", "out=4096:float32", "--buf", "n=1:uint32:4096"]
DEFINITE_LINE = (f"[DEFINITE] oob-read in diff [your kernel] ({K}:8, AIR line 11) thread (255, 0, 0) "
                 f"of threadgroup (15, 0, 0): read of 4 bytes at offset 16384 of buffer(0) 'inp'")


def test_buffer_specs(tmp_path):
    assert dims("64x64") == (64, 64, 1) and dims("4,2,3") == (4, 2, 3) and dims("7") == (7, 1, 1)
    assert buffer_bytes("x=4:int32:arange") == ("x", np.arange(4, dtype=np.int32).tobytes())
    assert buffer_bytes("x=2x2:float16:1.5")[1] == np.full(4, 1.5, np.float16).tobytes()
    assert buffer_bytes("x=3:bfloat16:1")[1] == struct.pack("<3H", *[0x3F80] * 3)
    assert buffer_bytes("x=8:uint8:rand") == buffer_bytes("x=8:uint8:rand")
    assert buffer_bytes("0=5:float32")[1] == bytes(20)
    np.save(tmp_path / "a.npy", np.arange(6, dtype=np.int16).reshape(2, 3))
    assert buffer_bytes(f"x={tmp_path / 'a.npy'}")[1] == np.arange(6, dtype=np.int16).tobytes()
    for bad in ("x", "x=4:float128", "x=:float32", "x=4:int32:pi", "x=0:int32"):
        with pytest.raises(UsageError):
            buffer_bytes(bad)


def test_helper_timeout_lets_check_stop_its_program(tmp_path):
    """The helpers' timeout sends SIGTERM to `airlean check`, which then stops the program it
    records and its workers: SIGKILL of `airlean check` alone left them running."""
    import os
    import subprocess
    import sys

    from airlean.checks.kernel import _run
    mark = tmp_path / "stopped"
    stub = ("import signal, sys, time\n"
            f"signal.signal(signal.SIGTERM, lambda *a: (open({str(mark)!r}, 'w').close(), sys.exit(3)))\n"
            "time.sleep(60)\n")
    with pytest.raises(subprocess.TimeoutExpired):
        _run([sys.executable, "-c", stub], 2, dict(os.environ))
    assert mark.exists()


@pytest.mark.toolchain
def test_planted_oob_and_fixed_twin_without_gpu(monkeypatch, capfd):
    monkeypatch.chdir(REPO)
    assert cli.main([*BUGGY, "--no-gpu"]) == FINDINGS
    assert DEFINITE_LINE in capfd.readouterr().out
    assert cli.main([*FIXED, "--no-gpu"]) == OK
    assert "no findings in 1 of 1 launches" in capfd.readouterr().out


@pytest.mark.toolchain
@pytest.mark.parametrize("args, says", [
    (["--buf", "inp=4096:float32"], "no --buf for out [[buffer(1)]]"),
    (["--buf", "inp=4096:float32", "--buf", "out=4:float32", "--buf", "nope=1:int32"],
     "diff has no buffer argument 'nope' (its buffers: inp [[buffer(0)]], out [[buffer(1)]])"),
])
def test_usage_errors(monkeypatch, capfd, args, says):
    monkeypatch.chdir(REPO)
    assert cli.main(["kernel", K, "--kernel", "diff", "--grid", "4", "--threadgroup", "4", "--no-gpu",
                     *args]) == USAGE
    assert says in capfd.readouterr().err


@pytest.mark.gpu
def test_planted_oob_and_fixed_twin(monkeypatch, capfd):
    monkeypatch.chdir(REPO)
    assert cli.main(BUGGY) == FINDINGS
    out = capfd.readouterr().out
    assert DEFINITE_LINE in out
    assert "[CONFIRMED] oob-read in diff [your kernel]: GPU shader validation: invalid load" in out
    assert cli.main(FIXED) == OK
    assert "no findings in 1 of 1 launches" in capfd.readouterr().out


SOURCE = """
    uint i = thread_position_in_grid.x;
    out[i] = inp[i + 1] - inp[i];
"""


def _kinds(doc):
    return {(f["kind"], f["tier"]) for f in doc["findings"]}


@pytest.mark.gpu
def test_mlx_helper_checks_one_call():
    if importlib.util.find_spec("mlx") is None:
        pytest.skip("mlx is not installed")
    import mlx.core as mx

    from airlean.checks.kernel import metal_kernel
    k = metal_kernel(name="diff", input_names=["inp"], output_names=["out"], source=SOURCE)
    x = mx.arange(4096, dtype=mx.float32)
    call = dict(inputs=[x], grid=(4096, 1, 1), threadgroup=(256, 1, 1), output_dtypes=[mx.float32])
    (y,) = k(**call, output_shapes=[(4096,)])          # runs as mx.fast.metal_kernel's would
    assert y[0].item() == 1.0
    doc = k.check(**call, output_shapes=[(4096,)])
    assert doc["exit_code"] == FINDINGS and ("oob-read", "definite") in _kinds(doc), doc["findings"]
    fixed = metal_kernel(name="diff_fixed", input_names=["inp"], output_names=["out"],
                         source="uint i = thread_position_in_grid.x;\n"
                                "if (i + 1 >= inp_shape[0]) return;\nout[i] = inp[i + 1] - inp[i];")
    doc = fixed.check(**call, output_shapes=[(4095,)])
    assert doc["exit_code"] == OK and doc["findings"] == []


@pytest.mark.gpu
def test_torch_helper_checks_one_call():
    if importlib.util.find_spec("torch") is None:
        pytest.skip("torch is not installed")
    import torch

    from airlean.checks.kernel import compile_shader
    lib = compile_shader((REPO / K).read_text())
    x = torch.arange(4096, dtype=torch.float32, device="mps")
    y = torch.empty(4096, dtype=torch.float32, device="mps")
    doc = lib.check("diff", x, y)
    assert doc["exit_code"] == FINDINGS and ("oob-read", "definite") in _kinds(doc), doc["findings"]
    doc = lib.check("diff_fixed", x, y, 4096)
    assert doc["exit_code"] == OK and doc["findings"] == []


def test_real_project_parsers():
    from airlean.checks.kernel import parse_define, parse_fc, parse_tex, parse_tgmem
    assert parse_define("FOO") == ("FOO", None)
    assert parse_define("STENCIL_RADIUS=2") == ("STENCIL_RADIUS", "2")
    idx, fc = parse_fc("0=bool:true")
    assert idx == "0" and fc["type"] == "bool" and fc["value"] is True
    idx2, fc2 = parse_fc("1=uint32:16")
    assert idx2 == "1" and fc2["type"] == "uint" and fc2["value"] == 16
    assert parse_tgmem("0=1024") == ("0", 1024)
    tex = parse_tex("0=64x32:rgba32float:2d")
    assert tex["index"] == 0 and tex["width"] == 64 and tex["height"] == 32
    assert tex["pixel_format"] == 125 and tex["type"] == 2
    for bad_fn, bad_val in (
        (parse_define, "123BAD=1"),
        (parse_fc, "0=nope:1"),
        (parse_tgmem, "0=0"),
        (parse_tex, "0=64x64:bogusfmt:2d"),
    ):
        with pytest.raises(UsageError):
            bad_fn(bad_val)


@pytest.mark.toolchain
def test_multifile_shader_project_example_and_cli_overrides(monkeypatch, capfd):
    """Multi-file #include example with -I, -D, --std, --math-mode, --fc, --tgmem, and --spec."""
    monkeypatch.chdir(REPO)
    assert cli.main(["kernel", "--spec", "examples/shader_project/launch_bug.json", "--no-gpu"]) == FINDINGS
    out = capfd.readouterr().out
    assert "[DEFINITE] oob-read in stencil_1d" in out
    assert cli.main(["kernel", "--spec", "examples/shader_project/launch_fixed.json", "--no-gpu"]) == OK
    assert "no findings in 1 of 1 launches" in capfd.readouterr().out
    # CLI flag overrides spec value (flip function constant 0 to true on the bug spec -> clean).
    assert cli.main(["kernel", "--spec", "examples/shader_project/launch_bug.json",
                     "--fc", "0=bool:true", "--no-gpu"]) == OK
    capfd.readouterr()


@pytest.mark.toolchain
def test_metallib_and_texture_inputs(tmp_path, monkeypatch, capfd):
    """Prebuilt .metallib input and texture-argument binding through `airlean kernel`."""
    from airlean.checks.kernel import compile_to_metallib
    monkeypatch.chdir(REPO)
    # 1. Prebuilt .metallib from examples/shader_project/stencil.metal
    lib = compile_to_metallib(
        REPO / "examples/shader_project/stencil.metal",
        include_dirs=(REPO / "examples/shader_project/include",),
        defines={"STENCIL_RADIUS": "2"},
    )
    rc = cli.main([
        "kernel", str(lib), "--kernel", "stencil_1d", "--grid", "64", "--threadgroup", "32",
        "--fc", "0=bool:false", "--tgmem", "0=128",
        "--buf", "inp=64:float32:arange", "--buf", "out=64:float32", "--buf", "n=1:uint32:64",
        "--no-gpu",
    ])
    assert rc == FINDINGS
    assert "[DEFINITE] oob-read in stencil_1d" in capfd.readouterr().out

    # 2. Texture argument kernel using texture width query to index buffer out of bounds vs in bounds
    tex_src = tmp_path / "tex_oob.metal"
    tex_src.write_text(
        "#include <metal_stdlib>\n"
        "using namespace metal;\n"
        "kernel void tex_w(texture2d<float, access::read> t [[texture(0)]],\n"
        "                  device uint* out [[buffer(0)]],\n"
        "                  uint gid [[thread_position_in_grid]]) {\n"
        "    uint w = t.get_width();\n"
        "    out[gid + w] = w;\n"
        "}\n"
    )
    rc_tex = cli.main([
        "kernel", str(tex_src), "--kernel", "tex_w", "--grid", "4", "--threadgroup", "4",
        "--tex", "0=16x8:rgba32float:2d", "--buf", "out=4:uint32", "--no-gpu",
    ])
    assert rc_tex == FINDINGS
    assert "[DEFINITE] oob-write in tex_w" in capfd.readouterr().out
    rc_tex_ok = cli.main([
        "kernel", str(tex_src), "--kernel", "tex_w", "--grid", "4", "--threadgroup", "4",
        "--tex", "0=16x8:rgba32float:2d", "--buf", "out=32:uint32", "--no-gpu",
    ])
    assert rc_tex_ok == OK
    capfd.readouterr()


@pytest.mark.toolchain
def test_kernel_watch_prints_only_changed_findings_and_recovers_from_syntax_error(tmp_path):
    """I4: `airlean kernel --watch` prints only added/resolved findings after saves and survives
    mid-edit compile errors."""
    import io

    from airlean import analyze
    from airlean.checks import kernel

    shader = tmp_path / "k.metal"
    buggy = (
        "#include <metal_stdlib>\nusing namespace metal;\n"
        "kernel void k(device const float* inp [[buffer(0)]], device float* out [[buffer(1)]],\n"
        "              uint i [[thread_position_in_grid]]) {\n"
        "    out[i] = inp[i + 1];\n"
        "}\n"
    )
    comment_only = buggy + "// harmless comment\n"
    broken = buggy.replace("inp[i + 1];", "inp[i + 1")
    fixed = buggy.replace("inp[i + 1]", "inp[i]")
    shader.write_text(buggy)

    edits = [comment_only, broken, fixed]
    step = [0]

    def fake_sleep(_interval):
        # Simulate saving the next edit on each watch poll.
        shader.write_text(edits[step[0]])
        step[0] += 1

    bufs = [kernel.buffer_bytes("inp=8:float32:arange"), kernel.buffer_bytes("out=8:float32")]

    def run_once():
        d = kernel.build_dispatch(shader, "k", (8, 1, 1), (8, 1, 1), bufs)
        res = analyze.run_pipeline([d], opts=analyze.Options(gpu=False, hazard=False, workers=1))
        return res.findings, (FINDINGS if res.findings else OK)

    stream = io.StringIO()
    rc = kernel.watch_loop(
        run_once, lambda: kernel.watch_paths(shader),
        interval=0.01, max_runs=4, stream=stream, sleep_fn=fake_sleep,
    )
    out = stream.getvalue()
    assert rc == OK, out
    lines = out.splitlines()
    # Initial run reports the DEFINITE oob-read; comment-only edit prints no change;
    # broken edit prints compile error; fixed edit prints resolved `- [DEFINITE] oob-read`.
    assert any(ln.startswith("[DEFINITE] oob-read in k") for ln in lines), out
    assert "(no change in findings)" in out, out
    assert "watch:" in out and "does not compile" in out, out
    assert any(ln.startswith("- [DEFINITE] oob-read in k") for ln in lines), out
    assert "all findings resolved (clean)" in out, out


def test_shader_library_check_method_exists_and_calls_check_call(monkeypatch):
    """Regression for A4: ShaderLibrary.check() must be defined on ShaderLibrary."""
    from airlean.checks import kernel

    called = {}

    def fake_check_call(spec, arrays, name, timeout):
        called["spec"] = spec
        called["name"] = name
        called["timeout"] = timeout
        return {"findings": [], "exit_code": 0}

    monkeypatch.setattr(kernel, "check_call", fake_check_call)
    lib = kernel.compile_shader("kernel void foo() {}")
    assert hasattr(kernel.ShaderLibrary, "check")
    res = lib.check("foo", 1, timeout=12.0, n=4)
    assert res["exit_code"] == 0
    assert called["name"] == "foo" and called["timeout"] == 12.0
    assert called["spec"]["lib"] == "torch" and called["spec"]["args"] == [1]


def test_watch_finding_key_invariant_to_air_line_shifts():
    """Regression for A4: watch diff keys on stable fingerprint rather than raw AIR line."""
    from airlean.checks import kernel
    from airlean.dispatch import DEFINITE, Finding

    f1 = Finding(kind="oob-read", tier=DEFINITE, kernel="k", message="m", line=12,
                 details={"air_anchor": "load float, float addrspace(1)* %"})
    f2 = Finding(kind="oob-read", tier=DEFINITE, kernel="k", message="m", line=25,
                 details={"air_anchor": "load float, float addrspace(1)* %"})
    added, resolved = kernel.diff_watch_findings([f1], [f2])
    assert added == [] and resolved == []


@pytest.mark.toolchain
def test_cli_kernel_watch_does_not_duplicate_stdout(tmp_path, monkeypatch, capsys):
    """Regression for A4: `airlean kernel --watch` should print findings once via watch_loop."""
    from airlean import cli
    from airlean.checks import kernel

    shader = tmp_path / "k.metal"
    shader.write_text(
        "#include <metal_stdlib>\nusing namespace metal;\n"
        "kernel void k(device const float* inp [[buffer(0)]], device float* out [[buffer(1)]], "
        "uint i [[thread_position_in_grid]]) { out[i] = inp[i + 1]; }\n"
    )
    orig_watch = kernel.watch_loop
    monkeypatch.setattr(
        kernel,
        "watch_loop",
        lambda run_once, get_paths, interval=0.3: orig_watch(run_once, get_paths, interval=0.01, max_runs=1),
    )
    rc = cli.main([
        "kernel", str(shader), "--kernel", "k", "--grid", "8", "--threadgroup", "8",
        "--buf", "inp=8:float32:arange", "--buf", "out=8:float32", "--no-gpu", "--watch",
    ])
    out = capsys.readouterr().out
    assert rc == 1
    assert out.count("[DEFINITE] oob-read in k") == 1, out
