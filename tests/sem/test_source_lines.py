"""Findings in code compiled from recorded source carry its source line:
the same compile with -gline-tables-only maps AIR lines to lines of the source text, and the
kernel's Python file when a Python kernel API made it from text found there verbatim."""
from pathlib import Path

import pytest
from test_sem_extent import MLX0325, SRC, TORCH215, _gather, _record

from airlean.record.reader import _origin

PASTED = '#line 40 "pasted.h"\n'                # a JIT source names what it pastes in
LINE = 1 + next(i for i, x in enumerate(SRC.read_text().splitlines(), 1) if "out[t] = w[idx[t]];" in x)


def test_origin_needs_one_maker_and_one_place(tmp_path):
    py = tmp_path / "k.py"
    py.write_text('import x\nA = """\nout[t] = 1;\n"""\n')
    made = [{"source": "\nout[t] = 1;\n", "file": str(py)}]
    assert _origin("head\n\nout[t] = 1;\n tail", made) == {
        "file": str(py), "file_line": 2, "source_line": 2, "lines": 3}
    assert _origin("\nout[t] = 1;\n\nout[t] = 1;\n", made) is None          # twice in the source
    assert _origin("\nout[t] = 1;\n", made + [{"source": "1;", "file": str(py)}]) is None
    py.write_text(py.read_text() * 2)
    assert _origin("\nout[t] = 1;\n", made) is None                         # twice in the file
    assert _origin("\nout[t] = 1;\n", [{"source": "\nout[t] = 1;\n", "file": str(tmp_path)}]) is None


@pytest.mark.toolchain
def test_finding_shows_its_source_line(tmp_path):
    from conftest import metal_toolchain
    if not metal_toolchain():
        pytest.skip("Metal compiler not available")
    from airlean.engine.pipeline import analyze_dispatch
    d = _gather([0, 5, 37, 36])
    d.source = PASTED + SRC.read_text()

    def src():
        (f,) = [x for x in analyze_dispatch(d, None).findings if x.kind == "oob-tensor"]
        return f.src
    assert src() == f"line {LINE} of the recorded source"
    py = tmp_path / "k.py"
    py.write_text(f'import x\nSRC = """{d.source}"""\n')
    d.extra["source_origin"] = _origin(d.source, [{"source": d.source, "file": str(py)}])
    assert src() == f"{py}:{LINE + 1}"


MLX_PROGRAM = '''import mlx.core as mx

k = mx.fast.metal_kernel(name="shift", input_names=["inp"], output_names=["out"], source="""
    uint t = thread_position_in_grid.x;
    out[t] = inp[t + 1];
""")
x = mx.arange(4100, dtype=mx.float32)
(y,) = k(inputs=[x], output_shapes=[(4100,)], output_dtypes=[mx.float32],
         grid=(4100, 1, 1), threadgroup=(256, 1, 1))
mx.eval(y)
'''
TORCH_PROGRAM = '''import torch

lib = torch.mps.compile_shader("""
kernel void shift(device float* out [[buffer(0)]], const device float* inp [[buffer(1)]],
                  uint t [[thread_position_in_grid]]) {
  out[t] = inp[t + 1];
}""")
x = torch.arange(4100, device="mps", dtype=torch.float32)
lib.shift(torch.empty_like(x), x)
torch.mps.synchronize()
'''


@pytest.mark.gpu
@pytest.mark.parametrize("program, python, kernel, line", [
    pytest.param(MLX_PROGRAM, MLX0325, "custom_kernel_shift", 5, marks=pytest.mark.corpus(MLX0325), id="mlx"),
    pytest.param(TORCH_PROGRAM, TORCH215, "shift", 6, marks=pytest.mark.corpus(TORCH215), id="torch"),
])
def test_custom_kernel_finding_shows_the_python_line(tmp_path, program, python, kernel, line):
    from airlean.analyze import analyze_dispatches
    from airlean.cli import format_finding
    py = tmp_path / "prog.py"
    py.write_text(program)
    ds = [d for d in _record([str(python), str(py)], tmp_path / "k.jsonl") if d.kernel.startswith(kernel)]
    (f,) = analyze_dispatches(ds, gpu=False, workers=1).findings
    assert f.kind == "oob-tensor" and f.src == f"{py}:{line}"
    assert f"({py}:{line}, AIR line {f.line})" in format_finding(f)


@pytest.mark.toolchain
def test_inlined_library_call_is_placed_at_its_call(tmp_path):
    """A call inlined from metal_stdlib (`log`) has a `distinct !DILocation` as its inlinedAt."""
    from conftest import metal_toolchain
    if not metal_toolchain():
        pytest.skip("Metal compiler not available")
    from airlean.air.compile import compile_metal, source_lines
    src = ("#include <metal_stdlib>\nusing namespace metal;\n"
           "kernel void k(device float* o [[buffer(0)]], uint i [[thread_position_in_grid]]) {\n"
           "    o[i] = log(o[i]);\n}\n")
    plain = compile_metal(text=src, out_dir=tmp_path)
    lines = source_lines(plain, compile_metal(text=src, extra_flags=["-gline-tables-only"], out_dir=tmp_path))
    (call,) = [n for n, x in enumerate(Path(plain).read_text().splitlines(), 1) if "@air.log.f32(" in x
               and "declare" not in x]
    assert lines[call] == 4
