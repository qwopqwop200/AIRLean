"""The Python line of each launch: the pyhook's `airlean:at` marks name
the line (and for PyTorch the aten op and module, for MLX the evaluating call); the reader gives
them to the dispatches; findings carry them in the report and the JSON."""
import json
import sys
from pathlib import Path

import pytest

from airlean.dispatch import DEFINITE, Dispatch, Finding
from airlean.record.reader import attach_python_sites, python_site, read_dispatches


def _ds(n, pid=7):
    return [Dispatch(kernel=f"k{i}", seq=i, pid=pid) for i in range(n)]


def test_sites_attach_to_their_range_only():
    ds = _ds(6)
    a, b = {"at": "a.py:1", "op": "aten.log.default"}, {"at": "b.py:2", "via": "mx.eval"}
    attach_python_sites(ds, {(7, 0): [(1, 3, a), (4, 5, b)], (8, 0): [(0, 6, a)]})
    assert [d.extra.get("python") for d in ds] == [None, a, a, None, b, None]


def test_overlapping_ranges_label_nothing():
    """Two threads launching at once: a dispatch inside two ranges gets no line, and neither
    does the rest of either range."""
    ds = _ds(8)
    a, b, c = ({"at": f"{x}.py:1"} for x in "abc")
    attach_python_sites(ds, {(7, 0): [(0, 4, a), (2, 6, b), (6, 8, c)]})
    assert [d.extra.get("python") for d in ds] == [None] * 6 + [c, c]


def test_site_text():
    assert python_site({"at": "m.py:3", "op": "aten.relu.default", "module": "Net.act"}) == \
        "m.py:3 (aten.relu.default in Net.act)"
    assert python_site({"at": "m.py:3", "via": "mx.eval"}) == "evaluated at m.py:3 (mx.eval)"
    assert python_site({"at": "<string>:1"}) == "<string>:1"
    assert python_site(None) == ""


def test_reader_reads_the_marks(tmp_path):
    p = tmp_path / "r.jsonl"
    p.write_text("".join(d.to_json() + "\n" for d in _ds(3)))
    at = {"lo": 1, "hi": 3, "at": "m.py:9", "op": "aten.mm.default"}
    meta = [{"phase": "start", "pid": 7},
            {"phase": "mark", "pid": 7, "seq": 3, "label": "airlean:at " + json.dumps(at)},
            {"phase": "mark", "pid": 7, "seq": 3, "label": "airlean:at {not json"},
            *({"phase": "mark", "pid": 7, "seq": 3, "label": m + "[" * 30000 + "]" * 30000}  # too deep
              for m in ("airlean:at ", "airlean:args ", "airlean:kernel "))]
    Path(f"{p}.meta.jsonl").write_text("".join(json.dumps(m) + "\n" for m in meta))
    site = {"at": "m.py:9", "op": "aten.mm.default"}
    assert [d.extra.get("python") for d in read_dispatches(p)] == [None, site, site]


def test_reader_gives_aten_sites_the_torch_version(tmp_path):
    """The torch hook marks `airlean:lib {"torch": VERSION}` once; only sites of aten ops (PyTorch's
    own kernels) get it, not a compile_shader call (code PyTorch did not write)."""
    p = tmp_path / "r.jsonl"
    p.write_text("".join(d.to_json() + "\n" for d in _ds(4)))
    sites = [{"lo": 1, "hi": 2, "at": "m.py:9", "op": "aten.mm.default"},
             {"lo": 2, "hi": 3, "at": "m.py:10", "op": "compile_shader"}]
    meta = [{"phase": "start", "pid": 7},
            {"phase": "mark", "pid": 7, "seq": 0, "label": 'airlean:lib {"torch": "2.15.0"}'},
            *({"phase": "mark", "pid": 7, "seq": 3, "label": "airlean:at " + json.dumps(s)} for s in sites)]
    Path(f"{p}.meta.jsonl").write_text("".join(json.dumps(m) + "\n" for m in meta))
    got = [d.extra.get("python") for d in read_dispatches(p)]
    assert got[1] == {"at": "m.py:9", "op": "aten.mm.default", "lib": "torch 2.15.0"}
    assert got[2] == {"at": "m.py:10", "op": "compile_shader"}


def test_coverage_notes_the_torch_dispatch_mode(tmp_path):
    """A process whose torch hook ran PyTorch under its dispatch mode (`"mode": true` in the
    `airlean:lib` mark) gets a recorder note: the mode changes a few PyTorch results."""
    from airlean.record.reader import meta_images, recorder_counts, recorder_notes
    p = tmp_path / "r.jsonl"
    p.write_text("")
    meta = [{"phase": "start", "pid": 7}, {"phase": "start", "pid": 8}, {"phase": "start", "pid": 9},
            {"phase": "mark", "pid": 7, "seq": 0, "label": 'airlean:lib {"torch": "2.15.0", "mode": true}'},
            {"phase": "mark", "pid": 8, "seq": 0, "label": 'airlean:lib {"torch": "2.15.0", "mode": false}'}]
    Path(f"{p}.meta.jsonl").write_text("".join(json.dumps(m) + "\n" for m in meta))
    imgs = meta_images(p)
    assert [imgs[(pid, 0)]["torch_mode"] for pid in (7, 8, 9)] == [True, False, False]
    notes = recorder_notes(imgs, recorder_counts([], imgs))
    assert [n for n in notes if "dispatch mode" in n] == [
        "1 process(es) ran PyTorch under the recorder's dispatch mode (tensor extents, Python lines), "
        "which changes a few PyTorch results (docs/usage.md); --no-torch-mode records without it"]


def test_findings_carry_the_line_in_report_and_json():
    from airlean.cli import format_group
    from airlean.engine.pipeline import label_owners
    d = Dispatch(kernel="k", seq=4, pid=7)
    d.extra["python"] = {"at": "net.py:12", "op": "aten.native_group_norm.default", "module": "Net.gn"}
    f = Finding("oob-read", DEFINITE, "k", "m", line=3, witness=d.key())
    label_owners([f], {d.key(): d})
    assert f.to_dict()["details"]["python"]["module"] == "Net.gn"
    assert "  python: net.py:12 (aten.native_group_norm.default in Net.gn)" in format_group([f])


TORCH_PROGRAM = """import torch
net = torch.nn.Sequential(torch.nn.Linear(4, 4), torch.nn.ReLU())
x = torch.ones(2, 4, device="mps")
y = net.to("mps")(x)
torch.mps.synchronize()
"""
MLX_PROGRAM = """import mlx.core as mx
a = mx.ones((4,)) + 1
mx.eval(a)
print((a * 2).sum().item())
"""


@pytest.mark.gpu
@pytest.mark.parametrize("lib, program", [("torch", TORCH_PROGRAM), ("mlx", MLX_PROGRAM)])
def test_recorded_lines(tmp_path, lib, program):
    pytest.importorskip(lib)
    from airlean.record.recorder import record
    py = tmp_path / "prog.py"
    py.write_text(program)
    record([sys.executable, str(py)], tmp_path / "r.jsonl")
    sites = {python_site(d.extra.get("python")).replace(f"{py}:", "L") for d in read_dispatches(tmp_path / "r.jsonl")}
    if lib == "torch":
        assert any(s.startswith("L4 (aten.") and s.endswith(" in Sequential.0)") for s in sites), sites
        assert "L4 (aten.relu.default in Sequential.1)" in sites
        import torch

        from airlean.engine.pipeline import owner
        aten = [d for d in read_dispatches(tmp_path / "r.jsonl")
                if str((d.extra.get("python") or {}).get("op")).startswith("aten.")]
        assert aten and {d.extra["python"]["lib"] for d in aten} == {f"torch {torch.__version__}"}
        assert all(owner(d) == f"library torch {torch.__version__}" for d in aten
                   if not owner(d).startswith("Apple framework"))
    else:
        assert sites == {"evaluated at L3 (mx.eval)", "evaluated at L4 (item)"}
