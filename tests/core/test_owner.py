"""Owner label on each finding: who wrote the code a launch ran.
GPU-free: synthetic dispatches, and the CLI with recording and analysis stubbed."""
import json

import pytest
from forged import allow_forged, fault

from airlean import analyze, cli
from airlean.dispatch import DEFINITE, SUSPECT, Dispatch, Finding
from airlean.engine.pipeline import label_owners, owner
from airlean.errors import FINDINGS
from airlean.record.recorder import ProgramStatus

MPS = "/System/Library/Frameworks/MetalPerformanceShaders.framework/Versions/A/Resources/default.metallib"
MLX_JIT = "\n// Copyright 2025 Apple Inc.\n\n// Auto generated source for mlx/backend/metal/kernels/utils.h\n"


@pytest.fixture
def site(tmp_path):
    """A site-packages folder with mlx 0.32.4 installed."""
    sp = tmp_path / "lib" / "site-packages"
    (sp / "mlx" / "lib").mkdir(parents=True)
    (sp / "mlx-0.32.4.dist-info").mkdir()
    return sp


@pytest.mark.parametrize("fields,label", [
    (dict(library_path=MPS), f"Apple framework (library {MPS})"),
    (dict(kernel="custom_kernel_twice_float", source=MLX_JIT + "kernel void k() {}"),
     "your kernel (mx.fast.metal_kernel)"),
    (dict(kernel="generated_kernel", source="kernel void generated_kernel() {}"),
     "generated code (torch.compile)"),
    (dict(kernel="binary_add", source=MLX_JIT + "kernel void binary_add() {}"), "generated code (MLX JIT)"),
    (dict(source="kernel void k() {}"), "runtime-compiled source"),
    (dict(library_path="/tmp/run/libs/0a48903b7da895f1411cb32d.metallib"),
     "library loaded from memory (owner not recorded)"),
    (dict(library_path="/opt/proj/build/kernels.metallib"),
     "metallib /opt/proj/build/kernels.metallib"),
    (dict(), "unknown"),
])
def test_owner(fields, label):
    assert owner(Dispatch(**{"kernel": "k", **fields})) == label


def test_owner_of_torch_code_loaded_from_memory():
    """PyTorch passes its metallib as data; a launch inside an aten op whose site carries the
    torch version (the reader adds it, airlean/record/reader.py) is PyTorch's, of that version."""
    d = Dispatch(kernel="k", library_path="/tmp/run/libs/0a48903b7da895f1411cb32d.metallib")
    d.extra["python"] = {"at": "m.py:3", "op": "aten.sum.default", "lib": "torch 2.15.0"}
    assert owner(d) == "library torch 2.15.0"
    d.extra["python"] = {"at": "m.py:3", "op": "aten.sum.default"}       # version not recorded
    assert owner(d) == "library loaded from memory (owner not recorded)"


def test_owner_of_a_library_names_its_version(site):
    assert owner(Dispatch(kernel="k", library_path=str(site / "mlx/lib/mlx.metallib"))) == "library mlx 0.32.4"
    (site / "mlx-0.32.5.dist-info").mkdir()     # two versions: the path is all that is known
    p = str(site / "mlx/lib/other.metallib")
    assert owner(Dispatch(kernel="k", library_path=p)) == f"library {p}"


def test_label_by_witness_or_inter_dispatch_seq():
    ds = {d.key(): d for d in [Dispatch(kernel="custom_kernel_a", source="x", pid=7, seq=1),
                               Dispatch(kernel="k", library_path=MPS, pid=7, seq=2)]}
    by_witness = Finding("oob-read", DEFINITE, "custom_kernel_a", "m", witness=(7, 0, 1))
    race = Finding("dispatch-race", SUSPECT, "k", "m", details={"pid": 7, "seq_a": 2, "seq_b": 1})
    unknown = Finding("gpu-error", SUSPECT, "?", "m")
    label_owners([by_witness, race, unknown], ds)
    assert by_witness.details["owner"] == "your kernel (mx.fast.metal_kernel)"
    assert race.details["owner"].startswith("Apple framework")
    assert "owner" not in unknown.details


def test_label_in_text_and_json(monkeypatch, tmp_path, capsys):
    d = Dispatch(kernel="custom_kernel_twice", source="x")
    f = fault("oob-write", DEFINITE, d.kernel, "m", witness=d.key())
    monkeypatch.setattr(cli, "_record", lambda c, out, a, snapshot=True: ([d], ProgramStatus(0)))
    monkeypatch.setattr(analyze, "analyze_dispatches", lambda ds, **kw: analyze.Analysis(
        findings=[f], coverage=analyze.Coverage(launches=1, full=1)))
    allow_forged(monkeypatch)
    js = tmp_path / "f.json"
    argv = ["check", "--out", str(tmp_path / "r.jsonl"), "--no-hazard", "--no-gpu", "--json", str(js),
            "--report", str(tmp_path / "r.md"), "-c", "pass"]
    assert cli.main(argv) == FINDINGS
    from airlean.report.output import finding_fingerprint
    line = (f"[DEFINITE] oob-write in custom_kernel_twice [your kernel (mx.fast.metal_kernel)] thread (1, 0, 0) "
            f"of threadgroup (0, 0, 0): m [seq 0, id {finding_fingerprint(f)}]")
    assert line in capsys.readouterr().out.splitlines()
    assert cli.md(line) in (tmp_path / "r.md").read_text()
    assert json.loads(js.read_text())["findings"][0]["details"]["owner"] == "your kernel (mx.fast.metal_kernel)"


@pytest.mark.parametrize("loader,label", [
    ("torch/lib/libtorch_cpu.dylib", "library torch 2.15.0"),
    ("objc/_objc.cpython-312-darwin.so", "library loaded from memory (owner not recorded)"),
    (None, "library loaded from memory (owner not recorded)"),
])
def test_owner_of_a_library_loaded_from_memory_is_its_loader(site, loader, label):
    """PyTorch passes its metallib as data (newLibraryWithData:) from libtorch: the recorder
    names the image that called it (`loader_image`), and an image a Python package installed
    gives the package and its version. A bridge such as PyObjC has no package of that name."""
    (site / "torch-2.15.0.dist-info").mkdir()
    extra = {"loader_image": str(site / loader)} if loader else {}
    d = Dispatch(kernel="k", library_path="/tmp/run/libs/0a48903b7da895f1411cb32d.metallib", extra=extra)
    assert owner(d) == label
