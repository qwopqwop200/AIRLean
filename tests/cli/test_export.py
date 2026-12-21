"""`airlean export` (docs/usage.md "Repro bundles"): a standalone, redacted
bundle of one recorded launch, re-checked after every redaction and minimisation step.

GPU-free: the redaction and minimisation loop with a stand-in for run.py, the buffer layout,
the grid halving, the Apple variant and run.py's dry run. GPU: the golden fixture mlx4740_fft
exported with its buggy AIR gives a bundle whose run.py exits 1 without AIRLean; with the
fixed AIR (the clean twin) it exits 0."""
import gzip
import json
import os
import subprocess
import sys
from pathlib import Path

import pytest

from airlean.dispatch import BufferBinding, Dispatch
from airlean.errors import ToolError, UsageError
from airlean.report import export

FX = Path(__file__).parents[1] / "fixtures" / "regress"
TPT = (256, 1, 1)


def _bundle(grid=(4096, 1, 1), allocs=None) -> export.Bundle:
    allocs = allocs or {"b0": b"\x01" * 64, "b1": b"\x02" * 32, "b2": bytes(16), "b3": b"\x03" * 128}
    d = Dispatch(kernel="k", dispatch_kind="threads", grid=grid, threads_per_threadgroup=TPT)
    bindings = [{"index": int(n[1:]), "buffer": n, "offset": 0, "length": len(a)} for n, a in allocs.items()]
    return export.Bundle(d=d, code={"kind": "source", "file": "kernel.metal", "compile_options": {}},
                         code_file="kernel void k() {}", ll=None, allocs=allocs, bindings=bindings,
                         grid=grid, checks=["validation"],
                         environment={"airlean": "0", "exported_on": {}, "recorded_on": []})


def test_redaction_and_minimisation_keep_exactly_the_symptoms(tmp_path, monkeypatch):
    """The stand-in for run.py sees an OOB read while b0 holds its bytes and the grid has at
    least 4 threadgroups, and a new symptom when b1 is zeros: b0 and b1 stay, b2 (zeros) and
    b3 are left out, and the grid shrinks to 4 threadgroups."""
    calls = []

    def observe(b, out):
        export.write(b, out)
        calls.append((frozenset(b.redacted), b.grid))
        keys = set()
        if any(b.data("b0")) and b.grid[0] >= 4 * 256:
            keys.add(("validation", "oob-read", "device"))
        if not any(b.data("b1")):
            keys.add(("neighbour", "oob-read", ""))
        seen = [{"check": c, "kind": k, "where": w, "detail": "x"} for c, k, w in sorted(keys)]
        return frozenset(keys), seen, []

    monkeypatch.setattr(export, "observe", observe)
    b, out = _bundle(), tmp_path / "bundle"
    log = []
    export._make(b, out, True, log.append)
    assert b.redacted == {"b2", "b3"} and b.grid == (1024, 1, 1)
    assert len(calls) == 1 + 3 + 3          # all inputs; b3, b0, b1 (b2 is zeros); 2048, 1024, 512
    L = json.loads((out / "launch.json").read_text())
    assert L["expect"] == [["validation", "oob-read", "device"]]
    assert L["grid"] == [1024, 1, 1] and L["recorded_grid"] == [4096, 1, 1]
    assert {x["name"]: x["file"] for x in L["buffers"]} == {
        "b0": "buffers/b0.bin", "b1": "buffers/b1.bin", "b2": None, "b3": None}
    assert sorted(p.name for p in (out / "buffers").iterdir()) == ["b0.bin", "b1.bin"]
    assert (out / "run.py").read_text() == export.RUN.read_text()
    assert "run.py --recorded" in (out / "README.md").read_text()
    assert any("grid [1024, 1, 1] (recorded: [4096, 1, 1]" in x for x in log)


def test_without_symptoms_everything_is_left_out(tmp_path, monkeypatch):
    monkeypatch.setattr(export, "observe", lambda b, out: (export.write(b, out), (frozenset(), [], []))[1])
    b = _bundle()
    export._make(b, tmp_path / "b", True, lambda _: None)
    assert b.redacted == {"b0", "b1", "b2", "b3"} and b.grid == (4096, 1, 1)


def test_a_failed_export_leaves_no_folder(tmp_path, monkeypatch):
    rec = tmp_path / "r.jsonl"
    rec.write_text(_bundle().d.to_json() + "\n")
    monkeypatch.setattr(export, "code_of", lambda d, air: ({"kind": "source", "file": "k.metal"}, "", None))
    monkeypatch.setattr(export, "environment", lambda d, rec, apple: {})

    def fail(*_):
        raise ToolError("run.py of the bundle cannot run")
    monkeypatch.setattr(export, "observe", fail)
    with pytest.raises(ToolError):
        export.export(rec, 0, tmp_path / "out")
    assert not (tmp_path / "out").exists()
    with pytest.raises(UsageError, match=r"no launch with seq 5 \(launches: 0 k\)"):
        export.export(rec, 5, tmp_path / "out")
    (tmp_path / "full").mkdir()
    (tmp_path / "full" / "x").write_text("")
    with pytest.raises(UsageError, match="exists and is not empty"):
        export.export(rec, 0, tmp_path / "full")


def test_export_accepts_fingerprint(tmp_path, monkeypatch):
    from airlean import cli
    from airlean.dispatch import DEFINITE, Finding
    from airlean.report.output import finding_fingerprint

    rec = tmp_path / "r.jsonl"
    d = _bundle().d
    d.seq, d.pid = 7, 42
    rec.write_text(d.to_json() + "\n")
    f = Finding("oob-read", DEFINITE, "k", "m", line=12, witness=(42, 0, 7))
    fp = finding_fingerprint(f)
    from airlean import analyze
    monkeypatch.setattr(analyze, "run_pipeline", lambda ds, p, opts: analyze.Analysis(findings=[f]))
    seen = []
    monkeypatch.setattr(export, "export", lambda r, seq, out, **kw: seen.append((seq, kw["pid"])))
    assert cli.main(["export", str(rec), "--fingerprint", fp[:8]]) == 0
    assert seen == [(7, 42)]


def test_halved_grid():
    d = Dispatch(kernel="k", dispatch_kind="threads", grid=(4095, 3, 1), threads_per_threadgroup=TPT)
    assert export.halved(d, (4095, 3, 1), 0) == (2047, 3, 1)       # the last group stays partial
    assert export.halved(d, (256, 3, 1), 0) is None
    assert export.halved(d, (4095, 3, 1), 1) == (4095, 1, 1)
    g = Dispatch(kernel="k", dispatch_kind="threadgroups", grid=(5, 1, 1), threads_per_threadgroup=TPT)
    assert export.halved(g, (5, 1, 1), 0) == (2, 1, 1) and export.halved(g, (1, 1, 1), 0) is None


def test_allocations_keep_shared_buffers_and_bytes_before():
    """Two bindings of one MTLBuffer stay one buffer of the bundle; the bytes before an offset
    (negative strides) are kept."""
    d = Dispatch(kernel="k", buffers=[
        BufferBinding(index=0, length=8, offset=8, buffer_id="x", alloc_length=16, data=b"B" * 8,
                      data_valid=True, data_before=b"A" * 8),
        BufferBinding(index=2, length=12, offset=4, buffer_id="x", alloc_length=16, data=b"A" * 4 + b"B" * 8,
                      data_valid=True),
        BufferBinding(index=1, length=4, buffer_id="y", alloc_length=4, data=b"CCCC", data_valid=True)])
    allocs, bindings = export.allocations(d)
    assert allocs == {"b0": b"A" * 8 + b"B" * 8, "b1": b"CCCC"}
    assert [(x["index"], x["buffer"], x["offset"]) for x in bindings] == [(0, "b0", 8), (1, "b1", 0), (2, "b0", 4)]


def test_apple_code_is_named_never_bundled(tmp_path):
    lib = next(iter(Path("/System/Library/Frameworks/MetalPerformanceShaders.framework").rglob("*.metallib")),
               None)
    if lib is None:
        pytest.skip("no MPS metallib on this system")
    d = Dispatch(kernel="k", library_path=str(lib))
    code, code_file, ll = export.code_of(d, None)
    assert code == {"kind": "system", "path": str(lib)} and code_file is None and ll is None
    b = _bundle()
    b.code, b.code_file = code, None
    b.environment["apple_frameworks"] = {"MetalPerformanceShaders": "1"}
    export.write(b, tmp_path)
    assert not list(tmp_path.glob("kernel.*"))
    assert "## Apple code" in export.readme(b, [], [])
    with pytest.raises(ToolError, match="not a file under /System/"):
        export.code_of(Dispatch(kernel="k", extra={"caller_image": "/System/Library/Frameworks/X"}), None)


def test_run_py_dry_run(tmp_path):
    """The bundle's run.py follows the repro exit contract without AIRLean on its path."""
    export.write(_bundle(), tmp_path)
    r = subprocess.run([sys.executable, "-I", str(tmp_path / "run.py")], capture_output=True, text=True,
                       env={**os.environ, "AIRLEAN_REPRO_DRY": "1"}, timeout=120)
    assert r.returncode == 2 and r.stdout.strip() == "CANNOT RUN: dry run (AIRLEAN_REPRO_DRY=1)"


def _fixture(tmp_path, which: str) -> tuple:
    rec = tmp_path / "fft.jsonl"
    rec.write_bytes(gzip.decompress((FX / "mlx4740_fft.dispatch.jsonl.gz").read_bytes()))
    ll = tmp_path / f"fft_{which}.ll"
    ll.write_bytes(gzip.decompress((FX / f"mlx4740_fft.{which}.ll.gz").read_bytes()))
    return rec, ll


@pytest.mark.toolchain
def test_inexact_inputs_are_refused(tmp_path):
    """mlx4750's fixture dropped the snapshot of buffer 1 and nothing before it can rebuild it."""
    rec = tmp_path / "conv.jsonl"
    rec.write_bytes(gzip.decompress((FX / "mlx4750_conv1d_flip.dispatch.jsonl.gz").read_bytes()))
    ll = tmp_path / "conv.ll"
    ll.write_bytes(gzip.decompress((FX / "mlx4750_conv1d_flip.buggy.ll.gz").read_bytes()))
    seq = json.loads(rec.read_text().splitlines()[0])["seq"]
    with pytest.raises(ToolError, match=r"not known exactly \(buffers \[1\]\)"):
        export.export(rec, seq, tmp_path / "bundle", air=ll)
    assert not (tmp_path / "bundle").exists()


def test_the_interpreter_findings_are_those_lean_replays(tmp_path, monkeypatch):
    """launch.json's interpreter findings are DEFINITE only when airlean-check replays their
    witness, as in `check`: without the replay every one was SUSPECT and the
    list was empty."""
    class Bundled(Exception):
        pass

    def observe(b, out):
        raise Bundled(b)
    monkeypatch.setattr(export, "observe", observe)
    rec, ll = _fixture(tmp_path, "buggy")
    seq = json.loads(rec.read_text().splitlines()[0])["seq"]
    with pytest.raises(Bundled) as got:
        export.export(rec, seq, tmp_path / "bundle", air=ll, log=lambda _: None)
    found = export.interpreter(got.value.args[0])
    assert {f.kind for f in found} == {"oob-read", "oob-write"}
    assert all(f.details["lean"].startswith("verified") for f in found)


@pytest.mark.gpu
@pytest.mark.parametrize("which, code", [("buggy", 1), ("fixed", 0)])
def test_golden_fixture_bundle_runs_without_airlean(tmp_path, which, code):
    rec, ll = _fixture(tmp_path, which)
    seq = json.loads(rec.read_text().splitlines()[0])["seq"]
    out = export.export(rec, seq, tmp_path / "bundle", air=ll, log=lambda _: None)
    r = subprocess.run([sys.executable, "-I", "run.py"], cwd=out, capture_output=True, text=True, timeout=120)
    assert r.returncode == code, r.stdout + r.stderr
    L = json.loads((out / "launch.json").read_text())
    if which == "buggy":
        assert ["validation", "oob-read", "device/constant"] in L["expect"]
        assert {f["kind"] for f in L["interpreter"]} == {"oob-read", "oob-write"}
        assert "REPRODUCED" in r.stdout
    else:
        assert L["expect"] == [] and L["interpreter"] == [] and "NOT REPRODUCED" in r.stdout
    home = os.path.expanduser("~")
    for p in out.rglob("*"):
        if p.is_file() and p.suffix in (".json", ".md", ".py"):
            assert home not in p.read_text() and str(tmp_path) not in p.read_text(), p


def test_a_relative_out_is_made_absolute(tmp_path, monkeypatch):
    """run.py runs with the bundle as its working directory: a relative --out must not be
    resolved twice (bundle/bundle/run.py)."""
    rec = tmp_path / "r.jsonl"
    rec.write_text(_bundle().d.to_json() + "\n")
    monkeypatch.setattr(export, "code_of", lambda d, air: ({"kind": "source", "file": "k.metal"}, "", None))
    monkeypatch.setattr(export, "environment", lambda d, rec, apple: {})
    seen = []

    def observe(b, out):
        seen.append(out)
        raise ToolError("stop")
    monkeypatch.setattr(export, "observe", observe)
    monkeypatch.chdir(tmp_path)
    with pytest.raises(ToolError):
        export.export(rec, 0, "bundle")
    assert seen == [tmp_path / "bundle"] and seen[0].is_absolute()


def test_run_py_infers_a_read_past_the_end_only_for_a_deterministic_kernel(monkeypatch):
    """The neighbour check's oob-read means "the result follows the bytes after the buffers".
    A kernel whose result varies on its own (atomics: no repeat check; or a race the repeat
    check saw) can match that pattern by chance, so it gives no oob-read; a write past the end
    (the bytes there changed) is a fact for any kernel."""
    from airlean.report import bundle_run as R

    def runs(*hashes, pad=()):
        return [{"error": None, "logs": [], "hashes": {"b0": h}, "pad_changed": list(pad)} for h in hashes]
    nb = runs("x", "y", "x", "y")
    for rep, want in ((runs("r", "r", "r"), {("neighbour", "oob-read")}),
                      ([], set()),
                      (runs("r", "s", "r"), {("repeat", "race")})):
        monkeypatch.setattr(R, "_child", lambda mode, grid, env=None, rep=rep:
                            ({"runs": {"repeat": rep, "neighbour": nb}}, ""))
        L = {"checks": ["neighbour"] + (["repeat"] if rep else [])}
        assert {(s["check"], s["kind"]) for s in R.observe(L, [1, 1, 1])} == want
    monkeypatch.setattr(R, "_child", lambda mode, grid, env=None:
                        ({"runs": {"repeat": [], "neighbour": runs("x", "x", "x", "x", pad=["b0"])}}, ""))
    assert [(s["kind"], s["where"]) for s in R.observe({"checks": ["neighbour"]}, [1, 1, 1])] == [("oob-write", "b0")]


def test_bytes_before_every_offset_must_be_known(tmp_path, monkeypatch):
    """A binding at an offset into an MTLBuffer whose bytes before it were not snapshotted (over
    the cap), or were snapshotted with data an earlier launch then changed, would get zeros there
    in the bundle: not the program's data, so the export refuses it."""
    monkeypatch.setattr(export, "code_of", lambda d, air: ({"kind": "source", "file": "k.metal"}, "", None))
    monkeypatch.setattr(export, "environment", lambda d, rec, apple: {})
    monkeypatch.setattr(export, "observe", lambda *_: (_ for _ in ()).throw(AssertionError("not refused")))

    def rec(**before):
        d = Dispatch(kernel="k", dispatch_kind="threads", grid=(1, 1, 1), threads_per_threadgroup=(1, 1, 1),
                     buffers=[BufferBinding(index=0, length=8, offset=8, buffer_id="x", alloc_length=16,
                                            data=b"B" * 8, data_valid=True, **before),
                              BufferBinding(index=1, length=4, buffer_id="y", alloc_length=4, data=b"CCCC",
                                            data_valid=True)])
        p = tmp_path / "r.jsonl"
        p.write_text(d.to_json() + "\n")
        return p
    with pytest.raises(ToolError, match=r"bytes before the offset of buffer\(s\) \[0\]"):
        export.export(rec(), 0, tmp_path / "out")
    assert not (tmp_path / "out").exists()
    with pytest.raises(AssertionError, match="not refused"):
        export.export(rec(data_before=b"A" * 8), 0, tmp_path / "out2")


def test_allocations_full_gpu_pointers_and_indirect(tmp_path):
    """GPU-pointer launches (resources + pointer_fixups) and indirect launches export cleanly."""
    from airlean.dispatch import BytesBinding

    d = Dispatch(
        kernel="ptr_k",
        dispatch_kind="indirect",
        grid=(2, 1, 1),
        threads_per_threadgroup=(32, 1, 1),
        buffers=[BufferBinding(index=0, length=16, offset=0, buffer_id="0x100", alloc_length=16,
                               data=b"\x01" * 16, data_valid=True)],
        resources=[BufferBinding(index=-1, length=32, offset=0, buffer_id="0x200", alloc_length=32,
                                 data=b"\x02" * 32, data_valid=True)],
        bytes_args=[BytesBinding(index=1, data=b"\x00" * 8)],
        pointer_fixups=[{"in": "bytes", "index": 1, "offset": 0, "target": "0x200", "target_offset": 0}],
    )
    allocs, bindings, resources, fixups = export.allocations_full(d)
    assert set(allocs) == {"b0", "r0"}
    assert resources == [{"buffer": "r0", "usage": "rw"}]
    assert fixups == [{"in": "bytes", "index": 1, "offset": 0, "target": "r0", "target_offset": 0}]
    assert export.halved(d, (2, 1, 1), 0) == (1, 1, 1)


@pytest.mark.gpu
def test_export_gpu_pointer_indirect_and_pair_live(tmp_path):
    """End-to-end live GPU test: export + run.py for GPU-pointer, indirect, and 2-launch pair bundles."""
    from airlean.dispatch import BytesBinding

    # 1) GPU pointer launch (reads through 64-bit device pointer in setBytes, OOB read past r0!)
    ptr_src = (
        "#include <metal_stdlib>\n"
        "using namespace metal;\n"
        "struct Args { device const float *ptr; };\n"
        "kernel void ptr_oob(device float *out [[buffer(0)]],\n"
        "                    constant Args &args [[buffer(1)]],\n"
        "                    uint gid [[thread_position_in_grid]]) {\n"
        "    out[gid] = args.ptr[gid + 1];\n"
        "}\n"
    )
    d_ptr = Dispatch(
        seq=0,
        kernel="ptr_oob",
        source=ptr_src,
        library_kind="source",
        dispatch_kind="threads",
        grid=(4, 1, 1),
        threads_per_threadgroup=(4, 1, 1),
        buffers=[BufferBinding(index=0, length=16, offset=0, buffer_id="0x100", alloc_length=16,
                               data=b"\x00" * 16, data_valid=True)],
        resources=[BufferBinding(index=-1, length=16, offset=0, buffer_id="0x200", alloc_length=16,
                                 data=b"\x00\x00\x80\x3f" * 4, data_valid=True)],
        bytes_args=[BytesBinding(index=1, data=b"\x00" * 8)],
        pointer_fixups=[{"in": "bytes", "index": 1, "offset": 0, "target": "0x200", "target_offset": 0}],
    )
    rec_ptr = tmp_path / "ptr.jsonl"
    rec_ptr.write_text(d_ptr.to_json() + "\n", encoding="utf-8")
    b_ptr = export.export(rec_ptr, 0, tmp_path / "b_ptr", log=lambda _: None)
    L_ptr = json.loads((b_ptr / "launch.json").read_text())
    assert L_ptr["resources"] and L_ptr["pointer_fixups"]
    r_ptr = subprocess.run([sys.executable, "-I", "run.py"], cwd=b_ptr, capture_output=True, text=True, timeout=120)
    assert r_ptr.returncode == 1, r_ptr.stdout + r_ptr.stderr

    # 2) Indirect dispatch launch
    ind_src = (
        "#include <metal_stdlib>\n"
        "using namespace metal;\n"
        "kernel void ind_add(device const float *a [[buffer(0)]],\n"
        "                    device float *b [[buffer(1)]],\n"
        "                    uint gid [[thread_position_in_grid]]) {\n"
        "    b[gid] = a[gid] + 1.0f;\n"
        "}\n"
    )
    d_ind = Dispatch(
        seq=0,
        kernel="ind_add",
        source=ind_src,
        library_kind="source",
        dispatch_kind="indirect",
        grid=(2, 1, 1),
        threads_per_threadgroup=(4, 1, 1),
        buffers=[
            BufferBinding(index=0, length=32, offset=0, buffer_id="0x300", alloc_length=32,
                          data=b"\x00" * 32, data_valid=True),
            BufferBinding(index=1, length=32, offset=0, buffer_id="0x301", alloc_length=32,
                          data=b"\x00" * 32, data_valid=True),
        ],
    )
    rec_ind = tmp_path / "ind.jsonl"
    rec_ind.write_text(d_ind.to_json() + "\n", encoding="utf-8")
    b_ind = export.export(rec_ind, 0, tmp_path / "b_ind", log=lambda _: None)
    L_ind = json.loads((b_ind / "launch.json").read_text())
    assert L_ind["dispatch_kind"] == "indirect"
    r_ind = subprocess.run([sys.executable, "-I", "run.py"], cwd=b_ind, capture_output=True, text=True, timeout=120)
    assert r_ind.returncode == 0, r_ind.stdout + r_ind.stderr

    # 3) 2-launch inter-dispatch pair sharing buffer 0x400
    src_a = (
        "#include <metal_stdlib>\n"
        "using namespace metal;\n"
        "kernel void write_a(device float *buf [[buffer(0)]], uint gid [[thread_position_in_grid]]) {\n"
        "    buf[gid] = 1.0f;\n"
        "}\n"
    )
    src_b = (
        "#include <metal_stdlib>\n"
        "using namespace metal;\n"
        "kernel void write_b(device float *buf [[buffer(0)]], uint gid [[thread_position_in_grid]]) {\n"
        "    buf[gid] = 2.0f;\n"
        "}\n"
    )
    da = Dispatch(
        seq=0, kernel="write_a", source=src_a, library_kind="source",
        dispatch_kind="threads", grid=(16, 1, 1), threads_per_threadgroup=(16, 1, 1),
        buffers=[BufferBinding(index=0, length=64, offset=0, buffer_id="0x400", alloc_length=64,
                               data=b"\x00" * 64, data_valid=True)],
    )
    db = Dispatch(
        seq=1, kernel="write_b", source=src_b, library_kind="source",
        dispatch_kind="threads", grid=(16, 1, 1), threads_per_threadgroup=(16, 1, 1),
        buffers=[BufferBinding(index=0, length=64, offset=0, buffer_id="0x400", alloc_length=64,
                               data=b"\x00" * 64, data_valid=True)],
    )
    rec_pair = tmp_path / "pair.jsonl"
    rec_pair.write_text(da.to_json() + "\n" + db.to_json() + "\n", encoding="utf-8")
    b_pair = export.export_pair(rec_pair, 0, 1, tmp_path / "b_pair", relation="concurrent-encoder", log=lambda _: None)
    L_pair = json.loads((b_pair / "launch.json").read_text())
    assert L_pair["format_version"] == 2
    assert len(L_pair["pair"]) == 2
    assert len(L_pair["buffers"]) == 1  # shared buffer 0x400 merged into 1 MTLBuffer!
    r_pair = subprocess.run([sys.executable, "-I", "run.py"], cwd=b_pair, capture_output=True, text=True, timeout=120)
    assert r_pair.returncode in (0, 1), r_pair.stdout + r_pair.stderr


def test_bundle_run_invalid_regex_parses_macos26_27_and_stack_overflow():
    """bundle_run._invalid handles macOS 26, macOS 27, and stack-overflow validation messages."""
    from airlean.report import bundle_run

    msgs = [
        "Invalid store in 'device' or 'constant' address space at offset 64, executing compute function: \"k\"",
        "Invalid device load at GPU address 0x200000100, executing compute function: \"k\"",
        "Invalid atomic store in 'threadgroup' address space at offset 16",
        "Invalid threadgroup atomic store at offset 16",
        "Stack Overflow executing compute function \"k\"",
    ]
    parsed = [(k, sp) for k, sp, _ in bundle_run._invalid(msgs)]
    assert parsed == [
        ("oob-write", "device/constant"),
        ("oob-read", "device"),
        ("oob-write", "threadgroup"),
        ("oob-write", "threadgroup"),
        ("stack-overflow", "thread"),
    ]
