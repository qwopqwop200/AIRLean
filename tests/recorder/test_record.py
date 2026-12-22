"""Tests for airlean.record (DYLD interposition recorder) + replay on the real GPU."""
import dataclasses
import platform
import struct
import subprocess
import sys
from pathlib import Path

import numpy as np
import pytest

from airlean import cli
from airlean.dispatch import load_jsonl
from airlean.errors import FINDINGS, OK, UNTRUSTED
from airlean.gpu.runner import run_on_gpu
from airlean.hazard import events_path, load_traces
from airlean.paths import VENVS
from airlean.record.reader import FORMAT_VERSION, gaps
from airlean.record.recorder import (
    RecorderError,
    check_interposable,
    load_after,
    load_meta,
    mark_code,
    marks,
    record,
    replayable,
    since_mark,
)
from airlean.record.replay import replay_and_compare

pytestmark = pytest.mark.gpu

from airlean.paths import recordings

ROOT = Path(__file__).resolve().parents[2]
OUT = recordings("test")

MLX_PRE = """
import numpy as np, mlx.core as mx
rng = np.random.default_rng(1)
x = mx.array(rng.standard_normal((3, 257)).astype(np.float32))
y = mx.array(rng.standard_normal((3, 257)).astype(np.float32))
mx.eval(x, y); mx.synchronize()
"""


def _rec(name, code, **kw):
    return record(code, OUT / f"{name}.jsonl", **kw)


def _replay(ds, p):
    return replay_and_compare(ds, load_after(p), events=load_traces(events_path(p)))


def test_sip_protected_python_is_rejected():
    with pytest.raises(RecorderError, match="SIP|hardened"):
        check_interposable("/usr/bin/python3")
    with pytest.raises(RecorderError):
        record(["/usr/bin/python3", "-c", "pass"], OUT / "sip.jsonl")


def test_interposable_pythons():
    check_interposable(sys.executable)
    ds = record([sys.executable, "-c", "pass"], OUT / "noop.jsonl")
    assert ds == []
    meta = load_meta(OUT / "noop.jsonl")
    assert meta[0]["classes"]["compute_encoder"]   # concrete classes discovered at start
    env = meta[0]["env"]
    assert env["python"] == platform.python_version() and env["gpu_family"].startswith("apple")
    assert env["executable"] and env["macos_build"] and env["metal"]


def test_program_status_under_the_recorder():
    p = OUT / "killed.jsonl"
    assert record([sys.executable, "-c", "import os; os.kill(os.getpid(), 9)"], p,
                  check=False, tee=True) == []
    assert record.last_status.describe() == "was killed by signal 9 (SIGKILL)"
    with pytest.raises(RecorderError, match="exited with status 3"):
        record([sys.executable, "-c", "import sys; sys.exit(3)"], p)
    # a library caller gets an error at the time limit, the command line (partial) what was recorded
    hang = [sys.executable, "-c", "import time; time.sleep(60)"]
    with pytest.raises(RecorderError, match="stopped at the time limit"):
        record(hang, p, check=False, timeout=1)
    assert record(hang, p, check=False, timeout=1, partial=True) == []
    assert record.last_status.timed_out


def test_check_past_the_timeout_analyses_the_partial_recording(capsys):
    # one MLX launch, then a hang; --timeout stops it and the launch is analysed
    from airlean import cli
    from airlean.errors import UNTRUSTED
    rec = OUT / "timeout.jsonl"
    code = MLX_PRE + "r = mx.add(x, y); mx.eval(r); mx.synchronize()\nimport time; time.sleep(600)\n"
    assert cli.main(["check", "--out", str(rec), "--timeout", "20", "--no-sem", "--repeats", "0",
                     "-c", code]) == UNTRUSTED
    out, err = capsys.readouterr()
    assert "program was stopped at the time limit (--timeout 20 s)" in out
    n = int(out.split("analysing the ")[1].split()[0])
    assert n >= 1 and f"analysed {n} launches" in out
    assert "run not trustworthy: the program was stopped at the time limit" in err


def test_mlx_softmax_record_and_replay():
    p = OUT / "softmax.jsonl"
    npy = OUT / "softmax_result.npy"
    ds = record(MLX_PRE + mark_code("op") + "r = mx.softmax(x, axis=-1); mx.eval(r); mx.synchronize()\n"
                f"np.save({str(npy)!r}, np.array(r))\n", p, after=True)
    op = since_mark(ds, marks(p)["op"])
    assert [d.kernel for d in op] == ["block_softmax_float32"]
    d = op[0]
    assert d.library_kind == "metallib" and d.library_path.endswith("mlx.metallib")
    assert d.dispatch_kind == "threads" and d.threads_per_threadgroup[0] > 1
    assert replayable(d) and all(b.data_valid for b in d.buffers)
    assert d.bytes_args and d.buffers[0].gpu_address
    # JSONL round trip
    assert load_jsonl(str(p))[-1] == ds[-1]
    # replay == what MLX produced (completed-command-buffer snapshot) == the op's result
    r = run_on_gpu(d)
    assert r.status == "ok", r.error
    after = load_after(p)[d.key()]
    out_idx = 1
    assert r.buffers_out[out_idx] == after[out_idx]
    want = np.load(npy).astype(np.float32).ravel()
    got = np.frombuffer(r.buffers_out[out_idx], dtype=np.float32)[:want.size]
    assert np.array_equal(got, want)
    outcomes = _replay(ds, p)
    assert all(o.status in ("match", "match-chained") for o in outcomes), outcomes


def test_mlx_validation_on_recorded_dispatch():
    ds = _rec("add", MLX_PRE + "r = mx.add(x, y); mx.eval(r); mx.synchronize()\n")
    d = ds[-1]
    assert d.kernel == "vv_Addfloat32"
    assert run_on_gpu(d, validation=True).status == "ok"
    # shrink the output buffer: the real kernel now writes out of bounds -> shader validation
    out = d.buffers[-1]
    bad = dataclasses.replace(d, buffers=d.buffers[:-1] + [dataclasses.replace(
        out, length=64, alloc_length=64, data=None, buffer_id="shrunk")])
    r = run_on_gpu(bad, validation=True)
    assert r.status == "validation", r
    assert any("vv_Addfloat32" in m for m in r.validation_messages)


def test_mlx_function_constants_jit_source_and_invalid_snapshots():
    code = MLX_PRE + """
A = mx.array(rng.standard_normal((64, 96)).astype(np.float32))
B = mx.array(rng.standard_normal((96, 80)).astype(np.float32))
m = mx.array(rng.standard_normal((257, 33)).astype(np.float32))
mx.eval(A, B, m); mx.synchronize()
""" + mark_code("op") + """
k = mx.fast.metal_kernel(name='twice', input_names=['inp'], output_names=['out'],
    source='uint e = thread_position_in_grid.x; out[e] = 2 * inp[e];')
r1 = k(inputs=[x.reshape(-1)], grid=(771,1,1), threadgroup=(256,1,1), output_shapes=[(771,)],
       output_dtypes=[mx.float32])[0]
r2 = A @ B
r3 = x @ m
mx.eval(r1, r2, r3); mx.synchronize()
"""
    p = OUT / "mixed.jsonl"
    ds = [d for d in record(code, p, after=True) if d.seq >= 0]
    ds = since_mark(ds, marks(p)["op"])
    assert all(o.status in ("match", "match-chained") for o in _replay(ds, p))
    by = {d.kernel.split("_bm")[0]: d for d in ds}
    k = by["custom_kernel_twice_float_float"]
    assert k.library_kind == "source" and "2 * inp[e]" in k.source
    assert "languageVersion" in k.compile_options
    g = by["steel_gemm_fused_nn_float32_float32"]
    assert g.function_constants and all("type" in v for v in g.function_constants.values())
    acc = by["steel_gemm_splitk_accum_float32_float32"]
    # its input was written by the preceding split-k dispatch in the same command buffer
    assert not all(b.data_valid for b in acc.buffers)
    outcomes = {o.kernel: o.status for o in _replay(ds, p)}
    assert outcomes[k.kernel] in ("match", "match-chained")
    assert outcomes[g.kernel] in ("match", "match-chained")
    assert outcomes[acc.kernel] == "match-chained"


@pytest.mark.parametrize("view", ["x[::-1]", "x[:, ::-1]", "x.reshape(-1)[::-1]"])
def test_mlx_flipped_view_copy_replays_exactly(view):
    """A negative-stride view binds its last element and the copy kernel reads backwards, i.e.
    below the binding offset. The recorder must snapshot those bytes (data_before), otherwise
    the replay reads zeros/stale data there (it used to mismatch on every flipped copy)."""
    tag = view.replace("[", "").replace("]", "").replace(":", "").replace(",", "").replace(" ", "") \
        .replace("-", "m").replace("(", "").replace(")", "").replace(".", "_")
    p = OUT / f"flip_{tag}.jsonl"
    code = ("import numpy as np, mlx.core as mx\n"
            "x = mx.array(np.arange(1000, dtype=np.float32).reshape(4, 250)); mx.eval(x); mx.synchronize()\n"
            + mark_code("op") + f"y = mx.array({view}); mx.eval(y); mx.synchronize()\n")
    ds = record(code, p, after=True)
    op = since_mark(ds, marks(p)["op"])
    assert len(op) == 1 and "copy" in op[0].kernel
    d = op[0]
    src = d.buffers[0]
    assert src.offset > 0 and src.data_valid
    # replay input is the exact MTLBuffer content: [0, offset) + [offset, alloc)
    assert src.data_before is not None and len(src.data_before) == src.offset
    whole = np.frombuffer(src.data_before + src.data, dtype=np.float32)
    assert np.array_equal(whole, np.arange(1000, dtype=np.float32))
    assert load_jsonl(str(p))[-1] == ds[-1]          # JSONL round trip keeps data_before
    xs = np.arange(1000, dtype=np.float32).reshape(4, 250)
    want = np.ascontiguousarray(eval(view, {"x": xs})).ravel()
    r = run_on_gpu(d)
    assert r.status == "ok", r.error
    assert np.array_equal(np.frombuffer(r.buffers_out[1], dtype=np.float32)[:want.size], want)
    assert [o.status for o in _replay(op, p)] == ["match"]
    # without the bytes below the offset the same replay is wrong (the pre-fix behaviour)
    stale = dataclasses.replace(d, buffers=[dataclasses.replace(src, data_before=None)] + d.buffers[1:])
    r2 = run_on_gpu(stale)
    assert r2.status == "ok" and r2.buffers_out[1] != r.buffers_out[1]


def test_snapshot_off_and_cap():
    ds = _rec("nosnap", MLX_PRE + "r = mx.add(x, y); mx.eval(r)\n", snapshot=False)
    assert ds and all(b.data is None and not b.data_valid for b in ds[-1].buffers)
    ds = _rec("cap", MLX_PRE + "r = mx.add(x, y); mx.eval(r)\n", snapshot_max=1024)
    big = [b for b in ds[-1].buffers if b.length > 1024]
    # over the cap: a window [offset, offset + cap), exact inside, not a whole snapshot
    assert big and all(len(b.data) == 1024 and b.data_valid and not b.exact() for b in big)
    ds = _rec("cap0", MLX_PRE + "r = mx.add(x, y); mx.eval(r)\n", snapshot_max=1024,
              env={"MTLREC_SNAPSHOT_WINDOW": "0"})
    assert all(b.data is None for b in ds[-1].buffers if b.length > 1024)


def test_recording_size_budget_is_fair_across_signatures():
    """Under MTLREC_MAX_BYTES, repeated signatures stop at budget >> seen so unseen
    signatures still get their first snapshot within the remaining budget."""
    code = """
import Metal, numpy as np
dev = Metal.MTLCreateSystemDefaultDevice()
src = '''
#include <metal_stdlib>
using namespace metal;
kernel void k1(device uchar* a [[buffer(0)]], uint i [[thread_position_in_grid]]) { a[i] = a[i]; }
kernel void k2(device uchar* a [[buffer(0)]], uint i [[thread_position_in_grid]]) { a[i] = a[i]; }
'''
lib, err = dev.newLibraryWithSource_options_error_(src, None, None)
p1, _ = dev.newComputePipelineStateWithFunction_error_(lib.newFunctionWithName_("k1"), None)
p2, _ = dev.newComputePipelineStateWithFunction_error_(lib.newFunctionWithName_("k2"), None)
q = dev.newCommandQueue()
rng = np.random.default_rng(7)
for idx, p in enumerate([p1, p1, p1, p2]):
    raw = rng.integers(0, 256, 200_000, dtype=np.uint8).tobytes()
    b = dev.newBufferWithBytes_length_options_(raw, len(raw), Metal.MTLResourceStorageModeShared)
    cb = q.commandBuffer()
    enc = cb.computeCommandEncoder()
    enc.setComputePipelineState_(p)
    enc.setBuffer_offset_atIndex_(b, 0, 0)
    enc.dispatchThreads_threadsPerThreadgroup_(Metal.MTLSizeMake(64, 1, 1), Metal.MTLSizeMake(64, 1, 1))
    enc.endEncoding()
    cb.commit()
    cb.waitUntilCompleted()
"""
    # Launch 0 (k1, ~200 KB incompressible) uses > half of a 300 KB budget; repeats of k1
    # must yield the remaining budget so unseen k2 still gets its first snapshot.
    ds = _rec("budget_fair", code, max_bytes=300_000, dedupe_n=None)
    assert [d.kernel for d in ds] == ["k1", "k1", "k1", "k2"]
    assert any(b.data is not None for b in ds[0].buffers)
    assert all(b.data is None for b in ds[1].buffers) and ds[1].extra.get("skipped") == "budget"
    assert all(b.data is None for b in ds[2].buffers) and ds[2].extra.get("skipped") == "budget"
    assert any(b.data is not None for b in ds[3].buffers) and not ds[3].extra.get("skipped")


def test_recording_size_budget():
    """MTLREC_MAX_BYTES: once the JSONL reaches the budget, later dispatches are still recorded
    but without buffer data, so a long run cannot fill the disk."""
    code = MLX_PRE + "".join(f"r{i} = mx.add(x, y) * {i + 2}; mx.eval(r{i}); mx.synchronize()\n"
                             for i in range(6))
    full = _rec("budget_full", code, max_bytes=None)
    small = _rec("budget_small", code, max_bytes=1)
    assert len(small) == len(full) and len(small) >= 6
    # the first dispatch is written with its data (the budget is checked before each dispatch)
    assert any(b.data is not None for b in small[0].buffers)
    assert all(b.data is None for d in small[1:] for b in d.buffers)
    assert any(b.data is not None for d in full[1:] for b in d.buffers)
    assert (OUT / "budget_small.jsonl").stat().st_size < (OUT / "budget_full.jsonl").stat().st_size


TORCH_PRE = """
import torch
torch.manual_seed(0)
x = torch.randn(4, 37).to('mps')
i37 = (torch.randint(0, 10, (20,)) % 37).to('mps')
torch.mps.synchronize()
"""


def test_torch_own_shader_private_snapshot_and_replay():
    p = OUT / "torch_i0.jsonl"
    ds = record(TORCH_PRE + mark_code("op") + "r = torch.special.i0(x); torch.mps.synchronize()\n",
                p, after=True)
    op = since_mark(ds, marks(p)["op"])
    assert [d.kernel for d in op] == ["i0_dense_float_float"]
    d = op[0]
    # PyTorch's own kernels come from a metallib embedded in libtorch (newLibraryWithData:)
    assert d.library_kind == "metallib" and Path(d.library_path).exists()
    assert d.library_path.startswith(str(OUT.resolve() / "libs"))     # record() resolves the out path
    # ... by libtorch, which names the owner of findings in them
    from airlean.engine.pipeline import owner
    assert "/torch/lib/" in d.extra["loader_image"] and owner(d).startswith("library torch ")
    # MPS tensors live in private buffers: snapshotted through a blit
    assert all(b.data_valid for b in d.buffers)
    outcomes = _replay(op, p)
    assert outcomes[0].status == "match", outcomes


def test_torch_index_pointer_fixups():
    p = OUT / "torch_index.jsonl"
    ds = record(TORCH_PRE + mark_code("op") + "r = x[:, i37]; torch.mps.synchronize()\n", p, after=True)
    op = since_mark(ds, marks(p)["op"])
    d = [d for d in op if d.kernel.startswith("index_select")][0]
    # the index tensor is passed as a GPU address inside a setBytes argument buffer
    assert d.pointer_fixups and d.resources
    assert d.pointer_fixups[0]["target"] == d.resources[0].buffer_id
    outcomes = {o.seq: o.status for o in _replay(op, p)}
    assert outcomes[d.seq] == "match"


def test_program_with_shadowing_modules_runs_unchanged(tmp_path):
    """A program with its own `airlean`, `dispatch` and `pipeline` modules imports its own under
    the recorder; only the pyhook is added to its path, and tensor extents still work."""
    (tmp_path / "airlean").mkdir()
    (tmp_path / "airlean" / "__init__.py").write_text("MINE = 'mine'\n")
    (tmp_path / "dispatch.py").write_text("X = 1\n")
    (tmp_path / "pipeline.py").write_text("X = 2\n")
    (tmp_path / "main.py").write_text(
        "import sys, torch, airlean, dispatch, pipeline\n"
        "r = torch.arange(37, device='mps', dtype=torch.float32) * 2; torch.mps.synchronize()\n"
        f"print(airlean.MINE, dispatch.X, pipeline.X, 'airlean.record' in sys.modules, {str(ROOT)!r} in sys.path)\n")
    ds = record([sys.executable, "main.py"], tmp_path / "rec" / "s.jsonl", cwd=tmp_path, env={"PYTHONPATH": ""})
    assert record.last_stdout.split() == ["mine", "1", "2", "False", "False"]
    assert any(b.extent_src == "torch-input" for d in ds for b in d.buffers)


# --------------------------------------------------------------------------- indirect command buffers
ICB_PROG = 'import sys, struct\nimport Metal\nSRC = """\n#include <metal_stdlib>\nusing namespace metal;\nkernel void icb_add(device const float* a [[buffer(0)]], device float* b [[buffer(1)]],\n                    constant uint& n [[buffer(2)]], uint i [[thread_position_in_grid]]) {\n    if (i < n) b[i] = a[i] + 1.0f;\n}\nkernel void icb_oob(device const float* a [[buffer(0)]], device float* b [[buffer(1)]],\n                    uint i [[thread_position_in_grid]]) {\n    b[i] = a[i + 1];\n}\n"""\nN = 64\ndev = Metal.MTLCreateSystemDefaultDevice()\nlib, err = dev.newLibraryWithSource_options_error_(SRC, None, None)\ndef pso(name):\n    d = Metal.MTLComputePipelineDescriptor.new()\n    d.setComputeFunction_(lib.newFunctionWithName_(name))\n    d.setSupportIndirectCommandBuffers_(True)\n    p, err = dev.newComputePipelineStateWithDescriptor_options_reflection_error_(d, 0, None, None)\n    assert p is not None, err\n    return p\np_add, p_oob = pso("icb_add"), pso("icb_oob")\ndef buf(n, init=None):\n    b = dev.newBufferWithLength_options_(n, Metal.MTLResourceStorageModeShared)\n    if init is not None:\n        b.contents().as_buffer(n)[:len(init)] = init\n    return b\na = buf(N * 4, struct.pack(f"<{N}f", *range(N)))\nb = buf(N * 4)\nc = buf(N * 4)\nnb = buf(4, struct.pack("<I", N))\ndesc = Metal.MTLIndirectCommandBufferDescriptor.new()\ndesc.setCommandTypes_(Metal.MTLIndirectCommandTypeConcurrentDispatch)\ndesc.setInheritBuffers_(False)\ndesc.setInheritPipelineState_(False)\ndesc.setMaxKernelBufferBindCount_(3)\nicb = dev.newIndirectCommandBufferWithDescriptor_maxCommandCount_options_(desc, 2, 0)\nc0 = icb.indirectComputeCommandAtIndex_(0)\nc0.setComputePipelineState_(p_add)\nc0.setKernelBuffer_offset_atIndex_(a, 0, 0)\nc0.setKernelBuffer_offset_atIndex_(b, 0, 1)\nc0.setKernelBuffer_offset_atIndex_(nb, 0, 2)\nc0.concurrentDispatchThreadgroups_threadsPerThreadgroup_(Metal.MTLSizeMake(2, 1, 1), Metal.MTLSizeMake(32, 1, 1))\nc1 = icb.indirectComputeCommandAtIndex_(1)\nc1.setComputePipelineState_(p_oob)\nc1.setKernelBuffer_offset_atIndex_(b, 0, 0)\nc1.setKernelBuffer_offset_atIndex_(c, 0, 1)\nc1.setBarrier()\nc1.concurrentDispatchThreads_threadsPerThreadgroup_(Metal.MTLSizeMake(N, 1, 1), Metal.MTLSizeMake(32, 1, 1))\nq = dev.newCommandQueue()\nfor rep in range(2):\n    cb = q.commandBuffer()\n    enc = cb.computeCommandEncoder()\n    for r in (a, b, c, nb):\n        enc.useResource_usage_(r, Metal.MTLResourceUsageRead | Metal.MTLResourceUsageWrite)\n    enc.executeCommandsInBuffer_withRange_(icb, (0, 2 if rep else 1))\n    enc.endEncoding()\n    cb.commit()\n    cb.waitUntilCompleted()\nout = struct.unpack(f"<{N}f", bytes(b.contents().as_buffer(N * 4)))\nprint("ok", out[:4])\n'


@pytest.mark.toolchain
def test_changed_metallib_is_refused(tmp_path, capsys):
    """The recorder writes a library manifest line (once per file per process);
    flipping a byte of the copied metallib afterwards makes `analyze` exit 4 naming the file."""
    import hashlib

    from airlean.air.compile import compile_ll_to_metallib, compile_metal
    from airlean.errors import TOOL
    lib = tmp_path / "copy.metallib"
    compile_ll_to_metallib(compile_metal(text="kernel void k(device int* a [[buffer(0)]]) { a[0] = 1; }",
                                         out_dir=tmp_path), lib)
    prog = ("import Foundation, Metal\ndev = Metal.MTLCreateSystemDefaultDevice()\n"
            f"url = Foundation.NSURL.fileURLWithPath_({str(lib)!r})\n"
            "for _ in range(2):\n    assert dev.newLibraryWithURL_error_(url, None)[0] is not None\n")
    rec = tmp_path / "lib.jsonl"
    record(prog, rec)
    assert [(m["path"], m["size"], m["sha256"]) for m in load_meta(rec) if m.get("phase") == "library"] == [
        (str(lib), lib.stat().st_size, hashlib.sha256(lib.read_bytes()).hexdigest())]
    args = ["analyze", str(rec), "--no-gpu", "--no-sem", "--no-hazard"]
    assert cli.main(args) != TOOL
    data = bytearray(lib.read_bytes())
    data[len(data) // 2] ^= 0xFF
    lib.write_bytes(data)
    assert cli.main(args) == TOOL
    assert f"{lib} changed since it was recorded" in capsys.readouterr().err


def test_indirect_command_buffer_commands_are_recorded():
    """tinygrad's MetalGraph (TinyJit) and tinygrad master launch every kernel through
    executeCommandsInBuffer: on an MTLIndirectCommandBuffer whose commands were encoded with
    MTLIndirectComputeCommand. Each executed command becomes an ordinary dispatch."""
    ds = _rec("icb", ICB_PROG)
    got = [(d.kernel, d.dispatch_kind, tuple(d.grid), d.command_buffer) for d in ds]
    cb1, cb2 = ds[0].command_buffer, ds[1].command_buffer
    assert got == [("icb_add", "threadgroups", (2, 1, 1), cb1),     # range (0, 1)
                   ("icb_add", "threadgroups", (2, 1, 1), cb2),     # range (0, 2)
                   ("icb_oob", "threads", (64, 1, 1), cb2)]
    assert all("icb(range cmd=" in d.origin for d in ds)
    assert [b.index for b in ds[0].buffers] == [0, 1, 2] and all(b.exact() for b in ds[0].buffers)
    # written by the first command of the same command buffer: not the encode-time contents
    assert not ds[2].buffer(0).data_valid
    meta = load_meta(OUT / "icb.jsonl")
    assert not [u for m in meta for u in (m.get("unsupported") or []) if "indirect" in u]
    from airlean.analyze import analyze_dispatches
    a = analyze_dispatches(ds, gpu=False, workers=1)
    assert [(f.kind, f.kernel) for f in a.bugs()] == [("oob-read", "icb_oob")]


INDIRECT_PROG = '''
import struct, Metal as M
dev = M.MTLCreateSystemDefaultDevice(); q = dev.newCommandQueue()
lib = dev.newLibraryWithSource_options_error_("""kernel void copy(device const int* a [[buffer(0)]],
    device int* out [[buffer(1)]], uint i [[thread_position_in_grid]]) { out[i] = a[i]; }""", None, None)[0]
p = dev.newComputePipelineStateWithFunction_error_(lib.newFunctionWithName_("copy"), None)[0]
a = dev.newBufferWithLength_options_(256, 0)            # 64 ints; a grid of 3 x 32 threads reads past it
out = dev.newBufferWithLength_options_(384, 0)          # (a planted write past a buffer can change
                                                        # the next buffers, e.g. the arguments)
three = dev.newBufferWithBytes_length_options_(struct.pack("<3I", 3, 1, 1), 12, 0)
args = dev.newBufferWithLength_options_(12, 0)
for final in (True, False):
    cb = q.commandBuffer()
    if not final:   # arguments a blit of the same command buffer writes: known from their GPU copy
        b = cb.blitCommandEncoder()
        b.copyFromBuffer_sourceOffset_toBuffer_destinationOffset_size_(three, 0, args, 0, 12)
        b.endEncoding()
    enc = cb.computeCommandEncoder()
    enc.setComputePipelineState_(p); enc.setBuffer_offset_atIndex_(a, 0, 0); enc.setBuffer_offset_atIndex_(out, 0, 1)
    enc.dispatchThreadgroupsWithIndirectBuffer_indirectBufferOffset_threadsPerThreadgroup_(
        three if final else args, 0, M.MTLSizeMake(32, 1, 1))
    enc.endEncoding(); cb.commit(); cb.waitUntilCompleted()
'''


def test_indirect_dispatch_grids_are_decided():
    """An indirect dispatch's grid comes from its arguments, final at encode
    time or copied on the GPU before it ran; the launch is then decided like any other (the
    Lean replay reads the same grid, Rec/Recording.lean)."""
    ds = _rec("indirect", INDIRECT_PROG)
    assert [(d.origin.split()[-1], tuple(d.grid)) for d in ds] == [
        ("indirect(resolved-at-encode)", (3, 1, 1)), ("indirect(resolved-on-gpu)", (3, 1, 1))]
    from airlean.analyze import analyze_dispatches
    for d in ds:
        a = analyze_dispatches([d], gpu=False, workers=1)
        assert [(f.kind, f.tier) for f in a.findings] == [("oob-read", "definite")], d.origin


EVENT_WAIT_PROG = 'import struct\nimport Metal\nSRC = """\n#include <metal_stdlib>\nusing namespace metal;\nkernel void take(device const float* src [[buffer(0)]], device const uint* idx [[buffer(1)]],\n                 device float* out [[buffer(2)]], uint i [[thread_position_in_grid]]) {\n    out[i] = src[idx[i]];\n}\n"""\nN = 64\ndev = Metal.MTLCreateSystemDefaultDevice()\nlib, err = dev.newLibraryWithSource_options_error_(SRC, None, None)\np, err = dev.newComputePipelineStateWithFunction_error_(lib.newFunctionWithName_("take"), None)\ndef buf(data):\n    b = dev.newBufferWithLength_options_(len(data), Metal.MTLResourceStorageModeShared)\n    b.contents().as_buffer(len(data))[:] = data\n    return b\nsrc = buf(struct.pack(f"<{N}f", *range(N)))\nidx = buf(struct.pack(f"<{N}I", *([0xDEADBEEF] * N)))   # garbage until the "CPU stream" writes it\nout = buf(bytes(4 * N))\nev = dev.newSharedEvent()\nq = dev.newCommandQueue()\ndef launch(wait):\n    cb = q.commandBuffer()\n    if wait:\n        cb.encodeWaitForEvent_value_(ev, 1)\n    enc = cb.computeCommandEncoder()\n    enc.setComputePipelineState_(p)\n    for i, b in enumerate((src, idx, out)):\n        enc.setBuffer_offset_atIndex_(b, 0, i)\n    enc.dispatchThreads_threadsPerThreadgroup_(Metal.MTLSizeMake(N, 1, 1), Metal.MTLSizeMake(32, 1, 1))\n    enc.endEncoding()\n    cb.commit()\n    return cb\nc1 = launch(True)      # waits for the CPU result\nc2 = launch(False)     # queued behind c1: also runs after the CPU write\nidx.contents().as_buffer(4 * N)[:] = struct.pack(f"<{N}I", *[(i * 7) % N for i in range(N)])\nev.setSignaledValue_(1)\nc2.waitUntilCompleted()\nc3 = launch(True)      # the event is already signalled: encode-time bytes are final\nc3.waitUntilCompleted()\nprint("ok", struct.unpack("<4f", bytes(out.contents().as_buffer(16))))\n'


@pytest.mark.parametrize("gpu", [False, True])
def test_snapshots_behind_an_unsignalled_event_wait_are_not_valid(gpu):
    """MLX runs some ops on a CPU stream (linalg) and makes the GPU wait for their outputs with
    encodeWaitForEvent:value:. Bytes snapshotted while such a wait is unsatisfied are not what
    the kernel reads: a stale index buffer replayed as exact gave a false CONFIRMED/DEFINITE
    oob-read in MLX gather_axis (test_linalg). A GPU-side snapshot runs after the wait, so it
    holds the indices the CPU wrote."""
    ds = _rec("event_wait", EVENT_WAIT_PROG, env={"MTLREC_GPU_SNAPSHOT": str(int(gpu))})
    assert [d.kernel for d in ds] == ["take"] * 3
    for d in ds[:2]:                           # its own command buffer waits / queued behind it
        idx = d.buffer(1)
        assert idx.exact() == gpu and ("snap" in idx.extra) == gpu
        assert not gpu or idx.data == struct.pack("<64I", *[(i * 7) % 64 for i in range(64)])
    assert ds[2].buffer(1).exact()             # wait already satisfied at encode time
    from airlean.analyze import analyze_dispatches
    a = analyze_dispatches(ds, gpu=True, repeats=1, workers=1)
    assert a.bugs() == []


# A float function constant (argv[1]), a mark label that is not UTF-8, two launches; with
# argv[2] a file size limit before the second one, whose dispatch line (with 29 setBytes of
# 4 KiB, about 160 KB) and 1 MiB snapshots then cannot be written.
FAILSAFE_PROG = '''import ctypes, resource, signal, struct, sys
import Metal
SRC = """
#include <metal_stdlib>
using namespace metal;
constant float scale [[function_constant(0)]];
kernel void scale_by(device const float* a [[buffer(0)]], device float* out [[buffer(1)]],
                     uint i [[thread_position_in_grid]]) {
    out[i] = a[i] * scale;
}
"""
dev = Metal.MTLCreateSystemDefaultDevice()
lib, err = dev.newLibraryWithSource_options_error_(SRC, None, None)
cv = Metal.MTLFunctionConstantValues.new()
c = ctypes.c_float(float(sys.argv[1]))
cv.setConstantValue_type_atIndex_(ctypes.addressof(c), Metal.MTLDataTypeFloat, 0)
fn, err = lib.newFunctionWithName_constantValues_error_("scale_by", cv, None)
p, err = dev.newComputePipelineStateWithFunction_error_(fn, None)
q = dev.newCommandQueue()
def run(n, pad=False):
    a = dev.newBufferWithLength_options_(4 * n, 0)
    a.contents().as_buffer(4 * n)[:] = struct.pack(f"<{n}f", *range(n))
    out = dev.newBufferWithLength_options_(4 * n, 0)
    cb = q.commandBuffer()
    enc = cb.computeCommandEncoder()
    enc.setComputePipelineState_(p)
    enc.setBuffer_offset_atIndex_(a, 0, 0)
    enc.setBuffer_offset_atIndex_(out, 0, 1)
    for i in range(2, 31) if pad else ():
        enc.setBytes_length_atIndex_(bytes(4096), 4096, i)
    enc.dispatchThreads_threadsPerThreadgroup_(Metal.MTLSizeMake(n, 1, 1), Metal.MTLSizeMake(32, 1, 1))
    enc.endEncoding()
    cb.commit()
    cb.waitUntilCompleted()
    return struct.unpack("<4f", bytes(out.contents().as_buffer(16)))
me = ctypes.CDLL(None)
if hasattr(me, "mtlrec_mark"):
    me.mtlrec_mark(b"op \\xff\\xfe")
print(run(64))
if len(sys.argv) > 2:
    resource.setrlimit(resource.RLIMIT_FSIZE, (int(sys.argv[2]), resource.RLIM_INFINITY))
    signal.signal(signal.SIGXFSZ, signal.SIG_IGN)
print(run(1 << 18, len(sys.argv) > 2))
'''


def _failsafe(out, *args):
    """(dispatches, stdout under the recorder, stdout without it)."""
    argv = [sys.executable, "-c", FAILSAFE_PROG, *args]
    plain = subprocess.run(argv, capture_output=True, text=True, check=True, timeout=120).stdout
    return record(argv, out), record.last_stdout, plain


@pytest.fixture(scope="module")
def inf_rec(tmp_path_factory):
    out = tmp_path_factory.mktemp("rec") / "réc ü" / "inf.jsonl"     # a non-ASCII path
    return (out,) + _failsafe(out, "inf")


def test_infinite_function_constant_does_not_stop_the_program(inf_rec):
    out, ds, stdout, plain = inf_rec
    assert stdout == plain and len(ds) == 2
    assert all(d.function_constants["0"]["value"] == float("inf") for d in ds)


def test_mark_label_that_is_not_utf8_is_escaped(inf_rec):
    assert {k: v[2] for k, v in marks(inf_rec[0]).items()} == {"op \\xff\\xfe": 0}


def test_non_ascii_output_path(inf_rec):
    out = inf_rec[0]
    assert Path(str(out) + ".events.jsonl").exists()
    start = load_meta(out)[0]
    assert start["phase"] == "start" and start["format_version"] == FORMAT_VERSION


def test_lost_lines_give_exit_3(tmp_path):
    out = tmp_path / "lost.jsonl"
    ds, stdout, plain = _failsafe(out, "2", str(64 << 10))
    assert stdout == plain and [d.seq for d in ds] == [0]
    assert [(m["file"], m["seq"]) for m in load_meta(out) if m["phase"] == "note"] == [("dispatches", 1)]
    assert cli.main(["analyze", str(out), "--no-gpu", "--no-sem"]) == UNTRUSTED


def test_lost_meta_line_gives_exit_3(tmp_path, capsys):
    """A meta line the recorder could not write (here a mark over the file size limit; an
    "invalid" or library line would hide a stale snapshot or a changed metallib) cannot be named
    by a note in the meta file when it is written: the exit line writes that note first."""
    code = ("import ctypes, resource, signal\n"
            "signal.signal(signal.SIGXFSZ, signal.SIG_IGN)\n"
            "resource.setrlimit(resource.RLIMIT_FSIZE, (1 << 20, resource.RLIM_INFINITY))\n"
            "ctypes.CDLL(None).mtlrec_mark(b'x' * (2 << 20))\n")
    out = tmp_path / "r.jsonl"
    assert cli.main(["record", "--allow-empty", str(out), "--", sys.executable, "-c", code]) == UNTRUSTED
    assert "could not write 1 line(s) of the meta file; the recording is incomplete" in capsys.readouterr().err


# GPU work the recorder missed makes the run untrusted (exit 3).
GPU_THEN = "import os, mlx.core as mx; mx.eval(mx.ones(4) + 1); mx.synchronize(); "


@pytest.mark.parametrize("code, reason", [
    ("import subprocess, sys; subprocess.run(['/bin/sh', '-c', sys.executable + ' -c pass'])",
     "/bin/sh (a SIP-protected shell or launcher"),
    ("import os, sys; os.system(sys.executable + ' -c pass')", "/bin/sh (a SIP-protected shell"),
    ("import subprocess, sys; subprocess.run([sys.executable, '-c', 'pass'], env={})",
     "(started with an environment without the recorder)"),
    ("import subprocess, sys; subprocess.run([sys.executable, '-c', %r])" % (GPU_THEN + "os.kill(os.getpid(), 9)"),
     "has no exit line (it crashed, was killed or its recording was cut)"),
])
def test_gpu_work_the_recorder_missed(tmp_path, capsys, code, reason):
    """Children through a shell or with a scrubbed environment run without the recorder; a
    worker killed after GPU work writes no exit line. The program itself exits 0."""
    out = tmp_path / "r.jsonl"
    assert cli.main(["record", "--allow-empty", str(out), "--", sys.executable, "-c", code]) == UNTRUSTED
    err = capsys.readouterr().err
    assert reason in err and "program" not in err.split("run not trustworthy")[1]


def test_shell_running_only_gpu_free_programs_is_no_gap(tmp_path, capsys):
    """A shell that runs only a compiler or sysctl (MLX's CPU compile, a test's CPU-name query)
    does no GPU work: the recording is complete, and the coverage block names the shell."""
    code = ("import os, subprocess; os.system('g++ --version > /dev/null 2>&1'); "
            "subprocess.run('sysctl -n hw.ncpu', shell=True)")
    out = tmp_path / "r.jsonl"
    assert cli.main(["record", "--allow-empty", str(out), "--", sys.executable, "-c", code]) == OK
    notes = [m for m in load_meta(out) if m.get("what") == "unrecorded-child"]
    assert [(m["cmd"], m["cmd_len"]) for m in notes] == [
        ("g++ --version > /dev/null 2>&1", 30), ("sysctl -n hw.ncpu", 17)]
    assert gaps(out, []) == []


def test_recorded_children_exec_and_os_exit_end_cleanly(tmp_path):
    """A recorded child that ends with os._exit, and an image that execs, end with a meta line;
    an image whose exec failed goes on and ends with its exit line."""
    code = ("import os, subprocess, sys\nsubprocess.run([sys.executable, '-c', %r])\n"
            "try: os.execv('/nonexistent', ['x'])\nexcept OSError: pass\n"
            "os.execv(sys.executable, [sys.executable, '-c', %r])" % (GPU_THEN + "os._exit(0)", GPU_THEN))
    out = tmp_path / "r.jsonl"
    assert cli.main(["record", str(out), "--", sys.executable, "-c", code]) == OK
    phases = [m["phase"] for m in load_meta(out) if m["phase"] in ("start", "exit", "exec", "exec-failed")]
    assert sorted(phases) == ["exec", "exec", "exec-failed", "exit", "exit", "start", "start", "start"]
    assert gaps(out, load_jsonl(str(out))) == []      # every image, with or without GPU work


POOL_PROG = """import multiprocessing as mp
def work(i):
    import mlx.core as mx
    mx.eval(mx.ones(4) + i); mx.synchronize()
    return i
if __name__ == "__main__":
    mp.set_start_method("spawn")
    with mp.Pool(2) as pool:      # leaving the block terminates the workers (SIGTERM)
        print(pool.map(work, range(4)))
"""


def test_pool_workers_terminated_with_sigterm_end_cleanly(tmp_path):
    """multiprocessing.Pool workers that the parent stops with SIGTERM write their exit line
    from the recorder's SIGTERM handler: a correct program is not untrusted."""
    prog = tmp_path / "pool.py"
    prog.write_text(POOL_PROG)
    out = tmp_path / "r.jsonl"
    assert cli.main(["record", str(out), "--", sys.executable, str(prog)]) == OK
    assert any(m.get("signal") == "SIGTERM" for m in load_meta(out) if m["phase"] == "exit")


SIGTERM_PROG = """import os, struct, sys, time
import Metal
dev = Metal.MTLCreateSystemDefaultDevice()
lib, err = dev.newLibraryWithSource_options_error_(
    "kernel void spin(device uint* a [[buffer(0)]], constant uint& n [[buffer(1)]],"
    " uint i [[thread_position_in_grid]]) {"
    " uint x = i; for (uint k = 0; k < n; k++) x = x * 1664525u + 1013904223u; a[i] = x; }", None, None)
p, err = dev.newComputePipelineStateWithFunction_error_(lib.newFunctionWithName_("spin"), None)
a = dev.newBufferWithLength_options_(4096, 0)
cb = dev.newCommandQueue().commandBuffer()
enc = cb.computeCommandEncoder()
enc.setComputePipelineState_(p)
enc.setBuffer_offset_atIndex_(a, 0, 0)
enc.setBytes_length_atIndex_(struct.pack("<I", 1 << 28 if sys.argv[1] == "commit" else 4), 4, 1)
enc.dispatchThreads_threadsPerThreadgroup_(Metal.MTLSizeMake(1024, 1, 1), Metal.MTLSizeMake(32, 1, 1))
enc.endEncoding()
if sys.argv[1] != "encode":
    cb.commit()
if sys.argv[1] == "done":
    cb.waitUntilCompleted()
    time.sleep(0.2)               # the recorder's completion handler has returned
os.kill(os.getpid(), 15)
"""


@pytest.mark.parametrize("when, status", [("done", OK), ("encode", UNTRUSTED), ("commit", UNTRUSTED)])
def test_sigterm_writes_an_exit_line_only_when_no_gpu_work_is_open(tmp_path, capsys, when, status):
    """A child killed by SIGTERM after its GPU work completed ends cleanly; one killed with a
    dispatch encoded but not committed, or committed and still running, has no exit line."""
    prog = tmp_path / "term.py"
    prog.write_text(SIGTERM_PROG)
    code = f"import subprocess, sys; subprocess.run([sys.executable, {str(prog)!r}, {when!r}])"
    out = tmp_path / "r.jsonl"
    assert cli.main(["record", str(out), "--", sys.executable, "-c", code]) == status
    if status == UNTRUSTED:
        assert "has no exit line" in capsys.readouterr().err


@pytest.mark.parametrize("children, recorded, excluded", [
    ("all", 3, []), ("python", 2, ["notpy"]), ("none", 1, ["python", "notpy"])])
def test_children_get_the_recorder_as_mtlrec_children_says(tmp_path, children, recorded, excluded):
    """MTLREC_CHILDREN=all|python|none. A child left out is named in
    the coverage block's recorder lines, and is not a gap (no exit 3)."""
    from airlean.record.reader import meta_images, recorder_counts, recorder_notes
    (tmp_path / "notpy").symlink_to(sys.executable)
    (tmp_path / "python").symlink_to(sys.executable)
    code = ("import subprocess, sys\nfor exe in sys.argv[1:]:\n"
            "    subprocess.run([exe, '-c', 'pass'], check=True)")
    out = tmp_path / "r.jsonl"
    record([sys.executable, "-c", code, str(tmp_path / "python"), str(tmp_path / "notpy")], out,
           env={"MTLREC_CHILDREN": children})
    meta = load_meta(out)
    assert sum(m["phase"] == "start" for m in meta) == recorded
    notes = [m for m in meta if m.get("what") == "unrecorded-child"]
    assert sorted(Path(m["path"]).name for m in notes) == sorted(excluded)
    assert all(m["why"] == "excluded" for m in notes)
    assert gaps(out, []) == []
    imgs = meta_images(out)
    assert [n.split(": ")[1] for n in recorder_notes(imgs, recorder_counts([], imgs))] == (
        [", ".join(str(tmp_path / x) for x in sorted(excluded))] if excluded else [])


def test_late_loaded_recorder(tmp_path, capsys):
    """The recorder dlopen'd after the program used Metal (not through DYLD_INSERT_LIBRARIES)."""
    from airlean.record.recorder import ensure_built
    out = tmp_path / "late.jsonl"
    code = ("import ctypes, sys, Metal; q = Metal.MTLCreateSystemDefaultDevice().newCommandQueue(); "
            "cb = q.commandBuffer(); cb.commit(); cb.waitUntilCompleted(); ctypes.CDLL(sys.argv[1])")
    env = {k: v for k, v in __import__("os").environ.items() if not k.startswith(("DYLD_", "MTLREC_"))}
    subprocess.run([sys.executable, "-c", code, str(ensure_built())], check=True,
                   env={**env, "MTLREC_OUT": str(out)}, timeout=120)
    assert cli.main(["analyze", str(out), "--allow-empty", "--no-gpu"]) == UNTRUSTED
    assert "the recorder was loaded after the program started" in capsys.readouterr().err


TINYGRAD = VENVS / "tinygrad" / "bin" / "python"
TINYJIT_PROG = 'import os\nos.environ.setdefault("DEV", "METAL")\nfrom tinygrad import Tensor, TinyJit\n@TinyJit\ndef f(x, w):\n    a = (x @ w).relu().contiguous().realize()\n    b = (a * 2 + 1).exp2().contiguous().realize()\n    c = b.sum(axis=1).realize()\n    d = (c.reshape(-1, 1) * a).max(axis=0).realize()\n    return d\nw = Tensor.randn(32, 16).realize()\nfor i in range(5):\n    x = Tensor.randn(8, 32).realize()\n    r = f(x, w)\nprint(r.numpy()[:3])\n'


@pytest.mark.slow
@pytest.mark.corpus(TINYGRAD)
def test_tinyjit_graph_is_recorded_and_clean():
    """tinygrad 0.14 TinyJit replays a captured graph through MetalGraph (an ICB): its kernels
    are recorded at executeCommandsInBuffer and analysed without findings."""
    ds = record(TINYJIT_PROG, OUT / "tinyjit.jsonl", python=str(TINYGRAD))
    icb = [d for d in ds if "icb(" in d.origin]
    assert len({d.kernel for d in icb}) >= 3
    from airlean.analyze import analyze_dispatches
    a = analyze_dispatches(ds, gpu=True, repeats=1, workers=1)
    assert a.bugs() == []


def test_recording_files_are_private(tmp_path):
    """A recording folder the recorder creates is 0700, its files
    0600 (snapshots hold the program's data)."""
    out = tmp_path / "new" / "r.jsonl"
    record("import mlx.core as mx; mx.eval(mx.arange(4) + 1)", out, after=True)
    assert out.parent.stat().st_mode & 0o777 == 0o700
    for p in (out, *(Path(f"{out}{s}") for s in (".meta.jsonl", ".events.jsonl", ".after.jsonl"))):
        assert p.stat().st_mode & 0o777 == 0o600, p


# the recorder's dedupe signature against the analyser's launch_signature.
DEDUPE_PROG = '''import ctypes, struct
import Metal
SRC = """
#include <metal_stdlib>
using namespace metal;
constant float scale [[function_constant(0)]];
kernel void k(device const float* a [[buffer(0)]], device float* out [[buffer(1)]],
              threadgroup float* t [[threadgroup(0)]], uint i [[thread_position_in_grid]],
              uint l [[thread_position_in_threadgroup]]) {
    t[l] = a[i] * scale;
    threadgroup_barrier(mem_flags::mem_threadgroup);
    out[i] = t[l];
}
"""
dev = Metal.MTLCreateSystemDefaultDevice()
q = dev.newCommandQueue()
def pso(src, s):
    lib, err = dev.newLibraryWithSource_options_error_(src, None, None)
    cv = Metal.MTLFunctionConstantValues.new()
    c = ctypes.c_float(s)
    cv.setConstantValue_type_atIndex_(ctypes.addressof(c), Metal.MTLDataTypeFloat, 0)
    fn, err = lib.newFunctionWithName_constantValues_error_("k", cv, None)
    return dev.newComputePipelineStateWithFunction_error_(fn, None)[0]
n = 64
a = dev.newBufferWithLength_options_(4 * n, 0)
a.contents().as_buffer(4 * n)[:] = struct.pack(f"<{n}f", *range(n))
out = dev.newBufferWithLength_options_(4 * n, 0)
one = dev.newBufferWithLength_options_(12, 0)
one.contents().as_buffer(12)[:] = struct.pack("<3I", 1, 1, 1)
args = dev.newBufferWithLength_options_(12, 0)
td = Metal.MTLTextureDescriptor.texture2DDescriptorWithPixelFormat_width_height_mipmapped_(Metal.MTLPixelFormatR32Float, 4, 1, False)
tex = dev.newTextureWithDescriptor_(td)
td.setWidth_(8)
tex8 = dev.newTextureWithDescriptor_(td)
def run(p, tg=128, ptr=False, texture=None, indirect=False):
    cb = q.commandBuffer()
    if indirect:    # arguments a blit of the same command buffer writes: not final at encode
        b = cb.blitCommandEncoder()
        b.copyFromBuffer_sourceOffset_toBuffer_destinationOffset_size_(one, 0, args, 0, 12)
        b.endEncoding()
    enc = cb.computeCommandEncoder()
    enc.setComputePipelineState_(p)
    enc.setBuffer_offset_atIndex_(a, 0, 0)
    enc.setBuffer_offset_atIndex_(out, 0, 1)
    if ptr:     # a GPU address passed by value: where it points is not in the signature
        enc.setBytes_length_atIndex_(struct.pack("<Q", a.gpuAddress()), 8, 2)
    if texture:
        enc.setTexture_atIndex_(texture, 0)
    enc.setThreadgroupMemoryLength_atIndex_(tg, 0)
    if indirect:
        enc.dispatchThreadgroupsWithIndirectBuffer_indirectBufferOffset_threadsPerThreadgroup_(
            args, 0, Metal.MTLSizeMake(32, 1, 1))
    else:
        enc.dispatchThreads_threadsPerThreadgroup_(Metal.MTLSizeMake(n, 1, 1), Metal.MTLSizeMake(32, 1, 1))
    enc.endEncoding()
    cb.commit()
    cb.waitUntilCompleted()
p1, p2, p3 = pso(SRC, 2.0), pso(SRC, 3.0), pso(SRC + "// other source\\n", 2.0)
for _ in range(3):
    run(p1)             # identical: all but the first are skipped with MTLREC_DEDUPE_N=1
run(p2)                 # another function constant
run(p1, tg=256)         # another threadgroup memory length
run(p3)                 # another source, the same kernel name
run(p1, ptr=True)
run(p1, ptr=True)       # identical, but with a GPU pointer: never skipped
run(p1, texture=tex)    # a texture bound
run(p1, texture=tex8)   # another texture size: never skipped
run(p1, indirect=True)
run(p1, indirect=True)  # identical, but its arguments are known only from its own GPU copy
'''


def test_dedupe_signature_covers_the_launch_signature(tmp_path):
    """Launches the recorder skips have the launch_signature of a launch it recorded; launches
    that differ in code, function constants, threadgroup memory, textures or what the analysis cannot
    model are all recorded, and so is every indirect launch whose arguments the GPU writes."""
    from airlean.engine.pipeline import launch_signature
    ds = record([sys.executable, "-c", DEDUPE_PROG], tmp_path / "r.jsonl", dedupe_n=1)
    assert len(ds) == 12
    skipped = [d.seq for d in ds if d.extra.get("skipped")]
    assert skipped == [1, 2] and {d.extra["skipped"] for d in ds[1:3]} == {"dedupe"}
    assert all(b.data is None for d in ds[1:3] for b in d.buffers)
    recorded = {launch_signature(d) for d in ds if not d.extra.get("skipped")}
    assert all(launch_signature(d) in recorded for d in ds)
    # p1, p2, p1 tg 256, p3, p1 ptr, p1 texture, p1 texture 8, p1 indirect
    assert len({launch_signature(d) for d in ds}) == 8
    assert ds[7].pointer_fixups and all(b.data is not None for b in ds[7].buffers)
    assert [tuple(d.grid) for d in ds[10:]] == [(1, 1, 1)] * 2


def test_model_inference_check_leaves_only_the_findings(capsys):
    """A small MLX model's forward passes through `check`: the recording is deleted, the
    findings document is saved."""
    from airlean import paths  # under a temporary folder (tests/conftest.py)
    code = ("import mlx.core as mx, mlx.nn as nn\nm = nn.Sequential(nn.Linear(16, 32), nn.ReLU(), "
            "nn.Linear(32, 4))\nx = mx.random.normal((8, 16))\nfor _ in range(4):\n    mx.eval(m(x))\n")
    cli.main(["check", "-q", "--no-gpu", "--no-sem", "-c", code])
    out = capsys.readouterr().out
    rec = Path(out.split(" -> ")[1].split()[0])
    assert rec.parent.parent == paths.recordings("check") and not rec.parent.exists()
    assert "recording deleted" in out
    saved = paths.results("check", rec.stem + ".json")
    assert f"findings: {saved}" in out and saved.exists()


API_PROG = 'import sys, threading\nimport Metal\nmode = sys.argv[1]\nSRC = "kernel void one(device float* a [[buffer(0)]], uint i [[thread_position_in_grid]]) { a[i] = 1.0f; }"\ndev = Metal.MTLCreateSystemDefaultDevice()\nlib, err = dev.newLibraryWithSource_options_error_(SRC, None, None)\np, err = dev.newComputePipelineStateWithFunction_error_(lib.newFunctionWithName_("one"), None)\nq = dev.newCommandQueue()\nev = dev.newSharedEvent()\nbig = 64 << 20 if mode.startswith("race") else 256\nb = dev.newBufferWithLength_options_(big, Metal.MTLResourceStorageModeShared)\nif mode == "label":\n    b.setLabel_("x")                     # an API the recorder does not hook\ncb = q.commandBufferWithUnretainedReferences()\ncb.encodeWaitForEvent_value_(ev, 1)      # the GPU waits until the host signals: deterministic\nenc = cb.computeCommandEncoder()\nenc.setComputePipelineState_(p)\nenc.setBuffer_offset_atIndex_(b, 0, 0)\ngrid, tg = Metal.MTLSizeMake(64, 1, 1), Metal.MTLSizeMake(32, 1, 1)\nif mode.startswith("race"):              # a second thread calls the encoder during a dispatch\n    lock = threading.Lock() if mode == "race-clean" else None\n    done, started = threading.Event(), threading.Event()\n    def other():\n        while not done.is_set():\n            if lock:\n                with lock:\n                    enc.setBytes_length_atIndex_(b"\\0" * 4, 4, 5)\n            else:\n                enc.setBytes_length_atIndex_(b"\\0" * 4, 4, 5)\n            started.set()\n    th = threading.Thread(target=other)\n    th.start()\n    started.wait()                       # under load the thread may start only after the dispatches\n    for _ in range(4):\n        if lock:\n            with lock:\n                enc.dispatchThreads_threadsPerThreadgroup_(grid, tg)\n        else:\n            enc.dispatchThreads_threadsPerThreadgroup_(grid, tg)\n    done.set()\n    th.join()\nelse:\n    enc.dispatchThreads_threadsPerThreadgroup_(grid, tg)\nenc.endEncoding()\ncb.commit()\nif mode == "uaf":\n    del b                                # freed while the command buffer waits\nelif mode == "purge":\n    b.setPurgeableState_(Metal.MTLPurgeableStateEmpty)\nev.setSignaledValue_(1)\ncb.waitUntilCompleted()\nif mode == "uaf-clean":\n    del b\nelif mode == "purge-clean":\n    b.setPurgeableState_(Metal.MTLPurgeableStateEmpty)\nprint("ok", cb.status())\n'


@pytest.mark.parametrize("mode, found", [
    ("uaf", ("use-after-free", "definite")), ("uaf-clean", None),
    ("purge", ("use-after-free", "suspect")), ("purge-clean", None),
    ("race", ("api-concurrent-use", "definite")), ("race-clean", None),
])
def test_metal_api_misuse(tmp_path, mode, found):
    """Metal API misuse, planted and clean twins: a buffer freed (or purged) while an
    unretained command buffer that uses it waits for an event; a second thread calling the
    encoder during a dispatch (with a lock in the clean twin). The recorder must not keep the
    freed buffer alive: the program sees the GPU fail on it, as without the recorder."""
    from airlean.hazard import check_recording
    p = tmp_path / "r.jsonl"
    record([sys.executable, "-c", API_PROG, mode], p)
    fs = [(f.kind, f.tier) for f in check_recording(p, sem=False, gpu=False) if f.kind != "gpu-error"]
    assert fs == ([found] if found else [])
    if mode == "uaf":
        assert record.last_stdout.split() == ["ok", "5"]          # MTLCommandBufferStatusError


@pytest.mark.parametrize("label", [False, True])
def test_api_census(tmp_path, label):
    """With MTLREC_CENSUS=1 the exit line names the unhooked Metal methods the
    program called (setLabel: here), and not the calls Metal makes inside itself."""
    from airlean.record.reader import meta_images
    p = tmp_path / "r.jsonl"
    record([sys.executable, "-c", API_PROG, "label" if label else "uaf-clean"], p, env={"MTLREC_CENSUS": "1"})
    (im,) = meta_images(p).values()
    c = im["census"]
    assert c["complete"] and not any(s.startswith("didComplete") for _, s in c["calls"])
    assert any(s == "setLabel:" for _, s in c["calls"]) is label


def test_exit_waits_for_committed_command_buffers(tmp_path):
    """A program that exits right after its last commit still gets that command buffer's
    after-snapshot: the recorder waits (bounded) for outstanding completion handlers at exit."""
    prog = API_PROG.split("cb = q.commandBufferWithUnretainedReferences()")[0] + (
        "cb = q.commandBuffer()\nenc = cb.computeCommandEncoder()\nenc.setComputePipelineState_(p)\n"
        "enc.setBuffer_offset_atIndex_(b, 0, 0)\n"
        "enc.dispatchThreads_threadsPerThreadgroup_(Metal.MTLSizeMake(64, 1, 1), Metal.MTLSizeMake(32, 1, 1))\n"
        "enc.endEncoding()\ncb.commit()\n")
    p = tmp_path / "r.jsonl"
    for _ in range(3):
        (d,) = record([sys.executable, "-c", prog, "exit"], p, after=True)
        after = load_after(p)
        assert after.get(d.key()), after
        assert not [m for m in load_meta(p) if m.get("what") == "unwaited"]


RES_PROG = 'import sys, struct\nimport Metal\nmode = sys.argv[1]\nSRC = """\n#include <metal_stdlib>\nusing namespace metal;\nstruct Args { device const float* src; };\nkernel void through(constant Args& a [[buffer(0)]], device float* out [[buffer(1)]],\n                    uint i [[thread_position_in_grid]]) { out[i] = a.src[i] + 1.0f; }\n"""\ndev = Metal.MTLCreateSystemDefaultDevice()\nlib, err = dev.newLibraryWithSource_options_error_(SRC, None, None)\np, err = dev.newComputePipelineStateWithFunction_error_(lib.newFunctionWithName_("through"), None)\nN = 64\nsrc = dev.newBufferWithLength_options_(N * 4, Metal.MTLResourceStorageModeShared)\nsrc.contents().as_buffer(N * 4)[:] = struct.pack(f"<{N}f", *range(N))\nout = dev.newBufferWithLength_options_(N * 4, Metal.MTLResourceStorageModeShared)\nq = dev.newCommandQueue()\nif mode == "set":\n    rs, err = dev.newResidencySetWithDescriptor_error_(Metal.MTLResidencySetDescriptor.new(), None)\n    rs.addAllocation_(src)\n    rs.commit()\n    q.addResidencySet_(rs)\ncb = q.commandBuffer()\nenc = cb.computeCommandEncoder()\nenc.setComputePipelineState_(p)\nenc.setBytes_length_atIndex_(struct.pack("<QQ", src.gpuAddress(), 0), 16, 0)\nenc.setBuffer_offset_atIndex_(out, 0, 1)\nif mode == "use":\n    enc.useResource_usage_(src, Metal.MTLResourceUsageRead)\nenc.dispatchThreads_threadsPerThreadgroup_(Metal.MTLSizeMake(N, 1, 1), Metal.MTLSizeMake(32, 1, 1))\nif mode == "late":\n    enc.useResource_usage_(src, Metal.MTLResourceUsageRead)\nenc.endEncoding()\ncb.commit()\ncb.waitUntilCompleted()\nprint("ok", cb.status(), struct.unpack("<4f", bytes(out.contents().as_buffer(16))))\n'


@pytest.mark.parametrize("mode, tier", [("none", "definite"), ("use", None), ("set", None),
                                        ("late", "suspect")])
def test_residency(tmp_path, mode, tier):
    """Residency, planted and clean twins: a kernel reads a buffer through a GPU address
    passed with setBytes. Not made resident: non-resident, DEFINITE by apicheck's rule (census,
    --preview) and confirmed by airlean-check witness replay. Made resident
    with useResource or a residency set: nothing. useResource after the dispatch: SUSPECT."""
    from airlean.analyze import Options, run_pipeline
    p = tmp_path / "r.jsonl"
    ds = record([sys.executable, "-c", RES_PROG, mode], p, env={"MTLREC_CENSUS": "1"})
    res = run_pipeline(ds, p, Options(gpu=False, hazard=False, preview=True, workers=1))
    fs = [(f.kind, f.tier) for f in res.findings if f.kind == "non-resident"]
    assert fs == ([("non-resident", tier)] if tier else []), [f.message for f in res.findings]
    if mode == "none":
        assert all(str(f.details.get("lean", "")).startswith("verified:") for f in res.findings
                   if f.kind == "non-resident")


NIL_PROG = 'import sys, struct\nimport Metal\nmode = sys.argv[1]\nSRC = """\nkernel void opt_scale(device float* out [[buffer(0)]], device const float* scale [[buffer(1)]],\n                      uint i [[thread_position_in_grid]]) { out[i] = scale ? out[i] / *scale : out[i]; }\n"""\ndev = Metal.MTLCreateSystemDefaultDevice()\nlib, err = dev.newLibraryWithSource_options_error_(SRC, None, None)\np, err = dev.newComputePipelineStateWithFunction_error_(lib.newFunctionWithName_("opt_scale"), None)\nout = dev.newBufferWithLength_options_(64 * 4, Metal.MTLResourceStorageModeShared)\nout.contents().as_buffer(256)[:] = struct.pack("<64f", *[6.0] * 64)\nscale = dev.newBufferWithLength_options_(4, Metal.MTLResourceStorageModeShared)\nscale.contents().as_buffer(4)[:] = struct.pack("<f", 2.0)\nq = dev.newCommandQueue()\ncb = q.commandBuffer()\nenc = cb.computeCommandEncoder()\nenc.setComputePipelineState_(p)\nenc.setBuffer_offset_atIndex_(out, 0, 0)\nif mode == "nil":\n    enc.setBuffer_offset_atIndex_(scale, 0, 1)\n    enc.setBuffer_offset_atIndex_(None, 0, 1)\nenc.dispatchThreads_threadsPerThreadgroup_(Metal.MTLSizeMake(64, 1, 1), Metal.MTLSizeMake(32, 1, 1))\nenc.endEncoding()\ncb.commit()\ncb.waitUntilCompleted()\nprint("ok", cb.status(), struct.unpack("<f", bytes(out.contents().as_buffer(4)))[0])\n'


@pytest.mark.parametrize("mode", ["nil", "unset"])
def test_buffer_bound_to_nil(tmp_path, mode):
    """setBuffer:nil gives the kernel a null pointer (the GPU run leaves out unchanged), and the
    recording says so (nil_buffers): the kernel's null check then skips the read, as PyTorch
    2.15 fused_adam's does for an absent grad_scale / found_inf. An index never bound reads as
    null on the GPU too (out stays 6.0), and the interpreter agrees: no finding either way."""
    from airlean.analyze import Options, run_pipeline
    p = tmp_path / "r.jsonl"
    (d,) = ds = record([sys.executable, "-c", NIL_PROG, mode], p)
    assert record.last_stdout.split() == ["ok", "4", "6.0"]
    assert d.nil_buffers == ([1] if mode == "nil" else [])
    res = run_pipeline(ds, p, Options(gpu=False, hazard=False, workers=1))
    assert res.findings == [], [f.message for f in res.findings]


@pytest.mark.parametrize("mode", ["uaf", "uaf-clean"])
def test_api_validation_layer(tmp_path, mode):
    """Recorded with Metal's API validation layer, the freed buffer is named
    by the layer as well (an "api-validation" note); the clean twin has none."""
    from airlean.hazard import check_recording
    p = tmp_path / "r.jsonl"
    record([sys.executable, "-c", API_PROG, mode], p, check=False, api_validation=True)
    fs = {(f.kind, f.details["source"]) for f in check_recording(p, sem=False, gpu=False) if f.kind != "gpu-error"}
    assert fs == ({("use-after-free", "api-lifetime"), ("use-after-free", "api-validation")} if mode == "uaf" else set())


@pytest.mark.parametrize("mode", ["unset", "bound"])
def test_api_validation_missing_buffer_binding(tmp_path, mode):
    """Recorded with Metal's API validation layer, a missing compute buffer binding is
    reported as an api-validation gpu-validation finding naming the compute function."""
    from airlean.hazard import check_recording
    p = tmp_path / "r.jsonl"
    prog = NIL_PROG.replace(
        'if mode == "nil":\n    enc.setBuffer_offset_atIndex_(scale, 0, 1)\n    enc.setBuffer_offset_atIndex_(None, 0, 1)',
        'if mode == "bound":\n    enc.setBuffer_offset_atIndex_(scale, 0, 1)',
    )
    record([sys.executable, "-c", prog, mode], p, check=False, api_validation=True)
    fs = {(f.kind, f.kernel, f.details["source"]) for f in check_recording(p, sem=False, gpu=False)
          if f.kind != "gpu-error"}
    assert fs == ({("gpu-validation", "opt_scale", "api-validation")} if mode == "unset" else set())


# Metal 4: a pipeline from an MTL4Compiler, an argument table,
# two dispatches of one command buffer, then an indirect dispatch, a texture and an address no
# buffer has.
M4_PROG = '''import struct, time
import Metal
SRC = """
#include <metal_stdlib>
using namespace metal;
kernel void scale2(device const float* a [[buffer(0)]], device float* out [[buffer(1)]],
                   uint i [[thread_position_in_grid]]) { out[i] = a[i] * 2.0f; }
kernel void shift_oob(device const float* a [[buffer(0)]], device float* out [[buffer(1)]],
                      uint i [[thread_position_in_grid]]) { out[i] = a[i + 1]; }
kernel void tex_read(texture2d<float, access::read> t [[texture(0)]], device float* out [[buffer(1)]],
                     uint i [[thread_position_in_grid]]) { out[i] = t.read(uint2(i, 0)).x; }
"""
N = 64
dev = Metal.MTLCreateSystemDefaultDevice()
comp, err = dev.newCompilerWithDescriptor_error_(Metal.MTL4CompilerDescriptor.new(), None)
ld = Metal.MTL4LibraryDescriptor.new()
ld.setSource_(SRC)
lib, err = comp.newLibraryWithDescriptor_error_(ld, None)
assert lib is not None, err
def pso(name):
    fd = Metal.MTL4LibraryFunctionDescriptor.new()
    fd.setName_(name)
    fd.setLibrary_(lib)
    pd = Metal.MTL4ComputePipelineDescriptor.new()
    pd.setComputeFunctionDescriptor_(fd)
    p, err = comp.newComputePipelineStateWithDescriptor_compilerTaskOptions_error_(pd, None, None)
    assert p is not None, err
    return p
scale2, shift_oob, tex_read = pso("scale2"), pso("shift_oob"), pso("tex_read")
def buf(data):
    b = dev.newBufferWithLength_options_(len(data), Metal.MTLResourceStorageModeShared)
    b.contents().as_buffer(len(data))[:] = data
    return b
a = buf(struct.pack(f"<{N}f", *range(N)))
mid = buf(bytes(4 * N))
out = buf(bytes(4 * N))
args = buf(struct.pack("<3I", 2, 1, 1))
td = Metal.MTLTextureDescriptor.texture2DDescriptorWithPixelFormat_width_height_mipmapped_(Metal.MTLPixelFormatR32Float, N, 1, False)
tex = dev.newTextureWithDescriptor_(td)
q = dev.newMTL4CommandQueue()
alloc = dev.newCommandAllocator()
atd = Metal.MTL4ArgumentTableDescriptor.new()
atd.setMaxBufferBindCount_(8)
atd.setMaxTextureBindCount_(1)
at, err = dev.newArgumentTableWithDescriptor_error_(atd, None)
rs, err = dev.newResidencySetWithDescriptor_error_(Metal.MTLResidencySetDescriptor.new(), None)
for r in (a, mid, out, args, tex):
    rs.addAllocation_(r)
rs.commit()
q.addResidencySet_(rs)
ev = dev.newSharedEvent()
def run(encode, value):
    cb = dev.newCommandBuffer()
    cb.beginCommandBufferWithAllocator_(alloc)
    enc = cb.computeCommandEncoder()
    enc.setArgumentTable_(at)
    encode(enc)
    enc.endEncoding()
    cb.endCommandBuffer()
    q.commit_count_([cb], 1)
    q.signalEvent_value_(ev, value)
    assert ev.waitUntilSignaledValue_timeoutMS_(value, 5000)
    time.sleep(0.3)      # the recorder's completion listener runs asynchronously
    alloc.reset()
G, T = Metal.MTLSizeMake(N, 1, 1), Metal.MTLSizeMake(32, 1, 1)
def first(enc):
    enc.setComputePipelineState_(scale2)
    at.setAddress_atIndex_(a.gpuAddress(), 0)
    at.setAddress_atIndex_(mid.gpuAddress(), 1)
    enc.dispatchThreads_threadsPerThreadgroup_(G, T)               # seq 0: exact
    enc.barrierAfterEncoderStages_beforeEncoderStages_visibilityOptions_(
        Metal.MTLStageDispatch, Metal.MTLStageDispatch, Metal.MTL4VisibilityOptionDevice)
    at.setAddress_atIndex_(mid.gpuAddress(), 0)
    at.setAddress_atIndex_(out.gpuAddress() + 16, 1)
    enc.dispatchThreads_threadsPerThreadgroup_(Metal.MTLSizeMake(N - 4, 1, 1), T)   # seq 1: mid pending
run(first, 1)
def second(enc):
    enc.setComputePipelineState_(shift_oob)
    at.setAddress_atIndex_(mid.gpuAddress(), 0)                     # final now: exact
    at.setAddress_atIndex_(out.gpuAddress(), 1)
    enc.dispatchThreadgroupsWithIndirectBuffer_threadsPerThreadgroup_(args.gpuAddress(), T)   # seq 2: oob read
    enc.setComputePipelineState_(tex_read)
    at.setTexture_atIndex_(tex.gpuResourceID(), 0)
    enc.dispatchThreads_threadsPerThreadgroup_(G, T)                # seq 3: texture
    at.setTexture_atIndex_(Metal.MTLResourceID(), 0)
    at.setAddress_atIndex_(a.gpuAddress() + (1 << 40), 5)           # an address no buffer has
    enc.setComputePipelineState_(scale2)
    enc.dispatchThreads_threadsPerThreadgroup_(G, T)                # seq 4: unknown address
run(second, 2)
print("ok", struct.unpack("<4f", bytes(mid.contents().as_buffer(16))))
'''


def test_metal4_dispatches_are_recorded(tmp_path, capsys):
    """Metal 4 dispatches bind GPU addresses through an argument table, which the recorder maps
    to buffers; memory a command buffer touches stays pending until the recorder's own event,
    signalled on the queue after each commit, fires. Launches it cannot model are counted as not
    analysed, and Metal 4 ordering events (barriers, queue events, commits) are recorded."""
    p = tmp_path / "m4.jsonl"
    ds = record([sys.executable, "-c", M4_PROG], p)
    got = [(d.kernel, d.dispatch_kind, tuple(d.grid), d.origin.split()[1:]) for d in ds]
    assert got == [("scale2", "threads", (64, 1, 1), ["mtl4"]),
                   ("scale2", "threads", (60, 1, 1), ["mtl4"]),
                   ("shift_oob", "threadgroups", (2, 1, 1), ["mtl4", "indirect(resolved-at-encode)"]),
                   ("tex_read", "threads", (64, 1, 1), ["mtl4", "textures-bound(unsupported)"]),
                   ("scale2", "threads", (64, 1, 1), ["mtl4", "unknown-gpu-address(unsupported)"])]
    assert "kernel void shift_oob" in ds[0].source and ds[0].command_buffer != ds[2].command_buffer
    assert [b.exact() for b in ds[0].buffers] == [True, True]
    # mid: written by seq 0 of the same command buffer (after barrier -> GPU-side snapshot valid); out is bound at an offset
    assert ds[1].buffer(0).exact() and ds[1].buffer(0).extra.get("snap") == "gpu"
    assert (ds[1].buffer(1).offset, ds[1].buffer(1).exact()) == (16, True)
    assert ds[2].buffer(0).exact()             # the first command buffer completed
    assert len(ds[3].extra["textures"]) == 1
    assert ds[3].extra["textures"][0]["index"] == 0
    assert ds[3].extra["textures"][0]["pixel_format"] == 55 and ds[3].extra["textures"][0]["width"] == 64
    assert not [u for m in load_meta(p) for u in m.get("unsupported") or [] if "not recorded" in u]
    (t,) = load_traces(events_path(p)).values()
    assert t.mtl4 and sum(1 for o in t.ops if o.kind == "dispatch") == 5 and len(t.cbs) == 2 and all(c["mtl4"] and c["q"] for c in t.cbs.values())
    assert sum(len(e["buf_barriers"]) for e in t.encs.values()) == 1
    assert len(t.q_signals) == 2 and len(t.host_events) >= 2
    assert cli.main(["analyze", str(p), "--no-gpu"]) == FINDINGS
    out = capsys.readouterr().out
    assert "[DEFINITE] oob-read in shift_oob" in out and "Metal 4 ordering is not modelled" not in out


# Textures: a kernel writes a texture made from a buffer, then a plain one; a
# blit copies the plain one into a buffer; a second command buffer, encoded before the first is
# committed, reads both buffers.
TEX_PROG = '''import struct
import Metal
SRC = """
#include <metal_stdlib>
using namespace metal;
kernel void tex_write(texture2d<float, access::write> t [[texture(0)]], uint i [[thread_position_in_grid]]) {
    t.write(float4(float(i)), uint2(i, 0));
}
kernel void copy(device const float* a [[buffer(0)]], device float* out [[buffer(1)]],
                 uint i [[thread_position_in_grid]]) { out[i] = a[i]; }
"""
N = 64
dev = Metal.MTLCreateSystemDefaultDevice()
lib, err = dev.newLibraryWithSource_options_error_(SRC, None, None)
pw, err = dev.newComputePipelineStateWithFunction_error_(lib.newFunctionWithName_("tex_write"), None)
pc, err = dev.newComputePipelineStateWithFunction_error_(lib.newFunctionWithName_("copy"), None)
backing = dev.newBufferWithLength_options_(4 * N, 0)
td = Metal.MTLTextureDescriptor.texture2DDescriptorWithPixelFormat_width_height_mipmapped_(Metal.MTLPixelFormatR32Float, N, 1, False)
td.setUsage_(Metal.MTLTextureUsageShaderWrite | Metal.MTLTextureUsageShaderRead)
td.setStorageMode_(Metal.MTLStorageModeShared)
tview = backing.newTextureWithDescriptor_offset_bytesPerRow_(td, 0, 4 * N)
tplain = dev.newTextureWithDescriptor_(td)
readback = dev.newBufferWithLength_options_(4 * N, 0)
out = dev.newBufferWithLength_options_(4 * N, 0)
q = dev.newCommandQueue()
G, T = Metal.MTLSizeMake(N, 1, 1), Metal.MTLSizeMake(32, 1, 1)
cb1 = q.commandBuffer()
enc = cb1.computeCommandEncoder()
enc.setComputePipelineState_(pw)
enc.setTexture_atIndex_(tview, 0)
enc.dispatchThreads_threadsPerThreadgroup_(G, T)            # seq 0: writes `backing` through the texture
enc.setTexture_atIndex_(tplain, 0)
enc.dispatchThreads_threadsPerThreadgroup_(G, T)            # seq 1
enc.endEncoding()
blit = cb1.blitCommandEncoder()
blit.copyFromTexture_sourceSlice_sourceLevel_sourceOrigin_sourceSize_toBuffer_destinationOffset_destinationBytesPerRow_destinationBytesPerImage_(
    tplain, 0, 0, Metal.MTLOriginMake(0, 0, 0), Metal.MTLSizeMake(N, 1, 1), readback, 0, 4 * N, 4 * N)
blit.endEncoding()
cb2 = q.commandBuffer()                                     # encoded before cb1 is committed
enc = cb2.computeCommandEncoder()
enc.setComputePipelineState_(pc)
for src in (backing, readback):                             # seq 2, 3: written by cb1, not final
    enc.setBuffer_offset_atIndex_(src, 0, 0)
    enc.setBuffer_offset_atIndex_(out, 0, 1)
    enc.dispatchThreads_threadsPerThreadgroup_(G, T)
enc.endEncoding()
cb1.commit()
cb2.commit()
cb2.waitUntilCompleted()
print("ok", struct.unpack("<4f", bytes(out.contents().as_buffer(16))))
'''


def test_texture_bindings_are_described_and_their_writes_pending(tmp_path):
    p = tmp_path / "tex.jsonl"
    record([sys.executable, "-c", TEX_PROG], p, env={"MTLREC_GPU_SNAPSHOT": "0"})
    ds = load_jsonl(p)
    assert [d.kernel for d in ds] == ["tex_write", "tex_write", "copy", "copy"]
    (t0,), (t1,) = ds[0].extra["textures"], ds[1].extra["textures"]
    assert t0["buffer"] and (t0["width"], t0["height"], t0["bytes_per_row"]) == (64, 1, 256)
    assert "buffer" not in t1 and all("textures-bound(unsupported)" in d.origin for d in ds[:2])
    # the texture's buffer and the blit's destination are written by the first command buffer
    assert [d.buffer(0).data_valid for d in ds[2:]] == [False, False]
    (t,) = load_traces(events_path(p)).values()
    # E5: dispatch seq 0 names the buffer-backed texture's backing buffer, and copyFromTexture:toBuffer:
    # names its destination buffer (readback)
    d0 = next(op for op in t.ops if op.kind == "dispatch" and op.seq == 0)
    assert t0["buffer"] in d0.bufs.values()
    blits = [op for op in t.ops if op.kind != "dispatch"]
    assert len(blits) == 1 and blits[0].kind == "copy" and blits[0].writes
    from airlean.analyze import analyze_dispatches
    a = analyze_dispatches(ds, gpu=False, workers=1)
    assert not a.coverage.not_analysed and not a.findings     # the interpreter models textures


# A render pass writes a buffer through its vertex function; a compute dispatch encoded
# before that pass is committed reads it.
RENDER_PROG = '''import struct
import Metal
SRC = \"\"\"
#include <metal_stdlib>
using namespace metal;
vertex void fill(device uint* a [[buffer(0)]], uint v [[vertex_id]]) { a[v] = v * 3 + 1; }
kernel void copy(device const uint* a [[buffer(0)]], device uint* b [[buffer(1)]],
                 uint i [[thread_position_in_grid]]) { b[i] = a[i]; }
\"\"\"
N = 64
dev = Metal.MTLCreateSystemDefaultDevice()
lib, err = dev.newLibraryWithSource_options_error_(SRC, None, None)
pc, err = dev.newComputePipelineStateWithFunction_error_(lib.newFunctionWithName_("copy"), None)
rd = Metal.MTLRenderPipelineDescriptor.new()
rd.setVertexFunction_(lib.newFunctionWithName_("fill"))
rd.setRasterizationEnabled_(False)
pr, err = dev.newRenderPipelineStateWithDescriptor_error_(rd, None)
a = dev.newBufferWithLength_options_(4 * N, 0)
b = dev.newBufferWithLength_options_(4 * N, 0)
q = dev.newCommandQueue()
cb1 = q.commandBuffer()                     # a render pass writes `a` through its vertex function
rp = Metal.MTLRenderPassDescriptor.new()
rp.setRenderTargetWidth_(1)
rp.setRenderTargetHeight_(1)
rp.setDefaultRasterSampleCount_(1)
re = cb1.renderCommandEncoderWithDescriptor_(rp)
re.setRenderPipelineState_(pr)
re.setVertexBuffer_offset_atIndex_(a, 0, 0)
re.drawPrimitives_vertexStart_vertexCount_(Metal.MTLPrimitiveTypePoint, 0, N)
re.endEncoding()
cb2 = q.commandBuffer()                     # encoded before cb1 is committed: runs after it
enc = cb2.computeCommandEncoder()
enc.setComputePipelineState_(pc)
enc.setBuffer_offset_atIndex_(a, 0, 0)
enc.setBuffer_offset_atIndex_(b, 0, 1)
enc.dispatchThreads_threadsPerThreadgroup_(Metal.MTLSizeMake(N, 1, 1), Metal.MTLSizeMake(32, 1, 1))
enc.endEncoding()
cb1.commit()
cb2.commit()
cb2.waitUntilCompleted()
print("ok", struct.unpack("<4I", bytes(b.contents().as_buffer(16))))
'''


def test_writes_of_encoders_the_recorder_does_not_follow_are_pending(tmp_path):
    """A render pass marks memory pending until its command buffer completes for subsequent
    compute encoders: the encode-time bytes of `a` were zeros, not what `copy` read."""
    p = tmp_path / "render.jsonl"
    ds = record([sys.executable, "-c", RENDER_PROG], p)
    (d_render,) = [x for x in ds if x.dispatch_kind == "render"]
    (d,) = [x for x in ds if x.kernel == "copy"]
    assert d_render.kernel == "fill" and d_render.extra.get("stage") == "render"
    assert d.buffer(0).extra.get("snap") == "gpu" and d.buffer(0).exact()
    assert d.buffer(0).data == struct.pack("<64I", *[3 * v + 1 for v in range(64)])
    ds2 = record([sys.executable, "-c", RENDER_PROG], p, env={"MTLREC_GPU_SNAPSHOT": "0"})
    (d,) = [x for x in ds2 if x.kernel == "copy"]
    assert not d.buffer(0).data_valid


# The reader's dispatch is encoded before the writer's, and committed after it: it runs after
# the (slow) writer and reads what it wrote.
ORDER_PROG = '''import struct
import Metal
SRC = \"\"\"
#include <metal_stdlib>
using namespace metal;
kernel void fill(device uint* a [[buffer(0)]], device uint* sink [[buffer(1)]],
                 uint i [[thread_position_in_grid]]) {
    uint x = i;
    for (uint k = 0; k < (1u << 22); k++) x = x * 1664525u + 1013904223u;   // slow
    sink[i] = x;
    a[i] = 3 * i + 1;
}
kernel void copy(device const uint* a [[buffer(0)]], device uint* b [[buffer(1)]],
                 uint i [[thread_position_in_grid]]) { b[i] = a[i]; }
\"\"\"
N = 64
dev = Metal.MTLCreateSystemDefaultDevice()
lib, err = dev.newLibraryWithSource_options_error_(SRC, None, None)
pf, err = dev.newComputePipelineStateWithFunction_error_(lib.newFunctionWithName_("fill"), None)
pc, err = dev.newComputePipelineStateWithFunction_error_(lib.newFunctionWithName_("copy"), None)
a, b, sink = (dev.newBufferWithLength_options_(4 * N, 0) for _ in range(3))
q = dev.newCommandQueue()
def launch(cb, p, bufs):
    enc = cb.computeCommandEncoder()
    enc.setComputePipelineState_(p)
    for i, x in enumerate(bufs):
        enc.setBuffer_offset_atIndex_(x, 0, i)
    enc.dispatchThreads_threadsPerThreadgroup_(Metal.MTLSizeMake(N, 1, 1), Metal.MTLSizeMake(32, 1, 1))
    enc.endEncoding()
reader, writer = q.commandBuffer(), q.commandBuffer()
launch(reader, pc, (a, b))           # encoded first, committed second: reads what `writer` wrote
launch(writer, pf, (a, sink))
writer.commit()
reader.commit()
reader.waitUntilCompleted()
print("ok", struct.unpack("<4I", bytes(b.contents().as_buffer(16))))
'''


def test_snapshot_written_by_a_command_buffer_committed_before_is_not_valid(tmp_path):
    p = tmp_path / "order.jsonl"
    reader = record([sys.executable, "-c", ORDER_PROG], p, env={"MTLREC_GPU_SNAPSHOT": "0"})[0]
    assert reader.kernel == "copy" and not reader.buffer(0).data_valid
    assert [m["why"] for m in load_meta(p) if m["phase"] == "invalid"] == ["GPU work committed before"]


# a kernel writes the indirect arguments of the next dispatch of its encoder
# (the CPU bytes say 1000 threadgroups until it runs); argv[1] is the encoder's dispatch type.
IND_PROG = '''import struct, sys
import Metal
SRC = """
#include <metal_stdlib>
using namespace metal;
kernel void set_args(device uint* args [[buffer(0)]], uint i [[thread_position_in_grid]]) {
    if (i == 0) { args[0] = 2; args[1] = 1; args[2] = 1; }
}
kernel void fill(device float* out [[buffer(0)]], uint i [[thread_position_in_grid]]) { out[i] = 1.0f; }
"""
dev = Metal.MTLCreateSystemDefaultDevice()
lib, err = dev.newLibraryWithSource_options_error_(SRC, None, None)
ps, err = dev.newComputePipelineStateWithFunction_error_(lib.newFunctionWithName_("set_args"), None)
pf, err = dev.newComputePipelineStateWithFunction_error_(lib.newFunctionWithName_("fill"), None)
args = dev.newBufferWithLength_options_(16, 0)
args.contents().as_buffer(12)[:] = struct.pack("<3I", 1000, 1000, 1000)    # until the GPU writes it
out = dev.newBufferWithLength_options_(256, 0)
q = dev.newCommandQueue()
cb = q.commandBuffer()
enc = cb.computeCommandEncoderWithDispatchType_(int(sys.argv[1]))
enc.setComputePipelineState_(ps)
enc.setBuffer_offset_atIndex_(args, 0, 0)
enc.dispatchThreads_threadsPerThreadgroup_(Metal.MTLSizeMake(1, 1, 1), Metal.MTLSizeMake(1, 1, 1))
enc.memoryBarrierWithScope_(Metal.MTLBarrierScopeBuffers)
enc.setComputePipelineState_(pf)
enc.setBuffer_offset_atIndex_(out, 0, 0)
enc.dispatchThreadgroupsWithIndirectBuffer_indirectBufferOffset_threadsPerThreadgroup_(args, 0, Metal.MTLSizeMake(32, 1, 1))
enc.endEncoding()
cb.commit()
cb.waitUntilCompleted()
print("ok", struct.unpack("<2f", bytes(out.contents().as_buffer(8))))
'''


@pytest.mark.parametrize("dispatch_type", [0, 1])
def test_gpu_written_indirect_arguments_are_copied(tmp_path, dispatch_type):
    p = tmp_path / "ind.jsonl"
    _, d = record([sys.executable, "-c", IND_PROG, str(dispatch_type)], p)
    assert (d.kernel, d.dispatch_kind, tuple(d.grid)) == ("fill", "threadgroups", (2, 1, 1))
    assert d.origin.endswith("indirect(resolved-on-gpu)") and d.buffer(0).exact()
    with_cpu_bytes = record([sys.executable, "-c", IND_PROG, str(dispatch_type)], p,
                            env={"MTLREC_GPU_SNAPSHOT": "0"})[1]
    assert with_cpu_bytes.dispatch_kind == "indirect"            # counted as not analysed


# executeCommandsInBuffer:indirectBuffer: whose range a kernel writes ((1, 1): command 1 only;
# the CPU bytes say (0, 3)); command 1 reads past `a` (argv: dispatch type, and "nobarrier" to
# leave out the barrier between the writer and the call).
ICB_RANGE_PROG = 'import struct, sys\nimport Metal\nSRC = """\n#include <metal_stdlib>\nusing namespace metal;\nkernel void set_range(device uint* r [[buffer(0)]], uint i [[thread_position_in_grid]]) {\n    if (i == 0) { r[0] = 1; r[1] = 1; }\n}\nkernel void ones(device float* out [[buffer(0)]], uint i [[thread_position_in_grid]]) { out[i] = 1.0f; }\nkernel void shift_oob(device const float* a [[buffer(0)]], device float* out [[buffer(1)]],\n                      uint i [[thread_position_in_grid]]) { out[i] = a[i + 1]; }\n"""\nN = 64\ndev = Metal.MTLCreateSystemDefaultDevice()\nlib, err = dev.newLibraryWithSource_options_error_(SRC, None, None)\ndef pso(name, icb=False):\n    d = Metal.MTLComputePipelineDescriptor.new()\n    d.setComputeFunction_(lib.newFunctionWithName_(name))\n    d.setSupportIndirectCommandBuffers_(icb)\n    p, err = dev.newComputePipelineStateWithDescriptor_options_reflection_error_(d, 0, None, None)\n    assert p is not None, err\n    return p\np_set, p_ones, p_oob = pso("set_range"), pso("ones", True), pso("shift_oob", True)\ndef buf(n, init=None):\n    b = dev.newBufferWithLength_options_(n, Metal.MTLResourceStorageModeShared)\n    if init is not None:\n        b.contents().as_buffer(n)[:len(init)] = init\n    return b\na = buf(N * 4, struct.pack(f"<{N}f", *range(N)))\nb = buf(N * 4)\nc = buf(N * 4)\nrng = buf(8, struct.pack("<2I", 0, 3))          # until the GPU writes it\ndesc = Metal.MTLIndirectCommandBufferDescriptor.new()\ndesc.setCommandTypes_(Metal.MTLIndirectCommandTypeConcurrentDispatch)\ndesc.setInheritBuffers_(False)\ndesc.setInheritPipelineState_(False)\ndesc.setMaxKernelBufferBindCount_(2)\nicb = dev.newIndirectCommandBufferWithDescriptor_maxCommandCount_options_(desc, 3, 0)\nG, T = Metal.MTLSizeMake(N, 1, 1), Metal.MTLSizeMake(32, 1, 1)\nfor i, (p, bufs) in enumerate(((p_ones, (b,)), (p_oob, (a, c)), (p_ones, (c,)))):\n    cmd = icb.indirectComputeCommandAtIndex_(i)\n    cmd.setComputePipelineState_(p)\n    for k, x in enumerate(bufs):\n        cmd.setKernelBuffer_offset_atIndex_(x, 0, k)\n    cmd.concurrentDispatchThreads_threadsPerThreadgroup_(G, T)\nq = dev.newCommandQueue()\ncb = q.commandBuffer()\nenc = cb.computeCommandEncoderWithDispatchType_(int(sys.argv[1]))\nenc.setComputePipelineState_(p_set)\nenc.setBuffer_offset_atIndex_(rng, 0, 0)\nenc.dispatchThreads_threadsPerThreadgroup_(Metal.MTLSizeMake(1, 1, 1), Metal.MTLSizeMake(1, 1, 1))\nif len(sys.argv) < 3:\n    enc.memoryBarrierWithScope_(Metal.MTLBarrierScopeBuffers)\nfor r in (a, b, c):\n    enc.useResource_usage_(r, Metal.MTLResourceUsageRead | Metal.MTLResourceUsageWrite)\nenc.executeCommandsInBuffer_indirectBuffer_indirectBufferOffset_(icb, rng, 0)\nenc.endEncoding()\ncb.commit()\ncb.waitUntilCompleted()\nprint("ok", struct.unpack("<2f", bytes(b.contents().as_buffer(8))), struct.unpack("<2f", bytes(c.contents().as_buffer(8))))\n'


@pytest.mark.parametrize("dispatch_type", [0, 1])
def test_gpu_written_icb_range_keeps_the_commands_that_ran(tmp_path, capsys, dispatch_type):
    """The range is copied on the GPU right before the call (format 2.3): only the command it
    holds is read, so the other two, which never ran, are not analysed."""
    p = tmp_path / "icbr.jsonl"
    ds = record([sys.executable, "-c", ICB_RANGE_PROG, str(dispatch_type)], p)
    assert [(d.kernel, d.origin.split()[1:]) for d in ds] == [
        ("set_range", []), ("shift_oob", ["icb(gpu-range", "cmd=1", "call=1)"])]
    assert gaps(p, ds) == []
    (t,) = load_traces(events_path(p)).values()
    assert [op.seq for op in t.ops if op.kind == "dispatch"] == [0, 2]
    assert any(op.kind == "icb_range" for op in t.ops)
    assert cli.main(["analyze", str(p), "--no-gpu"]) == FINDINGS
    out = capsys.readouterr().out
    assert "[DEFINITE] oob-read in shift_oob" in out and "2 launches recorded" in out


def test_gpu_written_icb_range_unordered_is_not_analysed(tmp_path):
    """In a concurrent encoder without a barrier the copy runs unordered with the writer: no
    command is known to have run, none is analysed, and the run is untrusted."""
    p = tmp_path / "icbr.jsonl"
    ds = record([sys.executable, "-c", ICB_RANGE_PROG, "1", "nobarrier"], p)
    assert [d.kernel for d in ds] == ["set_range"]
    (why,) = gaps(p, ds)
    assert "executeCommandsInBuffer call 1" in why and "unordered" in why
    (t,) = load_traces(events_path(p)).values()
    assert [op.seq for op in t.ops if op.kind == "dispatch"] == [0]
    assert any(op.kind == "icb_range" for op in t.ops)


# Metal 4 dispatch...WithIndirectBuffer: whose arguments a kernel writes (threadgroups (2, 1, 1)
# at 0; threads (40, 1, 1) by (8, 1, 1) at 16; the CPU bytes say 1000). argv: "barriers" orders
# the writer, both dispatches and their copies; "nobarrier" orders nothing; "encoders" writes in
# an earlier encoder and orders with a queue barrier, which the recorder does not follow.
M4_IND_PROG = 'import struct, sys, time\nimport Metal\nSRC = """\n#include <metal_stdlib>\nusing namespace metal;\nkernel void set_args(device uint* args [[buffer(0)]], uint i [[thread_position_in_grid]]) {\n    if (i == 0) { args[0] = 2; args[1] = 1; args[2] = 1; args[4] = 40; args[5] = 1; args[6] = 1; args[7] = 8; args[8] = 1; args[9] = 1; }\n}\nkernel void fill(device float* out [[buffer(1)]], uint i [[thread_position_in_grid]]) { out[i] = 1.0f; }\n"""\nmode = sys.argv[1]       # barrier | nobarrier | encoders\ndev = Metal.MTLCreateSystemDefaultDevice()\ncomp, err = dev.newCompilerWithDescriptor_error_(Metal.MTL4CompilerDescriptor.new(), None)\nld = Metal.MTL4LibraryDescriptor.new()\nld.setSource_(SRC)\nlib, err = comp.newLibraryWithDescriptor_error_(ld, None)\ndef pso(name):\n    fd = Metal.MTL4LibraryFunctionDescriptor.new()\n    fd.setName_(name)\n    fd.setLibrary_(lib)\n    pd = Metal.MTL4ComputePipelineDescriptor.new()\n    pd.setComputeFunctionDescriptor_(fd)\n    p, err = comp.newComputePipelineStateWithDescriptor_compilerTaskOptions_error_(pd, None, None)\n    assert p is not None, err\n    return p\nps, pf = pso("set_args"), pso("fill")\nargs = dev.newBufferWithLength_options_(48, 0)\nargs.contents().as_buffer(40)[:] = struct.pack("<10I", 1000, 1000, 1000, 0, 1000, 1000, 1000, 1, 1, 1)\nout = dev.newBufferWithLength_options_(4096, 0)\nq = dev.newMTL4CommandQueue()\nalloc = dev.newCommandAllocator()\natd = Metal.MTL4ArgumentTableDescriptor.new()\natd.setMaxBufferBindCount_(4)\nat, err = dev.newArgumentTableWithDescriptor_error_(atd, None)\nrs, err = dev.newResidencySetWithDescriptor_error_(Metal.MTLResidencySetDescriptor.new(), None)\nfor r in (args, out):\n    rs.addAllocation_(r)\nrs.commit()\nq.addResidencySet_(rs)\nev = dev.newSharedEvent()\ncb = dev.newCommandBuffer()\ncb.beginCommandBufferWithAllocator_(alloc)\nenc = cb.computeCommandEncoder()\nenc.setArgumentTable_(at)\nenc.setComputePipelineState_(ps)\nat.setAddress_atIndex_(args.gpuAddress(), 0)\nenc.dispatchThreads_threadsPerThreadgroup_(Metal.MTLSizeMake(1, 1, 1), Metal.MTLSizeMake(1, 1, 1))\nif mode == "encoders":\n    enc.endEncoding()\n    enc = cb.computeCommandEncoder()\n    enc.setArgumentTable_(at)\n    enc.barrierAfterQueueStages_beforeStages_visibilityOptions_(\n        Metal.MTLStageDispatch, Metal.MTLStageDispatch, Metal.MTL4VisibilityOptionDevice)\nelif mode in ("barrier", "barriers"):\n    enc.barrierAfterEncoderStages_beforeEncoderStages_visibilityOptions_(\n        Metal.MTLStageDispatch, Metal.MTLStageDispatch, Metal.MTL4VisibilityOptionDevice)\nenc.setComputePipelineState_(pf)\nat.setAddress_atIndex_(out.gpuAddress(), 1)\nenc.dispatchThreadgroupsWithIndirectBuffer_threadsPerThreadgroup_(args.gpuAddress(), Metal.MTLSizeMake(32, 1, 1))\nif mode == "barriers":\n    enc.barrierAfterEncoderStages_beforeEncoderStages_visibilityOptions_(\n        Metal.MTLStageDispatch, Metal.MTLStageDispatch, Metal.MTL4VisibilityOptionDevice)\nenc.dispatchThreadsWithIndirectBuffer_(args.gpuAddress() + 16)\nenc.endEncoding()\ncb.endCommandBuffer()\nq.commit_count_([cb], 1)\nq.signalEvent_value_(ev, 1)\nassert ev.waitUntilSignaledValue_timeoutMS_(1, 5000)\ntime.sleep(0.3)\no = struct.unpack("<1024f", bytes(out.contents().as_buffer(4096)))\nprint("ok", sum(1 for x in o if x == 1.0))\n'


@pytest.mark.parametrize("mode", ["barriers", "nobarrier", "encoders"])
def test_metal4_gpu_written_indirect_arguments(tmp_path, mode):
    p = tmp_path / "m4i.jsonl"
    ds = record([sys.executable, "-c", M4_IND_PROG, mode], p)
    got = [(d.dispatch_kind, tuple(d.grid), tuple(d.threads_per_threadgroup)) for d in ds[1:]]
    if mode == "barriers":
        assert got == [("threadgroups", (2, 1, 1), (32, 1, 1)), ("threads", (40, 1, 1), (8, 1, 1))]
        assert all(d.origin.endswith("indirect(resolved-on-gpu)") for d in ds[1:])
    else:                       # unordered with the writer or with each other: not analysed
        assert [k for k, _, _ in got] == ["indirect", "indirect"]


def test_metal4_live_cb_flush_uaf_and_allocator_reset(tmp_path):
    """Regression for D1: Metal 4 RecCB is tracked in g_live_cbs (exit flush emits `complete`),
    buffer_released does not crash calling -status on MTL4CommandBuffer (emits valid status >= 0),
    and premature MTL4CommandAllocator.reset emits `allocator_reset`."""
    import json
    prog = """\
import gc, Metal
SRC = '''
#include <metal_stdlib>
using namespace metal;
kernel void spin(device uint* out [[buffer(0)]], uint i [[thread_position_in_grid]]) {
    uint acc = i;
    for (uint k = 0; k < 200000; k++) acc = acc * 1664525u + 1013904223u;
    out[i] = acc;
}
'''
dev = Metal.MTLCreateSystemDefaultDevice()
comp, _ = dev.newCompilerWithDescriptor_error_(Metal.MTL4CompilerDescriptor.new(), None)
ld = Metal.MTL4LibraryDescriptor.new()
ld.setSource_(SRC)
lib, _ = comp.newLibraryWithDescriptor_error_(ld, None)
fd = Metal.MTL4LibraryFunctionDescriptor.new()
fd.setName_("spin")
fd.setLibrary_(lib)
pd = Metal.MTL4ComputePipelineDescriptor.new()
pd.setComputeFunctionDescriptor_(fd)
pso, _ = comp.newComputePipelineStateWithDescriptor_compilerTaskOptions_error_(pd, None, None)
q = dev.newMTL4CommandQueue()
alloc = dev.newCommandAllocator()
atd = Metal.MTL4ArgumentTableDescriptor.new()
atd.setMaxBufferBindCount_(2)
at, _ = dev.newArgumentTableWithDescriptor_error_(atd, None)
buf = dev.newBufferWithLength_options_(4096, 0)
rs, _ = dev.newResidencySetWithDescriptor_error_(Metal.MTLResidencySetDescriptor.new(), None)
rs.addAllocation_(buf)
rs.commit()
q.addResidencySet_(rs)
cb = dev.newCommandBuffer()
cb.beginCommandBufferWithAllocator_(alloc)
enc = cb.computeCommandEncoder()
enc.setArgumentTable_(at)
enc.setComputePipelineState_(pso)
at.setAddress_atIndex_(buf.gpuAddress(), 0)
enc.dispatchThreads_threadsPerThreadgroup_(Metal.MTLSizeMake(1024, 1, 1), Metal.MTLSizeMake(64, 1, 1))
enc.endEncoding()
cb.endCommandBuffer()
q.commit_count_([cb], 1)
# Trigger buffer_released while Metal 4 CB is committed (setPurgeableState exercises buffer_released safely)
buf.setPurgeableState_(Metal.MTLPurgeableStateVolatile)
# Immediately exit without explicit event wait: wait_committed must flush Metal 4 CB completion!
"""
    p = tmp_path / "m4_d1.jsonl"
    ds = record([sys.executable, "-c", prog], p, events=True)
    assert len(ds) == 1
    ev_path = Path(str(p) + ".events.jsonl")
    assert ev_path.is_file()
    evs = [json.loads(line) for line in ev_path.read_text().splitlines() if line.strip()]
    m4_cbs = [e["cb"] for e in evs if e.get("ev") == "cb" and e.get("mtl4")]
    assert m4_cbs, evs
    assert any(e.get("ev") == "complete" and e.get("cb") in m4_cbs for e in evs), evs
    rels = [e for e in evs if e.get("ev") == "release"]
    assert rels, evs
    assert all(p_entry[1] >= 0 for r in rels for p_entry in r["pending"]), rels


def test_d2_indirect_mutated_before_commit_and_private_buf_commit_order(tmp_path):
    """Regression for D2:
    1. CPU mutating an indirect args buffer between encode and commit invalidates the
       encode-time grid in both Python recording.py and Lean recread (no false OOB).
    2. Private buffer snapshots are added to commit recheck so an earlier-encoded CB
       committed before this CB invalidates the private buffer snapshot.
    """
    import json
    import subprocess

    from conftest import lean_bin

    prog = """\
import struct, Metal
SRC = '''
#include <metal_stdlib>
using namespace metal;
kernel void read_one(device const float* a [[buffer(0)]], device float* out [[buffer(1)]],
                     uint i [[thread_position_in_grid]]) {
    out[i] = a[i];
}
'''
dev = Metal.MTLCreateSystemDefaultDevice()
lib, err = dev.newLibraryWithSource_options_error_(SRC, None, None)
pso, err = dev.newComputePipelineStateWithFunction_error_(lib.newFunctionWithName_("read_one"), None)
q = dev.newCommandQueue()

# Case 1: indirect args start as (100, 1, 1) (would OOB 32-float buffers!), mutated to (1, 1, 1) before commit.
a = dev.newBufferWithLength_options_(32 * 4, Metal.MTLResourceStorageModeShared)
out = dev.newBufferWithLength_options_(32 * 4, Metal.MTLResourceStorageModeShared)
args = dev.newBufferWithLength_options_(12, Metal.MTLResourceStorageModeShared)
args.contents().as_buffer(12)[:] = struct.pack("<3I", 100, 1, 1)
cb = q.commandBuffer()
enc = cb.computeCommandEncoder()
enc.setComputePipelineState_(pso)
enc.setBuffer_offset_atIndex_(a, 0, 0)
enc.setBuffer_offset_atIndex_(out, 0, 1)
enc.dispatchThreadgroupsWithIndirectBuffer_indirectBufferOffset_threadsPerThreadgroup_(
    args, 0, Metal.MTLSizeMake(32, 1, 1))
enc.endEncoding()
# Mutate indirect args on CPU before commit so the actual GPU dispatch is in-bounds.
args.contents().as_buffer(12)[:] = struct.pack("<3I", 1, 1, 1)
cb.commit()
cb.waitUntilCompleted()

# Case 2: CB2 encodes reading private buffer FIRST (while pbuf is clean, taking an encode-time
# private_snapshot); THEN CB1 encodes a blit writing pbuf and commits BEFORE CB2 commits.
pbuf = dev.newBufferWithLength_options_(32 * 4, Metal.MTLResourceStorageModePrivate)
src = dev.newBufferWithLength_options_(32 * 4, Metal.MTLResourceStorageModeShared)
src.contents().as_buffer(32 * 4)[:] = struct.pack("<32f", *range(32))

cb2 = q.commandBuffer()
cenc = cb2.computeCommandEncoder()
cenc.setComputePipelineState_(pso)
cenc.setBuffer_offset_atIndex_(pbuf, 0, 0)
cenc.setBuffer_offset_atIndex_(out, 0, 1)
cenc.dispatchThreads_threadsPerThreadgroup_(Metal.MTLSizeMake(32, 1, 1), Metal.MTLSizeMake(32, 1, 1))
cenc.endEncoding()

cb1 = q.commandBuffer()
benc = cb1.blitCommandEncoder()
benc.copyFromBuffer_sourceOffset_toBuffer_destinationOffset_size_(src, 0, pbuf, 0, 32 * 4)
benc.endEncoding()

cb1.commit()
cb2.commit()
cb2.waitUntilCompleted()
"""
    p = tmp_path / "d2.jsonl"
    ds = record([sys.executable, "-c", prog], p, env={"MTLREC_SNAPSHOT_PRIVATE": "1"})
    assert len(ds) == 2
    d_ind, d_priv = ds
    # Case 1: indirect dispatch invalidated by commit recheck -> no false positive!
    assert d_ind.dispatch_kind == "indirect"
    assert tuple(d_ind.grid) == (0, 0, 0)
    assert "indirect(changed-before-commit)" in d_ind.origin
    # Case 2: private buffer snapshot invalidated because cb1 committed before cb2
    assert not d_priv.buffer(0).exact()
    # Verify Lean recread agrees on both!
    recread = lean_bin("recread") / "recread"
    r = subprocess.run([str(recread), "launches", str(p)], capture_output=True, text=True, check=True, timeout=120)
    rec_row = json.loads(r.stdout.strip())
    launches = rec_row["launches"]
    assert len(launches) == 2
    assert launches[0][3] == 0, launches[0]  # threadgroups == 0 after commit-time invalidation
    assert launches[1][3] == 1, launches[1]
    assert cli.main(["analyze", str(p), "--no-gpu"]) == 0


def test_d3_unbind_texture_and_vft_clears_stale_buffer_slot(tmp_path):
    """Regression for D3:
    1. setTexture:nil clears e->textures when no textures/samplers remain bound.
    2. setVisibleFunctionTable:atBufferIndex: clears stale buffer/bytes at that buffer index,
       and overwriting the slot with setBuffer: clears e->tables.
    """
    prog = """\
import Metal
SRC = '''
#include <metal_stdlib>
using namespace metal;
[[visible]] float f_id(float x) { return x + 1.0f; }
kernel void with_tex(texture2d<float, access::read> t [[texture(0)]],
                     device float* out [[buffer(0)]], uint i [[thread_position_in_grid]]) {
    out[i] = t.read(uint2(0, 0)).x;
}
kernel void plain(device float* out [[buffer(0)]], device float* extra [[buffer(1)]],
                  uint i [[thread_position_in_grid]]) {
    out[i] = extra[i];
}
kernel void with_vft(device float* out [[buffer(0)]],
                     visible_function_table<float(float)> tbl [[buffer(1)]],
                     uint i [[thread_position_in_grid]]) {
    out[i] = tbl[0](float(i));
}
'''
dev = Metal.MTLCreateSystemDefaultDevice()
lib, err = dev.newLibraryWithSource_options_error_(SRC, None, None)
p_tex, _ = dev.newComputePipelineStateWithFunction_error_(lib.newFunctionWithName_("with_tex"), None)
p_plain, _ = dev.newComputePipelineStateWithFunction_error_(lib.newFunctionWithName_("plain"), None)
lf = Metal.MTLLinkedFunctions.new()
f_id = lib.newFunctionWithName_("f_id")
lf.setFunctions_([f_id])
desc = Metal.MTLComputePipelineDescriptor.new()
desc.setComputeFunction_(lib.newFunctionWithName_("with_vft"))
desc.setLinkedFunctions_(lf)
p_vft, _ = dev.newComputePipelineStateWithDescriptor_options_reflection_error_(desc, 0, None, None)
tdesc = Metal.MTLVisibleFunctionTableDescriptor.new()
tdesc.setFunctionCount_(1)
vft = p_vft.newVisibleFunctionTableWithDescriptor_(tdesc)
vft.setFunction_atIndex_(p_vft.functionHandleWithFunction_(f_id), 0)

texd = Metal.MTLTextureDescriptor.texture2DDescriptorWithPixelFormat_width_height_mipmapped_(
    Metal.MTLPixelFormatR32Float, 4, 4, False)
tex = dev.newTextureWithDescriptor_(texd)
out = dev.newBufferWithLength_options_(16 * 4, Metal.MTLResourceStorageModeShared)
stale = dev.newBufferWithLength_options_(16 * 4, Metal.MTLResourceStorageModeShared)
G = Metal.MTLSizeMake(16, 1, 1)

q = dev.newCommandQueue()
cb = q.commandBuffer()
enc = cb.computeCommandEncoder()

# Dispatch 0: texture bound
enc.setComputePipelineState_(p_tex)
enc.setTexture_atIndex_(tex, 0)
enc.setBuffer_offset_atIndex_(out, 0, 0)
enc.dispatchThreads_threadsPerThreadgroup_(G, G)

# Unbind texture -> Dispatch 1 must NOT have textures-bound(unsupported)
enc.setTexture_atIndex_(None, 0)
enc.setComputePipelineState_(p_plain)
enc.setBuffer_offset_atIndex_(out, 0, 0)
enc.setBuffer_offset_atIndex_(stale, 0, 1)
enc.dispatchThreads_threadsPerThreadgroup_(G, G)

# Overwrite buffer(1) with VFT -> Dispatch 2 must NOT have stale buffer at index 1
enc.setComputePipelineState_(p_vft)
enc.setVisibleFunctionTable_atBufferIndex_(vft, 1)
enc.dispatchThreads_threadsPerThreadgroup_(G, G)

# Overwrite buffer(1) back with buffer -> Dispatch 3 must NOT have function-table(unsupported)
enc.setComputePipelineState_(p_plain)
enc.setBuffer_offset_atIndex_(stale, 0, 1)
enc.dispatchThreads_threadsPerThreadgroup_(G, G)

enc.endEncoding()
cb.commit()
cb.waitUntilCompleted()
"""
    p = tmp_path / "d3.jsonl"
    ds = record([sys.executable, "-c", prog], p)
    assert len(ds) == 4
    d_tex, d_plain1, d_vft, d_plain2 = ds
    assert "textures-bound(unsupported)" in d_tex.origin
    assert "textures-bound(unsupported)" not in d_plain1.origin
    assert "textures-bound(unsupported)" not in d_vft.origin
    assert [b.index for b in d_vft.buffers] == [0], d_vft.buffers
    assert "function-table" in d_vft.origin
    assert "function-table" not in d_plain2.origin
    assert [b.index for b in d_plain2.buffers] == [0, 1], d_plain2.buffers


