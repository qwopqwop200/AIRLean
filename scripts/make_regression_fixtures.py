#!/usr/bin/env python3
"""Rebuild tests/fixtures/regress/ (developer tool; the fixtures are committed).

For each known upstream bug (BUGS.md section B) this keeps ONE recorded dispatch and the
single-kernel AIR of the buggy and the fixed kernel:
  <id>.dispatch.jsonl.gz   the Dispatch (large input snapshots dropped where the bug does not
                           depend on the data: the interpreter then generates tainted data, and a
                           finding still reaches DEFINITE only if the faulting address/branch
                           does not depend on it)
  <id>.buggy.ll.gz         the kernel as shipped (extracted from the library's .metallib)
  <id>.fixed.ll.gz         the kernel from the fixed sources (MLX HEAD, or PyTorch's patched
                           Quantized.metal), extracted the same way
  manifest.json            what each test expects

Inputs (only on the machine that recorded them):
  out/regress/{mlx,torch}/*.jsonl  (or out/recordings/regress/...)   `airlean dev regress`
  the installed mlx.metallib, PyTorch's metallib saved in out/regress/torch/libs/
  MLX HEAD AIR (`airlean setup --mlx-air head`)
  a recording of softmax_many_rows with MLX 0.32.5 (--mlx0325-softmax PATH)
  tests/fixtures/regress/src/torch_int8pack/ (PyTorch 2.9.1 Quantized.metal and the fixed one)

usage: python scripts/make_regression_fixtures.py --mlx0325-softmax REC.jsonl
"""
from __future__ import annotations

import argparse
import gzip
import json
import shutil
import sys
import tempfile
from pathlib import Path

REPO = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(REPO))

from airlean.air.compile import compile_ll_to_metallib, compile_metal, ll_from_metallib  # noqa: E402
from airlean.dispatch import Dispatch  # noqa: E402
from airlean.engine.pipeline import AirIndex  # noqa: E402
from airlean.paths import find_recording, mlx_air_dir  # noqa: E402

FX = REPO / "tests" / "fixtures" / "regress"
TORCH_SRC = FX / "src" / "torch_int8pack"

# id, upstream ref, lib, recording name, seq, buffers whose data is dropped, expected kinds,
# fixed source ('head' | 'torch-fix' | None), slow, note
CASES = [
    ("mlx4772_layer_norm", "ml-explore/mlx#4772", "mlx", "layer_norm_short_rows", 13, [],
     ["oob-write"], "head", False, "layer_norm fill loop writes past a thread-local array"),
    ("mlx4740_fft", "ml-explore/mlx#4740", "mlx", "fft_partial_threadgroup", 0, [],
     ["oob-read", "oob-write"], "head", False, "FFT partial threadgroup reads/writes past the buffer"),
    ("mlx4430_strided_scan", "ml-explore/mlx#4430", "mlx", "cumsum_sliced_axis", 3, [],
     ["oob-read", "oob-write"], None, False,
     "strided scan on a sliced axis; the kernel signature changed at HEAD, so no fixed twin"),
    ("mlx4750_conv1d_flip", "ml-explore/mlx#4750", "mlx", "conv1d_large_filter_input_grad", 4, [1],
     ["oob-read"], "head", False, "flipped bounds check in the large-filter conv loader"),
    ("mlx4653_conv2d_out_channels", "ml-explore/mlx#4653", "mlx", "conv2d_partial_out_channels", 20,
     [0, 2], ["oob-read"], "head", False, "conv2d partial output-channel tile reads past the weights"),
    ("mlx4807_sort_partition", "ml-explore/mlx#4807", "mlx", "sort_multiblock_rows", 11, [1, 2],
     ["race"], "head", False, "multi-block sort partition row stride != merge row stride"),
    ("mlx4717_grid_limit", "ml-explore/mlx#4717", "mlx", "softmax_many_rows", 1, [],
     ["launch-limit"], "mlx0325-launch", False, "grid > 2^32 threads silently truncated"),
    ("torch207900_int8pack_race", "pytorch/pytorch#207900", "torch", "int8pack_mm_large_m", 4, [],
     ["race"], "torch-fix", False, "_weight_int8pack_mm large-M kernel misses two barriers"),
]


# Threadgroups the fast test runs (the bug shows in every threadgroup; the full launch is
# exercised by the `slow` variant of the test).
TG_SAMPLE = {"mlx4653_conv2d_out_channels": [[0, 0, 0]], "torch207900_int8pack_race": [[0, 0, 0]]}


def load_seq(path: Path, seq: int) -> Dispatch:
    with open(path) as f:
        for line in f:
            if json.loads(line)["seq"] == seq:
                return Dispatch.from_json(line)
    raise KeyError(f"seq {seq} not in {path}")


def gz_write(path: Path, data: bytes) -> None:
    with gzip.GzipFile(path, "wb", mtime=0) as f:   # reproducible bytes
        f.write(data)


def ll_bytes(path: Path) -> bytes:
    """Kernel IR with the (temp-path) ModuleID line normalised, so rebuilds are byte-identical."""
    lines = path.read_text().splitlines(keepends=True)
    if lines and lines[0].startswith("; ModuleID"):
        lines[0] = f"; ModuleID = '{path.stem.rsplit('_', 1)[0]}'\n"
    return "".join(lines).encode()


def extract_from_ll(ll: Path, kernel: str, work: Path) -> Path:
    lib = compile_ll_to_metallib(ll, work / (ll.stem + ".metallib"), verify_load=False)
    return ll_from_metallib(lib, kernel, out_dir=work)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--mlx0325-softmax", required=True,
                    help="recording of the softmax_many_rows workload made with MLX 0.32.5")
    a = ap.parse_args()
    FX.mkdir(parents=True, exist_ok=True)
    head = AirIndex([mlx_air_dir("head")])
    work = Path(tempfile.mkdtemp(prefix="mlfx_"))
    manifest = []
    for cid, ref, lib, rec, seq, strip, kinds, fixed, slow, note in CASES:
        d = load_seq(find_recording("regress", lib, f"{rec}.jsonl"), seq)
        for b in d.buffers:
            if b.index in strip:
                b.data, b.data_valid = None, False
        d.origin = f"regress:{lib}:{rec} seq {seq}"
        lib_path = d.library_path
        d.library_path = None       # tests give the code explicitly
        entry = dict(id=cid, upstream=ref, lib=lib, kernel=d.kernel, expect=kinds, slow=slow,
                     note=note, dispatch=f"{cid}.dispatch.jsonl.gz", stripped_buffers=strip)
        if cid in TG_SAMPLE:
            entry["tg_sample"] = TG_SAMPLE[cid]
        gz_write(FX / entry["dispatch"], (d.to_json() + "\n").encode())
        if "launch-limit" in kinds:
            ds = [x for x in map(Dispatch.from_json, open(a.mlx0325_softmax))
                  if x.kernel == d.kernel]
            for x in ds:
                x.library_path, x.origin = None, "mlx 0.32.5 " + x.origin
                for b in x.buffers:
                    b.data, b.data_valid = None, False
            entry["fixed_dispatches"] = f"{cid}.fixed.dispatch.jsonl.gz"
            gz_write(FX / entry["fixed_dispatches"], "".join(x.to_json() + "\n" for x in ds).encode())
            manifest.append(entry)
            continue
        buggy = ll_from_metallib(lib_path, d.kernel, out_dir=work)
        entry["buggy_ll"] = f"{cid}.buggy.ll.gz"
        gz_write(FX / entry["buggy_ll"], ll_bytes(buggy))
        fixed_ll = None
        if fixed == "head":
            fixed_ll = extract_from_ll(head.find(d.kernel), d.kernel, work)
        elif fixed == "torch-fix":
            src = compile_metal(TORCH_SRC / "Quantized_fixed.metal", include_dirs=[TORCH_SRC], out_dir=work)
            fixed_ll = extract_from_ll(src, d.kernel, work)
        if fixed_ll is not None:
            entry["fixed_ll"] = f"{cid}.fixed.ll.gz"
            gz_write(FX / entry["fixed_ll"], ll_bytes(fixed_ll))
        manifest.append(entry)
        print(cid, d.kernel, "fixed" if fixed_ll else "no fixed twin", flush=True)
    (FX / "manifest.json").write_text(json.dumps(manifest, indent=1) + "\n")
    shutil.rmtree(work, ignore_errors=True)
    total = sum(p.stat().st_size for p in FX.rglob("*") if p.is_file())
    print(f"wrote {FX} ({total / 1e6:.2f} MB)")


if __name__ == "__main__":
    main()
