"""Replay repro.py's depthwise_conv_1d dispatch (recorded with MLX 0.32.5, exact snapshot inputs)
with the shipped 0.32.5 kernel and with MLX main's kernel (out/air/mlx-head, see COMMIT).
Main's kernel (PR #4962) takes three more setBytes arguments, so main's launch is emulated as
main's host code (conv.cpp depthwise_conv_1D_gpu) issues it: buffer(5) in_size = L,
buffer(6) padding = padding_lo = 0, buffer(7) flip = false. Grid/threadgroup are unchanged on main.

Run from the repo root:  .venv/bin/python triage/mlx-depthwise-conv1d-high-padding/head_replay.py
"""
import copy
import struct
import tempfile
from pathlib import Path

import numpy as np

from airlean.dispatch import BytesBinding
from airlean.gpucheck import check_dispatches
from airlean.pipeline import AirIndex
from airlean.record.recorder import record

HERE = Path(__file__).resolve().parent
L = 8
EXP_B0 = [3.0, 3.0, 3.0, 3.0, 3.0, 3.0, 2.0, 1.0]
with tempfile.TemporaryDirectory() as td:
    ds = record(["out/venvs/mlx0325/bin/python", str(HERE / "repro.py")], Path(td) / "r.jsonl",
                snapshot=True, check=False)
    ds = [d for d in ds if d.kernel.startswith("depthwise_conv_1d")][:1]   # the GPU stream call
    head = AirIndex([Path("out/air/mlx-head/ll")])
    commit = Path("out/air/mlx-head/COMMIT").read_text().strip()
    dm = copy.deepcopy(ds[0])
    dm.bytes_args = list(dm.bytes_args) + [BytesBinding(5, struct.pack("<i", L)),
                                           BytesBinding(6, struct.pack("<i", 0)),
                                           BytesBinding(7, struct.pack("<?", False))]
    for tag, d, cf in (("shipped 0.32.5", ds[0], None),
                       (f"main {commit}", dm, lambda d: str(head.find(d.kernel)))):
        for validate in (False, True):
            r = check_dispatches([d], validate=validate, dedupe=False, code_for=cf, keep_outputs=not validate)[0]
            if not validate:
                out = np.frombuffer(r.outputs[2], np.float32).reshape(2, L, 4)
                print(f"{tag:16s} {d.kernel}: status={r.status} exact_inputs={r.inputs_exact} "
                      f"batch0 ch0 = {out[0, :, 0].tolist()} (expected {EXP_B0})")
            else:
                msgs = [getattr(f, 'message', str(f)) for f in r.findings] or r.messages
                print(f"{tag:16s} shader validation: status={r.status} {msgs[:1]}")
