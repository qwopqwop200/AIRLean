#!/usr/bin/env python3
"""mlx-lm's Mamba2 decode kernel (`ssm_kernel`, mlx_lm/models/ssm.py) ignores state sizes that are
not a multiple of 32.

`ssm_update_kernel` runs one SIMD group of 32 threads per (head, value row) and gives each lane
`n_per_t = Ds / 32` state elements (integer division). `ssm_update` takes the kernel for every
single-token decode step on the GPU and checks nothing about Ds. When Ds % 32 != 0 the last
Ds % 32 state elements of each row are never read or written: their part of the output is lost and
`state_out` keeps whatever the new buffer held (uninitialised memory). Ds < 32 (n_per_t = 0) drops
the whole state. The sibling `gated_delta_update` guards the same pattern (`Dk % 32 != 0` ->
ops fallback); `ssm_update` has no such guard. Real checkpoints with such state sizes exist, e.g.
yujiepan/mamba2-tiny-random (state_size 8) and onnx-internal-testing/tiny-random-NemotronHForCausalLM
(ssm_state_size 16).

Reference: `ssm_attn` (the ops path mlx-lm itself uses for prefill and on the CPU) on the CPU
stream. Control: Ds = 64 on the same path must agree.

Exit status (airlean/repro/contract.py): 1 = the GPU decode step is wrong for Ds in {16, 48} while
the Ds = 64 control is right; 0 = not reproduced; 2 = cannot run.
"""
import pathlib
import sys

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[2]))
try:
    from airlean.repro.contract import need, reproduced
except ImportError as e:   # not run from an AIRLean checkout: exit 2, never 1
    print(f"CANNOT RUN: {e}", flush=True)
    sys.exit(2)

mx = need("mlx.core")
mlx_lm = need("mlx_lm")
from mlx_lm.models import ssm  # noqa: E402

print(f"mlx {mx.__version__}, mlx-lm {mlx_lm.__version__}")
mx.random.seed(0)
b, h, d, g = 2, 4, 16, 2
err = {}
for ds in (64, 16, 48):
    x = mx.random.normal((b, 1, h, d))
    A_log = mx.random.normal((h,)) * 0.5
    B = mx.random.normal((b, 1, g, ds))
    C = mx.random.normal((b, 1, g, ds))
    D = mx.random.normal((h,))
    dt = mx.random.normal((b, 1, h))
    dt_bias = mx.random.normal((h,))
    state = mx.random.normal((b, h, d, ds))
    with mx.stream(mx.gpu):
        y, s = ssm.ssm_update(x, A_log, B, C, D, dt, dt_bias, state)    # one decode step: the kernel
    with mx.stream(mx.cpu):
        y_ref, s_ref = ssm.ssm_attn(x, A_log, B, C, D, dt, dt_bias, state)
    ey = mx.abs(y - y_ref).max().item()
    es = mx.abs(s - s_ref).max().item()
    err[ds] = max(ey, es)
    print(f"state size {ds:3d}: max |gpu - ref| output {ey:.3g}, new state {es:.3g}")
bad = [ds for ds in (16, 48) if err[ds] > 1e-2]
reproduced(bad == [16, 48] and err[64] < 1e-3,
           observed=f"wrong for state sizes {bad}; control (64) error {err[64]:.3g}",
           expected="GPU decode step equal to ssm_attn on the CPU (error < 1e-3) for every state size")
