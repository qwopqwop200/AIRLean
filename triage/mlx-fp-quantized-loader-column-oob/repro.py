#!/usr/bin/env python3
"""MLX nvfp4 quantized_matmul reads weights and scales past the tile's columns (qmm_t / qmm_n).

`QuantizedBlockLoader::load_safe` (mlx/backend/metal/kernels/fp_quantized.h) bounds only the
tile's rows (`bi >= src_tile_dim.y`), never its columns (`src_tile_dim.x`). nvfp4 groups are 16
wide and the tiles 32, so with K % 32 == 16 (transpose=True, float32: the half/bfloat16 types use
`Fp4HalfLoader`, which checks both) or N % 32 == 16 (transpose=False, every type) the last tile
loads 16 columns that do not exist: past the end of `w` and `scales` for the last row.

Two checks:
  A. wrong output: float32, K = 80, w and scales row views [:96] of a 97-row quantized weight whose
     97th row starts with an E4M3 NaN scale (0xFF). The over-read picks up that scale and the
     zero-padded x times NaN gives NaN in output column 95 on the GPU; the CPU stream and the GPU
     on contiguous copies are finite.
  B. shader validation (child process, MTL_SHADER_VALIDATION=1): invalid loads for
     qmm_t float32 K = 48 and qmm_n float16 N = 16; none for the aligned control (K = N = 64).
Exit status (airlean/repro/contract.py): 1 = A or B shows the over-read (B's control clean);
0 = neither; 2 = cannot run.
"""
import os
import pathlib
import re
import subprocess
import sys

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[2]))
try:
    from airlean.repro.contract import cannot_run, need, reproduced
except ImportError as e:   # not run from an AIRLean checkout: exit 2, never 1
    print(f"CANNOT RUN: {e}", flush=True)
    sys.exit(2)

CASES = ["qmm_t_f32_K48", "qmm_n_f16_N16", "control_K64_N64"]


def child():
    import mlx.core as mx
    import numpy as np
    rng = np.random.default_rng(3)

    def run(name, M, N, K, transpose, dt):
        w = mx.array(rng.standard_normal((N, K) if transpose else (K, N)).astype(np.float32)).astype(dt)
        wq, s = mx.quantize(w, mode="nvfp4")[:2]
        x = mx.array(rng.standard_normal((M, K)).astype(np.float32)).astype(dt)
        mx.eval(x, wq, s)
        print(f"@@CASE {name}", file=sys.stderr, flush=True)
        y = mx.quantized_matmul(x, wq, s, transpose=transpose, mode="nvfp4")
        mx.eval(y)
        mx.synchronize()
        print(f"@@DONE {name}", file=sys.stderr, flush=True)

    run(CASES[0], 40, 64, 48, True, mx.float32)
    run(CASES[1], 40, 16, 64, False, mx.float16)
    run(CASES[2], 40, 64, 64, True, mx.float32)
    run(CASES[2], 40, 64, 64, False, mx.float16)


def check_a(mx, np):
    rng = np.random.default_rng(0)
    K, N, M = 80, 96, 40
    wq, sc = mx.quantize(mx.array(rng.standard_normal((N + 1, K)).astype(np.float32)), mode="nvfp4")[:2]
    scn = np.array(sc)
    scn[N, 0] = 0xFF                      # E4M3 NaN, first scale of the row after the view
    sc = mx.array(scn)
    wv, sv = wq[:N], sc[:N]               # row views: row-contiguous, used without a copy
    x = mx.array(rng.standard_normal((M, K)).astype(np.float32))
    nan = {}
    for name, st in (("gpu", mx.gpu), ("cpu", mx.cpu)):
        y = np.array(mx.quantized_matmul(x, wv, sv, transpose=True, mode="nvfp4", stream=st))
        nan[name] = sorted(set(np.argwhere(np.isnan(y))[:, 1].tolist()))
    y = np.array(mx.quantized_matmul(x, mx.array(np.array(wv)), mx.array(np.array(sv)), transpose=True, mode="nvfp4"))
    nan["gpu_copies"] = sorted(set(np.argwhere(np.isnan(y))[:, 1].tolist()))
    print(f"A: NaN output columns: GPU on views {nan['gpu']}, CPU {nan['cpu']}, GPU on copies {nan['gpu_copies']}")
    return bool(nan["gpu"]) and not nan["cpu"] and not nan["gpu_copies"]


def main():
    mx = need("mlx.core")
    import numpy as np
    print(f"mlx {mx.__version__}")
    a = check_a(mx, np)
    env = dict(os.environ, MTL_SHADER_VALIDATION="1", MTL_DEBUG_LAYER="1",
               MTL_DEBUG_LAYER_ERROR_MODE="nslog", MTL_SHADER_VALIDATION_REPORT_TO_STDERR="1")
    p = subprocess.run([sys.executable, os.path.abspath(__file__), "--child"], env=env,
                       capture_output=True, text=True, timeout=600)
    cur, hits, done = None, {c: [] for c in CASES}, set()
    lines = p.stderr.splitlines()
    for i, ln in enumerate(lines):
        m = re.match(r"@@CASE (\S+)", ln)
        if m:
            cur = m.group(1)
            continue
        if ln.startswith("@@DONE"):
            done.add(ln.split()[1])
            cur = None
            continue
        m = re.search(r"Invalid load in .* at offset (\d+), executing compute function: \"(\S+)\"", ln)
        if m and cur:
            buf = next((re.search(r"length:(\d+)", x).group(1) for x in lines[i + 1:i + 4] if "length:" in x), "?")
            hits[cur].append((m.group(2), int(m.group(1)), buf))
    for c in CASES:
        h = hits[c]
        print(f"B: {c}: " + (f"{len(h)} invalid load(s); first: offset {h[0][1]} in an MTLBuffer of length "
                             f"{h[0][2]} in {h[0][0]}" if h else "no shader-validation error"))
    if p.returncode != 0:
        print(p.stderr[-3000:])
    if set(CASES) - done:
        cannot_run(f"child exit status {p.returncode}; cases not finished: {sorted(set(CASES) - done)}")
    b = [c for c in CASES[:2] if any("nvfp4_qmm_" in k for k, _, _ in hits[c])]
    b_ok = bool(b) and not hits[CASES[2]]
    reproduced(a or b_ok, observed=f"A (NaN from the over-read scale): {a}; B (invalid loads): {b}, "
                                   f"control clean = {not hits[CASES[2]]}",
               expected="finite GPU output equal to the CPU stream, no shader-validation error")


if __name__ == "__main__":
    if "--child" in sys.argv:
        child()
    else:
        main()
