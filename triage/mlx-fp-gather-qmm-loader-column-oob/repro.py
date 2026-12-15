#!/usr/bin/env python3
"""MLX nvfp4 gather_qmm reads weights and scales past the tile's columns (N81's loader, gather kernels).

The gather kernels `fp_gather_qmm_t`, `fp_gather_qmm_n` and `fp_gather_qmm_rhs`
(mlx/backend/metal/kernels/fp_quantized.h) load the weight tile with
`QuantizedBlockLoader::load_safe`, which bounds the tile's rows only, never its columns (BUGS.md
N81). nvfp4 groups are 16 wide and the tiles 32, so with K % 32 == 16 (transpose=True) or
N % 32 == 16 (transpose=False) the last tile loads 16 columns that do not exist. Unlike
quantized_matmul, `fp_gather_qmm_t` stages bfloat16 weights as bfloat16 (not through
`Fp4HalfLoader`), so bfloat16 is affected too, and `fp_gather_qmm_rhs` (sorted indices) uses
the column-blind loader for every dtype and both transposes.

Two checks:
  A. wrong output: w and scales are expert views [:E] of an (E + 1)-expert quantized weight
     whose extra expert starts with an E4M3 NaN scale (0xFF). The last row of expert E - 1
     over-reads that scale; the zero-padded x times NaN gives NaN in its last output column on the
     GPU. The CPU reference (dequantize + matmul on the CPU stream) and the GPU on contiguous
     copies are finite.
  B. shader validation (child process, MTL_SHADER_VALIDATION=1): invalid loads in the gather
     kernels for K % 32 == 16 and N % 32 == 16; none for the aligned control (K = N = 64).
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

E = 4
CASES = ["gather_t_bf16_K48", "gather_n_f16_N48", "rhs_t_f32_K48", "rhs_n_bf16_N48", "control_K64_N64"]


def call(mx, x, wq, sc, transpose, sorted_rhs, rng, stream=None):
    """gather_qmm on the unsorted tiled path (8 x 40 rows) or the sorted rhs path (64 x 1 row)."""
    import numpy as np
    if sorted_rhs:
        rhs = mx.array(np.repeat(np.arange(E, dtype=np.uint32), x.shape[0] // E))
        return mx.gather_qmm(x, wq, sc, rhs_indices=rhs, transpose=transpose, mode="nvfp4",
                             sorted_indices=True, stream=stream), rhs
    rhs = mx.array((np.arange(x.shape[0]) % E).astype(np.uint32))
    lhs = mx.arange(x.shape[0], dtype=mx.uint32)
    return mx.gather_qmm(x, wq, sc, lhs_indices=lhs, rhs_indices=rhs, transpose=transpose, mode="nvfp4",
                         stream=stream), rhs


def inputs(mx, np, rng, K, N, transpose, dt, sorted_rhs, extra=0):
    w = mx.array(rng.standard_normal((E + extra, N, K) if transpose else (E + extra, K, N)).astype(np.float32))
    wq, sc = mx.quantize(w.astype(dt), mode="nvfp4")[:2]
    x = mx.array(rng.standard_normal((64, 1, K) if sorted_rhs else (8, 40, K)).astype(np.float32)).astype(dt)
    mx.eval(wq, sc, x)
    return x, wq, sc


def child():
    import mlx.core as mx
    import numpy as np
    rng = np.random.default_rng(3)
    for name, K, N, transpose, dt, sorted_rhs in (
            (CASES[0], 48, 64, True, mx.bfloat16, False), (CASES[1], 64, 48, False, mx.float16, False),
            (CASES[2], 48, 64, True, mx.float32, True), (CASES[3], 64, 48, False, mx.bfloat16, True)):
        x, wq, sc = inputs(mx, np, rng, K, N, transpose, dt, sorted_rhs)
        print(f"@@CASE {name}", file=sys.stderr, flush=True)
        mx.eval(call(mx, x, wq, sc, transpose, sorted_rhs, rng)[0])
        mx.synchronize()
        print(f"@@DONE {name}", file=sys.stderr, flush=True)
    print(f"@@CASE {CASES[4]}", file=sys.stderr, flush=True)
    for transpose in (True, False):
        for dt in (mx.float32, mx.bfloat16):
            for sorted_rhs in (True, False):
                x, wq, sc = inputs(mx, np, rng, 64, 64, transpose, dt, sorted_rhs)
                mx.eval(call(mx, x, wq, sc, transpose, sorted_rhs, rng)[0])
    mx.synchronize()
    print(f"@@DONE {CASES[4]}", file=sys.stderr, flush=True)


def check_a(mx, np):
    """NaN output columns on expert views whose next expert starts with a NaN scale."""
    rng = np.random.default_rng(0)
    out = []
    for K, N, transpose, dt, sorted_rhs in ((80, 96, True, mx.bfloat16, False), (80, 96, True, mx.float32, True)):
        x, wq, sc = inputs(mx, np, rng, K, N, transpose, dt, sorted_rhs, extra=1)
        scn = np.array(sc)
        scn[E, 0, 0] = 0xFF                  # E4M3 NaN, first scale of the expert after the view
        sc = mx.array(scn)
        wv, sv = wq[:E], sc[:E]              # expert views: row-contiguous, used without a copy
        y, rhs = call(mx, x, wv, sv, transpose, sorted_rhs, rng)
        yc, _ = call(mx, x, mx.array(np.array(wv)), mx.array(np.array(sv)), transpose, sorted_rhs, rng)
        wd = mx.dequantize(wv, sv, mode="nvfp4", dtype=mx.float32, stream=mx.cpu)
        with np.errstate(all="ignore"):    # spurious Accelerate matmul warnings
            ref = np.matmul(np.array(x.astype(mx.float32)), np.swapaxes(np.array(wd), -1, -2)[np.array(rhs)])
        cols = lambda a: sorted(set(np.argwhere(np.isnan(np.array(a.astype(mx.float32))))[:, -1].tolist()))
        nan = {"gpu": cols(y), "gpu_copies": cols(yc), "cpu_ref": cols(mx.array(ref))}
        tag = f"{'sorted' if sorted_rhs else 'unsorted'} {dt} K={K} N={N}"
        print(f"A: {tag}: NaN output columns: GPU on views {nan['gpu']}, GPU on copies {nan['gpu_copies']}, "
              f"CPU reference {nan['cpu_ref']}")
        out.append(bool(nan["gpu"]) and not nan["gpu_copies"] and not nan["cpu_ref"])
    return any(out)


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
    b = [c for c in CASES[:4] if any("nvfp4_gather_qmm_" in k for k, _, _ in hits[c])]
    b_ok = bool(b) and not hits[CASES[4]]
    reproduced(a or b_ok, observed=f"A (NaN from the over-read scale): {a}; B (invalid loads): {b}, "
                                   f"control clean = {not hits[CASES[4]]}",
               expected="finite GPU output equal to the CPU reference, no shader-validation error")


if __name__ == "__main__":
    if "--child" in sys.argv:
        child()
    else:
        main()
