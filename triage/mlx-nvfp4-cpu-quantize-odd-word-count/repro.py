#!/usr/bin/env python3
"""MLX nvfp4 quantize / dequantize on the CPU stream raise when rows * K is not a multiple of 32.

The fallback in `mlx/ops.cpp` (`fp_quantize`, used by the CPU stream) packs the 4-bit codes with
`reshape(wq, {-1, 4, 8})`, which needs the element count to be a multiple of 32. nvfp4 groups are
16 wide, so K = 16 with one row, or K = 48 with an odd row count, are valid inputs: the GPU stream
quantizes them. The CPU stream raises "[reshape] Cannot reshape array of size 144 into shape
(4,4,8)" (dequantize likewise).

Exit status (airlean/repro/contract.py): 1 = the CPU stream raises on a shape the GPU accepts;
0 = both streams agree; 2 = cannot run.
"""
import pathlib
import sys

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[2]))
try:
    from airlean.repro.contract import cannot_run, need, reproduced
except ImportError as e:   # not run from an AIRLean checkout: exit 2, never 1
    print(f"CANNOT RUN: {e}", flush=True)
    sys.exit(2)


def main():
    mx = need("mlx.core")
    import numpy as np
    print(f"mlx {mx.__version__}")
    rng = np.random.default_rng(0)
    bad = []
    for shape in ((1, 16), (3, 48), (2, 48)):      # (2, 48): 96 elements, the control
        w = mx.array(rng.standard_normal(shape).astype(np.float32))
        wq, sc = mx.quantize(w, mode="nvfp4", stream=mx.gpu)[:2]
        gpu = np.array(mx.dequantize(wq, sc, mode="nvfp4", dtype=mx.float32, stream=mx.gpu))
        res = {}
        for name, f in (("quantize", lambda: mx.quantize(w, mode="nvfp4", stream=mx.cpu)[:2]),
                        ("dequantize", lambda: mx.dequantize(wq, sc, mode="nvfp4", dtype=mx.float32, stream=mx.cpu))):
            try:
                out = f()
                mx.eval(out)
                if name == "quantize":
                    same = all(np.array_equal(np.array(a), np.array(b)) for a, b in zip(out, (wq, sc)))
                else:
                    same = np.array_equal(np.array(out), gpu)
                res[name] = "equal to the GPU" if same else "differs from the GPU"
            except Exception as e:   # the symptom
                res[name] = f"raises: {e}"
        print(f"{shape}: CPU quantize {res['quantize']}; CPU dequantize {res['dequantize']}")
        if any(v.startswith("raises") for v in res.values()):
            bad.append(shape)
    if (2, 48) in bad:
        cannot_run("the control shape (2, 48) fails too: this run says nothing about the element count")
    reproduced(bool(bad), observed=f"shapes the CPU stream rejects: {bad}",
               expected="the CPU stream quantizes and dequantizes every shape the GPU stream accepts")


if __name__ == "__main__":
    main()
