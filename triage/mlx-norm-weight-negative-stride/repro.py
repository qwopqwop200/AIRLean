# MLX: mx.fast.rms_norm / mx.fast.layer_norm on the Metal GPU with a weight or bias that is a
# reversed view (negative stride, e.g. w[::-1]) return wrong values: every element except the
# first reads the weight/bias ~16 GB past the buffer (Metal shader validation: "Invalid load ...
# at offset 17179869192"); on this machine the load returns 0. The input gradient is wrong too.
# The CPU stream and the GPU with mx.contiguous(w) are correct. normalization.cpp passes
# uint32_t w_stride = w.strides()[0] (-1 -> 4294967295) and the kernels index w[w_stride * i].
# Exit status (airlean/repro/contract.py): 1 if the GPU with the reversed view differs from the CPU
# stream while the GPU with a contiguous copy agrees with it.
import pathlib, sys
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[2]))
try:
    from airlean.repro.contract import need, reproduced
except ImportError as e:   # not run from an AIRLean checkout: exit 2, never 1
    print(f"CANNOT RUN: {e}", flush=True)
    sys.exit(2)

mx = need("mlx.core")
import numpy as np

print("mlx", mx.__version__)
x = mx.array(np.arange(1, 9, dtype=np.float32).reshape(2, 4))
w = mx.array(np.array([1.0, 2.0, 3.0, 4.0], np.float32))[::-1]     # [4, 3, 2, 1], stride -1
wc = mx.contiguous(w)
bad = []
for name, f in [("rms_norm(x, w)", lambda w, s: mx.fast.rms_norm(x, w, 1e-5, stream=s)),
                ("layer_norm(x, w, None)", lambda w, s: mx.fast.layer_norm(x, w, None, 1e-5, stream=s)),
                ("layer_norm(x, None, b=w)", lambda w, s: mx.fast.layer_norm(x, None, w, 1e-5, stream=s))]:
    cpu = np.array(f(w, mx.cpu))
    gpu = np.array(f(w, mx.gpu))
    gpu_c = np.array(f(wc, mx.gpu))
    print(f"{name}:\n  cpu              {cpu[0].round(4).tolist()}\n  gpu (w[::-1])    {gpu[0].round(4).tolist()}"
          f"\n  gpu (contiguous) {gpu_c[0].round(4).tolist()}\n  max |gpu - cpu| = {np.abs(gpu - cpu).max():.4g}")
    if np.abs(gpu - cpu).max() > 1e-3 and np.abs(gpu_c - cpu).max() < 1e-4:
        bad.append(f"{name} gpu row 0 {gpu[0].astype(float).round(4).tolist()} vs cpu {cpu[0].astype(float).round(4).tolist()}")
g = mx.grad(lambda x, w: (mx.fast.rms_norm(x, w, 1e-5) * mx.arange(4)).sum())
print("rms_norm d/dx max |gpu(w[::-1]) - gpu(contiguous)| =",
      float(mx.abs(g(x, w) - g(x, wc)).max()))
reproduced(bool(bad), observed="; ".join(bad) or "gpu with w[::-1] equals cpu",
           expected="gpu with w[::-1] equal to the cpu stream and to the gpu with a contiguous copy")
