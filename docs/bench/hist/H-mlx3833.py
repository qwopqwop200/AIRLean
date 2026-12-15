# https://github.com/ml-explore/mlx/pull/3833 : two metal_kernel objects with the same name but different source in one eval must each run their own code (PR's test_custom_kernel_same_name_different_source_one_eval)
import sys

import numpy as np
import mlx.core as mx

mx.set_default_device(mx.gpu)


def call_kernel(a, source):
    kernel = mx.fast.metal_kernel(
        name="dup_name", input_names=["inp"], output_names=["out"], source=source
    )
    return kernel(
        inputs=[a],
        grid=(a.size, 1, 1),
        threadgroup=(a.size, 1, 1),
        output_shapes=[a.shape],
        output_dtypes=[a.dtype],
        stream=mx.gpu,
    )[0]


try:
    an = np.arange(32, dtype=np.float32)
    a = mx.array(an)
    out_a = call_kernel(a, "uint e = thread_position_in_grid.x; out[e] = inp[e] * 2.0f;")
    out_b = call_kernel(a, "uint e = thread_position_in_grid.x; out[e] = inp[e] + 100.0f;")
    mx.eval(out_a, out_b)
    ok_a = np.array_equal(np.array(out_a), an * 2.0)
    ok_b = np.array_equal(np.array(out_b), an + 100.0)
except Exception as e:
    print(f"BUG: exception {type(e).__name__}: {(str(e).strip().splitlines() or [''])[0][:200]}")
    sys.exit(1)
if not (ok_a and ok_b):
    print(f"BUG: same-name custom kernels collided: out_a ok={ok_a} out_b ok={ok_b} out_b[:3]={np.array(out_b)[:3].tolist()}")
    sys.exit(1)
print("OK: same-name custom kernels ran their own source")
