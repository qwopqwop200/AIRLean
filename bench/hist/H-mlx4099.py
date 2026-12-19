# https://github.com/ml-explore/mlx/pull/4099 : slice_update with an array start produced in the previous command buffer must not read a stale start (Python port of the PR's C++ regression from #3880; repeated)
import os
import sys

os.environ.setdefault("MLX_MAX_OPS_PER_BUFFER", "0")  # the issue's command-buffer split; PR says default limits fail too

import mlx.core as mx

mx.set_default_device(mx.gpu)

TRIALS = 5
fails = 0
try:
    source = mx.ones((2, 1 << 26), dtype=mx.int32)  # 512 MiB, widens the window
    mx.eval(source)
    for t in range(TRIALS):
        target = mx.zeros((4, 4), dtype=mx.int32)
        update = mx.full((1, 1), 7, dtype=mx.int32)
        mx.eval(target, update)
        recycled = mx.zeros((2,), dtype=mx.int32)
        mx.eval(recycled)
        del recycled
        start = mx.max(source, axis=1)  # == [1, 1], donated to the offset
        out = mx.slice_update(target, update, start, axes=(0, 1))
        del start
        v11 = out[1, 1].item()
        v00 = out[0, 0].item()
        if v11 != 7 or v00 != 0:
            fails += 1
except Exception as e:
    print(f"BUG: exception {type(e).__name__}: {(str(e).strip().splitlines() or [''])[0][:200]}")
    sys.exit(1)
if fails:
    print(f"BUG: dynamic slice_update used a stale start in {fails}/{TRIALS} trials")
    sys.exit(1)
print(f"OK: dynamic slice_update wrote at the right start in {TRIALS}/{TRIALS} trials")
