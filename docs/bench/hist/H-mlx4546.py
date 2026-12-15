# https://github.com/ml-explore/mlx/pull/4546 : sum/prod of empty unsigned arrays on the GPU must return the identity, not fail to load init_reduce (PR's test_zero_size addition)
import sys

import mlx.core as mx

mx.set_default_device(mx.gpu)

dtypes = [mx.bool_, mx.uint8, mx.uint16, mx.uint32, mx.uint64, mx.int8, mx.int16,
          mx.int32, mx.int64, mx.float16, mx.float32]
bad = []
for dtype in dtypes:
    try:
        a = mx.zeros((0,), dtype=dtype)
        for op, identity in (("sum", 0), ("prod", 1)):
            out = getattr(mx, op)(a)
            mx.eval(out)
            if out.item() != identity:
                bad.append(f"{op} {dtype} = {out.item()}")
        b = mx.zeros((0, 3), dtype=dtype)
        for op in ("sum", "prod"):
            out = getattr(mx, op)(b, axis=-1)
            mx.eval(out)
            if out.shape != (0,):
                bad.append(f"{op} {dtype} (0,3) shape {out.shape}")
    except Exception as e:
        bad.append(f"{dtype}: {type(e).__name__}: {(str(e).strip().splitlines() or [''])[0][:80]}")
if bad:
    print(f"BUG: empty unsigned sum/prod failed ({len(bad)}): " + "; ".join(bad[:2]))
    sys.exit(1)
print("OK: empty sum/prod return identities for all dtypes")
