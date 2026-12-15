"""MLX Metal: depthwise conv1d (groups == C == O, stride 1, no dilation) with zero LOW padding but
nonzero HIGH padding, e.g. mx.conv_general(x, w, padding=([0], [hi]), groups=C), takes the
depthwise fast path, whose kernel (MLX <= 0.32.5) knows nothing about padding: the last `hi`
outputs of each sequence read `hi` rows past the end of the sequence (the next batch element,
or past the end of the input buffer for the last one) instead of zeros.

Exit status (airlean/repro/contract.py): 1 = GPU wrong while the CPU backend matches the float64 reference."""
import pathlib, sys
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[2]))
try:
    from airlean.repro.contract import need, reproduced
except ImportError as e:   # not run from an AIRLean checkout: exit 2, never 1
    print(f"CANNOT RUN: {e}", flush=True)
    sys.exit(2)

mx = need("mlx.core")
import numpy as np

B, L, C, K, HI = 2, 8, 4, 3, 2
x_np = np.stack([np.full((L, C), 1.0), np.full((L, C), 100.0)]).astype(np.float32)  # batch 1 = 100
w_np = np.ones((C, K, 1), np.float32)


def ref():
    xp = np.pad(x_np.astype(np.float64), ((0, 0), (0, HI), (0, 0)))
    Lo = L + HI - K + 1
    return np.stack([xp[:, t:t + K].sum(1) for t in range(Lo)], 1)


exp = ref()
outs = {}
for dev in ("gpu", "cpu"):
    with mx.stream(getattr(mx, dev)):
        outs[dev] = np.array(mx.conv_general(mx.array(x_np), mx.array(w_np), padding=([0], [HI]), groups=C))
print("mlx", mx.__version__)
print("expected batch 0, channel 0:", exp[0, :, 0].tolist())
print("gpu      batch 0, channel 0:", outs["gpu"][0, :, 0].tolist())
print("cpu      batch 0, channel 0:", outs["cpu"][0, :, 0].tolist())
print("gpu      batch 1, channel 0:", outs["gpu"][1, :, 0].tolist(), "(last row reads past the input buffer)")
bad_gpu = int((outs["gpu"] != exp).sum())
bad_cpu = int((outs["cpu"] != exp).sum())
# control: symmetric padding takes the generic path
with mx.stream(mx.gpu):
    sym = np.array(mx.conv_general(mx.array(x_np), mx.array(w_np), padding=([HI], [HI]), groups=C))
xp = np.pad(x_np.astype(np.float64), ((0, 0), (HI, HI), (0, 0)))
exp_sym = np.stack([xp[:, t:t + K].sum(1) for t in range(L + 2 * HI - K + 1)], 1)
print(f"wrong elements: gpu {bad_gpu}/{exp.size}, cpu {bad_cpu}/{exp.size}; "
      f"control padding=({HI},{HI}) gpu wrong {int((sym != exp_sym).sum())}/{exp_sym.size}")
reproduced(bool(bad_gpu and not bad_cpu),
           observed=f"gpu wrong {bad_gpu}/{exp.size} (batch 0, channel 0: {outs['gpu'][0, :, 0].tolist()}), "
                    f"cpu wrong {bad_cpu}/{exp.size}",
           expected=f"batch 0, channel 0: {exp[0, :, 0].tolist()} (float64 reference)")
