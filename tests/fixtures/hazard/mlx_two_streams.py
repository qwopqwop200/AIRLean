"""The program behind mlx_two_streams*.jsonl (MLX 0.32.4, two GPU streams with cross-stream
dependencies). Recorded with airlean.record.recorder.record(), once by default and once with
MLX_METAL_FAST_SYNCH=1, then cut with `scripts/golden_update.py --add-trace REC NAME`."""
import mlx.core as mx

s1 = mx.new_stream(mx.gpu)
s2 = mx.new_stream(mx.gpu)
a = mx.arange(256, dtype=mx.float32)
b = mx.exp(a * 0.01, stream=s1)
c = mx.sin(a, stream=s2)
d = mx.add(b, c, stream=s1)      # s1 waits for s2
e = mx.sum(d * c, stream=s2)     # s2 waits for s1
mx.eval(e)
f = mx.cumsum(d, stream=s2) + mx.max(c, stream=s1)
mx.eval(f)
