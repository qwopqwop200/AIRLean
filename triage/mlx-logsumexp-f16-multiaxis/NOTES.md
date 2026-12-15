# MLX logsumexp float16 over several axes (> 65504 elements)

Classification: NOT A METAL KERNEL BUG (library numerics, both backends). MLX 0.32.5 and main.

mx.logsumexp(mx.zeros((2, 35000), mx.float16)) (axis=None or several axes): GPU inf, CPU 9.703, exact 11.156. A single last axis is correct (fused LogSumExp primitive, float32 accumulation). Several axes use the composite log(sum(exp(x - max))) in the input dtype, so the float16 sum of 70000 ones overflows (GPU) or stagnates (CPU, 9.70 = log(16384)).

Not drafted upstream (not Metal-specific; possible low-priority numerics report: upcast the composite path to float32 like the fused primitive).
