# Bit-exact: the IEEE fused multiply-add of the AIRLean float model (Sem/Float), for every input
# (NaNs, infinities and subnormals included).
kernel axpy
grid 256
threadgroup 64
buffer 0 x f32[256]
buffer 1 y f32[256]
buffer 2 a f32
ensure for i in 0..256: y[i] == fma(a, x[i], old(y[i]))
