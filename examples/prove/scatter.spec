# REFUTED: an index of 64 or more stores past the end of `out` (found by the concrete runs).
kernel scatter
grid 64
threadgroup 64
buffer 0 src u32[64]
buffer 1 idx u32[64]
buffer 2 out u32[64]
ensure for i in 0..64: out[idx[i]] == src[i]
