# REFUTED: an index of 64 or more reads past the end of src.
kernel gather_unchecked
grid 64
threadgroup 64
buffer 0 src u32[64]
buffer 1 idx u32[64]
buffer 2 out u32[64]
ensure for i in 0..64: out[i] == (idx[i] < 64 ? src[idx[i]] : 0)
