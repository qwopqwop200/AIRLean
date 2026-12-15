# A 16-bit index, zero-extended.
kernel gather_u16
grid 32
threadgroup 32
buffer 0 src u32[32]
buffer 1 idx u16[32]
buffer 2 out u32[32]
ensure for i in 0..32: out[i] == (u32(idx[i]) < 32 ? src[u32(idx[i])] : 0)
