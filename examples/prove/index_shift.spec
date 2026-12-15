# A signed 32-bit index minus 5, sign-extended, into a pointer 8 elements into src.
kernel gather_shift
grid 32
threadgroup 32
buffer 0 src u32[32]
buffer 1 idx i32[32]
buffer 2 out u32[32]
ensure for i in 0..32: out[i] == ((idx[i] - 5 >= 0 && idx[i] - 5 < 24) ? src[idx[i] + 3] : 0)
