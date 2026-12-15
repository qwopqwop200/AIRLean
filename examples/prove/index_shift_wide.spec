# Wrong: the kernel lets the index reach 23 past the pointer, which is 8 elements into src, so
# the spec's buffer of 24 elements is too short for it.
kernel gather_shift
grid 32
threadgroup 32
buffer 0 src u32[24]
buffer 1 idx i32[32]
buffer 2 out u32[32]
ensure for i in 0..32: out[i] == ((idx[i] - 5 >= 0 && idx[i] - 5 < 24) ? src[idx[i] + 3] : 0)
