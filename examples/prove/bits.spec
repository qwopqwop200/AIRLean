kernel hash_u32
grid 128
threadgroup 32
buffer 0 x u32[128]
buffer 1 out u32[128]
buffer 2 s u32
# `==` binds tighter than `^` and `|`, as in C.
ensure for i in 0..128: out[i] == ((((x[i] * 2654435761) << 13) | ((x[i] * 2654435761) >> 19)) ^ (x[i] >> (s & 31)))
