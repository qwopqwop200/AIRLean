# out[i] = a[i] + b[i] (wrapping) below n; untouched from n on.
kernel add_u32
grid 256
threadgroup 64
buffer 0 a u32[256]
buffer 1 b u32[256]
buffer 2 out u32[256]
buffer 3 n u32
ensure for i in 0..256: out[i] == (i < n ? a[i] + b[i] : old(out[i]))
