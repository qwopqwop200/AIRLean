kernel scan_u32
grid 64
threadgroup 64
buffer 0 in u32[64]
buffer 1 out u32[64]
threadgroup_memory 0 256
ensure for i in 0..64: out[i] == sum(k, 0, i + 1, in[k])
