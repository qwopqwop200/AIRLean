# The sum of 64 ints. `int` addition overflowing is undefined in Metal (the AIR has `add nsw`),
# so the inputs are bounded: then no partial sum overflows.
kernel reduce_sum
grid 64
threadgroup 64
buffer 0 in i32[64]
buffer 1 out i32[1]
threadgroup_memory 0 256
require for i in 0..64: in[i] < 1000000 && in[i] > -1000000
ensure out == sum(k, 0, 64, in[k])
