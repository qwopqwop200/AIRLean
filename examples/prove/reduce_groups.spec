# Four threadgroups of 32, each summing its own 32 ints into out[g] (threadgroups with barriers
# run one after another; they share no device byte one of them writes).
kernel reduce_sum
grid 128
threadgroup 32
buffer 0 in i32[128]
buffer 1 out i32[4]
threadgroup_memory 0 128
require for i in 0..128: in[i] < 1000000 && in[i] > -1000000
ensure for g in 0..4: out[g] == sum(k, 0, 32, in[32 * g + k])
