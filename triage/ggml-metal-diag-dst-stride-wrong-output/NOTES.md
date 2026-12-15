# ggml Metal DIAG writes rows with the source stride: wrong output and writes past dst

**Classification: confirmed bug (silent wrong output and an out-of-bounds write on the GPU),
medium severity for direct ggml users. Present in llama.cpp b13115 (98c7da3) and on master
3a4d304; the Metal sources are identical. Already reported upstream by the open PR #34211
(opened 2026-12-09, fixes the same line); this directory documents an independent
reproduction. The one in-tree user (`src/models/raon1-mini.cpp:414`) passes a contiguous
input and is not affected.**

## Symptom

`ggml_diag(x)` builds one n x n diagonal matrix per (dim 2, dim 3) slice of `x = [n, 1, m]`. When
`x->nb[1]` differs from the output row stride `n*4`, the Metal result differs from the CPU result,
and the kernel writes into the memory after the output tensor. Two inputs are tested (n = 9,
m = 3, F32): a `[9, 1, 3]` view of a `[11, 1, 3]` buffer, and `ggml_permute(x2d, 0, 2, 1, 3)` of a
`[9, 3]` matrix (one diagonal matrix per row; nb[1] = 108). The CPU result equals the CPU result
on a `ggml_cont` copy (difference 0); Metal's `supports_op` returns 1 and:

| input | max abs Metal - CPU | bytes of the next tensor overwritten |
|---|---|---|
| contiguous (control) | 0 | 0 |
| row-padded view | 0.761 | 35 of 972 |
| permuted 9 x 3 | 0.487 (= max abs output) | 194 of 972 |
| permuted 64 x 8 | 0.5 (= max abs output) | ~14180 of 131072 |

The "next tensor" is a guard tensor allocated right after the output in the same backend buffer;
the CPU never changes it. Metal shader validation (`MTL_SHADER_VALIDATION=1`) does not flag the
writes because they stay inside the buffer.

## Root cause

`ggml/src/ggml-metal/kernels/misc.metal:210` (`kernel_diag_f32`):

```
device float * dst_ptr = (device float *)(dst + i1*args.nb01 + i2*args.nb2 + i3*args.nb3);
```

Output row `i1` is addressed with the source stride `nb01` instead of the destination stride
`nb1`. ne01 is always 1 for DIAG (asserted by `ggml_diag`), so `nb01` can be anything, and for a
contiguous input it happens to equal `ne00*4 == nb1`. `supports_op`
(`ggml-metal-device.m:2104-2105`) checks only the type.

## Fix (validated)

`fix.patch` replaces `args.nb01` with `args.nb1` (the same change as PR #34211). On master + the
patch, all four cases match the CPU exactly and nothing after the output is overwritten
(`output_master_with_fix.patch.txt`). `test-backend-ops -o DIAG` on MTL0 gives the same result
with and without the patch.

## Upstream

Open PR #34211 "metal : fix dst stride in kernel_diag_f32 and short loop counter overflow in
gated_delta_net" (not merged when checked on 2026-12-10). No issue.

## How it was found

Systematic `supports_op` audit: the row-padded DIAG case mismatched;
the guard tensor showed the out-of-bounds write.

## Reproduce

```
triage/ggml-metal-diag-dst-stride-wrong-output/run.sh <llama.cpp checkout with build/bin> [out dir]
```

Builds `repro_diag.c` (with `common.h`) and runs the contiguous control, the row-padded view and
two permuted inputs, printing the guard-tensor check for each backend.
