# ggml Metal SOLVE_TRI with more than 2048 rows returns inf / NaN (threadgroup memory over 64 KiB)

**Classification: confirmed bug, silent wrong output. Present in llama.cpp b13115 (98c7da3); the
code is unchanged on master b03a763 (2026-12-10). Already reported upstream: issue #32621 (open),
fix PR #32622 (open, not merged).**

## Symptom

`ggml_solve_tri(ctx, a, b, /*left*/ true, /*lower*/ true, /*uni*/ false)` with an `n x n` matrix
`a`, `n > 2048`, is accepted by Metal's `supports_op` and computes without any error, but every
output is wrong (inf, NaN or garbage) while the CPU backend matches a float64 forward substitution.
`n <= 2048` is exact on Metal. The matrix in the repro is diagonally dominant (diagonal in
[1.5, 2), strict lower triangle in [-1/n, 1/n]), so the reference is well conditioned.

```
== n = 2048 (K = 4): Metal threadgroup memory 65536 bytes (<= 64 KiB)
  CPU   max |x - float64| = 2.45e-08 (0 of 8192 wrong)
  MTL0  max |x - float64| = 3.7e-08 (0 of 8192 wrong)
== n = 2049 (K = 4): Metal threadgroup memory 66560 bytes (> 64 KiB)
  CPU   max |x - float64| = 2.42e-08 (0 of 8196 wrong)
  MTL0  max |x - float64| = inf (8196 of 8196 wrong)
```

`output_b13115.txt` has all cases (controls n = 1024 and 2048; triggers 2049, 2080, 4096). The
result was the same in three fresh processes.

## Root cause

- `ggml/src/ggml-metal/ggml-metal-device.cpp:805-826` (`ggml_metal_library_get_pipeline_solve_tri`):
  always `nsg = 8` simdgroups and `res.smem = GGML_PAD(GGML_PAD(n, 32)*nsg*sizeof(float), 16)`,
  that is 32 * n bytes, with `n = src1->ne[1]`. Nothing compares this with the device's
  `maxThreadgroupMemoryLength` (32 KiB on M4).
- `ggml/src/ggml-metal/ggml-metal-ops.cpp:2257-2261` (`ggml_metal_op_solve_tri`): sets that length
  and dispatches, with no assert. Other ops that size threadgroup memory from shapes assert
  against `props_dev->max_theadgroup_memory_size` (`:2005` SSM_SCAN, `:3127` MUL_MAT_ID map0,
  `:4085` / `:4258` / `:4476` FLASH_ATTN_EXT).
- `ggml/src/ggml-metal/ggml-metal-device.m:2035-2036`: `supports_op` checks only the type.
- `kernels/solve_tri.metal`: simdgroup `sgitg` stages its row of `A` at `sh0 + sgitg*NP`
  (`NP = PAD(n, 32)` floats), so the kernel really uses all `8 * NP * 4` bytes.
- Apple M4 behaviour (docs/apple-gpu.md 3.2 and the `hazards.limits` probe): threadgroup memory up to
  64 KiB works even though the reported limit is 32 KiB, and threadgroup addresses wrap modulo
  64 KiB. With 66560 bytes the region of simdgroup 7 (bytes 58240-66559) wraps onto bytes 0-1023,
  the region of simdgroup 0, so the very first rows are already wrong. Hence n = 1025 ... 2048
  (32-64 KiB) is a portability violation that happens to work on M4 (the upstream report saw
  wrong values from n = 2048 on an M2), and n >= 2049 is wrong on M4.

## Versions checked

- llama.cpp b13115 (98c7da3), Metal build (`out/build/llama.cpp-b13115`,
  see `airlean/targets/ggml.py` for the build commands): reproduced.
- master b03a763 (source only, via `gh api`): `ggml-metal-device.cpp:826` and the
  `supports_op` case (`ggml-metal-device.m:2035-2036`) are unchanged.

## Upstream

Already known: `gh search issues --repo ggml-org/llama.cpp "solve_tri"` finds issue #32621
("Misc. bug: Metal SOLVE_TRI returns inf for large n", open, 2026-11-19; test-backend-ops case
n = 2080 on M2 and M5 Pro), and `gh search prs ... "solve_tri metal"` finds PR #32622 ("metal : fix
SOLVE_TRI threadgroup memory overflow for large n", open: halves `nsg` until the buffer fits,
rejects in `supports_op` when even one row does not fit). PR #32103 (merged) fixed a different
out-of-bounds read in the same kernel. Nothing was posted upstream from here. The fix was not
re-validated here, because the shared b13115 build must not be modified.

## How it was found

A source review of every ggml Metal dispatch whose threadgroup size or threadgroup memory is
computed from tensor shapes. Then AIRLean's inter-dispatch
checker ran on a recording of the launch: `launch-limit` DEFINITE for n = 2049 (66560 bytes > 64
KiB) and SUSPECT for n = 2048 (65536 bytes, works on M4). See `output_hazard_check.txt`. The
threadgroup-memory tier has no GPU replay confirmation, so the public-API repro above is the
confirmation (trigger wrong, controls and CPU exact, reference float64).

## Reproduce

```
triage/ggml-metal-solve-tri-threadgroup-memory-over-64k/run.sh <llama.cpp checkout with build/bin> [out dir] [n ...]
```

The script builds the self-contained `repro_solve_tri.c` against the checkout's ggml libraries.
It runs the controls and triggers, prints `BUG REPRODUCED`, and exits 1 when a trigger is wrong
while the controls and the CPU are exact.

## Validation layer

With `MTL_DEBUG_LAYER=1`, n = 2048 aborts in
`-[MTLDebugComputeCommandEncoder setThreadgroupMemoryLength:atIndex:]`: `length(65536) must be <=
32768`. n = 1024 (32 KiB) passes. So every n > 1024 violates the documented Metal limit; M4 just
happens to compute correctly up to 64 KiB. The ggml audit labels that debug-layer crash as the
same known bug (`SOLVE_TRI`, `debug_layer=True`). Listed in BUGS.md section B.
