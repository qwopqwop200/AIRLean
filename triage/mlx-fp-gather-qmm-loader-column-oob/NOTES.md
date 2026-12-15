# MLX nvfp4 gather_qmm reads past w and scales in a partial 32-wide tile

- Library: MLX 0.32.5 (latest release) and main b38ebf4 (0.33.0.dev20261210); both reproduce
  (`output_mlx0325.txt`, `output_mlxmain_b38ebf4.txt`; each run twice, exit 1 every time).
- Machine: Apple M4 Pro, macOS 27.2 (26B123).
- Kernels: `fp_gather_qmm_t` (float32 and bfloat16), `fp_gather_qmm_n` (every dtype) and
  `fp_gather_qmm_rhs` (sorted indices; every dtype, both transposes), in
  `mlx/backend/metal/kernels/fp_quantized.h`.
- Relation to N81: same root cause. `QuantizedBlockLoader::load_safe` bounds the tile's rows
  only, never its columns, so with nvfp4 (16-wide groups, 32-wide tiles) and K % 32 == 16
  (transpose=True) or N % 32 == 16 (transpose=False) the last tile loads 16 columns that do not
  exist. N81 names only `quantized_matmul` (qmm_t float32, qmm_n). The gather kernels add two
  cases N81 says are unaffected: `fp_gather_qmm_t` declares `threadgroup T Ws[...]`, so
  bfloat16 does not go through `Fp4HalfLoader` as `fp_qmm_t` does; and `fp_gather_qmm_rhs`
  uses the column-blind loader for float16/bfloat16 with transpose=True too. A loader fix (such as
  the closed PR ml-explore/mlx#5107) covers both.
- Expected: finite output equal to the CPU reference (dequantize + matmul) and no shader-validation
  error. Observed:
  - A (user-visible): w and scales are expert views `[:E]` of an (E + 1)-expert quantized weight
    whose extra expert starts with an E4M3 NaN scale. The last row of expert E - 1 over-reads that
    scale and output column N - 1 is NaN on the GPU (unsorted bfloat16 K = 80, and sorted float32
    K = 80); the GPU on contiguous copies and the CPU reference are finite.
  - B: `MTL_SHADER_VALIDATION=1` reports an invalid load at offset 768 of a 768-byte buffer (the
    end of `w`) in each of the four gather kernels; the aligned control (K = N = 64) is clean.
- How found: `airlean check --quick` on MLX main's own `test_quantized.py -k "global_scale or nvfp4
  or fp_ or qqmm"` (the new upstream test `test_fp_gather_qmm_non_multiple_of_32` runs exactly these
  shapes and passes because the over-read is silent), then a targeted `airlean check` of the gather
  kernels: CONFIRMED by GPU validation and DEFINITE by the interpreter ("read of 1 bytes at offset
  6144 of buffer(0) 'w', size 6144").
- Run: `python triage/mlx-fp-gather-qmm-loader-column-oob/repro.py` (exit 1 reproduced, 0 not,
  2 cannot run).
