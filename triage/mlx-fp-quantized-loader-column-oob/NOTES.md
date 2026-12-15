# MLX nvfp4 quantized_matmul over-reads `w` and `scales` in partial 32-wide tiles

Classification: found by AIRLean; public upstream through ml-explore/mlx#5107 (BUGS.md N81). An out-of-bounds device read (Metal shader validation) that is
usually silent, and **wrong output (NaN)** when the bytes after a row hold an E4M3 NaN scale (shown
with row views of a larger weight). Low-medium severity: nvfp4 with K % 32 == 16 (transpose=True,
float32 only) or N % 32 == 16 (transpose=False, every dtype) and enough rows M for the qmm path.

Versions: MLX 0.32.5 (latest release, PyPI wheel) and main b38ebf4 (built from source); the
loader is unchanged on upstream main afac18f (2026-12-12). Apple M4 Pro, macOS 27.2.

## Symptom

- Shader validation (`output_mlx0325.txt`): `nvfp4_qmm_t_float_gs_16_..._bm_32_bn_32` reads at
  offset 192 of the 192-byte `scales` buffer (M = 40, N = 64, K = 48, float32);
  `nvfp4_qmm_n_float16_t_gs_16_..._alN_0_...` reads at offset 64 of the 64-byte `scales` buffer
  (M = 40, K = 64, N = 16). Also seen for bfloat16 qmm_n and for N = 48 and K = 80/144, and for
  `w` itself. K = N = 64 is clean.
- Wrong output: float32, K = 80, N = 96, M = 40, `w` and `scales` the row views `[:96]` of a
  97-row quantized weight whose 97th row begins with the scale byte 0xFF (E4M3 NaN): every GPU
  output in column 95 is NaN; the CPU stream and the GPU on contiguous copies are finite. The fuzz
  case that found it (fresh arrays, no view) gave NaN in column 95 in 3 of 3 in-process runs from
  whatever followed the scales buffer, and not in a fresh process.
- For the inner rows the over-read takes the next row's first group, multiplied by the zero padding
  of x (qmm_t) or written to output columns that are never stored (qmm_n), so the result is right
  unless that value is NaN.

## Root cause

`mlx/backend/metal/kernels/fp_quantized.h`, `QuantizedBlockLoader::load_safe` (0.32.5 and main):

```cpp
  void load_safe(short2 src_tile_dim) const thread {
    if (BCOLS_PACKED * BROWS < tgp_size && bi >= BROWS) { return; }
    if (bi >= src_tile_dim.y) {          // rows only; src_tile_dim.x (valid columns) is ignored
      for (int i = 0; i < n_reads * pack_factor; i++) dst[i] = T(0);
      return;
    }
    float scale = float(dequantize_scale<T, group_size>(*scales)) * inv_scale_enc;
    for (int i = 0; i < n_reads; i++)
      dequantize<T, bits>(src[i * bytes_per_pack], scale, dst + i * pack_factor);
  }
```

`fp_qmm_t_impl` calls `loader_w.load_safe(short2(num_k, num_outs))` for the K tail (`partial_k`,
group_size 16 < BK 32) and `fp_qmm_n_impl` calls `load_safe(short2(num_outs, BK))` for the N tail
(`partial_n`); in both the column count is ignored. `Fp4HalfLoader::load_safe` in the same file
checks both (`bi < src_tile_dim.y && 2 * bj < src_tile_dim.x`), which is why float16 / bfloat16
qmm_t (which use it) are clean. Fix: zero the columns at or past `src_tile_dim.x` (thread column
`bj * pack_factor`), as `Fp4HalfLoader` does.

## How it was found

Lead from an earlier run ("nvfp4_qmm_t reads past w and scales when K % 32 == 16"), not
reproduced at first with float16 (Fp4HalfLoader); a shader-validation sweep of quantized_matmul
over modes, dtypes, K, N and transpose found the qmm_n case and, with float32, the qmm_t case. The
fuzz run of this pass (generator extended to K and N odd multiples of 16 for nvfp4) produced the
NaN case as a SUSPECT (`fp_quantized_matmul` float32, K = 80, N = 96: NaN in column 95, 3/3 in
process, not in a fresh process).

## Repro

`python repro.py`: exit 1 = reproduced (check A, NaN, and check B, shader validation, both
reproduce). 0.32.5: two runs, exit 1 both; main b38ebf4: exit 1.

## Upstream status

No issue. PR ml-explore/mlx#5107 (outside contributor) proposed a column check in this
`load_safe`; it was closed by a maintainer on 2026-12-10 without comment and without merging.
PR #4203 (closed) was about the affine loader in quantized.h.
