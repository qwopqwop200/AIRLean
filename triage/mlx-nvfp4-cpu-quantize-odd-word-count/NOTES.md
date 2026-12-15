# MLX nvfp4 quantize / dequantize on the CPU stream raise when rows * K % 32 != 0

- Library: MLX 0.32.5 (latest release) and main b38ebf4; both reproduce (each run twice, exit 1).
- Machine: Apple M4 Pro, macOS 27.2 (26B123).
- Code: `mlx/ops.cpp`, the fp quantize fallback (main line 5453, `reshape(wq, {-1, 4, 8})`) and
  the fp dequantize fallback (line 5699, `reshape(out, {-1, 4})` on the packed words). Both
  group the whole array into blocks of 32 codes (4 words); 4-bit codes only need 8 per word.
  nvfp4 groups are 16 wide, so a row with K % 32 == 16 holds an odd number of words, and the
  reshape fails whenever the total word count is not a multiple of 4. Not a Metal defect: the
  GPU stream (Metal kernels) handles these shapes; only the CPU stream raises.
- Expected: the CPU stream quantizes and dequantizes every shape the GPU accepts (equal to the
  GPU, as it is for the control (2, 48)). Observed: (1, 16) and (3, 48) raise
  "[reshape] Cannot reshape array of size 144 into shape (4,4,8)" (quantize) and "... size 18
  into shape (4,4)" (dequantize).
- Severity: low (an exception on the CPU stream, no wrong data).
- How found: comparing GPU and CPU nvfp4 quantize with and without `global_scale` while
  hunting MLX main's changed fp_quantized kernels.
- Run: `python triage/mlx-nvfp4-cpu-quantize-odd-word-count/repro.py`.

## Status upstream

Already known: ml-explore/mlx#4385 (CPU nvfp4 quantize with an odd group count). Not added to BUGS.md.
