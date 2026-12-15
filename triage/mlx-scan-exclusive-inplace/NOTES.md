# MLX exclusive scans on non-contiguous inputs (in-place scan overwrites the next block)

**Classification: FIXED-ON-MAIN (known upstream, ml-explore/mlx#4966).** The fix is not in any
release: it was merged 2026-11-27, and v0.32.5 came out 2026-11-25. Already listed in
BUGS.md section B. Nothing new to report.

## Findings covered

This one root cause explains every MLX scan finding of both 0.32.5 fuzz runs:

| Run | Findings | Ops and dtypes |
|---|---|---|
| `out/fuzz/findings_mlx0325b.jsonl` | 39 | cumsum, cumprod, cummax, cummin, logcumsumexp; all integer dtypes, float32, float16 and bfloat16; forward and reverse |
| `out/fuzz/findings_mlx0325.jsonl` | 30 | same |

All 69 findings have three things in common:
- `inclusive=False`;
- the input is a non-contiguous view (strided slice, flip, transpose, or a broadcast with stride 0 along the axis);
- the scan axis spans more than one block. For the strided kernel the first wrong row is typically 33, i.e. one 32-row block in.

There is no inclusive, contiguous, dtype-specific or size-specific group.

## Root cause

**Host side.** `Scan::eval_gpu` (`mlx/backend/metal/scan.cpp`, identical on v0.32.5 and main) copies an input that is not contiguous, or has stride 0 along the axis, into `out`. It then scans `out` in place (`in = out`).

**Kernel side.** The exclusive kernels in `mlx/backend/metal/kernels/scan.h` write every value shifted by one position:
- `contig_scan` writes to `out + offset + 1`, plus `Op::init` at position 0;
- `strided_scan` writes `Op::init` at row 0 and then advances `index_y`.

So the last value of block *r* lands on the first input element of block *r+1* before that block reads it. The fix (#4966) writes the block's prefix at `block_start`, clamps the writes at `block_end`, and does the one-row shift in registers (`simd_shuffle_and_fill_up`). The same PR fixes a separate int32 `start/total` wrap for axes of about 2^31 elements.

## Evidence

**1. Public-API repro, fresh process** (`repro.py`; `output_mlx0325.txt`, `output_mlx0324.txt`). Exit 1 on MLX 0.32.5 and on 0.32.4.

| Kernel | Wrong elements (forward / reverse) |
|---|---|
| `contig_scan` (axis of 5000, `a[:, ::2]`) | 4878/10000 / 4878/10000 |
| `strided_scan` (34 rows, `a[::2]`) | 15/544 / 16/544 |

The CPU backend gives 0 wrong in all cases. Controls are also 0 wrong: inclusive scans, and the same values as a contiguous array.

**2. Every fuzz finding re-run with variants** (`variants.py`; tables in `variants_*.txt`, on 0.32.5 and 0.32.4). Variants: original, `inclusive=True`, contiguous copy kept alive, contiguous copy donated, and contiguous + inclusive.
- **Original:** wrong on all 69.
- **The four variants:** 0 differences from the CPU backend for every integer finding and most float findings.
- **Residual differences in the variants:** they come equally from the inclusive and contiguous variants, so they are not this bug.
  - **Order-dependent float results.** Overflow to ±inf, or cancellation of ±3e38 values, in rows with inf/NaN inputs, e.g. `cumsum-bfloat16-special-b7f5baa9` and `-1dfd70c5`, and `cumsum-float16-special-86657132`.
  - **The CPU backend is the inaccurate side.** It accumulates float16/bfloat16 sequentially and stagnates:
    - `cumsum-bfloat16-value-3323c266`: constant 9.5e-4 × 4097; CPU 0.25, GPU 3.98, exact 3.89;
    - `logcumsumexp-float16-value-0fd6f8a2`: max error vs float64 is 1.77 on CPU and 0.096 on GPU.
  - **Subnormals.** GPU subnormal flush (`cummin-bfloat16` 9.18e-41 → 0).
  - **0.32.4 only.** The CPU cummin dropped NaN (GPU NaN, CPU 0.0). 0.32.5's CPU propagates NaN.

**3. Kernel comparison with main** (`head_replay.py`, `head_replay_snippet.py`, `output_head_replay.txt`).
- Setup: recorded with 0.32.5 and replayed on the GPU with exact inputs, with the shipped metallib and with main's AIR (`out/air/mlx-head`, commit 14e9a565, which contains #4966).
- The `contig_scan` / `strided_scan` signatures are the same in 0.32.5 and main, and `scan.cpp` is byte-identical, so the recorded launches are valid for both. The `data_size` argument already exists in 0.32.5; the signature change noted in docs/symbolic.md is relative to 0.32.4.
- Results (6 dispatches):

  | Kernels | Wrong elements (dispatches in order) |
  |---|---|
  | Shipped 0.32.5 | 11806, 11806, 8480, 8512, 226, 7111 |
  | Main | 0 in each |

  The six dispatches are contig sum forward/reverse, strided sum forward/reverse, strided max int64 and strided prod int64 reverse.
- **Pitfall:** do not use flipped views for replays. The recorder snapshots a negative-stride binding from its offset onwards, so the copy kernel that reads backwards gets partly stale input. The first attempt, with `a[:, ::-1]`, showed "wrong" outputs for the shipped and the main kernel alike. Positive-stride slices replay exactly.

## Upstream

ml-explore/mlx#4966 ("Fix exclusive scan in place", merged 2026-11-27, Metal and CUDA). Its test (`test_exclusive_scan_in_place`) uses `a[:, ::2]` over (2, 10000) and (34, 16), the same shapes as the repro here.

## Fuzzer note (no false positive)

The findings are correct; they are 69 duplicates of one known bug. Proposed:
- Add a known-bug signature (a new table consulted in `airlean/fuzz/triage.py`) for MLX ≤ 0.32.5: scan op, `inclusive=False`, input not row-contiguous or with stride 0 along the axis, axis longer than one block (threadgroup size × N_READS elements for the contig kernel, 32 rows for the strided kernel).
- Then later runs can deduplicate these findings and report them as known.
