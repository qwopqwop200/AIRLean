# MLX depthwise conv1d with high-only padding reads past the sequence (and the buffer)

**Classification: FIXED-ON-MAIN, known upstream.** The bug was reported in ml-explore/mlx PR #4965 (closed). It was fixed by PR #4962, merged 2026-11-27, after v0.32.5 (2026-11-25). It is present in 0.32.4 and in 0.32.5, the latest release. Nothing new to report.

## Findings covered (`out/fuzz/findings_mlx0325b.jsonl`)

| Finding | Tier | Case |
|---|---|---|
| `mlx-conv1d-float16-special-d6b15fbb` | confirmed | x f16[3,127,8], w[8,31,1], groups 8, padding (0,3): NaN at the last positions |
| `mlx-conv1d-bfloat16-special-c054cb38` | suspect | x bf16[3,32,32], w[32,2,1], groups 32, padding (0,3): -inf |
| `mlx-conv1d-float32-special-1d8e41e0` | suspect | transposed x f32[3,16,64], w[64,5,1], groups 64, padding (0,1): NaN |
| `mlx-conv1d-float32-value-7043dd77` | suspect | x f32[1,129,8], w[8,128,1], groups 8, padding (0,2) |
| `mlx-conv1d-bfloat16-value-0e8b7a12` | suspect | x bf16[1,6,3], w[3,7,1], groups 3, padding (0,1) |

All five have the same shape: `groups == C_in == C_out`, stride 1, no dilation, `pad_lo = 0` and `pad_hi > 0` (`mx.conv_general(..., padding=([0],[hi]))`).

- The first three reproduce 3/3 in a fresh process with the fuzzer's repro.
- The last two do not reproduce in a fresh process (0/3). The values read past the end are whatever memory holds, which is often zeros, so their symptom depends on the allocator state. This is also why the fuzzer marked them suspect.

## Root cause (v0.32.5)

- **Host side.** `conv_1D_gpu` (`mlx/backend/metal/conv.cpp`) is given only `padding_lo_`. It takes the depthwise fast path when `groups == C == O`, stride 1, dilation 1, `padding[0] == 0` and `!flip`. That check ignores the high padding.
- **Kernel side.** `depthwise_conv_1d` (`kernels/conv.metal:303`) has no padding or length arguments. It sums `in[(t + i) * stride1]` for `i < K`.
- **Effect.** The output length counts the high padding: `Tout = L + hi - K + 1`. So the last `hi` outputs read up to `hi` rows past the end of the sequence. For every batch element but the last, those are the next element's rows. For the last batch element they are past the end of the input buffer.

PR #4965 traces the check back to #2567 (v0.29.1). On main (#4962) the kernel receives `in_size`, `padding` and `flip`, and sums only the taps with `0 <= start + i < in_size`.

## Evidence

**Public API, fresh process** (`repro.py`, `output_mlx0325.txt`, `output_mlx0324.txt`; exit 1 on both versions).
- Setup: B=2, L=8, C=4, K=3, padding (0,2), all-ones weights. Batch 0 is all 1, batch 1 is all 100.
- Batch 0, last two outputs: GPU gives `102, 201`, expected `2, 1`. The extra 100s are batch 1's rows.
- Batch 1, last two outputs: GPU gives `203, 103`, expected `200, 100`. Those reads come from past the buffer.
- GPU: 16/64 elements wrong. CPU backend: 0/64.
- Control: symmetric padding (2,2) takes the generic path, and the GPU gets 0/80 wrong.

**Metal shader validation** (`output_mlx0325_shader_validation.txt`). It reports `Invalid load in 'device' ... at offset 256` in `depthwise_conv_1d_float32`; 256 bytes is exactly the input buffer size. So this is an out-of-bounds read, not just wrong values.

**Sweep** (`sweep.py`, `sweep_mlx0325.txt`). Errors appear only for `groups == C` with padding (0,3):
- f16 and f32;
- K = 1, 5 and 31;
- B = 1 and 3.

Padding (3,0), (3,3), (0,0) and (2,5) are clean, as are the non-depthwise cases. The CPU backend is clean everywhere.

**Kernel comparison with main** (`head_replay.py`, `output_head_replay.txt`).
- Setup: the recorded dispatch is replayed with exact snapshot inputs.
- Main's kernel signature has three extra setBytes arguments. Main's launch is emulated exactly as main's `depthwise_conv_1D_gpu` issues it: `buffer(5) = L`, `buffer(6) = padding_lo = 0`, `buffer(7) = flip = false`. The grid is unchanged.
- Main's host condition `(padding[0] == 0 && !flip) || K <= out.shape(1)` still routes this case to the kernel.

| Kernel | Batch 0, channel 0 | Shader validation |
|---|---|---|
| Shipped 0.32.5 | `[3,3,3,3,3,3,102,201]` | invalid load at offset 256 |
| Main 14e9a565 | `[3,3,3,3,3,3,2,1]` (correct) | clean |

## Upstream

- **ml-explore/mlx PR #4965**, "Fix/metal depthwise conv1d padding". It describes exactly this bug: "end-only padding ... can read into the next batch row or past the end of the buffer". It was closed in favour of #4962.
- **ml-explore/mlx PR #4962** passes padding and flip into the kernel. It was merged 2026-11-27 and is not in a release yet.
- No issue is open. Nothing to report. Once a release after 0.32.5 ships, the 0.32.5 findings become "fixed in the next release".
- Side note from #4965: "Winograd 2D and small-kernel-depth 3D have separate high-padding bugs". Main's `conv.cpp` changed the Winograd padded-size computation since v0.32.5 ("pad has only the low padding, so size the buffer from the output tiles"). The fuzzer has not hit these; they could be a target for a focused sweep.

## Fuzzer note

The findings are true positives. The two non-reproducing suspects belong to this root cause: the uninitialised bytes they read just happened to be zeros in a fresh process. No fuzzer change is needed.
