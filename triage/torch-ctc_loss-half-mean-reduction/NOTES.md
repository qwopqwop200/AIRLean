# MPS F.ctc_loss with float16/bfloat16 log_probs fails for reduction='mean' (the default)

**Classification: KNOWN ROOT CAUSE, new MPS manifestation** (low severity, MPS-only exception).
Present in **2.15.0 (latest)** and on main (2.17.0.dev20261209). 2.9.1 has no MPS `_ctc_loss`
at all. The root cause, `tensor_cpu` missing a half/bfloat16 dispatch, is the open upstream
issue pytorch/pytorch#187089. That issue was reported for a PrivateUse1 backend with bfloat16
and mentions `ctc_loss`. Its fix, PR #187101, was closed without merging (2026-09-12). Nothing
upstream mentions that every MPS user hits this through the default `F.ctc_loss` reduction.

## Symptom

```python
lp = torch.randn(12, 3, 6).log_softmax(2).half().to("mps")
F.ctc_loss(lp, targets, input_lengths, target_lengths)                    # reduction='mean'
# NotImplementedError: "tensor_cpu" not implemented for 'Half'
F.ctc_loss(lp, targets, input_lengths, target_lengths, reduction="none")  # works
```

- The MPS kernels are instantiated for `half` and `bfloat`
  (`aten/src/ATen/native/mps/kernels/LossOps.metal`, `INSTANTIATE_CTC_LOSS_TARGET_TYPES`).
- `reduction='none'` and `'sum'` work and match CPU float32 on the same rounded inputs
  (float16 0.0045 on a loss of 18, about 1 ulp).
- Only the default `reduction='mean'` raises. It raises whether the lengths are MPS tensors,
  CPU tensors or Python lists (all four combinations were checked on 2.15.0). All of them
  reach the `IntArrayRef` overload below.
- float32 is unaffected.

## Root cause

`aten/src/ATen/native/LossCTC.cpp` (v2.15.0 and main, line 489):

```cpp
Tensor get_clamped_target_length(IntArrayRef target_lengths, const TensorOptions& options) {
  return at::tensor(target_lengths, options).clamp_min(1);
}
```

`ctc_loss_impl` calls it at line 546 with `res.options()`, i.e. the loss dtype (Half or
BFloat16). `at::tensor(ArrayRef<int64_t>, options)` builds the tensor on CPU through
`at::detail::tensor_cpu` (`aten/src/ATen/Utils.cpp`), whose dispatch macro has neither kHalf
nor kBFloat16. That throws before the copy to MPS happens. CUDA never reaches this because its
native ctc kernel does not accept half. MPS gained half/bfloat16 ctc in 2.15, which makes the
crash reachable through the public API on a stock build.

Fix options:
- Add Half/BFloat16 to `tensor_cpu`, as PR #187101 did.
- Or build the divisor as `at::tensor(target_lengths, options.dtype(kLong))` and let the
  division promote.

## Evidence

`repro.py` (exit 1 when the exception reproduces):

| version | f16 none/sum | f16 mean | bf16 none/sum | bf16 mean | f32 | exit |
|---|---|---|---|---|---|---|
| 2.15.0 | OK | NotImplementedError | OK | NotImplementedError | OK | 1 |
| 2.9.1 | `_ctc_loss` not implemented on MPS | - | - | - | - | 0 |
| 2.17.0.dev20261209 | OK | NotImplementedError | OK | NotImplementedError | OK | 1 |

## Upstream search (read-only, 2026-12-10)

- `"tensor_cpu not implemented for 'Half'"`: no results.
- `"ctc_loss bfloat16"`: issue #187089 (open) and PR #187101 (closed, unmerged).
- `"ctc_loss half mps"` and `"ctc_loss float16 mean"`: no results.

A report should be a comment on #187089 noting the MPS reproduction with float16 and bfloat16
through the default reduction on 2.15.0.
