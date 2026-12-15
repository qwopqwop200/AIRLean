# MPS max_pool2d_with_indices backward restrides the caller's `indices` tensor in place

**Classification: NEW BUG** (medium severity, wrong values without an error). Present in 2.9.1
and in **2.15.0 (latest release)**. Fixed on main, as a side effect, by pytorch/pytorch#206683
(landed 2026-11-26 as a6de826395). No upstream issue or PR describes the bug, so a backport
request for 2.15.x would be new information.

## Symptom

```python
x = torch.randn(1, 3, 4, 4, device="mps").to(memory_format=torch.channels_last).requires_grad_()
y, idx = F.max_pool2d(x, 2, return_indices=True)    # idx strides (12, 1, 6, 3)
y.sum().backward()
idx.stride()                                         # (12, 4, 2, 1); the storage is unchanged
```

After any backward through `max_pool2d_with_indices`, the `indices` tensor that the forward
returned now has contiguous strides over the same channels-last storage. So its logical values
are permuted. The same tensor object is also the one autograd saved for the backward node.
Observable effects (`repro.py`):

1. The user's `indices` change: in channel 0 the indices `[5, 2, 9, 10]` become `[5, 1, 0, 2]`.
2. `F.max_unpool2d(y, idx)` after the backward scatters to the wrong positions (max abs error
   1.88 against CPU).
3. Double backward is wrong. `MaxPool2DWithIndicesBackwardBackward0` gathers with the saved
   (now restrided) indices. Example: `max_pool1d` on a transposed `(N, L, C) -> (N, C, L)`
   input, which is `unsqueeze`d to a channels-last-like 4-D tensor. Max error 2.46 for O(1)
   values. This is how the fuzz sweep found it: a gradient-of-gradient check
   (`d<grad_x, w>/dv`).

The forward output and the first-order gradient are correct. The MPSGraph backward recomputes
argmax from `input` and does not read `indices`, so a second `backward(retain_graph=True)` is
also correct. Only consumers of the indices values after the first backward are affected.

Conditions: `indices.suggest_memory_format() == ChannelsLast`. In practice this is a 4-D
channels-last input to `max_pool2d(..., return_indices=True)` / `MaxPool2d(return_indices=True)`.
It is also any `max_pool1d` / `max_pool2d` with `requires_grad` whose input strides make the
forward produce channels-last indices, such as a transposed `(N, L, C)` sequence for `max_pool1d`.
All float dtypes are affected.

## Root cause

`aten/src/ATen/native/mps/operations/Pooling.mm` (v2.15.0):

- `pool2d_template` (line 55) is shared by the forward and backward MPSGraph pooling ops. It
  assumes `indices` is an empty output. At line 142 it runs:
  ```cpp
  if (indices.suggest_memory_format() == MemoryFormat::ChannelsLast) {
    indices.unsafeGetTensorImpl()->empty_tensor_restride(MemoryFormat::Contiguous);
  }
  ```
  `empty_tensor_restride` rewrites the strides of the existing `TensorImpl` in place, and the
  data is not moved.
- `max_pool2d_with_indices_backward_out_mps` (line 1041) passes the *populated* indices saved by
  the forward. The forward (line 1024) made them channels-last with
  `indices.to(MemoryFormat::ChannelsLast)`. So the backward restrides the caller's tensor and
  never restores it. In the backward the graph does not even read the indices
  (`maxPooling2DGradientWithGradientTensor` takes only gradient and source), so the restride
  has no purpose there.

The same code is at line 137 in v2.9.1. On main, pytorch/pytorch#206683 ("[MPS] Share one Metal
kernel between avg_pool2d and max_pool2d backward") deleted `pool2d_template` and moved
`max_pool2d_with_indices_backward` to a Metal kernel that takes `indices` as a read-only input.
The PR text is about performance and does not mention this bug. A minimal fix for 2.15.x:
restride only when `!is_backward_pass`, or pass `std::nullopt` for `indices` from the backward.

## Evidence

`repro.py` (exit 1 when the bug reproduces):

| version | [1] indices unchanged | [2] max_unpool2d err | [3] double-backward err | exit |
|---|---|---|---|---|
| 2.15.0 | False, strides (12,1,6,3) -> (12,4,2,1) | 1.88 | 2.46 | 1 |
| 2.9.1 | False, same | 1.88 | 2.46 | 1 |
| 2.17.0.dev20261209 (main) | True | 0 | 0 | 0 |

The CPU reference is computed in the same process with the same inputs. Indices are compared
exactly, and the double-backward values are O(1), so the error is not a tolerance effect. Values
are distinct, so there are no ties.

## Upstream search (read-only, 2026-12-10)

`gh search issues/prs --repo pytorch/pytorch` for "mps max_pool indices",
"max_pool2d_with_indices mps", "mps max_unpool2d", "max_pool1d mps gradgradcheck",
"empty_tensor_restride indices". Results: #200910 (NaN handling), #154882 (length mismatch),
#195849 / #163035 (unpool input checks). None of them describes this bug.
