# torch.compile on MPS with dynamic shapes: argmax/argmin return a later index among tied values

**Classification: bug in the latest release (2.15.0) and on main (nightly 2.17.0.dev20261209).
The generated kernel is identical on both. Low to medium severity: silent wrong indices, but only
for reductions over more than 1024 elements, compiled with a dynamic reduction size, when the
extreme value occurs more than once (or for NaN). No upstream issue or PR found.**

## Symptom

`torch.argmax` / `torch.argmin` / `torch.max(x, dim).indices` document that the index of the
*first* extreme value is returned. Compiled on MPS with a dynamic reduction length of more than
1024 elements, they return some other occurrence. Example (`repro.py`, output in
`output_torch215.txt` and `output_torchnightly.txt`):

| program | compiled MPS | eager MPS | CPU |
|---|---|---|---|
| first EOS position `(ids == eos).int().argmax(-1)`, row with EOS at 7 and 1030, `dynamic=True` | **1030** | 7 | 7 |
| same function under plain `torch.compile`, second call with a new length (3100) | **1030** | 7 | 7 |
| `x.argmax(-1)`, row of zeros with ones at 5 and 1024, `dynamic=True` | **1024** | 5 | 5 |
| `argmin`, `max(dim).indices`: same | **1024** | 5 | 5 |
| `argmax` of a row with NaN at 9 and 1030 (`fix_check.py`) | **1030** | 9 | 9 |

`dynamic=True` is not needed: with plain `torch.compile` the second call with another sequence
length recompiles with a symbolic length (automatic dynamic shapes), and from then on the result
is wrong. Finding the first occurrence of a token or the first `True` with `argmax` over a mask
is a common idiom, so this gives wrong positions in ordinary code. Static shapes are correct.

## Root cause

Two parts that are each fine alone:

1. For a reduction longer than `max_threadgroup_size` (1024), every thread loops over several
   elements and keeps the first maximum it sees (`MaxOp::replace` is strict). With a static
   length each thread scans a contiguous chunk (`linear_idx = loop_size * r0_index + cnt`,
   `torch/_inductor/codegen/mps.py` 2.15.0 line 993, nightly 1076). With a symbolic length the
   threads stride over the row instead (`linear_idx = 1024 * cnt + r0_index`, 2.15.0 lines
   988-989, nightly 1071-1072): thread 6 sees index 1030 and thread 7 sees index 7.
2. The threadgroup combine `c10::metal::threadgroup_argmax` / `simd_argmax(val, idx)`
   (`c10/metal/reduction_utils.h`, 2.15.0 lines 185-209 and 369; nightly 199-223 and 383)
   breaks ties by taking the *lowest lane* that holds the winning value
   (`ctz(simd_ballot(val == rc))`, then `simd_broadcast(idx_val, lane)`). That is the lowest
   index only when lane order equals index order, as with contiguous chunks.

So with the strided loop the lowest lane can hold a later index. In the generated kernel
(`generated_kernel_torch215.metal`, identical on the nightly):

```metal
int r0__linear_idx = 1024 * r0__cnt + r0_index;
...
auto tmp1 = c10::metal::threadgroup_argmax(tmp_acc_0, tmp_acc_1, static_cast<float>(tmp_acc_2), tmp_acc_3, r0_index * 1, ...);
```

## Fix (verified)

Break ties on the index, not on the lane: in the two-argument `simd_argmax` / `simd_argmin`,
take the smallest index among the lanes whose value equals the winner (NaN counts as equal to
NaN):

```metal
auto rc = simd_argmax(val);
const ARG_T best = simd_broadcast(val, rc.second);
const bool tie = (val == best) || (val != val && best != best);
const IDX_T cand = tie ? idx_val : ::metal::numeric_limits<IDX_T>::max();
return {rc.first, simd_min(cand)};
```

`fix_check.py` inlines a header patched this way into every Metal library Inductor compiles in
the process and reruns the cases: argmax, argmin and `max(dim).indices` with ties, NaN and many
random ties, static and dynamic, all match the CPU on 2.15.0 and on the nightly
(`output_fix_check_*.txt`). `NO_PATCH=1 python fix_check.py` runs the same cases unpatched: every
dynamic case is wrong (`output_fix_check_unpatched_torch215.txt`). Using contiguous chunks for
symbolic lengths too would also fix it, but changes the memory access pattern of every dynamic
reduction.

## AIRLean

The `inductor` target's `kind=edge/op=argmax_ties_dyn` case (added in round 1) reports this
functionally ("got 1024 ref 5").

Round 2 adds `kind=argtie` (`run_argtie`), 44 cases. It covers argmax, argmin, max(dim),
min(dim), first-`True`, NaN and random ties, on float32, float16 and int8, static and dynamic.
On 2.15.0 and on the nightly, the 22 dynamic cases are all mismatches and the 22 static cases
all pass. Eager MPS is correct in every case.

This is a value-semantics bug, so the sanitizers cannot flag it: there is no memory error, race
or undefined behaviour.

## Files

- `repro.py`: public-API repro (fresh Inductor cache, exit status 1 when reproduced).
- `output_torch215.txt`, `output_torchnightly.txt`: its output on 2.15.0 and 2.17.0.dev20261209.
- `generated_kernel_torch215.metal`, `generated_kernel_torchnightly.metal`: the generated
  kernel for `x.argmax(-1)` with `dynamic=True` (`TORCH_LOGS=output_code`).
- `fix_check.py`, `output_fix_check_*.txt`: the in-process header patch and its result.
