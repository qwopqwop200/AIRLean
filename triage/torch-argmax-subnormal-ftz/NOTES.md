# torch argmax/argmin bfloat16 "tie" findings: subnormal flush, not tie-breaking

**Classification: FALSE POSITIVE** (fuzzer). The underlying behaviour is MPS flushing float32/bfloat16
subnormals to zero (KNOWN-OPEN upstream, pytorch/pytorch#125051). The fuzzer already treats that
as a hardware convention.

Findings: `torch-argmax-bfloat16-tie-955295dd`, `torch-argmin-bfloat16-tie-d16712b5` (torch 2.15.0,
tier CONFIRMED because `tie_documented` is set for argmax/argmin).

## What happens

- argmax case, the reduced column (bfloat16):
  `[-36608, -17.25, 9.18e-41, -4.156, -6144, -8.25e-05, 5.88e-39]`. The true maximum is
  5.88e-39 at index 6 (a subnormal). Index 2 holds another subnormal, 9.18e-41. MPS flushes
  both to 0, so they tie, and MPS returns the first one, index 2. CPU returns 6.
- argmin case, the column is `[5.88e-39, 0, 1, 1, 3]`. The true minimum is 0 at index 1. Flushed,
  index 0 is also 0, and MPS returns 0.
- MPS compares subnormals as zero: `(x > 0)` on MPS is False for 5.9e-39 and 1e-41 (float32).
  `max()` of the bfloat16 column on MPS returns 0.0.
- Real ties: 400 random shapes/axes/strides with integer-valued bfloat16/float16/float32 data
  (1,897,092 reductions) gave **0** non-first indices on both 2.15.0 and 2.9.1. Under its flush,
  MPS always returns the first occurrence.

Docs: `torch.argmax`/`argmin` promise the first occurrence of the maximal/minimal value. MPS keeps
that promise with respect to its own (flushed) comparison.

## Why the fuzzer flagged it

`airlean/fuzz/ops_reduce.py::arg_check` compares the *values* at the returned and expected
indices after `ftz()`, which makes the two values equal, so the case counts as a tie. But it
takes the expected *index* from the unflushed reference, `variants[0][1][0]`: the first
occurrence of the true extremum (6), not of the flushed extremum (2). So a flushed-equal value
at an earlier index is reported as "returned index is not the first occurrence".

**Fix:** when `case.dtype in ("float32", "bfloat16")` and a flushed variant exists
(`len(variants) > 1`, built by `core.compute_refs` via `has_subnormals`), accept the flushed
reference index as well: `ref_f = variants[1][1][0]`, `exact = (g == ref) | (g == ref_f)` (with
the same keepdims handling). Equivalently, compute the tie reference as the first occurrence in
`ftz(x)`. Add a regression test that uses the two columns above.

## Evidence

`repro.py`: part 1 reproduces both fuzz cases and shows the flush; part 2 is the real
first-occurrence check (exit 1 only on a genuine violation).
`output_torch215.txt`, `output_torch291.txt`: exit 0 on both. Identical behaviour on 2.9.1.

Upstream: `gh search issues "mps subnormal"` returns #125051 (open, "MPS backend thinks that
subnormals are equal to zero"). No argmax tie issue exists (`mps argmax tie`, `mps argmax first
occurrence`: no results).
