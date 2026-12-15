# torch.remainder (float) on MPS: x - y*floor(x/y) loses large quotients and infinite divisors

**Classification: FIXED-ON-MAIN** (pytorch/pytorch#200266, fixed by #200267, merged to main on
2026-10-08 and not in v2.15.0).

Findings: `torch-remainder-float32-value-a96fb86e`, `-float32-value-027ecaa8`,
`-float16-special-dd101bde`, `-float16-special-7ef03abd`, `-float16-value-513c3f2b`,
`-float16-value-bf412f70`, `-bfloat16-value-57dd8524`, `-bfloat16-value-b76e232b`,
`-bfloat16-special-e701d70f`, and the SUSPECT `-float32-special-768578f7` and
`-bfloat16-special-5b6940f2`.

## Root cause

v2.15.0 `c10/metal/utils.h` (checked in the installed headers of the torch215 venv):
`return x_f - y_f * floor_divide(x_f, y_f);`, evaluated in float32.
- An infinite divisor gives `x - inf*0` = NaN (Python and CPU: x, or y when the signs differ).
- A large quotient loses all precision: remainder(1.2987e38, 88.7) gives **6.9e30** (exact
  0.576), so |r| is far above |y|, which the documented contract forbids.
- A subnormal quotient is flushed to 0, so remainder(0.0844, -FLT_MAX) gives 0.0844, with the
  wrong sign (exact -FLT_MAX).
- float16/bfloat16 sign errors: remainder(-5096, 0.0484) gives -3.05e-5 (exact 0.0484).

Docs: "Computes Python's modulus operation entrywise. The result has the same sign as the divisor
other and its absolute value is less than that of other." CPU and CUDA use fmod plus a sign
correction and get all cases right.

Main (`c10/metal/utils.h` after #200267): `mod = fmod(x_f, y_f); if (mod != 0 && (y_f < 0) != (mod < 0)) mod += y_f;`.

## Evidence (`repro.py`)

Ten fuzz inputs, public API, fresh process. The release (2.15.0 and 2.9.1) is wrong on **10/10**
while CPU equals the exact Python modulus on 10/10. Main's kernel was compiled with
`torch.mps.compile_shader` (its function body copied verbatim) and run on the same GPU and
inputs: correct on **10/10**. Exit 1 on both releases (the bug reproduces). The 2.15 header
also confirms the old formula.

`gh api repos/pytorch/pytorch/compare/v2.15.0...075e7179ce` reports "diverged": the fix commit is
not in the release. Upstream: issue #200266 (closed), PR #200267 (label Merged).

No fuzzer change is needed. This is a true positive. Add #200266 to a known-bug signature table (a new table consulted in
`airlean/fuzz/triage.py`) so these findings are auto-labelled.
