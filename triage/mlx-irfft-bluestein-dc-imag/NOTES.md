# MLX: GPU `irfft` keeps the imaginary part of the DC bin on Bluestein lengths, so `mx.grad` through `rfft` is wrong

Classification: found by AIRLean; public upstream since the pull request ml-explore/mlx#5108
(closed unmerged), see [BUGS.md](../../BUGS.md) N32. Wrong values on the GPU stream (no error
raised), CPU stream correct. Medium severity: silently wrong gradients of any real-valued loss through `mx.fft.rfft` / `rfftn` /
`rfft2` for 753 of the lengths 2..2048 (47, 59, 83, 94, 103, 107, 118, 137, ...), and a wrong
forward `irfft` of a spectrum whose DC bin is complex (the usual case after multiplying by a
complex filter, e.g. a Fourier-neural-operator layer).

Versions: MLX 0.32.5 (latest release, PyPI wheel) and main at 14e9a56 (2026-12-09, built from
source). Apple M4 Pro, macOS 27.2.

## Symptom (`repro.py`, `output_mlx0325.txt`; main identical: `output_mlx_main_14e9a56.txt`)

`irfft(X, n)` must ignore `Im(X[0])` (and `Im(X[n/2])` for even n): NumPy, PyTorch, the MLX CPU
stream and the MLX GPU for most lengths do. For lengths that the Metal FFT runs with the
single-kernel Bluestein algorithm, the GPU does not:

    irfft n= 47: max rel error vs NumPy  gpu 6.63e-02  cpu 1.03e-07
    irfft n=103: max rel error vs NumPy  gpu 2.78e-02  cpu 1.23e-07
    irfft n=101: max rel error vs NumPy  gpu 2.90e-07  cpu 1.14e-07   (Rader length: correct)

`FFT::vjp` of a real forward transform returns `irfftn(cotangent * mask, n) * n`, and the
cotangent of a real loss has a complex DC bin whenever the loss depends on `Im(X[0])` or mixes
the spectrum with complex coefficients, so gradients are wrong too:

    grad through rfft/irfft, n=103: max rel error vs float64  gpu 5.89e-02  cpu 1.24e-07
    grad sum(imag(rfft(x))), n=103, gpu: max abs error 1.00e+00   (cpu 1.71e-06)

(`d/dx sum(Im(rfft(x)))` is exactly `-sum_k sin(2 pi j k / n)`; the GPU is off by 1.0, which is
`Im(ct[0]) = 1` leaking into every element.) Losses that depend on the spectrum only through
`|X|^2` are not affected (their DC cotangent is real).

Affected lengths: exactly the n <= 2048 for which `plan_fft` (`mlx/backend/metal/fft.cpp`,
0.32.5 / main lines 117-190) chooses Bluestein inside one kernel: n has a prime factor
p > 13 with p - 1 not {2,3,5,7,11,13}-smooth, or two such factors (e.g. 289 = 17^2). A sweep of
every n in 2..599 plus 600..9000 step 37 (batch 1 and 2) found 142 failing lengths and the predicate `mlx_fft_inkernel_bluestein` in
`airlean/fuzz/triage.py` reproduces that set exactly. Larger lengths (four-step / multi-upload
Bluestein, n > 2048) and Stockham / Rader lengths are correct. `irfft2` / `irfftn` are affected
when the last axis has such a length.

## Root cause

`mlx/backend/metal/kernels/fft/readwrite.h`, `ReadWriter<float2, float>::load_padded`
(0.32.5 and main lines 544-591), the loader of the Bluestein IRFFT kernel (`bluestein_fft`,
`kernels/fft.h` line 493). It packs two real outputs into one complex FFT
(`Z_k = X_k + j Y_k`) and therefore must force the inputs whose imaginary part is undefined to be
real. It does that for the Nyquist bin only:

    bool last_val = length % 2 == 0 && index == length_over_2 - 1;
    if (last_val) { x = float2(x.x, 0); y = float2(y.x, 0); }

The non-Bluestein loader `ReadWriter<float2, float>::load` (lines 508-514) does it for both:

    bool first_val = index == 0;                       // "NumPy forces first input to be real"
    bool last_val = n % 2 == 0 && index == n_over_2 - 1;
    if (first_val || last_val) { ... }

so on the Bluestein path `Im(X[0])` of one row leaks into the packed partner row (and into the
row itself when the batch is odd). The gradient path is `FFT::vjp`, branch `real_ && !inverse_`
(0.32.5 `mlx/primitives.cpp` 2393-2423, main 2430-2462), which calls `fft::irfftn` on the
masked cotangent.

## Fix (verified on main)

`patch_main.diff` (against main 14e9a56) adds the missing `first_val` test to `load_padded`.
main + patch (`output_mlx_main_patched.txt`): every check of `repro.py` agrees with NumPy /
float64 within 6e-6; the 1664-case length sweep has 0 failures (unpatched: 282); 2-D `irfft2`
on (5, 47) and (3, 103) is fixed; MLX's own `python/tests/test_fft.py` passes (28 tests, 4
skipped). The new fuzz families (below) give no candidate in 1200 GPU + CPU evaluations on the
patched build.

## Upstream search (read-only, 2026-12-10)

`gh search issues/prs --repo ml-explore/mlx` for "irfft", "irfft imaginary", "irfft DC",
"irfft non-hermitian", "bluestein", "rfft grad", "fft vjp", "fft gradient wrong", "FFT prime
size": #2034 (closed 2025, a different irfft bug at n_fft = 6144, fixed in 0.25), #4733 (FFT
out-of-bounds write), #3972 (bf16 Bluestein), PRs #4637 / #4138 (FFT vmap / jvp shapes),
#4084 / #4013 (Bluestein performance / large sizes). None covered this before ml-explore/mlx#5108.

## How it was found

New AIRLean fuzz family `fft_vjp` (op `rfft_vjp`, analytic float64 gradient reference), first
seen as GPU-vs-CPU gradient disagreement for `rfft(x, n=103)`; the forward family `irfft_cdc`
(complex DC bin) isolates the forward bug. The existing forward `fft` family feeds `irfft`
only Hermitian-consistent spectra (the rfft of a real signal), which hides it. Known-bug
signature: `mlx-irfft-bluestein-dc-imag` (ops `irfft_cdc`, `rfft_vjp`).

## Files

- `repro.py`: forward irfft with a complex DC bin, a Fourier-layer gradient, and the exact
  `d/dx sum(Im(rfft(x)))` example; GPU and CPU vs NumPy / float64.
- `output_mlx0325.txt`, `output_mlx_main_14e9a56.txt`, `output_mlx_main_patched.txt`.
- `patch_main.diff` (against main 14e9a56).
