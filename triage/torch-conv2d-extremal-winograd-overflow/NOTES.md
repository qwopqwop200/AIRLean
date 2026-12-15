# torch conv2d float32: NaN/inf at finite-result elements with near-overflow inputs

**Classification: CONVENTION / OUT-OF-CONTRACT** (documented extremal-value behaviour). Not reported
as a bug.

Finding: `torch-conv2d-float32-special-1cd55478` (torch 2.15.0, CONFIRMED by the fuzzer). x is
(1,33,7,1), w is (64,33,3,3), with bias, padding (1,2), no dilation, groups 1. The recorded inputs
are in `inputs.npz`.

## Facts (`repro.py`, identical on 2.15.0 and 2.9.1)

- Inputs are at the edge of the range. max|x| = 3.25e32 (the generator clips each value to
  FLT_MAX*2^-20) and max|w| = 1.55e6, so single products x*w reach **4.85e38 > FLT_MAX**, and 23
  exact outputs exceed FLT_MAX.
- MPS returns ±inf/NaN at 20/1344 elements whose exact value is finite. CPU does so at 1. Some
  of these elements cannot overflow in any direct summation order: min sum|x*w| over them is
  5.3e-4 * FLT_MAX (e.g. exact -4.46e35). So the overflow happens in an internal intermediate
  of MPS's convolution algorithm that combines several inputs and taps before multiplying (for
  example Winograd-style transforms; MPSGraph internals are not visible). That intermediate is
  then spread to neighbouring outputs.
- The same element through a 1-output-channel conv on MPS (a different internal algorithm) is
  correct, e.g. [c62,h0,w1] gives -3.461e37 instead of -inf.
- Halving x, which simply halves the exact result, removes every wrong element.

## Why out of contract

PyTorch's numerical accuracy notes (`docs/source/notes/numerical_accuracy.md`, "Extremal values")
say: "When inputs contain large values such that intermediate results may overflow the range of
the used datatype, the end result may overflow too, even though it is representable in the
original datatype." These inputs already contain products beyond FLT_MAX. The umbrella
pytorch/pytorch#203520 (open) collects such cases and asks for comments there instead of new
issues. A comment there is the most this could become; it is not a standalone bug.

## Fuzzer fix

`airlean/fuzz/ops_linalg.py`:
1. `conv_loose`: make the loose mask **tensor-wide** (at least per output channel). Transform
   algorithms move an intermediate overflow to tile-mates whose own `sum|terms|` is small:
   `A = _conv_cl(x, c.params, c, absval=True); return np.broadcast_to(A.max() >= D.max_finite(c.dtype) * 2.0**-10, A.shape)`.
2. `conv_gen`: the comment says "magnitudes well below overflow", but clipping each factor to
   `max_finite * 2^-20` does not bound the *products*. Bound the product instead, e.g. clip w to
   `max_finite * 2^-20 / (lim_x * K)` with K = Cin/groups * prod(kernel), so inputs only reach the
   extremal regime on purpose.
