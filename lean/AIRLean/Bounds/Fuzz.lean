/-!
# The fuzzer's bound formulas

Every tolerance formula of `airlean/fuzz/` that rests on the error models of `ErrorBounds.lean`,
`FormatBounds.lean` and `KernelBounds.lean` is defined here once, over `Rat`.
`lake exe airlean-test boundsgen` (`lean/Cmd/BoundsGen.lean`) translates these definitions into
`airlean/fuzz/bounds_gen.py`, which evaluates each one in outward-rounded float64 interval
arithmetic and returns an upper bound of the exact rational value; the fuzzer calls only that
module for these formulas. `Bounds/FuzzSound.lean` states the theorems in terms of these
definitions.

Arguments are nonnegative: `n`, `K`, `m` counts, `u` unit roundoffs, `A`, `S`, `G`, sums of
magnitudes, `tau` the flush allowance (`tolerance.flush_slack`). A term in `tau` (or `phi`, `f`)
belongs to the flush-to-zero argument of docs/lean.md, outside the rounding model: a bound is
nondecreasing in it, so the theorems (proved for `tau = 0`) hold for every `tau ≥ 0`.
-/

namespace AIRLean.Bounds

/-! ## Helpers -/

/-- `max(x, 0)`. -/
def pos (x : Rat) : Rat := if x ≤ 0 then 0 else x

/-- `max(x, 1)`. -/
def atLeastOne (x : Rat) : Rat := if x ≤ 1 then 1 else x

/-- The larger of two bounds. -/
def bmax (x y : Rat) : Rat := if x ≤ y then y else x

/-- The smaller of two bounds. -/
def bmin (x y : Rat) : Rat := if x ≤ y then x else y

/-- `c * A`, for a coefficient computed separately (a maximum over chunk lengths). -/
def scaled (c A : Rat) : Rat := c * A

/-- The relative error of a rounded square of a rounded value: `(1 + u)^3 - 1` (written without
the cancellation, so that its float64 evaluation is exact for the formats' `u`). -/
def sqW (u : Rat) : Rat := u * (3 + u * (3 + u))

/-- One more rounding of a value within `E` of an exact value of magnitude at most `A`
(`ErrorBounds.round_out`). -/
def roundOut (E A u : Rat) : Rat := E + u * (A + E)

/-- `roundOut` in relative form (`A = 1`). -/
def roundRel (e u : Rat) : Rat := e + u * (1 + e)

/-- One more relative rounding `e` after a relative error `t` (`FormatBounds.rel_step`). -/
def relStep (t e : Rat) : Rat := t + e + t * e

/-- `ErrorBounds.total`: a tree of `n` leaves with leaf error `w` is within this times `A`. -/
def totalCoef (n u w : Rat) : Rat := pos (n - 1) * u * (1 + w) + w

/-! ## Sums and means -/

/-- `ops_reduce.sum_bound`, `ops_reduce.cumsum_bound`, the scatter-add bound and the 1-norm:
`(n + 2) u Σ|x|` (`ErrorBounds.sum_python`). -/
def sumBound (n u A : Rat) : Rat := (n + 2) * u * A

/-- The mean before any rounding to the output type: `|m̂ - m|` is at most this
(`ErrorBounds.mean_bound`). -/
def meanErr (n u A : Rat) : Rat := (n * u + pos (n - 1) * u * u) * A / atLeastOne n

/-- `ops_reduce.sum_bound(mean=True)`: the mean rounded to the output type. -/
def meanBound (n u A : Rat) : Rat := ((n + 2) * u + pos (n - 1) * u * u) * A / atLeastOne n

/-- `opbase.sum_overflows`: every partial sum of a tree of `n` leaves with leaf error `w` and
`Σ|x| = A` is at most this in magnitude (`FormatBounds.add_operand_mag`). -/
def ovfBound (n u w A : Rat) : Rat := (1 + pos (n - 1) * u) * (1 + w) * A

/-! ## Dot products -/

/-- The coefficient of a dot product of length `n` (`FormatBounds.dot_any`). -/
def dotCoef (n u : Rat) : Rat := (n + 2) * u + pos (n - 1) * u * u

/-- A dot product of length `n` rounded to the output type: `dotCoef n u * Σ|a b|`
(`ops_linalg.mm_bound`, `ops_linalg.conv_bound`, `ops_mlx_extra.seg_bound`,
`ops_mlx_extra.gmm_bound`, `ops_mlx_extra.convt_bound`). -/
def dotBound (n u A : Rat) : Rat := dotCoef n u * A

/-- Block-masked matmul: masked products carry `sqW u`, then the output mask's product
and the output rounding. -/
def maskedCoef (n u : Rat) : Rat := roundRel (roundRel (totalCoef n u (sqW u)) u) u

/-- `ops_mlx_extra.bmm_bound`: `maskedCoef n u * Σ|a b|`. -/
def maskedBound (n u A : Rat) : Rat := maskedCoef n u * A

/-- One chunk of `m` weights of a quantization group (`FormatBounds.affine_chunk`). -/
def qmmChunk (m u : Rat) : Rat := ((m * u + pos (m - 1) * u * u) * (1 + u) + u) * (1 + u) + u

/-- `ops_misc.qmm_coef_max`: chunks of at most `m` of `K` terms, a tree over the chunks and the output
rounding (`FormatBounds.tree_abs`, `ErrorBounds.round_out`), times `A' = Σ|x|(|s| q + |b|)`. -/
def qmmCoef (K m u : Rat) : Rat :=
  roundRel ((K - m) * u * (1 + qmmChunk m u) + qmmChunk m u) u

/-- `ops_linalg.addmm_bound`: `alpha (a @ b) + beta c` (`KernelBounds.addmm_bound`); `al`, `be`
are `|alpha|`, `|beta|`, `C = |c|`, `s` the result's magnitude. -/
def addmmBound (K u A C al be s tau : Rat) : Rat :=
  let k := sqW u
  let E := (K * u + pos (K - 1) * u * u) * A
  let e := al * (E + k * (A + E)) + k * be * C + 2 * tau
  let e := roundOut e s u + tau
  roundOut e s u + tau

/-- `ops_linalg.mm_loose` for addmm: the epilogue's products stay below this. -/
def addmmOvf (K u A C al be : Rat) : Rat :=
  (al * (1 + K * u) * A + be * C) * ((1 + u) * (1 + u) * (1 + u) * (1 + u))

/-! ## Norms -/

/-- The 2-norm relative error: the sum of squares (`sqW` leaves), its square root
(`FormatBounds.norm2_bound`), then `sqrt` (4 ulp, `8u`), the rescaling and the output rounding
(`FormatBounds.rel_step`). -/
def norm2Rel (n u : Rat) : Rat :=
  let c := totalCoef n u (sqW u)
  let t := if c ≤ 1 then c / (2 - c) else c
  relStep (relStep (relStep t (8 * u)) u) u

/-- `ops_reduce.norm_bound` for `ord = 2`, `r` the norm. -/
def norm2Bound (n u r : Rat) : Rat := norm2Rel n u * r

/-- `1 / sqrt q'` with `|q' - q| ≤ g q`, `g < 1`, then rsqrt's 4 ulp (`KernelBounds.rsqrt_rel`). -/
def rsqrtRel (g u : Rat) : Rat := relStep (g / (2 - 2 * g)) (8 * u)

/-! ## Variance -/

/-- Two-pass variance: `|N V̂ - S2|` is at most this, with the mean from `meanErr`
(`ErrorBounds.var_bound`). -/
def varTwoPass (n u A S2 : Rat) : Rat :=
  let δ := meanErr n u A
  let c := roundRel (totalCoef n u (sqW u)) u
  n * δ * δ + c * (S2 + n * δ * δ)

/-- `ops_reduce.var_bound`, proved part: `varTwoPass / N` rounded to the output type. -/
def varBound (n u A S2 N r : Rat) : Rat := roundOut (varTwoPass n u A S2 / atLeastOne N) r u

/-- `ops_reduce.var_bound`, unproved part: the earlier heuristic for updating (Welford-style)
algorithms, which the model does not cover. `kappa` is the condition number, `M = max|x|`. -/
def varUpdating (n u kappa S2 M N : Rat) : Rat :=
  (4 * (n + 4) * u * kappa * S2 + n * (n * u * M) * (n * u * M)) / atLeastOne N

/-- `ops_reduce.var_loose`: a deviation `fl(x - m̂)` is at most `(1 + u)(2M + δ)`; every partial
sum of their rounded squares is below this. -/
def varOvf (n u M : Rat) : Rat :=
  let d := (1 + u) * (2 * M + (n * u + pos (n - 1) * u * u) * M)
  ovfBound n u u (n * d * d)

/-! ## Rescaled sums of exponentials -/

/-- `|Ŝ - S| ≤ β S` (`KernelBounds.rescaled_bound`). -/
def rescaledBeta (n u G S : Rat) : Rat := (pos (n - 1) * u * G + (G - S)) / S

/-- `Ŝ ≤ (1 + (n - 1) u) G` (`KernelBounds.rescaled_range`). -/
def rescaledMax (n u G : Rat) : Rat := (1 + pos (n - 1) * u) * G

/-- `ops_nn.softmax_bound`: `(α + β) y / (1 - β)` (`KernelBounds.softmax_rescaled`) when `β < 1`,
and whatever `β`, `1 ≤ Ŝ ≤ smax` bounds `ŷ`. `f` the flush term of the numerator. -/
def softmaxBound (n u G S α y f e tau : Rat) : Rat :=
  let β := rescaledBeta n u G S
  let crude := bmax (e * (1 + α) - y) (y - e * (1 - α) / rescaledMax n u G) + 4 * tau
  (if β < 1 then bmin (((α + β) * y + f / S) / (1 - β)) crude else crude) + 2 * tau

/-- `ops_reduce.lse_parts`: the computed `log Ŝ` is within this of `L = log S`. `lsm` is
`log smax`. `|log(1 + z)| ≤ |z| / (1 - |z|)` and the log's 4 ulp are assumptions (no `log` in
`Rat`). -/
def lseErr (n u G S L lsm : Rat) : Rat :=
  let β := rescaledBeta n u G S
  let lam := if β < 1 then bmin (β / (1 - β)) (bmax L (lsm - L)) else bmax L (lsm - L)
  lam + 9 * u * (L + lam)

/-- `ops_reduce.lse_bound`: `+ m` and the output rounding. -/
def lseBound (n u G S L lsm a : Rat) : Rat :=
  roundOut (roundOut (lseErr n u G S L lsm) a u) a u

/-- `ops_nn.log_softmax_bound`: `lse = |m + L|`, `xm = |x - m|`, `y` the result's magnitude. -/
def logSoftmaxBound (n u G S L lsm lse xm y : Rat) : Rat :=
  let e := roundOut (lseErr n u G S L lsm) lse u
  roundOut (roundOut e lse u + u * xm) y u

/-! ## RMS and layer norm -/

/-- `ops_nn.rms_bound`: the relative error `g` of the computed `mean(x²) + eps`; `S = Σ x²`,
`cnt` the squares below twice the smallest normal. -/
def rmsG (n u S cnt eps tau : Rat) : Rat :=
  let G := (1 + u) * S + 2 * tau * cnt
  let E := pos (n - 1) * u * G + (G - S)
  let q := S / atLeastOne n + eps
  (S * sqW u + E * (1 + sqW u)) / atLeastOne n / q + eps * (u * (2 + u)) / q +
    2 * tau / q

/-- `ops_nn.rms_bound` for `g < 1`: `rsqrtRel`, then `x r'`, the cast and `w` (`rel_step`). -/
def rmsBound (n u uo S cnt eps tau r : Rat) : Rat :=
  let t := rsqrtRel (rmsG n u S cnt eps tau) u
  r * relStep (relStep (relStep t u) uo) uo + 3 * tau

/-- `ops_nn._ln_parts`: the relative error `g` of the computed `var + eps` (two passes); `A = Σ|x|`,
`S2 = Σ (x - m)²`, `phi` the flush term of the squares. -/
def lnG (n u A S2 phi eps tau : Rat) : Rat :=
  let w := sqW u
  let δ := meanErr n u A + tau
  let T := S2 + n * δ * δ
  let ET := pos (n - 1) * u * ((1 + w) * T + phi) + w * T + phi
  let EV := (ET + u * (T + ET) + n * tau + n * δ * δ) / atLeastOne n
  let q := S2 / atLeastOne n + eps
  (EV + u * eps + u * (q + EV + u * eps) + tau) / q

/-- `ops_nn.ln_bound` for `g < 1`: `d = |x - m|`, `rs = 1 / sigma`, `w` the weight's magnitude,
`r` the result's: `d̂ r̂` (`KernelBounds.mul_err`), its roundings, `w z` and `+ b`
(`ErrorBounds.round_out`). -/
def lnBound (n ua u A S2 phi eps tau d rs w r : Rat) : Rat :=
  let δ := meanErr n ua A + tau
  let Ed := roundOut δ d ua
  let t := rsqrtRel (lnG n ua A S2 phi eps tau) ua
  let z := d * rs
  let e := Ed * rs * (1 + t) + z * t
  let e := e + ua * (z + e) + tau
  let e := e + u * (z + e) + tau
  let e := w * e + u * w * (z + e) + tau
  e + u * (r + e) + tau

/-! ## Formulas with no rounding model (no theorem)

The checks of ops whose error the theorems do not model (measured or heuristic tolerances), kept
here so that the fuzzer and `Fuzz/More.lean` use one expression. -/

/-- `ops_torch_extra.norm_check` (with the batch statistics): the relative error; `m1s` is
`mean|x| / σ`, `z = |x - μ| / σ`, `m2v = mean x² / σ²`. -/
def normRel (n u m1s z m2v : Rat) : Rat := (n + 8) * u * m1s * (1 + z) + (n + 8) * u * z * m2v

/-- `ops_torch_extra.norm_check`: `w`, `b` the magnitudes of the affine weight and bias, `ul` the
result's ulp. -/
def normBound (rel u z w b ul : Rat) : Rat := w * rel + 4 * u * (z * w + b) + 8 * ul

/-- `ops_mlx_grad.fft_vjp_bound`: `L = log₂ max(N, 2)`, `nrm` the scale of the result. -/
def fftBound (L N U nrm : Rat) : Rat := (40 * (L + 2) + 4 * N) * U * nrm

/-- `ops_nn.sdpa_check`: the error of one score, `A = |scale| Σ|q k|`, `s` the score's and `m` the
additive mask's magnitude. -/
def sdpaDs (Dh u A s m : Rat) : Rat := (Dh + 2) * u * A + 2 * u * s + 2 * u * m

/-- `ops_nn.sdpa_check`: `E = exp(ε) - 1` for `ε` twice the largest `sdpaDs` of the row, `T` keys,
`Pv = Σ P |v|`, `ul` the result's ulp. -/
def sdpaBound (E T u Pv ul : Rat) : Rat := (2 * E + (T + 16) * u) * Pv + 4 * ul

/-- `ops_mlx_extra2.cu_bound` (complex64 unary `f`): `F = |f(z)|`, `D = |z f'(z)|`, `e` an extra
absolute term, `ul` the result's ulp. -/
def cuBound (u F D e ul : Rat) : Rat := 64 * u * (F + D) + e + 4 * ul

/-- `ops_torch_extra._pert_bound`: `ul` the result's ulp, `mag` its magnitude, `dev` the largest
change under the input perturbations. -/
def pertBound (ul u mag dev : Rat) : Rat := 16 * ul + 64 * u * mag + 2 * dev

/-- `ops_torch_extra.complex_check`: the terms added for a complex result of magnitude `mag`. -/
def complexExtra (u mag ul : Rat) : Rat := 64 * u * mag + 16 * ul

/-- `ops_torch_extra._igamma_extra`: `small = 8 / a` for `0 < a < 1`, else 0; `r` the result. -/
def igammaExtra (u a x small r : Rat) : Rat := u * (2 * (a + x) + small) * r

end AIRLean.Bounds
