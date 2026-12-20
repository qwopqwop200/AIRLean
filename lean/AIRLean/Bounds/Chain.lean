import AIRLean.Bounds.FuzzSound

/-!
# Compositional floating-point error bounds: RMSNorm, LayerNorm, and SDPA

Closes the proof chain from the primitive summation-tree, variance, inverse-square-root, and
rescaled-softmax theorems (`ErrorBounds`, `FormatBounds`, `KernelBounds`, `Bounds/FuzzSound`)
to the composite ML kernel bounds in `Bounds/Fuzz.lean`:

* `rmsG_sound`, `rmsBound_sound` — RMSNorm: sum of rounded squares (`Ev u u`), division by `n`,
  `+ eps`, inverse square root (`rsqrtRel_sound`), multiplication by `x`, cast to output precision
  `uo`, and weight scaling `w`, matching `Bounds.rmsG` and `Bounds.rmsBound`.
* `lnG_sound`, `lnBound_sound` — LayerNorm: two-pass mean (`Ev ua 0`) and variance
  (`Ev ua (sqW ua)`), `+ eps`, inverse square root (`rsqrtRel_sound`), centred deviation
  `fl(x - m̂)`, product (`mul_err`), cast to output precision `u`, affine weight `wt`, and bias
  `bias`, matching `Bounds.lnG` and `Bounds.lnBound`.
* `sdpaDs_sound`, `sdpaChain_sound`, `sdpaBound_sound` — Scaled Dot-Product Attention: score
  dot product + scaling + additive mask (`Bounds.sdpaDs`), rescaled softmax weights
  (`KernelBounds.softmax_rescaled`) under a non-overflowing softmax denominator (`β < 1`), and
  value-weighted summation (`Ev u wV`), giving both the unconditional compositional bound
  (`sdpaChain_sound`) and the conditional `Bounds.sdpaBound` bound under bounded logits.
-/

namespace AIRLean.Bounds
open AIRLean.ErrorBounds AIRLean.FormatBounds AIRLean.KernelBounds

/-! ## Helper lemmas -/

/-- Signed version of `rel_step`: if `|x' - x| ≤ t * |x|` and `y = x' * (1 + ρ)` with `|ρ| ≤ e`,
then `|y - x| ≤ relStep t e * |x|`. -/
theorem rel_step_signed {x x' y t e ρ : Rat} (h : ab (x' - x) ≤ t * ab x) (hρ : ab ρ ≤ e)
    (hy : y = x' * (1 + ρ)) : ab (y - x) ≤ relStep t e * ab x := by
  have hx' : ab x' ≤ (1 + t) * ab x := by
    have := ab_add x (x' - x)
    have : x + (x' - x) = x' := by grind
    grind
  have k := ab_mul_le (y := x') hρ
  have he : 0 ≤ e := by have := ab_nonneg ρ; grind
  have m := mul_le_l hx' he
  have tri := ab_add (x' - x) (ρ * x')
  subst hy
  have eq : x' * (1 + ρ) - x = (x' - x) + ρ * x' := by grind
  rw [eq]
  unfold relStep
  grind

/-- Monotonicity of `roundOut E A u = E + u * (A + E)` in `E`. -/
theorem roundOut_mono {E₁ E₂ A u : Rat} (hu : 0 ≤ u) (hE : E₁ ≤ E₂) :
    roundOut E₁ A u ≤ roundOut E₂ A u := by
  unfold roundOut
  have := mul_le_l (show A + E₁ ≤ A + E₂ by grind) hu
  grind

/-- Monotonicity of `roundRel e u = e + u * (1 + e)` in `e`. -/
theorem roundRel_mono {e₁ e₂ u : Rat} (hu : 0 ≤ u) (he : e₁ ≤ e₂) :
    roundRel e₁ u ≤ roundRel e₂ u := by
  unfold roundRel
  have := mul_le_l (show 1 + e₁ ≤ 1 + e₂ by grind) hu
  grind

/-- `totalCoef n u w` is monotone in `w` when `1 ≤ n` and `0 ≤ u`. -/
theorem totalCoef_mono {n u w₁ w₂ : Rat} (hn : 1 ≤ n) (hu : 0 ≤ u) (hw : w₁ ≤ w₂) :
    totalCoef n u w₁ ≤ totalCoef n u w₂ := by
  unfold totalCoef
  rw [pos_of_nonneg (by grind)]
  have := mul_le_l (show 1 + w₁ ≤ 1 + w₂ by grind) (nn (show 0 ≤ n - 1 by grind) hu)
  grind

/-! ## RMSNorm (`Bounds.rmsG`, `Bounds.rmsBound`) -/

/-- **RMSNorm denominator relative error (`Bounds.rmsG`):**
Let `v` sum the `n` rounded squares (`Ev u u n v p P S S`, `S = Σ x²`), and let
`qh = (v / n) * (1 + ρs) + eps * (1 + ρe)` model the division by `n`, optional cast, and `+ eps`
roundings (`|ρs| ≤ sqW u = (1 + u)³ - 1`, `|ρe| ≤ u * (2 + u) = (1 + u)² - 1`).
Then for every `cnt ≥ 0` and `tau ≥ 0`, `|qh - (S / n + eps)| ≤ rmsG n u S cnt eps tau * (S / n + eps)`. -/
theorem rmsG_sound {u n v p P S eps cnt tau qh ρs ρe : Rat}
    (hu : 0 ≤ u) (hu1 : u ≤ 1) (heps : 0 ≤ eps) (hcnt : 0 ≤ cnt) (htau : 0 ≤ tau)
    (hsum : Ev u u n v p P S S) (hq : 0 < S / n + eps)
    (hqh : qh = (v / n) * (1 + ρs) + eps * (1 + ρe))
    (hρs : ab ρs ≤ sqW u) (hρe : ab ρe ≤ u * (2 + u)) :
    ab (qh - (S / n + eps)) ≤ rmsG n u S cnt eps tau * (S / n + eps) := by
  obtain ⟨hn, hS, -⟩ := leaves hu hsum
  have hn0 : n ≠ 0 := by grind
  have hnpos : 0 < n := by grind
  have hsumE := total hu hu1 hu hsum
  have hsw0 : 0 ≤ sqW u := sqW_nonneg hu
  -- Define G = (1 + u) * S + 2 * tau * cnt and E = (n - 1) * u * G + (G - S)
  let G := (1 + u) * S + 2 * tau * cnt
  let E := (n - 1) * u * G + (G - S)
  have htc : 0 ≤ 2 * tau * cnt := nn (show 0 ≤ 2 * tau by grind) hcnt
  have hE_ge : ((n - 1) * u * (1 + u) + u) * S ≤ E := by
    have hG_ge : (1 + u) * S ≤ G := by dsimp only [G]; grind
    have m1 := mul_le_l hG_ge (nn (show 0 ≤ n - 1 by grind) hu)
    dsimp only [E, G]
    grind
  have hvS : ab (v - S) ≤ E := Rat.le_trans hsumE hE_ge
  have hE0 : 0 ≤ E := Rat.le_trans (ab_nonneg (v - S)) hvS
  -- Split qh - (S / n + eps) = ((v - S) / n) * (1 + ρs) + (S / n) * ρs + eps * ρe
  have hdiff : qh - (S / n + eps) = ((v - S) / n) * (1 + ρs) + (S / n) * ρs + eps * ρe := by
    rw [hqh, Rat.div_def, Rat.div_def, Rat.div_def]
    grind
  have h1ρs : ab (1 + ρs) ≤ 1 + sqW u := by
    have := ab_add 1 ρs
    have h1 : ab (1 : Rat) = 1 := ab_of_nonneg (by grind)
    grind
  have hdiv_ab : ab ((v - S) / n) = ab (v - S) / n := by
    rw [Rat.div_def, Rat.div_def, ab_mul, ab_of_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr hnpos))]
  have hSdiv_ab : ab (S / n) = S / n := ab_of_nonneg (div_nonneg hS hnpos)
  have hterm1 : ab (((v - S) / n) * (1 + ρs)) ≤ (E / n) * (1 + sqW u) := by
    rw [ab_mul, hdiv_ab]
    have h1 : ab (v - S) / n ≤ E / n := by
      rw [Rat.div_def, Rat.div_def]
      exact Rat.mul_le_mul_of_nonneg_right hvS (Rat.le_of_lt (Rat.inv_pos.mpr hnpos))
    have h2 := Rat.mul_le_mul_of_nonneg_right h1 (ab_nonneg (1 + ρs))
    have h3 := mul_le_l h1ρs (div_nonneg hE0 hnpos)
    grind
  have hterm2 : ab ((S / n) * ρs) ≤ (S / n) * sqW u := by
    rw [ab_mul, hSdiv_ab]
    exact mul_le_l hρs (div_nonneg hS hnpos)
  have hterm3 : ab (eps * ρe) ≤ eps * (u * (2 + u)) := by
    rw [ab_mul, ab_of_nonneg heps]
    exact mul_le_l hρe heps
  have htri : ab (qh - (S / n + eps)) ≤ (E / n) * (1 + sqW u) + (S / n) * sqW u + eps * (u * (2 + u)) := by
    rw [hdiff]
    have t1 := ab_add (((v - S) / n) * (1 + ρs) + (S / n) * ρs) (eps * ρe)
    have t2 := ab_add (((v - S) / n) * (1 + ρs)) ((S / n) * ρs)
    grind
  have hcomb : (E / n) * (1 + sqW u) + (S / n) * sqW u = (S * sqW u + E * (1 + sqW u)) / n := by
    rw [Rat.div_def, Rat.div_def, Rat.div_def]
    grind
  have hqne : S / n + eps ≠ 0 := by grind
  unfold rmsG
  rw [pos_of_nonneg (by grind), atLeastOne_of_one_le hn]
  have hrhs : ((S * sqW u + E * (1 + sqW u)) / n / (S / n + eps) +
      eps * (u * (2 + u)) / (S / n + eps) + 2 * tau / (S / n + eps)) * (S / n + eps) =
      (S * sqW u + E * (1 + sqW u)) / n + eps * (u * (2 + u)) + 2 * tau := by
    rw [Rat.add_mul, Rat.add_mul, Rat.div_mul_cancel hqne, Rat.div_mul_cancel hqne,
      Rat.div_mul_cancel hqne]
  dsimp only [E, G] at htri hcomb hrhs ⊢
  grind

/-- **RMSNorm full chain (`Bounds.rmsBound`):**
Composes sum-of-squares (`Ev u u`), `+ eps` (`rmsG_sound`), inverse square root (`rsqrtRel_sound`
when `rmsG < 1`), multiplication by `x` (rounding `u`), cast to output format (`uo`), and weight
multiplication `w` (`uo`). For every `cnt ≥ 0` and `tau ≥ 0`, the computed output `y` satisfies
`|y - x * w * r| ≤ rmsBound n u uo S cnt eps tau |x * w * r|`. -/
theorem rmsBound_sound {u uo n v p P S eps cnt tau qh ρs ρe r rh r' ρr x w y ρm ρc ρw : Rat}
    (hu : 0 ≤ u) (hu1 : u ≤ 1) (heps : 0 ≤ eps) (hcnt : 0 ≤ cnt) (htau : 0 ≤ tau)
    (hsum : Ev u u n v p P S S) (hq : 0 < S / n + eps)
    (hqh : qh = (v / n) * (1 + ρs) + eps * (1 + ρe))
    (hρs : ab ρs ≤ sqW u) (hρe : ab ρe ≤ u * (2 + u))
    (hg1 : rmsG n u S cnt eps tau < 1)
    (hr : 0 ≤ r) (hrh : 0 ≤ rh)
    (hrq : r * r * (S / n + eps) = 1) (hrqh : rh * rh * qh = 1)
    (hr' : r' = rh * (1 + ρr)) (hρr : ab ρr ≤ 8 * u)
    (hy : y = (x * w * r') * (1 + ρm) * (1 + ρc) * (1 + ρw))
    (hρm : ab ρm ≤ u) (hρc : ab ρc ≤ uo) (hρw : ab ρw ≤ uo) :
    ab (y - x * w * r) ≤ rmsBound n u uo S cnt eps tau (ab (x * w * r)) := by
  have hg := rmsG_sound hu hu1 heps hcnt htau hsum hq hqh hρs hρe
  have hrs := rsqrtRel_sound hq hr hrh hrq hrqh hg hg1 hr' hρr
  let t := rsqrtRel (rmsG n u S cnt eps tau) u
  have hbase : ab (x * w * r' - x * w * r) ≤ t * ab (x * w * r) := by
    have heq : x * w * r' - x * w * r = (x * w) * (r' - r) := by grind
    rw [heq, ab_mul, ab_mul (x * w) r, ab_of_nonneg hr]
    have := mul_le_l hrs (ab_nonneg (x * w))
    grind
  have s1 := rel_step_signed hbase hρm rfl
  have s2 := rel_step_signed s1 hρc rfl
  have s3 := rel_step_signed s2 hρw hy
  unfold rmsBound
  dsimp only [t] at s3 ⊢
  grind

/-! ## LayerNorm (`Bounds.lnG`, `Bounds.lnBound`) -/

/-- **LayerNorm denominator relative error (`Bounds.lnG`):**
Two-pass mean (`Ev ua 0`) and variance (`Ev ua (sqW ua)`), division by `n`, `+ eps` (rounding
`eps` and the addition by `ua`). For every `phi ≥ 0` and `tau ≥ 0`,
`|qh - (S2 / n + eps)| ≤ lnG n ua A S2 phi eps tau * (S2 / n + eps)`. -/
theorem lnG_sound {ua n v₁ p₁ P₁ A v₂ p₂ P₂ Vh ρ₁ ρ₂ m mh eps phi tau qh ρe ρa : Rat}
    (xs : List Rat) (hua : 0 ≤ ua) (hua1 : ua ≤ 1) (heps : 0 ≤ eps) (hphi : 0 ≤ phi) (htau : 0 ≤ tau)
    (hn : n = xs.length) (hm : n * m = xs.sum)
    (h₁ : Ev ua 0 n v₁ p₁ P₁ xs.sum A) (hmh : n * mh = v₁ * (1 + ρ₁)) (hρ₁ : ab ρ₁ ≤ ua)
    (h₂ : Ev ua (sqW ua) n v₂ p₂ P₂ (sq mh xs) (sq mh xs))
    (hV : n * Vh = v₂ * (1 + ρ₂)) (hρ₂ : ab ρ₂ ≤ ua)
    (hq : 0 < sq m xs / n + eps)
    (hqh : qh = (Vh + eps * (1 + ρe)) * (1 + ρa))
    (hρe : ab ρe ≤ ua) (hρa : ab ρa ≤ ua) :
    ab (qh - (sq m xs / n + eps)) ≤ lnG n ua A (sq m xs) phi eps tau * (sq m xs / n + eps) := by
  obtain ⟨hn1, -⟩ := leaves (Rat.le_refl) h₁
  have hnpos : 0 < n := by grind
  have hn0 : n ≠ 0 := by grind
  have hsw0 : 0 ≤ sqW ua := sqW_nonneg hua
  -- Pass 1: |mh - m| ≤ meanErr n ua A ≤ δ
  have hδ0 := meanErr_sound hua hua1 h₁ hm hmh hρ₁
  let δ := meanErr n ua A + tau
  have hδ : ab (mh - m) ≤ δ := by dsimp only [δ]; grind
  have hδ_nn : 0 ≤ δ := Rat.le_trans (ab_nonneg (mh - m)) hδ
  -- Shift: sq mh xs = sq m xs + n * (m - mh)² ≤ sq m xs + n * δ² = T
  have hshift := sq_dev_shift xs m mh (by rw [← hn]; exact hm)
  rw [← hn] at hshift
  have hmd2 : (m - mh) * (m - mh) ≤ δ * δ := by
    have hsym : ab (m - mh) = ab (mh - m) := by
      rw [show m - mh = (-1) * (mh - m) by grind, ab_mul]; simp [ab]; grind
    have h1 : ab (m - mh) ≤ δ := by grind
    have hsq : (m - mh) * (m - mh) = ab (m - mh) * ab (m - mh) := by
      rw [← ab_mul]; exact (ab_of_nonneg (msq _)).symm
    rw [hsq]
    have := mul_le_l h1 (ab_nonneg (m - mh))
    have := Rat.mul_le_mul_of_nonneg_right h1 hδ_nn
    grind
  let T := sq m xs + n * δ * δ
  have hTm : sq mh xs ≤ T := by
    have := mul_le_l hmd2 (show 0 ≤ n by grind)
    dsimp only [T]; rw [hshift]; grind
  have hT_nn : 0 ≤ T := Rat.le_trans (sq_nonneg mh xs) hTm
  -- Pass 2: sum of squared deviations
  let w := sqW ua
  let ET := (n - 1) * ua * ((1 + w) * T + phi) + w * T + phi
  have hv2 := total hua hua1 hsw0 h₂
  have hET_ge : ((n - 1) * ua * (1 + w) + w) * sq mh xs ≤ ET := by
    have h1 : (1 + w) * sq mh xs ≤ (1 + w) * T + phi := by
      have := mul_le_l hTm (show 0 ≤ 1 + w by grind)
      grind
    have m1 := mul_le_l h1 (nn (show 0 ≤ n - 1 by grind) hua)
    have m2 := mul_le_l hTm hsw0
    dsimp only [ET, w]; grind
  have hv2E : ab (v₂ - sq mh xs) ≤ ET := Rat.le_trans hv2 hET_ge
  have hET_nn : 0 ≤ ET := Rat.le_trans (ab_nonneg (v₂ - sq mh xs)) hv2E
  have hs_le_T : ab (sq mh xs) ≤ T := by rw [ab_of_nonneg (sq_nonneg mh xs)]; exact hTm
  have hr2 := round_out hv2E hs_le_T hua (r := n * Vh) (ρ := v₂ * ρ₂) (by rw [hV]; grind)
    (rel_round hρ₂)
  -- |n * Vh - sq m xs| ≤ ET + ua * (T + ET) + n * δ² ≤ ET + ua * (T + ET) + n * tau + n * δ²
  have hnVh : ab (n * Vh - sq m xs) ≤ ET + ua * (T + ET) + n * tau + n * δ * δ := by
    have tri := ab_add (n * Vh - sq mh xs) (sq mh xs - sq m xs)
    have hsub : sq mh xs - sq m xs = n * ((m - mh) * (m - mh)) := by rw [hshift]; grind
    have habsub : ab (sq mh xs - sq m xs) ≤ n * (δ * δ) := by
      rw [hsub, ab_of_nonneg (nn (show 0 ≤ n by grind) (msq (m - mh)))]
      exact mul_le_l hmd2 (show 0 ≤ n by grind)
    have hntau : 0 ≤ n * tau := nn (show 0 ≤ n by grind) htau
    grind
  -- Divide by n: |Vh - sq m xs / n| ≤ EV
  let EV := (ET + ua * (T + ET) + n * tau + n * δ * δ) / n
  have hVh : ab (Vh - sq m xs / n) ≤ EV := by
    apply le_div_of_mul_le hnpos
    have hd : n * (Vh - sq m xs / n) = n * Vh - sq m xs := by
      have := Rat.div_mul_cancel (a := sq m xs) hn0; grind
    have : ab (n * (Vh - sq m xs / n)) = n * ab (Vh - sq m xs / n) := by
      rw [ab_mul, ab_of_nonneg (show 0 ≤ n by grind)]
    rw [← this, hd]; exact hnVh
  -- Add eps with rounding ρe and outer addition rounding ρa
  let q := sq m xs / n + eps
  have hpre : ab ((Vh + eps * (1 + ρe)) - q) ≤ EV + ua * eps := by
    have heq : Vh + eps * (1 + ρe) - q = (Vh - sq m xs / n) + eps * ρe := by dsimp only [q]; grind
    rw [heq]
    have tri := ab_add (Vh - sq m xs / n) (eps * ρe)
    have he : ab (eps * ρe) ≤ ua * eps := by
      rw [ab_mul, ab_of_nonneg heps]
      have := mul_le_l hρe heps
      grind
    grind
  have hqab : ab q ≤ q := by rw [ab_of_nonneg (Rat.le_of_lt hq)]; exact Rat.le_refl
  have hfinal := round_out hpre hqab hua (r := qh) (ρ := (Vh + eps * (1 + ρe)) * ρa)
    (by rw [hqh]; grind) (rel_round hρa)
  have hqne : q ≠ 0 := by grind
  unfold lnG
  rw [pos_of_nonneg (by grind), atLeastOne_of_one_le hn1, Rat.div_mul_cancel hqne]
  dsimp only [EV, ET, T, w, δ, q] at hfinal ⊢
  grind

/-- **LayerNorm full chain (`Bounds.lnBound`):**
Composes two-pass mean (`Ev ua 0`), centred deviation `dh = (x - mh) * (1 + ρd)`, variance + `eps`
(`lnG_sound`), inverse square root (`rsqrtRel_sound` when `lnG < 1`), product `dh * r'`
(`mul_err`), normalize rounding (`ua`), output cast (`u`), affine weight `wt` (`u`), and bias
addition `bias` (`u`). Matches `Bounds.lnBound` verbatim for every `phi ≥ 0` and `tau ≥ 0`. -/
theorem lnBound_sound {ua u n v₁ p₁ P₁ A v₂ p₂ P₂ Vh ρ₁ ρ₂ m mh eps phi tau qh ρe ρa
    r rh r' ρr x dh ρd z₁ ρz₁ z₂ ρz₂ wt y₁ ρw bias y ρb : Rat}
    (xs : List Rat) (hua : 0 ≤ ua) (hua1 : ua ≤ 1) (hu : 0 ≤ u)
    (heps : 0 ≤ eps) (hphi : 0 ≤ phi) (htau : 0 ≤ tau)
    (hn : n = xs.length) (hm : n * m = xs.sum)
    (h₁ : Ev ua 0 n v₁ p₁ P₁ xs.sum A) (hmh : n * mh = v₁ * (1 + ρ₁)) (hρ₁ : ab ρ₁ ≤ ua)
    (h₂ : Ev ua (sqW ua) n v₂ p₂ P₂ (sq mh xs) (sq mh xs))
    (hV : n * Vh = v₂ * (1 + ρ₂)) (hρ₂ : ab ρ₂ ≤ ua)
    (hq : 0 < sq m xs / n + eps)
    (hqh : qh = (Vh + eps * (1 + ρe)) * (1 + ρa))
    (hρe : ab ρe ≤ ua) (hρa : ab ρa ≤ ua)
    (hg1 : lnG n ua A (sq m xs) phi eps tau < 1)
    (hr : 0 ≤ r) (hrh : 0 ≤ rh)
    (hrq : r * r * (sq m xs / n + eps) = 1) (hrqh : rh * rh * qh = 1)
    (hr' : r' = rh * (1 + ρr)) (hρr : ab ρr ≤ 8 * ua)
    (hdh : dh = (x - mh) * (1 + ρd)) (hρd : ab ρd ≤ ua)
    (hz₁ : z₁ = (dh * r') * (1 + ρz₁)) (hρz₁ : ab ρz₁ ≤ ua)
    (hz₂ : z₂ = z₁ * (1 + ρz₂)) (hρz₂ : ab ρz₂ ≤ u)
    (hy₁ : y₁ = (wt * z₂) * (1 + ρw)) (hρw : ab ρw ≤ u)
    (hy : y = (y₁ + bias) * (1 + ρb)) (hρb : ab ρb ≤ u) :
    ab (y - (wt * ((x - m) * r) + bias)) ≤
      lnBound n ua u A (sq m xs) phi eps tau (ab (x - m)) r (ab wt)
        (ab (wt * ((x - m) * r) + bias)) := by
  -- Step 1: mean error and centred deviation dh = (x - mh) * (1 + ρd)
  have hδ0 := meanErr_sound hua hua1 h₁ hm hmh hρ₁
  let δ := meanErr n ua A + tau
  have hxmh : ab ((x - mh) - (x - m)) ≤ δ := by
    have heq : (x - mh) - (x - m) = (-1) * (mh - m) := by grind
    have hm1 : ab (-1 : Rat) = 1 := by decide
    rw [heq, ab_mul, hm1, Rat.one_mul]; dsimp only [δ]; grind
  have hEd : ab (dh - (x - m)) ≤ roundOut δ (ab (x - m)) ua := by
    unfold roundOut
    exact round_out hxmh Rat.le_refl hua (r := dh) (ρ := (x - mh) * ρd) (by rw [hdh]; grind)
      (rel_round hρd)
  -- Step 2: rsqrt relative error
  have hg := lnG_sound xs hua hua1 heps hphi htau hn hm h₁ hmh hρ₁ h₂ hV hρ₂ hq hqh hρe hρa
  have hrs := rsqrtRel_sound hq hr hrh hrq hrqh hg hg1 hr' hρr
  let t := rsqrtRel (lnG n ua A (sq m xs) phi eps tau) ua
  have hr'_ab : ab r' ≤ (1 + t) * r := by
    have := ab_add r (r' - r); rw [ab_of_nonneg hr] at this; dsimp only [t]; grind
  -- Step 3: product dh * r' via mul_err
  let z_exact := (x - m) * r
  let z := ab (x - m) * r
  have hz_ab : ab z_exact = z := by dsimp only [z_exact, z]; rw [ab_mul, ab_of_nonneg hr]
  let Ed := roundOut δ (ab (x - m)) ua
  let e0 := Ed * r * (1 + t) + z * t
  have he0 : ab (dh * r' - z_exact) ≤ e0 := by
    have hm := mul_err (x - m) dh r r'
    have m1 := Rat.mul_le_mul_of_nonneg_right hEd (ab_nonneg r')
    have m2 := mul_le_l hr'_ab (Rat.le_trans (ab_nonneg (dh - (x - m))) hEd)
    have m3 := mul_le_l hrs (ab_nonneg (x - m))
    dsimp only [e0, Ed, z, z_exact, t] at hm m1 m2 m3 ⊢
    grind
  -- Step 4: normalize rounding (ua) -> e1
  let e1 := e0 + ua * (z + e0) + tau
  have he1 : ab (z₁ - z_exact) ≤ e1 := by
    have r1 := round_out he0 (by rw [hz_ab]; exact Rat.le_refl) hua (r := z₁) (ρ := (dh * r') * ρz₁)
      (by rw [hz₁]; grind) (rel_round hρz₁)
    dsimp only [e1]; grind
  -- Step 5: cast to output format (u) -> e2
  let e2 := e1 + u * (z + e1) + tau
  have he2 : ab (z₂ - z_exact) ≤ e2 := by
    have r2 := round_out he1 (by rw [hz_ab]; exact Rat.le_refl) hu (r := z₂) (ρ := z₁ * ρz₂)
      (by rw [hz₂]; grind) (rel_round hρz₂)
    dsimp only [e2]; grind
  -- Step 6: affine weight multiplication (u) -> e3
  let e3 := ab wt * e2 + u * ab wt * (z + e2) + tau
  have he3 : ab (y₁ - wt * z_exact) ≤ e3 := by
    have hwz : ab (wt * z₂ - wt * z_exact) ≤ ab wt * e2 := by
      rw [show wt * z₂ - wt * z_exact = wt * (z₂ - z_exact) by grind, ab_mul]
      exact mul_le_l he2 (ab_nonneg wt)
    have hwz_ab : ab (wt * z_exact) ≤ ab wt * z := by
      rw [ab_mul, hz_ab]; exact Rat.le_refl
    have r3 := round_out hwz hwz_ab hu (r := y₁) (ρ := (wt * z₂) * ρw)
      (by rw [hy₁]; grind) (rel_round hρw)
    dsimp only [e3]; grind
  -- Step 7: bias addition (u) -> lnBound
  have hpreb : ab ((y₁ + bias) - (wt * z_exact + bias)) ≤ e3 := by
    rw [show (y₁ + bias) - (wt * z_exact + bias) = y₁ - wt * z_exact by grind]
    exact he3
  have hfinal := round_out hpreb Rat.le_refl hu (r := y) (ρ := (y₁ + bias) * ρb)
    (by rw [hy]; grind) (rel_round hρb)
  unfold lnBound
  dsimp only [e3, e2, e1, e0, z, z_exact, t, Ed, δ] at hfinal ⊢
  grind

/-! ## Scaled Dot-Product Attention (`Bounds.sdpaDs`, `Bounds.sdpaBound`) -/

/-- **SDPA score error (`Bounds.sdpaDs`):**
For head dimension `Dh ≥ 1` with `4 * Dh * u ≤ 1`, a dot product `Ev u u Dh v p P s0 A0` scaled
by `scale` (rounded with `|ρ₁| ≤ u`) plus an additive mask `mask * (1 + ρm)` (`|ρm| ≤ u`)
rounded with `|ρ₂| ≤ u` is within `sdpaDs Dh u (|scale| * A0) |scale * s0 + mask| |mask|` of the
exact score `scale * s0 + mask`. -/
theorem sdpaDs_sound {u Dh v p P s0 A0 scale mask sh ρ₁ ρm ρ₂ : Rat}
    (hu : 0 ≤ u) (hcond : 4 * Dh * u ≤ 1)
    (hdot : Ev u u Dh v p P s0 A0)
    (hsh : sh = ((scale * v) * (1 + ρ₁) + mask * (1 + ρm)) * (1 + ρ₂))
    (hρ₁ : ab ρ₁ ≤ u) (hρm : ab ρm ≤ u) (hρ₂ : ab ρ₂ ≤ u) :
    ab (sh - (scale * s0 + mask)) ≤
      sdpaDs Dh u (ab scale * A0) (ab (scale * s0 + mask)) (ab mask) := by
  obtain ⟨hDh, hA0, hs0, -⟩ := leaves hu hdot
  have hu4 : 4 * u ≤ 1 := by
    have := mul_le_l (show 1 ≤ Dh by grind) (show 0 ≤ 4 * u by grind)
    grind
  have hu1 : u ≤ 1 := by grind
  have hA : 0 ≤ ab scale * A0 := nn (ab_nonneg scale) hA0
  let A := ab scale * A0
  -- Dot product error * |scale|
  have edot := dot_bound hu hu1 hdot
  have hsc : ab (scale * v - scale * s0) ≤ (Dh * u + (Dh - 1) * u * u) * A := by
    rw [show scale * v - scale * s0 = scale * (v - s0) by grind, ab_mul]
    have := mul_le_l edot (ab_nonneg scale)
    dsimp only [A]; grind
  have hsc0 : ab (scale * s0) ≤ A := by
    rw [ab_mul]; exact mul_le_l hs0 (ab_nonneg scale)
  -- Scale rounding ρ₁
  let E₁ := (Dh * u + (Dh - 1) * u * u) * A
  have hr1 := round_out hsc hsc0 hu (r := (scale * v) * (1 + ρ₁)) (ρ := (scale * v) * ρ₁)
    (by grind) (rel_round hρ₁)
  -- Mask rounding ρm and sum before ρ₂
  let E₂ := E₁ + u * (A + E₁)
  have hpre : ab (((scale * v) * (1 + ρ₁) + mask * (1 + ρm)) - (scale * s0 + mask)) ≤
      E₂ + u * ab mask := by
    have heq : (scale * v) * (1 + ρ₁) + mask * (1 + ρm) - (scale * s0 + mask) =
        ((scale * v) * (1 + ρ₁) - scale * s0) + mask * ρm := by grind
    rw [heq]
    have tri := ab_add ((scale * v) * (1 + ρ₁) - scale * s0) (mask * ρm)
    have hm : ab (mask * ρm) ≤ u * ab mask := by
      rw [ab_mul]; have := mul_le_l hρm (ab_nonneg mask); grind
    dsimp only [E₂, E₁]; grind
  -- Outer addition rounding ρ₂
  have hr2 := round_out hpre Rat.le_refl hu (r := sh)
    (ρ := ((scale * v) * (1 + ρ₁) + mask * (1 + ρm)) * ρ₂)
    (by rw [hsh]; grind) (rel_round hρ₂)
  -- Bound E₂ * (1 + u) ≤ (Dh + 2) * u * A using 4 * Dh * u ≤ 1 (so 4 * u ≤ 1)
  have hE2_coef : (Dh * u + (Dh - 1) * u * u) * (1 + u) * (1 + u) + u * (1 + u) ≤ (Dh + 2) * u := by
    -- Expand: (Dh + 1) u + 3 Dh u² + (3 Dh - 2) u³ + (Dh - 1) u⁴ ≤ (Dh + 2) u
    -- Each extra term is bounded via 4 * Dh * u ≤ 1 and 4 * u ≤ 1:
    -- 3 Dh u² ≤ (3/4) u, (3 Dh - 2) u³ ≤ (3/16) u, (Dh - 1) u⁴ ≤ (1/64) u; total (61/64) u < u.
    have c1 : 4 * (Dh * u * u) ≤ u := by
      have := Rat.mul_le_mul_of_nonneg_right hcond hu; grind
    have c2 : 16 * (Dh * u * u * u) ≤ u := by
      have := Rat.mul_le_mul_of_nonneg_right c1 (show 0 ≤ 4 * u by grind)
      have := Rat.mul_le_mul_of_nonneg_right hu4 hu
      grind
    have c3 : 64 * (Dh * u * u * u * u) ≤ u := by
      have := Rat.mul_le_mul_of_nonneg_right c2 (show 0 ≤ 4 * u by grind)
      have := Rat.mul_le_mul_of_nonneg_right hu4 hu
      grind
    have hu2 : 0 ≤ u * u := nn hu hu
    have hu3 : 0 ≤ u * u * u := nn hu2 hu
    have hu4nn : 0 ≤ u * u * u * u := nn hu3 hu
    grind
  have hA_bd := Rat.mul_le_mul_of_nonneg_right hE2_coef hA
  have hmask_bd : (1 + u) * (u * ab mask) ≤ 2 * u * ab mask := by
    have := mul_le_l hu1 (nn hu (ab_nonneg mask)); grind
  have hs_nn : 0 ≤ u * ab (scale * s0 + mask) := nn hu (ab_nonneg _)
  unfold sdpaDs
  dsimp only [E₂, E₁, A] at hr2 hA_bd ⊢
  grind

/-- **SDPA softmax weight perturbation (from `KernelBounds.softmax_rescaled`):**
Under a non-overflowing rescaled softmax denominator (`Rs ua T Sh X S G` with `rescaledBeta ≤ β < 1`)
and numerator relative error `α`, each attention weight `Ph = eh / Sh` satisfies
`|Ph - P| ≤ ((α + β) / (1 - β)) * P`. -/
theorem sdpa_weight_rel {ua T Sh X S G e eh P Ph α β : Rat}
    (hua : 0 ≤ ua) (hua1 : ua ≤ 1)
    (hRs : Rs ua T Sh X S G) (hS : 0 < S) (he : 0 < e)
    (hB : (T - 1) * ua * G + (G - S) ≤ β * S) (hβ : β < 1)
    (hnum : ab (eh - e) ≤ α * e) (hP : P * S = e) (hPh : Ph * Sh = eh) :
    ab (Ph - P) ≤ (α + β) / (1 - β) * P := by
  have hsr := softmax_rescaled hua hua1 hRs hS he hB hβ hnum hP hPh
  have hdiv := le_div_of_mul_le (show 0 < 1 - β by grind) (show (1 - β) * ab (Ph - P) ≤ (α + β) * P by grind)
  rw [Rat.div_def] at hdiv ⊢
  grind

/-- **SDPA unconditional compositional chain (`sdpaChain_sound`):**
Given non-overflowing softmax weights with relative error `wP = (α + β) / (1 - β)` (`β < 1`),
a value-weighted summation tree `Ev u (relStep wP u) T v p P s_out Pv` (each leaf `fl(P̂_j * V_j)`
carries `relStep wP u`), and one final output rounding `r = v * (1 + ρo)` (`|ρo| ≤ u`):
`|r - s_out| ≤ roundRel (totalCoef T u (relStep ((α + β) / (1 - β)) u)) u * Pv`. -/
theorem sdpaChain_sound {u T v p P s_out Pv r ρo α β : Rat}
    (hu : 0 ≤ u) (hu1 : u ≤ 1) (hα : 0 ≤ α) (hβ0 : 0 ≤ β) (hβ : β < 1)
    (hsum : Ev u (relStep ((α + β) / (1 - β)) u) T v p P s_out Pv)
    (hr : r = v * (1 + ρo)) (hρo : ab ρo ≤ u) :
    ab (r - s_out) ≤ roundRel (totalCoef T u (relStep ((α + β) / (1 - β)) u)) u * Pv := by
  have hwP : 0 ≤ (α + β) / (1 - β) := div_nonneg (by grind) (by grind)
  have hwV : 0 ≤ relStep ((α + β) / (1 - β)) u := by
    unfold relStep; have := nn hwP hu; grind
  obtain ⟨hT, hPv, hs, -⟩ := leaves hwV hsum
  have et := total hu hu1 hwV hsum
  have et' : ab (v - s_out) ≤ totalCoef T u (relStep ((α + β) / (1 - β)) u) * Pv := by
    unfold totalCoef; rw [pos_of_nonneg (by grind)]; exact et
  have hro := round_out et' hs hu (r := r) (ρ := v * ρo) (by rw [hr]; grind) (rel_round hρo)
  unfold roundRel
  grind

/-- **Conditional SDPA bound (`Bounds.sdpaBound`):**
Under bounded logits and a non-overflowing softmax denominator:
* `u ≤ 1 / 8`, `T * u ≤ 1` (sequence length within accumulator precision regime),
* `β < 1` (softmax denominator stays strictly positive / non-collapsing),
* `α + β ≤ (1 - β) * (2 * E + 6 * u)` (bounded softmax weight perturbation `wP ≤ 2 E + 6 u`),
* `2 * E + 6 * u ≤ 1` and `T * (2 * E + 6 * u) ≤ 3` (bounded logit perturbation cross-term),

the computed SDPA output `r` satisfies `|r - s_out| ≤ sdpaBound E T u Pv ul` for every `ul ≥ 0`. -/
theorem sdpaBound_sound {u T v p P s_out Pv r ρo α β E ul : Rat}
    (hu : 0 ≤ u) (hu8 : u ≤ 1 / 8) (hTu : T * u ≤ 1)
    (hul : 0 ≤ ul) (hα : 0 ≤ α) (hβ0 : 0 ≤ β) (hβ : β < 1)
    (hwP_bd : α + β ≤ (1 - β) * (2 * E + 6 * u))
    (hE1 : 2 * E + 6 * u ≤ 1) (hTE : T * (2 * E + 6 * u) ≤ 3)
    (hsum : Ev u (relStep ((α + β) / (1 - β)) u) T v p P s_out Pv)
    (hr : r = v * (1 + ρo)) (hρo : ab ρo ≤ u) :
    ab (r - s_out) ≤ sdpaBound E T u Pv ul := by
  have hu1 : u ≤ 1 := by grind
  have hchain := sdpaChain_sound hu hu1 hα hβ0 hβ hsum hr hρo
  have hwP0 : 0 ≤ (α + β) / (1 - β) := div_nonneg (by grind) (by grind)
  have hwV0 : 0 ≤ relStep ((α + β) / (1 - β)) u := by
    unfold relStep; have := nn hwP0 hu; grind
  obtain ⟨hT, hPv, -⟩ := leaves hwV0 hsum
  let wP := (α + β) / (1 - β)
  let B := 2 * E + 6 * u
  have hwP_le : wP ≤ B := div_le_of_le_mul (show 0 < 1 - β by grind) (by dsimp only [B]; grind)
  have hB0 : 0 ≤ B := by dsimp only [B]; grind
  -- relStep wP u ≤ relStep B u ≤ B + 2 * u (since B ≤ 1)
  have hwV_le : relStep wP u ≤ B + 2 * u := by
    unfold relStep
    have m1 := Rat.mul_le_mul_of_nonneg_right hwP_le hu
    have m2 := Rat.mul_le_mul_of_nonneg_right hE1 hu
    dsimp only [B] at m1 m2 ⊢
    grind
  -- totalCoef T u (relStep wP u) ≤ totalCoef T u (B + 2 * u) ≤ B + (T + 6) * u
  have htc1 : totalCoef T u (relStep wP u) ≤ totalCoef T u (B + 2 * u) :=
    totalCoef_mono hT hu hwV_le
  have htc2 : totalCoef T u (B + 2 * u) ≤ B + (T + 6) * u := by
    unfold totalCoef
    rw [pos_of_nonneg (by grind)]
    -- (T - 1) * u * (1 + B + 2 u) + B + 2 u
    -- ≤ (T - 1) * u + T * u * (B + 2 u) + B + 2 u
    -- = B + (T + 1) * u + (T * B) * u + 2 * (T * u) * u
    -- ≤ B + (T + 1) * u + 3 * u + 2 * u = B + (T + 6) * u
    have hT1 : T - 1 ≤ T := by grind
    have hT1u : (T - 1) * u ≤ T * u := Rat.mul_le_mul_of_nonneg_right hT1 hu
    have hB2u : 0 ≤ B + 2 * u := by grind
    have m1 := Rat.mul_le_mul_of_nonneg_right hT1u hB2u
    have m2 := Rat.mul_le_mul_of_nonneg_right hTE hu
    have m3 := Rat.mul_le_mul_of_nonneg_right hTu hu
    dsimp only [B] at m1 m2 m3 ⊢
    grind
  have htc : totalCoef T u (relStep wP u) ≤ B + (T + 6) * u := Rat.le_trans htc1 htc2
  -- roundRel (totalCoef ...) u ≤ roundRel (B + (T + 6) * u) u ≤ B + (T + 10) * u = 2 * E + (T + 16) * u
  have hrr1 : roundRel (totalCoef T u (relStep wP u)) u ≤ roundRel (B + (T + 6) * u) u :=
    roundRel_mono hu htc
  have hrr2 : roundRel (B + (T + 6) * u) u ≤ 2 * E + (T + 16) * u := by
    unfold roundRel
    have hsum_le : 1 + (B + (T + 6) * u) ≤ 4 := by
      -- B ≤ 1, T * u ≤ 1, 6 * u ≤ 6/8 < 1
      dsimp only [B]; grind
    have m := mul_le_l hsum_le hu
    dsimp only [B] at m ⊢
    grind
  have hcoef : roundRel (totalCoef T u (relStep wP u)) u ≤ 2 * E + (T + 16) * u :=
    Rat.le_trans hrr1 hrr2
  have hscaled := Rat.mul_le_mul_of_nonneg_right hcoef hPv
  unfold sdpaBound
  dsimp only [wP] at hscaled
  grind

end AIRLean.Bounds
