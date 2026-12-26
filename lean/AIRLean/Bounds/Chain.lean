import AIRLean.Bounds.FuzzSound

/-!
# Compositional floating-point error bounds: RMSNorm, LayerNorm, and SDPA

Closes the proof chain from `ErrorBounds` / `FormatBounds` / `KernelBounds` / `FuzzSound` to
the composite ML kernel bounds in `Bounds/Fuzz.lean` (`rmsG`, `rmsBound`, `lnG`, `lnBound`,
`sdpaDs`, `sdpa_weight_rel`, `sdpaChain_sound`, `sdpaBound`).
-/

namespace AIRLean.Bounds
open AIRLean.ErrorBounds AIRLean.FormatBounds AIRLean.KernelBounds

/-! ## Helper lemmas -/

theorem rel_step_signed {x x' y t e ρ : Rat} (h : ab (x' - x) ≤ t * ab x) (hρ : ab ρ ≤ e)
    (hy : y = x' * (1 + ρ)) : ab (y - x) ≤ relStep t e * ab x := by
  have hx' : ab x' ≤ (1 + t) * ab x := by have := ab_le_add_sub x' x; grind
  have _ := ab_mul_le (y := x') hρ
  have _ := mul_le_l hx' (show 0 ≤ e by have := ab_nonneg ρ; grind)
  have _ := ab_add (x' - x) (ρ * x')
  subst hy; rw [show x' * (1 + ρ) - x = (x' - x) + ρ * x' by grind]; unfold relStep; grind

theorem roundRel_mono {e₁ e₂ u : Rat} (hu : 0 ≤ u) (he : e₁ ≤ e₂) :
    roundRel e₁ u ≤ roundRel e₂ u := by
  unfold roundRel; have := mul_le_l (show 1 + e₁ ≤ 1 + e₂ by grind) hu; grind

theorem totalCoef_mono {n u w₁ w₂ : Rat} (hn : 1 ≤ n) (hu : 0 ≤ u) (hw : w₁ ≤ w₂) :
    totalCoef n u w₁ ≤ totalCoef n u w₂ := by
  unfold totalCoef; rw [pos_of_nonneg (by grind)]
  have := mul_le_l (show 1 + w₁ ≤ 1 + w₂ by grind) (nn (show 0 ≤ n - 1 by grind) hu); grind

private theorem round_out_mul {v s r ρ uo E A : Rat} (hvs : ab (v - s) ≤ E) (hs : ab s ≤ A)
    (huo : 0 ≤ uo) (hr : r = v * (1 + ρ)) (hρ : ab ρ ≤ uo) : ab (r - s) ≤ E + uo * (A + E) :=
  round_out hvs hs huo (ρ := v * ρ) (by rw [hr]; grind) (rel_round hρ)

private theorem ab_mul_sub_le {x y z E : Rat} (h : ab (y - z) ≤ E) :
    ab (x * y - x * z) ≤ ab x * E := by
  rw [show x * y - x * z = x * (y - z) by grind, ab_mul]; exact mul_le_l h (ab_nonneg x)

private theorem ab_mul_err_le {x ρ e : Rat} (hρ : ab ρ ≤ e) : ab (x * ρ) ≤ e * ab x :=
  rel_round hρ

/-! ## RMSNorm (`Bounds.rmsG`, `Bounds.rmsBound`) -/

theorem rmsG_sound {u n v p P S eps cnt tau qh ρs ρe : Rat}
    (hu : 0 ≤ u) (hu1 : u ≤ 1) (heps : 0 ≤ eps) (hcnt : 0 ≤ cnt) (htau : 0 ≤ tau)
    (hsum : Ev u u n v p P S S) (hq : 0 < S / n + eps)
    (hqh : qh = (v / n) * (1 + ρs) + eps * (1 + ρe))
    (hρs : ab ρs ≤ sqW u) (hρe : ab ρe ≤ u * (2 + u)) :
    ab (qh - (S / n + eps)) ≤ rmsG n u S cnt eps tau * (S / n + eps) := by
  obtain ⟨hn, hS, -⟩ := leaves hu hsum
  have hnpos : 0 < n := by grind
  have hsw0 := sqW_nonneg hu
  let G := (1 + u) * S + 2 * tau * cnt; let E := (n - 1) * u * G + (G - S)
  have hvS : ab (v - S) ≤ E := by
    have _ := total hu hu1 hu hsum; have _ := nn (show 0 ≤ 2 * tau by grind) hcnt
    have _ := mul_le_l (show (1 + u) * S ≤ G by dsimp only [G]; grind) (nn (show 0 ≤ n - 1 by grind) hu)
    dsimp only [E, G]; grind
  have hE0 : 0 ≤ E := Rat.le_trans (ab_nonneg _) hvS
  have h1ρs : ab (1 + ρs) ≤ 1 + sqW u := by have := ab_add 1 ρs; rw [ab_of_nonneg (by grind : (0 : Rat) ≤ 1)] at this; grind
  have hdiv_ab : ab ((v - S) / n) = ab (v - S) / n := by
    rw [Rat.div_def, Rat.div_def, ab_mul, ab_of_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr hnpos))]
  have hterm1 : ab (((v - S) / n) * (1 + ρs)) ≤ (E / n) * (1 + sqW u) := by
    rw [ab_mul, hdiv_ab]
    have h1 : ab (v - S) / n ≤ E / n := by
      rw [Rat.div_def, Rat.div_def]; exact Rat.mul_le_mul_of_nonneg_right hvS (Rat.le_of_lt (Rat.inv_pos.mpr hnpos))
    have _ := Rat.mul_le_mul_of_nonneg_right h1 (ab_nonneg (1 + ρs))
    have _ := mul_le_l h1ρs (div_nonneg hE0 hnpos); grind
  have hterm2 : ab ((S / n) * ρs) ≤ (S / n) * sqW u := by
    have := ab_mul_err_le (x := S / n) hρs; rw [ab_of_nonneg (div_nonneg hS hnpos)] at this; grind
  have hterm3 : ab (eps * ρe) ≤ eps * (u * (2 + u)) := by
    have := ab_mul_err_le (x := eps) hρe; rw [ab_of_nonneg heps] at this; grind
  have htri : ab (qh - (S / n + eps)) ≤ (S * sqW u + E * (1 + sqW u)) / n + eps * (u * (2 + u)) := by
    have hdiff : qh - (S / n + eps) = ((v - S) / n) * (1 + ρs) + (S / n) * ρs + eps * ρe := by
      rw [hqh, Rat.div_def, Rat.div_def, Rat.div_def]; grind
    have _ := ab_add (((v - S) / n) * (1 + ρs) + (S / n) * ρs) (eps * ρe)
    have _ := ab_add (((v - S) / n) * (1 + ρs)) ((S / n) * ρs)
    have _ : (E / n) * (1 + sqW u) + (S / n) * sqW u = (S * sqW u + E * (1 + sqW u)) / n := by
      rw [Rat.div_def, Rat.div_def, Rat.div_def]; grind
    rw [hdiff]; grind
  have hqne : S / n + eps ≠ 0 := by grind
  unfold rmsG; rw [pos_of_nonneg (by grind), atLeastOne_of_one_le hn]
  simp only [Rat.add_mul, Rat.div_mul_cancel hqne]; dsimp only [E, G] at htri ⊢; grind

theorem rmsBound_sound {u uo n v p P S eps cnt tau qh ρs ρe r rh r' ρr x w y ρm ρc ρw : Rat}
    (hu : 0 ≤ u) (hu1 : u ≤ 1) (heps : 0 ≤ eps) (hcnt : 0 ≤ cnt) (htau : 0 ≤ tau)
    (hsum : Ev u u n v p P S S) (hq : 0 < S / n + eps)
    (hqh : qh = (v / n) * (1 + ρs) + eps * (1 + ρe))
    (hρs : ab ρs ≤ sqW u) (hρe : ab ρe ≤ u * (2 + u))
    (hg1 : rmsG n u S cnt eps tau < 1) (hr : 0 ≤ r) (hrh : 0 ≤ rh)
    (hrq : r * r * (S / n + eps) = 1) (hrqh : rh * rh * qh = 1)
    (hr' : r' = rh * (1 + ρr)) (hρr : ab ρr ≤ 8 * u)
    (hy : y = (x * w * r') * (1 + ρm) * (1 + ρc) * (1 + ρw))
    (hρm : ab ρm ≤ u) (hρc : ab ρc ≤ uo) (hρw : ab ρw ≤ uo) :
    ab (y - x * w * r) ≤ rmsBound n u uo S cnt eps tau (ab (x * w * r)) := by
  have hrs := rsqrtRel_sound hq hr hrh hrq hrqh (rmsG_sound hu hu1 heps hcnt htau hsum hq hqh hρs hρe) hg1 hr' hρr
  have hbase : ab (x * w * r' - x * w * r) ≤ rsqrtRel (rmsG n u S cnt eps tau) u * ab (x * w * r) := by
    have := ab_mul_sub_le (x := x * w) hrs; rw [ab_mul (x * w) r, ab_of_nonneg hr]; grind
  have _ := rel_step_signed (rel_step_signed (rel_step_signed hbase hρm rfl) hρc rfl) hρw hy
  unfold rmsBound; grind

/-! ## LayerNorm (`Bounds.lnG`, `Bounds.lnBound`) -/

theorem lnG_sound {ua n v₁ p₁ P₁ A v₂ p₂ P₂ Vh ρ₁ ρ₂ m mh eps phi tau qh ρe ρa : Rat}
    (xs : List Rat) (hua : 0 ≤ ua) (hua1 : ua ≤ 1) (heps : 0 ≤ eps) (hphi : 0 ≤ phi) (htau : 0 ≤ tau)
    (hn : n = xs.length) (hm : n * m = xs.sum)
    (h₁ : Ev ua 0 n v₁ p₁ P₁ xs.sum A) (hmh : n * mh = v₁ * (1 + ρ₁)) (hρ₁ : ab ρ₁ ≤ ua)
    (h₂ : Ev ua (sqW ua) n v₂ p₂ P₂ (sq mh xs) (sq mh xs))
    (hV : n * Vh = v₂ * (1 + ρ₂)) (hρ₂ : ab ρ₂ ≤ ua)
    (hq : 0 < sq m xs / n + eps) (hqh : qh = (Vh + eps * (1 + ρe)) * (1 + ρa))
    (hρe : ab ρe ≤ ua) (hρa : ab ρa ≤ ua) :
    ab (qh - (sq m xs / n + eps)) ≤ lnG n ua A (sq m xs) phi eps tau * (sq m xs / n + eps) := by
  obtain ⟨hn1, -⟩ := leaves Rat.le_refl h₁
  have hnpos : 0 < n := by grind
  have hsw0 := sqW_nonneg hua
  have hδ0 := meanErr_sound hua hua1 h₁ hm hmh hρ₁
  let δ := meanErr n ua A + tau
  have hshift := sq_dev_shift xs m mh (by rw [← hn]; exact hm); rw [← hn] at hshift
  have hmd2 : (m - mh) * (m - mh) ≤ δ * δ := sq_le_sq_of_ab_le (by rw [ab_sub_comm]; dsimp only [δ]; grind)
  let T := sq m xs + n * δ * δ
  have hTm : sq mh xs ≤ T := by have := mul_le_l hmd2 (show 0 ≤ n by grind); dsimp only [T]; rw [hshift]; grind
  let w := sqW ua; let ET := (n - 1) * ua * ((1 + w) * T + phi) + w * T + phi
  have hv2E : ab (v₂ - sq mh xs) ≤ ET := by
    have _ := total hua hua1 hsw0 h₂
    have h1 : (1 + w) * sq mh xs ≤ (1 + w) * T + phi := by have := mul_le_l hTm (show 0 ≤ 1 + w by grind); grind
    have _ := mul_le_l h1 (nn (show 0 ≤ n - 1 by grind) hua); have _ := mul_le_l hTm hsw0
    dsimp only [ET, w]; grind
  have hr2 := round_out_mul hv2E (by rw [ab_of_nonneg (sq_nonneg mh xs)]; exact hTm) hua hV hρ₂
  have hnVh : ab (n * Vh - sq m xs) ≤ ET + ua * (T + ET) + n * tau + n * δ * δ := by
    have _ := ab_add (n * Vh - sq mh xs) (sq mh xs - sq m xs)
    have hsub : sq mh xs - sq m xs = n * ((m - mh) * (m - mh)) := by rw [hshift]; grind
    have _ : ab (sq mh xs - sq m xs) ≤ n * (δ * δ) := by
      rw [hsub, ab_of_nonneg (nn (show 0 ≤ n by grind) (msq _))]; exact mul_le_l hmd2 (show 0 ≤ n by grind)
    have _ := nn (show 0 ≤ n by grind) htau; grind
  let EV := (ET + ua * (T + ET) + n * tau + n * δ * δ) / n
  have hVh : ab (Vh - sq m xs / n) ≤ EV := by
    apply le_div_of_mul_le hnpos
    have hd : n * (Vh - sq m xs / n) = n * Vh - sq m xs := by have := Rat.div_mul_cancel (a := sq m xs) (by grind : n ≠ 0); grind
    rw [← ab_cmul (by grind), hd]; exact hnVh
  let q := sq m xs / n + eps
  have hpre : ab ((Vh + eps * (1 + ρe)) - q) ≤ EV + ua * eps := by
    rw [show Vh + eps * (1 + ρe) - q = (Vh - sq m xs / n) + eps * ρe by dsimp only [q]; grind]
    have _ := ab_add (Vh - sq m xs / n) (eps * ρe)
    have := ab_mul_err_le (x := eps) hρe; rw [ab_of_nonneg heps] at this; grind
  have hfinal := round_out_mul hpre (by rw [ab_of_nonneg (Rat.le_of_lt hq)]; exact Rat.le_refl) hua hqh hρa
  unfold lnG; rw [pos_of_nonneg (by grind), atLeastOne_of_one_le hn1, Rat.div_mul_cancel (by grind : q ≠ 0)]
  dsimp only [EV, ET, T, w, δ, q] at hfinal ⊢; grind

theorem lnBound_sound {ua u n v₁ p₁ P₁ A v₂ p₂ P₂ Vh ρ₁ ρ₂ m mh eps phi tau qh ρe ρa
    r rh r' ρr x dh ρd z₁ ρz₁ z₂ ρz₂ wt y₁ ρw bias y ρb : Rat}
    (xs : List Rat) (hua : 0 ≤ ua) (hua1 : ua ≤ 1) (hu : 0 ≤ u)
    (heps : 0 ≤ eps) (hphi : 0 ≤ phi) (htau : 0 ≤ tau)
    (hn : n = xs.length) (hm : n * m = xs.sum)
    (h₁ : Ev ua 0 n v₁ p₁ P₁ xs.sum A) (hmh : n * mh = v₁ * (1 + ρ₁)) (hρ₁ : ab ρ₁ ≤ ua)
    (h₂ : Ev ua (sqW ua) n v₂ p₂ P₂ (sq mh xs) (sq mh xs))
    (hV : n * Vh = v₂ * (1 + ρ₂)) (hρ₂ : ab ρ₂ ≤ ua)
    (hq : 0 < sq m xs / n + eps) (hqh : qh = (Vh + eps * (1 + ρe)) * (1 + ρa))
    (hρe : ab ρe ≤ ua) (hρa : ab ρa ≤ ua) (hg1 : lnG n ua A (sq m xs) phi eps tau < 1)
    (hr : 0 ≤ r) (hrh : 0 ≤ rh) (hrq : r * r * (sq m xs / n + eps) = 1) (hrqh : rh * rh * qh = 1)
    (hr' : r' = rh * (1 + ρr)) (hρr : ab ρr ≤ 8 * ua)
    (hdh : dh = (x - mh) * (1 + ρd)) (hρd : ab ρd ≤ ua)
    (hz₁ : z₁ = (dh * r') * (1 + ρz₁)) (hρz₁ : ab ρz₁ ≤ ua)
    (hz₂ : z₂ = z₁ * (1 + ρz₂)) (hρz₂ : ab ρz₂ ≤ u)
    (hy₁ : y₁ = (wt * z₂) * (1 + ρw)) (hρw : ab ρw ≤ u)
    (hy : y = (y₁ + bias) * (1 + ρb)) (hρb : ab ρb ≤ u) :
    ab (y - (wt * ((x - m) * r) + bias)) ≤
      lnBound n ua u A (sq m xs) phi eps tau (ab (x - m)) r (ab wt)
        (ab (wt * ((x - m) * r) + bias)) := by
  have hδ0 := meanErr_sound hua hua1 h₁ hm hmh hρ₁
  let δ := meanErr n ua A + tau
  have hxmh : ab ((x - mh) - (x - m)) ≤ δ := by
    rw [show (x - mh) - (x - m) = m - mh by grind, ab_sub_comm]; dsimp only [δ]; grind
  have hEd : ab (dh - (x - m)) ≤ roundOut δ (ab (x - m)) ua := round_out_mul hxmh Rat.le_refl hua hdh hρd
  have hrs := rsqrtRel_sound hq hr hrh hrq hrqh (lnG_sound xs hua hua1 heps hphi htau hn hm h₁ hmh hρ₁ h₂ hV hρ₂ hq hqh hρe hρa) hg1 hr' hρr
  let t := rsqrtRel (lnG n ua A (sq m xs) phi eps tau) ua
  have hr'_ab : ab r' ≤ (1 + t) * r := by have := ab_le_add_sub r' r; rw [ab_of_nonneg hr] at this; dsimp only [t]; grind
  let z_exact := (x - m) * r; let z := ab (x - m) * r
  have hz_ab : ab z_exact = z := by dsimp only [z_exact, z]; rw [ab_mul, ab_of_nonneg hr]
  let Ed := roundOut δ (ab (x - m)) ua; let e0 := Ed * r * (1 + t) + z * t
  have he0 : ab (dh * r' - z_exact) ≤ e0 := by
    have _ := mul_err (x - m) dh r r'
    have _ := Rat.mul_le_mul_of_nonneg_right hEd (ab_nonneg r')
    have _ := mul_le_l hr'_ab (Rat.le_trans (ab_nonneg _) hEd)
    have _ := mul_le_l hrs (ab_nonneg (x - m)); dsimp only [e0, Ed, z, z_exact, t]; grind
  let e1 := e0 + ua * (z + e0) + tau
  have he1 : ab (z₁ - z_exact) ≤ e1 := by
    have _ := round_out_mul he0 (by rw [hz_ab]; exact Rat.le_refl) hua hz₁ hρz₁; dsimp only [e1]; grind
  let e2 := e1 + u * (z + e1) + tau
  have he2 : ab (z₂ - z_exact) ≤ e2 := by
    have _ := round_out_mul he1 (by rw [hz_ab]; exact Rat.le_refl) hu hz₂ hρz₂; dsimp only [e2]; grind
  let e3 := ab wt * e2 + u * ab wt * (z + e2) + tau
  have he3 : ab (y₁ - wt * z_exact) ≤ e3 := by
    have _ := round_out_mul (ab_mul_sub_le (x := wt) he2) (by rw [ab_mul, hz_ab]; exact Rat.le_refl) hu hy₁ hρw
    dsimp only [e3]; grind
  have hpreb : ab ((y₁ + bias) - (wt * z_exact + bias)) ≤ e3 := by
    rwa [show (y₁ + bias) - (wt * z_exact + bias) = y₁ - wt * z_exact by grind]
  have hfinal := round_out_mul hpreb Rat.le_refl hu hy hρb
  unfold lnBound; dsimp only [e3, e2, e1, e0, z, z_exact, t, Ed, δ] at hfinal ⊢; grind

/-! ## Scaled Dot-Product Attention (`Bounds.sdpaDs`, `Bounds.sdpaBound`) -/

theorem sdpaDs_sound {u Dh v p P s0 A0 scale mask sh ρ₁ ρm ρ₂ : Rat}
    (hu : 0 ≤ u) (hcond : 4 * Dh * u ≤ 1) (hdot : Ev u u Dh v p P s0 A0)
    (hsh : sh = ((scale * v) * (1 + ρ₁) + mask * (1 + ρm)) * (1 + ρ₂))
    (hρ₁ : ab ρ₁ ≤ u) (hρm : ab ρm ≤ u) (hρ₂ : ab ρ₂ ≤ u) :
    ab (sh - (scale * s0 + mask)) ≤
      sdpaDs Dh u (ab scale * A0) (ab (scale * s0 + mask)) (ab mask) := by
  obtain ⟨hDh, hA0, hs0, -⟩ := leaves hu hdot
  have hu4 : 4 * u ≤ 1 := by have := mul_le_l hDh (show 0 ≤ 4 * u by grind); grind
  have hA : 0 ≤ ab scale * A0 := nn (ab_nonneg scale) hA0
  let A := ab scale * A0; let E₁ := (Dh * u + (Dh - 1) * u * u) * A
  have hsc : ab (scale * v - scale * s0) ≤ E₁ := by
    have := ab_mul_sub_le (x := scale) (dot_bound hu (by grind) hdot); dsimp only [E₁, A]; grind
  have hr1 := round_out_mul hsc (by rw [ab_mul]; exact mul_le_l hs0 (ab_nonneg scale)) hu rfl hρ₁
  let E₂ := E₁ + u * (A + E₁)
  have hpre : ab (((scale * v) * (1 + ρ₁) + mask * (1 + ρm)) - (scale * s0 + mask)) ≤ E₂ + u * ab mask := by
    rw [show (scale * v) * (1 + ρ₁) + mask * (1 + ρm) - (scale * s0 + mask) =
      ((scale * v) * (1 + ρ₁) - scale * s0) + mask * ρm by grind]
    have _ := ab_add ((scale * v) * (1 + ρ₁) - scale * s0) (mask * ρm)
    have _ := ab_mul_err_le (x := mask) hρm; dsimp only [E₂, E₁]; grind
  have hr2 := round_out_mul hpre Rat.le_refl hu hsh hρ₂
  have hE2_coef : (Dh * u + (Dh - 1) * u * u) * (1 + u) * (1 + u) + u * (1 + u) ≤ (Dh + 2) * u := by
    have mul4u : ∀ {x : Rat}, x ≤ u → 4 * u * x ≤ u := fun h => by
      have _ := Rat.mul_le_mul_of_nonneg_right h (show 0 ≤ 4 * u by grind)
      have _ := Rat.mul_le_mul_of_nonneg_right hu4 hu; grind
    have c1 : 4 * (Dh * u * u) ≤ u := by have := Rat.mul_le_mul_of_nonneg_right hcond hu; grind
    have c2 : 16 * (Dh * u * u * u) ≤ u := by have := mul4u c1; grind
    have _ : 64 * (Dh * u * u * u * u) ≤ u := by have := mul4u c2; grind
    have hu2 := nn hu hu; have hu3 := nn hu2 hu; have _ := nn hu3 hu; grind
  have hA_bd := Rat.mul_le_mul_of_nonneg_right hE2_coef hA
  have _ : (1 + u) * (u * ab mask) ≤ 2 * u * ab mask := by have := mul_le_l (by grind : u ≤ 1) (nn hu (ab_nonneg mask)); grind
  have _ := nn hu (ab_nonneg (scale * s0 + mask))
  unfold sdpaDs; dsimp only [E₂, E₁, A] at hr2 hA_bd ⊢; grind

theorem sdpa_weight_rel {ua T Sh X S G e eh P Ph α β : Rat}
    (hua : 0 ≤ ua) (hua1 : ua ≤ 1) (hRs : Rs ua T Sh X S G) (hS : 0 < S) (he : 0 < e)
    (hB : (T - 1) * ua * G + (G - S) ≤ β * S) (hβ : β < 1)
    (hnum : ab (eh - e) ≤ α * e) (hP : P * S = e) (hPh : Ph * Sh = eh) :
    ab (Ph - P) ≤ (α + β) / (1 - β) * P := by
  have _ := softmax_rescaled hua hua1 hRs hS he hB hβ hnum hP hPh
  have hdiv := le_div_of_mul_le (show 0 < 1 - β by grind) (show (1 - β) * ab (Ph - P) ≤ (α + β) * P by grind)
  rw [Rat.div_def] at hdiv ⊢; grind

theorem sdpaChain_sound {u T v p P s_out Pv r ρo α β : Rat}
    (hu : 0 ≤ u) (hu1 : u ≤ 1) (hα : 0 ≤ α) (hβ0 : 0 ≤ β) (hβ : β < 1)
    (hsum : Ev u (relStep ((α + β) / (1 - β)) u) T v p P s_out Pv)
    (hr : r = v * (1 + ρo)) (hρo : ab ρo ≤ u) :
    ab (r - s_out) ≤ roundRel (totalCoef T u (relStep ((α + β) / (1 - β)) u)) u * Pv := by
  have hwV : 0 ≤ relStep ((α + β) / (1 - β)) u := by unfold relStep; have hwP := div_nonneg (a := α + β) (b := 1 - β) (by grind) (by grind); have := nn hwP hu; grind
  obtain ⟨hT, _, hs, -⟩ := leaves hwV hsum
  have et' : ab (v - s_out) ≤ totalCoef T u (relStep ((α + β) / (1 - β)) u) * Pv := by
    unfold totalCoef; rw [pos_of_nonneg (by grind)]; exact total hu hu1 hwV hsum
  have _ := round_out_mul et' hs hu hr hρo; unfold roundRel; grind

theorem sdpaBound_sound {u T v p P s_out Pv r ρo α β E ul : Rat}
    (hu : 0 ≤ u) (hu8 : u ≤ 1 / 8) (hTu : T * u ≤ 1) (hul : 0 ≤ ul)
    (hα : 0 ≤ α) (hβ0 : 0 ≤ β) (hβ : β < 1) (hwP_bd : α + β ≤ (1 - β) * (2 * E + 6 * u))
    (hE1 : 2 * E + 6 * u ≤ 1) (hTE : T * (2 * E + 6 * u) ≤ 3)
    (hsum : Ev u (relStep ((α + β) / (1 - β)) u) T v p P s_out Pv)
    (hr : r = v * (1 + ρo)) (hρo : ab ρo ≤ u) :
    ab (r - s_out) ≤ sdpaBound E T u Pv ul := by
  have hchain := sdpaChain_sound hu (by grind) hα hβ0 hβ hsum hr hρo
  have hwV0 : 0 ≤ relStep ((α + β) / (1 - β)) u := by unfold relStep; have hwP := div_nonneg (a := α + β) (b := 1 - β) (by grind) (by grind); have := nn hwP hu; grind
  obtain ⟨hT, hPv, -⟩ := leaves hwV0 hsum
  let wP := (α + β) / (1 - β); let B := 2 * E + 6 * u
  have hwP_le : wP ≤ B := div_le_of_le_mul (show 0 < 1 - β by grind) (by dsimp only [B]; grind)
  have hwV_le : relStep wP u ≤ B + 2 * u := by
    unfold relStep; have _ := Rat.mul_le_mul_of_nonneg_right hwP_le hu
    have _ := Rat.mul_le_mul_of_nonneg_right hE1 hu; dsimp only [B]; grind
  have htc2 : totalCoef T u (B + 2 * u) ≤ B + (T + 6) * u := by
    unfold totalCoef; rw [pos_of_nonneg (by grind)]
    have _ := Rat.mul_le_mul_of_nonneg_right (Rat.mul_le_mul_of_nonneg_right (show T - 1 ≤ T by grind) hu) (show 0 ≤ B + 2 * u by dsimp only [B]; grind)
    have _ := Rat.mul_le_mul_of_nonneg_right hTE hu; have _ := Rat.mul_le_mul_of_nonneg_right hTu hu
    dsimp only [B]; grind
  have hrr2 : roundRel (B + (T + 6) * u) u ≤ 2 * E + (T + 16) * u := by
    unfold roundRel; have _ := mul_le_l (show 1 + (B + (T + 6) * u) ≤ 4 by dsimp only [B]; grind) hu
    dsimp only [B]; grind
  have hcoef := Rat.le_trans (roundRel_mono hu (Rat.le_trans (totalCoef_mono hT hu hwV_le) htc2)) hrr2
  have hscaled := Rat.mul_le_mul_of_nonneg_right hcoef hPv
  unfold sdpaBound; dsimp only [wP] at hscaled; grind

end AIRLean.Bounds
