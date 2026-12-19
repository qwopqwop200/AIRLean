import AIRLean.Bounds.Fuzz
import AIRLean.Bounds.KernelBounds

/-!
# The fuzzer's bound definitions are the proved bounds

Each theorem restates a theorem of `ErrorBounds.lean`, `FormatBounds.lean` or `KernelBounds.lean`
with its right-hand side replaced by the definition of `Bounds/Fuzz.lean` that
`airlean/fuzz/bounds_gen.py` evaluates. Where a definition carries a flush term (`tau`, `f`), the
theorem holds for every nonnegative value of it (the bound only grows).

* `sumBound_sound`, `meanErr_sound`, `meanBound_sound` (new: the mean rounded to the output
  type), `ovfBound_sound`, `ovfBound_fma_sound`, `ovfBound_value`, `dotBound_sound`;
* `maskedBound_sound`, `qmmChunk_sound`, `qmmBound_sound`, `addmmBound_sound`;
* `norm2Rel_sound`, `rsqrtRel_sound`;
* `varTwoPass_sound`, `varBound_sound`, `varOvf_sound` (the deviation `fl(x - m̂)` that
  `varOvf` feeds to `ovfBound_sound`);
* `rescaled_sound`, `softmax_crude` (new: `1 ≤ Ŝ ≤ smax` bounds `ŷ` whatever `β`),
  `softmaxBound_sound`.

The variance theorems take the accumulator's unit roundoff equal to the output's.
-/

namespace AIRLean.Bounds
open AIRLean.ErrorBounds AIRLean.FormatBounds AIRLean.KernelBounds

/-! ## Helpers -/

theorem pos_of_nonneg {x : Rat} (h : 0 ≤ x) : pos x = x := by unfold pos; split <;> grind
theorem pos_nonneg (x : Rat) : 0 ≤ pos x := by unfold pos; split <;> grind
theorem atLeastOne_of_one_le {x : Rat} (h : 1 ≤ x) : atLeastOne x = x := by
  unfold atLeastOne; split <;> grind
theorem le_bmax_left (x y : Rat) : x ≤ bmax x y := by unfold bmax; split <;> grind
theorem le_bmax_right (x y : Rat) : y ≤ bmax x y := by unfold bmax; split <;> grind
theorem le_bmin {a x y : Rat} (hx : a ≤ x) (hy : a ≤ y) : a ≤ bmin x y := by
  unfold bmin; split <;> grind

theorem sqW_nonneg {u : Rat} (hu : 0 ≤ u) : 0 ≤ sqW u := by
  unfold sqW
  have := nn (nn (show 0 ≤ u by grind) hu) hu
  have := nn hu hu
  grind

theorem le_div_of_mul_le {a b X : Rat} (hb : 0 < b) (h : b * a ≤ X) : a ≤ X / b := by
  have hi : 0 < b⁻¹ := Rat.inv_pos.mpr hb
  have hc := Rat.mul_inv_cancel b (by grind)
  have := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt hi)
  rw [Rat.div_def]
  have : b * a * b⁻¹ = a * (b * b⁻¹) := by grind
  grind

theorem div_le_of_le_mul {a b c : Rat} (hb : 0 < b) (h : a ≤ c * b) : a / b ≤ c := by
  have hi : 0 < b⁻¹ := Rat.inv_pos.mpr hb
  have hc := Rat.mul_inv_cancel b (by grind)
  have := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt hi)
  rw [Rat.div_def]
  have : c * b * b⁻¹ = c * (b * b⁻¹) := by grind
  grind

theorem div_nonneg {a b : Rat} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b := by
  have hi : 0 < b⁻¹ := Rat.inv_pos.mpr hb
  rw [Rat.div_def]; exact nn ha (Rat.le_of_lt hi)

theorem sq_nonneg (c : Rat) (xs : List Rat) : 0 ≤ sq c xs := by
  induction xs with
  | nil => simp [sq]
  | cons x xs ih =>
    simp only [sq, List.map_cons, List.sum_cons] at ih ⊢
    have := msq (x - c); grind

/-- `ab (v (1 + ρ) - v) ≤ e ab v` as `round_out` wants it. -/
theorem rel_round {v ρ e : Rat} (h : ab ρ ≤ e) : ab (v * ρ) ≤ e * ab v := by
  rw [Rat.mul_comm v ρ]; exact ab_mul_le h

/-! ## Sums and means -/

/-- `ErrorBounds.sum_python`. -/
theorem sumBound_sound {u uo n v p P s A r ρ : Rat} (hu : 0 ≤ u) (huo : u ≤ uo) (huo1 : uo ≤ 1)
    (h : Ev u 0 n v p P s A) (hr : r = v + ρ) (hρ : ab ρ ≤ uo * ab v)
    (hcase : ρ = 0 ∨ 2 * u ≤ uo) : ab (r - s) ≤ sumBound n uo A := by
  unfold sumBound; exact sum_python hu huo huo1 h hr hρ hcase

/-- `ErrorBounds.mean_bound`: `|m̂ - m| ≤ meanErr n u A`. -/
theorem meanErr_sound {u n v p P s A m mh ρ : Rat} (hu : 0 ≤ u) (hu1 : u ≤ 1)
    (h : Ev u 0 n v p P s A) (hm : n * m = s) (hmh : n * mh = v * (1 + ρ)) (hρ : ab ρ ≤ u) :
    ab (mh - m) ≤ meanErr n u A := by
  have hmb := mean_bound hu hu1 h hm hmh hρ
  obtain ⟨hn, -⟩ := leaves (Rat.le_refl) h
  unfold meanErr
  rw [pos_of_nonneg (by grind), atLeastOne_of_one_le hn]
  exact le_div_of_mul_le (by grind) (by grind)

/-- The mean rounded to the output type (unit `uo`; none when the accumulator is the output type,
otherwise at least one more bit) is within `meanBound n uo A`. -/
theorem meanBound_sound {u uo n v p P s A m mh ρ r ρo : Rat} (hu : 0 ≤ u) (huo : u ≤ uo)
    (huo1 : uo ≤ 1) (h : Ev u 0 n v p P s A) (hm : n * m = s) (hmh : n * mh = v * (1 + ρ))
    (hρ : ab ρ ≤ u) (hr : r = mh + ρo) (hρo : ab ρo ≤ uo * ab mh)
    (hcase : ρo = 0 ∨ 2 * u ≤ uo) : ab (r - m) ≤ meanBound n uo A := by
  have hmb := mean_bound hu (by grind) h hm hmh hρ
  obtain ⟨hn, hA, hs, -⟩ := leaves (Rat.le_refl) h
  have hE : n * ab (mh - m) ≤ (n * u + (n - 1) * u * u) * A := by grind
  have hnm : n * ab m ≤ A := by
    have : ab (n * m) = n * ab m := by rw [ab_mul, ab_of_nonneg (show 0 ≤ n by grind)]
    grind
  have hnA := nn (show 0 ≤ n by grind) hA
  have hB := nn (show 0 ≤ n - 1 by grind) hA
  have key : n * ab (r - m) ≤ ((n + 2) * uo + (n - 1) * uo * uo) * A := by
    rcases hcase with h0 | h2
    · subst h0
      have : r - m = mh - m := by grind
      rw [this]
      have a1 := Rat.mul_le_mul_of_nonneg_right huo hnA
      have a2 : u * u ≤ uo * uo := by
        have := mul_le_l huo hu
        have := Rat.mul_le_mul_of_nonneg_right huo (show 0 ≤ uo by grind)
        grind
      have a3 := Rat.mul_le_mul_of_nonneg_right a2 hB
      have := nn (show 0 ≤ uo by grind) hA
      grind
    · have t1 : ab (r - m) ≤ ab (mh - m) + ab ρo := by
        have := ab_add (mh - m) ρo; rw [show mh - m + ρo = r - m by grind] at this; exact this
      have t2 : ab mh ≤ ab m + ab (mh - m) := by have := ab_add m (mh - m); grind
      have t3 := mul_le_l t2 (show 0 ≤ uo by grind)
      have t4 := mul_le_l (show ab (r - m) ≤ ab (mh - m) + uo * (ab m + ab (mh - m)) by grind)
        (show 0 ≤ n by grind)
      have t5 := mul_le_l
        (show n * ab m + n * ab (mh - m) ≤ A + (n * u + (n - 1) * u * u) * A by grind)
        (show 0 ≤ uo by grind)
      -- E = u nA + u² B, E + uo (A + E) ≤ uo nA + uo² B + 2 uo A
      have a1 := Rat.mul_le_mul_of_nonneg_right h2 hnA
      have a2 : 4 * (u * u) ≤ uo * uo := by
        have := mul_le_l h2 (show 0 ≤ 2 * u by grind)
        have := Rat.mul_le_mul_of_nonneg_right h2 (show 0 ≤ uo by grind)
        grind
      have a3 := Rat.mul_le_mul_of_nonneg_right a2 hB
      have c1 := mul_le_l a1 (show 0 ≤ uo by grind)
      have c2 := mul_le_l a3 (show 0 ≤ uo by grind)
      have c3 := Rat.mul_le_mul_of_nonneg_right huo1 (nn (show 0 ≤ uo by grind) hnA)
      have c4 := Rat.mul_le_mul_of_nonneg_right huo1 (nn (nn (show 0 ≤ uo by grind)
        (show 0 ≤ uo by grind)) hB)
      have := nn (show 0 ≤ uo by grind) hA
      have := nn (nn (show 0 ≤ uo by grind) (show 0 ≤ uo by grind)) hB
      grind
  unfold meanBound
  rw [pos_of_nonneg (by grind), atLeastOne_of_one_le hn]
  exact le_div_of_mul_le (by grind) key

/-- `FormatBounds.add_operand_mag`: the operand sum of a rounded addition inside a tree of at most
`n` leaves with `Σ|x| ≤ A` is at most `ovfBound n u w A`. -/
theorem ovfBound_sound {u w n n₁ n₂ a b p₁ p₂ P₁ P₂ s₁ s₂ A₁ A₂ A : Rat} (hu : 0 ≤ u)
    (hu1 : u ≤ 1) (hw : 0 ≤ w) (h₁ : Ev u w n₁ a p₁ P₁ s₁ A₁) (h₂ : Ev u w n₂ b p₂ P₂ s₂ A₂)
    (hn : n₁ + n₂ ≤ n) (hA : A₁ + A₂ ≤ A) : ab (a + b) ≤ ovfBound n u w A := by
  have e := add_operand_mag hu hu1 hw h₁ h₂
  obtain ⟨hn₁, hA₁, -⟩ := leaves hw h₁
  obtain ⟨hn₂, hA₂, -⟩ := leaves hw h₂
  have := thr_mono (n := n₁ + n₂) (n' := n) (A := A₁ + A₂) (A' := A) hu hw (by grind) hn
    (by grind) hA
  unfold ovfBound; rw [pos_of_nonneg (by grind)]; grind

/-- `FormatBounds.fma_operand_mag`: the same for the operand sum `a + y` of an fma. -/
theorem ovfBound_fma_sound {u w n N a p P s A A' y : Rat} (hu : 0 ≤ u) (hu1 : u ≤ 1) (hw : 0 ≤ w)
    (h : Ev u w n a p P s A) (hN : n + 1 ≤ N) (hA : A + ab y ≤ A') :
    ab (a + y) ≤ ovfBound N u w A' := by
  have e := fma_operand_mag (y := y) hu hu1 hw h
  obtain ⟨hn, hA0, -⟩ := leaves hw h
  have := thr_mono (n := n + 1) (n' := N) (A := A + ab y) (A' := A') hu hw (by grind) hN
    (by have := ab_nonneg y; grind) hA
  unfold ovfBound; rw [pos_of_nonneg (by grind)]
  rw [show n + 1 - 1 = n by grind] at this; grind

/-- `FormatBounds.ev_mag_A`: every computed value is at most `ovfBound n u w A`. -/
theorem ovfBound_value {u w n v p P s A : Rat} (hu : 0 ≤ u) (hu1 : u ≤ 1) (hw : 0 ≤ w)
    (h : Ev u w n v p P s A) : ab v ≤ ovfBound n u w A := by
  have := ev_mag_A hu hu1 hw h
  obtain ⟨hn, -⟩ := leaves hw h
  unfold ovfBound; rw [pos_of_nonneg (by grind)]; exact this

/-! ## Dot products -/

/-- `FormatBounds.dot_any`. -/
theorem dotBound_sound {u uo n v p P s A r ρ : Rat} (hu : 0 ≤ u) (huo : u ≤ uo) (huo1 : uo ≤ 1)
    (h : Ev u u n v p P s A) (hr : r = v + ρ) (hρ : ab ρ ≤ uo * ab v)
    (hcase : ρ = 0 ∨ 2 * u ≤ uo) : ab (r - s) ≤ dotBound n uo A := by
  obtain ⟨hn, -⟩ := leaves hu h
  unfold dotBound dotCoef; rw [pos_of_nonneg (by grind)]
  exact dot_any hu huo huo1 h hr hρ hcase

/-- Masked products (leaf error `w ≤ sqW u`, `ErrorBounds.total`), then two relative roundings
(the output mask's product and the output rounding, `ErrorBounds.round_out`). -/
theorem maskedBound_sound {u w n v p P s A r ρ₁ ρ₂ : Rat} (hu : 0 ≤ u) (hu1 : u ≤ 1) (hw : 0 ≤ w)
    (hwu : w ≤ sqW u) (h : Ev u w n v p P s A) (hr : r = v * (1 + ρ₁) * (1 + ρ₂))
    (h₁ : ab ρ₁ ≤ u) (h₂ : ab ρ₂ ≤ u) : ab (r - s) ≤ maskedBound n u A := by
  have e := total hu hu1 hw h
  obtain ⟨hn, hA, hs, -⟩ := leaves hw h
  have m1 := mul_le_l (show 1 + w ≤ 1 + sqW u by grind) (nn (show 0 ≤ n - 1 by grind) hu)
  have m2 := Rat.mul_le_mul_of_nonneg_right
    (show (n - 1) * u * (1 + w) + w ≤ (n - 1) * u * (1 + sqW u) + sqW u by grind) hA
  have e' : ab (v - s) ≤ totalCoef n u (sqW u) * A := by
    unfold totalCoef; rw [pos_of_nonneg (by grind)]; grind
  have r1 := round_out e' hs hu (r := v * (1 + ρ₁)) (ρ := v * ρ₁) (by grind) (rel_round h₁)
  have r2 := round_out r1 hs hu (r := v * (1 + ρ₁) * (1 + ρ₂)) (ρ := v * (1 + ρ₁) * ρ₂)
    (by grind) (rel_round h₂)
  unfold maskedBound maskedCoef roundRel; rw [hr]; grind

/-- `FormatBounds.affine_chunk` with `qmmChunk`. -/
theorem qmmChunk_sound {u m va pa Pa sa Aa vs ps Ps ss As sc bi ρ₁ ρ₂ ρ₃ : Rat}
    (hu : 0 ≤ u) (hu1 : u ≤ 1)
    (ha : Ev u u m va pa Pa sa Aa) (hs : Ev u 0 m vs ps Ps ss As)
    (h₁ : ab ρ₁ ≤ u) (h₂ : ab ρ₂ ≤ u) (h₃ : ab ρ₃ ≤ u) :
    ab ((sc * va * (1 + ρ₁) + bi * vs * (1 + ρ₂)) * (1 + ρ₃) - (sc * sa + bi * ss)) ≤
      qmmChunk m u * (ab sc * Aa + ab bi * As) := by
  obtain ⟨hm, -⟩ := leaves hu ha
  unfold qmmChunk; rw [pos_of_nonneg (by grind)]
  exact affine_chunk hu hu1 ha hs h₁ h₂ h₃

/-- A tree over at most `K - m + 1` chunk partials (each within `qmmChunk m u` of its exact
value, so their exact sum `p` is within `qmmChunk m u * A'` of the target and `P ≤ (1 + g) A'`),
then the output rounding (`FormatBounds.tree_abs`, `ErrorBounds.round_out`). -/
theorem qmmBound_sound {u w C v p P s0 A0 s A' K m r ρ : Rat} (hu : 0 ≤ u) (hu1 : u ≤ 1)
    (hw : 0 ≤ w) (hm : 1 ≤ m) (h : Ev u w C v p P s0 A0)
    (hE : ab (p - s) ≤ qmmChunk m u * A') (hQ : P ≤ (1 + qmmChunk m u) * A')
    (hC : C - 1 ≤ K - m) (hA' : 0 ≤ A') (hs : ab s ≤ A') (hr : r = v + ρ)
    (hρ : ab ρ ≤ u * ab v) : ab (r - s) ≤ scaled (qmmCoef K m u) A' := by
  have hg : 0 ≤ qmmChunk m u := by
    unfold qmmChunk
    have := pos_nonneg (m - 1)
    have := nn (show 0 ≤ m by grind) hu
    have := nn (nn this hu) hu
    have := nn (nn (pos_nonneg (m - 1)) hu) hu
    have := nn (show 0 ≤ m * u + pos (m - 1) * u * u by grind) (show 0 ≤ 1 + u by grind)
    have := nn (show 0 ≤ (m * u + pos (m - 1) * u * u) * (1 + u) + u by grind)
      (show 0 ≤ 1 + u by grind)
    grind
  have t := tree_abs hu hu1 hw h hE hQ
  obtain ⟨hC1, -⟩ := leaves hw h
  have hQ0 := nn (show 0 ≤ 1 + qmmChunk m u by grind) hA'
  have k := Rat.mul_le_mul_of_nonneg_right (mul_le_l hC hu) hQ0
  have e : ab (v - s) ≤ ((K - m) * u * (1 + qmmChunk m u) + qmmChunk m u) * A' := by
    have : (K - m) * u * ((1 + qmmChunk m u) * A') = (K - m) * u * (1 + qmmChunk m u) * A' := by
      grind
    grind
  have := round_out e hs hu hr (by rw [Rat.mul_comm] at hρ ⊢; grind)
  unfold scaled qmmCoef roundRel; grind

/-- `KernelBounds.addmm_bound` with the dot product's `dot_bound` error, `k = sqW u` per side
and a flush allowance `tau ≥ 0`. -/
theorem addmmBound_sound {u K v s A al be c z r ρa ρb ρ ρo tau : Rat} (hu : 0 ≤ u)
    (htau : 0 ≤ tau) (hK : 1 ≤ K) (hvs : ab (v - s) ≤ (K * u + (K - 1) * u * u) * A)
    (hs : ab s ≤ A) (ha : ab ρa ≤ sqW u) (hb : ab ρb ≤ sqW u)
    (hz : z = (al * v * (1 + ρa) + be * c * (1 + ρb)) * (1 + ρ)) (hρ : ab ρ ≤ u)
    (hr : r = z * (1 + ρo)) (hρo : ab ρo ≤ u) :
    ab (r - (al * s + be * c)) ≤
      addmmBound K u A (ab c) (ab al) (ab be) (ab (al * s + be * c)) tau := by
  have e := addmm_bound hu hvs hs ha hb hz hρ hr hρo
  have hM := ab_nonneg (al * s + be * c)
  have hbc : ab be * ab c = ab (be * c) := (ab_mul be c).symm
  simp only [addmmBound, roundOut]
  rw [pos_of_nonneg (by grind)]
  -- the bound grows with the flush terms: x ↦ x + u (M + x) is monotone
  generalize hF : ab al * ((K * u + (K - 1) * u * u) * A + sqW u * (A + (K * u + (K - 1) * u * u) * A))
    + sqW u * ab (be * c) = F at e
  have hF' : ab al * ((K * u + (K - 1) * u * u) * A + sqW u * (A + (K * u + (K - 1) * u * u) * A))
      + sqW u * ab be * ab c + 2 * tau = F + 2 * tau := by rw [← hF]; grind
  rw [hF']
  generalize ab (al * s + be * c) = M at *
  have m1 := mul_le_l (show M + F ≤ M + (F + 2 * tau) by grind) hu
  have m2 := mul_le_l (show M + (F + u * (M + F)) ≤
    M + (F + 2 * tau + u * (M + (F + 2 * tau)) + tau) by grind) hu
  grind

/-! ## Norms -/

/-- `FormatBounds.norm2_bound` (leaves `sqW u`), then three `rel_step`s: `sqrt` (`8u`), the
rescaling multiply and the output rounding (`u` each). -/
theorem norm2Rel_sound {u n v p P T a b y ρ₁ ρ₂ ρ₃ : Rat} (hu : 0 ≤ u) (hu1 : u ≤ 1)
    (h : Ev u (sqW u) n v p P T T) (ha : 0 ≤ a) (hb : 0 ≤ b) (hav : a * a = v) (hbT : b * b = T)
    (hy : y = a * (1 + ρ₁) * (1 + ρ₂) * (1 + ρ₃)) (h₁ : ab ρ₁ ≤ 8 * u) (h₂ : ab ρ₂ ≤ u)
    (h₃ : ab ρ₃ ≤ u) : ab (y - b) ≤ norm2Bound n u b := by
  have hw := sqW_nonneg hu
  obtain ⟨e1, e2⟩ := norm2_bound hu hu1 hw h ha hb hav hbT
  obtain ⟨hn, -⟩ := leaves hw h
  have hc : totalCoef n u (sqW u) = (n - 1) * u * (1 + sqW u) + sqW u := by
    unfold totalCoef; rw [pos_of_nonneg (by grind)]
  have ht : ab (a - b) ≤ (if totalCoef n u (sqW u) ≤ 1 then
      totalCoef n u (sqW u) / (2 - totalCoef n u (sqW u)) else totalCoef n u (sqW u)) * b := by
    rw [hc]
    split
    · next hc1 =>
      have := e2 hc1
      have := le_div_of_mul_le (show 0 < 2 - ((n - 1) * u * (1 + sqW u) + sqW u) by grind)
        (show (2 - ((n - 1) * u * (1 + sqW u) + sqW u)) * ab (a - b) ≤
          ((n - 1) * u * (1 + sqW u) + sqW u) * b by grind)
      rw [Rat.div_def] at this ⊢; grind
    · exact e1
  have s1 := rel_step hb ht h₁ rfl
  have s2 := rel_step hb s1 h₂ rfl
  have s3 := rel_step hb s2 h₃ rfl
  simp only [norm2Bound, norm2Rel, relStep]
  rw [hy]; exact s3

/-- `KernelBounds.rsqrt_rel`, then rsqrt's own error (`8u`, `FormatBounds.rel_step`). -/
theorem rsqrtRel_sound {q qh r rh g u y ρ : Rat} (hq : 0 < q) (hr : 0 ≤ r) (hrh : 0 ≤ rh)
    (hrq : r * r * q = 1) (hrqh : rh * rh * qh = 1) (hg : ab (qh - q) ≤ g * q) (hg1 : g < 1)
    (hy : y = rh * (1 + ρ)) (hρ : ab ρ ≤ 8 * u) : ab (y - r) ≤ rsqrtRel g u * r := by
  have e := rsqrt_rel hq hr hrh hrq hrqh hg hg1
  have t : ab (rh - r) ≤ g / (2 - 2 * g) * r := by
    have := le_div_of_mul_le (show 0 < 2 - 2 * g by grind)
      (show (2 - 2 * g) * ab (rh - r) ≤ g * r by grind)
    rw [Rat.div_def] at this ⊢; grind
  unfold rsqrtRel relStep
  exact rel_step hr t hρ hy

/-! ## Variance -/

/-- Two-pass variance: the mean `m̂` from a first pass (`meanErr_sound`), the second pass over the
rounded squares (leaf error `sqW u`) and the division by `N` (`ErrorBounds.var_bound`). -/
theorem varTwoPass_sound {u n v₁ p₁ P₁ A v p P N Vh ρ₁ ρ m mh : Rat} (xs : List Rat)
    (hu : 0 ≤ u) (hu1 : u ≤ 1) (hn : n = xs.length) (hm : n * m = xs.sum)
    (h₁ : Ev u 0 n v₁ p₁ P₁ xs.sum A) (hmh : n * mh = v₁ * (1 + ρ₁)) (hρ₁ : ab ρ₁ ≤ u)
    (h : Ev u (sqW u) n v p P (sq mh xs) (sq mh xs)) (hV : N * Vh = v * (1 + ρ)) (hρ : ab ρ ≤ u) :
    ab (N * Vh - sq m xs) ≤ varTwoPass n u A (sq m xs) := by
  have hδ := meanErr_sound hu hu1 h₁ hm hmh hρ₁
  have e := var_bound xs hu hu1 (sqW_nonneg hu) hn hm hδ h hV hρ
  obtain ⟨hn1, -⟩ := leaves (Rat.le_refl) h₁
  simp only [varTwoPass, roundRel, totalCoef]
  rw [pos_of_nonneg (by grind)]
  have : n * (meanErr n u A * meanErr n u A) = n * meanErr n u A * meanErr n u A := by grind
  grind

/-- The variance `V = S2 / N` (`N ≥ 1`) rounded to the output type. -/
theorem varBound_sound {u n v₁ p₁ P₁ A v p P N Vh ρ₁ ρ m mh rr ρo : Rat} (xs : List Rat)
    (hu : 0 ≤ u) (hu1 : u ≤ 1) (hn : n = xs.length) (hm : n * m = xs.sum)
    (h₁ : Ev u 0 n v₁ p₁ P₁ xs.sum A) (hmh : n * mh = v₁ * (1 + ρ₁)) (hρ₁ : ab ρ₁ ≤ u)
    (h : Ev u (sqW u) n v p P (sq mh xs) (sq mh xs)) (hV : N * Vh = v * (1 + ρ)) (hρ : ab ρ ≤ u)
    (hN : 1 ≤ N) (hr : rr = Vh + ρo) (hρo : ab ρo ≤ u * ab Vh) :
    ab (rr - sq m xs / N) ≤ varBound n u A (sq m xs) N (sq m xs / N) := by
  have e := varTwoPass_sound xs hu hu1 hn hm h₁ hmh hρ₁ h hV hρ
  have hN0 : N ≠ 0 := by grind
  have hd : N * (Vh - sq m xs / N) = N * Vh - sq m xs := by
    have := Rat.div_mul_cancel (a := sq m xs) hN0; grind
  have e' : ab (Vh - sq m xs / N) ≤ varTwoPass n u A (sq m xs) / N := by
    apply le_div_of_mul_le (by grind)
    have : ab (N * (Vh - sq m xs / N)) = N * ab (Vh - sq m xs / N) := by
      rw [ab_mul, ab_of_nonneg (show 0 ≤ N by grind)]
    rw [← this, hd]; exact e
  have hV0 := div_nonneg (sq_nonneg m xs) (show 0 < N by grind)
  have := round_out e' (show ab (sq m xs / N) ≤ sq m xs / N by rw [ab_of_nonneg hV0]; exact Rat.le_refl) hu hr hρo
  unfold varBound roundOut; rw [atLeastOne_of_one_le hN]; exact this

/-- The deviation of the second pass: `|fl(x - m̂)| ≤ (1 + u)(2M + δ)` (then `ovfBound_sound` on
the rounded squares gives `varOvf`). -/
theorem varOvf_sound {x m mh M n u d ρ : Rat} (hx : ab x ≤ M) (hm : ab m ≤ M)
    (hδ : ab (mh - m) ≤ (n * u + pos (n - 1) * u * u) * M) (hd : d = (x - mh) * (1 + ρ))
    (hρ : ab ρ ≤ u) : ab d ≤ (1 + u) * (2 * M + (n * u + pos (n - 1) * u * u) * M) := by
  have h1 : ab (x - mh) ≤ 2 * M + (n * u + pos (n - 1) * u * u) * M := by
    have := ab_sub x mh
    have := ab_add m (mh - m)
    grind
  have h2 : ab (1 + ρ) ≤ 1 + u := by
    have := ab_add 1 ρ; have : ab (1 : Rat) = 1 := ab_of_nonneg (by grind)
    grind
  rw [hd, ab_mul]
  have := Rat.mul_le_mul_of_nonneg_right h1 (ab_nonneg (1 + ρ))
  have := mul_le_l h2 (show 0 ≤ 2 * M + (n * u + pos (n - 1) * u * u) * M by
    have := ab_nonneg (x - mh); grind)
  grind

/-! ## Rescaled sums and softmax -/

/-- `KernelBounds.rescaled_bound` and `rescaled_range`. -/
theorem rescaled_sound {u n v X S G : Rat} (hu : 0 ≤ u) (hu1 : u ≤ 1) (h : Rs u n v X S G) :
    (0 < S → ab (v - S) ≤ rescaledBeta n u G S * S) ∧ v ≤ rescaledMax n u G := by
  have hb := rescaled_bound hu hu1 h
  have hr := rescaled_range hu hu1 h
  obtain ⟨-, -, -, h₁⟩ := rs_sound h
  rcases h₁ with ⟨rfl, rfl, -, rfl, rfl⟩ | e
  · refine ⟨fun h => by grind, ?_⟩
    unfold rescaledMax; grind
  · obtain ⟨hn, -⟩ := leaves (Rat.le_refl) e
    refine ⟨fun hS => ?_, ?_⟩
    · unfold rescaledBeta; rw [pos_of_nonneg (by grind), Rat.div_mul_cancel (by grind)]; exact hb
    · unfold rescaledMax; rw [pos_of_nonneg (by grind)]; exact hr.2

/-- Whatever `β`: `1 ≤ Ŝ ≤ smax` and `ŷ Ŝ = ê` bound `ŷ` by `e (1 + α)` and `e (1 - α) / smax`. -/
theorem softmax_crude {e eh Sh smax yh α : Rat} (heh : 0 ≤ eh) (hnum : ab (eh - e) ≤ α * e)
    (hS1 : 1 ≤ Sh) (hSm : Sh ≤ smax) (hyh : yh * Sh = eh) :
    yh ≤ e * (1 + α) ∧ e * (1 - α) / smax ≤ yh := by
  have hy0 : 0 ≤ yh := by
    by_cases hc : 0 ≤ yh
    · exact hc
    · have := Rat.mul_lt_mul_of_pos_right (show yh < 0 by grind) (show 0 < Sh by grind); grind
  have := le_ab (eh - e); have := neg_le_ab (eh - e)
  have k1 := mul_le_l hS1 hy0
  have k2 := mul_le_l hSm hy0
  exact ⟨by grind, div_le_of_le_mul (by grind) (by grind)⟩

/-- `ops_nn.softmax_bound`: the computed `ŷ = ê / Ŝ` against the exact `y = e / S`, for every
flush term `f, tau ≥ 0`. -/
theorem softmaxBound_sound {u n Sh X S G e eh y yh α f tau : Rat} (hu : 0 ≤ u) (hu1 : u ≤ 1)
    (h : Rs u n Sh X S G) (hS : 0 < S) (he : 0 < e) (heh : 0 ≤ eh)
    (hnum : ab (eh - e) ≤ α * e) (hy : y * S = e) (hyh : yh * Sh = eh) (hS1 : 1 ≤ Sh)
    (hf : 0 ≤ f) (htau : 0 ≤ tau) :
    ab (yh - y) ≤ softmaxBound n u G S α y f e tau := by
  obtain ⟨hβ, hmax⟩ := rescaled_sound hu hu1 h
  have hβ := hβ hS
  obtain ⟨c1, c2⟩ := softmax_crude heh hnum hS1 hmax hyh
  have hcrude : ab (yh - y) ≤ bmax (e * (1 + α) - y) (y - e * (1 - α) / rescaledMax n u G) :=
    ab_le (by have := le_bmax_left (e * (1 + α) - y) (y - e * (1 - α) / rescaledMax n u G); grind)
      (by have := le_bmax_right (e * (1 + α) - y) (y - e * (1 - α) / rescaledMax n u G); grind)
  simp only [softmaxBound]
  split
  · next hlt =>
    have hy0 : 0 ≤ y := by
      by_cases hc : 0 ≤ y
      · exact hc
      · have := Rat.mul_lt_mul_of_pos_right (show y < 0 by grind) hS; grind
    have hrel := quot_rel he hS hlt hy hyh hnum hβ
    have hfS := div_nonneg hf hS
    have : ab (yh - y) ≤ ((α + rescaledBeta n u G S) * y + f / S) / (1 - rescaledBeta n u G S) :=
      le_div_of_mul_le (by grind) (by grind)
    have := le_bmin (x := ((α + rescaledBeta n u G S) * y + f / S) / (1 - rescaledBeta n u G S))
      this (show ab (yh - y) ≤ bmax (e * (1 + α) - y) (y - e * (1 - α) / rescaledMax n u G) +
        4 * tau by grind)
    grind
  · grind

end AIRLean.Bounds
