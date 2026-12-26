import AIRLean.Bounds.Fuzz
import AIRLean.Bounds.KernelBounds

/-!
# The fuzzer's bound definitions are the proved bounds

Restates the proved error models (`ErrorBounds`, `FormatBounds`, `KernelBounds`) directly in terms
of the rational definitions in `Bounds/Fuzz.lean` evaluated by `airlean/fuzz/bounds_gen.py`.
-/

namespace AIRLean.Bounds
open AIRLean.ErrorBounds AIRLean.FormatBounds AIRLean.KernelBounds

/-! ## Helpers -/

theorem pos_of_nonneg {x : Rat} (h : 0 ≤ x) : pos x = x := by unfold pos; split <;> grind
theorem pos_nonneg (x : Rat) : 0 ≤ pos x := by unfold pos; split <;> grind
theorem atLeastOne_of_one_le {x : Rat} (h : 1 ≤ x) : atLeastOne x = x := by unfold atLeastOne; split <;> grind
theorem le_bmax_left (x y : Rat) : x ≤ bmax x y := by unfold bmax; split <;> grind
theorem le_bmax_right (x y : Rat) : y ≤ bmax x y := by unfold bmax; split <;> grind
theorem le_bmin {a x y : Rat} (hx : a ≤ x) (hy : a ≤ y) : a ≤ bmin x y := by unfold bmin; split <;> grind

theorem sqW_nonneg {u : Rat} (hu : 0 ≤ u) : 0 ≤ sqW u := by
  unfold sqW; have _ := nn (nn hu hu) hu; have _ := nn hu hu; grind

theorem le_div_of_mul_le {a b X : Rat} (hb : 0 < b) (h : b * a ≤ X) : a ≤ X / b := by
  have _ := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt (Rat.inv_pos.mpr hb))
  have _ := Rat.mul_inv_cancel b (by grind); rw [Rat.div_def]
  have _ : b * a * b⁻¹ = a * (b * b⁻¹) := by grind
  grind

theorem div_le_of_le_mul {a b c : Rat} (hb : 0 < b) (h : a ≤ c * b) : a / b ≤ c := by
  have _ := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt (Rat.inv_pos.mpr hb))
  have _ := Rat.mul_inv_cancel b (by grind); rw [Rat.div_def]
  have _ : c * b * b⁻¹ = c * (b * b⁻¹) := by grind
  grind

theorem div_nonneg {a b : Rat} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b := by
  rw [Rat.div_def]; exact nn ha (Rat.le_of_lt (Rat.inv_pos.mpr hb))

private theorem le_div_mul_of_mul_le {d a c x : Rat} (hd : 0 < d) (h : d * a ≤ c * x) :
    a ≤ (c / d) * x := by have := le_div_of_mul_le hd h; rw [Rat.div_def] at this ⊢; grind

private theorem sq_mono {x y : Rat} (hx : 0 ≤ x) (h : x ≤ y) : x * x ≤ y * y := by
  have _ := mul_le_l h hx; have _ := Rat.mul_le_mul_of_nonneg_right (c := y) h (by grind); grind

private theorem roundOut_mono {u M x y : Rat} (hu : 0 ≤ u) (h : x ≤ y) :
    roundOut x M u ≤ roundOut y M u := by
  unfold roundOut; have _ := mul_le_l (show M + x ≤ M + y by grind) hu; grind

private theorem nonneg_of_mul_pos_right {y b : Rat} (hb : 0 < b) (h : 0 ≤ y * b) : 0 ≤ y := by
  by_cases hc : 0 ≤ y; · exact hc
  · have := Rat.mul_lt_mul_of_pos_right (show y < 0 by grind) hb; grind

theorem sq_nonneg (c : Rat) (xs : List Rat) : 0 ≤ sq c xs := by
  induction xs with
  | nil => simp [sq]
  | cons x _ ih => simp only [sq, List.map_cons, List.sum_cons] at ih ⊢; have := msq (x - c); grind

theorem rel_round {v ρ e : Rat} (h : ab ρ ≤ e) : ab (v * ρ) ≤ e * ab v := by
  rw [Rat.mul_comm v ρ]; exact ab_mul_le h

/-! ## Sums and means -/

theorem sumBound_sound {u uo n v p P s A r ρ : Rat} (hu : 0 ≤ u) (huo : u ≤ uo) (huo1 : uo ≤ 1)
    (h : Ev u 0 n v p P s A) (hr : r = v + ρ) (hρ : ab ρ ≤ uo * ab v)
    (hcase : ρ = 0 ∨ 2 * u ≤ uo) : ab (r - s) ≤ sumBound n uo A :=
  sum_python hu huo huo1 h hr hρ hcase

theorem meanErr_sound {u n v p P s A m mh ρ : Rat} (hu : 0 ≤ u) (hu1 : u ≤ 1)
    (h : Ev u 0 n v p P s A) (hm : n * m = s) (hmh : n * mh = v * (1 + ρ)) (hρ : ab ρ ≤ u) :
    ab (mh - m) ≤ meanErr n u A := by
  have _ := mean_bound hu hu1 h hm hmh hρ; obtain ⟨hn, -⟩ := leaves Rat.le_refl h
  unfold meanErr; rw [pos_of_nonneg (by grind), atLeastOne_of_one_le hn]
  exact le_div_of_mul_le (by grind) (by grind)

theorem meanBound_sound {u uo n v p P s A m mh ρ r ρo : Rat} (hu : 0 ≤ u) (huo : u ≤ uo)
    (huo1 : uo ≤ 1) (h : Ev u 0 n v p P s A) (hm : n * m = s) (hmh : n * mh = v * (1 + ρ))
    (hρ : ab ρ ≤ u) (hr : r = mh + ρo) (hρo : ab ρo ≤ uo * ab mh)
    (hcase : ρo = 0 ∨ 2 * u ≤ uo) : ab (r - m) ≤ meanBound n uo A := by
  have hmb := mean_bound hu (by grind) h hm hmh hρ
  obtain ⟨hn, hA, hs, -⟩ := leaves Rat.le_refl h
  have _ : n * ab m ≤ A := by rw [← ab_cmul (by grind)]; grind
  have hnA := nn (show 0 ≤ n by grind) hA; have hB := nn (show 0 ≤ n - 1 by grind) hA
  have huo0 : 0 ≤ uo := by grind
  have _ := nn huo0 hA
  have key : n * ab (r - m) ≤ ((n + 2) * uo + (n - 1) * uo * uo) * A := by
    rcases hcase with rfl | h2
    · rw [show r - m = mh - m by grind]
      have _ := Rat.mul_le_mul_of_nonneg_right huo hnA
      have _ := Rat.mul_le_mul_of_nonneg_right (sq_mono hu huo) hB; grind
    · have _ : ab (r - m) ≤ ab (mh - m) + ab ρo := by have := ab_add (mh - m) ρo; rw [show mh - m + ρo = r - m by grind] at this; exact this
      have _ := mul_le_l (ab_le_add_sub mh m) huo0
      have _ := mul_le_l (show ab (r - m) ≤ ab (mh - m) + uo * (ab m + ab (mh - m)) by grind) (show 0 ≤ n by grind)
      have _ := mul_le_l (show n * ab m + n * ab (mh - m) ≤ A + (n * u + (n - 1) * u * u) * A by grind) huo0
      have a1 := Rat.mul_le_mul_of_nonneg_right h2 hnA
      have a3 := Rat.mul_le_mul_of_nonneg_right (show 4 * (u * u) ≤ uo * uo by have := sq_mono (show 0 ≤ 2 * u by grind) h2; grind) hB
      have _ := mul_le_l a1 huo0; have _ := mul_le_l a3 huo0
      have _ := Rat.mul_le_mul_of_nonneg_right huo1 (nn huo0 hnA)
      have hB2 := nn (nn huo0 huo0) hB; have _ := Rat.mul_le_mul_of_nonneg_right huo1 hB2; grind
  unfold meanBound; rw [pos_of_nonneg (by grind), atLeastOne_of_one_le hn]
  exact le_div_of_mul_le (by grind) key

theorem ovfBound_sound {u w n n₁ n₂ a b p₁ p₂ P₁ P₂ s₁ s₂ A₁ A₂ A : Rat} (hu : 0 ≤ u)
    (hu1 : u ≤ 1) (hw : 0 ≤ w) (h₁ : Ev u w n₁ a p₁ P₁ s₁ A₁) (h₂ : Ev u w n₂ b p₂ P₂ s₂ A₂)
    (hn : n₁ + n₂ ≤ n) (hA : A₁ + A₂ ≤ A) : ab (a + b) ≤ ovfBound n u w A := by
  have _ := add_operand_mag hu hu1 hw h₁ h₂
  obtain ⟨hn₁, hA₁, -⟩ := leaves hw h₁; obtain ⟨hn₂, hA₂, -⟩ := leaves hw h₂
  have _ := thr_mono (n := n₁ + n₂) (n' := n) (A := A₁ + A₂) (A' := A) hu hw (by grind) hn (by grind) hA
  unfold ovfBound; rw [pos_of_nonneg (by grind)]; grind

theorem ovfBound_fma_sound {u w n N a p P s A A' y : Rat} (hu : 0 ≤ u) (hu1 : u ≤ 1) (hw : 0 ≤ w)
    (h : Ev u w n a p P s A) (hN : n + 1 ≤ N) (hA : A + ab y ≤ A') :
    ab (a + y) ≤ ovfBound N u w A' := by
  have _ := fma_operand_mag (y := y) hu hu1 hw h; obtain ⟨hn, hA0, -⟩ := leaves hw h
  have := thr_mono (n := n + 1) (n' := N) (A := A + ab y) (A' := A') hu hw (by grind) hN (by have := ab_nonneg y; grind) hA
  unfold ovfBound; rw [pos_of_nonneg (by grind)]; rw [show n + 1 - 1 = n by grind] at this; grind

/-! ## Dot products -/

theorem dotBound_sound {u uo n v p P s A r ρ : Rat} (hu : 0 ≤ u) (huo : u ≤ uo) (huo1 : uo ≤ 1)
    (h : Ev u u n v p P s A) (hr : r = v + ρ) (hρ : ab ρ ≤ uo * ab v)
    (hcase : ρ = 0 ∨ 2 * u ≤ uo) : ab (r - s) ≤ dotBound n uo A := by
  obtain ⟨hn, -⟩ := leaves hu h
  unfold dotBound dotCoef; rw [pos_of_nonneg (by grind)]; exact dot_any hu huo huo1 h hr hρ hcase

theorem maskedBound_sound {u w n v p P s A r ρ₁ ρ₂ : Rat} (hu : 0 ≤ u) (hu1 : u ≤ 1) (hw : 0 ≤ w)
    (hwu : w ≤ sqW u) (h : Ev u w n v p P s A) (hr : r = v * (1 + ρ₁) * (1 + ρ₂))
    (h₁ : ab ρ₁ ≤ u) (h₂ : ab ρ₂ ≤ u) : ab (r - s) ≤ maskedBound n u A := by
  have _ := total hu hu1 hw h; obtain ⟨hn, hA, hs, -⟩ := leaves hw h
  have _ := mul_le_l (show 1 + w ≤ 1 + sqW u by grind) (nn (show 0 ≤ n - 1 by grind) hu)
  have _ := Rat.mul_le_mul_of_nonneg_right
    (show (n - 1) * u * (1 + w) + w ≤ (n - 1) * u * (1 + sqW u) + sqW u by grind) hA
  have e' : ab (v - s) ≤ totalCoef n u (sqW u) * A := by unfold totalCoef; rw [pos_of_nonneg (by grind)]; grind
  have r1 := round_out e' hs hu (r := v * (1 + ρ₁)) (ρ := v * ρ₁) (by grind) (rel_round h₁)
  have _ := round_out r1 hs hu (r := v * (1 + ρ₁) * (1 + ρ₂)) (ρ := v * (1 + ρ₁) * ρ₂) (by grind) (rel_round h₂)
  unfold maskedBound maskedCoef roundRel; rw [hr]; grind

theorem qmmBound_sound {u w C v p P s0 A0 s A' K m r ρ : Rat} (hu : 0 ≤ u) (hu1 : u ≤ 1)
    (hw : 0 ≤ w) (hm : 1 ≤ m) (h : Ev u w C v p P s0 A0)
    (hE : ab (p - s) ≤ qmmChunk m u * A') (hQ : P ≤ (1 + qmmChunk m u) * A')
    (hC : C - 1 ≤ K - m) (hA' : 0 ≤ A') (hs : ab s ≤ A') (hr : r = v + ρ)
    (hρ : ab ρ ≤ u * ab v) : ab (r - s) ≤ scaled (qmmCoef K m u) A' := by
  have hg : 0 ≤ qmmChunk m u := by
    unfold qmmChunk
    have _ := nn (show 0 ≤ m by grind) hu; have _ := nn (nn (pos_nonneg (m - 1)) hu) hu
    have h1 := nn (show 0 ≤ m * u + pos (m - 1) * u * u by grind) (show 0 ≤ 1 + u by grind)
    have _ := nn (show 0 ≤ (m * u + pos (m - 1) * u * u) * (1 + u) + u by grind) (show 0 ≤ 1 + u by grind); grind
  have _ := tree_abs hu hu1 hw h hE hQ
  have _ := Rat.mul_le_mul_of_nonneg_right (mul_le_l hC hu) (nn (show 0 ≤ 1 + qmmChunk m u by grind) hA')
  have e : ab (v - s) ≤ ((K - m) * u * (1 + qmmChunk m u) + qmmChunk m u) * A' := by grind
  have _ := round_out e hs hu hr (by rw [Rat.mul_comm] at hρ ⊢; grind)
  unfold scaled qmmCoef roundRel; grind

theorem addmmBound_sound {u K v s A al be c z r ρa ρb ρ ρo tau : Rat} (hu : 0 ≤ u)
    (htau : 0 ≤ tau) (hK : 1 ≤ K) (hvs : ab (v - s) ≤ (K * u + (K - 1) * u * u) * A)
    (hs : ab s ≤ A) (ha : ab ρa ≤ sqW u) (hb : ab ρb ≤ sqW u)
    (hz : z = (al * v * (1 + ρa) + be * c * (1 + ρb)) * (1 + ρ)) (hρ : ab ρ ≤ u)
    (hr : r = z * (1 + ρo)) (hρo : ab ρo ≤ u) :
    ab (r - (al * s + be * c)) ≤
      addmmBound K u A (ab c) (ab al) (ab be) (ab (al * s + be * c)) tau := by
  have e := addmm_bound hu hvs hs ha hb hz hρ hr hρo
  have _ : ab be * ab c = ab (be * c) := (ab_mul be c).symm
  simp only [addmmBound]; rw [pos_of_nonneg (by grind)]
  generalize hF : ab al * ((K * u + (K - 1) * u * u) * A + sqW u * (A + (K * u + (K - 1) * u * u) * A))
    + sqW u * ab (be * c) = F at e
  rw [show ab al * ((K * u + (K - 1) * u * u) * A + sqW u * (A + (K * u + (K - 1) * u * u) * A))
      + sqW u * ab be * ab c + 2 * tau = F + 2 * tau by rw [← hF]; grind]
  have m1 := roundOut_mono (M := ab (al * s + be * c)) hu (show F ≤ F + 2 * tau by grind)
  have m2 := roundOut_mono (M := ab (al * s + be * c)) hu
    (show roundOut F (ab (al * s + be * c)) u ≤ roundOut (F + 2 * tau) (ab (al * s + be * c)) u + tau by grind)
  unfold roundOut at m1 m2 ⊢; grind

/-! ## Norms -/

theorem norm2Rel_sound {u n v p P T a b y ρ₁ ρ₂ ρ₃ : Rat} (hu : 0 ≤ u) (hu1 : u ≤ 1)
    (h : Ev u (sqW u) n v p P T T) (ha : 0 ≤ a) (hb : 0 ≤ b) (hav : a * a = v) (hbT : b * b = T)
    (hy : y = a * (1 + ρ₁) * (1 + ρ₂) * (1 + ρ₃)) (h₁ : ab ρ₁ ≤ 8 * u) (h₂ : ab ρ₂ ≤ u)
    (h₃ : ab ρ₃ ≤ u) : ab (y - b) ≤ norm2Bound n u b := by
  obtain ⟨e1, e2⟩ := norm2_bound hu hu1 (sqW_nonneg hu) h ha hb hav hbT
  obtain ⟨hn, -⟩ := leaves (sqW_nonneg hu) h
  have hc : totalCoef n u (sqW u) = (n - 1) * u * (1 + sqW u) + sqW u := by unfold totalCoef; rw [pos_of_nonneg (by grind)]
  have ht : ab (a - b) ≤ (if totalCoef n u (sqW u) ≤ 1 then
      totalCoef n u (sqW u) / (2 - totalCoef n u (sqW u)) else totalCoef n u (sqW u)) * b := by
    rw [hc]; split
    · next hc1 => exact le_div_mul_of_mul_le (by grind) (by have := e2 hc1; grind)
    · exact e1
  simp only [norm2Bound, norm2Rel, relStep, hy]
  exact rel_step hb (rel_step hb (rel_step hb ht h₁ rfl) h₂ rfl) h₃ rfl

theorem rsqrtRel_sound {q qh r rh g u y ρ : Rat} (hq : 0 < q) (hr : 0 ≤ r) (hrh : 0 ≤ rh)
    (hrq : r * r * q = 1) (hrqh : rh * rh * qh = 1) (hg : ab (qh - q) ≤ g * q) (hg1 : g < 1)
    (hy : y = rh * (1 + ρ)) (hρ : ab ρ ≤ 8 * u) : ab (y - r) ≤ rsqrtRel g u * r := by
  have _ := rsqrt_rel hq hr hrh hrq hrqh hg hg1
  unfold rsqrtRel relStep; exact rel_step hr (le_div_mul_of_mul_le (by grind) (by grind)) hρ hy

/-! ## Variance -/

theorem varTwoPass_sound {u n v₁ p₁ P₁ A v p P N Vh ρ₁ ρ m mh : Rat} (xs : List Rat)
    (hu : 0 ≤ u) (hu1 : u ≤ 1) (hn : n = xs.length) (hm : n * m = xs.sum)
    (h₁ : Ev u 0 n v₁ p₁ P₁ xs.sum A) (hmh : n * mh = v₁ * (1 + ρ₁)) (hρ₁ : ab ρ₁ ≤ u)
    (h : Ev u (sqW u) n v p P (sq mh xs) (sq mh xs)) (hV : N * Vh = v * (1 + ρ)) (hρ : ab ρ ≤ u) :
    ab (N * Vh - sq m xs) ≤ varTwoPass n u A (sq m xs) := by
  have _ := var_bound xs hu hu1 (sqW_nonneg hu) hn hm (meanErr_sound hu hu1 h₁ hm hmh hρ₁) h hV hρ
  obtain ⟨hn1, -⟩ := leaves Rat.le_refl h₁
  simp only [varTwoPass, roundRel, totalCoef]; rw [pos_of_nonneg (by grind)]; grind

theorem varBound_sound {u n v₁ p₁ P₁ A v p P N Vh ρ₁ ρ m mh rr ρo : Rat} (xs : List Rat)
    (hu : 0 ≤ u) (hu1 : u ≤ 1) (hn : n = xs.length) (hm : n * m = xs.sum)
    (h₁ : Ev u 0 n v₁ p₁ P₁ xs.sum A) (hmh : n * mh = v₁ * (1 + ρ₁)) (hρ₁ : ab ρ₁ ≤ u)
    (h : Ev u (sqW u) n v p P (sq mh xs) (sq mh xs)) (hV : N * Vh = v * (1 + ρ)) (hρ : ab ρ ≤ u)
    (hN : 1 ≤ N) (hr : rr = Vh + ρo) (hρo : ab ρo ≤ u * ab Vh) :
    ab (rr - sq m xs / N) ≤ varBound n u A (sq m xs) N (sq m xs / N) := by
  have e := varTwoPass_sound xs hu hu1 hn hm h₁ hmh hρ₁ h hV hρ
  have hd : N * (Vh - sq m xs / N) = N * Vh - sq m xs := by have := Rat.div_mul_cancel (a := sq m xs) (by grind : N ≠ 0); grind
  have e' : ab (Vh - sq m xs / N) ≤ varTwoPass n u A (sq m xs) / N := by
    apply le_div_of_mul_le (by grind); rw [← ab_cmul (by grind), hd]; exact e
  have := round_out e' (by rw [ab_of_nonneg (div_nonneg (sq_nonneg m xs) (by grind))]; exact Rat.le_refl) hu hr hρo
  unfold varBound roundOut; rwa [atLeastOne_of_one_le hN]

theorem varOvf_sound {x m mh M n u d ρ : Rat} (hx : ab x ≤ M) (hm : ab m ≤ M)
    (hδ : ab (mh - m) ≤ (n * u + pos (n - 1) * u * u) * M) (hd : d = (x - mh) * (1 + ρ))
    (hρ : ab ρ ≤ u) : ab d ≤ (1 + u) * (2 * M + (n * u + pos (n - 1) * u * u) * M) := by
  have h1 : ab (x - mh) ≤ 2 * M + (n * u + pos (n - 1) * u * u) * M := by
    have := ab_sub x mh; have := ab_le_add_sub mh m; grind
  have h2 : ab (1 + ρ) ≤ 1 + u := by have := ab_add 1 ρ; rw [ab_of_nonneg (by grind : (0 : Rat) ≤ 1)] at this; grind
  rw [hd, ab_mul]
  have _ := Rat.mul_le_mul_of_nonneg_right h1 (ab_nonneg (1 + ρ))
  have _ := mul_le_l h2 (show 0 ≤ 2 * M + (n * u + pos (n - 1) * u * u) * M by have := ab_nonneg (x - mh); grind)
  grind

/-! ## Rescaled sums and softmax -/

theorem rescaled_sound {u n v X S G : Rat} (hu : 0 ≤ u) (hu1 : u ≤ 1) (h : Rs u n v X S G) :
    (0 < S → ab (v - S) ≤ rescaledBeta n u G S * S) ∧ v ≤ rescaledMax n u G := by
  have hb := rescaled_bound hu hu1 h; have hr := rescaled_range hu hu1 h
  obtain ⟨-, -, -, h₁⟩ := rs_sound h
  rcases h₁ with ⟨rfl, rfl, -, rfl, rfl⟩ | e
  · exact ⟨fun _ => by grind, by unfold rescaledMax; grind⟩
  · obtain ⟨hn, -⟩ := leaves Rat.le_refl e
    exact ⟨fun _ => by unfold rescaledBeta; rw [pos_of_nonneg (by grind), Rat.div_mul_cancel (by grind)]; exact hb,
      by unfold rescaledMax; rw [pos_of_nonneg (by grind)]; exact hr.2⟩

theorem softmax_crude {e eh Sh smax yh α : Rat} (heh : 0 ≤ eh) (hnum : ab (eh - e) ≤ α * e)
    (hS1 : 1 ≤ Sh) (hSm : Sh ≤ smax) (hyh : yh * Sh = eh) :
    yh ≤ e * (1 + α) ∧ e * (1 - α) / smax ≤ yh := by
  have hy0 : 0 ≤ yh := nonneg_of_mul_pos_right (b := Sh) (by grind) (by grind)
  have _ := le_ab (eh - e); have _ := neg_le_ab (eh - e)
  have _ := mul_le_l hS1 hy0; have _ := mul_le_l hSm hy0
  exact ⟨by grind, div_le_of_le_mul (by grind) (by grind)⟩

theorem softmaxBound_sound {u n Sh X S G e eh y yh α f tau : Rat} (hu : 0 ≤ u) (hu1 : u ≤ 1)
    (h : Rs u n Sh X S G) (hS : 0 < S) (he : 0 < e) (heh : 0 ≤ eh)
    (hnum : ab (eh - e) ≤ α * e) (hy : y * S = e) (hyh : yh * Sh = eh) (hS1 : 1 ≤ Sh)
    (hf : 0 ≤ f) (htau : 0 ≤ tau) :
    ab (yh - y) ≤ softmaxBound n u G S α y f e tau := by
  obtain ⟨hβ, hmax⟩ := rescaled_sound hu hu1 h
  obtain ⟨c1, c2⟩ := softmax_crude heh hnum hS1 hmax hyh
  have hcrude : ab (yh - y) ≤ bmax (e * (1 + α) - y) (y - e * (1 - α) / rescaledMax n u G) :=
    ab_le (by have := le_bmax_left (e * (1 + α) - y) (y - e * (1 - α) / rescaledMax n u G); grind)
      (by have := le_bmax_right (e * (1 + α) - y) (y - e * (1 - α) / rescaledMax n u G); grind)
  simp only [softmaxBound]; split
  · next hlt =>
    have _ := nonneg_of_mul_pos_right hS (by grind : 0 ≤ y * S)
    have _ := quot_rel he hS hlt hy hyh hnum (hβ hS)
    have _ := div_nonneg hf hS
    have h1 : ab (yh - y) ≤ ((α + rescaledBeta n u G S) * y + f / S) / (1 - rescaledBeta n u G S) :=
      le_div_of_mul_le (by grind) (by grind)
    have _ := le_bmin h1 (show ab (yh - y) ≤ bmax (e * (1 + α) - y) (y - e * (1 - α) / rescaledMax n u G) + 4 * tau by grind)
    grind
  · grind

end AIRLean.Bounds
