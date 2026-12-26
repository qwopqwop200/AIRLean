import AIRLean.Bounds.ErrorBounds
import AIRLean.Bounds.FormatBoundsDefs

/-!
# Overflow conditions, any-length dot products, norms, quantized matmul, and block-aligned MMA

Built on `ErrorBounds.Ev`: overflow operand bounds (`add_operand_mag`, `fma_operand_mag`,
`inf_accept`), any-length dot products (`dot_any`), 2-norm (`sqrt_rel`, `norm2_bound`, `rel_step`),
affine quantized matmul (`tree_abs`, `affine_chunk`), and FTZ-safe block-aligned MMA
(`truncBlock_of_terms`, `truncBlockChain_bound`, `truncBlockDotB_sound`, `truncBlockDotB_nonneg`).
-/

namespace AIRLean.FormatBounds
open AIRLean.ErrorBounds

/-! ## Overflow -/

theorem ev_mag {u w n v p P s A : Rat} (hu : 0 ≤ u) (hu1 : u ≤ 1) (hw : 0 ≤ w)
    (h : Ev u w n v p P s A) : ab v ≤ (1 + (n - 1) * u) * P := by
  have := tree_bound hu hu1 hw h; obtain ⟨-, -, -, hp, -⟩ := leaves hw h
  have := ab_le_add_sub v p; grind

theorem ev_mag_A {u w n v p P s A : Rat} (hu : 0 ≤ u) (hu1 : u ≤ 1) (hw : 0 ≤ w)
    (h : Ev u w n v p P s A) : ab v ≤ (1 + (n - 1) * u) * (1 + w) * A := by
  have := ev_mag hu hu1 hw h; obtain ⟨hn, -, -, -, -, hP⟩ := leaves hw h
  have := mul_le_l hP (show 0 ≤ 1 + (n - 1) * u by have := nn (show 0 ≤ n - 1 by grind) hu; grind); grind

theorem thr_mono {u w n n' A A' : Rat} (hu : 0 ≤ u) (hw : 0 ≤ w) (hn : 1 ≤ n) (hnn : n ≤ n')
    (hA : 0 ≤ A) (hAA : A ≤ A') :
    (1 + (n - 1) * u) * (1 + w) * A ≤ (1 + (n' - 1) * u) * (1 + w) * A' := by
  have _ := mul_le_l (show n - 1 ≤ n' - 1 by grind) hu
  have _ := mul_le_l hAA (nn (show 0 ≤ 1 + (n - 1) * u by have := nn (show 0 ≤ n - 1 by grind) hu; grind) (show 0 ≤ 1 + w by grind))
  have _ := Rat.mul_le_mul_of_nonneg_right (Rat.mul_le_mul_of_nonneg_right
    (show 1 + (n - 1) * u ≤ 1 + (n' - 1) * u by grind) (show 0 ≤ 1 + w by grind)) (show 0 ≤ A' by grind)
  grind

theorem add_operand_mag {u w n₁ n₂ a b p₁ p₂ P₁ P₂ s₁ s₂ A₁ A₂ : Rat} (hu : 0 ≤ u) (hu1 : u ≤ 1)
    (hw : 0 ≤ w) (h₁ : Ev u w n₁ a p₁ P₁ s₁ A₁) (h₂ : Ev u w n₂ b p₂ P₂ s₂ A₂) :
    ab (a + b) ≤ (1 + (n₁ + n₂ - 1) * u) * (1 + w) * (A₁ + A₂) := by
  have _ := ev_mag_A hu hu1 hw h₁; have _ := ev_mag_A hu hu1 hw h₂
  obtain ⟨hn₁, hA₁, -⟩ := leaves hw h₁; obtain ⟨hn₂, hA₂, -⟩ := leaves hw h₂
  have _ := thr_mono (n' := n₁ + n₂) (A' := A₁) hu hw hn₁ (by grind) hA₁ Rat.le_refl
  have _ := thr_mono (n' := n₁ + n₂) (A' := A₂) hu hw hn₂ (by grind) hA₂ Rat.le_refl
  have _ := ab_add a b; rw [Rat.mul_add]; grind

theorem fma_operand_mag {u w n a p P s A y : Rat} (hu : 0 ≤ u) (hu1 : u ≤ 1) (hw : 0 ≤ w)
    (h : Ev u w n a p P s A) : ab (a + y) ≤ (1 + n * u) * (1 + w) * (A + ab y) := by
  have _ := ev_mag_A hu hu1 hw h; obtain ⟨hn, hA, -⟩ := leaves hw h
  have _ := thr_mono (n' := n + 1) (A' := A) hu hw hn (by grind) hA Rat.le_refl
  have _ := ab_add a y; have hy := ab_nonneg y
  have _ := nn (nn (show 0 ≤ n by grind) hu) hy
  have _ := nn (nn (nn (show 0 ≤ n by grind) hu) hw) hy; have _ := nn hw hy
  grind

theorem inf_accept {v s B M : Rat} (h : ab (v - s) ≤ B) (hB : B < M) (hv : M < ab v) :
    M < ab s + B ∧ (0 < v → 0 < s) ∧ (v < 0 → s < 0) := by
  have := ab_le_add_sub v s; have := le_ab (v - s); have := neg_le_ab (v - s)
  have _ : 0 < M := by have := ab_nonneg (v - s); grind
  refine ⟨by grind, fun _ => by rw [ab_of_nonneg (by grind)] at hv; grind,
    fun _ => by have : ab v = -v := by unfold ab; grind
                grind⟩

/-! ## Dot products of any length -/

theorem dot_any {u uo n v p P s A r ρ : Rat} (hu : 0 ≤ u) (huo : u ≤ uo) (huo1 : uo ≤ 1)
    (h : Ev u u n v p P s A) (hr : r = v + ρ) (hρ : ab ρ ≤ uo * ab v)
    (hcase : ρ = 0 ∨ 2 * u ≤ uo) :
    ab (r - s) ≤ ((n + 2) * uo + (n - 1) * uo * uo) * A := by
  have e := dot_bound hu (by grind) h
  obtain ⟨hn, hA, hs, -⟩ := leaves hu h
  have k0 := nn (show 0 ≤ n - 1 by grind) hA
  have k1 := nn k0 (show 0 ≤ uo by grind)
  have k2 := nn (show 0 ≤ n by grind) hA
  rcases hcase with rfl | h2
  · have _ := mul_le_l huo k2
    have _ := mul_le_l (Rat.mul_le_mul_of_nonneg_right huo hu) k0
    have _ := mul_le_l huo k1
    have _ := nn (show 0 ≤ uo by grind) hA; grind
  · have _ := round_out e hs (by grind) hr hρ
    have b1 := mul_le_l h2 k2
    have b2 : 4 * ((n - 1) * u * u * A) ≤ (n - 1) * uo * uo * A := by
      have _ := mul_le_l h2 (nn k0 hu); have _ := mul_le_l h2 k1; grind
    have _ := mul_le_l huo1 (nn k2 (show 0 ≤ uo by grind))
    have _ := mul_le_l huo1 (nn k1 (show 0 ≤ uo by grind))
    have _ := nn (show 0 ≤ uo by grind) hA
    have _ := mul_le_l b1 (show 0 ≤ uo by grind); have _ := mul_le_l b2 (show 0 ≤ uo by grind)
    have _ := nn k1 (show 0 ≤ uo by grind); grind

/-! ## 2-norm -/

theorem cancel_pos {x y b : Rat} (hb : 0 < b) (h : x * b ≤ y * b) : x ≤ y :=
  le_of_mul_le_mul_left hb (by grind)

theorem sqrt_rel {a b c : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : ab (a * a - b * b) ≤ c * (b * b)) :
    ab (a - b) ≤ c * b ∧ (c ≤ 1 → ab (a - b) * (2 - c) ≤ c * b) := by
  have hf : ab (a * a - b * b) = ab (a - b) * (a + b) := by
    rw [show a * a - b * b = (a - b) * (a + b) by grind, ab_mul, ab_of_nonneg (show 0 ≤ a + b by grind)]
  have h0 := ab_nonneg (a - b)
  by_cases hb0 : b = 0
  · subst hb0
    have e : ab (a - 0) = a := by rw [show a - 0 = a by grind]; exact ab_of_nonneg ha
    have ha0 : a = 0 := by
      rw [hf, e] at h; by_cases hp : 0 < a
      · have := Rat.mul_pos hp hp; grind
      · grind
    subst ha0; rw [e]; exact ⟨by grind, fun _ => by grind⟩
  have hbp : 0 < b := by grind
  have weak : ab (a - b) ≤ c * b := cancel_pos hbp (by have := mul_le_l (show b ≤ a + b by grind) h0; grind)
  refine ⟨weak, fun hc1 => cancel_pos hbp ?_⟩
  have hs : (2 - c) * b ≤ a + b := by
    by_cases hab : b ≤ a
    · have := nn hc hb; grind
    · have : ab (a - b) = b - a := by unfold ab; grind
      grind
  have := mul_le_l hs h0; grind

theorem norm2_bound {u w n v p P T a b : Rat} (hu : 0 ≤ u) (hu1 : u ≤ 1) (hw : 0 ≤ w)
    (h : Ev u w n v p P T T) (ha : 0 ≤ a) (hb : 0 ≤ b) (hav : a * a = v) (hbT : b * b = T) :
    ab (a - b) ≤ ((n - 1) * u * (1 + w) + w) * b ∧
    (((n - 1) * u * (1 + w) + w) ≤ 1 →
      ab (a - b) * (2 - ((n - 1) * u * (1 + w) + w)) ≤ ((n - 1) * u * (1 + w) + w) * b) := by
  have e := total hu hu1 hw h; obtain ⟨hn, -⟩ := leaves hw h
  have hc : 0 ≤ (n - 1) * u * (1 + w) + w := by
    have := nn (nn (show 0 ≤ n - 1 by grind) hu) (show 0 ≤ 1 + w by grind); grind
  rw [← hav, ← hbT] at e; exact sqrt_rel ha hb hc e

theorem rel_step {x x' y t e ρ : Rat} (hx : 0 ≤ x) (h : ab (x' - x) ≤ t * x)
    (hρ : ab ρ ≤ e) (hy : y = x' * (1 + ρ)) : ab (y - x) ≤ (t + e + t * e) * x := by
  have hx' : ab x' ≤ (1 + t) * x := by have := ab_le_add_sub x' x; rw [ab_of_nonneg hx] at this; grind
  have _ := ab_mul_le (y := x') hρ
  have _ := mul_le_l hx' (show 0 ≤ e by have := ab_nonneg ρ; grind)
  have _ := ab_add (x' - x) (ρ * x')
  subst hy; rw [show x' * (1 + ρ) - x = (x' - x) + ρ * x' by grind]; grind

/-! ## Affine quantized matmul -/

theorem tree_abs {u w n v p P s0 A0 s E Q : Rat} (hu : 0 ≤ u) (hu1 : u ≤ 1) (hw : 0 ≤ w)
    (h : Ev u w n v p P s0 A0) (hE : ab (p - s) ≤ E) (hQ : P ≤ Q) :
    ab (v - s) ≤ (n - 1) * u * Q + E := by
  have _ := tree_bound hu hu1 hw h; obtain ⟨hn, -⟩ := leaves hw h
  have _ := mul_le_l hQ (nn (show 0 ≤ n - 1 by grind) hu)
  have _ := ab_add (v - p) (p - s); grind

theorem affine_chunk {u m va pa Pa sa Aa vs ps Ps ss As sc bi ρ₁ ρ₂ ρ₃ : Rat}
    (hu : 0 ≤ u) (hu1 : u ≤ 1)
    (ha : Ev u u m va pa Pa sa Aa) (hs : Ev u 0 m vs ps Ps ss As)
    (h₁ : ab ρ₁ ≤ u) (h₂ : ab ρ₂ ≤ u) (h₃ : ab ρ₃ ≤ u) :
    ab ((sc * va * (1 + ρ₁) + bi * vs * (1 + ρ₂)) * (1 + ρ₃) - (sc * sa + bi * ss)) ≤
      (((m * u + (m - 1) * u * u) * (1 + u) + u) * (1 + u) + u) *
        (ab sc * Aa + ab bi * As) := by
  let c := m * u + (m - 1) * u * u
  let g := c * (1 + u) + u
  have hround : ∀ {v s A ρ k : Rat}, ab (v - s) ≤ k * A → ab s ≤ A → ab ρ ≤ u →
      ab (v * (1 + ρ) - s) ≤ (k * (1 + u) + u) * A := by
    intro v s A ρ k hvs hs hρ
    have := round_out hvs hs hu (r := v * (1 + ρ)) (ρ := v * ρ) (by grind)
      (by rw [Rat.mul_comm v ρ]; exact ab_mul_le hρ); grind
  obtain ⟨hm, hAa, hsa, -⟩ := leaves hu ha; obtain ⟨-, hAs, hss, -⟩ := leaves Rat.le_refl hs
  have g1 : ab (va * (1 + ρ₁) - sa) ≤ g * Aa := hround (dot_bound hu hu1 ha) hsa h₁
  have es' : ab (vs - ss) ≤ c * As := by
    have := sum_bound hu hu1 hs; have := nn (nn (nn (show 0 ≤ m - 1 by grind) hu) hu) hAs
    have := nn hu hAs; dsimp only [c]; grind
  have g2 : ab (vs * (1 + ρ₂) - ss) ≤ g * As := hround es' hss h₂
  have hX : ab (sc * va * (1 + ρ₁) + bi * vs * (1 + ρ₂) - (sc * sa + bi * ss)) ≤
      g * (ab sc * Aa + ab bi * As) := by
    rw [show sc * va * (1 + ρ₁) + bi * vs * (1 + ρ₂) - (sc * sa + bi * ss) =
      sc * (va * (1 + ρ₁) - sa) + bi * (vs * (1 + ρ₂) - ss) by grind]
    have := ab_add (sc * (va * (1 + ρ₁) - sa)) (bi * (vs * (1 + ρ₂) - ss))
    rw [ab_mul, ab_mul] at this
    have _ := mul_le_l g1 (ab_nonneg sc); have _ := mul_le_l g2 (ab_nonneg bi); grind
  have hX0 : ab (sc * sa + bi * ss) ≤ ab sc * Aa + ab bi * As := by
    have := ab_add (sc * sa) (bi * ss); rw [ab_mul, ab_mul] at this
    have _ := mul_le_l hsa (ab_nonneg sc); have _ := mul_le_l hss (ab_nonneg bi); grind
  exact hround hX hX0 h₃

/-! ## Block-aligned truncating MMA / dot-product accumulators (FTZ-safe) -/

inductive TruncBlockTerms (u tau M : Rat) : Nat → Rat → Rat → Rat → Prop
  | zero : TruncBlockTerms u tau M 0 0 0 0
  | snoc {m : Nat} {v s A : Rat} (y δ : Rat) :
      TruncBlockTerms u tau M m v s A → ab y ≤ M → ab δ ≤ 2 * u * M + tau →
      TruncBlockTerms u tau M (m + 1) (v + y + δ) (s + y) (A + ab y)

structure TruncBlock (u tau : Rat) (m : Nat) (v s A : Rat) : Prop where
  hA : 0 ≤ A
  hs : ab s ≤ A
  herr : ab (v - s) ≤ (m : Rat) * (2 * u) * A + (m : Rat) * tau

private theorem truncBlockTerms_inv {u tau M : Rat} {m : Nat} {v s A : Rat}
    (h : TruncBlockTerms u tau M m v s A) :
    0 ≤ A ∧ ab s ≤ A ∧ ab (v - s) ≤ (m : Rat) * (2 * u * M + tau) := by
  induction h with
  | zero => simp [ab]; grind
  | @snoc m v s A y δ _ _ hδ ih =>
    obtain ⟨hA, hs, herr⟩ := ih
    have _ := ab_nonneg y; have _ := ab_add s y; have _ := ab_add (v - s) δ
    have : v + y + δ - (s + y) = (v - s) + δ := by grind
    refine ⟨by grind, by grind, ?_⟩; rw [this, show ((m + 1 : Nat) : Rat) = (m : Rat) + 1 by grind]; grind

theorem truncBlock_of_terms {u tau M : Rat} {m : Nat} {v s A : Rat}
    (hu : 0 ≤ u) (hMA : M ≤ A) (h : TruncBlockTerms u tau M m v s A) :
    TruncBlock u tau m v s A := by
  obtain ⟨hA, hs, herr⟩ := truncBlockTerms_inv h
  have _ := mul_le_l hMA (nn (show (0 : Rat) ≤ (m : Rat) by exact_mod_cast Nat.zero_le m) (by grind : (0 : Rat) ≤ 2 * u))
  exact ⟨hA, hs, by grind⟩

inductive TruncBlockChain (u tau : Rat) : Nat → Nat → Rat → Rat → Rat → Prop
  | empty : TruncBlockChain u tau 0 0 0 0 0
  | cons {C K m : Nat} {v s A vb sb Ab δ : Rat} :
      TruncBlockChain u tau C K v s A → TruncBlock u tau m vb sb Ab →
      ab δ ≤ 2 * (2 * u) * (A + Ab) →
      TruncBlockChain u tau (C + 1) (K + m) (v + vb + δ) (s + sb) (A + Ab)

theorem truncBlockChain_bound {u tau : Rat} {C K : Nat} {v s A : Rat}
    (hu : 0 ≤ u) (h : TruncBlockChain u tau C K v s A) :
    0 ≤ A ∧ ab s ≤ A ∧ ab (v - s) ≤ ((K : Rat) + 2 * (C : Rat)) * (2 * u) * A + (K : Rat) * tau := by
  induction h with
  | empty => simp [ab]; grind
  | @cons C K m v s A vb sb Ab δ _ hb hδ ih =>
    obtain ⟨hA, hs, herr⟩ := ih; obtain ⟨hAb, hsb, herrb⟩ := hb
    have hK0 : (0 : Rat) ≤ (K : Rat) := by exact_mod_cast Nat.zero_le K
    have hC0 : (0 : Rat) ≤ (C : Rat) := by exact_mod_cast Nat.zero_le C
    have hm0 : (0 : Rat) ≤ (m : Rat) := by exact_mod_cast Nat.zero_le m
    have _ := ab_add s sb; have _ := ab_add (v - s) (vb - sb); have _ := ab_add ((v - s) + (vb - sb)) δ
    have _ := nn (nn hm0 (by grind : (0 : Rat) ≤ 2 * u)) hA
    have _ := nn (nn (show 0 ≤ (K : Rat) + 2 * (C : Rat) by grind) (by grind : (0 : Rat) ≤ 2 * u)) hAb
    refine ⟨by grind, by grind, ?_⟩
    rw [show ((C + 1 : Nat) : Rat) = (C : Rat) + 1 by grind,
        show ((K + m : Nat) : Rat) = (K : Rat) + (m : Rat) by grind,
        show v + vb + δ - (s + sb) = (v - s) + (vb - sb) + δ by grind]
    grind

theorem truncBlockDotB_sound {u tau v s S_hat : Rat} {C K b : Nat}
    (hu : 0 ≤ u) (hC : C ≤ (K + b - 1) / b) (h : TruncBlockChain u tau C K v s S_hat) :
    ab (v - s) ≤ truncBlockDotB K b u tau S_hat := by
  obtain ⟨hS, -, herr⟩ := truncBlockChain_bound hu h
  have hCr : (C : Rat) ≤ (((K + b - 1) / b : Nat) : Rat) := by exact_mod_cast hC
  have _ := Rat.mul_le_mul_of_nonneg_right (mul_le_l (show (K : Rat) + 2 * (C : Rat) ≤
    (K : Rat) + 2 * (((K + b - 1) / b : Nat) : Rat) by grind) (show (0 : Rat) ≤ 2 * u by grind)) hS
  unfold truncBlockDotB; grind

theorem truncBlockDotB_nonneg {K b : Nat} {u tau S_hat : Rat}
    (hu : 0 ≤ u) (htau : 0 ≤ tau) (hS : 0 ≤ S_hat) :
    0 ≤ truncBlockDotB K b u tau S_hat := by
  have hK0 : (0 : Rat) ≤ (K : Rat) := by exact_mod_cast Nat.zero_le K
  have hC0 : (0 : Rat) ≤ (((K + b - 1) / b : Nat) : Rat) := by exact_mod_cast Nat.zero_le ((K + b - 1) / b)
  have _ := nn (nn (show (0 : Rat) ≤ (K : Rat) + 2 * (((K + b - 1) / b : Nat) : Rat) by grind) (by grind : (0 : Rat) ≤ 2 * u)) hS
  have _ := nn hK0 htau; unfold truncBlockDotB; grind

end AIRLean.FormatBounds
