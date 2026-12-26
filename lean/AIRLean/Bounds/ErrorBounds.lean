import AIRLean.Bounds.ErrorBoundsDefs

/-!
# Error bounds behind the fuzzer's tolerances

Rounding-model proofs over `Rat` for arbitrary-order summation trees (`Ev`, `tree_bound`), sums,
means, dot products, two-pass variance/std (`var_bound`, `std_of_var`), and softmax normalisation
(`quot_rel`, `softmax_bound`).
-/

namespace AIRLean.ErrorBounds

theorem le_ab (x : Rat) : x ≤ ab x := by unfold ab; split <;> grind
theorem neg_le_ab (x : Rat) : -x ≤ ab x := by unfold ab; split <;> grind
theorem ab_nonneg (x : Rat) : 0 ≤ ab x := by unfold ab; split <;> grind
theorem ab_le {x c : Rat} (h1 : x ≤ c) (h2 : -x ≤ c) : ab x ≤ c := by unfold ab; split <;> grind
theorem ab_of_nonneg {x : Rat} (h : 0 ≤ x) : ab x = x := by unfold ab; split <;> grind
theorem ab_add (x y : Rat) : ab (x + y) ≤ ab x + ab y := by unfold ab; split <;> split <;> split <;> grind
theorem ab_sub (x y : Rat) : ab (x - y) ≤ ab x + ab y := by unfold ab; split <;> split <;> split <;> grind
theorem ab_sub_comm (x y : Rat) : ab (x - y) = ab (y - x) := by unfold ab; split <;> split <;> grind

theorem ab_le_add_sub (x y : Rat) : ab x ≤ ab y + ab (x - y) := by
  have := ab_add y (x - y); grind

theorem msq (x : Rat) : 0 ≤ x * x := by
  by_cases hc : x < 0
  · have := Rat.mul_pos (a := -x) (b := -x) (by grind) (by grind); grind
  · exact Rat.mul_nonneg (by grind) (by grind)

theorem ab_mul (x y : Rat) : ab (x * y) = ab x * ab y := by
  by_cases hx : x < 0 <;> by_cases hy : y < 0
  · have := Rat.mul_pos (a := -x) (b := -y) (by grind) (by grind); simp only [ab, hx, hy, ↓reduceIte]; split <;> grind
  · have := Rat.mul_nonneg (a := -x) (b := y) (by grind) (by grind); simp only [ab, hx, hy, ↓reduceIte]; split <;> grind
  · have := Rat.mul_nonneg (a := x) (b := -y) (by grind) (by grind); simp only [ab, hx, hy, ↓reduceIte]; split <;> grind
  · have := Rat.mul_nonneg (a := x) (b := y) (by grind) (by grind); simp only [ab, hx, hy, ↓reduceIte]; split <;> grind

theorem ab_mul_le {x y c : Rat} (h : ab x ≤ c) : ab (x * y) ≤ c * ab y := by
  rw [ab_mul]; exact Rat.mul_le_mul_of_nonneg_right h (ab_nonneg y)

theorem mul_le_l {a b c : Rat} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b :=
  Rat.mul_le_mul_of_nonneg_left h hc

theorem nn {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := Rat.mul_nonneg ha hb

theorem lt_of_mul_lt {k x y : Rat} (hk : 0 < k) (h : k * x < k * y) : x < y := by
  by_cases hxy : x < y
  · exact hxy
  · have := mul_le_l (show y ≤ x by grind) (show 0 ≤ k by grind); grind

theorem le_of_mul_le_mul_left {k x y : Rat} (hk : 0 < k) (h : k * x ≤ k * y) : x ≤ y := by
  by_cases hc : x ≤ y
  · exact hc
  · have := Rat.mul_lt_mul_of_pos_left (show y < x by grind) hk; grind

theorem sq_le_sq_of_ab_le {x δ : Rat} (h : ab x ≤ δ) : x * x ≤ δ * δ := by
  have hsq : x * x = ab x * ab x := by rw [← ab_mul]; exact (ab_of_nonneg (msq x)).symm
  rw [hsq]
  have := mul_le_l h (ab_nonneg x)
  have := Rat.mul_le_mul_of_nonneg_right h (show 0 ≤ δ by have := ab_nonneg x; grind)
  grind

/-! ## Summation trees -/

inductive Ev (u w : Rat) : Rat → Rat → Rat → Rat → Rat → Rat → Prop
  | leaf (x y : Rat) : ab (x - y) ≤ w * ab y → Ev u w 1 x x (ab x) y (ab y)
  | add {n₁ n₂ a b p₁ p₂ P₁ P₂ s₁ s₂ A₁ A₂ : Rat} (δ : Rat) :
      Ev u w n₁ a p₁ P₁ s₁ A₁ → Ev u w n₂ b p₂ P₂ s₂ A₂ →
      ab δ ≤ u * ab (a + b) → ab δ ≤ ab a → ab δ ≤ ab b →
      Ev u w (n₁ + n₂) (a + b + δ) (p₁ + p₂) (P₁ + P₂) (s₁ + s₂) (A₁ + A₂)
  | fma {n a p P s A : Rat} (y δ : Rat) :
      Ev u w n a p P s A → ab δ ≤ u * ab (a + y) → ab δ ≤ ab y →
      Ev u w (n + 1) (a + y + δ) (p + y) (P + ab y) (s + y) (A + ab y)

theorem leaves {u w n v p P s A : Rat} (hw : 0 ≤ w) (h : Ev u w n v p P s A) :
    1 ≤ n ∧ 0 ≤ A ∧ ab s ≤ A ∧ ab p ≤ P ∧ ab (p - s) ≤ w * A ∧ P ≤ (1 + w) * A := by
  induction h with
  | leaf x y hxy => have := ab_nonneg y; have := ab_le_add_sub x y; grind
  | @add _ _ _ _ p₁ p₂ _ _ s₁ s₂ _ _ _ _ _ _ _ _ ih₁ ih₂ =>
    have := ab_add s₁ s₂; have := ab_add p₁ p₂; have := ab_add (p₁ - s₁) (p₂ - s₂); grind
  | @fma _ _ p _ s _ y _ _ _ _ ih =>
    have := ab_add s y; have := ab_add p y; have := ab_nonneg y; have := nn hw (ab_nonneg y)
    have : ab (p + y - (s + y)) = ab (p - s) := by congr 1; grind
    grind

/-- **Any evaluation order**: `|v - p| ≤ (n - 1) u P`, with no condition on `n u`. -/
theorem tree_bound {u w n v p P s A : Rat} (hu : 0 ≤ u) (hu1 : u ≤ 1) (hw : 0 ≤ w)
    (h : Ev u w n v p P s A) : ab (v - p) ≤ (n - 1) * u * P := by
  induction h with
  | leaf x _ _ => rw [show x - x = 0 by grind, show (1 : Rat) - 1 = 0 by grind]; simp [ab]
  | @add n₁ n₂ a b p₁ p₂ P₁ P₂ _ _ _ _ δ h₁ h₂ hδu hδa hδb ih₁ ih₂ =>
    obtain ⟨hn₁, -, -, hp₁, -⟩ := leaves hw h₁
    obtain ⟨hn₂, -, -, hp₂, -⟩ := leaves hw h₂
    have hP₁ : 0 ≤ P₁ := by have := ab_nonneg p₁; grind
    have hP₂ : 0 ≤ P₂ := by have := ab_nonneg p₂; grind
    have := ab_add (a - p₁) (b - p₂); have := ab_add (a - p₁ + (b - p₂)) δ
    have ha : ab a ≤ P₁ + ab (a - p₁) := by have := ab_le_add_sub a p₁; grind
    have hb : ab b ≤ P₂ + ab (b - p₂) := by have := ab_le_add_sub b p₂; grind
    have _ := nn (nn (show 0 ≤ n₂ by grind) hu) hP₁; have _ := nn (nn (show 0 ≤ n₁ by grind) hu) hP₂
    have _ := nn (nn (show 0 ≤ n₁ - 1 by grind) hu) hP₁; have _ := nn (nn (show 0 ≤ n₂ - 1 by grind) hu) hP₂
    suffices hδ : ab δ ≤ n₂ * u * P₁ + n₁ * u * P₂ by grind
    by_cases cb : ab b ≤ n₂ * u * P₁ + n₁ * u * P₂; · grind
    by_cases ca : ab a ≤ n₂ * u * P₁ + n₁ * u * P₂; · grind
    have _ := nn (nn (show 0 ≤ n₂ - 1 by grind) hP₂) (show 0 ≤ 1 - u by grind)
    have _ := nn (nn (show 0 ≤ n₁ - 1 by grind) hP₁) (show 0 ≤ 1 - u by grind)
    have _ := mul_le_l (Rat.le_of_lt (lt_of_mul_lt (k := n₂) (by grind) (by grind) : u * P₁ < P₂)) (nn (show 0 ≤ n₁ - 1 by grind) hu)
    have _ := mul_le_l (Rat.le_of_lt (lt_of_mul_lt (k := n₁) (by grind) (by grind) : u * P₂ < P₁)) (nn (show 0 ≤ n₂ - 1 by grind) hu)
    have _ := mul_le_l ih₁ hu; have _ := mul_le_l ih₂ hu
    have _ := mul_le_l (ab_add a b) hu; have _ := mul_le_l ha hu; have _ := mul_le_l hb hu
    grind
  | @fma n a p P _ _ y δ h₁ hδu hδy ih =>
    obtain ⟨hn, -, -, hp, -⟩ := leaves hw h₁
    have hP : 0 ≤ P := by have := ab_nonneg p; grind
    have hy := ab_nonneg y
    have := ab_add (a - p) δ
    have ha : ab a ≤ P + ab (a - p) := by have := ab_le_add_sub a p; grind
    have _ := nn hu hP; have _ := nn (nn (show 0 ≤ n by grind) hu) hy
    suffices hδ : ab δ ≤ u * P + n * u * ab y by grind
    by_cases cy : ab y ≤ u * P + n * u * ab y; · grind
    have _ := mul_le_l (show u * P ≤ ab y by grind) (nn (show 0 ≤ n - 1 by grind) hu)
    have _ := mul_le_l ih hu; have _ := mul_le_l (ab_add a y) hu; have _ := mul_le_l ha hu
    grind

theorem total {u w n v p P s A : Rat} (hu : 0 ≤ u) (hu1 : u ≤ 1) (hw : 0 ≤ w)
    (h : Ev u w n v p P s A) : ab (v - s) ≤ ((n - 1) * u * (1 + w) + w) * A := by
  have t := tree_bound hu hu1 hw h
  obtain ⟨hn, -, -, -, hps, hP⟩ := leaves hw h
  have := mul_le_l hP (nn (show 0 ≤ n - 1 by grind) hu)
  have := ab_add (v - p) (p - s); grind

theorem sum_bound {u n v p P s A : Rat} (hu : 0 ≤ u) (hu1 : u ≤ 1) (h : Ev u 0 n v p P s A) :
    ab (v - s) ≤ (n - 1) * u * A := by have := total hu hu1 Rat.le_refl h; grind

theorem dot_bound {u n v p P s A : Rat} (hu : 0 ≤ u) (hu1 : u ≤ 1) (h : Ev u u n v p P s A) :
    ab (v - s) ≤ (n * u + (n - 1) * u * u) * A := by have := total hu hu1 hu h; grind

theorem round_out {v s r ρ uo E A : Rat} (hvs : ab (v - s) ≤ E) (hs : ab s ≤ A) (huo : 0 ≤ uo)
    (hr : r = v + ρ) (hρ : ab ρ ≤ uo * ab v) : ab (r - s) ≤ E + uo * (A + E) := by
  have := mul_le_l (show ab v ≤ A + E by have := ab_le_add_sub v s; grind) huo
  have := ab_add (v - s) ρ; subst hr; grind

private theorem round_out_case {u uo c d v s A r ρ : Rat} (hu : 0 ≤ u) (huo : u ≤ uo)
    (huo1 : uo ≤ 1) (hc : 0 ≤ c) (hcd : c + 1 ≤ d) (hA : 0 ≤ A) (hs : ab s ≤ A)
    (e : ab (v - s) ≤ c * u * A) (hr : r = v + ρ) (hρ : ab ρ ≤ uo * ab v)
    (hcase : ρ = 0 ∨ 2 * u ≤ uo) : ab (r - s) ≤ d * uo * A := by
  have hro := round_out e hs (by grind) hr hρ
  have _ := mul_le_l huo (nn hc hA); have huoA := nn (show (0 : Rat) ≤ uo by grind) hA
  rcases hcase with rfl | h2
  · have := nn (show (0 : Rat) ≤ d - c by grind) huoA; grind
  · have _ := mul_le_l h2 (nn (nn hc hA) (show 0 ≤ 1 + uo by grind))
    have _ := mul_le_l huo1 (nn (nn hc hA) (show 0 ≤ uo by grind))
    have _ := nn (show (0 : Rat) ≤ d - c - 1 by grind) huoA; grind

theorem sum_python {u uo n v p P s A r ρ : Rat} (hu : 0 ≤ u) (huo : u ≤ uo) (huo1 : uo ≤ 1)
    (h : Ev u 0 n v p P s A) (hr : r = v + ρ) (hρ : ab ρ ≤ uo * ab v)
    (hcase : ρ = 0 ∨ 2 * u ≤ uo) : ab (r - s) ≤ (n + 2) * uo * A := by
  obtain ⟨hn, hA, hs, -⟩ := leaves Rat.le_refl h
  exact round_out_case (c := n - 1) (d := n + 2) hu huo huo1 (by grind) (by grind) hA hs
    (sum_bound hu (by grind) h) hr hρ hcase

theorem mean_bound {u n v p P s A m mh ρ : Rat} (hu : 0 ≤ u) (hu1 : u ≤ 1)
    (h : Ev u 0 n v p P s A) (hm : n * m = s) (hmh : n * mh = v * (1 + ρ)) (hρ : ab ρ ≤ u) :
    n * ab (mh - m) ≤ (n - 1) * u * A + u * (A + (n - 1) * u * A) := by
  obtain ⟨hn, _, hs, -⟩ := leaves Rat.le_refl h
  have := round_out (sum_bound hu hu1 h) hs hu (r := v * (1 + ρ)) (ρ := v * ρ) (by grind)
    (by rw [Rat.mul_comm v ρ]; exact ab_mul_le hρ)
  have : n * ab (mh - m) = ab (v * (1 + ρ) - s) := by
    rw [← ab_of_nonneg (show 0 ≤ n by grind), ← ab_mul]; congr 1; grind
  grind

theorem dot_python {u uo n v p P s A r ρ : Rat} (hu : 0 ≤ u) (huo : u ≤ uo) (huo1 : uo ≤ 1)
    (hK : (n - 1) * u ≤ 1) (h : Ev u u n v p P s A) (hr : r = v + ρ) (hρ : ab ρ ≤ uo * ab v)
    (hcase : ρ = 0 ∨ 2 * u ≤ uo) : ab (r - s) ≤ (n + 2) * uo * A := by
  have e := dot_bound hu (by grind) h
  obtain ⟨hn, hA, hs, -⟩ := leaves hu h
  have _ := mul_le_l hK (nn hu hA)
  exact round_out_case (c := n + 1) (d := n + 2) hu huo huo1 (by grind) (by grind) hA hs (by grind) hr hρ hcase

/-! ## Variance and standard deviation -/

theorem sq_expand (c : Rat) (xs : List Rat) :
    sq c xs = sq 0 xs - 2 * c * xs.sum + xs.length * (c * c) := by
  induction xs with
  | nil => simp [sq]; grind
  | cons x xs ih => simp only [sq, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢; rw [ih]; push_cast; grind

theorem sq_dev_shift (xs : List Rat) (m mh : Rat) (hm : xs.length * m = xs.sum) :
    sq mh xs = sq m xs + xs.length * ((m - mh) * (m - mh)) := by
  rw [sq_expand mh, sq_expand m, ← hm]; grind

theorem var_bound {u w n v p P N Vh ρ m mh δ : Rat} (xs : List Rat) (hu : 0 ≤ u) (hu1 : u ≤ 1)
    (hw : 0 ≤ w) (hn : n = xs.length) (hm : n * m = xs.sum) (hδ : ab (mh - m) ≤ δ)
    (h : Ev u w n v p P (sq mh xs) (sq mh xs)) (hV : N * Vh = v * (1 + ρ)) (hρ : ab ρ ≤ u) :
    ab (N * Vh - sq m xs) ≤ n * (δ * δ) +
      (((n - 1) * u * (1 + w) + w) + u * (1 + ((n - 1) * u * (1 + w) + w))) *
        (sq m xs + n * (δ * δ)) := by
  obtain ⟨hn1, _, hs, -⟩ := leaves hw h
  have r := round_out (total hu hu1 hw h) hs hu (r := v * (1 + ρ)) (ρ := v * ρ) (by grind)
    (by rw [Rat.mul_comm v ρ]; exact ab_mul_le hρ)
  have shift := sq_dev_shift xs m mh (by rw [← hn]; exact hm); rw [← hn] at shift
  have hd : (m - mh) * (m - mh) ≤ δ * δ := sq_le_sq_of_ab_le (by rwa [ab_sub_comm])
  have _ := mul_le_l hd (show 0 ≤ n by grind)
  have hc : 0 ≤ ((n - 1) * u * (1 + w) + w) + u * (1 + ((n - 1) * u * (1 + w) + w)) := by
    have := nn (nn (show 0 ≤ n - 1 by grind) hu) (show 0 ≤ 1 + w by grind)
    have := nn hu (show 0 ≤ 1 + ((n - 1) * u * (1 + w) + w) by grind); grind
  have _ := mul_le_l (show sq mh xs ≤ sq m xs + n * (δ * δ) by grind) hc
  have : ab (N * Vh - sq m xs) ≤ ab (v * (1 + ρ) - sq mh xs) + n * ((m - mh) * (m - mh)) := by
    rw [hV, shift]
    have := ab_add (v * (1 + ρ) - (sq m xs + n * ((m - mh) * (m - mh)))) (n * ((m - mh) * (m - mh)))
    rw [ab_of_nonneg (nn (show 0 ≤ n by grind) (msq (m - mh)))] at this; grind
  grind

theorem std_of_var {a b E : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : ab (a * a - b * b) ≤ E) :
    ab (a - b) * b ≤ E ∧ ab (a - b) * ab (a - b) ≤ E := by
  have hf : ab (a * a - b * b) = ab (a - b) * (a + b) := by
    rw [show a * a - b * b = (a - b) * (a + b) by grind, ab_mul, ab_of_nonneg (show 0 ≤ a + b by grind)]
  have h0 := ab_nonneg (a - b)
  have _ := mul_le_l (ab_le (by grind) (by grind) : ab (a - b) ≤ a + b) h0
  have _ := nn h0 ha; grind

/-! ## Softmax normalisation -/

theorem quot_rel {a b a' b' y y' α β : Rat} (ha : 0 < a) (hb : 0 < b) (hβ : β < 1)
    (hy : y * b = a) (hy' : y' * b' = a') (h1 : ab (a' - a) ≤ α * a)
    (h2 : ab (b' - b) ≤ β * b) : ab (y' - y) * (1 - β) ≤ (α + β) * y := by
  have hb' : (1 - β) * b ≤ b' := by have := neg_le_ab (b' - b); grind
  have key : (y' - y) * (b' * b) = (a' - a) * b - a * (b' - b) := by
    rw [show (y' - y) * (b' * b) = (y' * b') * b - (y * b) * b' by grind, hy, hy']; grind
  have k1 : ab ((y' - y) * (b' * b)) ≤ α * a * b + a * (β * b) := by
    rw [key]
    have := ab_sub ((a' - a) * b) (a * (b' - b))
    rw [ab_mul, ab_mul a, ab_of_nonneg (show 0 ≤ b by grind), ab_of_nonneg (show 0 ≤ a by grind)] at this
    have := Rat.mul_le_mul_of_nonneg_right h1 (show 0 ≤ b by grind)
    have := mul_le_l h2 (show 0 ≤ a by grind); grind
  have hb'0 : 0 ≤ b' := by have := nn (show 0 ≤ 1 - β by grind) (show 0 ≤ b by grind); grind
  rw [ab_mul, ab_of_nonneg (nn hb'0 (by grind))] at k1
  have := Rat.mul_le_mul_of_nonneg_right hb' (nn (ab_nonneg (y' - y)) (show 0 ≤ b by grind))
  rw [← hy] at k1
  exact le_of_mul_le_mul_left (Rat.mul_pos hb hb) (by grind)

theorem softmax_bound {u n Sh p P Eh S e eh y yh ρ η θ : Rat} (hu : 0 ≤ u) (hu1 : u ≤ 1)
    (he : 0 < e) (hS : 0 < S) (hsum : Ev u 0 n Sh p P Eh Eh) (hEh : ab (Eh - S) ≤ θ * S)
    (hβ : θ + (n - 1) * u * (1 + θ) < 1) (hnum : ab (eh - e) ≤ η * e) (hy : y * S = e)
    (hyh : yh * Sh = eh * (1 + ρ)) (hρ : ab ρ ≤ u) :
    ab (yh - y) * (1 - (θ + (n - 1) * u * (1 + θ))) ≤
      (η + u + η * u + (θ + (n - 1) * u * (1 + θ))) * y := by
  obtain ⟨hn, -⟩ := leaves Rat.le_refl hsum
  have es := sum_bound hu hu1 hsum
  have _ := mul_le_l (show Eh ≤ (1 + θ) * S by have := le_ab (Eh - S); grind) (nn (show 0 ≤ n - 1 by grind) hu)
  have hden : ab (Sh - S) ≤ (θ + (n - 1) * u * (1 + θ)) * S := by have := ab_add (Sh - Eh) (Eh - S); grind
  have hnum' : ab (eh * (1 + ρ) - e) ≤ (η + u + η * u) * e := by
    have := ab_add (eh - e) (eh * ρ); have := ab_mul_le (y := eh) hρ
    have _ := mul_le_l (show ab eh ≤ (1 + η) * e by have := ab_le_add_sub eh e; rw [ab_of_nonneg (x := e) (by grind)] at this; grind) hu
    rw [show eh * (1 + ρ) - e = (eh - e) + eh * ρ by grind]; rw [Rat.mul_comm eh ρ] at *; grind
  exact quot_rel he hS hβ hy hyh hnum' hden

end AIRLean.ErrorBounds
