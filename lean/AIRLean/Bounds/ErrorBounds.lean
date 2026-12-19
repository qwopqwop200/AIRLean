/-!
# Error bounds behind the fuzzer's tolerances

The fuzzer judges a float result against a bound `B` from an error model of the operation
(`airlean/fuzz/tolerance.py`); a mismatch is a candidate only when `|got - ref| ≥ 10 B`. A bound
that is too small is a false-positive risk. This file proves the models for sums, dot products,
variance/std and the normalisation step of softmax.

## Rounding model
Numbers are `Rat`. A rounded addition of computed operands `a`, `b` returns `a + b + δ` with
* `|δ| ≤ u |a + b|` (round to nearest, unit roundoff `u`, no overflow, no flush to zero), and
* `|δ| ≤ |a|` and `|δ| ≤ |b|`: round to nearest returns the float nearest to `a + b`, and `a`
  (resp. `b`) is a float at distance `|b|` (resp. `|a|`).
A fused multiply-add `fma(x, y, a)` is an addition whose operand `x y` is exact and need not be
a float, so only `|δ| ≤ |x y|` holds on that side. A leaf (a summand, or a rounded product) is
a computed value `x` for an exact value `y` with `|x - y| ≤ w |y|` (`w = 0` for a plain sum,
`w = u` for rounded products).

`Ev u w n v p P s A` says: a summation tree with `n` leaves, built from these steps in any
shape (sequential, pairwise, SIMD-group trees, split-K partial sums, fma chains), computes `v`;
`p`, `P` are the sum and absolute sum of the computed leaves, `s`, `A` of the exact leaves.

## Theorems
* `tree_bound` — `|v - p| ≤ (n - 1) u P` for every tree and every `n` (no condition on `n u`).
  This is the bound of Jeannerod and Rump (SIAM J. Matrix Anal. Appl. 34(2), 2013) for any
  evaluation order; the proof here is a direct induction using the `|δ| ≤ |a|, |b|` property.
* `sum_bound`, `dot_bound` — `|v - s| ≤ (n - 1) u A` for sums; `≤ (n u + (n - 1) u²) A` for dot
  products with rounded products (fma steps make it smaller).
* `sum_python` — with one final rounding to the output type (unit `uo ≥ u`; none when the
  accumulator is the output type, otherwise at least one more bit, `2u ≤ uo`): the result is
  within `(n + 2) uo Σ|x|`, the bound of `ops_reduce.sum_bound`, for every `n`.
* `mean_bound` — the mean `fl(v / n)`: `n |m̂ - m| ≤ ((n - 1) u + u + (n - 1) u²) A`.
* `dot_python` — if `(K - 1) u ≤ 1`, a dot product of length `K` rounded to the output type is
  within `(K + 2) uo Σ|a_k b_k|`, the bound of `ops_linalg.mm_bound`.
* `var_bound` — two-pass variance with a mean `m̂` within `δ` of the mean: with
  `T = Σ (x - m̂)²` and `S2 = Σ (x - m)²`, `T = S2 + n (m - m̂)²` exactly (`sq_dev_shift`), and
  the computed `N V̂` is within `n δ² + c (S2 + n δ²)` of `S2`, `c` the rounding factor of the
  second pass. `ops_reduce.var_bound` is checked against it in `tests/lean/test_lean.py`.
* `std_of_var` — if `|a² - b²| ≤ E` (`a`, `b ≥ 0`), then `|a - b| b ≤ E` and `|a - b|² ≤ E`:
  the two forms `min(B / sd, sqrt(B))` of the std bound.
* `softmax_bound` — `ŷ = fl(ê_i / Ŝ)` with `|ê_i - e_i| ≤ η e_i` and `Ŝ` a rounded sum of
  nonnegative `ê_j` whose exact sum is within `θ S` of `S = Σ e_j`: with
  `β = θ + (n - 1) u (1 + θ) < 1`, `|ŷ - y| (1 - β) ≤ (η + u + η u + β) y`.

## Not covered
Flush to zero inside a sum (Apple GPUs flush float32/bfloat16 subnormal results, an absolute
error below the smallest normal per addition; the comparator tolerates it once), overflow
(`loose` rows), the exponential's own error model in softmax and logsumexp (`η`, `θ` are
hypotheses: `Rat` has no `exp`), Welford variance, products, and the elementwise ulp models.
-/

namespace AIRLean.ErrorBounds

/-- Absolute value (core `Rat.abs` has few lemmas). -/
def ab (x : Rat) : Rat := if x < 0 then -x else x

theorem le_ab (x : Rat) : x ≤ ab x := by unfold ab; split <;> grind
theorem neg_le_ab (x : Rat) : -x ≤ ab x := by unfold ab; split <;> grind
theorem ab_nonneg (x : Rat) : 0 ≤ ab x := by unfold ab; split <;> grind
theorem ab_le {x c : Rat} (h1 : x ≤ c) (h2 : -x ≤ c) : ab x ≤ c := by unfold ab; split <;> grind
theorem ab_of_nonneg {x : Rat} (h : 0 ≤ x) : ab x = x := by unfold ab; split <;> grind
theorem ab_add (x y : Rat) : ab (x + y) ≤ ab x + ab y := by
  have := le_ab x; have := le_ab y; have := neg_le_ab x; have := neg_le_ab y
  exact ab_le (by grind) (by grind)
theorem ab_sub (x y : Rat) : ab (x - y) ≤ ab x + ab y := by
  have := le_ab x; have := le_ab y; have := neg_le_ab x; have := neg_le_ab y
  exact ab_le (by grind) (by grind)

theorem msq (x : Rat) : 0 ≤ x * x := by
  by_cases hc : x < 0
  · have := Rat.mul_pos (a := -x) (b := -x) (by grind) (by grind); grind
  · exact Rat.mul_nonneg (by grind) (by grind)

theorem ab_mul (x y : Rat) : ab (x * y) = ab x * ab y := by
  have h1 : 0 ≤ x → 0 ≤ y → 0 ≤ x * y := fun a b => Rat.mul_nonneg a b
  have h2 : x < 0 → 0 ≤ y → x * y ≤ 0 := fun a b => by
    have := Rat.mul_nonneg (a := -x) (b := y) (by grind) b; grind
  have h3 : 0 ≤ x → y < 0 → x * y ≤ 0 := fun a b => by
    have := Rat.mul_nonneg (a := x) (b := -y) a (by grind); grind
  have h4 : x < 0 → y < 0 → 0 < x * y := fun a b => by
    have := Rat.mul_pos (a := -x) (b := -y) (by grind) (by grind); grind
  unfold ab; split <;> split <;> split <;> grind

/-- `|x| ≤ c` bounds `|x y|` by `c |y|`. -/
theorem ab_mul_le {x y c : Rat} (h : ab x ≤ c) : ab (x * y) ≤ c * ab y := by
  rw [ab_mul]; exact Rat.mul_le_mul_of_nonneg_right h (ab_nonneg y)

theorem mul_le_l {a b c : Rat} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b :=
  Rat.mul_le_mul_of_nonneg_left h hc

theorem nn {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := Rat.mul_nonneg ha hb

theorem lt_of_mul_lt {k x y : Rat} (hk : 0 < k) (h : k * x < k * y) : x < y := by
  by_cases hxy : x < y
  · exact hxy
  · have := mul_le_l (show y ≤ x by grind) (show 0 ≤ k by grind); grind

/-! ## Summation trees -/

/-- `Ev u w n v p P s A`: a summation tree with `n` leaves computes `v`; `p`, `P` are the sum and
absolute sum of the computed leaves, `s`, `A` of the exact leaves. -/
inductive Ev (u w : Rat) : Rat → Rat → Rat → Rat → Rat → Rat → Prop
  /-- A summand or rounded product: computed `x` for the exact `y`. -/
  | leaf (x y : Rat) : ab (x - y) ≤ w * ab y → Ev u w 1 x x (ab x) y (ab y)
  /-- A rounded addition of two subtrees. -/
  | add {n₁ n₂ a b p₁ p₂ P₁ P₂ s₁ s₂ A₁ A₂ : Rat} (δ : Rat) :
      Ev u w n₁ a p₁ P₁ s₁ A₁ → Ev u w n₂ b p₂ P₂ s₂ A₂ →
      ab δ ≤ u * ab (a + b) → ab δ ≤ ab a → ab δ ≤ ab b →
      Ev u w (n₁ + n₂) (a + b + δ) (p₁ + p₂) (P₁ + P₂) (s₁ + s₂) (A₁ + A₂)
  /-- `fma(x, y', a)` with the exact product `y = x y'`. -/
  | fma {n a p P s A : Rat} (y δ : Rat) :
      Ev u w n a p P s A → ab δ ≤ u * ab (a + y) → ab δ ≤ ab y →
      Ev u w (n + 1) (a + y + δ) (p + y) (P + ab y) (s + y) (A + ab y)

/-- Facts about the leaves alone. -/
theorem leaves {u w n v p P s A : Rat} (hw : 0 ≤ w) (h : Ev u w n v p P s A) :
    1 ≤ n ∧ 0 ≤ A ∧ ab s ≤ A ∧ ab p ≤ P ∧ ab (p - s) ≤ w * A ∧ P ≤ (1 + w) * A := by
  induction h with
  | leaf x y hxy =>
    have := ab_nonneg y; have := ab_sub x y
    have : ab x ≤ ab (x - y) + ab y := by have := ab_add (x - y) y; grind
    grind
  | @add n₁ n₂ a b p₁ p₂ P₁ P₂ s₁ s₂ A₁ A₂ δ _ _ _ _ _ ih₁ ih₂ =>
    have := ab_add s₁ s₂; have := ab_add p₁ p₂
    have : ab (p₁ + p₂ - (s₁ + s₂)) ≤ ab (p₁ - s₁) + ab (p₂ - s₂) := by
      have := ab_add (p₁ - s₁) (p₂ - s₂); grind
    grind
  | @fma n a p P s A y δ _ _ _ ih =>
    have := ab_add s y; have := ab_add p y; have := ab_nonneg y
    have : ab (p + y - (s + y)) = ab (p - s) := by congr 1; grind
    have := nn hw (ab_nonneg y)
    grind

/-- **Any evaluation order**: `|v - p| ≤ (n - 1) u P`, with no condition on `n u`. -/
theorem tree_bound {u w n v p P s A : Rat} (hu : 0 ≤ u) (hu1 : u ≤ 1) (hw : 0 ≤ w)
    (h : Ev u w n v p P s A) : ab (v - p) ≤ (n - 1) * u * P := by
  induction h with
  | leaf x y _ => have : x - x = 0 := by grind
                  rw [this, show (1:Rat) - 1 = 0 by grind]; simp [ab]
  | @add n₁ n₂ a b p₁ p₂ P₁ P₂ s₁ s₂ A₁ A₂ δ h₁ h₂ hδu hδa hδb ih₁ ih₂ =>
    obtain ⟨hn₁, -, -, hp₁, -⟩ := leaves hw h₁
    obtain ⟨hn₂, -, -, hp₂, -⟩ := leaves hw h₂
    have hP₁ : 0 ≤ P₁ := by have := ab_nonneg p₁; grind
    have hP₂ : 0 ≤ P₂ := by have := ab_nonneg p₂; grind
    -- the error of this node must fit in the slack S = n₂ u P₁ + n₁ u P₂
    have tri : ab (a + b + δ - (p₁ + p₂)) ≤ ab (a - p₁) + ab (b - p₂) + ab δ := by
      have := ab_add (a - p₁) (b - p₂); have := ab_add (a - p₁ + (b - p₂)) δ; grind
    have ha : ab a ≤ P₁ + ab (a - p₁) := by have := ab_add p₁ (a - p₁); grind
    have hb : ab b ≤ P₂ + ab (b - p₂) := by have := ab_add p₂ (b - p₂); grind
    have e₁ := nn (nn (show 0 ≤ n₂ by grind) hu) hP₁
    have e₂ := nn (nn (show 0 ≤ n₁ by grind) hu) hP₂
    have f₁ := nn (nn (show 0 ≤ n₁ - 1 by grind) hu) hP₁
    have f₂ := nn (nn (show 0 ≤ n₂ - 1 by grind) hu) hP₂
    suffices hδ : ab δ ≤ n₂ * u * P₁ + n₁ * u * P₂ by grind
    by_cases cb : ab b ≤ n₂ * u * P₁ + n₁ * u * P₂
    · grind
    by_cases ca : ab a ≤ n₂ * u * P₁ + n₁ * u * P₂
    · grind
    -- both operands are large: u P₁ < P₂ and u P₂ < P₁
    have g₂ := nn (nn (show 0 ≤ n₂ - 1 by grind) hP₂) (show 0 ≤ 1 - u by grind)
    have g₁ := nn (nn (show 0 ≤ n₁ - 1 by grind) hP₁) (show 0 ≤ 1 - u by grind)
    have r₁ : u * P₁ < P₂ := lt_of_mul_lt (k := n₂) (by grind) (by grind)
    have r₂ : u * P₂ < P₁ := lt_of_mul_lt (k := n₁) (by grind) (by grind)
    have k₁ := mul_le_l (Rat.le_of_lt r₁) (nn (show 0 ≤ n₁ - 1 by grind) hu)
    have k₂ := mul_le_l (Rat.le_of_lt r₂) (nn (show 0 ≤ n₂ - 1 by grind) hu)
    have m₁ := mul_le_l ih₁ hu
    have m₂ := mul_le_l ih₂ hu
    have := mul_le_l (ab_add a b) hu
    have := mul_le_l ha hu
    have := mul_le_l hb hu
    grind
  | @fma n a p P s A y δ h₁ hδu hδy ih =>
    obtain ⟨hn, -, -, hp, -⟩ := leaves hw h₁
    have hP : 0 ≤ P := by have := ab_nonneg p; grind
    have hy := ab_nonneg y
    have tri : ab (a + y + δ - (p + y)) ≤ ab (a - p) + ab δ := by
      have := ab_add (a - p) δ; grind
    have ha : ab a ≤ P + ab (a - p) := by have := ab_add p (a - p); grind
    have e₁ := nn hu hP
    have e₂ := nn (nn (show 0 ≤ n by grind) hu) hy
    suffices hδ : ab δ ≤ u * P + n * u * ab y by grind
    by_cases cy : ab y ≤ u * P + n * u * ab y
    · grind
    have r : u * P ≤ ab y := by grind
    have k := mul_le_l r (nn (show 0 ≤ n - 1 by grind) hu)
    have := mul_le_l ih hu
    have := mul_le_l (ab_add a y) hu
    have := mul_le_l ha hu
    grind

/-- Total error against the exact leaves. -/
theorem total {u w n v p P s A : Rat} (hu : 0 ≤ u) (hu1 : u ≤ 1) (hw : 0 ≤ w)
    (h : Ev u w n v p P s A) : ab (v - s) ≤ ((n - 1) * u * (1 + w) + w) * A := by
  have t := tree_bound hu hu1 hw h
  obtain ⟨hn, hA, -, -, hps, hP⟩ := leaves hw h
  have := mul_le_l hP (nn (show 0 ≤ n - 1 by grind) hu)
  have := ab_add (v - p) (p - s)
  grind

/-- Sums in any order: `|v - s| ≤ (n - 1) u Σ|x|`. -/
theorem sum_bound {u n v p P s A : Rat} (hu : 0 ≤ u) (hu1 : u ≤ 1) (h : Ev u 0 n v p P s A) :
    ab (v - s) ≤ (n - 1) * u * A := by
  have := total hu hu1 (Rat.le_refl) h; grind

/-- Dot products with rounded products (`w = u`). -/
theorem dot_bound {u n v p P s A : Rat} (hu : 0 ≤ u) (hu1 : u ≤ 1) (h : Ev u u n v p P s A) :
    ab (v - s) ≤ (n * u + (n - 1) * u * u) * A := by
  have := total hu hu1 hu h; grind

/-- One final rounding `r = v + ρ`, `|ρ| ≤ uo |v|`, adds `uo (A + E)`. -/
theorem round_out {v s r ρ uo E A : Rat} (hvs : ab (v - s) ≤ E) (hs : ab s ≤ A) (huo : 0 ≤ uo)
    (hr : r = v + ρ) (hρ : ab ρ ≤ uo * ab v) : ab (r - s) ≤ E + uo * (A + E) := by
  have : ab v ≤ A + E := by have := ab_add s (v - s); grind
  have := mul_le_l this huo
  have := ab_add (v - s) ρ
  subst hr; grind

/-- `ops_reduce.sum_bound`: `(n + 2) uo Σ|x|` holds for every `n`, when the accumulator is the
output type (no final rounding) or has at least one more bit (`2u ≤ uo`). -/
theorem sum_python {u uo n v p P s A r ρ : Rat} (hu : 0 ≤ u) (huo : u ≤ uo) (huo1 : uo ≤ 1)
    (h : Ev u 0 n v p P s A) (hr : r = v + ρ) (hρ : ab ρ ≤ uo * ab v)
    (hcase : ρ = 0 ∨ 2 * u ≤ uo) : ab (r - s) ≤ (n + 2) * uo * A := by
  have e := sum_bound hu (by grind) h
  obtain ⟨hn, hA, hs, -⟩ := leaves (Rat.le_refl) h
  have := round_out e hs (by grind) hr hρ
  have k := mul_le_l huo (nn (show 0 ≤ n - 1 by grind) hA)
  rcases hcase with h0 | h2
  · subst h0; have : r = v := by grind
    subst this; have := nn (nn (show (0:Rat) ≤ 3 by grind) (show 0 ≤ uo by grind)) hA; grind
  · -- (n-1) u A (1 + uo) ≤ (n-1) (uo/2) A (1 + uo) ≤ (n-1) uo A
    have a1 := mul_le_l h2 (nn (nn (show 0 ≤ n - 1 by grind) hA) (show 0 ≤ 1 + uo by grind))
    have a2 := mul_le_l huo1 (nn (nn (show 0 ≤ n - 1 by grind) hA) (show 0 ≤ uo by grind))
    have := nn (show (0:Rat) ≤ uo by grind) hA
    grind

/-- The mean `m̂ = fl(v / n)`, stated as `n m̂ = v (1 + ρ)`, `n m = s`. -/
theorem mean_bound {u n v p P s A m mh ρ : Rat} (hu : 0 ≤ u) (hu1 : u ≤ 1)
    (h : Ev u 0 n v p P s A) (hm : n * m = s) (hmh : n * mh = v * (1 + ρ)) (hρ : ab ρ ≤ u) :
    n * ab (mh - m) ≤ (n - 1) * u * A + u * (A + (n - 1) * u * A) := by
  have e := sum_bound hu hu1 h
  obtain ⟨hn, hA, hs, -⟩ := leaves (Rat.le_refl) h
  have := round_out e hs hu (r := v * (1 + ρ)) (ρ := v * ρ) (by grind)
    (by rw [Rat.mul_comm v ρ]; exact ab_mul_le hρ)
  have : n * ab (mh - m) = ab (v * (1 + ρ) - s) := by
    rw [← ab_of_nonneg (show 0 ≤ n by grind), ← ab_mul]; congr 1; grind
  grind

/-- `ops_linalg.mm_bound`: a dot product of length `K` with `(K - 1) u ≤ 1`, rounded to the
output type, is within `(K + 2) uo Σ|a_k b_k|`. -/
theorem dot_python {u uo n v p P s A r ρ : Rat} (hu : 0 ≤ u) (huo : u ≤ uo) (huo1 : uo ≤ 1)
    (hK : (n - 1) * u ≤ 1)
    (h : Ev u u n v p P s A) (hr : r = v + ρ) (hρ : ab ρ ≤ uo * ab v)
    (hcase : ρ = 0 ∨ 2 * u ≤ uo) : ab (r - s) ≤ (n + 2) * uo * A := by
  have e := dot_bound hu (by grind) h
  obtain ⟨hn, hA, hs, -⟩ := leaves hu h
  -- (n u + (n-1) u u) A ≤ (n + 1) u A
  have b1 := mul_le_l hK (nn hu hA)
  have e' : ab (v - s) ≤ (n + 1) * u * A := by grind
  have := round_out e' hs (by grind) hr hρ
  have k := mul_le_l huo (nn (show 0 ≤ n + 1 by grind) hA)
  rcases hcase with h0 | h2
  · subst h0; have : r = v := by grind
    subst this; have := nn (show (0:Rat) ≤ uo by grind) hA; grind
  · have a1 := mul_le_l h2 (nn (nn (show 0 ≤ n + 1 by grind) hA) (show 0 ≤ 1 + uo by grind))
    have a2 := mul_le_l huo1 (nn (nn (show 0 ≤ n + 1 by grind) hA) (show 0 ≤ uo by grind))
    have := nn (show (0:Rat) ≤ uo by grind) hA
    grind

/-! ## Variance and standard deviation -/

/-- `Σ (x - c)²`. -/
def sq (c : Rat) (xs : List Rat) : Rat := (xs.map fun x => (x - c) * (x - c)).sum

theorem sq_expand (c : Rat) (xs : List Rat) :
    sq c xs = sq 0 xs - 2 * c * xs.sum + xs.length * (c * c) := by
  induction xs with
  | nil => simp [sq]; grind
  | cons x xs ih => simp only [sq, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
                    rw [ih]; push_cast; grind

/-- Shifting the centre: `Σ (x - m̂)² = Σ (x - m)² + n (m - m̂)²` when `n m = Σ x`. -/
theorem sq_dev_shift (xs : List Rat) (m mh : Rat) (hm : xs.length * m = xs.sum) :
    sq mh xs = sq m xs + xs.length * ((m - mh) * (m - mh)) := by
  rw [sq_expand mh, sq_expand m, ← hm]; grind

/-- Two-pass variance. The second pass sums `T = Σ (x - m̂)²` as a tree whose leaves are the
rounded squares (`w` their relative error, e.g. `(1 + u)³ - 1`), then `N V̂ = v (1 + ρ)`.
With `|m̂ - m| ≤ δ`: `|N V̂ - S2| ≤ n δ² + c (S2 + n δ²)`. -/
theorem var_bound {u w n v p P N Vh ρ m mh δ : Rat} (xs : List Rat) (hu : 0 ≤ u) (hu1 : u ≤ 1)
    (hw : 0 ≤ w) (hn : n = xs.length) (hm : n * m = xs.sum) (hδ : ab (mh - m) ≤ δ)
    (h : Ev u w n v p P (sq mh xs) (sq mh xs)) (hV : N * Vh = v * (1 + ρ)) (hρ : ab ρ ≤ u) :
    ab (N * Vh - sq m xs) ≤ n * (δ * δ) +
      (((n - 1) * u * (1 + w) + w) + u * (1 + ((n - 1) * u * (1 + w) + w))) *
        (sq m xs + n * (δ * δ)) := by
  have e := total hu hu1 hw h
  obtain ⟨hn1, hT, hs, -⟩ := leaves hw h
  have r := round_out e hs hu (r := v * (1 + ρ)) (ρ := v * ρ) (by grind)
    (by rw [Rat.mul_comm v ρ]; exact ab_mul_le hρ)
  have shift := sq_dev_shift xs m mh (by rw [← hn]; exact hm)
  rw [← hn] at shift
  have hd : (m - mh) * (m - mh) ≤ δ * δ := by
    have h1 : ab (m - mh) ≤ δ := by
      have : ab (m - mh) = ab (mh - m) := by
        rw [show m - mh = (-1) * (mh - m) by grind, ab_mul]; simp [ab]; grind
      grind
    have h0 := ab_nonneg (m - mh)
    have : (m - mh) * (m - mh) = ab (m - mh) * ab (m - mh) := by
      rw [← ab_mul]; exact (ab_of_nonneg (msq _)).symm
    rw [this]
    have := mul_le_l h1 h0
    have := Rat.mul_le_mul_of_nonneg_right h1 (show 0 ≤ δ by grind)
    grind
  have hshift := msq (m - mh)
  have hnd := mul_le_l hd (show 0 ≤ n by grind)
  have hc : 0 ≤ ((n - 1) * u * (1 + w) + w) + u * (1 + ((n - 1) * u * (1 + w) + w)) := by
    have := nn (nn (show 0 ≤ n - 1 by grind) hu) (show 0 ≤ 1 + w by grind)
    have := nn hu (show 0 ≤ 1 + ((n - 1) * u * (1 + w) + w) by grind)
    grind
  have := mul_le_l (show sq mh xs ≤ sq m xs + n * (δ * δ) by grind) hc
  have : ab (N * Vh - sq m xs) ≤ ab (v * (1 + ρ) - sq mh xs) + n * ((m - mh) * (m - mh)) := by
    rw [hV, shift]
    have := ab_add (v * (1 + ρ) - (sq m xs + n * ((m - mh) * (m - mh))))
      (n * ((m - mh) * (m - mh)))
    have := nn (show 0 ≤ n by grind) hshift
    rw [ab_of_nonneg this] at *
    grind
  grind

/-- The std bound `min(B / sd, sqrt(B))`: from `|a² - b²| ≤ E`, `a, b ≥ 0`. -/
theorem std_of_var {a b E : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : ab (a * a - b * b) ≤ E) :
    ab (a - b) * b ≤ E ∧ ab (a - b) * ab (a - b) ≤ E := by
  have hf : ab (a * a - b * b) = ab (a - b) * (a + b) := by
    rw [show a * a - b * b = (a - b) * (a + b) by grind, ab_mul, ab_of_nonneg (show 0 ≤ a + b by grind)]
  have h0 := ab_nonneg (a - b)
  have : ab (a - b) ≤ a + b := ab_le (by grind) (by grind)
  have := mul_le_l this h0
  have := nn h0 ha
  grind

/-! ## Softmax normalisation -/

/-- Relative error of a quotient: `y b = a`, `y' b' = a'`, `|a' - a| ≤ α a`, `|b' - b| ≤ β b`,
`β < 1`, `a, b > 0`: `|y' - y| (1 - β) ≤ (α + β) y`. -/
theorem quot_rel {a b a' b' y y' α β : Rat} (ha : 0 < a) (hb : 0 < b) (hβ : β < 1)
    (hy : y * b = a) (hy' : y' * b' = a') (h1 : ab (a' - a) ≤ α * a)
    (h2 : ab (b' - b) ≤ β * b) : ab (y' - y) * (1 - β) ≤ (α + β) * y := by
  have hb' : (1 - β) * b ≤ b' := by have := neg_le_ab (b' - b); grind
  have hy0 : 0 < y := by
    by_cases h : 0 < y
    · exact h
    · have := mul_le_l (show y ≤ 0 by grind) (show 0 ≤ b by grind); grind
  -- (y' - y) b' b = a' b - a b' = (a' - a) b - a (b' - b)
  have key : (y' - y) * (b' * b) = (a' - a) * b - a * (b' - b) := by
    rw [show (y' - y) * (b' * b) = (y' * b') * b - (y * b) * b' by grind, hy, hy']; grind
  have k1 : ab ((y' - y) * (b' * b)) ≤ α * a * b + a * (β * b) := by
    rw [key]
    have := ab_sub ((a' - a) * b) (a * (b' - b))
    rw [ab_mul, ab_mul a, ab_of_nonneg (show 0 ≤ b by grind),
      ab_of_nonneg (show 0 ≤ a by grind)] at this
    have := Rat.mul_le_mul_of_nonneg_right h1 (show 0 ≤ b by grind)
    have := mul_le_l h2 (show 0 ≤ a by grind)
    grind
  have hb'0 : 0 ≤ b' := by have := nn (show 0 ≤ 1 - β by grind) (show 0 ≤ b by grind); grind
  rw [ab_mul, ab_of_nonneg (nn hb'0 (by grind))] at k1
  -- divide by b: |y' - y| b' ≤ (α + β) a = (α + β) y b
  have k2 : ab (y' - y) * (1 - β) * (b * b) ≤ (α + β) * y * (b * b) := by
    have := Rat.mul_le_mul_of_nonneg_right hb' (nn (ab_nonneg (y' - y)) (show 0 ≤ b by grind))
    rw [← hy] at k1
    grind
  have hbb : 0 < b * b := Rat.mul_pos hb hb
  by_cases hc : ab (y' - y) * (1 - β) ≤ (α + β) * y
  · exact hc
  · have := Rat.mul_lt_mul_of_pos_left (show (α + β) * y < ab (y' - y) * (1 - β) by grind) hbb
    grind

/-- Softmax `ŷ = fl(ê_i / Ŝ)`: numerator error `η`, the computed exponentials sum to `Ê`
within `θ S` of the exact `S = Σ e_j`, and `Ŝ` sums them in any order (leaves `ê_j ≥ 0`). -/
theorem softmax_bound {u n Sh p P Eh S e eh y yh ρ η θ : Rat} (hu : 0 ≤ u) (hu1 : u ≤ 1)
    (he : 0 < e) (hS : 0 < S)
    (hsum : Ev u 0 n Sh p P Eh Eh) (hEh : ab (Eh - S) ≤ θ * S)
    (hβ : θ + (n - 1) * u * (1 + θ) < 1)
    (hnum : ab (eh - e) ≤ η * e) (hy : y * S = e) (hyh : yh * Sh = eh * (1 + ρ)) (hρ : ab ρ ≤ u) :
    ab (yh - y) * (1 - (θ + (n - 1) * u * (1 + θ))) ≤
      (η + u + η * u + (θ + (n - 1) * u * (1 + θ))) * y := by
  obtain ⟨hn, hE, -⟩ := leaves (Rat.le_refl) hsum
  have es := sum_bound hu hu1 hsum
  -- denominator: |Ŝ - S| ≤ θ S + (n-1) u Ê ≤ (θ + (n-1) u (1 + θ)) S
  have hEb : Eh ≤ (1 + θ) * S := by have := le_ab (Eh - S); grind
  have := mul_le_l hEb (nn (show 0 ≤ n - 1 by grind) hu)
  have hden : ab (Sh - S) ≤ (θ + (n - 1) * u * (1 + θ)) * S := by
    have := ab_add (Sh - Eh) (Eh - S); grind
  -- numerator: |ê (1 + ρ) - e| ≤ (η + u + η u) e
  have hnum' : ab (eh * (1 + ρ) - e) ≤ (η + u + η * u) * e := by
    have := ab_add (eh - e) (eh * ρ)
    have := ab_mul_le (y := eh) hρ
    have hEh' : ab eh ≤ (1 + η) * e := by
      have := ab_add e (eh - e); rw [ab_of_nonneg (show (0:Rat) ≤ e by grind)] at this; grind
    have := mul_le_l hEh' hu
    have : eh * (1 + ρ) - e = (eh - e) + eh * ρ := by grind
    rw [this]; rw [Rat.mul_comm eh ρ] at *; grind
  exact quot_rel he hS hβ hy hyh hnum' hden

end AIRLean.ErrorBounds
