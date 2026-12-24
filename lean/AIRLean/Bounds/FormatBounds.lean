import AIRLean.Bounds.ErrorBounds

/-!
# Overflow conditions, any-length dot products, norms and quantized matmul

Built on the summation-tree model `Ev` of `ErrorBounds.lean` (round to nearest, unit roundoff
`u`, any evaluation order). Each theorem backs one fuzzer tolerance or overflow mask in
`airlean/fuzz/`; `tests/lean/test_lean.py` evaluates the code's bound against the proved expression.

* `ev_mag`, `add_operand_mag`, `fma_operand_mag` — the overflow side condition. Every value a
  tree computes, and the exact operand sum of every rounded addition or fma in it, is at most
  `(1 + (n - 1) u)(1 + w) A` in magnitude. A rounding to nearest of an exact value of magnitude
  at most the largest finite `M` of the accumulator stays finite, so by induction over the
  evaluation (the first rounding to overflow would have finite operands from subtrees that obey
  `Ev`) nothing overflows when that bound is at most `M`. The fuzzer's `loose` masks (rows not
  checked because some order may overflow) use exactly this threshold, with `M` the input
  type's largest finite value (an accumulator is at least as wide).
* `inf_accept` — overflow in the final rounding to the output type needs no mask: if the
  computed `v` is within `B` of the exact `s`, `B < M < |v|`, then `M < |s| + B` and `s` has the
  sign of `v`, which is the comparator's rule for accepting `±inf` (`tolerance._ratios`).
* `dot_any` — a dot product of any length `K` rounded to the output type is within
  `((K + 2) uo + (K - 1) uo²) Σ|a_k b_k|`; `dot_python` needed `(K - 1) u ≤ 1`.
* `sqrt_rel`, `norm2_bound`, `rel_step` — the 2-norm `sqrt(Σ x²)`: if the computed sum of
  squares is within `c` (relative) of the exact one, its square root is within `c / (2 - c)`
  (`c ≤ 1`) or `c` (any `c`); `rel_step` chains further relative roundings.
* `tree_abs`, `affine_chunk` — affine quantized matmul `Σ_k x_k (s q_k + b)`, computed either by
  dequantizing first or in MLX's factored form `s Σ x q + b Σ x` per chunk of a group: each chunk
  is within `γ_m A'` of exact, `A' = Σ |x| (|s| |q| + |b|)`, and a tree over the chunks adds
  `(C - 1) u (A' + E)`. The bound scales with `A'`, not with `Σ |x| |s q + b|`.
-/

namespace AIRLean.FormatBounds
open AIRLean.ErrorBounds

/-! ## Overflow -/

/-- Every value a tree computes: `|v| ≤ (1 + (n - 1) u) P`. -/
theorem ev_mag {u w n v p P s A : Rat} (hu : 0 ≤ u) (hu1 : u ≤ 1) (hw : 0 ≤ w)
    (h : Ev u w n v p P s A) : ab v ≤ (1 + (n - 1) * u) * P := by
  have t := tree_bound hu hu1 hw h
  obtain ⟨-, -, -, hp, -⟩ := leaves hw h
  have := ab_add p (v - p)
  grind

/-- `|v| ≤ (1 + (n - 1) u)(1 + w) A`. -/
theorem ev_mag_A {u w n v p P s A : Rat} (hu : 0 ≤ u) (hu1 : u ≤ 1) (hw : 0 ≤ w)
    (h : Ev u w n v p P s A) : ab v ≤ (1 + (n - 1) * u) * (1 + w) * A := by
  have := ev_mag hu hu1 hw h
  obtain ⟨hn, -, -, -, -, hP⟩ := leaves hw h
  have := mul_le_l hP (show 0 ≤ 1 + (n - 1) * u by have := nn (show 0 ≤ n - 1 by grind) hu; grind)
  grind

/-- Monotonicity of the threshold in the leaf count and the absolute sum. -/
theorem thr_mono {u w n n' A A' : Rat} (hu : 0 ≤ u) (hw : 0 ≤ w) (hn : 1 ≤ n) (hnn : n ≤ n')
    (hA : 0 ≤ A) (hAA : A ≤ A') :
    (1 + (n - 1) * u) * (1 + w) * A ≤ (1 + (n' - 1) * u) * (1 + w) * A' := by
  have h1 := mul_le_l (show n - 1 ≤ n' - 1 by grind) hu
  have k : 0 ≤ (1 + (n - 1) * u) * (1 + w) :=
    nn (by have := nn (show 0 ≤ n - 1 by grind) hu; grind) (by grind)
  have := mul_le_l hAA k
  have := Rat.mul_le_mul_of_nonneg_right (Rat.mul_le_mul_of_nonneg_right
    (show 1 + (n - 1) * u ≤ 1 + (n' - 1) * u by grind) (show 0 ≤ 1 + w by grind)) (show 0 ≤ A' by grind)
  grind

/-- The exact operand sum of a rounded addition of two subtrees. -/
theorem add_operand_mag {u w n₁ n₂ a b p₁ p₂ P₁ P₂ s₁ s₂ A₁ A₂ : Rat} (hu : 0 ≤ u) (hu1 : u ≤ 1)
    (hw : 0 ≤ w) (h₁ : Ev u w n₁ a p₁ P₁ s₁ A₁) (h₂ : Ev u w n₂ b p₂ P₂ s₂ A₂) :
    ab (a + b) ≤ (1 + (n₁ + n₂ - 1) * u) * (1 + w) * (A₁ + A₂) := by
  have e₁ := ev_mag_A hu hu1 hw h₁
  have e₂ := ev_mag_A hu hu1 hw h₂
  obtain ⟨hn₁, hA₁, -⟩ := leaves hw h₁
  obtain ⟨hn₂, hA₂, -⟩ := leaves hw h₂
  have m₁ := thr_mono (n' := n₁ + n₂) (A' := A₁) hu hw hn₁ (by grind) hA₁ (Rat.le_refl)
  have m₂ := thr_mono (n' := n₁ + n₂) (A' := A₂) hu hw hn₂ (by grind) hA₂ (Rat.le_refl)
  have := ab_add a b
  have : (1 + (n₁ + n₂ - 1) * u) * (1 + w) * (A₁ + A₂) =
      (1 + (n₁ + n₂ - 1) * u) * (1 + w) * A₁ + (1 + (n₁ + n₂ - 1) * u) * (1 + w) * A₂ := by
    rw [Rat.mul_add]
  grind

/-- The exact operand sum `a + y` of `fma(x, y', a)`, `y = x y'`. -/
theorem fma_operand_mag {u w n a p P s A y : Rat} (hu : 0 ≤ u) (hu1 : u ≤ 1) (hw : 0 ≤ w)
    (h : Ev u w n a p P s A) : ab (a + y) ≤ (1 + n * u) * (1 + w) * (A + ab y) := by
  have e := ev_mag_A hu hu1 hw h
  obtain ⟨hn, hA, -⟩ := leaves hw h
  have m := thr_mono (n' := n + 1) (A' := A) hu hw hn (by grind) hA (Rat.le_refl)
  have := ab_add a y
  have hy := ab_nonneg y
  have k : ab y ≤ (1 + n * u) * (1 + w) * ab y := by
    have := nn (nn (show 0 ≤ n by grind) hu) hy
    have := nn (nn (nn (show 0 ≤ n by grind) hu) hw) hy
    have := nn hw hy
    have : (1 + n * u) * (1 + w) * ab y = ab y + n * u * ab y + w * ab y + n * u * w * ab y := by
      grind
    grind
  have : (1 + n * u) * (1 + w) * (A + ab y) =
      (1 + n * u) * (1 + w) * A + (1 + n * u) * (1 + w) * ab y := by rw [Rat.mul_add]
  have : (1 + (n + 1 - 1) * u) = 1 + n * u := by grind
  grind

/-- The comparator accepts `±inf` when `|ref| + B ≥ M`: an overflow of the final rounding
(`|v| > M`) with `|v - s| ≤ B < M` passes, with the sign of `s`. -/
theorem inf_accept {v s B M : Rat} (h : ab (v - s) ≤ B) (hB : B < M) (hv : M < ab v) :
    M < ab s + B ∧ (0 < v → 0 < s) ∧ (v < 0 → s < 0) := by
  have := ab_add s (v - s)
  have := le_ab (v - s); have := neg_le_ab (v - s)
  have hM : 0 < M := by have := ab_nonneg (v - s); grind
  refine ⟨by grind, fun hv0 => ?_, fun hv0 => ?_⟩
  · rw [ab_of_nonneg (by grind)] at hv; grind
  · have : ab v = -v := by unfold ab; grind
    grind

/-! ## Dot products of any length -/

/-- `ops_linalg.mm_bound`: a dot product of any length `K`, rounded to the output type, is
within `((K + 2) uo + (K - 1) uo²) Σ|a_k b_k|` (accumulator the output type, or one more bit). -/
theorem dot_any {u uo n v p P s A r ρ : Rat} (hu : 0 ≤ u) (huo : u ≤ uo) (huo1 : uo ≤ 1)
    (h : Ev u u n v p P s A) (hr : r = v + ρ) (hρ : ab ρ ≤ uo * ab v)
    (hcase : ρ = 0 ∨ 2 * u ≤ uo) :
    ab (r - s) ≤ ((n + 2) * uo + (n - 1) * uo * uo) * A := by
  have e := dot_bound hu (by grind) h
  obtain ⟨hn, hA, hs, -⟩ := leaves hu h
  have k1 := nn (nn (show 0 ≤ n - 1 by grind) hA) (show 0 ≤ uo by grind)
  have k2 := nn (show 0 ≤ n by grind) hA
  rcases hcase with h0 | h2
  · subst h0; have : r = v := by grind
    subst this
    -- n u + (n-1) u² ≤ n uo + (n-1) uo²
    have a1 := mul_le_l huo k2
    have a2 := mul_le_l (Rat.mul_le_mul_of_nonneg_right huo hu) (nn (show 0 ≤ n - 1 by grind) hA)
    have a3 := mul_le_l huo (nn (nn (show 0 ≤ n - 1 by grind) hA) (show 0 ≤ uo by grind))
    have := nn (show (0:Rat) ≤ 2 by grind) (nn (show 0 ≤ uo by grind) hA)
    have : ((n + 2) * uo + (n - 1) * uo * uo) * A =
        n * A * uo + 2 * (uo * A) + (n - 1) * A * uo * uo := by grind
    have : (n * u + (n - 1) * u * u) * A = n * A * u + (n - 1) * A * (u * u) := by grind
    have : (n - 1) * A * (u * u) ≤ (n - 1) * A * (uo * u) := by
      have := mul_le_l (Rat.mul_le_mul_of_nonneg_right huo hu) (nn (show 0 ≤ n - 1 by grind) hA)
      grind
    have : (n - 1) * A * (uo * u) ≤ (n - 1) * A * uo * uo := by
      have := mul_le_l huo (nn (nn (show 0 ≤ n - 1 by grind) hA) (show 0 ≤ uo by grind))
      grind
    grind
  · have := round_out e hs (by grind) hr hρ
    -- with 2u ≤ uo: E ≤ (n uo/2 + (n-1) uo²/4) A, E (1 + uo) + uo A fits
    have b1 := mul_le_l h2 k2
    have b2 : 4 * ((n - 1) * u * u * A) ≤ (n - 1) * uo * uo * A := by
      have := mul_le_l h2 (nn (nn (show 0 ≤ n - 1 by grind) hA) hu)
      have := mul_le_l h2 (nn (nn (show 0 ≤ n - 1 by grind) hA) (show 0 ≤ uo by grind))
      grind
    have c1 := mul_le_l huo1 (nn (nn (show 0 ≤ n by grind) hA) (show 0 ≤ uo by grind))
    have c2 := mul_le_l huo1 (nn (nn (nn (show 0 ≤ n - 1 by grind) hA) (show 0 ≤ uo by grind))
      (show 0 ≤ uo by grind))
    have := nn (show (0:Rat) ≤ uo by grind) hA
    have d1 := mul_le_l b1 (show 0 ≤ uo by grind)
    have d2 := mul_le_l b2 (show 0 ≤ uo by grind)
    have := nn (nn (nn (show 0 ≤ n - 1 by grind) hA) (show 0 ≤ uo by grind)) (show 0 ≤ uo by grind)
    grind

/-! ## 2-norm -/

/-- Cancel a positive factor: `x b ≤ y b`, `0 < b` gives `x ≤ y`. -/
theorem cancel_pos {x y b : Rat} (hb : 0 < b) (h : x * b ≤ y * b) : x ≤ y := by
  by_cases hc : x ≤ y
  · exact hc
  · have := Rat.mul_lt_mul_of_pos_right (show y < x by grind) hb; grind

/-- Square roots: `a, b ≥ 0`, `|a² - b²| ≤ c b²` give `|a - b| ≤ c b`, and
`|a - b| (2 - c) ≤ c b` when `c ≤ 1`. -/
theorem sqrt_rel {a b c : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : ab (a * a - b * b) ≤ c * (b * b)) :
    ab (a - b) ≤ c * b ∧ (c ≤ 1 → ab (a - b) * (2 - c) ≤ c * b) := by
  have hf : ab (a * a - b * b) = ab (a - b) * (a + b) := by
    rw [show a * a - b * b = (a - b) * (a + b) by grind, ab_mul,
      ab_of_nonneg (show 0 ≤ a + b by grind)]
  have h0 := ab_nonneg (a - b)
  by_cases hb0 : b = 0
  · subst hb0
    have e : ab (a - 0) = a := by rw [show a - 0 = a by grind]; exact ab_of_nonneg ha
    have : a * a ≤ 0 := by rw [hf, e] at h; grind
    have : a = 0 := by
      by_cases hp : 0 < a
      · have := Rat.mul_pos hp hp; grind
      · grind
    subst this
    rw [e]; refine ⟨by grind, fun _ => by grind⟩
  have hbp : 0 < b := by grind
  -- |a - b| b ≤ |a - b| (a + b) ≤ c b b
  have w1 : ab (a - b) * b ≤ c * b * b := by
    have := mul_le_l (show b ≤ a + b by grind) h0; grind
  have weak : ab (a - b) ≤ c * b := cancel_pos hbp w1
  refine ⟨weak, fun hc1 => ?_⟩
  -- a + b ≥ (2 - c) b
  have hs : (2 - c) * b ≤ a + b := by
    by_cases hab : b ≤ a
    · have := mul_le_l (show 0 ≤ c by grind) (show 0 ≤ b by grind); grind
    · have : ab (a - b) = b - a := by unfold ab; grind
      grind
  have := mul_le_l hs h0
  exact cancel_pos hbp (by grind)

/-- The 2-norm: the computed sum of squares `v` (a tree over the rounded squares, relative
error `w`, `T = Σ x²`), `a = sqrt v`, `b = sqrt T`. With `c = (n - 1) u (1 + w) + w`:
`|a - b| ≤ c b`, and `|a - b| (2 - c) ≤ c b` when `c ≤ 1`. -/
theorem norm2_bound {u w n v p P T a b : Rat} (hu : 0 ≤ u) (hu1 : u ≤ 1) (hw : 0 ≤ w)
    (h : Ev u w n v p P T T) (ha : 0 ≤ a) (hb : 0 ≤ b) (hav : a * a = v) (hbT : b * b = T) :
    ab (a - b) ≤ ((n - 1) * u * (1 + w) + w) * b ∧
    (((n - 1) * u * (1 + w) + w) ≤ 1 →
      ab (a - b) * (2 - ((n - 1) * u * (1 + w) + w)) ≤ ((n - 1) * u * (1 + w) + w) * b) := by
  have e := total hu hu1 hw h
  obtain ⟨hn, -⟩ := leaves hw h
  have hc : 0 ≤ (n - 1) * u * (1 + w) + w := by
    have := nn (nn (show 0 ≤ n - 1 by grind) hu) (show 0 ≤ 1 + w by grind); grind
  rw [← hav, ← hbT] at e
  exact sqrt_rel ha hb hc e

/-- One more relative rounding `y = x' (1 + ρ)`, `|ρ| ≤ e`, after `|x' - x| ≤ t x`. -/
theorem rel_step {x x' y t e ρ : Rat} (hx : 0 ≤ x) (h : ab (x' - x) ≤ t * x)
    (hρ : ab ρ ≤ e) (hy : y = x' * (1 + ρ)) : ab (y - x) ≤ (t + e + t * e) * x := by
  have hx' : ab x' ≤ (1 + t) * x := by
    have := ab_add x (x' - x); rw [ab_of_nonneg hx] at this; grind
  have k := ab_mul_le (y := x') hρ
  have := mul_le_l hx' (show 0 ≤ e by have := ab_nonneg ρ; grind)
  have := ab_add (x' - x) (ρ * x')
  subst hy
  have : x' * (1 + ρ) - x = (x' - x) + ρ * x' := by grind
  rw [this]; grind

/-! ## Affine quantized matmul -/

/-- A tree over computed leaves (chunk partials) whose exact sum `p` is within `E` of the
target `s`, with `P ≤ Q`: `|v - s| ≤ (n - 1) u Q + E`. -/
theorem tree_abs {u w n v p P s0 A0 s E Q : Rat} (hu : 0 ≤ u) (hu1 : u ≤ 1) (hw : 0 ≤ w)
    (h : Ev u w n v p P s0 A0) (hE : ab (p - s) ≤ E) (hQ : P ≤ Q) :
    ab (v - s) ≤ (n - 1) * u * Q + E := by
  have t := tree_bound hu hu1 hw h
  obtain ⟨hn, -⟩ := leaves hw h
  have := mul_le_l hQ (nn (show 0 ≤ n - 1 by grind) hu)
  have := ab_add (v - p) (p - s)
  grind

/-- One chunk of `m` weights of a group (scale `sc`, bias `bi`): `va` sums the rounded products
`x q` (exact `sa`, `Aa = Σ |x q|`), `vs` sums `x` (exact `ss`, `As = Σ |x|`), and the partial is
`(sc va (1 + ρ₁) + bi vs (1 + ρ₂)) (1 + ρ₃)` (an fma or an exact step has `ρ = 0`). The
dequantize-then-multiply form `x · fl(fl(sc q) + bi)` is the case `m = 1`. With
`g = (m u + (m - 1) u²)(1 + u) + u`, the partial is within `(g (1 + u) + u) A'` of
`sc sa + bi ss`, `A' = |sc| Aa + |bi| As`. -/
theorem affine_chunk {u m va pa Pa sa Aa vs ps Ps ss As sc bi ρ₁ ρ₂ ρ₃ : Rat}
    (hu : 0 ≤ u) (hu1 : u ≤ 1)
    (ha : Ev u u m va pa Pa sa Aa) (hs : Ev u 0 m vs ps Ps ss As)
    (h₁ : ab ρ₁ ≤ u) (h₂ : ab ρ₂ ≤ u) (h₃ : ab ρ₃ ≤ u) :
    ab ((sc * va * (1 + ρ₁) + bi * vs * (1 + ρ₂)) * (1 + ρ₃) - (sc * sa + bi * ss)) ≤
      (((m * u + (m - 1) * u * u) * (1 + u) + u) * (1 + u) + u) *
        (ab sc * Aa + ab bi * As) := by
  have ea := dot_bound hu hu1 ha
  have es := sum_bound hu hu1 hs
  obtain ⟨hm, hAa, hsa, -⟩ := leaves hu ha
  obtain ⟨-, hAs, hss, -⟩ := leaves (Rat.le_refl) hs
  have hsc := ab_nonneg sc
  have hbi := ab_nonneg bi
  -- g bounds both sums' errors after one rounding each
  have hg0 : 0 ≤ m * u + (m - 1) * u * u := by
    have := nn (show 0 ≤ m by grind) hu
    have := nn (nn (show 0 ≤ m - 1 by grind) hu) hu; grind
  have r1 := round_out ea hsa hu (r := va * (1 + ρ₁)) (ρ := va * ρ₁) (by grind)
    (by rw [Rat.mul_comm va ρ₁]; exact ab_mul_le h₁)
  have r2 := round_out es hss hu (r := vs * (1 + ρ₂)) (ρ := vs * ρ₂) (by grind)
    (by rw [Rat.mul_comm vs ρ₂]; exact ab_mul_le h₂)
  -- the s-sum term: |va (1 + ρ₁) - sa| ≤ g Aa
  have g1 : ab (va * (1 + ρ₁) - sa) ≤ ((m * u + (m - 1) * u * u) * (1 + u) + u) * Aa := by
    have : (m * u + (m - 1) * u * u) * Aa + u * (Aa + (m * u + (m - 1) * u * u) * Aa) =
        ((m * u + (m - 1) * u * u) * (1 + u) + u) * Aa := by grind
    grind
  have g2 : ab (vs * (1 + ρ₂) - ss) ≤ ((m * u + (m - 1) * u * u) * (1 + u) + u) * As := by
    have k : (m - 1) * u * As ≤ (m * u + (m - 1) * u * u) * As := by
      have := nn (nn (nn (show 0 ≤ m - 1 by grind) hu) hu) hAs
      have := nn hu hAs
      have : (m * u + (m - 1) * u * u) * As = (m - 1) * u * As + u * As + (m - 1) * u * u * As := by
        grind
      grind
    have := mul_le_l k hu
    have : (m * u + (m - 1) * u * u) * As + u * (As + (m * u + (m - 1) * u * u) * As) =
        ((m * u + (m - 1) * u * u) * (1 + u) + u) * As := by grind
    grind
  -- combine: X = sc va (1+ρ₁) + bi vs (1+ρ₂), X* = sc sa + bi ss
  have hX : ab (sc * va * (1 + ρ₁) + bi * vs * (1 + ρ₂) - (sc * sa + bi * ss)) ≤
      ((m * u + (m - 1) * u * u) * (1 + u) + u) * (ab sc * Aa + ab bi * As) := by
    have e1 : sc * va * (1 + ρ₁) + bi * vs * (1 + ρ₂) - (sc * sa + bi * ss) =
        sc * (va * (1 + ρ₁) - sa) + bi * (vs * (1 + ρ₂) - ss) := by grind
    rw [e1]
    have := ab_add (sc * (va * (1 + ρ₁) - sa)) (bi * (vs * (1 + ρ₂) - ss))
    rw [ab_mul, ab_mul] at this
    have := mul_le_l g1 hsc
    have := mul_le_l g2 hbi
    grind
  have hX0 : ab (sc * sa + bi * ss) ≤ ab sc * Aa + ab bi * As := by
    have := ab_add (sc * sa) (bi * ss)
    rw [ab_mul, ab_mul] at this
    have := mul_le_l hsa hsc
    have := mul_le_l hss hbi
    grind
  have hA' : 0 ≤ ab sc * Aa + ab bi * As := by
    have := nn hsc hAs; have := nn hbi hAs; have := nn hsc hAa; have := nn hbi hAa; grind
  have := round_out hX hX0 hu (r := (sc * va * (1 + ρ₁) + bi * vs * (1 + ρ₂)) * (1 + ρ₃))
    (ρ := (sc * va * (1 + ρ₁) + bi * vs * (1 + ρ₂)) * ρ₃) (by grind)
    (by rw [Rat.mul_comm _ ρ₃]; exact ab_mul_le h₃)
  have : ((m * u + (m - 1) * u * u) * (1 + u) + u) * (ab sc * Aa + ab bi * As) +
      u * (ab sc * Aa + ab bi * As +
        ((m * u + (m - 1) * u * u) * (1 + u) + u) * (ab sc * Aa + ab bi * As)) =
      (((m * u + (m - 1) * u * u) * (1 + u) + u) * (1 + u) + u) * (ab sc * Aa + ab bi * As) := by
    grind
  grind

/-! ## Block-aligned truncating MMA / dot-product accumulators (FTZ-safe) -/

/-- FTZ-safe error bound for a length-`K` dot product evaluated by a block-aligned truncating
accumulator of block width `b` (unit roundoff `u`, truncation unit `2u`, FTZ underflow slack `tau`,
absolute product sum `S_hat = Σ |a_k b_k|`):
`((K + 2 * ceil(K / b)) * 2 * u) * S_hat + K * tau`. -/
def truncBlockDotB (K b : Nat) (u tau S_hat : Rat) : Rat :=
  ((K : Rat) + 2 * (((K + b - 1) / b : Nat) : Rat)) * (2 * u) * S_hat + (K : Rat) * tau

/-- One block of `m` terms aligned to a shared exponent bound `M` (at most the block's absolute
sum), where each product suffers truncation error at most `2 * u * M` plus FTZ slack `tau`. -/
inductive TruncBlockTerms (u tau M : Rat) : Nat → Rat → Rat → Rat → Prop
  | zero : TruncBlockTerms u tau M 0 0 0 0
  | snoc {m : Nat} {v s A : Rat} (y δ : Rat) :
      TruncBlockTerms u tau M m v s A →
      ab y ≤ M →
      ab δ ≤ 2 * u * M + tau →
      TruncBlockTerms u tau M (m + 1) (v + y + δ) (s + y) (A + ab y)

/-- Summary invariant of one block of `m` terms in a block-aligned truncating accumulator:
`0 ≤ A`, `|s| ≤ A`, and `|v - s| ≤ m * (2 * u) * A + m * tau`. -/
structure TruncBlock (u tau : Rat) (m : Nat) (v s A : Rat) : Prop where
  hA : 0 ≤ A
  hs : ab s ≤ A
  herr : ab (v - s) ≤ (m : Rat) * (2 * u) * A + (m : Rat) * tau

private theorem truncBlockTerms_inv {u tau M : Rat} {m : Nat} {v s A : Rat}
    (h : TruncBlockTerms u tau M m v s A) :
    0 ≤ A ∧ ab s ≤ A ∧ ab (v - s) ≤ (m : Rat) * (2 * u * M + tau) := by
  induction h with
  | zero =>
    refine ⟨Rat.le_refl, by simp [ab], ?_⟩
    have : (0 : Rat) - 0 = 0 := by grind
    rw [this]; simp [ab]
  | @snoc m v s A y δ _ _ hδ ih =>
    obtain ⟨hA, hs, herr⟩ := ih
    have hy := ab_nonneg y
    have hadd := ab_add s y
    have htri : ab (v + y + δ - (s + y)) ≤ ab (v - s) + ab δ := by
      have h1 := ab_add (v - s) δ
      have h2 : v + y + δ - (s + y) = (v - s) + δ := by grind
      rw [h2]; exact h1
    refine ⟨by grind, by grind, ?_⟩
    have hcast : (((m + 1 : Nat) : Rat)) = (m : Rat) + 1 := by grind
    rw [hcast]
    have hexp : ((m : Rat) + 1) * (2 * u * M + tau) = (m : Rat) * (2 * u * M + tau) + (2 * u * M + tau) := by
      grind
    grind

/-- Any block of `m` terms aligned to `M ≤ A` (e.g. `M = max |y_k| ≤ Σ |y_k| = A`) satisfies
`TruncBlock`. -/
theorem truncBlock_of_terms {u tau M : Rat} {m : Nat} {v s A : Rat}
    (hu : 0 ≤ u) (hMA : M ≤ A) (h : TruncBlockTerms u tau M m v s A) :
    TruncBlock u tau m v s A := by
  obtain ⟨hA, hs, herr⟩ := truncBlockTerms_inv h
  have hm : (0 : Rat) ≤ (m : Rat) := by exact_mod_cast Nat.zero_le m
  have h1 : (m : Rat) * (2 * u * M + tau) = (m : Rat) * (2 * u) * M + (m : Rat) * tau := by grind
  have h2 : (m : Rat) * (2 * u) * M ≤ (m : Rat) * (2 * u) * A :=
    mul_le_l hMA (nn hm (by grind))
  exact ⟨hA, hs, by grind⟩

/-- Accumulation of `C` blocks covering `K` terms: each block contributes a `TruncBlock` partial
sum plus at most two `2u`-truncations (`1` block normalization + `1` inter-block truncating add)
against the cumulative absolute sum `A + Ab`. -/
inductive TruncBlockChain (u tau : Rat) : Nat → Nat → Rat → Rat → Rat → Prop
  | empty : TruncBlockChain u tau 0 0 0 0 0
  | cons {C K m : Nat} {v s A vb sb Ab δ : Rat} :
      TruncBlockChain u tau C K v s A →
      TruncBlock u tau m vb sb Ab →
      ab δ ≤ 2 * (2 * u) * (A + Ab) →
      TruncBlockChain u tau (C + 1) (K + m) (v + vb + δ) (s + sb) (A + Ab)

/-- Error bound over `C` blocks and `K` terms in a block-aligned truncating accumulator:
`|v - s| ≤ (K + 2 * C) * (2 * u) * A + K * tau`. -/
theorem truncBlockChain_bound {u tau : Rat} {C K : Nat} {v s A : Rat}
    (hu : 0 ≤ u) (h : TruncBlockChain u tau C K v s A) :
    0 ≤ A ∧ ab s ≤ A ∧ ab (v - s) ≤ ((K : Rat) + 2 * (C : Rat)) * (2 * u) * A + (K : Rat) * tau := by
  induction h with
  | empty =>
    refine ⟨Rat.le_refl, by simp [ab], ?_⟩
    have : (0 : Rat) - 0 = 0 := by grind
    rw [this]; simp [ab]; grind
  | @cons C K m v s A vb sb Ab δ _ hb hδ ih =>
    obtain ⟨hA, hs, herr⟩ := ih
    obtain ⟨hAb, hsb, herrb⟩ := hb
    have hK0 : (0 : Rat) ≤ (K : Rat) := by exact_mod_cast Nat.zero_le K
    have hC0 : (0 : Rat) ≤ (C : Rat) := by exact_mod_cast Nat.zero_le C
    have hm0 : (0 : Rat) ≤ (m : Rat) := by exact_mod_cast Nat.zero_le m
    have h2u : (0 : Rat) ≤ 2 * u := by grind
    have htri : ab (v + vb + δ - (s + sb)) ≤ ab (v - s) + ab (vb - sb) + ab δ := by
      have h1 := ab_add (v - s) (vb - sb)
      have h2 := ab_add ((v - s) + (vb - sb)) δ
      have h3 : v + vb + δ - (s + sb) = ((v - s) + (vb - sb)) + δ := by grind
      rw [h3]; grind
    have hAterm : ((K : Rat) + 2 * (C : Rat)) * (2 * u) * A ≤
        ((K : Rat) + (m : Rat) + 2 * (C : Rat)) * (2 * u) * A := by
      have := nn (nn hm0 h2u) hA
      have : ((K : Rat) + (m : Rat) + 2 * (C : Rat)) * (2 * u) * A =
          ((K : Rat) + 2 * (C : Rat)) * (2 * u) * A + (m : Rat) * (2 * u) * A := by grind
      grind
    have hAbterm : (m : Rat) * (2 * u) * Ab ≤
        ((K : Rat) + (m : Rat) + 2 * (C : Rat)) * (2 * u) * Ab := by
      have := nn (nn (show 0 ≤ (K : Rat) + 2 * (C : Rat) by grind) h2u) hAb
      have : ((K : Rat) + (m : Rat) + 2 * (C : Rat)) * (2 * u) * Ab =
          (m : Rat) * (2 * u) * Ab + ((K : Rat) + 2 * (C : Rat)) * (2 * u) * Ab := by grind
      grind
    have hcastC : (((C + 1 : Nat) : Rat)) = (C : Rat) + 1 := by grind
    have hcastK : (((K + m : Nat) : Rat)) = (K : Rat) + (m : Rat) := by grind
    have hsadd := ab_add s sb
    refine ⟨by grind, by grind, ?_⟩
    rw [hcastC, hcastK]
    have halg : ((K : Rat) + (m : Rat) + 2 * ((C : Rat) + 1)) * (2 * u) * (A + Ab) +
          ((K : Rat) + (m : Rat)) * tau =
        ((K : Rat) + (m : Rat) + 2 * (C : Rat)) * (2 * u) * A +
          ((K : Rat) + (m : Rat) + 2 * (C : Rat)) * (2 * u) * Ab +
          2 * (2 * u) * (A + Ab) + (K : Rat) * tau + (m : Rat) * tau := by grind
    grind

/-- **Soundness of `truncBlockDotB`**: any length-`K` block-aligned truncating accumulation over
at most `ceil(K / b) = (K + b - 1) / b` blocks satisfies `|v - s| ≤ truncBlockDotB K b u tau S_hat`. -/
theorem truncBlockDotB_sound {u tau v s S_hat : Rat} {C K b : Nat}
    (hu : 0 ≤ u) (hC : C ≤ (K + b - 1) / b) (h : TruncBlockChain u tau C K v s S_hat) :
    ab (v - s) ≤ truncBlockDotB K b u tau S_hat := by
  obtain ⟨hS, -, herr⟩ := truncBlockChain_bound hu h
  have hCr : (C : Rat) ≤ (((K + b - 1) / b : Nat) : Rat) := by exact_mod_cast hC
  have hcoef : ((K : Rat) + 2 * (C : Rat)) * (2 * u) ≤
      ((K : Rat) + 2 * (((K + b - 1) / b : Nat) : Rat)) * (2 * u) := by
    have := mul_le_l (show (K : Rat) + 2 * (C : Rat) ≤ (K : Rat) + 2 * (((K + b - 1) / b : Nat) : Rat) by grind)
      (show (0 : Rat) ≤ 2 * u by grind)
    grind
  have hmul := Rat.mul_le_mul_of_nonneg_right hcoef hS
  unfold truncBlockDotB
  grind

/-- `truncBlockDotB` is non-negative for non-negative `u`, `tau`, and `S_hat`. -/
theorem truncBlockDotB_nonneg {K b : Nat} {u tau S_hat : Rat}
    (hu : 0 ≤ u) (htau : 0 ≤ tau) (hS : 0 ≤ S_hat) :
    0 ≤ truncBlockDotB K b u tau S_hat := by
  unfold truncBlockDotB
  have hK0 : (0 : Rat) ≤ (K : Rat) := by exact_mod_cast Nat.zero_le K
  have hC0 : (0 : Rat) ≤ (((K + b - 1) / b : Nat) : Rat) := by exact_mod_cast Nat.zero_le ((K + b - 1) / b)
  have h1 := nn (nn (show (0 : Rat) ≤ (K : Rat) + 2 * (((K + b - 1) / b : Nat) : Rat) by grind)
    (show (0 : Rat) ≤ 2 * u by grind)) hS
  have h2 := nn hK0 htau
  grind

end AIRLean.FormatBounds
