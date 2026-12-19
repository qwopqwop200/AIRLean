import AIRLean.Bounds.FormatBounds

/-!
# Rescaled exponential sums, inverse square roots and addmm

Built on the summation-tree model `Ev` of `ErrorBounds.lean`. Each theorem backs a fuzzer
tolerance in `airlean/fuzz/`; `tests/lean/test_lean.py` evaluates the code's bound against the
proved expression.

* `ev_scale` — the rounding conditions are homogeneous: multiplying every value of a tree by
  `c ≥ 0` gives a tree.
* `Rs`, `rs_sound`, `rescaled_bound` — softmax and logsumexp as MLX's looped kernels compute
  them: a running maximum, and the partial sum multiplied by `exp(m_old - m_new)` whenever the
  maximum grows (per thread, then per SIMD group, then per threadgroup). Written in the frame of
  the final maximum, a rescaling multiplies a subtree by a factor `c` with `|c - 1| ≤ r` (the
  error of the computed exponential, of its argument and of the multiplication), a leaf is a
  computed exponential within `g - e` of the exact `e`, and a zero subtree (padding lanes,
  `exp(-inf) = 0`) has no leaves. Then the computed sum is within `(n - 1) u G + (G - S)` of the
  exact `S`, where `G` multiplies each leaf's `g` by `1 + r` of every rescaling above it.
* `rescaled_range`, `add_ge` — without a relative bound (`(n - 1) u ≥ 1`), the computed sum still
  lies in `[t, (1 + (n - 1) u) G]` for any term `t` whose rescalings are `≥ 1`.
* `softmax_rescaled` — the output `ŷ = ê_i / Ŝ` (a reciprocal and products, folded into the
  numerator's `α`) is within `(α + β) y / (1 - β)`, `β S` the bound of `rescaled_bound`.
* `rsqrt_rel` — if `|q̂ - q| ≤ g q`, `g < 1`, then `|1/sqrt q̂ - 1/sqrt q| (2 - 2g) ≤ g / sqrt q`
  (RMS and layer norm).
* `mul_err` — `|a' b' - a b| ≤ |a' - a| |b'| + |a| |b' - b|`.
* `addmm_bound` — `α (A B) + β C` from a dot product within `E` of exact: products and the scalars'
  roundings (relative `k` each side), the sum's rounding and the output rounding.
-/

namespace AIRLean.KernelBounds
open AIRLean.ErrorBounds AIRLean.FormatBounds

/-! ## Scaling a tree -/

theorem ab_cmul {c : Rat} (hc : 0 ≤ c) (x : Rat) : ab (c * x) = c * ab x := by
  rw [ab_mul, ab_of_nonneg hc]

/-- Multiplying every value of a summation tree by `c ≥ 0` gives a summation tree. -/
theorem ev_scale {u w n v p P s A c : Rat} (hc : 0 ≤ c) (h : Ev u w n v p P s A) :
    Ev u w n (c * v) (c * p) (c * P) (c * s) (c * A) := by
  induction h with
  | leaf x y hxy =>
    have := Ev.leaf (u := u) (w := w) (c * x) (c * y) (by
      rw [show c * x - c * y = c * (x - y) by grind, ab_cmul hc, ab_cmul hc]
      have := mul_le_l hxy hc; grind)
    rw [ab_cmul hc, ab_cmul hc] at this; exact this
  | @add n₁ n₂ a b p₁ p₂ P₁ P₂ s₁ s₂ A₁ A₂ δ _ _ hδu hδa hδb ih₁ ih₂ =>
    have := Ev.add (c * δ) ih₁ ih₂
      (by rw [show c * a + c * b = c * (a + b) by grind, ab_cmul hc, ab_cmul hc]
          have := mul_le_l hδu hc; grind)
      (by rw [ab_cmul hc, ab_cmul hc]; exact mul_le_l hδa hc)
      (by rw [ab_cmul hc, ab_cmul hc]; exact mul_le_l hδb hc)
    simp only [Rat.mul_add]; exact this
  | @fma n a p P s A y δ _ hδu hδy ih =>
    have := Ev.fma (c * y) (c * δ) ih
      (by rw [show c * a + c * y = c * (a + y) by grind, ab_cmul hc, ab_cmul hc]
          have := mul_le_l hδu hc; grind)
      (by rw [ab_cmul hc, ab_cmul hc]; exact mul_le_l hδy hc)
    rw [ab_cmul hc] at this
    simp only [Rat.mul_add]; exact this

/-! ## Rescaled sums of exponentials -/

/-- `Rs u n v X S G`: a sum of `n` nonnegative computed terms with rounded additions and
rescalings, in the frame of the final maximum. `v` is the computed value, `X` the sum of the
effective leaves (each leaf times the factors of the rescalings above it), `S` the exact sum and
`G` a bound with `|X - S| ≤ G - S`. -/
inductive Rs (u : Rat) : Rat → Rat → Rat → Rat → Rat → Prop
  /-- No terms (a padding lane: `exp(-inf) = 0`, and `0 · c = 0`). -/
  | zero : Rs u 0 0 0 0 0
  /-- A computed exponential `x ≥ 0` of the exact `e ≥ 0`, `|x - e| ≤ g - e`. -/
  | leaf (x e g : Rat) : 0 ≤ x → 0 ≤ e → ab (x - e) ≤ g - e → Rs u 1 x x e g
  /-- A rounded addition. -/
  | add {n₁ n₂ a b X₁ X₂ S₁ S₂ G₁ G₂ : Rat} (δ : Rat) :
      Rs u n₁ a X₁ S₁ G₁ → Rs u n₂ b X₂ S₂ G₂ →
      ab δ ≤ u * ab (a + b) → ab δ ≤ ab a → ab δ ≤ ab b →
      Rs u (n₁ + n₂) (a + b + δ) (X₁ + X₂) (S₁ + S₂) (G₁ + G₂)
  /-- A rescaling: the subtree times `c ≥ 0`, `|c - 1| ≤ r` (relative to the exact factor). -/
  | scale {n a X S G : Rat} (c r : Rat) : Rs u n a X S G → 0 ≤ c → ab (c - 1) ≤ r →
      Rs u n (c * a) (c * X) S ((1 + r) * G)

/-- A rescaled sum is a summation tree over its effective leaves (or has no terms), and
`|X - S| ≤ G - S`. -/
theorem rs_sound {u n v X S G : Rat} (h : Rs u n v X S G) :
    0 ≤ S ∧ 0 ≤ X ∧ ab (X - S) ≤ G - S ∧
    ((n = 0 ∧ v = 0 ∧ X = 0 ∧ S = 0 ∧ G = 0) ∨ Ev u 0 n v X X X X) := by
  induction h with
  | zero => refine ⟨by grind, by grind, by unfold ab; split <;> grind, Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
  | leaf x e g hx he hxe =>
    refine ⟨he, hx, hxe, Or.inr ?_⟩
    have := Ev.leaf (u := u) (w := 0) x x (by unfold ab; split <;> grind)
    rwa [ab_of_nonneg hx] at this
  | @add n₁ n₂ a b X₁ X₂ S₁ S₂ G₁ G₂ δ _ _ hδu hδa hδb ih₁ ih₂ =>
    obtain ⟨hS₁, hX₁, hG₁, h₁⟩ := ih₁
    obtain ⟨hS₂, hX₂, hG₂, h₂⟩ := ih₂
    refine ⟨by grind, by grind, ?_, ?_⟩
    · have := ab_add (X₁ - S₁) (X₂ - S₂)
      rw [show X₁ + X₂ - (S₁ + S₂) = X₁ - S₁ + (X₂ - S₂) by grind]; grind
    rcases h₁ with ⟨rfl, rfl, rfl, rfl, rfl⟩ | e₁ <;> rcases h₂ with ⟨rfl, rfl, rfl, rfl, rfl⟩ | e₂
    · have : δ = 0 := by have := ab_nonneg δ; have : ab (0:Rat) = 0 := by simp [ab]
                         unfold ab at *; split at hδa <;> grind
      subst this; exact Or.inl ⟨by grind, by grind, by grind, by grind, by grind⟩
    · have : δ = 0 := by have : ab (0:Rat) = 0 := by simp [ab]
                         unfold ab at hδa; split at hδa <;> grind
      subst this; right
      rw [show (0:Rat) + n₂ = n₂ by grind, show (0:Rat) + b + 0 = b by grind,
        show (0:Rat) + X₂ = X₂ by grind]; exact e₂
    · have : δ = 0 := by have : ab (0:Rat) = 0 := by simp [ab]
                         unfold ab at hδb; split at hδb <;> grind
      subst this; right
      rw [show n₁ + (0:Rat) = n₁ by grind, show a + (0:Rat) + 0 = a by grind,
        show X₁ + (0:Rat) = X₁ by grind]; exact e₁
    · exact Or.inr (Ev.add δ e₁ e₂ hδu hδa hδb)
  | @scale n a X S G c r _ hc hcr ih =>
    obtain ⟨hS, hX, hG, h₁⟩ := ih
    have hc1 : c ≤ 1 + r := by have := le_ab (c - 1); grind
    have hr : 0 ≤ r := by have := ab_nonneg (c - 1); grind
    refine ⟨hS, nn hc hX, ?_, ?_⟩
    · -- |c X - S| ≤ c |X - S| + |c - 1| S ≤ (1 + r)(G - S) + r S
      have := ab_add (c * (X - S)) ((c - 1) * S)
      rw [show c * (X - S) + (c - 1) * S = c * X - S by grind, ab_cmul hc, ab_mul,
        ab_of_nonneg hS] at this
      have := Rat.mul_le_mul_of_nonneg_right hcr hS
      have := mul_le_l hG hc
      have := Rat.mul_le_mul_of_nonneg_right hc1 (show 0 ≤ G - S by have := ab_nonneg (X - S); grind)
      grind
    rcases h₁ with ⟨rfl, rfl, rfl, rfl, rfl⟩ | e
    · exact Or.inl ⟨rfl, by grind, by grind, rfl, by grind⟩
    · exact Or.inr (ev_scale hc e)

/-- **Rescaled sums**: `|Ŝ - S| ≤ (n - 1) u G + (G - S)`, for every tree of rounded additions and
rescalings. -/
theorem rescaled_bound {u n v X S G : Rat} (hu : 0 ≤ u) (hu1 : u ≤ 1) (h : Rs u n v X S G) :
    ab (v - S) ≤ (n - 1) * u * G + (G - S) := by
  obtain ⟨hS, hX, hG, h₁⟩ := rs_sound h
  rcases h₁ with ⟨rfl, rfl, rfl, rfl, rfl⟩ | e
  · simp [ab]; grind
  · have t := tree_bound hu hu1 (Rat.le_refl) e
    obtain ⟨hn, -⟩ := leaves (Rat.le_refl) e
    have hXG : X ≤ G := by have := le_ab (X - S); grind
    have := mul_le_l hXG (nn (show 0 ≤ n - 1 by grind) hu)
    have := ab_add (v - X) (X - S)
    grind

/-- A rescaled sum is nonnegative and at most `(1 + (n - 1) u) G`. -/
theorem rescaled_range {u n v X S G : Rat} (hu : 0 ≤ u) (hu1 : u ≤ 1) (h : Rs u n v X S G) :
    0 ≤ v ∧ v ≤ (1 + (n - 1) * u) * G := by
  have hv : 0 ≤ v := by
    induction h with
    | zero => grind
    | leaf x e g hx => exact hx
    | add δ _ _ _ _ hδb ih₁ ih₂ =>
      rw [ab_of_nonneg ih₂] at hδb; have : -δ ≤ ab δ := by unfold ab; split <;> grind
      grind
    | scale c r _ hc _ ih => exact nn hc ih
  obtain ⟨hS, hX, hG, h₁⟩ := rs_sound h
  refine ⟨hv, ?_⟩
  rcases h₁ with ⟨rfl, rfl, rfl, rfl, rfl⟩ | e
  · grind
  · have := ev_mag hu hu1 (Rat.le_refl) e
    obtain ⟨hn, -⟩ := leaves (Rat.le_refl) e
    have hXG : X ≤ G := by have := le_ab (X - S); grind
    have := mul_le_l hXG (show 0 ≤ 1 + (n - 1) * u by have := nn (show 0 ≤ n - 1 by grind) hu; grind)
    have := le_ab v; grind

/-- Adding a nonnegative term with a rounding `|δ| ≤ b` never decreases the partial sum: a
computed sum of nonnegative terms is at least each term whose rescalings are all `≥ 1`. -/
theorem add_ge {a b δ : Rat} (hb : 0 ≤ b) (hδ : ab δ ≤ ab b) : a ≤ a + b + δ := by
  rw [ab_of_nonneg hb] at hδ; have : -δ ≤ ab δ := by unfold ab; split <;> grind
  grind

/-- Softmax: `ŷ Ŝ = ê'` (the computed numerator with the reciprocal's and products' roundings),
`|ê' - e| ≤ α e`, and `|Ŝ - S|` within `rescaled_bound`'s bound `≤ β S`, `β < 1`:
`|ŷ - y| (1 - β) ≤ (α + β) y`. -/
theorem softmax_rescaled {u n Sh X S G e eh y yh α β : Rat} (hu : 0 ≤ u) (hu1 : u ≤ 1)
    (h : Rs u n Sh X S G) (hS : 0 < S) (he : 0 < e) (hB : (n - 1) * u * G + (G - S) ≤ β * S)
    (hβ : β < 1) (hnum : ab (eh - e) ≤ α * e) (hy : y * S = e) (hyh : yh * Sh = eh) :
    ab (yh - y) * (1 - β) ≤ (α + β) * y := by
  have := rescaled_bound hu hu1 h
  exact quot_rel he hS hβ hy hyh hnum (by grind)

/-! ## Inverse square root -/

/-- `r = 1 / sqrt q`, `r̂ = 1 / sqrt q̂` (as `r² q = 1`), `|q̂ - q| ≤ g q`, `g < 1`:
`|r̂ - r| (2 - 2g) ≤ g r`. -/
theorem rsqrt_rel {q qh r rh g : Rat} (hq : 0 < q) (hr : 0 ≤ r) (hrh : 0 ≤ rh)
    (hrq : r * r * q = 1) (hrqh : rh * rh * qh = 1) (hg : ab (qh - q) ≤ g * q) (hg1 : g < 1) :
    ab (rh - r) * (2 - 2 * g) ≤ g * r := by
  have hg0 : 0 ≤ g := by
    have := ab_nonneg (qh - q)
    by_cases h : 0 ≤ g
    · exact h
    · have := Rat.mul_lt_mul_of_pos_right (show g < 0 by grind) hq; grind
  -- r² - r̂² = r² r̂² (q̂ - q)
  have key : r * r - rh * rh = (r * r) * (rh * rh) * (qh - q) := by
    have e1 : (r * r) * (rh * rh) * qh = r * r := by
      rw [show (r * r) * (rh * rh) * qh = (r * r) * (rh * rh * qh) by grind, hrqh]; grind
    have e2 : (r * r) * (rh * rh) * q = rh * rh := by
      rw [show (r * r) * (rh * rh) * q = (rh * rh) * (r * r * q) by grind, hrq]; grind
    rw [show (r * r) * (rh * rh) * (qh - q) = (r * r) * (rh * rh) * qh - (r * r) * (rh * rh) * q by grind,
      e1, e2]
  have hk : ab (r * r - rh * rh) ≤ g * (rh * rh) := by
    rw [key, ab_mul, ab_of_nonneg (nn (msq r) (msq rh))]
    have := mul_le_l hg (nn (msq r) (msq rh))
    rw [show (r * r) * (rh * rh) * (g * q) = g * (rh * rh) * (r * r * q) by grind, hrq] at this
    grind
  obtain ⟨-, h2⟩ := sqrt_rel hr hrh hg0 hk
  have h2 := h2 (by grind)
  have hs : ab (rh - r) = ab (r - rh) := by
    rw [show rh - r = (-1) * (r - rh) by grind, ab_mul]; simp [ab]; grind
  have : rh ≤ r + ab (r - rh) := by have := neg_le_ab (r - rh); grind
  have := mul_le_l this hg0
  rw [hs]; grind

/-- The error of a product of two approximations. -/
theorem mul_err (a a' b b' : Rat) :
    ab (a' * b' - a * b) ≤ ab (a' - a) * ab b' + ab a * ab (b' - b) := by
  have := ab_add ((a' - a) * b') (a * (b' - b))
  rw [show (a' - a) * b' + a * (b' - b) = a' * b' - a * b by grind, ab_mul, ab_mul] at this
  exact this

/-! ## addmm -/

/-- `α (A B) + β C`: the dot product `v` is within `E` of the exact `s`, `|s| ≤ A`; each side
carries a relative error at most `k` (the scalar's rounding and the products), then the sum and
the output are rounded (`ρ = 0` for an fma or an exact step). -/
theorem addmm_bound {u k v s A E al be c z r ρa ρb ρ ρo : Rat} (hu : 0 ≤ u)
    (hvs : ab (v - s) ≤ E) (hs : ab s ≤ A) (ha : ab ρa ≤ k) (hb : ab ρb ≤ k)
    (hz : z = (al * v * (1 + ρa) + be * c * (1 + ρb)) * (1 + ρ)) (hρ : ab ρ ≤ u)
    (hr : r = z * (1 + ρo)) (hρo : ab ρo ≤ u) :
    ab (r - (al * s + be * c)) ≤
      (ab al * (E + k * (A + E)) + k * ab (be * c) +
        u * (ab (al * s + be * c) + (ab al * (E + k * (A + E)) + k * ab (be * c)))) +
      u * (ab (al * s + be * c) + (ab al * (E + k * (A + E)) + k * ab (be * c) +
        u * (ab (al * s + be * c) + (ab al * (E + k * (A + E)) + k * ab (be * c))))) := by
  have hv : ab v ≤ A + E := by have := ab_add s (v - s); grind
  have hk : 0 ≤ k := by have := ab_nonneg ρa; grind
  -- α v (1 + ρa) - α s = α ((v - s) + v ρa)
  have h1 : ab (al * v * (1 + ρa) - al * s) ≤ ab al * (E + k * (A + E)) := by
    rw [show al * v * (1 + ρa) - al * s = al * ((v - s) + v * ρa) by grind, ab_mul]
    have := ab_add (v - s) (v * ρa)
    rw [ab_mul] at this
    have := Rat.mul_le_mul_of_nonneg_right hv (ab_nonneg ρa)
    have := mul_le_l ha (show 0 ≤ A + E by have := ab_nonneg v; grind)
    exact mul_le_l (by grind) (ab_nonneg al)
  have h2 : ab (be * c * (1 + ρb) - be * c) ≤ k * ab (be * c) := by
    rw [show be * c * (1 + ρb) - be * c = ρb * (be * c) by grind]
    exact ab_mul_le hb
  have hX : ab (al * v * (1 + ρa) + be * c * (1 + ρb) - (al * s + be * c)) ≤
      ab al * (E + k * (A + E)) + k * ab (be * c) := by
    have := ab_add (al * v * (1 + ρa) - al * s) (be * c * (1 + ρb) - be * c)
    rw [show al * v * (1 + ρa) - al * s + (be * c * (1 + ρb) - be * c) =
      al * v * (1 + ρa) + be * c * (1 + ρb) - (al * s + be * c) by grind] at this
    grind
  have hz' := round_out hX (Rat.le_refl) hu (r := z)
    (ρ := (al * v * (1 + ρa) + be * c * (1 + ρb)) * ρ) (by rw [hz]; grind)
    (by rw [Rat.mul_comm _ ρ]; exact ab_mul_le hρ)
  exact round_out hz' (Rat.le_refl) hu (ρ := z * ρo) (by rw [hr]; grind)
    (by rw [Rat.mul_comm z ρo]; exact ab_mul_le hρo)

end AIRLean.KernelBounds
