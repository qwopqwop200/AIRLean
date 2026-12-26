import AIRLean.Bounds.FormatBounds

/-!
# Rescaled exponential sums, inverse square roots and addmm

Built on `ErrorBounds.Ev`: tree homogeneity (`ev_scale`), rescaled exponential sums (`Rs`,
`rs_sound`, `rescaled_bound`, `rescaled_range`, `add_ge`, `softmax_rescaled`), inverse square root
(`rsqrt_rel`), product error (`mul_err`), and `addmm_bound`.
-/

namespace AIRLean.KernelBounds
open AIRLean.ErrorBounds AIRLean.FormatBounds

/-! ## Scaling a tree -/

theorem ab_cmul {c : Rat} (hc : 0 ≤ c) (x : Rat) : ab (c * x) = c * ab x := by
  rw [ab_mul, ab_of_nonneg hc]

theorem ev_scale {u w n v p P s A c : Rat} (hc : 0 ≤ c) (h : Ev u w n v p P s A) :
    Ev u w n (c * v) (c * p) (c * P) (c * s) (c * A) := by
  induction h with
  | leaf x y hxy =>
    have := Ev.leaf (u := u) (w := w) (c * x) (c * y) (by
      rw [show c * x - c * y = c * (x - y) by grind, ab_cmul hc, ab_cmul hc]; have := mul_le_l hxy hc; grind)
    rwa [ab_cmul hc, ab_cmul hc] at this
  | @add _ _ a b _ _ _ _ _ _ _ _ δ _ _ hδu hδa hδb ih₁ ih₂ =>
    have := Ev.add (c * δ) ih₁ ih₂
      (by rw [show c * a + c * b = c * (a + b) by grind, ab_cmul hc, ab_cmul hc]; have := mul_le_l hδu hc; grind)
      (by rw [ab_cmul hc, ab_cmul hc]; exact mul_le_l hδa hc)
      (by rw [ab_cmul hc, ab_cmul hc]; exact mul_le_l hδb hc)
    simpa only [Rat.mul_add] using this
  | @fma _ a _ _ _ _ y δ _ hδu hδy ih =>
    have := Ev.fma (c * y) (c * δ) ih
      (by rw [show c * a + c * y = c * (a + y) by grind, ab_cmul hc, ab_cmul hc]; have := mul_le_l hδu hc; grind)
      (by rw [ab_cmul hc, ab_cmul hc]; exact mul_le_l hδy hc)
    rw [ab_cmul hc] at this; simpa only [Rat.mul_add] using this

/-! ## Rescaled sums of exponentials -/

inductive Rs (u : Rat) : Rat → Rat → Rat → Rat → Rat → Prop
  | zero : Rs u 0 0 0 0 0
  | leaf (x e g : Rat) : 0 ≤ x → 0 ≤ e → ab (x - e) ≤ g - e → Rs u 1 x x e g
  | add {n₁ n₂ a b X₁ X₂ S₁ S₂ G₁ G₂ : Rat} (δ : Rat) :
      Rs u n₁ a X₁ S₁ G₁ → Rs u n₂ b X₂ S₂ G₂ →
      ab δ ≤ u * ab (a + b) → ab δ ≤ ab a → ab δ ≤ ab b →
      Rs u (n₁ + n₂) (a + b + δ) (X₁ + X₂) (S₁ + S₂) (G₁ + G₂)
  | scale {n a X S G : Rat} (c r : Rat) : Rs u n a X S G → 0 ≤ c → ab (c - 1) ≤ r →
      Rs u n (c * a) (c * X) S ((1 + r) * G)

theorem rs_sound {u n v X S G : Rat} (h : Rs u n v X S G) :
    0 ≤ S ∧ 0 ≤ X ∧ ab (X - S) ≤ G - S ∧
    ((n = 0 ∧ v = 0 ∧ X = 0 ∧ S = 0 ∧ G = 0) ∨ Ev u 0 n v X X X X) := by
  have hzero : ∀ {x : Rat}, ab x ≤ ab 0 → x = 0 := fun h => by unfold ab at h; split at h <;> grind
  induction h with
  | zero => refine ⟨by grind, by grind, by simp [ab]; grind, .inl ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
  | leaf x e g hx he hxe =>
    refine ⟨he, hx, hxe, .inr ?_⟩
    have := Ev.leaf (u := u) (w := 0) x x (by unfold ab; split <;> grind)
    rwa [ab_of_nonneg hx] at this
  | @add n₁ n₂ a b X₁ X₂ S₁ S₂ G₁ G₂ δ _ _ hδu hδa hδb ih₁ ih₂ =>
    obtain ⟨hS₁, hX₁, hG₁, h₁⟩ := ih₁; obtain ⟨hS₂, hX₂, hG₂, h₂⟩ := ih₂
    refine ⟨by grind, by grind, by have := ab_add (X₁ - S₁) (X₂ - S₂); rw [show X₁ + X₂ - (S₁ + S₂) = X₁ - S₁ + (X₂ - S₂) by grind]; grind, ?_⟩
    rcases h₁ with ⟨rfl, rfl, rfl, rfl, rfl⟩ | e₁ <;> rcases h₂ with ⟨rfl, rfl, rfl, rfl, rfl⟩ | e₂
    · have := hzero hδa; subst this; exact .inl ⟨by grind, by grind, by grind, by grind, by grind⟩
    · have := hzero hδa; subst this; right; simpa only [Rat.zero_add, Rat.add_zero] using e₂
    · have := hzero hδb; subst this; right; simpa only [Rat.zero_add, Rat.add_zero] using e₁
    · exact .inr (Ev.add δ e₁ e₂ hδu hδa hδb)
  | @scale n a X S G c r _ hc hcr ih =>
    obtain ⟨hS, hX, hG, h₁⟩ := ih
    have hc1 : c ≤ 1 + r := by have := le_ab (c - 1); grind
    refine ⟨hS, nn hc hX, ?_, ?_⟩
    · have := ab_add (c * (X - S)) ((c - 1) * S)
      rw [show c * (X - S) + (c - 1) * S = c * X - S by grind, ab_cmul hc, ab_mul, ab_of_nonneg hS] at this
      have _ := Rat.mul_le_mul_of_nonneg_right hcr hS
      have _ := mul_le_l hG hc
      have _ := Rat.mul_le_mul_of_nonneg_right hc1 (show 0 ≤ G - S by have := ab_nonneg (X - S); grind)
      grind
    · rcases h₁ with ⟨rfl, rfl, rfl, rfl, rfl⟩ | e
      · exact .inl ⟨rfl, by grind, by grind, rfl, by grind⟩
      · exact .inr (ev_scale hc e)

theorem rescaled_bound {u n v X S G : Rat} (hu : 0 ≤ u) (hu1 : u ≤ 1) (h : Rs u n v X S G) :
    ab (v - S) ≤ (n - 1) * u * G + (G - S) := by
  obtain ⟨_, _, hG, h₁⟩ := rs_sound h
  rcases h₁ with ⟨rfl, rfl, rfl, rfl, rfl⟩ | e
  · simp [ab]; grind
  · have _ := tree_bound hu hu1 Rat.le_refl e; obtain ⟨hn, -⟩ := leaves Rat.le_refl e
    have _ := mul_le_l (show X ≤ G by have := le_ab (X - S); grind) (nn (show 0 ≤ n - 1 by grind) hu)
    have _ := ab_add (v - X) (X - S); grind

theorem rescaled_range {u n v X S G : Rat} (hu : 0 ≤ u) (hu1 : u ≤ 1) (h : Rs u n v X S G) :
    0 ≤ v ∧ v ≤ (1 + (n - 1) * u) * G := by
  have hv : 0 ≤ v := by
    induction h with
    | zero => grind
    | leaf _ _ _ hx => exact hx
    | add δ _ _ _ _ hδb ih₁ ih₂ => rw [ab_of_nonneg ih₂] at hδb; have := neg_le_ab δ; grind
    | scale _ _ _ hc _ ih => exact nn hc ih
  obtain ⟨_, _, hG, h₁⟩ := rs_sound h
  refine ⟨hv, ?_⟩
  rcases h₁ with ⟨rfl, rfl, rfl, rfl, rfl⟩ | e
  · grind
  · have _ := ev_mag hu hu1 Rat.le_refl e; obtain ⟨hn, -⟩ := leaves Rat.le_refl e
    have _ := mul_le_l (show X ≤ G by have := le_ab (X - S); grind)
      (show 0 ≤ 1 + (n - 1) * u by have := nn (show 0 ≤ n - 1 by grind) hu; grind)
    have _ := le_ab v; grind

theorem add_ge {a b δ : Rat} (hb : 0 ≤ b) (hδ : ab δ ≤ ab b) : a ≤ a + b + δ := by
  rw [ab_of_nonneg hb] at hδ; have := neg_le_ab δ; grind

theorem softmax_rescaled {u n Sh X S G e eh y yh α β : Rat} (hu : 0 ≤ u) (hu1 : u ≤ 1)
    (h : Rs u n Sh X S G) (hS : 0 < S) (he : 0 < e) (hB : (n - 1) * u * G + (G - S) ≤ β * S)
    (hβ : β < 1) (hnum : ab (eh - e) ≤ α * e) (hy : y * S = e) (hyh : yh * Sh = eh) :
    ab (yh - y) * (1 - β) ≤ (α + β) * y := by
  have := rescaled_bound hu hu1 h; exact quot_rel he hS hβ hy hyh hnum (by grind)

/-! ## Inverse square root -/

theorem rsqrt_rel {q qh r rh g : Rat} (hq : 0 < q) (hr : 0 ≤ r) (hrh : 0 ≤ rh)
    (hrq : r * r * q = 1) (hrqh : rh * rh * qh = 1) (hg : ab (qh - q) ≤ g * q) (hg1 : g < 1) :
    ab (rh - r) * (2 - 2 * g) ≤ g * r := by
  have hg0 : 0 ≤ g := by
    have := ab_nonneg (qh - q)
    by_cases h : 0 ≤ g; · exact h
    · have := Rat.mul_lt_mul_of_pos_right (show g < 0 by grind) hq; grind
  have key : r * r - rh * rh = (r * r) * (rh * rh) * (qh - q) := by
    have e1 : (r * r) * (rh * rh) * qh = r * r := by rw [show (r * r) * (rh * rh) * qh = (r * r) * (rh * rh * qh) by grind, hrqh]; grind
    have e2 : (r * r) * (rh * rh) * q = rh * rh := by rw [show (r * r) * (rh * rh) * q = (rh * rh) * (r * r * q) by grind, hrq]; grind
    rw [show (r * r) * (rh * rh) * (qh - q) = (r * r) * (rh * rh) * qh - (r * r) * (rh * rh) * q by grind, e1, e2]
  have hk : ab (r * r - rh * rh) ≤ g * (rh * rh) := by
    rw [key, ab_cmul (nn (msq r) (msq rh))]
    have := mul_le_l hg (nn (msq r) (msq rh))
    rw [show (r * r) * (rh * rh) * (g * q) = g * (rh * rh) * (r * r * q) by grind, hrq] at this; grind
  have h2 := (sqrt_rel hr hrh hg0 hk).2 (by grind)
  have _ := mul_le_l (show rh ≤ r + ab (r - rh) by have := neg_le_ab (r - rh); grind) hg0
  rw [ab_sub_comm]; grind

theorem mul_err (a a' b b' : Rat) :
    ab (a' * b' - a * b) ≤ ab (a' - a) * ab b' + ab a * ab (b' - b) := by
  have := ab_add ((a' - a) * b') (a * (b' - b))
  rwa [show (a' - a) * b' + a * (b' - b) = a' * b' - a * b by grind, ab_mul, ab_mul] at this

/-! ## addmm -/

theorem addmm_bound {u k v s A E al be c z r ρa ρb ρ ρo : Rat} (hu : 0 ≤ u)
    (hvs : ab (v - s) ≤ E) (hs : ab s ≤ A) (ha : ab ρa ≤ k) (hb : ab ρb ≤ k)
    (hz : z = (al * v * (1 + ρa) + be * c * (1 + ρb)) * (1 + ρ)) (hρ : ab ρ ≤ u)
    (hr : r = z * (1 + ρo)) (hρo : ab ρo ≤ u) :
    ab (r - (al * s + be * c)) ≤
      (ab al * (E + k * (A + E)) + k * ab (be * c) +
        u * (ab (al * s + be * c) + (ab al * (E + k * (A + E)) + k * ab (be * c)))) +
      u * (ab (al * s + be * c) + (ab al * (E + k * (A + E)) + k * ab (be * c) +
        u * (ab (al * s + be * c) + (ab al * (E + k * (A + E)) + k * ab (be * c))))) := by
  have hv : ab v ≤ A + E := by have := ab_le_add_sub v s; grind
  have h1 : ab (al * v * (1 + ρa) - al * s) ≤ ab al * (E + k * (A + E)) := by
    rw [show al * v * (1 + ρa) - al * s = al * ((v - s) + v * ρa) by grind, ab_mul]
    have := ab_add (v - s) (v * ρa); rw [ab_mul] at this
    have _ := Rat.mul_le_mul_of_nonneg_right hv (ab_nonneg ρa)
    have _ := mul_le_l ha (show 0 ≤ A + E by have := ab_nonneg v; grind)
    exact mul_le_l (by grind) (ab_nonneg al)
  have h2 : ab (be * c * (1 + ρb) - be * c) ≤ k * ab (be * c) := by
    rw [show be * c * (1 + ρb) - be * c = ρb * (be * c) by grind]; exact ab_mul_le hb
  have hX : ab (al * v * (1 + ρa) + be * c * (1 + ρb) - (al * s + be * c)) ≤
      ab al * (E + k * (A + E)) + k * ab (be * c) := by
    have := ab_add (al * v * (1 + ρa) - al * s) (be * c * (1 + ρb) - be * c)
    rw [show al * v * (1 + ρa) - al * s + (be * c * (1 + ρb) - be * c) =
      al * v * (1 + ρa) + be * c * (1 + ρb) - (al * s + be * c) by grind] at this; grind
  have hz' := round_out hX Rat.le_refl hu (r := z) (ρ := (al * v * (1 + ρa) + be * c * (1 + ρb)) * ρ)
    (by rw [hz]; grind) (by rw [Rat.mul_comm _ ρ]; exact ab_mul_le hρ)
  exact round_out hz' Rat.le_refl hu (ρ := z * ρo) (by rw [hr]; grind)
    (by rw [Rat.mul_comm z ρo]; exact ab_mul_le hρo)

end AIRLean.KernelBounds
