import AIRLean.Fuzz.Bounds

/-!
# Underflow in the fuzz check's sum and dot bounds

`Fuzz.Bounds` proves the dot, sum and mean bounds in the error model of `ErrorBounds.Ev`: every
rounding is relative (`|δ| ≤ u |a + b|`). Below the smallest normal number that is false: a
flushing format (Apple GPU float32 and bfloat16) sets a result under `mn` to zero, gradual
underflow rounds to a multiple of the subnormal spacing. Either way the error of one rounding
is relative or at most `η` (`mn` flushing, the subnormal spacing otherwise: `Check.Fmt.tau`).

`EvU` is `Ev` with that absolute part: each rounding error `δ` has `|δ| ≤ u |a + b| + η`,
`|δ| ≤ |a| + η`, `|δ| ≤ |b| + η`, and a rounded product `x` of the exact `y` has
`|x - y| ≤ w |y| + ηl`. The leaf count `n` is a natural number.

* `treeU` — any evaluation order: `|v - p| ≤ (n - 1) u P + (n - 1) η (1 + 2u)^(n - 1)`. The
  relative part is Jeannerod and Rump's `(n - 1) u P` (`ErrorBounds.tree_bound`), unchanged; the
  absolute part grows by `1 + 2u` per leaf, with no condition on `n u`.
* `totalU` — against the exact leaves: `ErrorBounds.total`'s bound plus `flushX`.
* `dotU_sound`, `sumU_sound`, `meanU_sound` — the check's `dotB`, `sumB`, `meanB` with the
  output's rounding (relative `ε` and absolute `ρ₂ ≤ τ`), terms of exact value `s'` whose
  exact total `s` differs by at most `D` (the terms a flushing format may drop whole: a
  subnormal input, or a product with a subnormal factor), plus `(1 + uo) flushX` with `G` any
  upper bound of `(1 + 2 uo)^(n - 1)` (`powUp`, `gUp`).

`Check.flushB` is `D + (1 + u) flushX` with `G = gUp`; the check adds `τ` (`Fmt.tau`).
-/

namespace AIRLean.Fuzz
open AIRLean.ErrorBounds AIRLean.FormatBounds

/-- Evaluation trees with underflow: `Ev` where each rounding may also lose `η` (`ηl` for a
rounded product at a leaf). Indices as in `Ev`, the leaf count `n` a natural number. -/
inductive EvU (u w η ηl : Rat) : Nat → Rat → Rat → Rat → Rat → Rat → Prop
  /-- A summand or rounded product: computed `x` for the exact `y`. -/
  | leaf (x y : Rat) : ab (x - y) ≤ w * ab y + ηl → EvU u w η ηl 1 x x (ab x) y (ab y)
  /-- A rounded addition of two subtrees. -/
  | add {n₁ n₂ : Nat} {a b p₁ p₂ P₁ P₂ s₁ s₂ A₁ A₂ : Rat} (δ : Rat) :
      EvU u w η ηl n₁ a p₁ P₁ s₁ A₁ → EvU u w η ηl n₂ b p₂ P₂ s₂ A₂ →
      ab δ ≤ u * ab (a + b) + η → ab δ ≤ ab a + η → ab δ ≤ ab b + η →
      EvU u w η ηl (n₁ + n₂) (a + b + δ) (p₁ + p₂) (P₁ + P₂) (s₁ + s₂) (A₁ + A₂)
  /-- `fma(x, y', a)` with the exact product `y = x y'`. -/
  | fma {n : Nat} {a p P s A : Rat} (y δ : Rat) :
      EvU u w η ηl n a p P s A → ab δ ≤ u * ab (a + y) + η → ab δ ≤ ab y + η →
      EvU u w η ηl (n + 1) (a + y + δ) (p + y) (P + ab y) (s + y) (A + ab y)

/-! ## Powers -/

theorem pow_mono_exp {b : Rat} (hb : 1 ≤ b) {m n : Nat} (h : m ≤ n) : b ^ m ≤ b ^ n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction k with
  | zero => exact Rat.le_refl
  | succ k ih =>
    rw [← Nat.add_assoc, Rat.pow_succ]
    have h0 : 0 ≤ b ^ (m + k) := Rat.pow_nonneg (by grind)
    have := mul_le_l hb h0
    grind

theorem one_le_pow {b : Rat} (hb : 1 ≤ b) (n : Nat) : 1 ≤ b ^ n := by
  have := pow_mono_exp hb (Nat.zero_le n); simpa using this

theorem pow_mono_base {x y : Rat} (hx : 0 ≤ x) (h : x ≤ y) (n : Nat) : x ^ n ≤ y ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Rat.pow_succ, Rat.pow_succ]
    have h0 : 0 ≤ x ^ n := Rat.pow_nonneg hx
    have := Rat.mul_le_mul_of_nonneg_right ih hx
    have := mul_le_l h (show 0 ≤ y ^ n by grind)
    grind

theorem pow_add' (b : Rat) (m n : Nat) : b ^ (m + n) = b ^ m * b ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [← Nat.add_assoc, Rat.pow_succ, Rat.pow_succ, ih]; grind

theorem pow_mul' (b : Rat) (m n : Nat) : b ^ (m * n) = (b ^ m) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.mul_succ, pow_add', ih, Rat.pow_succ]

/-- `b ^ n` rounded up at every step (to a multiple of `2^-64`): short numbers. -/
def powUp (b : Rat) (n : Nat) : Rat := Nat.repeat (fun g => up 64 (g * b)) n 1

theorem pow_le_powUp {b : Rat} (hb : 0 ≤ b) (n : Nat) : b ^ n ≤ powUp b n := by
  induction n with
  | zero => simp [powUp, Nat.repeat]
  | succ n ih =>
    show b ^ (n + 1) ≤ up 64 (powUp b n * b)
    rw [Rat.pow_succ]
    have := Rat.mul_le_mul_of_nonneg_right ih hb
    have := le_up 64 (powUp b n * b)
    grind

/-- `b^m ≤ (b^c)^⌈m / c⌉`, rounded up. -/
theorem chunk_ge {b : Rat} (hb : 1 ≤ b) (m c : Nat) (hc : 0 < c) :
    b ^ m ≤ powUp (powUp b c) (m / c + 1) := by
  have e : m ≤ c * (m / c + 1) := by
    have := Nat.lt_mul_div_succ m hc; omega
  have h1 := pow_mono_exp hb e
  rw [pow_mul'] at h1
  have h0 : 0 ≤ b ^ c := Rat.pow_nonneg (by grind)
  have hc' := pow_le_powUp (n := c) (show 0 ≤ b by grind)
  have h2 := pow_mono_base h0 hc' (m / c + 1)
  have h3 := pow_le_powUp (b := powUp b c) (Rat.le_trans h0 hc') (m / c + 1)
  exact Rat.le_trans h1 (Rat.le_trans h2 h3)

/-- An upper bound of `(1 + 2u)^(n - 1)` in about `2 sqrt n` steps past `1024`: `(1 + 2u)^c`
with `c = 1024`, raised to `⌈(n - 1) / c⌉`. -/
def gUp (u : Rat) (n : Nat) : Rat :=
  if n - 1 ≤ 1024 then powUp (1 + 2 * u) (n - 1)
  else powUp (powUp (1 + 2 * u) 1024) ((n - 1) / 1024 + 1)

theorem gUp_ge {u : Rat} (hu : 0 ≤ u) (n : Nat) : (1 + 2 * u) ^ (n - 1) ≤ gUp u n := by
  have hb : 1 ≤ 1 + 2 * u := by grind
  unfold gUp
  split
  · exact pow_le_powUp (by grind) _
  · exact chunk_ge hb _ _ (by decide)

/-! ## The tree -/

theorem leavesU {u w η ηl : Rat} {n : Nat} {v p P s A : Rat} (hw : 0 ≤ w) (hl : 0 ≤ ηl)
    (h : EvU u w η ηl n v p P s A) :
    1 ≤ n ∧ 0 ≤ A ∧ ab s ≤ A ∧ ab p ≤ P ∧ ab (p - s) ≤ w * A + n * ηl ∧
      P ≤ (1 + w) * A + n * ηl := by
  induction h with
  | leaf x y hxy =>
    have := ab_nonneg y
    have : ab x ≤ ab (x - y) + ab y := by have := ab_add (x - y) y; grind
    push_cast
    grind
  | @add n₁ n₂ a b p₁ p₂ P₁ P₂ s₁ s₂ A₁ A₂ δ _ _ _ _ _ ih₁ ih₂ =>
    have := ab_add s₁ s₂; have := ab_add p₁ p₂
    have : ab (p₁ + p₂ - (s₁ + s₂)) ≤ ab (p₁ - s₁) + ab (p₂ - s₂) := by
      have := ab_add (p₁ - s₁) (p₂ - s₂); grind
    push_cast
    grind
  | @fma n a p P s A y δ _ _ _ ih =>
    have := ab_add s y; have := ab_add p y; have := ab_nonneg y
    have : ab (p + y - (s + y)) = ab (p - s) := by congr 1; grind
    have := nn hw (ab_nonneg y)
    push_cast
    grind

/-- One addition node of `treeU`, in numbers: the subtrees' bounds with `G₁, G₂ ≤ Gp` give the
node's with `Gp (1 + 2u)`. -/
theorem add_step {u η N₁ N₂ P₁ P₂ G₁ G₂ Gp a b p₁ p₂ δ : Rat}
    (hu : 0 ≤ u) (hu1 : u ≤ 1) (he : 0 ≤ η) (h₁ : 1 ≤ N₁) (h₂ : 1 ≤ N₂)
    (hg₁ : G₁ ≤ Gp) (hg₂ : G₂ ≤ Gp) (hG₁ : 0 ≤ G₁) (hG₂ : 0 ≤ G₂) (hGp : 1 ≤ Gp)
    (ih₁ : ab (a - p₁) ≤ (N₁ - 1) * u * P₁ + (N₁ - 1) * η * G₁)
    (ih₂ : ab (b - p₂) ≤ (N₂ - 1) * u * P₂ + (N₂ - 1) * η * G₂)
    (hp₁ : ab p₁ ≤ P₁) (hp₂ : ab p₂ ≤ P₂)
    (hδu : ab δ ≤ u * ab (a + b) + η) (hδa : ab δ ≤ ab a + η) (hδb : ab δ ≤ ab b + η) :
    ab (a + b + δ - (p₁ + p₂)) ≤
      (N₁ + N₂ - 1) * u * (P₁ + P₂) + (N₁ + N₂ - 1) * η * (Gp * (1 + 2 * u)) := by
  have hP₁ : 0 ≤ P₁ := by have := ab_nonneg p₁; grind
  have hP₂ : 0 ≤ P₂ := by have := ab_nonneg p₂; grind
  -- the absolute parts: H_i ≤ (N_i - 1) η Gp
  have c₁ := mul_le_l hg₁ (nn (show 0 ≤ N₁ - 1 by grind) he)
  have c₂ := mul_le_l hg₂ (nn (show 0 ≤ N₂ - 1 by grind) he)
  have d₁ := nn (nn (show 0 ≤ N₁ - 1 by grind) he) hG₁
  have d₂ := nn (nn (show 0 ≤ N₂ - 1 by grind) he) hG₂
  have eG := mul_le_l hGp he
  have eGu := nn (nn he (show 0 ≤ Gp by grind)) hu
  have tri : ab (a + b + δ - (p₁ + p₂)) ≤ ab (a - p₁) + ab (b - p₂) + ab δ := by
    have := ab_add (a - p₁) (b - p₂); have := ab_add (a - p₁ + (b - p₂)) δ; grind
  have ha : ab a ≤ P₁ + ab (a - p₁) := by have := ab_add p₁ (a - p₁); grind
  have hb : ab b ≤ P₂ + ab (b - p₂) := by have := ab_add p₂ (b - p₂); grind
  have e₁ := nn (nn (show 0 ≤ N₂ by grind) hu) hP₁
  have e₂ := nn (nn (show 0 ≤ N₁ by grind) hu) hP₂
  have f₁ := nn (nn (show 0 ≤ N₁ - 1 by grind) hu) hP₁
  have f₂ := nn (nn (show 0 ≤ N₂ - 1 by grind) hu) hP₂
  -- W ≤ the slack the node's absolute part leaves
  suffices hδ : ab δ ≤ N₂ * u * P₁ + N₁ * u * P₂ + (η * Gp + 2 * (N₁ + N₂ - 2) * u * η * Gp) by
    have := nn (nn (show (0:Rat) ≤ 2 by grind) eGu) (show (0:Rat) ≤ 1 by grind)
    grind
  have gN := nn (nn (show 0 ≤ N₁ + N₂ - 2 by grind) eGu) (show (0:Rat) ≤ 2 by grind)
  by_cases cb : ab b ≤ N₂ * u * P₁ + N₁ * u * P₂ + 2 * (N₁ + N₂ - 2) * u * η * Gp + (η * Gp - η)
  · grind
  by_cases ca : ab a ≤ N₂ * u * P₁ + N₁ * u * P₂ + 2 * (N₁ + N₂ - 2) * u * η * Gp + (η * Gp - η)
  · grind
  -- both operands are large: u P₁ < P₂ + η Gp and u P₂ < P₁ + η Gp
  have k₂ := mul_le_l hu1 (nn (show 0 ≤ N₂ - 1 by grind) hP₂)
  have k₁ := mul_le_l hu1 (nn (show 0 ≤ N₁ - 1 by grind) hP₁)
  have u₂ := nn hu hP₂
  have u₁ := nn hu hP₁
  have q₂ := mul_le_l h₁ u₂
  have q₁ := mul_le_l h₂ u₁
  have r₁ : u * P₁ < P₂ + η * Gp := lt_of_mul_lt (k := N₂) (by grind) (by grind)
  have r₂ : u * P₂ < P₁ + η * Gp := lt_of_mul_lt (k := N₁) (by grind) (by grind)
  have m₁ := mul_le_l (Rat.le_of_lt r₁) (nn (show 0 ≤ N₁ - 1 by grind) hu)
  have m₂ := mul_le_l (Rat.le_of_lt r₂) (nn (show 0 ≤ N₂ - 1 by grind) hu)
  have s₁ := mul_le_l (show ab a ≤ P₁ + ((N₁ - 1) * u * P₁ + (N₁ - 1) * η * Gp) by grind) hu
  have s₂ := mul_le_l (show ab b ≤ P₂ + ((N₂ - 1) * u * P₂ + (N₂ - 1) * η * Gp) by grind) hu
  have := mul_le_l (ab_add a b) hu
  grind

/-- One `fma` node of `treeU`, in numbers. -/
theorem fma_step {u η N P G a p y δ : Rat} (hu : 0 ≤ u) (he : 0 ≤ η) (hN : 1 ≤ N)
    (hG : 1 ≤ G) (ih : ab (a - p) ≤ (N - 1) * u * P + (N - 1) * η * G) (hp : ab p ≤ P)
    (hδu : ab δ ≤ u * ab (a + y) + η) (hδy : ab δ ≤ ab y + η) :
    ab (a + y + δ - (p + y)) ≤ N * u * (P + ab y) + N * η * (G * (1 + 2 * u)) := by
  have hP : 0 ≤ P := by have := ab_nonneg p; grind
  have hy := ab_nonneg y
  have tri : ab (a + y + δ - (p + y)) ≤ ab (a - p) + ab δ := by
    have := ab_add (a - p) δ; grind
  have ha : ab a ≤ P + ab (a - p) := by have := ab_add p (a - p); grind
  have eG := mul_le_l hG he
  have eGu := nn (nn he (show 0 ≤ G by grind)) hu
  have e₁ := nn hu hP
  have e₂ := nn (nn (show 0 ≤ N by grind) hu) hy
  have g₁ := nn (nn (show 0 ≤ N - 1 by grind) eGu) (show (0:Rat) ≤ 1 by grind)
  suffices hδ : ab δ ≤ u * P + N * u * ab y + (η * G + 2 * N * u * η * G) by grind
  by_cases cy : ab y ≤ u * P + N * u * ab y + 2 * N * u * η * G + (η * G - η)
  · grind
  have r : u * P ≤ ab y := by grind
  have k := mul_le_l r (nn (show 0 ≤ N - 1 by grind) hu)
  have s := mul_le_l (show ab a ≤ P + ((N - 1) * u * P + (N - 1) * η * G) by grind) hu
  have := mul_le_l (ab_add a y) hu
  grind

/-- `(1 + 2u)^(n - 1)`: the growth of the absolute part over `n` leaves. -/
def gU (u : Rat) (n : Nat) : Rat := (1 + 2 * u) ^ (n - 1)

/-- **Any evaluation order, with underflow.** -/
theorem treeU {u w η ηl : Rat} {n : Nat} {v p P s A : Rat} (hu : 0 ≤ u) (hu1 : u ≤ 1)
    (hw : 0 ≤ w) (hl : 0 ≤ ηl) (he : 0 ≤ η) (h : EvU u w η ηl n v p P s A) :
    ab (v - p) ≤ ((n : Rat) - 1) * u * P + ((n : Rat) - 1) * η * gU u n := by
  have hb : 1 ≤ 1 + 2 * u := by grind
  induction h with
  | leaf x y _ =>
    have : x - x = 0 := by grind
    rw [this]; simp only [ab]; grind
  | @add n₁ n₂ a b p₁ p₂ P₁ P₂ s₁ s₂ A₁ A₂ δ h₁ h₂ hδu hδa hδb ih₁ ih₂ =>
    obtain ⟨hn₁, -, -, hp₁, -⟩ := leavesU hw hl h₁
    obtain ⟨hn₂, -, -, hp₂, -⟩ := leavesU hw hl h₂
    have hg : gU u (n₁ + n₂) = (1 + 2 * u) ^ (n₁ + n₂ - 2) * (1 + 2 * u) := by
      unfold gU; rw [show n₁ + n₂ - 1 = (n₁ + n₂ - 2) + 1 by omega, Rat.pow_succ]
    rw [hg, Rat.natCast_add]
    exact add_step hu hu1 he (by exact_mod_cast hn₁) (by exact_mod_cast hn₂)
      (pow_mono_exp hb (by omega)) (pow_mono_exp hb (by omega)) (Rat.pow_nonneg (by grind))
      (Rat.pow_nonneg (by grind)) (one_le_pow hb _) ih₁ ih₂
      hp₁ hp₂ hδu hδa hδb
  | @fma n a p P s A y δ h₁ hδu hδy ih =>
    obtain ⟨hn, -, -, hp, -⟩ := leavesU hw hl h₁
    have hg : gU u (n + 1) = gU u n * (1 + 2 * u) := by
      unfold gU; rw [show n + 1 - 1 = (n - 1) + 1 by omega, Rat.pow_succ]
    rw [hg, Rat.natCast_add, show ((n : Nat) : Rat) + ((1 : Nat) : Rat) - 1 = n by push_cast; grind]
    exact fma_step hu he (by exact_mod_cast hn) (one_le_pow hb _) ih hp hδu hδy

/-- The absolute part of `totalU`: `(n - 1) u n ηl + (n - 1) η G + n ηl`. -/
def flushX (n : Nat) (u η ηl G : Rat) : Rat :=
  ((n : Rat) - 1) * u * n * ηl + ((n : Rat) - 1) * η * G + n * ηl

/-- Total error against the exact leaves: `ErrorBounds.total`'s bound plus `flushX`. -/
theorem totalU {u w η ηl : Rat} {n : Nat} {v p P s A : Rat} (hu : 0 ≤ u) (hu1 : u ≤ 1)
    (hw : 0 ≤ w) (hl : 0 ≤ ηl) (he : 0 ≤ η) (h : EvU u w η ηl n v p P s A) :
    ab (v - s) ≤ (((n : Rat) - 1) * u * (1 + w) + w) * A + flushX n u η ηl (gU u n) := by
  have t := treeU hu hu1 hw hl he h
  obtain ⟨hn, hA, -, -, hps, hP⟩ := leavesU hw hl h
  have hn' : (1 : Rat) ≤ n := by exact_mod_cast hn
  have := mul_le_l hP (nn (show 0 ≤ (n : Rat) - 1 by grind) hu)
  have := ab_add (v - p) (p - s)
  unfold flushX
  grind

/-- `flushX` grows with `u`, `η`, `ηl` and `G`. -/
theorem flushX_mono {n : Nat} {u uo η ηo ηl ηlo G Go : Rat} (hu : 0 ≤ u) (huo : u ≤ uo)
    (he : 0 ≤ η) (heo : η ≤ ηo) (hl : 0 ≤ ηl) (hlo : ηl ≤ ηlo) (hG : 0 ≤ G) (hGo : G ≤ Go)
    (hn : 1 ≤ n) : flushX n u η ηl G ≤ flushX n uo ηo ηlo Go := by
  have hn' : (1 : Rat) ≤ n := by exact_mod_cast hn
  unfold flushX
  have k := nn (show 0 ≤ (n : Rat) - 1 by grind) (show (0 : Rat) ≤ n by grind)
  have a₁ := mul_le_l huo (nn k hl)
  have a₂ := mul_le_l hlo (nn k (show 0 ≤ uo by grind))
  have b₁ := mul_le_l heo (nn (show 0 ≤ (n : Rat) - 1 by grind) hG)
  have b₂ := mul_le_l hGo (nn (show 0 ≤ (n : Rat) - 1 by grind) (show 0 ≤ ηo by grind))
  have c₁ := mul_le_l hlo (show (0 : Rat) ≤ n by grind)
  grind

theorem flushX_nonneg {n : Nat} {u η ηl G : Rat} (hu : 0 ≤ u) (he : 0 ≤ η) (hl : 0 ≤ ηl)
    (hG : 0 ≤ G) (hn : 1 ≤ n) : 0 ≤ flushX n u η ηl G := by
  have hn' : (1 : Rat) ≤ n := by exact_mod_cast hn
  unfold flushX
  have k := nn (show 0 ≤ (n : Rat) - 1 by grind) (show (0 : Rat) ≤ n by grind)
  have := nn (nn k hu) hl
  have := nn (nn (show 0 ≤ (n : Rat) - 1 by grind) he) hG
  have := nn (show (0 : Rat) ≤ n by grind) hl
  grind

/-! ## The output rounding -/

/-- A value within `E + X` of `s` is within `X` of one within `E` of `s`. -/
theorem clamp {v s E X : Rat} (hE : 0 ≤ E) (hX : 0 ≤ X) (h : ab (v - s) ≤ E + X) :
    ∃ v', ab (v' - s) ≤ E ∧ ab (v - v') ≤ X := by
  by_cases c : ab (v - s) ≤ E
  · exact ⟨v, c, by have : v - v = 0 := by grind
                    rw [this]; simp [ab]; exact hX⟩
  by_cases c2 : s ≤ v
  · refine ⟨s + E, ?_, ?_⟩
    · rw [show s + E - s = E by grind, ab_of_nonneg hE]; exact Rat.le_refl
    · have : ab (v - s) = v - s := ab_of_nonneg (by grind)
      rw [ab_of_nonneg (by grind)]; grind
  · refine ⟨s - E, ?_, ?_⟩
    · rw [show s - E - s = -E by grind]; unfold ab; split <;> grind
    · have : ab (v - s) = s - v := by unfold ab; split <;> grind
      have : ab (v - (s - E)) = s - E - v := by unfold ab; split <;> grind
      grind

/-- Replace `v` by a value `v'` within `E` of `s`: the output rounding `r = v (1 + ε) + ρ₂`
moves by at most `(1 + uo) X + τ`. -/
theorem shift {v v' s ε ρ₂ uo X τ r : Rat} (hvv : ab (v - v') ≤ X) (hε : ab ε ≤ uo)
    (hr : r = v + v * ε + ρ₂) (hρ₂ : ab ρ₂ ≤ τ) :
    ab (r - s) ≤ ab (v' + v' * ε - s) + (1 + uo) * X + τ := by
  have e : r - s = (v' + v' * ε - s) + (v - v') * (1 + ε) + ρ₂ := by subst hr; grind
  have h1 : ab ((v - v') * (1 + ε)) ≤ X * (1 + uo) := by
    rw [ab_mul]
    have h1ε : ab (1 + ε) ≤ 1 + uo := by
      have := ab_add 1 ε; have : ab (1 : Rat) = 1 := ab_of_nonneg (by grind); grind
    have := Rat.mul_le_mul_of_nonneg_right hvv (ab_nonneg (1 + ε))
    have := mul_le_l h1ε (show 0 ≤ X by have := ab_nonneg (v - v'); grind)
    grind
  rw [e]
  have := ab_add (v' + v' * ε - s + (v - v') * (1 + ε)) ρ₂
  have := ab_add (v' + v' * ε - s) ((v - v') * (1 + ε))
  grind

/-- `FormatBounds.dot_any` from the error of `v` alone. -/
theorem dot_round {u uo n v s A r ρ : Rat} (hu : 0 ≤ u) (huo : u ≤ uo) (huo1 : uo ≤ 1)
    (hn : 1 ≤ n) (hA : 0 ≤ A) (hs : ab s ≤ A) (e : ab (v - s) ≤ (n * u + (n - 1) * u * u) * A)
    (hr : r = v + ρ) (hρ : ab ρ ≤ uo * ab v) (hcase : ρ = 0 ∨ 2 * u ≤ uo) :
    ab (r - s) ≤ ((n + 2) * uo + (n - 1) * uo * uo) * A := by
  have k1 := nn (nn (show 0 ≤ n - 1 by grind) hA) (show 0 ≤ uo by grind)
  have k2 := nn (show 0 ≤ n by grind) hA
  rcases hcase with h0 | h2
  · subst h0; have : r = v := by grind
    subst this
    have a1 := mul_le_l huo k2
    have := nn (show (0:Rat) ≤ 2 by grind) (nn (show 0 ≤ uo by grind) hA)
    have : (n - 1) * A * (u * u) ≤ (n - 1) * A * (uo * u) := by
      have := mul_le_l (Rat.mul_le_mul_of_nonneg_right huo hu) (nn (show 0 ≤ n - 1 by grind) hA)
      grind
    have : (n - 1) * A * (uo * u) ≤ (n - 1) * A * uo * uo := by
      have := mul_le_l huo (nn (nn (show 0 ≤ n - 1 by grind) hA) (show 0 ≤ uo by grind))
      grind
    grind
  · have := round_out e hs (by grind) hr hρ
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

/-- `ErrorBounds.sum_python` from the error of `v` alone. -/
theorem sum_round {u uo n v s A r ρ : Rat} (huo : u ≤ uo) (huo1 : uo ≤ 1)
    (hn : 1 ≤ n) (hA : 0 ≤ A) (hs : ab s ≤ A) (e : ab (v - s) ≤ (n - 1) * u * A)
    (hr : r = v + ρ) (hρ : ab ρ ≤ uo * ab v) (hcase : ρ = 0 ∨ 2 * u ≤ uo) (hu : 0 ≤ u) :
    ab (r - s) ≤ (n + 2) * uo * A := by
  have := round_out e hs (by grind) hr hρ
  have k := mul_le_l huo (nn (show 0 ≤ n - 1 by grind) hA)
  rcases hcase with h0 | h2
  · subst h0; have : r = v := by grind
    subst this; have := nn (nn (show (0:Rat) ≤ 3 by grind) (show 0 ≤ uo by grind)) hA; grind
  · have a1 := mul_le_l h2 (nn (nn (show 0 ≤ n - 1 by grind) hA) (show 0 ≤ 1 + uo by grind))
    have a2 := mul_le_l huo1 (nn (nn (show 0 ≤ n - 1 by grind) hA) (show 0 ≤ uo by grind))
    have := nn (show (0:Rat) ≤ uo by grind) hA
    grind

/-- **Dot products with underflow** (`Check.kDot`, `mm`): the computed `v` over terms of exact
value `s'` (`|s' - s| ≤ D`, `A' ≤ A`), rounded to the output (`ε` relative, `ρ₂ ≤ τ`). -/
theorem dotU_sound {u uo η ηo τ ε v p P s s' A A' D r ρ₂ G : Rat} {K : Nat}
    (hu : 0 ≤ u) (huo : u ≤ uo) (huo1 : uo ≤ 1) (he : 0 ≤ η) (heo : η ≤ ηo)
    (h : EvU u u η η K v p P s' A') (hd : ab (s' - s) ≤ D) (hA : A' ≤ A)
    (hr : r = v + v * ε + ρ₂) (hε : ab ε ≤ uo) (hcase : ε = 0 ∨ 2 * u ≤ uo)
    (hρ₂ : ab ρ₂ ≤ τ) (hG : (1 + 2 * uo) ^ (K - 1) ≤ G) :
    ab (r - s) ≤ dotB K uo A + D + (1 + uo) * flushX K uo ηo ηo G + τ := by
  obtain ⟨hn, hA', hs, -⟩ := leavesU hu he h
  have hn' : (1 : Rat) ≤ K := by exact_mod_cast hn
  have t := totalU hu (by grind) hu he he h
  have hX := flushX_nonneg (n := K) (G := gU u K) hu he he
    (by have := one_le_pow (show 1 ≤ 1 + 2 * u by grind) (K - 1); unfold gU; grind) hn
  have hE : 0 ≤ (K * u + ((K : Rat) - 1) * u * u) * A' :=
    nn (by have := nn (nn (show 0 ≤ (K : Rat) - 1 by grind) hu) hu
           have := nn (show 0 ≤ (K : Rat) by grind) hu; grind) hA'
  obtain ⟨v', hv', hvv⟩ := clamp (v := v) (s := s') hE hX (by grind)
  have hb := shift (s := s') hvv hε hr (Rat.le_refl)
  have hd' := dot_round hu huo huo1 hn' hA' hs hv' (r := v' + v' * ε) (ρ := v' * ε) rfl
    (by rw [ab_mul, Rat.mul_comm]; exact Rat.mul_le_mul_of_nonneg_right hε (ab_nonneg v'))
    (by rcases hcase with h0 | h2
        · left; rw [h0]; simp
        · right; exact h2)
  have hgm : (1 + 2 * u) ^ (K - 1) ≤ G :=
    Rat.le_trans (pow_mono_base (by grind) (show 1 + 2 * u ≤ 1 + 2 * uo by grind) _) hG
  have hm := flushX_mono (n := K) (G := gU u K) hu huo he heo he heo
    (show 0 ≤ (1 + 2 * u) ^ (K - 1) by exact Rat.pow_nonneg (by grind)) hgm hn
  have hm' := mul_le_l hm (show 0 ≤ 1 + uo by grind)
  have hAm : dotB K uo A' ≤ dotB K uo A := by
    unfold dotB
    exact mul_le_l hA (by have := nn (nn (show 0 ≤ (K : Rat) - 1 by grind) (show 0 ≤ uo by grind))
                            (show 0 ≤ uo by grind)
                          have := nn (show 0 ≤ (K : Rat) + 2 by grind) (show 0 ≤ uo by grind)
                          grind) |>.trans (by grind)
  have := ab_add (r - s') (s' - s)
  have hrs : r - s = r - s' + (s' - s) := by grind
  rw [hrs]
  unfold dotB at hAm ⊢
  grind

/-- **Sums with underflow** (`Check.kSum`): as `dotU_sound`, exact summands (`w = 0`, `ηl = 0`). -/
theorem sumU_sound {u uo η ηo τ ε v p P s s' A A' D r ρ₂ G : Rat} {n : Nat}
    (hu : 0 ≤ u) (huo : u ≤ uo) (huo1 : uo ≤ 1) (he : 0 ≤ η) (heo : η ≤ ηo)
    (h : EvU u 0 η 0 n v p P s' A') (hd : ab (s' - s) ≤ D) (hA : A' ≤ A)
    (hr : r = v + v * ε + ρ₂) (hε : ab ε ≤ uo) (hcase : ε = 0 ∨ 2 * u ≤ uo)
    (hρ₂ : ab ρ₂ ≤ τ) (hG : (1 + 2 * uo) ^ (n - 1) ≤ G) :
    ab (r - s) ≤ sumB n uo A + D + (1 + uo) * flushX n uo ηo 0 G + τ := by
  have h0 : (0 : Rat) ≤ 0 := Rat.le_refl
  obtain ⟨hn, hA', hs, -⟩ := leavesU h0 h0 h
  have hn' : (1 : Rat) ≤ n := by exact_mod_cast hn
  have t := totalU hu (by grind) h0 h0 he h
  have hX := flushX_nonneg (n := n) (G := gU u n) hu he h0
    (by have := one_le_pow (show 1 ≤ 1 + 2 * u by grind) (n - 1); unfold gU; grind) hn
  have hE : 0 ≤ ((n : Rat) - 1) * u * A' := nn (nn (by grind) hu) hA'
  obtain ⟨v', hv', hvv⟩ := clamp (v := v) (s := s') hE hX (by grind)
  have hb := shift (s := s') hvv hε hr (Rat.le_refl)
  have hd' := sum_round huo huo1 hn' hA' hs hv' (r := v' + v' * ε) (ρ := v' * ε) rfl
    (by rw [ab_mul, Rat.mul_comm]; exact Rat.mul_le_mul_of_nonneg_right hε (ab_nonneg v'))
    (by rcases hcase with h0 | h2
        · left; rw [h0]; simp
        · right; exact h2) hu
  have hgm : (1 + 2 * u) ^ (n - 1) ≤ G :=
    Rat.le_trans (pow_mono_base (by grind) (show 1 + 2 * u ≤ 1 + 2 * uo by grind) _) hG
  have hm := flushX_mono (n := n) (G := gU u n) hu huo he heo h0 h0
    (show 0 ≤ (1 + 2 * u) ^ (n - 1) by exact Rat.pow_nonneg (by grind)) hgm hn
  have hm' := mul_le_l hm (show 0 ≤ 1 + uo by grind)
  have hAm : sumB n uo A' ≤ sumB n uo A := by
    unfold sumB
    exact mul_le_l hA (nn (show 0 ≤ (n : Rat) + 2 by grind) (show 0 ≤ uo by grind))
  have := ab_add (r - s') (s' - s)
  have hrs : r - s = r - s' + (s' - s) := by grind
  rw [hrs]
  unfold sumB at hAm ⊢
  grind

/-- **Means with underflow** (`Check.kSum`, mean): `m̂ = fl(v / n)`, stated as
`n m̂ = v (1 + ε) + n ρ₂`, with the accumulator the output type (as `meanB_sound`). -/
theorem meanU_sound {u η ηo τ ε v p P s s' A A' D m mh ρ₂ G : Rat} {n : Nat}
    (hu : 0 ≤ u) (hu1 : u ≤ 1) (he : 0 ≤ η) (heo : η ≤ ηo)
    (h : EvU u 0 η 0 n v p P s' A') (hd : ab (s' - s) ≤ D) (hA : A' ≤ A)
    (hm : (n : Rat) * m = s) (hmh : (n : Rat) * mh = v * (1 + ε) + n * ρ₂) (hε : ab ε ≤ u)
    (hρ₂ : ab ρ₂ ≤ τ) (hG : (1 + 2 * u) ^ (n - 1) ≤ G) :
    n * ab (mh - m) ≤ ((n + 2) * u + ((n : Rat) - 1) * u * u) * A + D
      + (1 + u) * flushX n u ηo 0 G + n * τ := by
  have h0 : (0 : Rat) ≤ 0 := Rat.le_refl
  obtain ⟨hn, hA', hs, -⟩ := leavesU h0 h0 h
  have hn' : (1 : Rat) ≤ n := by exact_mod_cast hn
  have t := totalU hu hu1 h0 h0 he h
  have hX := flushX_nonneg (n := n) (G := gU u n) hu he h0
    (by have := one_le_pow (show 1 ≤ 1 + 2 * u by grind) (n - 1); unfold gU; grind) hn
  have hE : 0 ≤ ((n : Rat) - 1) * u * A' := nn (nn (by grind) hu) hA'
  obtain ⟨v', hv', hvv⟩ := clamp (v := v) (s := s') hE hX (by grind)
  have hnρ : ab (n * ρ₂) ≤ n * τ := by
    rw [ab_mul, ab_of_nonneg (show (0 : Rat) ≤ n by grind)]
    exact mul_le_l hρ₂ (by grind)
  have hb := shift (s := s') (r := v * (1 + ε) + n * ρ₂) hvv hε (by grind) hnρ
  have ro := round_out hv' hs hu (r := v' + v' * ε) (ρ := v' * ε) rfl
    (by rw [ab_mul, Rat.mul_comm]; exact Rat.mul_le_mul_of_nonneg_right hε (ab_nonneg v'))
  have hm2 := flushX_mono (n := n) (G := gU u n) hu (Rat.le_refl) he heo h0 h0
    (show 0 ≤ (1 + 2 * u) ^ (n - 1) by exact Rat.pow_nonneg (by grind)) hG hn
  have hm' := mul_le_l hm2 (show 0 ≤ 1 + u by grind)
  -- (n - 1) u A' + u (A' + (n - 1) u A') ≤ ((n + 2) u + (n - 1) u²) A
  have c := nn (nn (show 0 ≤ (n : Rat) - 1 by grind) hu) hu
  have hc : 0 ≤ ((n : Rat) + 2) * u + ((n : Rat) - 1) * u * u := by
    have := nn (show 0 ≤ (n : Rat) + 2 by grind) hu; grind
  have hAm := mul_le_l hA hc
  have := nn hu hA'
  have e : (n : Rat) * ab (mh - m) = ab (v * (1 + ε) + n * ρ₂ - s) := by
    have : v * (1 + ε) + n * ρ₂ - s = (n : Rat) * (mh - m) := by grind
    rw [this, ab_mul, ab_of_nonneg (show (0 : Rat) ≤ n by grind)]
  have := ab_add (v * (1 + ε) + n * ρ₂ - s') (s' - s)
  have hrs : v * (1 + ε) + n * ρ₂ - s = v * (1 + ε) + n * ρ₂ - s' + (s' - s) := by grind
  rw [e, hrs]
  grind

end AIRLean.Fuzz
